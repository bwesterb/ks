/-!
# The finite check, in whole numbers

Everything here is a function of natural numbers, evaluated by the kernel.  No Mathlib.

Units: a circle has circumference `W = 2^20`; squared heights are fractions with denominator `2^n`.
-/

namespace SevenCaps

/-- The circumference of a circle, in units of angle. -/
def W : Nat := 1048576

/-- The value of a refused choice: larger than any total that is accepted. -/
def BIG : Nat := 10 ^ 40

/-- A pair of circles: numbers `r`, `s` in the list of radii, displacement `d`, density `l / 4`, weight `w`
(the row counts `w l²` times). -/
structure Row where
  r : Nat
  s : Nat
  d : Nat
  l : Nat
  w : Nat

/-- The certificate's law: radii (`8192 tan` of half the polar angle), single circles
(number of the radius, weight), pairs of circles. -/
structure Law where
  radii : List Nat
  circles : List (Nat × Nat)
  rows : List Row

/-- Sum of the weights. -/
def Law.total (Λ : Law) : Nat :=
  (Λ.circles.map fun c => c.2).sum + (Λ.rows.map fun r => r.w * (r.l * r.l)).sum

/-- Half width number `ρ` in a packed list. -/
def arc (x ρ : Nat) : Nat := x / 2 ^ (40 * ρ) % 1048576

/-- Two arcs may be used together: both positive, or both at most a quarter. -/
def sep (a b : Nat) : Bool :=
  (Nat.ble 1 a && Nat.ble 1 b) || (Nat.ble (4 * a) W && Nat.ble (4 * b) W)

/-- Maximum and minimum, in a form that the kernel evaluates quickly. -/
def mx (a b : Nat) : Nat := cond (Nat.ble a b) b a
@[inherit_doc mx] def mn (a b : Nat) : Nat := cond (Nat.ble a b) a b

/-- An offset that keeps differences positive. -/
def OFF : Nat := 1073741824

/-- `OFF` minus the unused length counted at one end: nothing, `m - 2δ`, or (at a cut of width zero, `o = 0`)
`m - δ`. -/
def gain (b o m δ : Nat) : Nat :=
  match b with
  | 0 => OFF
  | 1 => cond (Nat.ble (2 * δ) m) (OFF - (m - 2 * δ)) BIG
  | 2 => cond (Nat.beq o 0 && Nat.ble δ m) (OFF - (m - δ)) BIG
  | _ => BIG

/-- The mapped length, times `4 l`: at most the length `w = y - x` within reach, at most `l / 4` times the old
length `t`. -/
def mapped (l w t : Nat) : Nat := mn (4 * l * w) (l * l * t)

/-- The length of its image, times `4 l`. -/
def image (l w t : Nat) : Nat := mn (16 * w) (4 * l * t)

/-- Map to the left as far as possible: start of the image (times `4 l`). -/
def startL (d l oi x : Nat) : Nat := mx (4 * l * oi) (4 * l * (x - d))

/-- End of that image. -/
def endL (d l b oi x y : Nat) : Nat :=
  mx (startL d l oi x + image l (y - x) (b - oi)) (4 * l * x + mapped l (y - x) (b - oi) - 4 * l * d)

/-- Map to the right as far as possible: end of the image. -/
def endR (d l b y : Nat) : Nat := mn (4 * l * b) (4 * l * (y + d))

/-- Start of that image. -/
def startR (d l b oi x y : Nat) : Nat :=
  mn (endR d l b y - image l (y - x) (b - oi)) (4 * l * (y + d) - mapped l (y - x) (b - oi))

/-- Cost of a map to the left. -/
def costL (d l oi oj hi b e bl br x y : Nat) : Nat :=
  cond (Nat.ble x y)
    (4 * l * (e - hi) - mapped l (y - x) (b - oi) +
      (gain bl oi (startL d l oi x - 4 * l * oi) (4 * l * d) +
        gain br oj (4 * l * b - endL d l b oi x y) (4 * l * d))) BIG

/-- Cost of a map to the right. -/
def costR (d l oi oj hi b e bl br x y : Nat) : Nat :=
  cond (Nat.ble x y)
    (4 * l * (e - hi) - mapped l (y - x) (b - oi) +
      (gain bl oi (startR d l b oi x y - 4 * l * oi) (4 * l * d) +
        gain br oj (4 * l * b - endR d l b y) (4 * l * d))) BIG

/-- One interval of the gap: old interval `[oi, b]`, new one `[hi, e]`.  Code 0, 1: nothing is mapped, and all
of the old interval is unused at its left or right end; code 2, 3: a map to the left or right.  The value is
the new length that is not mapped minus the trimmed unused length, times `4 l`, plus `2 OFF`. -/
def cost (code d l f oi oj hi b e bl br : Nat) : Nat :=
  match code with
  | 0 => cond (Nat.beq f 1) (4 * l * (e - hi) + (gain bl oi (4 * l * (b - oi)) (4 * l * d) +
      gain br oj 0 (4 * l * d))) BIG
  | 1 => cond (Nat.beq f 1) (4 * l * (e - hi) + (gain bl oi 0 (4 * l * d) +
      gain br oj (4 * l * (b - oi)) (4 * l * d))) BIG
  | 2 => costL d l oi oj hi b e bl br (mx (oi - d) hi) (mn (b + d) e)
  | _ => costR d l oi oj hi b e bl br (mx (oi - d) hi) (mn (b + d) e)

/-- The lower bound for the spacing of two centres: the common one, or the sum of the two arcs on the
first or on the second circle. -/
def spacing (q oi oj hi hj Lc : Nat) : Nat :=
  match q with
  | 0 => Lc
  | 1 => oi + oj
  | _ => hi + hj

/-- May this bound be used? -/
def spacingOK (q oi oj hi hj : Nat) : Bool :=
  match q with
  | 0 => true
  | 1 => sep oi oj
  | _ => sep hi hj

/-- One interval, when the spacing is `L`; if `f = 1` the spacing used is subtracted. -/
def comp' (d l f oi oj hi hj c L : Nat) : Nat :=
  cond (Nat.ble (oi + oj) L && Nat.ble (hi + hj) L)
    (cost (c / 3 % 4) d l f oi oj hi (L - oj) (L - hj) (c / 12 % 3) (c / 36) + (OFF - 4 * l * L * f)) BIG

/-- One interval with its choice `c`. -/
def comp (d l f oi oj hi hj Lc c : Nat) : Nat :=
  cond (spacingOK (c % 3) oi oj hi hj) (comp' d l f oi oj hi hj c (spacing (c % 3) oi oj hi hj Lc)) BIG

/-- Trims at a common cut fit together. -/
def joinOK (c c' : Nat) : Bool := Nat.beq (c / 36) 2 == Nat.beq (c' / 12 % 3) 2

/-- No trim of the kind "cut of width zero" at the first centre. -/
def endsOK (c c' : Nat) : Bool := !(Nat.beq (c / 12 % 3) 2) && !(Nat.beq (c' / 36) 2)

/-- Nothing is mapped, and the old gap is cut at the first arc only. -/
def val₀ (l o₀ h : Nat) : Nat := l * l * (W - 2 * o₀) + 4 * l * (W - 2 * h)

/-- The same, with the old gap trimmed at both ends. -/
def val₁ (d l o₀ h : Nat) : Nat :=
  cond (Nat.ble (2 * o₀ + 2 * d) W) (val₀ l o₀ h - 4 * l * (W - 2 * o₀ - 2 * d)) BIG

/-- Two intervals. -/
def val₂ (d l o₀ o₁ h₀ h₁ L₀ L₁ c₀ c₁ f : Nat) : Nat :=
  cond (joinOK c₀ c₁ && endsOK c₀ c₁)
    (l * l * (W - 2 * (o₀ + o₁)) + 4 * l * W * f +
      (comp d l f o₀ o₁ h₀ h₁ L₀ c₀ + comp d l f o₁ o₀ h₁ h₀ L₁ c₁) - 6 * OFF) BIG

/-- Three intervals. -/
def val₃ (d l o₀ o₁ o₂ h₀ h₁ h₂ L₀ L₁ L₂ c₀ c₁ c₂ f : Nat) : Nat :=
  cond (joinOK c₀ c₁ && joinOK c₁ c₂ && endsOK c₀ c₂)
    (l * l * (W - 2 * (o₀ + o₁ + o₂)) + 4 * l * W * f +
      (comp d l f o₀ o₁ h₀ h₁ L₀ c₀ + comp d l f o₁ o₂ h₁ h₂ L₁ c₁ + comp d l f o₂ o₀ h₂ h₀ L₂ c₂) -
      9 * OFF) BIG

/-- `l²` times the upper bound for the score of one base at one vertex of a cell. -/
def rowVal (R : Row) (x y z L₀ L₁ L₂ c : Nat) : Nat :=
  match c % 4 with
  | 0 => val₀ R.l (arc x R.r) (arc x R.s + arc y R.s + arc z R.s)
  | 1 => val₁ R.d R.l (arc x R.r) (arc x R.s + arc y R.s + arc z R.s)
  | 2 => val₂ R.d R.l (arc x R.r) (arc y R.r) (arc x R.s) (arc y R.s) L₀ (L₁ + L₂)
      (c / 4 % 128) (c / 512 % 128) (c / 65536 % 2)
  | _ => val₃ R.d R.l (arc x R.r) (arc y R.r) (arc z R.r) (arc x R.s) (arc y R.s) (arc z R.s) L₀ L₁ L₂
      (c / 4 % 128) (c / 512 % 128) (c / 65536 % 128) (c / 8388608)

/-- All pairs of circles at one vertex; the choices are packed, 24 bits for each row. -/
def rowsVal (x y z L₀ L₁ L₂ : Nat) : List Row → Nat → Nat
  | [], _ => 0
  | R :: l, c => R.w * rowVal R x y z L₀ L₁ L₂ (c % 16777216) + rowsVal x y z L₀ L₁ L₂ l (c / 16777216)

/-- All single circles at one vertex. -/
def circlesVal (x y z : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | c :: l => c.2 * (W - 2 * (arc x c.1 + arc y c.1 + arc z c.1)) + circlesVal x y z l

/-- The common lower bound for the spacing of two centres at a vertex: `s = 2 ρ`: the arcs of the circle
number `ρ`; `s = 2 g + 1`: the constant `g`. -/
def source (s a b : Nat) (k : Nat → Nat) : Nat :=
  cond (Nat.beq (s % 2) 1) (k (s / 2))
    (cond (sep (arc a (s / 2)) (arc b (s / 2))) (k (arc a (s / 2) + arc b (s / 2))) BIG)

/-- The total at one vertex; `x`, `y`, `z` are the packed half widths of the three rays there. -/
def vertexVal (Λ : Law) (s₀ s₁ s₂ c x y z : Nat) : Nat :=
  source s₀ x y fun L₀ => source s₁ y z fun L₁ => source s₂ z x fun L₂ =>
    circlesVal x y z Λ.circles + rowsVal x y z L₀ L₁ L₂ Λ.rows c

/-- Fixed point denominator. -/
def S : Nat := 1073741824

/-- Even part of the Taylor sum of the cosine of degree 14 in `y = z²`, common denominator `cosDen`; `z / D` is the square of
the angle, `D = (2^19 · 10^10)²`. -/
def cosPos (y : Nat) : Nat := (((5002777906380800000000000000000000 * y + 44906306302598651621213991772746091069440000000000000000000000000000000000000000000000000000000000000) * y + 57002812810371395857407799928987289676607449160769898822093504512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) * y + 1033682582956762848369887096315722645580916489769036567179681950585888145413498035953991680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Odd part. -/
def cosNeg (z y : Nat) : Nat := (((y + 18152021181513657058213232640000000000000000000000000000000000000000) * y + 69125008316249048048009232454190217051421555468271616000000000000000000000000000000000000000000000000000000000000000000000000000000000) * y + 18802576650282623602286313986327925623862329116837582972578856253419656157593600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) * z

/-- `14! D^7`. -/
def cosDen : Nat := 1033682582956762848369887096315722645580916489769036567179681950585888145413498035953991680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- The difference of the two parts, rounded down. -/
def cosFrac (p n : Nat) : Int :=
  cond (Nat.ble n p) (Int.ofNat (1073741824 * (p - n) / cosDen)) (Int.negOfNat ((1073741824 * (n - p) + (cosDen - 1)) / cosDen))

/-- A lower bound for `S cos (2πk/W)`: the Taylor sum of degree 14, with `π < 3.1415926536`. -/
def cosLo (k : Nat) : Int :=
  cond (Nat.ble W (2 * k)) (-1073741824)
    (cosFrac (cosPos (((k * 31415926536) ^ 2) ^ 2)) (cosNeg ((k * 31415926536) ^ 2) (((k * 31415926536) ^ 2) ^ 2)))

/-- `g` is a lower bound for the spacing of the centres of two rays with squared heights at least
`i / 2^n` and `j / 2^n`. -/
def farOK (N i j s : Nat) : Bool :=
  Nat.beq (s % 2) 0 || Nat.ble (4 * (s / 2)) W ||
    (Nat.ble (2 * (s / 2)) W &&
      decide (cosLo (s / 2) ≤ 0 ∧ cosLo (s / 2) ^ 2 * ((N - i) * (N - j) : Nat) ≤ ((i * j * (S * S) : Nat) : Int)))

/-- Data on an interval of squared heights and its halves: packed half widths at the two ends, lower
bounds `A` for the square root of `t`, `B` for that of `1 - t`, and an upper line `U` for the latter. -/
inductive Line where
  | nil
  | node (P A₀ A₁ B₀ B₁ U₀ U₁ : Nat) (l r : Line)

/-- The packed half widths of an interval. -/
def Line.val : Line → Nat
  | .nil => 0
  | .node P _ _ _ _ _ _ _ _ => P

def Line.left : Line → Line
  | .nil => .nil
  | .node _ _ _ _ _ _ _ l _ => l

def Line.right : Line → Line
  | .nil => .nil
  | .node _ _ _ _ _ _ _ _ r => r

/-- The tree of cells: a leaf has the three sources of spacings and the packed choices. -/
inductive Tri where
  | skip
  | leaf (s₀ s₁ s₂ c : Nat)
  | split (a b c d : Tri)

/-- `P` shifted to its second end. -/
def up (P : Nat) : Nat := P / 1048576

/-- One cell.  `t = true`: the vertices are `(i+1,j,k)`, `(i,j+1,k)`, `(i,j,k+1)`; otherwise
`(i,j+1,k+1)`, `(i+1,j,k+1)`, `(i+1,j+1,k)`, over `N`. -/
def leafOK (Λ : Law) (lim N i j k : Nat) (t : Bool) (X Y Z s₀ s₁ s₂ c : Nat) : Bool :=
  farOK N i j s₀ && farOK N j k s₁ && farOK N k i s₂ &&
  cond t
    (Nat.blt (7 * vertexVal Λ s₀ s₁ s₂ c (up X) Y Z) lim &&
      Nat.blt (7 * vertexVal Λ s₀ s₁ s₂ c X (up Y) Z) lim &&
      Nat.blt (7 * vertexVal Λ s₀ s₁ s₂ c X Y (up Z)) lim)
    (Nat.blt (7 * vertexVal Λ s₀ s₁ s₂ c X (up Y) (up Z)) lim &&
      Nat.blt (7 * vertexVal Λ s₀ s₁ s₂ c (up X) Y (up Z)) lim &&
      Nat.blt (7 * vertexVal Λ s₀ s₁ s₂ c (up X) (up Y) Z) lim)

/-- The tree of cells covers all ordered points of the cell `(i, j, k) / N`. -/
def triOK (Λ : Law) (lim : Nat) : Tri → Nat → Nat → Nat → Nat → Bool → Line → Line → Line → Bool
  | .skip, _, i, j, k, _, _, _, _ => Nat.blt i j || Nat.blt j k
  | .leaf s₀ s₁ s₂ c, N, i, j, k, t, X, Y, Z => leafOK Λ lim N i j k t X.val Y.val Z.val s₀ s₁ s₂ c
  | .split a b c d, N, i, j, k, true, X, Y, Z =>
    triOK Λ lim a (2 * N) (2 * i) (2 * j) (2 * k) false X.left Y.left Z.left &&
    triOK Λ lim b (2 * N) (2 * i + 1) (2 * j) (2 * k) true X.right Y.left Z.left &&
    triOK Λ lim c (2 * N) (2 * i) (2 * j + 1) (2 * k) true X.left Y.right Z.left &&
    triOK Λ lim d (2 * N) (2 * i) (2 * j) (2 * k + 1) true X.left Y.left Z.right
  | .split a b c d, N, i, j, k, false, X, Y, Z =>
    triOK Λ lim a (2 * N) (2 * i + 1) (2 * j + 1) (2 * k + 1) true X.right Y.right Z.right &&
    triOK Λ lim b (2 * N) (2 * i) (2 * j + 1) (2 * k + 1) false X.left Y.right Z.right &&
    triOK Λ lim c (2 * N) (2 * i + 1) (2 * j) (2 * k + 1) false X.right Y.left Z.right &&
    triOK Λ lim d (2 * N) (2 * i + 1) (2 * j + 1) (2 * k) false X.right Y.right Z.left

/-- One end of an interval in the chord test. -/
def endOK (p q R A X corr : Nat) (C : Int) : Bool :=
  decide (((4 * R : Nat) : Int) + corr ≤ ((4 * (p * A * S) : Nat) : Int) + ((4 * (q * X) : Nat) : Int) * C)

/-- `⌈(δ²/8) S⌉` for the angle `δ` between `a` and `b`. -/
def bend (a b : Nat) : Nat := ((a - b) + (b - a)) ^ 2 * 986960440115348959296 * S / (8 * 27487790694400000000000000000000) + 1

/-- **Chord test.**  On the interval, a ray with squared height `t` cuts at least the half width on the
straight line between `a₀` and `a₁` out of the circle number `h`. -/
def chordOK (h A₀ A₁ B₀ B₁ U₀ U₁ a₀ a₁ : Nat) : Bool :=
  (Nat.beq a₀ 0 && Nat.beq a₁ 0) ||
  (Nat.ble (2 * a₀) W && Nat.ble (2 * a₁) W &&
    (let e : Int := cond (Nat.ble (4 * a₀) W && Nat.ble (4 * a₁) W) 0 (bend a₀ a₁)
     let c₀ := cosLo a₀ - e
     let c₁ := cosLo a₁ - e
     let p := 67108864 - h * h
     let q := 16384 * h
     let R := 759250125 * S * (67108864 + h * h)
     let k := q * (((B₀ : Int) - B₁) * (c₀ - c₁)).toNat
     let k' := q * (((U₀ : Int) - U₁) * (c₀ - c₁)).toNat
     endOK p q R A₀ B₀ k c₀ && endOK p q R A₁ B₁ k c₁ &&
       endOK p q R A₀ U₀ k' c₀ && endOK p q R A₁ U₁ k' c₁))

/-- All radii on one interval. -/
def chordsOK (A₀ A₁ B₀ B₁ U₀ U₁ : Nat) : List Nat → Nat → Bool
  | [], P => Nat.beq P 0
  | h :: l, P => chordOK h A₀ A₁ B₀ B₁ U₀ U₁ (P % 1048576) (P / 1048576 % 1048576) &&
      chordsOK A₀ A₁ B₀ B₁ U₀ U₁ l (P / 1099511627776)

/-- The square roots on the interval `[i, i+1] / N`. -/
def rootsOK (N i A₀ A₁ B₀ B₁ U₀ U₁ : Nat) : Bool :=
  let g := (U₀ - U₁) ^ 2
  Nat.ble (N * A₀ ^ 2) (i * S ^ 2) && Nat.ble (N * A₁ ^ 2) ((i + 1) * S ^ 2) &&
  Nat.ble (N * B₀ ^ 2) ((N - i) * S ^ 2) && Nat.ble (N * B₁ ^ 2) ((N - i - 1) * S ^ 2) &&
  Nat.ble U₁ U₀ && Nat.ble (4 * (N - i) * S ^ 2 + N * g) (4 * N * U₀ ^ 2) &&
  Nat.ble (4 * (N - i - 1) * S ^ 2 + N * g) (4 * N * U₁ ^ 2)

/-- The whole table of half widths. -/
def lineOK (radii : List Nat) : Line → Nat → Nat → Bool
  | .nil, _, _ => true
  | .node P A₀ A₁ B₀ B₁ U₀ U₁ l r, N, i =>
    (Nat.beq P 0 || (rootsOK N i A₀ A₁ B₀ B₁ U₀ U₁ && chordsOK A₀ A₁ B₀ B₁ U₀ U₁ radii P)) &&
      lineOK radii l (2 * N) (2 * i) && lineOK radii r (2 * N) (2 * i + 1)

/-- Every radius is between 0 and 45 degrees; every density is at least 1; the total weight is positive and the accepted
totals are far below `BIG`. -/
def Law.ok (Λ : Law) : Bool :=
  Λ.radii.all (fun h => Nat.ble h 8192 && Nat.blt (759250125 * (67108864 + h * h)) (S * (67108864 - h * h))) &&
  Λ.rows.all (fun R => Nat.ble 4 R.l) &&
  Nat.blt 0 Λ.total && Nat.blt (Λ.total * W) (10 ^ 39)

end SevenCaps
