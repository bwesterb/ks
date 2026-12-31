import TwoHoles.Check

/-!
# The integer check of 052f: the program

`T = 13` bases, at least 29 rays.  Plain functions on natural numbers, for the kernel; soundness in `Sound.lean` and `Rows.lean`.  A row consists of
`r i` (multiplicities), `e i` (1 if the edge `i, i+1` lies in a base), `a i` (1 if the third ray of that base is shared) and `f i` (the size of `Fᵢ`).
From `TwoHoles.Check` (052d): `seq`, `tup`, `force`, `all5`, `allB`, the unit `S = 1000`, `aff`, and `dead`, the propagation with (3), (4) of 052d alone.

Difference from the program of the text: the conditions get weaker when some `f i` grows, so for given `r, e, a` the sets of `f` are searched by branch and bound:
at each node every `f i` that is not chosen yet is replaced by an upper bound; if `dead` refutes this, it refutes the whole branch.
-/

namespace ThirteenHoles.Check
open TwoHoles.Check

/-! ### Interval propagation with (1), (2), (3) of 052f -/

/-- Upper bound for `1000 K` from (1), if the ray `j` is private: `κ - (z-1)/(z-1-z t)`, `z` the multiplicity of the next ray, `L ≤ 1000 t`.  The value is 0
if the denominator is not positive (a contradiction). -/
def one (rj rz κ L : ℕ) : ℕ :=
  if rj = 1 then seq (S * (rz - 1) - rz * L) fun d => if d = 0 then 0 else S * κ - S * S * (rz - 1) / d else S * κ

/-- Upper bound for `1000 (K + K')` from (3), with `√t ≤ 3/10 + 5t/6`; `m` = number of rays in `Fᵢ` that are not in a pair, `s = aᵢ₋₁ + aᵢ`. -/
def tot (κ s b m L H : ℕ) : ℕ :=
  if 30 * b ≤ 30 * s + 25 * m then (S * (30 * κ + 9 * m) + (30 * s + 25 * m - 30 * b) * H + 29) / 30
  else (S * (30 * κ + 9 * m) - (30 * b - (30 * s + 25 * m)) * L + 29) / 30

/-- Lower bound for `1000 K` from (3) of 052d, if the other value is at most `Y/1000` and `L ≤ 1000 t`: `(Y-1)/(Y-1-tY)`.  A very large number if the denominator
is not positive (a contradiction). -/
def low (Y L : ℕ) : ℕ := seq (S * (Y - S) - L * Y) fun d => if d = 0 then 1000000000 else S * S * (Y - S) / d

/-- **Propagation with everything**: reaches a contradiction in at most `n` rounds.  `U i`, `W i`: upper bounds for `1000 K(xᵢ, xᵢ₋₁)`, `1000 K(xᵢ, xᵢ₊₁)`;
`L i`, `H i`: bounds for `1000 tᵢ`; `u i`: number of pairs. -/
def deadF (r p q a f u : Fin 5 → ℕ) : ℕ → (Fin 5 → ℕ) → (Fin 5 → ℕ) → (Fin 5 → ℕ) → (Fin 5 → ℕ) → Bool
  | 0, _, _, _, _ => false
  | n + 1, U, W, L, H =>
    force (fun i => min (min (U i) (S * (f i - u i + a (i + 4)) + aff (p i) (a i) (L i) (H i)))
      (one (r (i + 3)) (r (i + 2)) (p i + q i + a i + a (i + 4) + f i) (L (i + 3)))) fun A =>
    force (fun i => min (min (W i) (S * (f i - u i + a i) + aff (q i) (a (i + 4)) (L i) (H i)))
      (one (r (i + 2)) (r (i + 3)) (p i + q i + a i + a (i + 4) + f i) (L (i + 2)))) fun B =>
    !(all5 fun i => S.blt (A i) && S.blt (B i)) ||
    force (fun i => min (H i) (S - S * (S * A (i + 1) + S * B (i + 4) - S * S) / (A (i + 1) * B (i + 4)))) fun H1 =>
    force (fun i => max (L i) ((S - H1 (i + 3)) * (S - H1 (i + 2)) / S)) fun L1 =>
    force (fun i => min (H1 i) (S - (S * S - (S - L1 (i + 3)) * (S - L1 (i + 2))) / S)) fun H2 =>
    !(all5 fun i => (L1 i).ble (H2 i)) ||
    force (fun i => tot (p i + q i + a i + a (i + 4) + f i) (a i + a (i + 4)) (p i + q i) (f i - 2 * u i) (L1 i) (H2 i)) fun N =>
    force (fun i => min (A i) (N i - low (A (i + 2)) (L1 (i + 1)))) fun A1 =>
    force (fun i => min (B i) (N i - low (B (i + 3)) (L1 (i + 4)))) fun B1 =>
    !(all5 fun i => S.blt (A1 i) && S.blt (B1 i)) || deadF r p q a f u n A1 B1 L1 H2

/-- `deadF` from the start. -/
def deadS (r p q a f u : Fin 5 → ℕ) : Bool :=
  force (fun i => S * (p i + q i + a i + a (i + 4) + f i)) fun k => deadF r p q a f u 14 k k (fun _ => 0) (fun _ => S)

/-! ### The rows -/

/-- `T - r - 4 - [r ≤ 2]`, the bound for `kᵢ`. -/
def capk (r : ℕ) : ℕ := if r ≤ 2 then 8 - r else 9 - r

/-- The bound `lᵢ` of (10) in 052d. -/
def lim (r e k : Fin 5 → ℕ) (i : Fin 5) : ℕ :=
  min (capk (r i)) (min (if e i = 0 then 9 - k (i + 1) else 9) (if e (i + 4) = 0 then 9 - k (i + 4) else 9))

def sum (g : Fin 5 → ℕ) : ℕ := g 0 + g 1 + g 2 + g 3 + g 4

/-- (10) of 052d. -/
def ten (r e f k h : Fin 5 → ℕ) (D : ℕ) : Bool := (sum fun i => f i - 2 * h i - (lim r e k i - k i)).ble D

/-- **The two statements of the first stage**: a private ray is the only one, and the three edges that avoid it lie in bases. -/
def good (r e : Fin 5 → ℕ) : Bool :=
  all5 fun i => !(r i).beq 1 || (Nat.blt 1 (r (i + 1)) && (Nat.blt 1 (r (i + 2)) && (Nat.blt 1 (r (i + 3)) && (Nat.blt 1 (r (i + 4)) &&
    ((e (i + 1)).beq 1 && ((e (i + 2)).beq 1 && (e (i + 3)).beq 1))))))

/-- **(5) fails**; `A = ∑ aᵢ`. -/
def full (f h u : Fin 5 → ℕ) (Hh D A : ℕ) : Bool :=
  seq (min (Hh - A) (sum fun i => min (f i) (h i + u i))) fun M => Nat.blt (2 * D + min A (Hh - A - M)) (2 * (sum f - M) + 2 * A)

/-- What remains for one row: (10) fails, or the two statements hold and every number of pairs is refuted, or the row is refuted without pairs. -/
def leaf (r e a p q b h f : Fin 5 → ℕ) (Hh D A : ℕ) : Bool :=
  !(force (fun i => b i + f i) fun k => ten r e f k h D) ||
  (good r e && force (fun i => min (h i) (f i / 2)) fun m => full f h m Hh D A ||
    allB (m 0 + 1) 0 fun u0 => allB (m 1 + 1) 0 fun u1 => allB (m 2 + 1) 0 fun u2 => allB (m 3 + 1) 0 fun u3 => allB (m 4 + 1) 0 fun u4 =>
      full f h (tup u0 u1 u2 u3 u4) Hh D A || deadS r p q a f (tup u0 u1 u2 u3 u4)) ||
  deadS r p q a f (fun _ => 0)

/-- Upper bounds for all `f i`, if `f i = g i` for `i < j` and `g i ≤ f i` for the others. -/
def up (r e b g : Fin 5 → ℕ) (j room : ℕ) (i : Fin 5) : ℕ :=
  if i.val < j then g i else min (min (capk (r i) - b i) (g i + room))
    (min (if e i = 0 then 9 - (b i + (b (i + 1) + g (i + 1))) else 9) (if e (i + 4) = 0 then 9 - (b i + (b (i + 4) + g (i + 4))) else 9))

/-- The branch in which `f i = g i` for `i < j` and `g i ≤ f i` for the others; `n = 5 - j` values are still to be chosen. -/
def node (r e a p q b h : Fin 5 → ℕ) (Hh D A : ℕ) : ℕ → ℕ → (Fin 5 → ℕ) → (Fin 5 → ℕ) → Bool
  | 0, _, g, u' => (!(all5 fun i => (g i).beq (u' i)) && dead p q a g 6 (fun _ => 0) (fun _ => S)) || leaf r e a p q b h g Hh D A
  | n + 1, j, g, u' =>
    !((sum g + A).ble (D + Hh)) ||
    force (up r e b g j (D + Hh - (sum g + A))) fun u =>
    !(all5 fun i => (g i).ble (u i)) || ((!(all5 fun i => (u i).beq (u' i)) && dead p q a u 6 (fun _ => 0) (fun _ => S)) ||
    allB (u (Fin.ofNat 5 j) + 1 - g (Fin.ofNat 5 j)) (g (Fin.ofNat 5 j)) fun v =>
      force (fun i => if i.val = j then v else g i) fun g' => node r e a p q b h Hh D A n (j + 1) g' u)

/-- All `f` for given `r, e, a`.  `Hh = 3T - 29 - ∑ (rᵢ - 1) = 15 - ∑ rᵢ`, `D = 13 - ∑ rᵢ + ∑ eᵢ`. -/
def chkA (r e a : Fin 5 → ℕ) : Bool :=
  !(all5 fun i => (e i + e (i + 4)).ble (r i)) || (!((sum a + sum r).ble 15) || (!((sum r).ble (13 + sum e)) ||
    force (fun i => r (i + 1) - e i) fun p => force (fun i => r (i + 4) - e (i + 4)) fun q => force (fun i => r i - e i - e (i + 4)) fun h =>
    seq (15 - sum r) fun Hh => seq (13 + sum e - sum r) fun D => seq (sum a) fun A =>
      force (fun i => p i + q i + a i + a (i + 4)) fun b =>
      force (fun i => 2 + max (p i) (q i) - b i) fun g =>
        node r e a p q b h Hh D A 5 0 g (fun _ => 99)))

/-- All rows with given `r 0`, `e`, `a`, in which `r 0` is the largest `r i` and `r 4 ≤ r 1`. -/
def chkR (r0 : ℕ) (e a : Fin 5 → ℕ) : Bool :=
  allB r0 1 fun r1 => !(Nat.blt 2 (r0 + r1)) || allB r0 1 fun r2 => !(Nat.blt 2 (r1 + r2)) || allB r0 1 fun r3 => !(Nat.blt 2 (r2 + r3)) ||
    allB r1 1 fun r4 => !(Nat.blt 2 (r3 + r4)) || (!(Nat.blt 2 (r4 + r0)) || chkA (tup r0 r1 r2 r3 r4) e a)

/-- `e` and `a` in one number, `∑ (eᵢ + aᵢ) 3ⁱ`: the digit `i` is 0, 1, 2 for `(eᵢ, aᵢ) = (0,0), (1,0), (1,1)`. -/
def dig (c : ℕ) (i : Fin 5) : ℕ := Nat.casesOn i.val c (fun n => Nat.casesOn n (c / 3) fun n => Nat.casesOn n (c / 9) fun n => Nat.casesOn n (c / 27) fun _ => c / 81) % 3

/-- The codes `lo ≤ c < lo + n`, for given `r 0`. -/
def part (r0 n lo : ℕ) : Bool :=
  allB n lo fun c => force (dig c) fun d => force (fun i => min 1 (d i)) fun e => force (fun i => d i - 1) fun a => chkR r0 e a

end ThirteenHoles.Check
