import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # The engine: definitions

At most `N` new rays are added to a fixed set of old rays with known colourings.  Each new ray has a *kind*: the set of its old neighbours (its support), for two or more of them the ray itself.
A *state* describes some of the new rays: a set of possible kinds for each, and some of the right angles between them.  `Conf.Ex`: some old colouring extends.
A *certificate* proves for a list of states that every system in one of them has an extension.  Each step proposes an old colouring and a set `I` of new rays with value 1; if this fails there is a reason,
and each possible reason gives a state with more known, which is impossible or lies in an earlier state of the list.  All sets are numbers (bit masks), so that the kernel can check a certificate. -/

namespace CaseTrees

/-- Evaluate `n` before it is used. -/
def fo {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) n
@[simp] theorem fo_eq {α : Type} (n : ℕ) (f : ℕ → α) : fo n f = f n := by cases n <;> rfl

/-! The kernel computes `Nat.land`, `Nat.shiftRight`, … on numerals directly; the notations would first be unfolded. -/

/-- Bit `i` of `n`. -/
def tb (n i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight n i) 1) 1
infixl:80 " TB " => tb
infixl:65 " +. " => Nat.add
infixl:70 " *. " => Nat.mul
infixl:65 " -. " => Nat.sub
infixl:70 " %. " => Nat.mod
infixl:76 " >>. " => Nat.shiftRight
infixl:60 " &. " => Nat.land
infixl:55 " |. " => Nat.lor
infixl:58 " ^. " => Nat.xor
infix:50 " =. " => Nat.beq

/-- `w` bits of `n` from bit `i` on. -/
def part (n i w : ℕ) : ℕ := Nat.mod (Nat.shiftRight n i) (Nat.pow 2 w)

/-- Tables of an old set.  `rows t` holds for each kind (256 bits each) the kinds allowed for a second new ray: `t = 0` not at a right angle, 1 at a right angle, 2 and with a common old neighbour, 3 not at a
right angle but with a common new neighbour, 4 a right angle and a common new neighbour, 5 no condition, 6 a common new neighbour. -/
structure Pat where
  rows : ℕ → ℕ
  /-- the old neighbours of each kind (256 bits each) -/
  sup : ℕ
  /-- for each old ray the kinds with this neighbour (256 bits each) -/
  has : ℕ
  /-- number of colourings -/
  nc : ℕ
  /-- 512 bits for each colouring: kinds without old neighbour of value 1; kinds with a base of two old rays, both 0 -/
  col : ℕ
  /-- 32 bits for each colouring: the old rays with value 0 -/
  zero : ℕ
  /-- width of a set of kinds in the list of states -/
  w : ℕ
  /-- may two rays of the second sort be at a right angle? -/
  clash : ℕ → Bool

namespace Pat
variable (P : Pat)
def row (t x : ℕ) : ℕ := part (P.rows t) (Nat.mul 256 x) 256
def su (x : ℕ) : ℕ := part P.sup (Nat.mul 256 x) 256
def ha (a : ℕ) : ℕ := part P.has (Nat.mul 256 a) 256
def free (c : ℕ) : ℕ := part P.col (Nat.mul 512 c) 256
def miss (c : ℕ) : ℕ := part P.col (Nat.add (Nat.mul 512 c) 256) 256
def zer (c : ℕ) : ℕ := part P.zero (Nat.mul 32 c) 32
end Pat

/-- What is used about the new rays `W`. -/
structure Conf (P : Pat) (W : Type) where
  H : W → W → Prop
  kind : W → ℕ
  lt : ∀ u, kind u < 254
  sym : ∀ {u v}, H u v → H v u
  irr : ∀ {u}, ¬H u u
  sq : ∀ {u v p q}, u ≠ v → H u p → H v p → H u q → H v q → p = q
  /-- two rays at a right angle share at most one old neighbour, -/
  one : ∀ {u v a b}, H u v → (P.su (kind u)) TB a = true → (P.su (kind v)) TB a = true → (P.su (kind u)) TB b = true → (P.su (kind v)) TB b = true → a = b
  /-- and then no new one -/
  alone : ∀ {u v w a}, H u v → (P.su (kind u)) TB a = true → (P.su (kind v)) TB a = true → H u w → H v w → False
  has : ∀ {u a}, (P.su (kind u)) TB a = true → a < 32 ∧ (P.ha a) TB (kind u) = true
  r0 : ∀ {u v}, u ≠ v → ¬H u v → (P.row 0 (kind u)) TB (kind v) = true
  r1 : ∀ {u v}, H u v → (P.row 1 (kind u)) TB (kind v) = true
  r2 : ∀ {u v a}, H u v → (P.su (kind u)) TB a = true → (P.su (kind v)) TB a = true → (P.row 2 (kind u)) TB (kind v) = true
  r3 : ∀ {u v w}, u ≠ v → ¬H u v → H u w → H v w → (P.row 3 (kind u)) TB (kind v) = true
  r4 : ∀ {u v w}, H u v → H u w → H v w → (P.row 4 (kind u)) TB (kind v) = true
  r5 : ∀ {u v}, u ≠ v → (P.row 5 (kind u)) TB (kind v) = true
  r6 : ∀ {u v w}, u ≠ v → H u w → H v w → (P.row 6 (kind u)) TB (kind v) = true
  clash : ∀ {u v c}, c < P.nc → P.clash c = false → H u v → (P.miss c) TB (kind u) = true → (P.miss c) TB (kind v) = true → False

/-- An old colouring `c` extends by the set `J` of new rays with value 1. -/
def Conf.Ex {P : Pat} {W : Type} (C : Conf P W) : Prop := ∃ c < P.nc, ∃ J : W → Prop, (∀ u v, J u → J v → ¬C.H u v) ∧ (∀ u, J u → (P.free c) TB (C.kind u) = true) ∧
  (∀ u v w, C.H u v → C.H u w → C.H v w → J u ∨ J v ∨ J w) ∧
  (∀ u v a, C.H u v → (P.su (C.kind u)) TB a = true → (P.su (C.kind v)) TB a = true → (P.zer c) TB a = true → J u ∨ J v) ∧
  ∀ u, (P.miss c) TB (C.kind u) = true → J u

/-- A state: possible kinds of the rays `0, 1, …`; bit `8 i + j` of `e1` and `e0`: at a right angle, not at a right angle; `(i, j, A)` in `M`: at a right angle, with a common old neighbour in `A`. -/
structure State where
  o : List ℕ
  e1 : ℕ
  e0 : ℕ
  M : List (ℕ × ℕ × ℕ)

/-- The rays `g 0, g 1, …` are as in `S`. -/
structure Weak {P : Pat} {W : Type} (C : Conf P W) (S : State) (g : ℕ → W) : Prop where
  inj : ∀ i j, i < S.o.length → j < S.o.length → g i = g j → i = j
  o : ∀ i, i < S.o.length → (S.o.getD i 0) TB (C.kind (g i)) = true
  e1 : ∀ i j, i < S.o.length → j < S.o.length → S.e1 TB (8 * i + j) = true → C.H (g i) (g j)
  e0 : ∀ i j, i < S.o.length → j < S.o.length → S.e0 TB (8 * i + j) = true → ¬C.H (g i) (g j)
  M : ∀ m ∈ S.M, C.H (g m.1) (g m.2.1) ∧ ∃ a, m.2.2 TB a = true ∧ (P.su (C.kind (g m.1))) TB a = true ∧ (P.su (C.kind (g m.2.1))) TB a = true

/-- The same, and the state says nothing about other numbers. -/
structure Fits {P : Pat} {W : Type} (C : Conf P W) (S : State) (g : ℕ → W) : Prop where
  inj : ∀ i j, i < S.o.length → j < S.o.length → g i = g j → i = j
  o : ∀ i, i < S.o.length → (S.o.getD i 0) TB (C.kind (g i)) = true
  e1 : ∀ i j, j < 8 → S.e1 TB (8 * i + j) = true → i < S.o.length ∧ j < S.o.length ∧ C.H (g i) (g j)
  e0 : ∀ i j, j < 8 → S.e0 TB (8 * i + j) = true → i < S.o.length ∧ j < S.o.length ∧ ¬C.H (g i) (g j)
  M : ∀ m ∈ S.M, m.1 < S.o.length ∧ m.2.1 < S.o.length ∧ C.H (g m.1) (g m.2.1) ∧ ∃ a, m.2.2 TB a = true ∧ (P.su (C.kind (g m.1))) TB a = true ∧ (P.su (C.kind (g m.2.1))) TB a = true

/-- Every system with at most `N` new rays, some of which are as in `S`, has an extension. -/
def Closed (P : Pat) (N : ℕ) (S : State) : Prop := ∀ (W : Type) [Fintype W] (C : Conf P W) (g : ℕ → W), Fintype.card W ≤ N → Weak C S g → C.Ex

/-! ### Operations on states -/

def upd : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | _ :: l, 0, v => v :: l
  | a :: l, i + 1, v => a :: upd l i v

def bit2 (i j : ℕ) : ℕ := Nat.pow 2 (8 *. i +. j) |. Nat.pow 2 (8 *. j +. i)

/-- Only kinds in `m` for the ray `i`; `none`: impossible. -/
def restrict (S : State) (i m : ℕ) : Option State := fo (S.o.getD i 0 &. m) fun v => bif v =. 0 then none else some { S with o := upd S.o i v }
def minus (a b : ℕ) : ℕ := a ^. (a &. b)
def adj (S : State) (i j : ℕ) : Option State := bif S.e0 TB (8 *. i +. j) then none else fo (S.e1 |. bit2 i j) fun e => some { S with e1 := e }
def nadj (S : State) (i j : ℕ) : Option State := bif S.e1 TB (8 *. i +. j) then none else fo (S.e0 |. bit2 i j) fun e => some { S with e0 := e }
/-- The ray `x`, or a further one if `x = k`: state and number of the ray. -/
def place (k : ℕ) (S : State) (x m : ℕ) : Option (State × ℕ) := bif x =. k then (bif m =. 0 then none else some (⟨S.o ++ [m], S.e1, S.e0, S.M⟩, S.o.length)) else (restrict S x m).map fun T => (T, x)

def addM : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → Option (List (ℕ × ℕ × ℕ))
  | [], i, j, A => some [(i, j, A)]
  | m :: l, i, j, A => bif (m.1 =. i && m.2.1 =. j) || (m.1 =. j && m.2.1 =. i) then fo (m.2.2 &. A) fun B => (bif B =. 0 then none else some ((m.1, m.2.1, B) :: l)) else (addM l i j A).map (m :: ·)

/-- `1` in each of 254 rows of 256 bits. -/
def ones : ℕ := Nat.div (Nat.pow 2 65024 -. 1) (Nat.pow 2 256 -. 1)
def full : ℕ := ones *. (Nat.pow 2 255 -. 1)
def tops : ℕ := ones *. Nat.pow 2 255
/-- The numbers `x < 254` of the rows of `R` that meet `b`, all at once: in each row a carry shows that the intersection is not empty, and `2 ^ 256 = 2` modulo `2 ^ 255 - 1` collects the carries. -/
def meet (R b : ℕ) : ℕ := Nat.mod (Nat.shiftRight (Nat.land (Nat.add (Nat.land (Nat.mul ones (Nat.mod b (Nat.pow 2 255))) R) full) tops) 255) (Nat.pow 2 255 -. 1)
/-- Kinds of a ray at a right angle to one in `b` with a common neighbour in `A`. -/
def joint (P : Pat) (b f : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun m acc => bif m =. 0 then acc else Nat.pow 2 256 -. 1)
  (fun _ ih m acc => bif m =. 0 then acc else fo (Nat.log2 m) fun a => fo (m ^. Nat.pow 2 a) fun m' => fo (P.ha a) fun h => fo (acc |. (meet (P.rows 2) (b &. h) &. h)) fun a' => ih m' a') f

def e (S : State) (i j : ℕ) : Bool := S.e1 TB (8 *. i +. j)
/-- May the table `t` be used for `i`, `j` (with the common new neighbour `w`)? -/
def allowed (S : State) (t i j w : ℕ) : Bool := match t with
  | 0 => S.e0 TB (8 *. i +. j)
  | 1 => e S i j
  | 3 => S.e0 TB (8 *. i +. j) && (Nat.blt w S.o.length && e S i w && e S j w)
  | 4 => e S i j && (Nat.blt w S.o.length && e S i w && e S j w)
  | 5 => true
  | 6 => Nat.blt w S.o.length && e S i w && e S j w
  | _ => false
def getM (S : State) (m d : ℕ) : ℕ × ℕ × ℕ := match d with
  | 0 => S.M.getD m (0, 0, 0)
  | _ => ((S.M.getD m (0, 0, 0)).2.1, (S.M.getD m (0, 0, 0)).1, (S.M.getD m (0, 0, 0)).2.2)
def setM (S : State) (m A : ℕ) : List (ℕ × ℕ × ℕ) := match S.M, m with
  | [], _ => []
  | x :: l, 0 => (x.1, x.2.1, A) :: l
  | x :: l, m + 1 => x :: setM { S with M := l } m A
def dist (a b : ℕ) : Bool := !(a =. b)

/-- One step with a state: `none` if the step is not allowed, `some none` if the state is impossible. -/
def step (P : Pat) (S : State) (op a b c d : ℕ) : Option (Option State) :=
  fo S.o.length fun k => bif Nat.ble 9 op then
    match op -. 9 with
    | 0 => bif Nat.blt a S.M.length && Nat.blt (getM S a b).1 k && Nat.blt (getM S a b).2.1 k then
        fo (meet P.has (S.o.getD (getM S a b).2.1 0) &. (getM S a b).2.2) fun A => some (restrict { S with M := setM S a A } (getM S a b).1 (meet P.sup A)) else none
    | 1 => bif Nat.blt a S.M.length && Nat.blt (getM S a b).1 k && Nat.blt (getM S a b).2.1 k then
        some (restrict S (getM S a b).1 (joint P (S.o.getD (getM S a b).2.1 0) 32 (getM S a b).2.2 0)) else none
    | 2 => bif Nat.blt a k && Nat.blt b k && Nat.blt c k && Nat.blt d k && dist a d && dist b c && e S a c && e S c d && e S d b then some (nadj S a b) else none
    | 3 => bif Nat.blt a k && Nat.blt b k && dist a b && (meet (P.rows 0) (S.o.getD b 0) &. S.o.getD a 0 =. 0) then some (adj S a b) else none
    | 4 => bif Nat.blt a k && Nat.blt b k && Nat.blt c k && Nat.blt d k && dist a b && dist c d && e S a c && e S b c && e S a d && e S b d then some none else none
    | 5 => bif Nat.blt a S.M.length && Nat.blt b k && Nat.blt (getM S a 0).1 k && Nat.blt (getM S a 0).2.1 k && e S (getM S a 0).1 b && e S (getM S a 0).2.1 b then some none else none
    | 6 => bif Nat.blt a k && Nat.blt b k && dist a b && (meet (P.rows 1) (S.o.getD b 0) &. S.o.getD a 0 =. 0) then some (nadj S a b) else none
    | _ => none
  else bif Nat.blt a k && Nat.blt b k && dist a b && allowed S (op -. 1) a b c then some (restrict S a (meet (P.rows (op -. 1)) (S.o.getD b 0))) else none

/-! ### Covering by an earlier state -/

def decodeM : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | f + 1, n => fo (n %. 16) fun i => fo ((n >>. 4) %. 16) fun j => fo ((n >>. 8) %. Nat.pow 2 32) fun A => fo (n >>. 40) fun n' => (i, j, A) :: decodeM f n'
def decodeO (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => fo (n %. Nat.pow 2 w) fun a => fo (n >>. w) fun n' => a :: decodeO w f n'
/-- A list of numbers as a tree: the last binary digit of the place says left or right. -/
inductive Bin
  | leaf (n : ℕ)
  | node (a b : Bin)
def Bin.get : Bin → ℕ → ℕ
  | .leaf n, _ => n
  | .node a b, r => bif r %. 2 =. 0 then fo (r >>. 1) a.get else fo (r >>. 1) b.get
/-- State number `r` of the list `L`: 1024 bits, 64 states in a leaf. -/
def decode (w : ℕ) (L : Bin) (r : ℕ) : State := fo ((L.get (r >>. 6) >>. (1024 *. (r %. 64))) %. Nat.pow 2 1024) fun n => fo (n %. 16) fun k => fo ((n >>. 4) %. 16) fun nm => fo ((n >>. 8) %. Nat.pow 2 64) fun e1 => fo ((n >>. 72) %. Nat.pow 2 64) fun e0 =>
  ⟨decodeO w k (n >>. (136 +. 40 *. nm)), e1, e0, decodeM nm (n >>. 136)⟩

def allM : List (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ → Bool) → Bool
  | [], _ => true
  | m :: l, f => f m && allM l f
def anyM : List (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ → Bool) → Bool
  | [], _ => false
  | m :: l, f => f m || anyM l f

/-- Row `i` of the comparison: the earlier rays `j < i`. -/
def rowOK (S B : State) (i x : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | y :: l, j => dist x y && (!e B i j || e S x y) && (!B.e0 TB (8 *. i +. j) || S.e0 TB (8 *. x +. y)) && (!e B j i || e S y x) && (!B.e0 TB (8 *. j +. i) || S.e0 TB (8 *. y +. x)) && fo (j +. 1) (rowOK S B i x l)
def coverO (S B : State) (k : ℕ) (f : List ℕ) : List ℕ → List ℕ → ℕ → Bool
  | [], [], _ => true
  | b :: o, x :: l, i => Nat.blt x k && (minus (S.o.getD x 0) b =. 0) && !(e B i i) && !(B.e0 TB (8 *. i +. i)) && rowOK S B i x (f.take i) 0 && fo (i +. 1) (coverO S B k f o l)
  | _, _, _ => false
/-- `S` lies in `B`, with ray `i` of `B` as ray `f i` of `S`. -/
def cover (S B : State) (f : List ℕ) : Bool := coverO S B S.o.length f B.o f 0 && allM B.M fun m => anyM S.M fun q =>
  (minus q.2.2 m.2.2 =. 0) && ((q.1 =. f.getD m.1 0 && q.2.1 =. f.getD m.2.1 0) || (q.2.1 =. f.getD m.1 0 && q.1 =. f.getD m.2.1 0))

def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => fo (n %. 16) fun a => fo (n >>. 4) fun n' => a :: digits f n'

/-- Read steps (hexadecimal digits of `n`) until the state is impossible or covered by a state with a number below `r`; the rest of `n` is returned. -/
def kid (P : Pat) (L : Bin) (r : ℕ) : ℕ → State → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, S, n => fo (n %. 16) fun op => bif op =. 0 then
      fo (n >>. 4 %. Nat.pow 2 16) fun q => bif Nat.blt q r then (match decode P.w L q with | B => fo B.o.length fun k => bif cover S B (digits k (n >>. 20)) then some (n >>. (20 +. 4 *. k)) else none) else none
    else fo (n >>. 4 %. 16) fun a => fo (n >>. 8 %. 16) fun b => fo (n >>. 12 %. 16) fun c => fo (n >>. 16 %. 16) fun d => match step P S op a b c d with
      | none => none
      | some none => some (n >>. 20)
      | some (some T) => fo (n >>. 20) (kid P L r f T)

/-! ### The reasons -/

/-- `t` for all members of a list; the certificate is passed on. -/
def each {α : Type} (t : α → ℕ → Option ℕ) : List α → ℕ → Option ℕ
  | [], n => some n
  | a :: l, n => match t a n with
    | none => none
    | some n' => fo n' (each t l)
def pairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairs l
def triples : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => []
  | a :: l => (pairs l).map (fun b => (a, b)) ++ triples l

/-- Only bits `8 i + j` with `i, j < k`. -/
def inside (k : ℕ) (E : ℕ) : Bool := E =. 0 || (Nat.shiftRight E 64 =. 0 && (List.range 64).all fun b => !(E TB b) || (Nat.blt (Nat.div b 8) k && Nat.blt (Nat.mod b 8) k))

section
variable (P : Pat) (N : ℕ) (L : Bin) (r : ℕ)
def fuel : ℕ := 40
def kid' (S : Option State) (n : ℕ) : Option ℕ := match S with
  | none => some n
  | some S => kid P L r fuel S n

/-- A ray of `I` with a neighbour of value 1. -/
def stage1 (c : ℕ) : List ℕ → State → ℕ → Option (State × ℕ)
  | [], S, n => some (S, n)
  | i :: l, S, n => match kid' P L r (restrict S i (minus (S.o.getD i 0) (P.free c))) n with
    | none => none
    | some n' => fo n' fun n' => match restrict S i (P.free c) with
      | none => none
      | some T => stage1 c l T n'
/-- Two rays of `I` at a right angle. -/
def stage2 : List (ℕ × ℕ) → State → ℕ → Option (State × ℕ)
  | [], S, n => some (S, n)
  | (i, j) :: l, S, n => match kid' P L r (adj S i j) n with
    | none => none
    | some n' => fo n' fun n' => match nadj S i j with
      | none => none
      | some T => stage2 l T n'

def new1 (k : ℕ) : List ℕ := bif Nat.blt k N then [k] else []
def two (k : ℕ) (O : List ℕ) : List (ℕ × ℕ) := pairs O ++ (bif Nat.blt k N then O.map (fun x => (x, k)) else []) ++ (bif Nat.blt (k +. 1) N then [(k, k)] else [])
def three (k : ℕ) (O : List ℕ) : List (ℕ × ℕ × ℕ) := triples O ++ (bif Nat.blt k N then (pairs O).map (fun p => (p.1, p.2, k)) else []) ++ (bif Nat.blt (k +. 1) N then O.map (fun x => (x, k, k)) else []) ++
  (bif Nat.blt (k +. 2) N then [(k, k, k)] else [])

/-- The rays `x`, `y` with kinds in `m`, at a right angle. -/
def edge2 (k : ℕ) (S : State) (m x y : ℕ) : Option (State × ℕ × ℕ) := match place k S x m with
  | none => none
  | some (S1, a) => match place k S1 y m with
    | none => none
    | some (S2, b) => (adj S2 a b).map fun T => (T, a, b)
/-- A missed ray outside `I`: it has a neighbour of value 1, or is at a right angle to a member of `I`. -/
def reasonC (k : ℕ) (I : List ℕ) (S : State) (m b : ℕ) (x n : ℕ) : Option ℕ := match kid' P L r ((place k S x b).map Prod.fst) n with
  | none => none
  | some n' => match place k S x m with
    | none => some n'
    | some (S1, a) => fo n' (each (fun v => kid' P L r (adj S1 a v)) I)
def reasonB (k : ℕ) (S : State) (m A : ℕ) (p : ℕ × ℕ) (n : ℕ) : Option ℕ := match edge2 k S m p.1 p.2 with
  | none => some n
  | some (T, a, b) => match addM T.M a b A with
    | none => some n
    | some M => kid P L r fuel { T with M := M } n
def reasonF (k : ℕ) (S : State) (m : ℕ) (p : ℕ × ℕ) (n : ℕ) : Option ℕ := kid' P L r ((edge2 k S m p.1 p.2).map Prod.fst) n
def reasonA (k : ℕ) (S : State) (m : ℕ) (p : ℕ × ℕ × ℕ) (n : ℕ) : Option ℕ := match edge2 k S m p.1 p.2.1 with
  | none => some n
  | some (T, a, b) => match place k T p.2.2 m with
    | none => some n
    | some (T, z) => match adj T a z with
      | none => some n
      | some T => kid' P L r (adj T b z) n

/-- State number `r` is closed, by the certificate `n`. -/
def check (n : ℕ) : Bool := match decode P.w L r with
  | S => fo S.o.length fun k => fo (n %. 256) fun c => fo (n >>. 8 %. 256) fun I =>
    match (List.range k).filter (fun i => I TB i), (List.range k).filter (fun i => !I TB i) with
    | I, O => Nat.blt c P.nc && inside k S.e1 && inside k S.e0 && (allM S.M fun m => Nat.blt m.1 k && Nat.blt m.2.1 k) && match stage1 P L r c I S (n >>. 16) with
      | none => false
      | some (S, n) => match stage2 P L r (pairs I) S n with
        | none => false
        | some (S, n) => fo (P.miss c) fun m => fo (Nat.pow 2 256 -. 1 -. m) fun nm => match each (reasonC P L r k I S m (minus m (P.free c))) (O ++ new1 N k) n with
          | none => false
          | some n => match (bif P.clash c then each (reasonF P L r k S m) (two N k O) n else some n) with
            | none => false
            | some n => match each (reasonB P L r k S nm (P.zer c)) (two N k O) n with
              | none => false
              | some n => match each (reasonA P L r k S nm) (three N k O) n with
                | none => false
                | some _ => true
end

/-- States number `r`, `r + 1`, …: in `n` each certificate comes after its length (16 bits; in digits). -/
def checks (P : Pat) (N : ℕ) (L : Bin) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, r, n => fo (4 *. (n %. Nat.pow 2 16)) fun l => check P N L r (n >>. 16 %. Nat.pow 2 l) && fo (r +. 1) fun r' => fo (n >>. (16 +. l)) fun n' => checks P N L f r' n'

end CaseTrees
