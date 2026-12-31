import BalancedCuts.Basics
import EightOutsiders.Main
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# At most one copy of the thirteen rays: definitions and named inputs (math-model 049zze, 049zzf)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.

All rays of space are one family: `Ray` is the set of all lines through 0, `Projectivization.rep` chooses a vector on each.  A finite system of rays is a `Finset Ray`.  From `BowTies` and `BalancedCuts`:
`Orth rep p q` (a right angle), `Base rep p q r`, `Covered rep S v` (some base of rays of `S` contains `v`), `IsColouring rep S c` (`c` is the set of the ones of a KS colouring of `S`),
`LowDegree rep S v` (at most two rays of `S` at a right angle to `v`).
-/

open TriangleRules BowTies BalancedCuts
open scoped LinearAlgebra.Projectivization

namespace OneCopy

/-- All lines through 0. -/
abbrev Ray := ℙ ℝ E

/-- A vector on each line. -/
noncomputable abbrev rep : Ray → E := Projectivization.rep

/-- Some KS colouring of `S` exists. -/
def Colourable (S : Finset Ray) : Prop := ∃ c, IsColouring rep S c

/-! ### Coordinates `a + b √2` -/

/-- The number `a + b √2` with whole `a`, `b`. -/
@[ext] structure Num where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Num
def add (x y : Num) : Num := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Num) : Num := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Num) : Num := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
noncomputable def val (x : Num) : ℝ := x.a + x.b * Real.sqrt 2
end Num

/-- A vector with such coordinates. -/
abbrev Vec := Num × Num × Num

/-- The vector with whole coordinates. -/
def whole (z : ℤ × ℤ × ℤ) : Vec := (⟨z.1, 0⟩, ⟨z.2.1, 0⟩, ⟨z.2.2, 0⟩)

def dot (v w : Vec) : Num := ((v.1.mul w.1).add (v.2.1.mul w.2.1)).add (v.2.2.mul w.2.2)

def cross (v w : Vec) : Vec := ((v.2.1.mul w.2.2).sub (v.2.2.mul w.2.1), (v.2.2.mul w.1).sub (v.1.mul w.2.2), (v.1.mul w.2.1).sub (v.2.1.mul w.1))

noncomputable def vec (v : Vec) : E := !₂[v.1.val, v.2.1.val, v.2.2.val]

open Classical in
/-- The line through `U v`, for an orthogonal map `U`: `v` are the coordinates in the frame of `U`. -/
noncomputable def pt (U : E ≃ₗᵢ[ℝ] E) (v : Vec) : Ray := if h : U (vec v) ≠ 0 then Projectivization.mk ℝ (U (vec v)) h else Projectivization.mk ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)

/-! ### The thirteen rays -/

/-- The four body diagonals. -/
def bodyV : List Vec := [(1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)].map whole

/-- **Y**: the thirteen Yu–Oh rays. -/
def YV : List Vec := [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0), (1, -1, 0)].map whole ++ bodyV

/-- **C**: the twelve signed permutations of `(1,1,2)`. -/
def CV : List Vec := [(1, 1, 2), (1, 1, -2), (1, -1, 2), (-1, 1, 2), (1, 2, 1), (1, -2, 1), (1, 2, -1), (-1, 2, 1), (2, 1, 1), (-2, 1, 1), (2, 1, -1), (2, -1, 1)].map whole

/-- The twenty-four signed permutations of `(1,2,3)`. -/
def LV : List Vec := [(1, 2, 3), (-1, 2, 3), (1, -2, 3), (1, 2, -3), (1, 3, 2), (-1, 3, 2), (1, -3, 2), (1, 3, -2), (2, 1, 3), (-2, 1, 3), (2, -1, 3), (2, 1, -3),
  (2, 3, 1), (-2, 3, 1), (2, -3, 1), (2, 3, -1), (3, 1, 2), (-3, 1, 2), (3, -1, 2), (3, 1, -2), (3, 2, 1), (-3, 2, 1), (3, -2, 1), (3, 2, -1)].map whole

open Classical in
/-- The rays with the coordinates `L` in the frame of `U`. -/
noncomputable def rays (U : E ≃ₗᵢ[ℝ] E) (L : List Vec) : Finset Ray := L.toFinset.image (pt U)

/-- **The copy of Yu and Oh's thirteen rays** in the frame of `U`. -/
noncomputable def copy (U : E ≃ₗᵢ[ℝ] E) : Finset Ray := rays U YV

/-- `Z = Y ∪ C` in the frame of `U`. -/
noncomputable def big (U : E ≃ₗᵢ[ℝ] E) : Finset Ray := rays U (YV ++ CV)

/-- **The first description**: a coincidence `a` of `Z_A` and `Z_B`, and a right angle between `p` in `Z_A` and `q` in `Z_B`, both different from `a`. -/
def First (U V : E ≃ₗᵢ[ℝ] E) : Prop := ∃ a ∈ big U, a ∈ big V ∧ ∃ p ∈ big U, ∃ q ∈ big V, Orth rep p q ∧ p ≠ a ∧ q ≠ a

/-- **The second description**: a common signed permutation `r` of `(1,2,3)`, and `p` in `C_A` and a body `q` of `B` with `p, q, r` pairwise at right angles. -/
def Second (U V : E ≃ₗᵢ[ℝ] E) : Prop := ∃ r ∈ rays U LV, r ∈ rays V LV ∧ ∃ p ∈ rays U CV, ∃ q ∈ rays V bodyV, Orth rep p q ∧ Orth rep p r ∧ Orth rep q r

/-! ### Two copies: loose bodies, common normals, closure -/

open Classical in
/-- The body diagonals of `A` and of `B` in no base of `W`. -/
noncomputable def loose (U V : E ≃ₗᵢ[ℝ] E) (W : Finset Ray) : Finset Ray := (rays U bodyV ∪ rays V bodyV).filter fun p => ¬Covered rep W p

open Classical in
/-- **S**: the common normals, outside the two copies, of two different bodies that are loose in the union. -/
def Common (U V : E ≃ₗᵢ[ℝ] E) (r : Ray) : Prop := r ∉ copy U ∪ copy V ∧ ∃ p ∈ loose U V (copy U ∪ copy V), ∃ q ∈ loose U V (copy U ∪ copy V), p ≠ q ∧ Orth rep r p ∧ Orth rep r q

/-- `Q` is closed: the common normal of two rays of `Q` at a right angle is in `Q`. -/
def Closed (Q : Set Ray) : Prop := ∀ r, ∀ a ∈ Q, ∀ b ∈ Q, Base rep r a b → r ∈ Q

/-- `Q` is the closure of `W`: what one gets by adding, again and again, common normals of two rays at a right angle. -/
structure IsClosure (W Q : Finset Ray) : Prop where
  sub : W ⊆ Q
  closed : Closed Q
  least : ∀ Q' : Set Ray, (W : Set Ray) ⊆ Q' → Closed Q' → (Q : Set Ray) ⊆ Q'

/-- `x` is **anchored**: at a right angle to a ray of `Q` other than `p`. -/
def Anchored (Q : Finset Ray) (p x : Ray) : Prop := ∃ q ∈ Q, q ≠ p ∧ Orth rep x q

/-- `x, y` is a **pair at `p`** outside `Q`. -/
structure PairAt (Q : Finset Ray) (p x y : Ray) : Prop where
  base : Base rep p x y
  left : x ∉ Q
  right : y ∉ Q

/-! ### The final position -/

/-- `2 R v` for the matrix `R` of 049zze. -/
def turn (z : ℤ × ℤ × ℤ) : Vec := (⟨z.2.1 - z.2.2, -z.1⟩, ⟨-z.2.1 + z.2.2, -z.1⟩, ⟨0, z.2.1 + z.2.2⟩)

/-- The coordinates of the bodies of the copy `R Y`. -/
def bodyR : List Vec := [(1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)].map turn

/-- The coordinates of the copy `R Y`. -/
def YR : List Vec := [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0), (1, -1, 0)].map turn ++ bodyR

/-- **The one position that is left**: in some orthogonal frame one of the copies is `Y` and the other is `R Y`. -/
def Final (U V : E ≃ₗᵢ[ℝ] E) : Prop := ∃ g : E ≃ₗᵢ[ℝ] E, copy U = rays g YV ∧ copy V = rays g YR ∨ copy V = rays g YV ∧ copy U = rays g YR

/-! ### Units (049zze, section 4, and 049zzf, section 1) -/

/-- **`M` consists of at most `k` units**: pairs `a p, b p` at some `p` in `F`, disjoint for different `p`, and single rays.  (A pair is one unit, so the number of units is `|M| - |P|`.) -/
def Units (F M : Finset Ray) (k : ℕ) : Prop := ∃ P ⊆ F, ∃ a b : Ray → Ray, (∀ p ∈ P, Base rep p (a p) (b p) ∧ a p ∈ M ∧ b p ∈ M) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → a p ≠ a q ∧ a p ≠ b q ∧ b p ≠ b q) ∧ M.card ≤ k + P.card

open Classical in
/-- Any at most `s` rays of `Q ∪ D` can be zero together. -/
def Omits (Q D : Finset Ray) (s : ℕ) : Prop := ∀ O ⊆ Q ∪ D, O.card ≤ s → ∃ c, IsColouring rep (Q ∪ D : Finset Ray) c ∧ ∀ v ∈ O, v ∉ c

/-- **`M` is generated from `Q`**: every set that contains `Q` and each ray of `M` with two different neighbours in the set contains `M`. -/
def Generated (Q M : Finset Ray) : Prop := ∀ T : Set Ray, (Q : Set Ray) ⊆ T → (∀ m ∈ M, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Orth rep m a → Orth rep m b → m ∈ T) → (M : Set Ray) ⊆ T

/-- The right angles make `M` connected. -/
def Connected (M : Finset Ray) : Prop := ∀ T ⊆ M, T.Nonempty → T ≠ M → ∃ a ∈ T, ∃ b ∈ M, b ∉ T ∧ Orth rep a b

open Classical in
/-- **A component** (049zzf, section 3; only used in the proofs): outside `Q`, not empty, connected, generated from `Q`, at most `k` units; in `Q ∪ M` every ray of `M` is in a base and has degree at least three. -/
structure Component (Q F M : Finset Ray) (k : ℕ) : Prop where
  outside : Disjoint Q M
  nonempty : M.Nonempty
  connected : Connected M
  generated : Generated Q M
  units : Units F M k
  covered : ∀ v ∈ M, Covered rep (Q ∪ M) v
  degree : ∀ v ∈ M, ¬LowDegree rep (Q ∪ M) v

/-! ### Computer results, only ever hypotheses -/

open Classical in
/-- **The tests of `two_yu_oh.py` for one spare position** (`s = 1`): `Q` with a pair at a loose body, both rays anchored. -/
def TestsOne (Q F : Finset Ray) : Prop := ∀ p ∈ F, ∀ x y, PairAt Q p x y → Anchored Q p x → Anchored Q p y → Colourable (Q ∪ {x, y})

open Classical in
/-- **The tests for two spare positions** (`s = 2`): `Q` with a pair at any ray of `Q`, both anchored; with a pair at a loose body and the common normal of one of its rays and an anchor; with two pairs at
different loose bodies, each with an anchored ray. -/
structure TestsTwo (Q F : Finset Ray) : Prop where
  pair : ∀ p ∈ Q, ∀ x y, PairAt Q p x y → Anchored Q p x → Anchored Q p y → Colourable (Q ∪ {x, y})
  three : ∀ p ∈ F, ∀ x y z, PairAt Q p x y → ∀ q ∈ Q, q ≠ p → Base rep q x z → z ∉ Q → Colourable (Q ∪ {x, y, z})
  four : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ x y u v, PairAt Q p x y → PairAt Q q u v → Anchored Q p x → Anchored Q q u → x ≠ u → x ≠ v → y ≠ u → y ≠ v → Colourable (Q ∪ {x, y, u, v})

/-! ### The listed matrices of `two_yu_oh.py` -/

/-- Three coordinates. -/
def cz (z : ℤ × ℤ × ℤ) : Fin 3 → ℤ := ![z.1, z.2.1, z.2.2]

def crossZ (v w : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (v.2.1 * w.2.2 - v.2.2 * w.2.1, v.2.2 * w.1 - v.1 * w.2.2, v.1 * w.2.1 - v.2.1 * w.1)

/-- The pairs of an aligned ray `z` and a contact ray `p` (the list `choices`): one `z` of each length, `p` up to the symmetries of the cube that fix `z`. -/
def choices : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := [((0, 0, 1), (0, 1, -1)), ((0, 0, 1), (0, 1, 0)), ((0, 0, 1), (1, -1, -1)), ((0, 0, 1), (1, -1, 0)), ((0, 0, 1), (1, -2, -1)), ((0, 0, 1), (1, -1, -2)),
  ((0, 1, 1), (0, 0, 1)), ((0, 1, 1), (0, 1, -1)), ((0, 1, 1), (1, -1, -1)), ((0, 1, 1), (1, -1, 0)), ((0, 1, 1), (1, -1, 1)), ((0, 1, 1), (1, 0, 0)), ((0, 1, 1), (1, -2, -1)), ((0, 1, 1), (1, -2, 1)),
  ((0, 1, 1), (2, -1, -1)), ((0, 1, 1), (2, -1, 1)), ((1, 1, 1), (0, 0, 1)), ((1, 1, 1), (0, 1, -1)), ((1, 1, 1), (0, 1, 1)), ((1, 1, 1), (1, -1, -1)), ((1, 1, 1), (1, -2, -1)), ((1, 1, 1), (1, -2, 1)),
  ((1, 1, 1), (1, 1, 2)), ((1, 1, 2), (0, 0, 1)), ((1, 1, 2), (0, 1, -1)), ((1, 1, 2), (0, 1, 0)), ((1, 1, 2), (0, 1, 1)), ((1, 1, 2), (1, -1, -1)), ((1, 1, 2), (1, -1, 0)), ((1, 1, 2), (1, 1, -1)),
  ((1, 1, 2), (1, 1, 0)), ((1, 1, 2), (1, 1, 1)), ((1, 1, 2), (1, -2, -1)), ((1, 1, 2), (1, -2, 1)), ((1, 1, 2), (1, -1, -2)), ((1, 1, 2), (1, 1, -2)), ((1, 1, 2), (1, 2, -1)), ((1, 1, 2), (1, 2, 1))]

/-- The matrix of an orthogonal map. -/
noncomputable def mat (V : E ≃ₗᵢ[ℝ] E) (i j : Fin 3) : ℝ := V (EuclideanSpace.single j 1) i

/-- **The matrix `L` of 049zze, section 2**, with `L v = z` and `p ⊥ L q`: `s` is the square root `±√(aμ/(b²λ) - a r²)`, `ε` the orientation. -/
noncomputable def formula (z p v q : ℤ × ℤ × ℤ) (s ε : ℝ) (i j : Fin 3) : ℝ :=
  let a : ℝ := Interval.dotZ z z
  let d : ℝ := Interval.dotZ z p
  let b : ℝ := Interval.dotZ v v
  let e : ℝ := Interval.dotZ v q
  let l : ℝ := a * Interval.dotZ p p - d ^ 2
  let m : ℝ := b * Interval.dotZ q q - e ^ 2
  let r : ℝ := -d * e / (b * l)
  let u : ℝ := a * cz p i - d * cz z i
  let n : ℝ := cz (crossZ z p) i
  cz z i * cz v j / b + (r * u + s * n) * (b * cz q j - e * cz v j) / m + ε * √(b / a) * (a * r * n - s * u) * cz (crossZ v q) j / m

/-- `V` is, up to the scale `√(b/a)`, the matrix of `z, p, v, q` for one of the signs of the root and one orientation. -/
def FromPair (z p v q : ℤ × ℤ × ℤ) (V : E ≃ₗᵢ[ℝ] E) : Prop := ∃ s ε : ℝ,
  s ^ 2 = (Interval.dotZ z z : ℝ) * (Interval.dotZ v v * Interval.dotZ q q - Interval.dotZ v q ^ 2) / (Interval.dotZ v v ^ 2 * (Interval.dotZ z z * Interval.dotZ p p - Interval.dotZ z p ^ 2)) -
    Interval.dotZ z z * (-(Interval.dotZ z p : ℝ) * Interval.dotZ v q / (Interval.dotZ v v * (Interval.dotZ z z * Interval.dotZ p p - Interval.dotZ z p ^ 2))) ^ 2 ∧
  (ε = 1 ∨ ε = -1) ∧ ∀ i j, mat V i j = √((Interval.dotZ v v : ℝ) / Interval.dotZ z z) * formula z p v q s ε i j

/-- **The matrices that the program makes**: for two members of the list `choices` (in the order of the list), and for the one pair of the second description. -/
def Listed (V : E ≃ₗᵢ[ℝ] E) : Prop := (∃ i j : Fin choices.length, i ≤ j ∧ FromPair choices[i].1 choices[i].2 choices[j].1 choices[j].2 V) ∨ FromPair (1, 2, 3) (1, -2, 1) (1, 2, 3) (1, 1, -1) V

/-- Equal absolute values of the entries, up to the order of rows and columns and up to transposition (the function `key`). -/
def Alike (M N : Fin 3 → Fin 3 → ℝ) : Prop := ∃ σ τ : Equiv.Perm (Fin 3), (∀ i j, |M i j| = |N (σ i) (τ j)|) ∨ ∀ i j, |M i j| = |N (τ j) (σ i)|

/-- **The matrix `R`.** -/
noncomputable def matR : Fin 3 → Fin 3 → ℝ := ![![-√2 / 2, 1 / 2, -1 / 2], ![-√2 / 2, -1 / 2, 1 / 2], ![0, √2 / 2, √2 / 2]]

/-- The copy `Y` itself. -/
noncomputable abbrev base : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.refl ℝ E

open Classical in
/-- The bodies that are still loose with `J` by the rule of the program (`reduce`): no base with one member of `J` and one ray of the copies, none with two members of `J`. -/
noncomputable def left (U V : E ≃ₗᵢ[ℝ] E) (J : Finset Ray) : Finset Ray :=
  (loose U V (copy U ∪ copy V)).filter fun p => ¬((∃ r ∈ J, ∃ w ∈ copy U ∪ copy V, Base rep p r w) ∨ ∃ r ∈ J, ∃ r' ∈ J, Base rep p r r')

open Classical in
/-- **The tests of `two_yu_oh.py` for one matrix `V`** (049zze, sections 3 and 4), copies `Y` and `V Y`.  `J`: common normals `S` that the walk of the program does not prune (no part `J'` of `J` leaves more
than twice as many loose bodies as there are positions); `W = A ∪ B ∪ J` and `k = 31 - |W| - |F'| ≥ 0`, `F'` the bodies left.
* `k = 0`: `W` with all common normals of a member of `F'` and a ray of `W` has a KS colouring (so have its subsets);
* `k ≥ 1`: the closure `Q` of `W` is finite and has a KS colouring; the tests for one (`k = 1`) or two (`k ≥ 2`) spare positions succeed;
* `k ≥ 3` occurs only for a matrix with the absolute values of `R`. -/
def Tests (V : E ≃ₗᵢ[ℝ] E) : Prop := ∀ J : Finset Ray, (∀ r ∈ J, Common base V r) → (∀ J' ⊆ J, J'.card + ((left base V J').card + 1) / 2 ≤ 31 - (copy base ∪ copy V).card) →
  ∀ W k, W = copy base ∪ copy V ∪ J → W.card + (left base V J).card + k = 31 →
  (k = 0 → ∀ X : Finset Ray, (∀ r ∈ X, r ∈ W ∨ ∃ p ∈ left base V J, ∃ w ∈ W, Base rep r p w) → Colourable X) ∧
  (1 ≤ k → ∃ Q, IsClosure W Q ∧ Colourable Q ∧ (k = 1 → TestsOne Q (left base V J)) ∧ (2 ≤ k → TestsTwo Q (left base V J))) ∧ (3 ≤ k → Alike (mat V) matR)

/-- **What `two_yu_oh.py` shows**: every listed matrix has the absolute values of a listed matrix (the one that is kept) which gives the same copy or passes the tests. -/
def Positions : Prop := ∀ V, Listed V → ∃ V', Listed V' ∧ Alike (mat V) (mat V') ∧ (copy base = copy V' ∨ Tests V')

open Classical in
/-- **The omission tests of `two_yu_dense.py`** (049zzf, section 2): `Q` alone and with a pair at a loose body: any two rays can be zero; with a pair at any ray of `Q`, with two pairs, with a pair and the common
normal of one of its rays and an anchor, with a pair and the pair at another loose body that touches it: any ray can be zero.  Always a ray of the (first) pair is anchored. -/
structure OmitTests (Q F : Finset Ray) : Prop where
  none : Omits Q ∅ 2
  loose : ∀ p ∈ F, ∀ x y, PairAt Q p x y → Anchored Q p x → Omits Q {x, y} 2
  pair : ∀ p ∈ Q, ∀ x y, PairAt Q p x y → Anchored Q p x → Omits Q {x, y} 1
  two : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ x y u v, PairAt Q p x y → PairAt Q q u v → Anchored Q p x → Anchored Q q u → x ≠ u → x ≠ v → y ≠ u → y ≠ v → Omits Q {x, y, u, v} 1
  three : ∀ p ∈ F, ∀ x y z, PairAt Q p x y → ∀ q ∈ Q, q ≠ p → Base rep q x z → z ∉ Q → Omits Q {x, y, z} 1
  touch : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ x y u v, PairAt Q p x y → PairAt Q q u v → Anchored Q p x ∨ Anchored Q p y → Orth rep x u → x ≠ u → x ≠ v → y ≠ u → y ≠ v → Omits Q {x, y, u, v} 1

/-! ### The search `two_yu_dense.cpp` -/

/-- The state of the search: the rays `V[0..len)`, the loose bodies in use, the number of units. -/
structure State where
  rays : Finset Ray
  used : Finset Ray
  cost : ℕ

open Classical in
/-- **`put`**: append `x` alone, or with its mate as a pair at a loose body that is not in use.  The option says which. -/
inductive Put (F : Finset Ray) (s : State) (x : Ray) : Option Ray → State → Prop
  | one : x ∉ s.rays → Put F s x none ⟨insert x s.rays, s.used, s.cost + 1⟩
  | two (p y : Ray) : p ∈ F → p ∉ s.used → Base rep p x y → x ∉ s.rays → y ∉ s.rays → Put F s x (some p) ⟨insert x (insert y s.rays), insert p s.used, s.cost + 1⟩

/-- `x` and `i` have a common neighbour in `Q`: the edge is mixed. -/
def Mixed (Q : Finset Ray) (i x : Ray) : Prop := ∃ q ∈ Q, Orth rep q i ∧ Orth rep q x

/-- **`adjacent i loose`**: a unit whose first ray `x` touches `i`.  A pair at `p`; a single ray with a mixed edge; if `l` holds a single ray with a neighbour in `Q` and an edge that is not mixed. -/
inductive Adjacent (Q F : Finset Ray) (s : State) (i : Ray) (l : Prop) : Ray → Option Ray → State → Prop
  | pair (p x : Ray) (t : State) : ¬Orth rep i p → Orth rep i x → x ∉ Q → Put F s x (some p) t → Adjacent Q F s i l x (some p) t
  | mixed (x : Ray) (t : State) : Orth rep i x → Mixed Q i x → Put F s x none t → Adjacent Q F s i l x none t
  | plain (q x : Ray) (t : State) : l → q ∈ Q → ¬Orth rep q i → Orth rep q x → Orth rep i x → x ∉ Q → ¬Mixed Q i x → Put F s x none t → Adjacent Q F s i l x none t

/-- **The start**: a common normal of two rays of `Q`, outside `Q`, alone or in a pair. -/
def Seed (Q F : Finset Ray) (x : Ray) (o : Option Ray) (s : State) : Prop := x ∉ Q ∧ (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ Orth rep x a ∧ Orth rep x b) ∧ Put F ⟨∅, ∅, 0⟩ x o s

open Classical in
/-- **The recursion `mixed`** with budget `B`: the states with the single rays that wait for a mixed edge. -/
inductive MixedAt (Q F : Finset Ray) (B : ℕ) : State → Finset Ray → Prop
  | single (x : Ray) (s : State) : Seed Q F x none s → MixedAt Q F B s {x}
  | pair (x p : Ray) (s : State) : Seed Q F x (some p) s → MixedAt Q F B s ∅
  | step (s t : State) (w w' : Finset Ray) (i x : Ray) (o : Option Ray) : MixedAt Q F B s w → s.cost ≠ B → i ∈ s.rays → (w.erase i).card < B - s.cost → Adjacent Q F s i (w.card + 2 ≤ B - s.cost) x o t →
      (Mixed Q i x ∧ w' = w.erase i ∨ ¬Mixed Q i x ∧ (o = none ∧ w' = insert x w ∨ o ≠ none ∧ w' = w)) → w'.card ≤ B - t.cost → MixedAt Q F B t w'

/-- **The calls of `triangle i`** in `start`: from the root, or (budget four) from a unit reached from the root, with a mixed edge if the root is a single ray. -/
inductive Begin (Q F : Finset Ray) (B : ℕ) : State → Ray → Prop
  | root (x i : Ray) (o : Option Ray) (s : State) : Seed Q F x o s → i ∈ s.rays → Begin Q F B s i
  | next (x i y j : Ray) (o o' : Option Ray) (s t : State) : 4 ≤ B → Seed Q F x o s → i ∈ s.rays → Adjacent Q F s i (o ≠ none) y o' t → (o = none → Mixed Q i y) → j ∈ t.rays → j ∉ s.rays → Begin Q F B t j

/-- **`triangle i`**: a second ray `j`, and the common normal of `i` and `j`, alone or in a pair. -/
def Triangle (Q F : Finset Ray) (B : ℕ) (u : State) : Prop := ∃ s i j x o o' t, Begin Q F B s i ∧ Adjacent Q F s i True j o t ∧ ¬Mixed Q i j ∧ Orth rep x i ∧ Orth rep x j ∧ Put F t x o' u

/-- **The states for which `check` is called.** -/
inductive Visited (Q F : Finset Ray) (B : ℕ) : State → Prop
  | mixed (s : State) : MixedAt Q F B s ∅ → Visited Q F B s
  | pure (s : State) : Triangle Q F B s → Visited Q F B s
  | fourth (s t : State) (i x : Ray) (o : Option Ray) : Triangle Q F B s → s.cost < B → i ∈ s.rays → Adjacent Q F s i False x o t → Visited Q F B t

open Classical in
/-- The filter of `check`: every new ray is in a base and has degree at least three. -/
def Passes (Q : Finset Ray) (s : State) : Prop := (∀ v ∈ s.rays, Covered rep (Q ∪ s.rays) v) ∧ ∀ v ∈ s.rays, ¬LowDegree rep (Q ∪ s.rays) v

open Classical in
/-- **The assertions of `two_yu_dense.cpp`** with budget `B`: a visited state that passes the filter does not have one unit, and a KS colouring of `Q` extends; for two such states of two units one KS colouring of
`Q` extends over both. -/
structure SearchOutput (Q F : Finset Ray) (B : ℕ) : Prop where
  one : ∀ s, Visited Q F B s → Passes Q s → s.cost ≠ 1
  extends_ : ∀ s, Visited Q F B s → Passes Q s → Colourable (Q ∪ s.rays)
  both : ∀ s t, Visited Q F B s → Passes Q s → s.cost = 2 → Visited Q F B t → Passes Q t → t.cost = 2 →
    ∃ c c', IsColouring rep (Q ∪ s.rays : Finset Ray) c ∧ IsColouring rep (Q ∪ t.rays : Finset Ray) c' ∧ ∀ v ∈ Q, v ∈ c ↔ v ∈ c'

open Classical in
/-- **What `two_yu_dense` shows**: for the copies `Y` and `R Y` and for `J` empty or one of the common normals, the closure `Q` of `W = A ∪ B ∪ J` is finite and passes the omission tests and the component search
with budget `4 - |J|`. -/
def Dense : Prop := ∀ V : E ≃ₗᵢ[ℝ] E, mat V = matR → ∀ J : Finset Ray, (∀ r ∈ J, Common base V r) → J.card ≤ 1 → ∀ W, W = copy base ∪ copy V ∪ J →
  ∃ Q, IsClosure W Q ∧ OmitTests Q (loose base V W) ∧ SearchOutput Q (loose base V W) (4 - J.card)

/-- The two programs. -/
structure Inputs : Prop where
  positions : Positions
  dense : Dense

end OneCopy
