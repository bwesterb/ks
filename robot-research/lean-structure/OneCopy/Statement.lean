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
/-- **A component for the search of 049zzf**: outside `Q`, not empty, connected, generated from `Q`, at most `k` units; in `Q ∪ M` every ray of `M` is in a base and has degree at least three. -/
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

open Classical in
/-- **What `two_yu_oh.py` shows** (049zze, sections 2 to 4).  Two different copies with one of the two descriptions; `J`: any of the common normals `S`; `W = A ∪ B ∪ J` and `k = 31 - |W| - |F'| ≥ 0`,
where `F'` are the bodies loose in `W`.
* `k = 0`: `W` with all common normals of a loose body and a ray of `W` has a KS colouring (so have its subsets);
* `k ≥ 1`: the closure `Q` of `W` is finite and has a KS colouring; the tests for one (`k = 1`) or two (`k ≥ 2`) spare positions succeed;
* `k ≥ 3` occurs only in the final position. -/
def Positions : Prop := ∀ U V : E ≃ₗᵢ[ℝ] E, copy U ≠ copy V → First U V ∨ Second U V → ∀ J : Finset Ray, (∀ r ∈ J, Common U V r) → ∀ W k, W = copy U ∪ copy V ∪ J → W.card + (loose U V W).card + k = 31 →
  (k = 0 → ∀ X : Finset Ray, (∀ r ∈ X, r ∈ W ∨ ∃ p ∈ loose U V W, ∃ w ∈ W, Base rep r p w) → Colourable X) ∧
  (1 ≤ k → ∃ Q, IsClosure W Q ∧ Colourable Q ∧ (k = 1 → TestsOne Q (loose U V W)) ∧ (2 ≤ k → TestsTwo Q (loose U V W))) ∧ (3 ≤ k → Final U V)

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

open Classical in
/-- **The component search `two_yu_dense.cpp`, with section 3 of 049zzf** (which shows that the search reaches every such component): no component has one unit; every component with at most `k` units extends
some KS colouring of `Q`; for any two components of two units one KS colouring of `Q` extends over both. -/
structure ComponentSearch (Q F : Finset Ray) (k : ℕ) : Prop where
  one : ∀ M, ¬Component Q F M 1
  extends_ : ∀ M, Component Q F M k → Colourable (Q ∪ M)
  both : ∀ M M', Component Q F M 2 → Component Q F M' 2 → ∃ c c', IsColouring rep (Q ∪ M : Finset Ray) c ∧ IsColouring rep (Q ∪ M' : Finset Ray) c' ∧ ∀ v ∈ Q, v ∈ c ↔ v ∈ c'

open Classical in
/-- **What `two_yu_dense` shows**: in the final position, for `J` empty or one of the common normals, the closure `Q` of `W = A ∪ B ∪ J` is finite and passes the omission tests and the component search with
`4 - |J|` units. -/
def Dense : Prop := ∀ U V : E ≃ₗᵢ[ℝ] E, Final U V → ∀ J : Finset Ray, (∀ r ∈ J, Common U V r) → J.card ≤ 1 → ∀ W, W = copy U ∪ copy V ∪ J →
  ∃ Q, IsClosure W Q ∧ OmitTests Q (loose U V W) ∧ ComponentSearch Q (loose U V W) (4 - J.card)

/-- The two programs. -/
structure Inputs : Prop where
  positions : Positions
  dense : Dense

end OneCopy
