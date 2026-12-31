import TwelveInterior.Statement
import FrameForest.Statement

/-!
# At least six bases remain after deleting a frame: definitions (math-model 056)

Only definitions.  From other libraries: `E` (Euclidean 3-space), `Realizes x T` (every member of the list `T`
is a base: three members of `V` with nonzero, pairwise orthogonal vectors), `VectorUncolourable x T` (no set
without two orthogonal vectors meets every member of `T`), `IsKS`, `orthGraph` (`lean-rules`);
`Vec`, `dot`, `Same`, `Opp` (`TwelveInterior`).
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior

namespace SixResidual

/-! ### Multiplicities -/

/-- `v` lies on the line of the vector `p`. -/
def OnLine {V : Type*} (x : V → E) (p : E) (v : V) : Prop := ∃ r : ℝ, x v = r • p

open Classical in
/-- **The bases that remain** after the three axes `e 0, e 1, e 2` are deleted: the listed bases that contain no
ray on an axis.  The axes need not occur among the rays. -/
noncomputable def residual {V : Type*} (x : V → E) (T : Finset (Finset V)) (e : Fin 3 → E) : Finset (Finset V) :=
  {t ∈ T | ∀ v ∈ t, ∀ i, ¬OnLine x (e i) v}

open Classical in
/-- `r(p)`: the number of listed bases with a ray on the line of `p`; it is 0 if there is no such ray. -/
noncomputable def mult {V : Type*} (x : V → E) (T : Finset (Finset V)) (p : E) : ℕ :=
  {t ∈ T | ∃ v ∈ t, OnLine x p v}.card

/-- The frame itself is a listed base. -/
def Listed {V : Type*} (x : V → E) (T : Finset (Finset V)) (e : Fin 3 → E) : Prop :=
  ∃ t ∈ T, ∀ i, ∃ v ∈ t, OnLine x (e i) v

/-! ### A choice of one ray in every remaining base

A family `c` of bases: `c k 0, c k 1, c k 2` are the coordinate vectors of the three rays of base number `k`. -/

/-- **The test of section 2**, in one formula.  The axis `a` has the value 1, and in every base `c k` of the
family the ray `f k` is chosen for the value 1.
The chosen rays are not orthogonal to the axis `a`, not orthogonal to each other, and for `i ≠ a` their
projections on the plane `i` are not orthogonal.
(If a chosen ray lies in the plane `i` it is the demand "1" of the text, if not it gives the demands "0".) -/
def Selection {κ : Type*} (c : κ → Fin 3 → Vec) (a : Fin 3) (f : κ → Fin 3) : Prop :=
  (∀ k, c k (f k) a ≠ 0) ∧
    ∀ k l, dot (c k (f k)) (c l (f l)) ≠ 0 ∧ ∀ i, i ≠ a → ¬Opp i (c k (f k)) (c l (f l))

/-- Some axis and some choice pass the test. -/
def Selectable {κ : Type*} (c : κ → Fin 3 → Vec) : Prop := ∃ a f, Selection c a f

/-! ### Octants -/

/-- The signs of the octant `q`: all equal for `q = 0`; for `q = 1, 2, 3` the coordinate number `q` (that is
`q - 1` in `Fin 3`) has the exceptional sign. -/
def sg (q : Fin 4) (i : Fin 3) : ℝ := if q = i.succ then -1 else 1

/-- The ray of `u` is in the open octant `q` (so no coordinate is zero). -/
def InOct (q : Fin 4) (u : Vec) : Prop := ∃ s : ℝ, ∀ i, 0 < s * (sg q i * u i)

/-- The ray of `u` is in the closed octant `q`. -/
def InClosed (q : Fin 4) (u : Vec) : Prop := ∃ s : ℝ, s ≠ 0 ∧ ∀ i, 0 ≤ s * (sg q i * u i)

/-- `σᵢ` is positive in the octant `q`. -/
def pos (q : Fin 4) (i : Fin 3) : Bool := q = 0 ∨ q = i.succ

/-- Pairwise orthogonal. -/
def Orth (t : Fin 3 → Vec) : Prop := ∀ j k, j ≠ k → dot (t j) (t k) = 0

/-- **A base of three interior rays; `m` is the octant that is absent.** -/
def IsTriple (m : Fin 4) (t : Fin 3 → Vec) : Prop := Orth t ∧ ∀ q, q ≠ m → ∃ j, InOct q (t j)

/-- **A side base with label `i` and sign `b`**: a ray in the plane `i` (on no axis), and one ray in each of the
two octants with sign `b` for `i`. -/
def IsSide (i : Fin 3) (b : Bool) (t : Fin 3 → Vec) : Prop :=
  Orth t ∧ (∃ j, t j i = 0 ∧ ∀ l, l ≠ i → t j l ≠ 0) ∧ ∀ q, pos q i = b → ∃ j, InOct q (t j)

/-! ### The three patterns of section 4 -/

/-- A base with its rays in the octants `p, q, r`, in this order. -/
def Word (p q r : Fin 4) (t : Fin 3 → Vec) : Prop :=
  Orth t ∧ InOct p (t 0) ∧ InOct q (t 1) ∧ InOct r (t 2)

/-- The side edge `01` with its third ray, which lies in the first coordinate plane. -/
def SideWord (t : Fin 3 → Vec) : Prop :=
  Orth t ∧ InOct 0 (t 0) ∧ InOct 1 (t 1) ∧ t 2 0 = 0 ∧ t 2 1 ≠ 0 ∧ t 2 2 ≠ 0

/-- **The finite check of section 4, the only computer-assisted part**; proved in `Patterns.lean`.  Four bases with the octant words
`012, 013, 023, 123`, alone, or with one side base with the edge `01`, or with one more base with the word `012`:
some choice passes the test.  Rays of different bases may coincide. -/
def ThreePatterns : Prop :=
  ∀ A B C D : Fin 3 → Vec, Word 0 1 2 A → Word 0 1 3 B → Word 0 2 3 C → Word 1 2 3 D →
    Selectable ![A, B, C, D] ∧ (∀ F, SideWord F → Selectable ![A, B, C, D, F]) ∧
      ∀ F, Word 0 1 2 F → Selectable ![A, B, C, D, F]

end SixResidual
