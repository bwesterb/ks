import CubicArrows.Statement
import TwoZeros.Statement
import ClosedNeighbourhood.Statement

/-!
# Costs of forced assignments at nine and ten bases: definitions (math-model 056bk, 056bl section 3, 056bi section 4)

Definitions only.  Theorems: `Main.lean` (READ THIS); controls: `Examples.lean`.

From earlier libraries.  `E` is Euclidean 3-space; `Cutting.IsRays x`: the vectors `x a` are nonzero and on different lines (`BowTies.IsRays`: the same);
`orthGraph x`: two different rays are joined iff they are at a right angle; `IsBase x t`: `t` consists of three rays, pairwise at a right angle;
`bases x`: all bases; `Colours G F c` (`TypeCosts`): `c`, the set of the 1s, has no two joined rays and has a ray in every base of the list `F`; `mult F v`
(`SeparatedTargets`): the number of bases of `F` that contain `v`; `cover F` (`CubicArrows`): the rays of the bases in `F`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows

namespace ForcedCosts

variable {V : Type}

/-! ### Lists of all geometric bases -/

/-- `F` is **the list of all bases on its rays**: a finite list of bases of the rays `x` that contains every base formed by rays of its members.
("`R` is covered by its `|F|` geometric bases", with `R = cover F`.)  `V` may contain further rays, and further bases that use them. -/
structure Geometric (x : V → E) (F : Finset (Finset V)) : Prop where
  rays : Cutting.IsRays x
  base : ∀ t ∈ F, IsBase x t
  full : ∀ t, IsBase x t → (∀ a ∈ t, a ∈ cover F) → t ∈ F

/-- `u` cannot be selected: no colouring of the bases `F` has `u = 1`.  (`u` need not lie in a base of `F`; all right angles count.) -/
def Never (x : V → E) (F : Finset (Finset V)) (u : V) : Prop := ∀ c, Colours (orthGraph x) F c → u ∉ c

/-! ### The results of computer searches: only ever hypotheses -/

/-- **The theorem of 056bi.**  On at most twenty rays, forbidding 00 at two rays `a`, `b` requires the known twenty rays (`TwoZeros.twenty`, with the
two rays 17 and 18), up to an orthogonal transformation, the lengths of the vectors and the labels. -/
def UniqueTwenty : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (a b : Y), BowTies.IsRays y → a ≠ b → OneCut.ForbidsZeroZero y a b → Fintype.card Y ≤ 20 →
    ∃ (L : E ≃ₗᵢ[ℝ] E) (l : Fin 20 ≃ Y), (∀ i, ∃ r : ℝ, r ≠ 0 ∧ y (l i) = r • L (TwoZeros.twenty i)) ∧
      ((a = l 17 ∧ b = l 18) ∨ (a = l 18 ∧ b = l 17))

/-- **Section 3 of 056bi.**  Exactly nine geometric bases cover 21 rays, and three different rays `a`, `b`, `d` in one plane are never all 0.  Then these
three lie together in at least five bases, counted with multiplicity. -/
def CoplanarFive : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (a b d : Y) (n : E), Cutting.IsRays y → Fintype.card Y = 21 → (bases y).card = 9 → Covered (bases y) →
    a ≠ b → a ≠ d → b ≠ d → n ≠ 0 → ⟪n, y a⟫_ℝ = 0 → ⟪n, y b⟫_ℝ = 0 → ⟪n, y d⟫_ℝ = 0 →
    (∀ c, Colours (orthGraph y) (bases y) c → a ∈ c ∨ b ∈ c ∨ d ∈ c) → 5 ≤ mult (bases y) a + mult (bases y) b + mult (bases y) d

/-- **The theorem of 056bj**, for two rays that lie together in at most `k` of the nine bases: on at most 21 rays with nine geometric bases there is
a colouring with both 0.  The text has no condition on `k`: `NineBases` below.  (Two rays lie together in at most nine bases.) -/
def NineBasesUpTo (k : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (a b : Y), Cutting.IsRays y → Fintype.card Y ≤ 21 → (bases y).card = 9 → a ≠ b →
    mult (bases y) a + mult (bases y) b ≤ k → ∃ c, Colours (orthGraph y) (bases y) c ∧ a ∉ c ∧ b ∉ c

/-- **The theorem of 056bj**: on at most 21 rays with exactly nine geometric bases, any two rays are both 0 in some colouring. -/
def NineBases : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (a b : Y), Cutting.IsRays y → Fintype.card Y ≤ 21 → (bases y).card = 9 →
    ∃ c, Colours (orthGraph y) (bases y) c ∧ a ∉ c ∧ b ∉ c

/-- **056bl, the count of bases**: on at most `n` rays, `v` included, a list of bases that miss `v` and never let `v` be 1 has at least `m` members.
The text proves it for `n = 21`, `m = 11`; section 3 uses only `m = 10`. -/
def ZeroBases (n m : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (v : Y) (F : Finset (Finset Y)), Cutting.IsRays y → Fintype.card Y ≤ n → (∀ t ∈ F, IsBase y t ∧ v ∉ t) →
    Never y F v → m ≤ F.card

/-! ### Arrows between loose bases -/

/-- `A` is a loose base of the list: all its rays are private. -/
def LooseBase (F : Finset (Finset V)) (A : Finset V) : Prop := A ∈ F ∧ ∀ a ∈ A, ∀ t ∈ F, a ∈ t → t = A

/-- **An arrow between two loose bases**: a private ray of `A` with exactly one neighbour outside `A`, and that neighbour is in `B`. -/
def LooseArrow (x : V → E) (F : Finset (Finset V)) (A B : Finset V) : Prop := LooseBase F A ∧ LooseBase F B ∧ ∃ a v, Source x F A a v ∧ v ∈ B

/-- The members of the component of `A` in a directed graph `r`, directions forgotten. -/
def component {β : Type*} (r : β → β → Prop) (A : β) : Set β := {B | Relation.EqvGen r A B}

/-- `K` is an isolated point, a mutual pair, or a star directed outwards from `Z`, and these are its only arrows. -/
def IsStar {β : Type*} (r : β → β → Prop) (K : Set β) : Prop :=
  (∃ A, K = {A} ∧ ¬r A A) ∨
  (∃ A B, A ≠ B ∧ K = {A, B} ∧ r A B ∧ r B A ∧ ¬r A A ∧ ¬r B B) ∨
  ∃ Z, K = insert Z {B | r Z B} ∧ (∃ B, r Z B) ∧ ∀ A ∈ K, ∀ B ∈ K, r A B → A = Z ∧ B ≠ Z

end ForcedCosts
