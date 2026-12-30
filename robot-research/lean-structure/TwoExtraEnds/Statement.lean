import OneException.Statement

/-!
# At least two extra ends on shared rays: definitions and statements

Hand proof: math-model 041e (`math-model/matching/041e-two-extra-ends.md`).  Definitions and statements only; proofs:
`Factor.lean` (section 2), `Strict.lean`, `Cover.lean`, `Fill.lean`, `Inside.lean`, `Outside.lean`; main theorems: `Main.lean`;
controls: `Examples.lean`.

Reused: `Exchange.IsBase x t` (three different, pairwise orthogonal rays), `Cutting.IsRays x` (nonzero vectors on different
lines), `Cutting.NoRightAngle x c` (no two different members of `c` orthogonal), `SevenCaps.Uncolourable x T` (no set of rays
without a right angle meets every base of the list `T`), `Partial.raysOf T` (all rays of the bases in `T`),
`SharedDegree.Matchable H U` (the vertices in `U` have a perfect matching inside `U` by edges of `H`), `SharedDegree.degree x v`
(the number of rays orthogonal to `v`).

`V` is the type of rays; only the rays in the bases of the list `T` count.
-/

open TriangleRules Exchange
open scoped InnerProductSpace

namespace TwoExtraEnds

/-! ### 1. The lemma of section 2: any finite graph -/

section Graph
variable {W : Type*} [DecidableEq W]

/-- `F` is *factor-critical*: without any one of its vertices it has a perfect matching. -/
def FactorCritical (H : SimpleGraph W) (F : Finset W) : Prop := ∀ a ∈ F, SharedDegree.Matchable H (F.erase a)

open Classical in
/-- The number of neighbours of `a` in `F`. -/
noncomputable def deg (H : SimpleGraph W) (F : Finset W) (a : W) : ℕ := (F.filter fun b => H.Adj a b).card

/-- **Avoiding an edge (section 2).**  `F` factor-critical, more than one vertex, degrees at most three, `u`, `v` any two
vertices: some vertex `a` of degree two can be left out so that the rest has a perfect matching without the edge `uv`. -/
def AvoidEdge : Prop :=
  ∀ {W : Type} [DecidableEq W] (H : SimpleGraph W) (F : Finset W), FactorCritical H F → 1 < F.card → (∀ a ∈ F, deg H F a ≤ 3) →
    ∀ u v, ∃ a ∈ F, deg H F a = 2 ∧ SharedDegree.Matchable (H.deleteEdges {s(u, v)}) (F.erase a)

end Graph

/-! ### 2. The theorem -/

variable {V : Type}

/-- `(v, w)` is an *extra end*: `v` lies in two bases `A`, `B` of the list, and `w` is a ray of the list orthogonal to `v` and in
neither of the two. -/
def IsEnd (x : V → E) (T : Finset (Finset V)) (v w : V) : Prop :=
  ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ v ∈ A ∧ v ∈ B ∧ (∃ C ∈ T, w ∈ C) ∧ ⟪x v, x w⟫_ℝ = 0 ∧ w ∉ A ∧ w ∉ B

/-- Every ray lies in at most two bases of the list. -/
def Flat (T : Finset (Finset V)) : Prop := ∀ v, (OneException.marked T v).card ≤ 2

/-- **The theorem for lists**: an uncolourable list of bases on at most 30 rays has two different extra ends.  The list need not
be flat, and only orthogonal rays of the list count. -/
def TwoEnds : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) →
    (Partial.raysOf T).card ≤ 30 → SevenCaps.Uncolourable x T →
    ∃ v w v' w', (v, w) ≠ (v', w') ∧ IsEnd x T v w ∧ IsEnd x T v' w'

open Classical in
/-- The number **M** of the text: over the rays `v` in two (or more) bases of the list, the number of rays orthogonal to `v`
in no base of the list through `v`.  All rays of the finite type `V` count. -/
noncomputable def extra [Fintype V] (x : V → E) (T : Finset (Finset V)) : ℕ :=
  ∑ v with 2 ≤ (OneException.marked T v).card,
    (Finset.univ.filter fun w => w ≠ v ∧ ⟪x v, x w⟫_ℝ = 0 ∧ ∀ A ∈ T, v ∈ A → w ∉ A).card

/-- **The theorem in the words of the text**: at most 30 rays, an uncolourable list in which every ray occurs at most twice:
`M ≥ 2`. -/
def TextForm : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) →
    Fintype.card V ≤ 30 → Flat T → SevenCaps.Uncolourable x T → 2 ≤ extra x T

/-- **For Kochen-Specker systems** on at most 30 rays, flat or not: two rays in two bases have degree at least five, or one such
ray has degree at least six. -/
def SystemForm : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 →
    let Shared := fun v => ∃ A B, IsBase x A ∧ IsBase x B ∧ A ≠ B ∧ v ∈ A ∧ v ∈ B
    (∃ v w, v ≠ w ∧ Shared v ∧ Shared w ∧ 5 ≤ SharedDegree.degree x v ∧ 5 ≤ SharedDegree.degree x w) ∨
      ∃ v, Shared v ∧ 6 ≤ SharedDegree.degree x v

end TwoExtraEnds
