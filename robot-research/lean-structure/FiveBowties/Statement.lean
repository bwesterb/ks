import TypeCosts.Statement

/-!
# Bow-ties with private mates: definitions (math-model 057zzaa)

Definitions only.  Theorems: `Main.lean` (sections 1 to 3 and 5) and `Bases.lean` (section 4),
`Three.lean` (its sequel 057zzab, sections 1 and 2); controls: `Examples.lean`; axioms: `Ax.lean`.

From earlier libraries: `E` is Euclidean 3-space; `Cutting.IsRays x`: the vectors `x a` are nonzero and on different lines; `Cutting.NoRightAngle x c`: no two
members of `c` are at a right angle; `IsBase x t`: `t` consists of three rays, pairwise at a right angle; `Cutting.bases x`: all bases of a finite set of rays;
`orthGraph x`: all right angles; `TypeCosts.Colours G F c`: `c`, the set of the 1s, has no two joined rays and has a ray in every base of the list `F`;
`TypeCosts.ForcesOne G F u`: there is a colouring, and `u` is 1 in all of them.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts

namespace FiveBowties

variable {V : Type}

/-! ### Sections 1 to 3 and 5 -/

/-- **Centres with wings.**  Different centres `p i`, no two at a right angle.  Through the centre `i` there is an orthogonal triple (a *wing*)
`p i, m i w false, m i w true` for every `w` in `W i`: at least one wing, any number (also infinitely many).  All *mates* `m i w s` are different from each other
and from the centres.  `V` may contain more rays, and there may be any further right angles.  Sections 1 to 3 are the case of five centres (`ι = Fin 5`) with two
wings each (`W i = Fin 2`). -/
structure Bowties {ι : Type} {W : ι → Type} (x : V → E) (p : ι → V) (m : ∀ i, W i → Bool → V) : Prop where
  rays : IsRays x
  centres : Function.Injective p
  apart : ∀ i j, i ≠ j → ⟪x (p i), x (p j)⟫_ℝ ≠ 0
  wing : ∀ i, Nonempty (W i)
  mate : ∀ i w s, ⟪x (p i), x (m i w s)⟫_ℝ = 0
  pair : ∀ i w, ⟪x (m i w false), x (m i w true)⟫_ℝ = 0
  mates : Function.Injective fun q : Σ i, W i × Bool => m q.1 q.2.1 q.2.2
  other : ∀ i j w s, p i ≠ m j w s

/-- A **selection**: no two selected rays at a right angle, and a selected ray in each wing (then exactly one). -/
structure Selection {ι : Type} {W : ι → Type} (x : V → E) (p : ι → V) (m : ∀ i, W i → Bool → V) (c : Set V) : Prop where
  noRightAngle : NoRightAngle x c
  meets : ∀ i w, p i ∈ c ∨ ∃ s, m i w s ∈ c

/-- The centre `i` can be **omitted** by a selection that keeps all other centres except at most one, `k`.  With five centres: it keeps at least three of the
other four. -/
def Omits {ι : Type} {W : ι → Type} (x : V → E) (p : ι → V) (m : ∀ i, W i → Bool → V) (i : ι) : Prop :=
  ∃ c, Selection x p m c ∧ p i ∉ c ∧ ∃ k, ∀ j, j ≠ i → j ≠ k → p j ∈ c

/-- The centre `i` is **forced**: selected in every selection. -/
def Forced {ι : Type} {W : ι → Type} (x : V → E) (p : ι → V) (m : ∀ i, W i → Bool → V) (i : ι) : Prop :=
  ∀ c, Selection x p m c → p i ∈ c

/-! ### Section 4 -/

/-- `F` consists of **all** bases formed by the rays of its members. -/
structure AllBases (x : V → E) (F : Finset (Finset V)) : Prop where
  base : ∀ t ∈ F, IsBase x t
  full : ∀ t, IsBase x t → (∀ a ∈ t, ∃ s ∈ F, a ∈ s) → t ∈ F

open Classical in
/-- **056bz, a computer search; only ever a hypothesis.**  Nine bases, all bases on their rays, that never let a ray `u` be 1 cover at least 23 rays.
(`u` may lie outside these bases; all right angles count.) -/
def NineOnTwentyTwo : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (F : Finset (Finset V)) (u : V), IsRays x → AllBases x F → F.card = 9 →
  (∀ c, Colours (orthGraph x) F c → u ∉ c) → 23 ≤ (F.biUnion id).card

open Classical in
/-- **056bp5, a computer search; only ever a hypothesis.**  In a finite set of rays with exactly ten bases a ray that is forced to 1 is in at most two bases. -/
def TwoWingsAtMost : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (u : V), IsRays x → (bases x).card = 10 → ForcesOne (orthGraph x) (bases x) u →
  ((bases x).filter fun t => u ∈ t).card ≤ 2

end FiveBowties
