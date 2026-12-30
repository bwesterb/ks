import SevenCaps.Statement
import Partial.Statement
import NoFourfold.Statement

/-!
# A shared ray of degree at least five: definitions and statements

Hand proof: math-model 041 (`math-model/matching/041-shared-rays.md`).  Definitions and statements only; proofs: `Main.lean`,
controls: `Examples.lean`, other forms: `General.lean`.

Reused: `Exchange.IsBase x t` (three different, pairwise orthogonal rays), `Cutting.IsRays x` (nonzero vectors on different
lines), `Cutting.NoRightAngle x c` (no two different members of `c` orthogonal), `SevenCaps.Uncolourable x T` (no set of rays
without a right angle meets every base of the list `T`), `Partial.raysOf T` (all rays of the bases in `T`),
`Partial.ColourPrice k` (every list of fewer than `k` bases has a colouring), `TriangleRules.orthGraph x` (right angles as a
graph), `NoFourfold.NoSquare G` (no ring of four edges).

`V` is the type of rays; it may be infinite, only the rays in the bases of the list `T` are counted.  Bases that are not in
the list put no condition.
-/

open TriangleRules Exchange
open scoped InnerProductSpace

namespace SharedDegree

/-! ### 1. The matching decomposition (text, section 1) -/

section Matching
variable {W : Type*} [DecidableEq W]

/-- The graph `H` restricted to `U` has a perfect matching: `m a` is the partner of `a`. -/
def Matchable (H : SimpleGraph W) (U : Finset W) : Prop :=
  ∃ m : W → W, ∀ a ∈ U, m a ∈ U ∧ H.Adj a (m a) ∧ m (m a) = a

/-- `P`: disjoint parts of `U` outside `S`, each with an odd number of vertices and without an edge to the rest of
`U` outside `S`.  (Connected components of odd size are the main example; connectedness is not asked.) -/
structure Parts (H : SimpleGraph W) (U S : Finset W) (P : Finset (Finset W)) : Prop where
  sub : S ⊆ U
  part : ∀ D ∈ P, D ⊆ U \ S ∧ Odd D.card
  disj : ∀ D ∈ P, ∀ D' ∈ P, ∀ a ∈ D, a ∈ D' → D = D'
  closed : ∀ D ∈ P, ∀ a ∈ D, ∀ b ∈ U \ S, H.Adj a b → b ∈ D

open Classical in
/-- **The decomposition of section 1.**  The parts cover everything outside `S`; a part minus any one vertex has a perfect
matching (*factor-critical*); every `X ⊆ S` has edges to at least `|X|` parts (so `S` can be matched into different parts,
`Decomposition.exists_matching`). -/
structure Decomposition (H : SimpleGraph W) (U S : Finset W) (P : Finset (Finset W)) : Prop extends Parts H U S P where
  cover : ∀ a ∈ U, a ∉ S → ∃ D ∈ P, a ∈ D
  critical : ∀ D ∈ P, ∀ d ∈ D, Matchable H (D.erase d)
  hall : ∀ X ⊆ S, X.card ≤ (P.filter fun D => ∃ s ∈ X, ∃ a ∈ D, H.Adj s a).card

end Matching

/-! ### 2. Bases as cliques of a graph `G` -/

section Graph
variable {V : Type*}

/-- Two different bases are joined if they share a ray. -/
def baseGraph (V : Type*) : SimpleGraph (Finset V) where
  Adj A B := A ≠ B ∧ ∃ v, v ∈ A ∧ v ∈ B
  symm := ⟨fun _ _ ⟨h, v, h1, h2⟩ => ⟨h.symm, v, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A set `c` of vertices (the 1s) without an edge that meets every member of `T`. -/
def Colourable (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c

/-- **The hypothesis of the reduction.**  The members of `T` are cliques (of any size); no vertex lies in three of them; a
vertex that lies in two has all its neighbours (among the vertices of `T`) in these two. -/
structure Plain (G : SimpleGraph V) (T : Finset (Finset V)) : Prop where
  clique : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b
  two : ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, ∀ v, v ∈ A → v ∈ B → v ∈ C → A = B ∨ A = C ∨ B = C
  only : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ∀ v, v ∈ A → v ∈ B → ∀ C ∈ T, ∀ w ∈ C, G.Adj v w → w ∈ A ∨ w ∈ B

/-- `v` is a *boundary ray* of the set of bases `D`: it lies in exactly one member of `D`. -/
def IsBoundary (D : Finset (Finset V)) (v : V) : Prop :=
  (∃ A ∈ D, v ∈ A) ∧ ∀ A ∈ D, ∀ B ∈ D, v ∈ A → v ∈ B → A = B

/-- One boundary ray `b D` can be chosen in every part `D`, no two of them joined. -/
def HasChoice (G : SimpleGraph V) (P : Finset (Finset (Finset V))) : Prop :=
  ∃ b : Finset (Finset V) → V, (∀ D ∈ P, IsBoundary D (b D)) ∧ ∀ D ∈ P, ∀ D' ∈ P, D ≠ D' → ¬G.Adj (b D) (b D')

open Classical in
/-- **The reduction of section 2** (no bound on the number of rays or bases): there are a set `S` of bases and a
decomposition `P` of the others into odd, factor-critical parts such that `T` has a colouring exactly if one boundary ray
can be chosen in every part, no two of them joined. -/
def Reduction : Prop :=
  ∀ {V : Type} [Nonempty V] (G : SimpleGraph V) (T : Finset (Finset V)), Plain G T →
    ∃ S P, Decomposition (baseGraph V) T S P ∧ (Colourable G T ↔ HasChoice G P)

end Graph

/-! ### 3. Rays in 3-space -/

variable {V : Type}

/-- Two bases of the list share the ray `v`, and a ray `w` of the list is orthogonal to `v` and in neither of the two.
(Then `v` has degree at least five.  Also if `v` lies in a third base of the list.) -/
def HasExtra (x : V → E) (T : Finset (Finset V)) : Prop :=
  ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ ∃ v, v ∈ A ∧ v ∈ B ∧ ∃ C ∈ T, ∃ w ∈ C, w ≠ v ∧ ⟪x v, x w⟫_ℝ = 0 ∧ w ∉ A ∧ w ∉ B

/-- The statement for lists of bases with at most `n` rays. -/
def SharedFive (n : ℕ) : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) →
    (Partial.raysOf T).card ≤ n → SevenCaps.Uncolourable x T → HasExtra x T

open Classical in
/-- The degree of a ray in a finite set of rays: all other rays orthogonal to it. -/
noncomputable def degree [Fintype V] (x : V → E) (v : V) : ℕ := {w | w ≠ v ∧ ⟪x v, x w⟫_ℝ = 0}.toFinset.card

/-- **The theorem in the words of the text**, for at most `n` rays: if every ray that lies in two bases of the list has
degree four, a colouring exists. -/
def TextForm (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) →
    Fintype.card V ≤ n → (∀ A ∈ T, ∀ B ∈ T, A ≠ B → ∀ v, v ∈ A → v ∈ B → degree x v = 4) →
    ∃ c, Cutting.NoRightAngle x c ∧ ∀ t ∈ T, ∃! a, a ∈ t ∧ a ∈ c

/-- **For Kochen-Specker systems** on at most `n` rays: some ray in two bases has degree at least five. -/
def SystemForm (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ n →
    ∃ v, (∃ A B, IsBase x A ∧ IsBase x B ∧ A ≠ B ∧ v ∈ A ∧ v ∈ B) ∧ 5 ≤ degree x v

/-- Ten bases without a common ray have a colouring: the only part of math-model 036 that is needed. -/
def TenLoose : Prop :=
  ∀ {V : Type} (x : V → E) (F : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ F, IsBase x t) →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) → F.card = 10 → ∃ c, Cutting.NoRightAngle x c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c

end SharedDegree
