import Sines.All
import Sines.Small

/-! What this says about the smallest Kochen-Specker system, and what it does not.

`IsKS`, `RaysDistinct` etc. are copied from `lean-ten-bases/TenBases/Statement.lean` and
`lean-symmetry/Symmetry/Statement.lean`. -/

open scoped InnerProductSpace Classical

namespace Sines

def Orth (b : Finset E) : Prop :=
  ∀ v ∈ b, ∀ w ∈ b, v ≠ w → ⟪v, w⟫_ℝ = 0

noncomputable def bases (S : Finset E) : Finset (Finset E) :=
  {b ∈ S.powerset | b.card = 3 ∧ Orth b}

def IsColouring (S : Finset E) (f : E → Bool) : Prop :=
  (∀ v ∈ S, ∀ w ∈ S, ⟪v, w⟫_ℝ = 0 → ¬(f v = true ∧ f w = true)) ∧
  (∀ b ∈ bases S, ∃ v ∈ b, f v = true)

def IsKS (S : Finset E) : Prop :=
  (∀ v ∈ S, v ≠ 0) ∧ ¬∃ f : E → Bool, IsColouring S f

def RaysDistinct (S : Finset E) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, ∀ r : ℝ, w = r • v → w = v

/-- The 1622 graphs of `candidates25`, `candidates26`, `candidates27`. -/
def candidates : List Graph := candidates25 ++ (candidates26 ++ candidates27)

theorem candidates_length : candidates.length = 1622 := by
  simp only [candidates, List.length_append, candidates25_length, candidates26_length,
    candidates27_length]

/-- **None of the 1622 candidates is embeddable.** -/
theorem candidates_not_embeddable : ∀ G ∈ candidates, ¬ Embeddable G := by
  simp only [candidates, List.forall_mem_append]
  exact ⟨candidates25_not, candidates26_not, candidates27_not⟩

/-- `G` occurs in `S`: different vertices are different vectors of `S`, joined vertices are
orthogonal. -/
def Occurs (G : Graph) (S : Finset E) : Prop :=
  ∃ f : ℕ → E, (∀ i < G.n, f i ∈ S) ∧ (∀ i < G.n, ∀ j < G.n, f i = f j → i = j) ∧
    ∀ e ∈ G.edges, ⟪f e.1, f e.2⟫_ℝ = 0

theorem embeddable_of_occurs {G : Graph} {S : Finset E} (h0 : ∀ v ∈ S, v ≠ 0)
    (hS : RaysDistinct S) (h : Occurs G S) : Embeddable G := by
  obtain ⟨f, hf, inj, he⟩ := h
  exact ⟨f, fun i hi => h0 _ (hf i hi), fun i hi j hj hij r e =>
    hij (inj i hi j hj (hS _ (hf i hi) _ (hf j hj) r e).symm), he⟩

/-- No candidate occurs in a set of vectors spanning distinct rays. -/
theorem candidates_not_occur {S : Finset E} (h0 : ∀ v ∈ S, v ≠ 0) (hS : RaysDistinct S) :
    ∀ G ∈ candidates, ¬ Occurs G S :=
  fun G hG h => candidates_not_embeddable G hG (embeddable_of_occurs h0 hS h)

/-- **Not proved here, only a name:** the search has missed nothing.  Every Kochen-Specker
system with at most 27 rays contains one of the 1622 graphs. -/
def SearchComplete : Prop :=
  ∀ S : Finset E, IsKS S → RaysDistinct S → S.card ≤ 27 → ∃ G ∈ candidates, Occurs G S

/-- The bound 28, **on the assumption** that the search has missed nothing. -/
theorem bound_of_searchComplete (h : SearchComplete) (S : Finset E) (hS : IsKS S)
    (hd : RaysDistinct S) : 28 ≤ S.card := by
  by_contra hc
  obtain ⟨G, hG, ho⟩ := h S hS hd (by omega)
  exact candidates_not_occur hS.1 hd G hG ho

end Sines
