import ThirtySixContacts.Gaps

/-! # A ray in two bases, counted once: (4) of 057y, section 3 -/

open MeasureTheory Set Real
open scoped InnerProductSpace
open TriangleRules (E)

namespace ThirtySixContacts

open Polygon Mates
open TwoWinners (gapF)
open PatternRule (dir)

lemma gapF_half : gapF (π / 2) = 1 / 3 := by
  rw [gapf_eq (by positivity) (by linarith [pi_pos]), TenRequired.gapf_half]

lemma measurable_loses (a b c : E) (A U : Finset ℝ) :
    MeasurableSet {p : E | p ∈ Wins a b c A ∧ ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} := by
  refine (measurable_Wins a b c A).inter ?_
  have : {p : E | ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} = ⋃ t ∈ U, {p | ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} := by ext; simp
  change MeasurableSet {p : E | ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2}
  rw [this]; exact Finset.measurableSet_biUnion _ fun t _ => measurable_beat a b c t

/-- **Two sets of rivals, one win enough**, any finite non-empty sets `A`, `B` and blockers `U`:
`P = G(U∪A) + G(U∪B) - G(U∪A∪B) + G(A∪B) - G(A) - G(B)`. -/
theorem two_sets {a b c : E} (h : Frame a b c) {A B U : Finset ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (H : ∀ s ∈ U ∪ A ∪ B, ∀ t ∈ U ∪ A ∪ B, s - t < π) :
    dir.real {p | (p ∈ Wins a b c A ∨ p ∈ Wins a b c B) ∧ ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} =
      GG (U ∪ A) + GG (U ∪ B) - GG (U ∪ A ∪ B) + GG (A ∪ B) - GG A - GG B := by
  have g : ∀ S : Finset ℝ, S.Nonempty → S ⊆ U ∪ A ∪ B → dir.real (Wins a b c S) = 1 - GG S := fun S ne hS =>
    gapFormula a b c h S ne fun s hs t ht => H s (hS hs) t (hS ht)
  have ie := measureReal_union_add_inter (μ := dir) (s := {p : E | p ∈ Wins a b c A ∧ ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2})
    (measurable_loses a b c B U)
  have e1 : {p : E | p ∈ Wins a b c A ∧ ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} ∪
      {p : E | p ∈ Wins a b c B ∧ ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} =
      {p | (p ∈ Wins a b c A ∨ p ∈ Wins a b c B) ∧ ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} := by
    ext p; exact or_and_right.symm
  have e2 : {p : E | p ∈ Wins a b c A ∧ ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} ∩
      {p : E | p ∈ Wins a b c B ∧ ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} =
      {p | p ∈ Wins a b c (A ∪ B) ∧ ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} := by
    ext p
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, -⟩
      exact ⟨fun t ht => (Finset.mem_union.1 ht).elim (h1 t) (h3 t), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun t ht => h1 t (Finset.mem_union_left _ ht), h2⟩, fun t ht => h1 t (Finset.mem_union_right _ ht), h2⟩
  rw [e1, e2] at ie
  have s1 : A ⊆ U ∪ A ∪ B := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have s2 : B ⊆ U ∪ A ∪ B := Finset.subset_union_right
  have s3 : A ∪ B ⊆ U ∪ A ∪ B := Finset.union_subset s1 s2
  have s4 : U ∪ B ⊆ U ∪ A ∪ B := Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) s2
  have i1 := win_lose h A U
  have i2 := win_lose h B U
  have i3 := win_lose h (A ∪ B) U
  rw [g A hA s1, g _ (hA.mono Finset.subset_union_right) Finset.subset_union_left] at i1
  rw [g B hB s2, g _ (hB.mono Finset.subset_union_right) s4] at i2
  rw [g _ (hA.mono Finset.subset_union_left) s3, ← Finset.union_assoc, g _ (hB.mono Finset.subset_union_right) subset_rfl] at i3
  linarith

/-- The two mates of a ray: `G = 2/3`. -/
lemma GG_pair {a b c : E} (h : Frame a b c) (δ : ℝ) : GG {δ, π / 2 + δ} = 2 / 3 := by
  have hπ := pi_pos
  have h1 := gapFormula a b c h {δ, π / 2 + δ} ⟨δ, by simp⟩ (by
    intro s hs t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith)
  have h2 := gap_list h (l := δ) (xs := [π / 2 + δ]) (by simp; linarith) (by simp; linarith)
  have e : ([δ, π / 2 + δ] : List ℝ).toFinset = {δ, π / 2 + δ} := by simp
  rw [e, h1] at h2
  simp only [gapSum] at h2
  rw [show π / 2 + δ - δ = π / 2 by ring, show δ + π - (π / 2 + δ) = π / 2 by ring, gapF_half] at h2
  linarith

/-- **(4) of 057y.** -/
theorem centreFormula : CentreFormula := by
  intro a b c h δ d0 d1 U hU A B
  have hπ := pi_pos
  have ran : ∀ s ∈ U ∪ A ∪ B, 0 ≤ s ∧ s < π := by
    intro s hs
    simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with (hs | rfl | rfl) | rfl | rfl
    · exact hU s hs
    all_goals constructor <;> linarith
  have gA : GG A = 2 / 3 := by have := GG_pair h 0; rwa [add_zero] at this
  have := two_sets h (A := A) (B := B) (U := U) ⟨0, by simp [A]⟩ ⟨δ, by simp [B]⟩ fun s hs t ht => by
    linarith [(ran s hs).2, (ran t ht).1]
  rw [this, gA, GG_pair h δ]; ring

end ThirtySixContacts
