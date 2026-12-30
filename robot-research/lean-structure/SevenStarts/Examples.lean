import SevenStarts.Main
import SevenStarts.General
import Exchange.Examples

/-! # Controls -/

open scoped InnerProductSpace

namespace SevenStarts

open TriangleRules

open Classical in
/-- `RayCritical` can be met (by a graph, `K₄`; in space the smallest known example has 31 rays). -/
theorem critical_met : ∃ T, RayCritical (⊤ : SimpleGraph (Fin 4)) T :=
  ⟨_, listed_of_critical Exchange.Examples.k4_critical⟩

open Classical in
/-- `K₄` satisfies the hypotheses of the graph lemma, and the bound `3 |D| + |K| ≤ n` is attained: one start
is needed next to one known vertex. -/
theorem k4_sharp : Rich (⊤ : SimpleGraph (Fin 4)) ∧
    ∀ D : Finset (Fin 4), (∀ v, Built (⊤ : SimpleGraph (Fin 4)) ({0} ∪ D : Set (Fin 4)) v) → 1 ≤ D.card := by
  refine ⟨(listed_of_critical Exchange.Examples.k4_critical).rich, fun D h => ?_⟩
  by_contra h0
  have : D = ∅ := Finset.card_eq_zero.1 (by omega)
  subst this
  have c : Closed (⊤ : SimpleGraph (Fin 4)) {0} := by
    intro a ha b hb v ab
    simp only [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) ab
  have h2 := c.built (v := 1) ((h 1).mono fun w hw => .known (by simpa using hw))
  exact absurd h2 (by decide)

/-- Two triangles with a common vertex `0`. -/
def bow : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b => a = 0 ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)

lemma bow_adj (a b : Fin 5) : bow.Adj a b ↔
    a ≠ b ∧ ((a = 0 ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4)) ∨
      (b = 0 ∨ (b = 1 ∧ a = 2) ∨ (b = 3 ∧ a = 4))) := SimpleGraph.fromRel_adj _ _ _

/-- **Three neighbours are needed in the graph lemma**: `bow` is connected and every vertex is in a triangle,
but next to `K = {0}` no `D` with `3 |D| + 1 ≤ 5` gives everything. -/
theorem three_needed : bow.Connected ∧ (∀ v, ∃ a b, bow.Adj v a ∧ bow.Adj v b ∧ bow.Adj a b) ∧
    ∀ D : Finset (Fin 5), 3 * D.card + 1 ≤ 5 → ¬∀ v, Built bow ({0} ∪ D : Set (Fin 5)) v := by
  refine ⟨⟨fun a b => ?_⟩, ?_, fun D hD h => ?_⟩
  · have r : ∀ a, bow.Reachable a 0 := fun a => by
      by_cases ha : a = 0
      · rw [ha]
      · exact SimpleGraph.Adj.reachable ((bow_adj _ _).2 ⟨ha, Or.inr (Or.inl rfl)⟩)
    exact (r a).trans (r b).symm
  · simp only [bow_adj]; decide
  · have c1 : Closed bow {0, 1, 2} := by unfold Closed; simp only [bow_adj]; decide
    have c2 : Closed bow {0, 3, 4} := by unfold Closed; simp only [bow_adj]; decide
    have hD1 : D.card ≤ 1 := by omega
    have out : ∀ S : Finset (Fin 5), Closed bow S → S ≠ Finset.univ → ¬(insert 0 D ⊆ S) := by
      intro S hS hu hsub
      refine hu (Finset.eq_univ_iff_forall.2 fun v => hS.built ((h v).mono fun w hw => .known ?_))
      refine hsub ?_
      rcases hw with hw | hw
      · exact Finset.mem_insert.2 (Or.inl hw)
      · exact Finset.mem_insert_of_mem hw
    rcases Finset.card_le_one_iff_subset_singleton.1 hD1 with ⟨d, hd⟩
    have k : insert 0 D ⊆ ({0, d} : Finset (Fin 5)) := Finset.insert_subset_insert 0 hd
    have : ({0, d} : Finset (Fin 5)) ⊆ {0, 1, 2} ∨ ({0, d} : Finset (Fin 5)) ⊆ {0, 3, 4} := by
      clear hd k; revert d; decide
    rcases this with h1 | h1
    · exact out _ c1 (by decide) (k.trans h1)
    · exact out _ c2 (by decide) (k.trans h1)

/-- A base and eight rays `(1, k, k)`, `k = 1, …, 8`, without a right angle among them or with the base. -/
noncomputable def free8 : Fin 3 ⊕ Fin 8 → E
  | .inl i => EuclideanSpace.single i 1
  | .inr k => !₂[1, (k : ℝ) + 1, (k : ℝ) + 1]

open Classical in
/-- **Criticality is needed in the theorem**: eleven rays with a base `B` that no seven further rays give. -/
theorem critical_needed : BowTies.IsRays free8 ∧
    (orthGraph free8).IsNClique 3 (Finset.univ.image Sum.inl) ∧
    ∀ D : Finset (Fin 3 ⊕ Fin 8), (∀ v, Built (orthGraph free8)
      (((Finset.univ.image Sum.inl : Finset (Fin 3 ⊕ Fin 8)) : Set (Fin 3 ⊕ Fin 8)) ∪ D) v) → 8 ≤ D.card := by
  have lone : ∀ k w, ⟪free8 (.inr k), free8 w⟫_ℝ ≠ 0 := by
    intro k w
    rcases w with i | j
    · fin_cases i <;> simp [free8, BowTies.inner_coord] <;> positivity
    · simp only [free8, BowTies.inner_coord]
      simp
      positivity
  refine ⟨⟨fun v => ?_, fun v w hvw r h => ?_⟩, ?_, fun D h => ?_⟩
  · rcases v with i | k
    · simp [free8]
    · intro h
      have := congrArg (fun z : E => z 0) h
      simp [free8] at this
  · have h0 := congrArg (fun z : E => z 0) h
    have h1 := congrArg (fun z : E => z 1) h
    have h2 := congrArg (fun z : E => z 2) h
    rcases v with i | k <;> rcases w with j | l
    · fin_cases i <;> fin_cases j <;> simp [free8] at h0 h1 h2 hvw
    · have := Nat.cast_nonneg (α := ℝ) (l : ℕ)
      fin_cases i <;> simp [free8] at h0 h1 h2 <;> linarith
    · have := Nat.cast_nonneg (α := ℝ) (k : ℕ)
      fin_cases j <;> simp [free8] at h0 h1 h2 <;> subst_vars <;> simp at * <;> linarith
    · simp [free8] at h0 h1
      subst h0
      apply hvw
      congr 1
      have : (l : ℝ) = k := by linarith
      exact (Fin.ext (by exact_mod_cast this)).symm
  · rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, by rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp⟩
    intro v hv w hw hvw
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hv hw
    obtain ⟨i, rfl⟩ := hv
    obtain ⟨j, rfl⟩ := hw
    refine ⟨hvw, ?_⟩
    fin_cases i <;> fin_cases j <;> simp [free8, BowTies.inner_coord] at hvw ⊢
  · have h1 : (Finset.univ.image Sum.inr : Finset (Fin 3 ⊕ Fin 8)) ⊆ D := by
      intro v hv
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
      cases h (.inr k) with
      | known hk =>
        rcases hk with hk | hk
        · simp at hk
        · exact hk
      | step _ _ _ va _ => exact absurd va.2 (lone k _)
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin] at h2

end SevenStarts
