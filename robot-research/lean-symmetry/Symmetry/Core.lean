import Symmetry.Statement

/-!
The reduction to a subsystem in which every vector has degree at least 3 and lies in a
base: the largest such subsystem (`core S`) is still not colourable, and it is invariant
under every injective self-map of `S` preserving orthogonality.
-/

open scoped InnerProductSpace Classical

namespace KSSym

/-- `S` has a 010-colouring. -/
def Colourable (S : Finset E) : Prop := ∃ f : E → Bool, IsColouring S f

lemma deg_mono {T T' : Finset E} (h : T ⊆ T') (v : E) : deg T v ≤ deg T' v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma mem_bases {S b : Finset E} : b ∈ bases S ↔ b ⊆ S ∧ b.card = 3 ∧ Orth b := by
  rw [bases, Finset.mem_filter, Finset.mem_powerset]

lemma bases_mono {T T' : Finset E} (h : T ⊆ T') : bases T ⊆ bases T' := by
  intro b hb
  rw [mem_bases] at hb ⊢
  exact ⟨hb.1.trans h, hb.2⟩

/-- A vector that has degree at most 2 or lies in no base can be added to a colourable
system. -/
lemma colourable_insert {T : Finset E} {v : E} (hv0 : v ≠ 0) (hvT : v ∉ T)
    (hbad : ¬(3 ≤ deg (insert v T) v ∧ ∃ b ∈ bases (insert v T), v ∈ b))
    (hc : Colourable T) : Colourable (insert v T) := by
  obtain ⟨f, hf1, hf2⟩ := hc
  let c : Bool := decide (∀ w ∈ T, ⟪v, w⟫_ℝ = 0 → f w = false)
  have hupd : ∀ w ∈ T, Function.update f v c w = f w := fun w hw =>
    Function.update_of_ne (ne_of_mem_of_not_mem hw hvT) _ _
  have hcv : ∀ w ∈ T, ⟪v, w⟫_ℝ = 0 → Function.update f v c v = true → f w = true → False := by
    intro w hw ho h1 h2
    rw [Function.update_self] at h1
    have := of_decide_eq_true h1 w hw ho
    rw [this] at h2; cases h2
  refine ⟨Function.update f v c, ?_, ?_⟩
  · intro x hx y hy ho ⟨h1, h2⟩
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hv0 (inner_self_eq_zero.1 ho)
    · rw [hupd y hy] at h2
      exact hcv y hy ho h1 h2
    · rw [hupd x hx] at h1
      exact hcv x hx (by rw [real_inner_comm]; exact ho) h2 h1
    · rw [hupd x hx] at h1; rw [hupd y hy] at h2
      exact hf1 x hx y hy ho ⟨h1, h2⟩
  · intro b hb
    by_cases hvb : v ∈ b
    · by_cases hc1 : c = true
      · exact ⟨v, hvb, by rw [Function.update_self]; exact hc1⟩
      · have hex : ∃ w ∈ T, ⟪v, w⟫_ℝ = 0 ∧ f w = true := by
          by_contra hcon
          apply hc1
          apply decide_eq_true
          intro w hw ho
          by_contra h
          exact hcon ⟨w, hw, ho, by simpa using h⟩
        obtain ⟨w, hwT, ho, hfw⟩ := hex
        have hdeg : deg (insert v T) v < 3 := by
          by_contra h
          exact hbad ⟨by omega, b, hb, hvb⟩
        have hb' := mem_bases.1 hb
        have hsub : b.erase v ⊆ ({w ∈ insert v T | ⟪v, w⟫_ℝ = 0} : Finset E) := by
          intro x hx
          rw [Finset.mem_erase] at hx
          exact Finset.mem_filter.2 ⟨hb'.1 hx.2, hb'.2.2 v hvb x hx.2 hx.1.symm⟩
        have hcard : (b.erase v).card = 2 := by
          rw [Finset.card_erase_of_mem hvb, hb'.2.1]
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [hcard]; unfold deg at hdeg; omega)
        have hw : w ∈ b.erase v := by
          rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hwT, ho⟩
        exact ⟨w, Finset.mem_of_mem_erase hw, by rw [hupd w hwT]; exact hfw⟩
    · have hbT : b ∈ bases T := by
        rw [mem_bases] at hb ⊢
        refine ⟨fun x hx => ?_, hb.2⟩
        rcases Finset.mem_insert.1 (hb.1 hx) with rfl | h
        · exact absurd hx hvb
        · exact h
      obtain ⟨w, hw, hfw⟩ := hf2 b hbT
      have hwT : w ∈ T := (mem_bases.1 hbT).1 hw
      exact ⟨w, hw, by rw [hupd w hwT]; exact hfw⟩

/-- The largest subsystem in which every vector has degree at least 3 and lies in a base. -/
noncomputable def core (S : Finset E) : Finset E :=
  (S.powerset.filter Reduced).biUnion id

lemma subset_core {S T : Finset E} (hT : T ⊆ S) (hg : Reduced T) : T ⊆ core S := by
  intro v hv
  rw [core, Finset.mem_biUnion]
  exact ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT, hg⟩, hv⟩

lemma core_subset (S : Finset E) : core S ⊆ S := by
  intro v hv
  rw [core, Finset.mem_biUnion] at hv
  obtain ⟨T, hT, hvT⟩ := hv
  exact Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1 hvT

lemma core_reduced (S : Finset E) : Reduced (core S) := by
  intro v hv
  have hv' := hv
  rw [core, Finset.mem_biUnion] at hv'
  obtain ⟨T, hT, hvT⟩ := hv'
  have hT' := Finset.mem_filter.1 hT
  have hsub : T ⊆ core S := subset_core (Finset.mem_powerset.1 hT'.1) hT'.2
  obtain ⟨hd, b, hb, hvb⟩ := hT'.2 v hvT
  exact ⟨hd.trans (deg_mono hsub v), b, bases_mono hsub hb, hvb⟩

/-- If the core is colourable, so is the whole system. -/
lemma colourable_of_core {S : Finset E} (hS0 : ∀ v ∈ S, v ≠ 0) (hc : Colourable (core S)) :
    Colourable S := by
  have key : ∀ n, ∀ T : Finset E, T.card = n → core S ⊆ T → T ⊆ S → Colourable T := by
    intro n
    induction n with
    | zero =>
      intro T hT h1 _
      have hT0 : T = ∅ := Finset.card_eq_zero.1 hT
      have : core S = T := Finset.Subset.antisymm h1 (by rw [hT0]; exact Finset.empty_subset _)
      rw [← this]; exact hc
    | succ k ih =>
      intro T hT h1 h2
      by_cases hR : Reduced T
      · have : core S = T := Finset.Subset.antisymm h1 (subset_core h2 hR)
        rw [← this]; exact hc
      · unfold Reduced at hR
        push_neg at hR
        obtain ⟨v, hv, hbad⟩ := hR
        have hvc : v ∉ core S := by
          intro hvc
          obtain ⟨hd, b, hb, hvb⟩ := core_reduced S v hvc
          exact absurd (hbad (hd.trans (deg_mono h1 v)) b (bases_mono h1 hb)) (by simpa using hvb)
        have h3 := ih (T.erase v) (by rw [Finset.card_erase_of_mem hv, hT]; rfl)
          (Finset.subset_erase.2 ⟨h1, hvc⟩) ((Finset.erase_subset _ _).trans h2)
        have h4 := colourable_insert (hS0 v (h2 hv)) (Finset.notMem_erase v T)
          (by
            rw [Finset.insert_erase hv]
            rintro ⟨hd, b, hb, hvb⟩
            exact hbad hd b hb hvb) h3
        rwa [Finset.insert_erase hv] at h4
  exact key _ S rfl (core_subset S) (Finset.Subset.refl S)

lemma reduced_image {T : Finset E} (π : E → E) (hinj : Set.InjOn π (T : Set E))
    (horth : ∀ v ∈ T, ∀ w ∈ T, ⟪v, w⟫_ℝ = 0 → ⟪π v, π w⟫_ℝ = 0) (hT : Reduced T) :
    Reduced (T.image π) := by
  intro v' hv'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
  obtain ⟨hd, b, hb, hvb⟩ := hT v hv
  constructor
  · refine hd.trans ?_
    unfold deg
    have hsubT : (({w ∈ T | ⟪v, w⟫_ℝ = 0} : Finset E) : Set E) ⊆ (T : Set E) := by
      intro x hx
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
    rw [← Finset.card_image_of_injOn (hinj.mono hsubT)]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_image_of_mem _ hw.1, horth v hv w hw.1 hw.2⟩
  · rw [mem_bases] at hb
    refine ⟨b.image π, ?_, Finset.mem_image_of_mem _ hvb⟩
    rw [mem_bases]
    refine ⟨Finset.image_subset_image hb.1, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 hb.1))]; exact hb.2.1
    · intro x hx y hy hxy
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hy
      exact horth x0 (hb.1 hx0) y0 (hb.1 hy0)
        (hb.2.2 x0 hx0 y0 hy0 (fun h => hxy (by rw [h])))

/-- The core is invariant under injective self-maps preserving orthogonality. -/
lemma core_invariant {S : Finset E} (π : E → E) (hmaps : ∀ v ∈ S, π v ∈ S)
    (hinj : Set.InjOn π (S : Set E))
    (horth : ∀ v ∈ S, ∀ w ∈ S, ⟪v, w⟫_ℝ = 0 → ⟪π v, π w⟫_ℝ = 0) :
    ∀ v ∈ core S, π v ∈ core S := by
  intro v hv
  rw [core, Finset.mem_biUnion] at hv
  obtain ⟨T, hT, hvT⟩ := hv
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  have hsub : T.image π ⊆ S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hmaps y (hT.1 hy)
  exact subset_core hsub (reduced_image π (hinj.mono (Finset.coe_subset.2 hT.1))
    (fun v hv w hw => horth v (hT.1 hv) w (hT.1 hw)) hT.2) (Finset.mem_image_of_mem _ hvT)

end KSSym
