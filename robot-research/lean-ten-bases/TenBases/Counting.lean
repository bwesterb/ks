import TenBases.Geometry

/-! The counting bound `E' + S2 ≤ C(T,2) + ⌊3T/2⌋` (preliminary 5 and "Nine bases"). -/

open scoped InnerProductSpace Classical

namespace TenBases

variable {S : Finset E}

lemma choose_two_bound (n : ℕ) :
    (if 2 ≤ n then n else 0) ≤ n.choose 2 + (if n = 2 then 1 else 0) := by
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · have : n + 1 + 1 + 1 ≤ (n + 1 + 1 + 1).choose 2 := by
      rw [Nat.choose_two_right]
      apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
      exact Nat.mul_le_mul_left _ (by omega)
    simp only [show 2 ≤ n + 1 + 1 + 1 by omega, ite_true]
    omega

/-- Counting incidences: `∑ k_v = 3T`. -/
lemma sum_k : ∑ v ∈ S, k S v = 3 * (bases S).card := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := bases S)
    (fun v b => v ∈ b)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
  unfold k
  rw [this, Finset.sum_congr rfl (g := fun _ => 3)]
  · simp [mul_comm]
  · intro b hb
    obtain ⟨hbS, hb3, _⟩ := mem_bases.mp hb
    have : {x ∈ S | x ∈ b} = b := by
      ext v
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h => hbS h
    rw [this, hb3]

lemma card_k_two : 2 * {v ∈ S | k S v = 2}.card ≤ 3 * (bases S).card := by
  rw [← sum_k]
  calc 2 * {v ∈ S | k S v = 2}.card = ∑ v ∈ {v ∈ S | k S v = 2}, k S v := by
        rw [Finset.sum_congr rfl (g := fun _ => 2)]
        · simp [mul_comm]
        · intro v hv; exact (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ S, k S v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma S2_le : S2 S ≤ ∑ v ∈ S, (k S v).choose 2 + {v ∈ S | k S v = 2}.card := by
  unfold S2
  rw [Finset.sum_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => choose_two_bound _

/-- The set counted by `E'`. -/
noncomputable def E'set (S : Finset E) : Finset (Finset E) :=
  {p ∈ ((bases S).biUnion id).powersetCard 2 | Orth p ∧ ∀ b ∈ bases S, ¬p ⊆ b}

lemma E'_eq : E' S = (E'set S).card := rfl

lemma mem_biUnion_bases {v : E} : v ∈ (bases S).biUnion id ↔ ∃ b ∈ bases S, v ∈ b := by
  simp

lemma E'set_spec {p : Finset E} (hp : p ∈ E'set S) :
    ∃ a c, a ≠ c ∧ p = {a, c} ∧ a ∈ (bases S).biUnion id ∧ c ∈ (bases S).biUnion id ∧
      ⟪a, c⟫_ℝ = 0 ∧ ∀ b ∈ bases S, ¬(a ∈ b ∧ c ∈ b) := by
  simp only [E'set, Finset.mem_filter, Finset.mem_powersetCard] at hp
  obtain ⟨⟨hsub, hcard⟩, ho, hnb⟩ := hp
  obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp hcard
  refine ⟨a, c, hac, rfl, hsub (by simp), hsub (by simp), ho a (by simp) c (by simp) hac, ?_⟩
  rintro b hb ⟨h1, h2⟩
  apply hnb b hb
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

lemma subset_of_mem_bases {b : Finset E} (hb : b ∈ bases S) : b ⊆ S := (mem_bases.mp hb).1

/-- Preliminary 3: bases through the two ends of an orthogonal pair outside the bases are
disjoint. -/
lemma disjoint_of_pair (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S) {a c : E}
    (ho : ⟪a, c⟫_ℝ = 0) (hnb : ∀ b ∈ bases S, ¬(a ∈ b ∧ c ∈ b)) {A C : Finset E}
    (hA : A ∈ bases S) (hC : C ∈ bases S) (ha : a ∈ A) (hc : c ∈ C) : Disjoint A C := by
  rw [Finset.disjoint_left]
  intro w hwA hwC
  by_cases h1 : w = a
  · exact hnb C hC ⟨h1 ▸ hwC, hc⟩
  by_cases h2 : w = c
  · exact hnb A hA ⟨ha, h2 ▸ hwA⟩
  have hca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho
  have hcw : ⟪c, w⟫_ℝ = 0 := (mem_bases.mp hC).2.2 c hc w hwC (Ne.symm h2)
  exact hnb A hA ⟨ha, mem_base_of_orth h0 hR hA ha hwA (Ne.symm h1)
    (subset_of_mem_bases hC hc) hca hcw⟩

/-- A chosen base through `v`. -/
noncomputable def β (S : Finset E) (v : E) : Finset E :=
  if h : ∃ b ∈ bases S, v ∈ b then h.choose else ∅

lemma β_spec {v : E} (h : v ∈ (bases S).biUnion id) : β S v ∈ bases S ∧ v ∈ β S v := by
  have h' : ∃ b ∈ bases S, v ∈ b := mem_biUnion_bases.mp h
  unfold β
  rw [dite_eq_left h']
  exact h'.choose_spec

lemma image_β (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S) {p : Finset E} (hp : p ∈ E'set S) :
    ∃ a c A C, p = {a, c} ∧ p.image (β S) = {A, C} ∧ A ∈ bases S ∧ C ∈ bases S ∧
      a ∈ A ∧ c ∈ C ∧ Disjoint A C ∧ A ≠ C ∧ ⟪a, c⟫_ℝ = 0 := by
  obtain ⟨a, c, hac, rfl, haR, hcR, ho, hnb⟩ := E'set_spec hp
  obtain ⟨hA, ha⟩ := β_spec haR
  obtain ⟨hC, hc⟩ := β_spec hcR
  have hd := disjoint_of_pair h0 hR ho hnb hA hC ha hc
  refine ⟨a, c, β S a, β S c, rfl, by simp [Finset.image_insert], hA, hC, ha, hc, hd, ?_, ho⟩
  intro h
  exact Finset.disjoint_left.mp hd ha (h ▸ ha)

/-- Preliminary 5: `E' + ∑ C(k_v, 2) ≤ C(T, 2)`. -/
lemma pairs_count (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S) :
    E' S + ∑ v ∈ S, (k S v).choose 2 ≤ ((bases S).card).choose 2 := by
  let M : E → Finset (Finset (Finset E)) := fun v => ({b ∈ bases S | v ∈ b}).powersetCard 2
  let D : Finset (Finset (Finset E)) := (E'set S).image (fun p => p.image (β S))
  have hDcard : D.card = E' S := by
    rw [E'_eq]
    apply Finset.card_image_of_injOn
    intro p hp p' hp' heq
    simp only at heq
    obtain ⟨a, c, A, C, rfl, hi, hA, hC, ha, hc, hd, hne, ho⟩ := image_β h0 hR hp
    obtain ⟨a', c', A', C', rfl, hi', hA', hC', ha', hc', hd', hne', ho'⟩ := image_β h0 hR hp'
    rw [hi, hi'] at heq
    have hA1 : A ∈ ({A', C'} : Finset (Finset E)) := heq ▸ (by simp)
    have hC1 : C ∈ ({A', C'} : Finset (Finset E)) := heq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA1 hC1
    rcases hA1 with rfl | rfl
    · rcases hC1 with rfl | rfl
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := orth_pair_unique h0 hR hA hC hd ha ha' hc hc' ho ho'
        rfl
    · rcases hC1 with rfl | rfl
      · have ho'' : ⟪c', a'⟫_ℝ = 0 := by rw [real_inner_comm]; exact ho'
        obtain ⟨rfl, rfl⟩ := orth_pair_unique h0 hR hA hC hd ha hc' hc ha' ho ho''
        exact Finset.pair_comm _ _
      · exact absurd rfl hne
  have hMcard : ∀ v, (M v).card = (k S v).choose 2 := fun v => by
    simp [M, k, Finset.card_powersetCard]
  have hMdisj : (S : Set E).PairwiseDisjoint M := by
    intro v hv v' hv' hvv'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP hP'
    simp only [M, Finset.mem_powersetCard] at hP hP'
    obtain ⟨A, C, hAC, rfl⟩ := Finset.card_eq_two.mp hP.2
    have hA := Finset.mem_filter.mp (hP.1 (by simp : A ∈ ({A, C} : Finset (Finset E))))
    have hC := Finset.mem_filter.mp (hP.1 (by simp : C ∈ ({A, C} : Finset (Finset E))))
    have hA' := Finset.mem_filter.mp (hP'.1 (by simp : A ∈ ({A, C} : Finset (Finset E))))
    have hC' := Finset.mem_filter.mp (hP'.1 (by simp : C ∈ ({A, C} : Finset (Finset E))))
    exact hAC (bases_eq_of_two h0 hR hA.1 hC.1 hA.2 hA'.2 hC.2 hC'.2 hvv')
  have hDM : Disjoint D (S.biUnion M) := by
    rw [Finset.disjoint_left]
    intro P hP hP'
    simp only [D, Finset.mem_image] at hP
    obtain ⟨p, hp, rfl⟩ := hP
    obtain ⟨a, c, A, C, rfl, hi, hA, hC, ha, hc, hd, hne, ho⟩ := image_β h0 hR hp
    rw [hi] at hP'
    simp only [Finset.mem_biUnion, M, Finset.mem_powersetCard] at hP'
    obtain ⟨v, hv, hsub, -⟩ := hP'
    have hA' := Finset.mem_filter.mp (hsub (by simp : A ∈ ({A, C} : Finset (Finset E))))
    have hC' := Finset.mem_filter.mp (hsub (by simp : C ∈ ({A, C} : Finset (Finset E))))
    exact Finset.disjoint_left.mp hd hA'.2 hC'.2
  have hsub : D ∪ S.biUnion M ⊆ (bases S).powersetCard 2 := by
    intro P hP
    rw [Finset.mem_union] at hP
    rcases hP with hP | hP
    · simp only [D, Finset.mem_image] at hP
      obtain ⟨p, hp, rfl⟩ := hP
      obtain ⟨a, c, A, C, rfl, hi, hA, hC, ha, hc, hd, hne, ho⟩ := image_β h0 hR hp
      rw [hi, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hne⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp only [Finset.mem_biUnion, M] at hP
      obtain ⟨v, -, hP⟩ := hP
      exact Finset.powersetCard_mono (Finset.filter_subset _ _) hP
  calc E' S + ∑ v ∈ S, (k S v).choose 2 = D.card + (S.biUnion M).card := by
        rw [hDcard, Finset.card_biUnion hMdisj]
        simp [hMcard]
    _ = (D ∪ S.biUnion M).card := (Finset.card_union_of_disjoint hDM).symm
    _ ≤ ((bases S).powersetCard 2).card := Finset.card_le_card hsub
    _ = _ := by rw [Finset.card_powersetCard]

/-- The counting bound. -/
theorem counting' (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S) :
    E' S + S2 S ≤ ((bases S).card).choose 2 + 3 * (bases S).card / 2 := by
  have h1 := pairs_count h0 hR
  have h2 := S2_le (S := S)
  have h3 := card_k_two (S := S)
  have h4 : {v ∈ S | k S v = 2}.card ≤ 3 * (bases S).card / 2 := by
    apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
    omega
  omega

end TenBases
