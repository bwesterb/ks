import TenBases.Statement

/-! Geometry of orthogonal frames in ℝ³ and the structure of bases (preliminaries 2-4). -/

open MeasureTheory
open scoped InnerProductSpace ENNReal Classical

namespace TenBases

/-- Parseval for an orthogonal frame of nonzero vectors in ℝ³. -/
lemma frame_inner (a b c : E) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) (u w : E) :
    ⟪u, w⟫_ℝ = ⟪u, a⟫_ℝ * ⟪w, a⟫_ℝ / ‖a‖ ^ 2 + ⟪u, b⟫_ℝ * ⟪w, b⟫_ℝ / ‖b‖ ^ 2
      + ⟪u, c⟫_ℝ * ⟪w, c⟫_ℝ / ‖c‖ ^ 2 := by
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  have hca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact hbc
  have na : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have nb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have nc : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  let v : Fin 3 → E := ![‖a‖⁻¹ • a, ‖b‖⁻¹ • b, ‖c‖⁻¹ • c]
  have hv : Orthonormal ℝ v := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [v, norm_smul, na, nb, nc]
    · fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | simp [v, inner_smul_left, inner_smul_right, hab, hac, hbc, hba, hca, hcb]
  let B0 := basisOfOrthonormalOfCardEqFinrank hv (by simp)
  have hB0 : Orthonormal ℝ B0 := by
    rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hv
  let B := B0.toOrthonormalBasis hB0
  have hB : ∀ i, B i = v i := by
    intro i; simp [B, B0]
  have := B.sum_inner_mul_inner u w
  have e0 : v 0 = ‖a‖⁻¹ • a := rfl
  have e1 : v 1 = ‖b‖⁻¹ • b := rfl
  have e2 : v 2 = ‖c‖⁻¹ • c := rfl
  simp only [Fin.sum_univ_three, hB, e0, e1, e2, inner_smul_right,
    real_inner_comm w] at this
  rw [real_inner_comm w u, ← this]
  field_simp

/-- In ℝ³ a vector orthogonal to two members of an orthogonal frame is a multiple of the
third. -/
lemma frame_third (a b c : E) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) (z : E)
    (hza : ⟪z, a⟫_ℝ = 0) (hzb : ⟪z, b⟫_ℝ = 0) :
    z = (⟪z, c⟫_ℝ / ‖c‖ ^ 2) • c := by
  apply ext_inner_left ℝ
  intro u
  rw [frame_inner a b c ha hb hc hab hac hbc u z, hza, hzb, inner_smul_right]
  ring

lemma mem_bases {S b : Finset E} : b ∈ bases S ↔ b ⊆ S ∧ b.card = 3 ∧ Orth b := by
  simp [bases]

/-- A three-element set containing `v ≠ w` is `{v, w, y}`. -/
lemma card_three_third {b : Finset E} (hb : b.card = 3) {v w : E} (hv : v ∈ b) (hw : w ∈ b)
    (hvw : v ≠ w) : ∃ y, y ≠ v ∧ y ≠ w ∧ y ∈ b ∧ b = {v, w, y} := by
  have h1 : ((b.erase v).erase w).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, hw⟩),
      Finset.card_erase_of_mem hv, hb]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
  have hy' : y ∈ (b.erase v).erase w := by rw [hy]; simp
  simp only [Finset.mem_erase] at hy'
  refine ⟨y, hy'.2.1, hy'.1, hy'.2.2, ?_⟩
  ext z
  have : z ∈ (b.erase v).erase w ↔ z = y := by rw [hy]; simp
  simp only [Finset.mem_erase] at this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_cases h1 : z = v
    · exact Or.inl h1
    by_cases h2 : z = w
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (this.mp ⟨h2, h1, hz⟩))
  · rintro (rfl | rfl | rfl)
    · exact hv
    · exact hw
    · exact hy'.2.2

variable {S : Finset E}

/-- A vector of `S` orthogonal to two distinct members of a base lies in that base. -/
lemma mem_base_of_orth (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S) {b : Finset E}
    (hb : b ∈ bases S) {v w z : E} (hv : v ∈ b) (hw : w ∈ b) (hvw : v ≠ w) (hz : z ∈ S)
    (hzv : ⟪z, v⟫_ℝ = 0) (hzw : ⟪z, w⟫_ℝ = 0) : z ∈ b := by
  obtain ⟨hbS, hb3, hbo⟩ := mem_bases.mp hb
  obtain ⟨y, hyv, hyw, hyb, rfl⟩ := card_three_third hb3 hv hw hvw
  have := frame_third v w y (h0 v (hbS hv)) (h0 w (hbS hw)) (h0 y (hbS hyb))
    (hbo v hv w hw hvw) (hbo v hv y hyb hyv.symm) (hbo w hw y hyb hyw.symm) z hzv hzw
  have hzy : z = y := hR y (hbS hyb) z hz _ this
  rw [hzy]; exact hyb

/-- Preliminary 2: two bases with two common vectors are equal. -/
lemma bases_eq_of_two (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S) {b b' : Finset E}
    (hb : b ∈ bases S) (hb' : b' ∈ bases S) {v w : E} (hv : v ∈ b) (hw : w ∈ b)
    (hv' : v ∈ b') (hw' : w ∈ b') (hvw : v ≠ w) : b = b' := by
  obtain ⟨hbS, hb3, hbo⟩ := mem_bases.mp hb
  obtain ⟨hbS', hb3', hbo'⟩ := mem_bases.mp hb'
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    by_cases h1 : z = v
    · rw [h1]; exact hv
    by_cases h2 : z = w
    · rw [h2]; exact hw
    exact mem_base_of_orth h0 hR hb hv hw hvw (hbS' hz) (hbo' z hz v hv' h1) (hbo' z hz w hw' h2)
  · rw [hb3, hb3']

/-- Preliminary 4: two disjoint bases are joined by at most one orthogonal pair. -/
lemma orth_pair_unique (h0 : ∀ v ∈ S, v ≠ 0) (hR : RaysDistinct S) {A C : Finset E}
    (hA : A ∈ bases S) (hC : C ∈ bases S) (hAC : Disjoint A C) {a a' c c' : E}
    (ha : a ∈ A) (ha' : a' ∈ A) (hc : c ∈ C) (hc' : c' ∈ C)
    (hac : ⟪a, c⟫_ℝ = 0) (hac' : ⟪a', c'⟫_ℝ = 0) : a = a' ∧ c = c' := by
  obtain ⟨hAS, hA3, hAo⟩ := mem_bases.mp hA
  obtain ⟨hCS, hC3, hCo⟩ := mem_bases.mp hC
  have hca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hac
  have hca' : ⟪c', a'⟫_ℝ = 0 := by rw [real_inner_comm]; exact hac'
  by_cases haa : a = a'
  · refine ⟨haa, ?_⟩
    by_contra hcc
    subst haa
    exact Finset.disjoint_left.mp hAC ha
      (mem_base_of_orth h0 hR hC hc hc' hcc (hAS ha) hac hac')
  · exfalso
    by_cases hcc : c = c'
    · subst hcc
      exact Finset.disjoint_left.mp hAC
        (mem_base_of_orth h0 hR hA ha ha' haa (hCS hc) hca hca') hc
    · obtain ⟨y, hya, hya', hyA, hAeq⟩ := card_three_third hA3 ha ha' haa
      have hcy : ⟪c, y⟫_ℝ ≠ 0 := fun h =>
        Finset.disjoint_left.mp hAC
          (mem_base_of_orth h0 hR hA ha hyA hya.symm (hCS hc) hca h) hc
      have hcy' : ⟪c', y⟫_ℝ ≠ 0 := fun h =>
        Finset.disjoint_left.mp hAC
          (mem_base_of_orth h0 hR hA ha' hyA hya'.symm (hCS hc') hca' h) hc'
      have := frame_inner a a' y (h0 a (hAS ha)) (h0 a' (hAS ha')) (h0 y (hAS hyA))
        (hAo a ha a' ha' haa) (hAo a ha y hyA hya.symm) (hAo a' ha' y hyA hya'.symm) c c'
      rw [hCo c hc c' hc' hcc, hca, hca'] at this
      have ny : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (h0 y (hAS hyA)))
      have h2 : ⟪c, y⟫_ℝ * ⟪c', y⟫_ℝ / ‖y‖ ^ 2 ≠ 0 := div_ne_zero (mul_ne_zero hcy hcy') ny
      apply h2
      simp only [zero_mul, mul_zero, zero_div, zero_add] at this
      exact this.symm

end TenBases
