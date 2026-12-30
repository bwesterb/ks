import CriticalFields.Graphs

/-! # Six fixed rays reveal the field (049c, section 1); no colouring is used -/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField

namespace CriticalFields

variable {V : Type}

theorem cosSq_smul (p q : E) {r : ℝ} (hr : r ≠ 0) : cosSq p (r • q) = cosSq p q := by
  unfold cosSq
  rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow |r|, sq_abs, mul_pow r,
    show ‖p‖ ^ 2 * (r ^ 2 * ‖q‖ ^ 2) = r ^ 2 * (‖p‖ ^ 2 * ‖q‖ ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

theorem cosSq_eq (p q : E) : cosSq p q = (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) ^ 2 /
    ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) := by
  unfold cosSq
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- `|p|²` in coordinates. -/
def nsq (p : E) : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

theorem nsq_ne {p : E} (hp : p ≠ 0) : nsq p ≠ 0 := by
  intro h
  apply hp; unfold nsq at h
  ext i
  have : p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  fin_cases i
  · exact this.1
  · exact this.2.1
  · exact this.2.2

/-- **The projector.**  Its entries are combinations of the squared cosines with the six rays. -/
theorem proj_mem {x : V → E} (h : HasSix x) {F : Subfield ℝ} {p : E}
    (hF : ∀ w, cosSq p (x w) ∈ F) (i j : Fin 3) : p i * p j / nsq p ∈ F := by
  have d : ∀ i, p i * p i / nsq p ∈ F := by
    intro i
    obtain ⟨v, r, hr, e⟩ := h.axis i
    have := hF v
    rw [e, cosSq_smul _ _ hr, cosSq_eq] at this
    convert this using 1
    fin_cases i <;> simp [Fields.toE, nsq, sq]
  by_cases hij : i = j
  · subst hij; exact d i
  obtain ⟨v, r, hr, e⟩ := h.diag i j hij
  have := hF v
  rw [e, cosSq_smul _ _ hr] at this
  have e : p i * p j / nsq p = cosSq p (Fields.toE (Pi.single i 1 + Pi.single j 1))
      - (p i * p i / nsq p + p j * p j / nsq p) / 2 := by
    by_cases h0 : nsq p = 0
    · have : p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 := by
        unfold nsq at h0
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
      rw [cosSq_eq]; simp [h0, this.1, this.2.1, this.2.2]
    rw [cosSq_eq, ← nsq]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [Fields.toE]; field_simp; ring)
  rw [e]
  exact F.sub_mem this (F.div_mem (F.add_mem (d i) (d j)) (ofNat_mem F 2))

/-- **Section 1.**  With the six rays in the set, all ratios of coordinates lie in `F`. -/
theorem ratio_mem {x : V → E} (h : HasSix x) (h0 : ∀ v, x v ≠ 0) (v : V) (i j : Fin 3) :
    x v i / x v j ∈ cosField x := by
  have hF : ∀ w, cosSq (x v) (x w) ∈ cosField x := fun w => Subfield.subset_closure ⟨v, w, rfl⟩
  by_cases hj : x v j = 0
  · rw [hj, div_zero]; exact Subfield.zero_mem _
  have := (cosField x).div_mem (proj_mem h hF i j) (proj_mem h hF j j)
  rwa [div_div_div_cancel_right₀ (nsq_ne (h0 v)), mul_div_mul_right _ _ hj] at this

/-- `F` is not larger than a field with all coordinates (after a change of lengths). -/
theorem cosField_le_of {x : V → E} {K : Subfield ℝ}
    (h : ∀ v, ∃ r : ℝ, r ≠ 0 ∧ ∃ y : Fin 3 → ℝ, (∀ i, y i ∈ K) ∧ x v = r • Fields.toE y) :
    cosField x ≤ K := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨v, w, rfl⟩
  obtain ⟨r, hr, y, hy, e⟩ := h v
  obtain ⟨s, hs, z, hz, f⟩ := h w
  have comm : ∀ p q : E, cosSq p q = cosSq q p := fun p q => by
    unfold cosSq; rw [real_inner_comm, mul_comm]
  rw [e, f, cosSq_smul _ _ hs, comm, cosSq_smul _ _ hr, cosSq_eq]
  simp only [Fields.toE]
  exact K.div_mem (K.pow_mem (K.add_mem (K.add_mem (K.mul_mem (hz 0) (hy 0)) (K.mul_mem (hz 1) (hy 1)))
    (K.mul_mem (hz 2) (hy 2))) 2) (K.mul_mem
      (K.add_mem (K.add_mem (K.pow_mem (hz 0) 2) (K.pow_mem (hz 1) 2)) (K.pow_mem (hz 2) 2))
      (K.add_mem (K.add_mem (K.pow_mem (hy 0) 2) (K.pow_mem (hy 1) 2)) (K.pow_mem (hy 2) 2)))

/-- `F` is the field of all ratios of coordinates. -/
theorem cosField_eq_ratios {x : V → E} (h : HasSix x) (h0 : ∀ v, x v ≠ 0) :
    cosField x = Subfield.closure {r | ∃ v i j, r = x v i / x v j} := by
  apply le_antisymm
  · refine cosField_le_of fun v => ?_
    obtain ⟨j, hj⟩ : ∃ j, x v j ≠ 0 := by
      by_contra hn; push Not at hn; exact h0 v (by ext i; exact hn i)
    refine ⟨x v j, hj, fun i => x v i / x v j, fun i => Subfield.subset_closure ⟨v, i, j, rfl⟩, ?_⟩
    ext i; simp [Fields.toE, mul_div_cancel₀ _ hj]
  · refine Subfield.closure_le.2 ?_
    rintro _ ⟨v, i, j, rfl⟩
    exact ratio_mem h h0 v i j

end CriticalFields
