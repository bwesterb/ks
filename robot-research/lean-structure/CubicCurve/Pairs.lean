import CubicCurve.Statement

/-!
# The pair rule: no two perpendicular rays are selected

One inequality replaces sections 1 to 4 of the text.  If `F, G` have mean zero and `F - 1, G - 1`
have the same sign at every point, then
`E(F G) = E((F - 1)(G - 1)) - 1 ≥ E log ((F - 1)(G - 1)) = potential F + potential G`.
-/

set_option linter.unusedSectionVars false

namespace CubicCurve

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {o : ι}

theorem mean_add (p f g : ι → ℝ) : mean p (f + g) = mean p f + mean p g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_smul (p : ι → ℝ) (t : ℝ) (f : ι → ℝ) : mean p (t • f) = t * mean p f := by
  simp only [mean, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mean_smul_mul (p : ι → ℝ) (t : ℝ) (f g : ι → ℝ) :
    mean p ((t • f) * g) = t * mean p (f * g) := by
  rw [smul_mul_assoc, mean_smul]

theorem mean_mul_smul (p : ι → ℝ) (t : ℝ) (f g : ι → ℝ) :
    mean p (f * (t • g)) = t * mean p (f * g) := by
  rw [mul_smul_comm, mean_smul]

/-- The gap in the inequality is a sum of nonnegative terms. -/
theorem mean_mul_eq {F G : ι → ℝ} (hF : mean p F = 0) (hG : mean p G = 0)
    (h : ∀ i, 0 < (F i - 1) * (G i - 1)) :
    mean p (F * G) = potential p F + potential p G +
      ∑ i, p i * ((F i - 1) * (G i - 1) - 1 - Real.log ((F i - 1) * (G i - 1))) := by
  have e : ∀ i, p i * Real.log ((F i - 1) * (G i - 1)) =
      p i * Real.log |F i - 1| + p i * Real.log |G i - 1| := by
    intro i
    have h1 : F i - 1 ≠ 0 := left_ne_zero_of_mul (h i).ne'
    have h2 : G i - 1 ≠ 0 := right_ne_zero_of_mul (h i).ne'
    rw [Real.log_mul h1 h2, Real.log_abs, Real.log_abs, mul_add]
  unfold mean at hF hG
  unfold mean potential
  calc ∑ i, p i * (F * G) i = ∑ i, ((p i * Real.log |F i - 1| + p i * Real.log |G i - 1|) +
        p i * ((F i - 1) * (G i - 1) - 1 - Real.log ((F i - 1) * (G i - 1))) +
        (p i * F i + p i * G i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← e, Pi.mul_apply]
        ring
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [hF, hG]
        ring

/-- The inequality. -/
theorem potential_add_le (hp : IsWeight p) {F G : ι → ℝ} (hF : mean p F = 0)
    (hG : mean p G = 0) (h : ∀ i, 0 < (F i - 1) * (G i - 1)) :
    potential p F + potential p G ≤ mean p (F * G) := by
  rw [mean_mul_eq hF hG h]
  have : 0 ≤ ∑ i, p i * ((F i - 1) * (G i - 1) - 1 - Real.log ((F i - 1) * (G i - 1))) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp.pos i).le
      (by linarith [Real.log_le_sub_one_of_pos (h i)])
  linarith

/-- Equality only for partners. -/
theorem partner_of_eq (hp : IsWeight p) {F G : ι → ℝ} (hF : mean p F = 0)
    (hG : mean p G = 0) (h : ∀ i, 0 < (F i - 1) * (G i - 1))
    (e : mean p (F * G) = potential p F + potential p G) (i : ι) :
    (F i - 1) * (G i - 1) = 1 := by
  rw [mean_mul_eq hF hG h] at e
  have h0 : ∑ i, p i * ((F i - 1) * (G i - 1) - 1 - Real.log ((F i - 1) * (G i - 1))) = 0 := by
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp.pos i).le
      (by linarith [Real.log_le_sub_one_of_pos (h i)])] at h0
  have h1 := (mul_eq_zero.1 (h0 i (Finset.mem_univ i))).resolve_left (hp.pos i).ne'
  by_contra hne
  linarith [Real.log_lt_sub_one_of_pos (h i) hne]

theorem Isolates.mul_pos {F G : ι → ℝ} (hF : Isolates o F) (hG : Isolates o G) (i : ι) :
    0 < (F i - 1) * (G i - 1) := by
  by_cases hi : i = o
  · subst hi
    exact _root_.mul_pos (by linarith [hF.1]) (by linarith [hG.1])
  · exact mul_pos_of_neg_of_neg (by linarith [hF.2 i hi]) (by linarith [hG.2 i hi])

/-- Two partners are not both first. -/
theorem First.not_both [LinearOrder ι] {F G : ι → ℝ} (h : ∀ i, (F i - 1) * (G i - 1) = 1)
    (hF : First F) (hG : First G) : False := by
  have h' : ∀ i, |F i - 1| * |G i - 1| = 1 := fun i => by rw [← abs_mul, h i, abs_one]
  obtain ⟨j, hj, hj1⟩ := hF
  obtain ⟨k, hk, hk1⟩ := hG
  rcases lt_trichotomy j k with l | l | l
  · have := h' j
    rw [hk j l] at this
    linarith
  · subst l
    nlinarith [h' j]
  · have := h' k
    rw [hj k l] at this
    linarith

/-- **The pair rule**, for any finite number of points: two selected functions of mean zero are not
orthogonal. -/
theorem pair_rule [LinearOrder ι] (hp : IsWeight p) {f g : ι → ℝ} (hf : mean p f = 0)
    (hg : mean p g = 0) (sf : Selected p o f) (sg : Selected p o g) : mean p (f * g) ≠ 0 := by
  intro hfg
  have key : ∀ s t : ℝ, Isolates o (s • f) → Isolates o (t • g) →
      potential p (s • f) + potential p (t • g) ≤ 0 ∧
      (potential p (s • f) + potential p (t • g) = 0 →
        ∀ i, ((s • f) i - 1) * ((t • g) i - 1) = 1) := by
    intro s t h1 h2
    have e : mean p ((s • f) * (t • g)) = 0 := by rw [mean_smul_mul, mean_mul_smul, hfg]; ring
    have m1 : mean p (s • f) = 0 := by rw [mean_smul, hf, mul_zero]
    have m2 : mean p (t • g) = 0 := by rw [mean_smul, hg, mul_zero]
    refine ⟨e ▸ potential_add_le hp m1 m2 (h1.mul_pos h2), fun z => ?_⟩
    exact partner_of_eq hp m1 m2 (h1.mul_pos h2) (by rw [e, z])
  rcases sf with ⟨s, h1, q1⟩ | ⟨s, b1, c1⟩ <;> rcases sg with ⟨t, h2, q2⟩ | ⟨t, b2, c2⟩
  · linarith [(key s t h1 h2).1]
  · linarith [(key s t h1 b2.isolates).1, b2.potential_zero]
  · linarith [(key s t b1.isolates h2).1, b1.potential_zero]
  · exact First.not_both ((key s t b1.isolates b2.isolates).2
      (by rw [b1.potential_zero, b2.potential_zero, add_zero])) c1 c2

/-- One of two partners is first, if their mean is zero. -/
theorem first_or [LinearOrder ι] (hp : IsWeight p) {F G : ι → ℝ} (hF : mean p F = 0)
    (iF : Isolates o F) (h : ∀ i, (F i - 1) * (G i - 1) = 1) : First F ∨ First G := by
  classical
  have h' : ∀ i, |F i - 1| * |G i - 1| = 1 := fun i => by rw [← abs_mul, h i, abs_one]
  have ex : (Finset.univ.filter fun i => |F i - 1| ≠ 1).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hn
    have h0 : ∀ i, 0 ≤ F i := by
      intro i
      have := hn (Finset.mem_univ i)
      push Not at this
      linarith [(abs_le.1 this.le).1]
    have h1 : 0 < mean p F := by
      refine Finset.sum_pos' (fun i _ => mul_nonneg (hp.pos i).le (h0 i)) ⟨o, Finset.mem_univ o, ?_⟩
      exact _root_.mul_pos (hp.pos o) (by linarith [iF.1])
    linarith
  have hm := Finset.min'_mem _ ex
  set j := Finset.min' _ ex with hj
  have hb : ∀ i, i < j → |F i - 1| = 1 := by
    intro i hi
    by_contra hne
    exact absurd (Finset.min'_le _ i (by simp [hne])) (not_le.2 hi)
  rcases lt_or_gt_of_ne (Finset.mem_filter.1 hm).2 with l | l
  · refine Or.inr ⟨j, fun i hi => by have := h' i; rw [hb i hi] at this; linarith, ?_⟩
    have := h' j
    have h0 : 0 ≤ |G j - 1| := abs_nonneg _
    by_contra hle
    nlinarith [abs_nonneg (F j - 1)]
  · exact Or.inl ⟨j, hb, l⟩

end CubicCurve
