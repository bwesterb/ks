import CubicCurve.Pairs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# The curve in the words of the text, and its partners
-/

set_option linter.unusedSectionVars false

namespace CubicCurve

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {o : ι}

/-- `d` is an admissible threshold for `f` (with `f o = 1`): a root of equation (1) of the text
between all other values of `f` and 1. -/
structure Threshold (p : ι → ℝ) (o : ι) (f : ι → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  lt_one : d < 1
  above : ∀ i, i ≠ o → f i < d
  root : ∑ i, p i * f i ^ 2 / (d - f i) = 0

/-- `Φ` of the text. -/
noncomputable def Phi (p f : ι → ℝ) (d : ℝ) : ℝ := ∑ i, p i * Real.log |(d - f i) / d|

theorem isolates_inv_smul {f : ι → ℝ} (h1 : f o = 1) {d : ℝ} (hd : 0 < d) :
    Isolates o (d⁻¹ • f) ↔ d < 1 ∧ ∀ i, i ≠ o → f i < d := by
  simp only [Isolates, Pi.smul_apply, smul_eq_mul, h1, mul_one, one_lt_inv₀ hd]
  refine and_congr_right fun _ => forall₂_congr fun i _ => ?_
  rw [inv_mul_lt_iff₀ hd, mul_one]

theorem isolates_pos {f : ι → ℝ} (h1 : f o = 1) {t : ℝ} (h : Isolates o (t • f)) : 0 < t := by
  have := h.1
  simp only [Pi.smul_apply, smul_eq_mul, h1, mul_one] at this
  linarith

theorem potential_inv_smul (p f : ι → ℝ) {d : ℝ} (hd : 0 < d) :
    potential p (d⁻¹ • f) = Phi p f d := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (d⁻¹ • f) i - 1 = -((d - f i) / d) := by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp; ring
  rw [this, abs_neg]

theorem ne_of_threshold {f : ι → ℝ} (h1 : f o = 1) {d : ℝ} (hd : d < 1)
    (h : ∀ i, i ≠ o → f i < d) (i : ι) : d - f i ≠ 0 := by
  by_cases hi : i = o
  · rw [hi, h1]; linarith
  · linarith [h i hi]

theorem partner_mean_iff {f : ι → ℝ} (hf : mean p f = 0) (h1 : f o = 1) {d : ℝ} (hd : 0 < d)
    (hd1 : d < 1) (h : ∀ i, i ≠ o → f i < d) :
    mean p (partner (d⁻¹ • f)) = 0 ↔ ∑ i, p i * f i ^ 2 / (d - f i) = 0 := by
  have ne := ne_of_threshold h1 hd1 h
  have e : ∑ i, p i * f i ^ 2 / (d - f i) = -(d * mean p (partner (d⁻¹ • f))) - mean p f := by
    simp only [mean, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := ne i
    have h3 : d⁻¹ * f i - 1 ≠ 0 := by
      intro q
      apply h2
      field_simp at q
      linarith
    have h4 : partner (d⁻¹ • f) i = -(f i / (d - f i)) := by
      simp only [partner, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_iff h3]
      field_simp
      ring
    rw [h4]
    field_simp
    ring
  rw [e, hf, sub_zero, neg_eq_zero, mul_eq_zero]
  exact ⟨Or.inr, fun q => q.resolve_left hd.ne'⟩

/-- **The curve is the curve of the text**: for `f` of mean zero with value 1 at `o`. -/
theorem onCurve_iff {f : ι → ℝ} (hf : mean p f = 0) (h1 : f o = 1) :
    OnCurve p o f ↔ ∃ d, Threshold p o f d ∧ Phi p f d = 0 := by
  constructor
  · rintro ⟨t, ht⟩
    have t0 := isolates_pos h1 ht.isolates
    have d0 := inv_pos.2 t0
    obtain ⟨h2, h3, h4⟩ := ht
    rw [← inv_inv t] at h2 h3 h4
    have h5 := (isolates_inv_smul h1 d0).1 h2
    rw [potential_inv_smul _ _ d0] at h3
    exact ⟨t⁻¹, ⟨d0, h5.1, h5.2, (partner_mean_iff hf h1 d0 h5.1 h5.2).1 h4⟩, h3⟩
  · rintro ⟨d, ⟨d0, d1, ha, hr⟩, hP⟩
    exact ⟨d⁻¹, (isolates_inv_smul h1 d0).2 ⟨d1, ha⟩, by rw [potential_inv_smul _ _ d0, hP],
      (partner_mean_iff hf h1 d0 d1 ha).2 hr⟩

/-- A root exists when some other value is positive (and all are below 1). -/
theorem exists_threshold (hp : IsWeight p) {f : ι → ℝ} (h1 : f o = 1)
    (hlt : ∀ i, i ≠ o → f i < 1) {k : ι} (hk : k ≠ o) (hk0 : 0 < f k)
    (hmax : ∀ i, i ≠ o → f i ≤ f k) : ∃ d, Threshold p o f d := by
  classical
  set m := f k with hm
  have m1 : m < 1 := hlt k hk
  set S : ℝ → ℝ := fun d => ∑ i, p i * f i ^ 2 / (d - f i) with hS
  have split : ∀ d, S d = p o / (d - 1) + ∑ i ∈ Finset.univ.erase o, p i * f i ^ 2 / (d - f i) := by
    intro d
    rw [hS]
    simp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o), h1, one_pow, mul_one]
  have po := hp.pos o
  -- a point near `m` where the sum is positive
  obtain ⟨x, mx, x1, hx⟩ : ∃ x, m < x ∧ x < (1 + m) / 2 ∧ 0 < S x := by
    have q0 : 0 < p k * m ^ 2 := mul_pos (hp.pos k) (pow_pos hk0 2)
    set r := min ((1 - m) / 4) (p k * m ^ 2 * (1 - m) / (4 * p o)) with hr
    have r0 : 0 < r := lt_min (by linarith) (div_pos (mul_pos q0 (by linarith)) (by linarith))
    have r1 : r ≤ (1 - m) / 4 := min_le_left _ _
    have r2 : r * (4 * p o) ≤ p k * m ^ 2 * (1 - m) :=
      (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    refine ⟨m + r, by linarith, by linarith, ?_⟩
    rw [split]
    have a1 : p k * m ^ 2 / r ≤ ∑ i ∈ Finset.univ.erase o, p i * f i ^ 2 / (m + r - f i) := by
      have := Finset.single_le_sum (f := fun i => p i * f i ^ 2 / (m + r - f i))
        (s := Finset.univ.erase o) (fun i hi => div_nonneg (mul_nonneg (hp.pos i).le (sq_nonneg _))
          (by linarith [hmax i (Finset.ne_of_mem_erase hi)])) (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
      simpa [← hm] using this
    have a2 : -(p k * m ^ 2 / r) < p o / (m + r - 1) := by
      rw [← neg_div_neg_eq (p o), neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by linarith) r0]
      nlinarith [mul_pos q0 (show 0 < 1 - m by linarith), mul_pos r0 po,
        mul_nonneg q0.le (show 0 ≤ (1 - m) / 4 - r by linarith)]
    linarith
  -- a point near 1 where it is negative
  obtain ⟨y, my, y1, hy⟩ : ∃ y, (1 + m) / 2 < y ∧ y < 1 ∧ S y < 0 := by
    set C := ∑ i ∈ Finset.univ.erase o, p i * f i ^ 2 * (2 / (1 - m)) with hC
    have C0 : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (hp.pos i).le (sq_nonneg _)) (div_nonneg (by norm_num) (by linarith))
    set r := min ((1 - m) / 4) (p o / (2 * (C + 1))) with hr
    have r0 : 0 < r := lt_min (by linarith) (div_pos po (by linarith))
    have r1 : r ≤ (1 - m) / 4 := min_le_left _ _
    have r2 : r * (2 * (C + 1)) ≤ p o := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    refine ⟨1 - r, by linarith, by linarith, ?_⟩
    rw [split]
    have a1 : ∑ i ∈ Finset.univ.erase o, p i * f i ^ 2 / (1 - r - f i) ≤ C := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp.pos i).le (sq_nonneg _))
      have := hmax i (Finset.ne_of_mem_erase hi)
      rw [← inv_div, inv_le_inv₀ (by linarith) (by linarith)]
      linarith
    have a2 : p o / (1 - r - 1) < -C := by
      rw [show 1 - r - 1 = -r by ring, div_neg, neg_lt_neg_iff, lt_div_iff₀ r0]
      nlinarith
    linarith
  have hc : ContinuousOn S (Set.Icc x y) := by
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.div continuousOn_const
      (by fun_prop) fun d hd => ?_
    exact ne_of_threshold h1 (by linarith [hd.2]) (fun i hi => by linarith [hmax i hi, hd.1]) i
  obtain ⟨d, hd, hd0⟩ := intermediate_value_Icc' (by linarith : x ≤ y) hc ⟨hy.le, hx.le⟩
  exact ⟨d, by linarith [hd.1], by linarith [hd.2], fun i hi => by linarith [hmax i hi, hd.1], hd0⟩

/-- The partner of a function on the curve is on the curve. -/
theorem partner_mul {F : ι → ℝ} (h : Isolates o F) (i : ι) : (F i - 1) * (partner F i - 1) = 1 := by
  have : F i - 1 ≠ 0 := left_ne_zero_of_mul (h.mul_pos h i).ne'
  rw [partner]; field_simp; ring

theorem partner_isolates {F : ι → ℝ} (h : Isolates o F) : Isolates o (partner F) := by
  refine ⟨?_, fun i hi => ?_⟩
  · have := partner_mul h o
    have h1 := h.1
    by_contra hn
    push Not at hn
    nlinarith
  · have := partner_mul h i
    have h1 := h.2 i hi
    by_contra hn
    push Not at hn
    nlinarith

theorem partner_partner {F : ι → ℝ} (h : Isolates o F) : partner (partner F) = F := by
  funext i
  have e := partner_mul h i
  have : partner F i - 1 ≠ 0 := right_ne_zero_of_mul (by rw [e]; exact one_ne_zero)
  rw [partner, div_eq_iff this]
  linarith

theorem mul_partner {F : ι → ℝ} (h : Isolates o F) : F * partner F = F + partner F := by
  funext i
  have e := partner_mul h i
  simp only [Pi.mul_apply, Pi.add_apply]
  linarith

theorem partner_potential {F : ι → ℝ} (h : Isolates o F) :
    potential p (partner F) = -potential p F := by
  rw [eq_neg_iff_add_eq_zero, potential, potential, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e := partner_mul h i
  rw [← mul_add, ← Real.log_mul, ← abs_mul, mul_comm (partner F i - 1), e]
  · simp
  · exact abs_ne_zero.2 (right_ne_zero_of_mul (by rw [e]; exact one_ne_zero))
  · exact abs_ne_zero.2 (left_ne_zero_of_mul (by rw [e]; exact one_ne_zero))

/-- **The rays on the curve come in perpendicular pairs whose frame is a zero frame.** -/
theorem Boundary.partner {F : ι → ℝ} (hF : mean p F = 0) (h : Boundary p o F) :
    Boundary p o (partner F) ∧ CubicCurve.partner (partner F) = F ∧ mean p (F * partner F) = 0 ∧
      ∀ k, mean p (F * k) = 0 → mean p (CubicCurve.partner F * k) = 0 →
        mean p (F * CubicCurve.partner F * k) = 0 := by
  have i := h.isolates
  refine ⟨⟨partner_isolates i, by rw [partner_potential i, h.potential_zero, neg_zero],
    by rw [partner_partner i, hF]⟩, partner_partner i, ?_, fun k h1 h2 => ?_⟩
  · rw [mul_partner i, mean_add, hF, h.partner_mean, add_zero]
  · rw [mul_partner i, add_mul, mean_add, h1, h2, add_zero]

/-- A root of equation (1) is the best multiple. -/
theorem potential_le (hp : IsWeight p) {f : ι → ℝ} (hf : mean p f = 0) {s t : ℝ}
    (hs : Isolates o (s • f)) (hr : mean p (partner (s • f)) = 0) (ht : Isolates o (t • f)) :
    potential p (t • f) ≤ potential p (s • f) := by
  have ms : mean p (s • f) = 0 := by rw [mean_smul, hf, mul_zero]
  have mt : mean p (t • f) = 0 := by rw [mean_smul, hf, mul_zero]
  have k := potential_add_le hp mt hr (ht.mul_pos (partner_isolates hs))
  have s0 : s ≠ 0 := by
    rintro rfl
    have := hs.1
    norm_num at this
  have e : mean p ((t • f) * partner (s • f)) = 0 := by
    have : t • f = (t / s) • (s • f) := by rw [smul_smul, div_mul_cancel₀ _ s0]
    rw [this, mean_smul_mul, mul_partner hs, mean_add, ms, hr]; ring
  rw [e, partner_potential hs] at k
  linarith

/-- No ray is both strictly inside and on the curve. -/
theorem Inside.not_onCurve (hp : IsWeight p) {f : ι → ℝ} (hf : mean p f = 0) (h : Inside p o f) :
    ¬OnCurve p o f := by
  rintro ⟨s, hs⟩
  obtain ⟨t, ht, h0⟩ := h
  linarith [potential_le hp hf hs.isolates hs.partner_mean ht, hs.potential_zero]

/-- **The inside is the inside of the text**: all other values are at most 0 (the triangle), or
`Φ > 0` at the root of equation (1). -/
theorem inside_iff (hp : IsWeight p) {f : ι → ℝ} (hf : mean p f = 0) (h1 : f o = 1) :
    Inside p o f ↔ (∀ i, i ≠ o → f i ≤ 0) ∨ ∃ d, Threshold p o f d ∧ 0 < Phi p f d := by
  classical
  constructor
  · rintro ⟨t, ht, h0⟩
    by_cases hn : ∀ i, i ≠ o → f i ≤ 0
    · exact Or.inl hn
    right
    push Not at hn
    obtain ⟨j, hj, hj0⟩ := hn
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.erase o) f
      ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩
    have t0 := isolates_pos h1 ht
    have t1 := ht.1
    simp only [Pi.smul_apply, smul_eq_mul, h1, mul_one] at t1
    obtain ⟨d, hd⟩ := exists_threshold hp h1 (fun i hi => by
        have := ht.2 i hi
        simp only [Pi.smul_apply, smul_eq_mul] at this
        by_contra hq
        push Not at hq
        nlinarith) (Finset.ne_of_mem_erase hk)
      (hj0.trans_le (hmax j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)))
      (fun i hi => hmax i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩))
    refine ⟨d, hd, ?_⟩
    rw [← potential_inv_smul _ _ hd.pos]
    exact h0.trans_le (potential_le hp hf ((isolates_inv_smul h1 hd.pos).2 ⟨hd.lt_one, hd.above⟩)
      ((partner_mean_iff hf h1 hd.pos hd.lt_one hd.above).2 hd.root) ht)
  · rintro (h | ⟨d, hd, h0⟩)
    · refine ⟨3, ⟨by simp [h1], fun i hi => ?_⟩, Finset.sum_pos' (fun i _ => ?_)
        ⟨o, Finset.mem_univ o, ?_⟩⟩
      · simp only [Pi.smul_apply, smul_eq_mul]; linarith [h i hi]
      · refine mul_nonneg (hp.pos i).le (Real.log_nonneg ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hi : i = o
        · rw [hi, h1]; norm_num
        · rw [abs_of_neg (by linarith [h i hi])]; linarith [h i hi]
      · refine mul_pos (hp.pos o) (Real.log_pos ?_)
        simp only [Pi.smul_apply, smul_eq_mul, h1]; norm_num
    · exact ⟨d⁻¹, (isolates_inv_smul h1 hd.pos).2 ⟨hd.lt_one, hd.above⟩,
        by rw [potential_inv_smul _ _ hd.pos]; exact h0⟩

/-- The selection depends on the ray only. -/
theorem selected_smul [LinearOrder ι] {f : ι → ℝ} {c : ℝ} (hc : c ≠ 0) :
    Selected p o (c • f) ↔ Selected p o f := by
  have key : ∀ (c : ℝ) (g : ι → ℝ), Selected p o (c • g) → Selected p o g := by
    rintro c g (⟨t, h⟩ | ⟨t, h⟩) <;> rw [smul_smul] at h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩
  refine ⟨key c f, fun h => key c⁻¹ _ ?_⟩
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul]

end CubicCurve
