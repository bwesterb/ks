import BlockedCandidates.Examples

/-!
# A marked candidate that is not above `y`: the arc at a fixed height

`KK_le`: `C(z) - 2 H(z,y)` is at most the probability `Nn` that `z` is marked, `x` is a candidate and neither `y` nor its mirror image is one.
`cell_le`: this probability over a small interval of heights.  `arc_mark`, `arc_near`: two bounds for the length of the arc at one height.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace TwentyFiveExtra

open TriangleRules (E)
open TwoAverages Polygon Mates SharedWinner WeightedWinners BlockedCandidates StarBases
open PatternRule (dir)

/-- `x = ax 0` a candidate, `z = ax 1` marked, and neither `cos β • z + sin β • ax 2` nor `cos β • z - sin β • ax 2` a candidate. -/
def Nn (β s : ℝ) : Set E := {p | p ∈ Mark s ∧ √3 * (cos β * |⟪p, ax 1⟫_ℝ| + sin β * |⟪p, ax 2⟫_ℝ|) ≤ ‖p‖}

lemma m_cand (v : E) : MeasurableSet {p : E | Cand p v} := by
  unfold Cand; exact measurableSet_lt (by fun_prop) (by fun_prop)

lemma m_mark (s : ℝ) : MeasurableSet (Mark s) :=
  ((m_cand _).inter (m_cand _)).inter (((m_cand _).union (m_cand _)).compl)

lemma fr : Frame (ax 1) (ax 0) (ax 2) := frame_rot frame_ax

lemma refl_in (p v : E) : ⟪refl (ax 1) p, v⟫_ℝ = ⟪p, v⟫_ℝ - 2 * ⟪ax 1, p⟫_ℝ * ⟪ax 1, v⟫_ℝ := by
  rw [refl_apply fr.na, inner_sub_left, inner_smul_left]; simp

lemma refl_side (p : E) (t : ℝ) : ⟪refl (ax 1) p, at' (ax 0) (ax 2) t⟫_ℝ = ⟪p, at' (ax 0) (ax 2) t⟫_ℝ := by
  rw [refl_in, inner_at (p := ax 1), fr.ab, fr.ac]; simp

lemma refl_pole (p : E) : ⟪refl (ax 1) p, ax 1⟫_ℝ = -⟪p, ax 1⟫_ℝ := by
  rw [refl_in, real_inner_self_eq_norm_sq, fr.na, real_inner_comm]; ring

lemma ax_at0 : at' (ax 0) (ax 2) 0 = ax 0 := by simp [at']
lemma ax_at1 : at' (ax 0) (ax 2) (π / 2) = ax 2 := by simp [at']

lemma refl_mark (s : ℝ) (p : E) : refl (ax 1) p ∈ Mark s ↔ p ∈ Mark s := by
  have h0 : ⟪refl (ax 1) p, ax 0⟫_ℝ = ⟪p, ax 0⟫_ℝ := by have := refl_side p 0; rwa [ax_at0] at this
  simp only [Mark, mem_ofPred_eq, Cand, refl_side, refl_pole, h0, LinearIsometryEquiv.norm_map, neg_sq]

theorem KK_le {β s : ℝ} (c0 : 0 ≤ cos β) (s0 : 0 ≤ sin β) : KK β s ≤ dir.real (Nn β s) := by
  set M := Mark s
  set Y : Set E := {p | Cand p (at' (ax 1) (ax 2) β)}
  have mY : MeasurableSet Y := m_cand _
  have mM : MeasurableSet M := m_mark s
  have e : dir.real (refl (ax 1) ⁻¹' (M ∩ Y)) = dir.real (M ∩ Y) := by
    unfold Measure.real
    rw [(PatternRule.dir_preserving (refl (ax 1))).measure_preimage (mM.inter mY).nullMeasurableSet]
  have sub : M ⊆ Nn β s ∪ (M ∩ Y) ∪ refl (ax 1) ⁻¹' (M ∩ Y) := by
    intro p hp
    by_cases h1 : p ∈ Y
    · exact Or.inl (Or.inr ⟨hp, h1⟩)
    by_cases h2 : refl (ax 1) p ∈ Y
    · exact Or.inr ⟨(refl_mark s p).2 hp, h2⟩
    refine Or.inl (Or.inl ⟨hp, ?_⟩)
    have h3 : ⟪refl (ax 1) p, ax 2⟫_ℝ = ⟪p, ax 2⟫_ℝ := by have := refl_side p (π / 2); rwa [ax_at1] at this
    simp only [Y, mem_ofPred_eq, Cand, inner_at, refl_pole, h3, LinearIsometryEquiv.norm_map, not_lt] at h1 h2
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg p) |>.2
    rw [mul_pow, sq_sqrt (by norm_num)]
    rcases abs_cases ⟪p, ax 1⟫_ℝ with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases ⟪p, ax 2⟫_ℝ with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> nlinarith
  have := measureReal_mono (μ := dir) sub
  have h1 := measureReal_union_le (μ := dir) (Nn β s ∪ (M ∩ Y)) (refl (ax 1) ⁻¹' (M ∩ Y))
  have h2 := measureReal_union_le (μ := dir) (Nn β s) (M ∩ Y)
  unfold KK
  rw [e] at h1
  linarith

/-! ### Coordinates: the height `z` and the azimuth `u`, counted from `-ax 2` -/

/-- The condition on height and azimuth. -/
def Q (β s z u : ℝ) : Prop :=
  1 < 3 * z ^ 2 ∧ 1 < 3 * ((1 - z ^ 2) * sin u ^ 2) ∧ 3 * ((1 - z ^ 2) * cos (s + π / 2 - u) ^ 2) ≤ 1 ∧ 3 * ((1 - z ^ 2) * sin (s + π / 2 - u) ^ 2) ≤ 1 ∧
    √3 * (cos β * z + sin β * √((1 - z ^ 2) * cos u ^ 2)) ≤ 1

lemma fr' : Frame (ax 1) (-ax 2) (ax 0) := by
  have := fr
  exact ⟨this.na, by rw [norm_neg]; exact this.nc, this.nb, by rw [inner_neg_right, this.ac, neg_zero], this.ab,
    by rw [inner_neg_left, real_inner_comm, this.bc, neg_zero]⟩

lemma at_shift (t : ℝ) : at' (ax 0) (ax 2) t = at' (-ax 2) (ax 0) (t + π / 2) := by
  simp only [at', cos_add_pi_div_two, sin_add_pi_div_two, smul_neg, neg_smul, neg_neg]; rw [add_comm]

lemma char {β s : ℝ} {p : E} (hp : p ≠ 0) {α : ℝ} (hα : Az (ax 1) (-ax 2) (ax 0) p α) : p ∈ Nn β s ↔ Q β s (ht (ax 1) p) α := by
  have n := norm_pos_iff.2 hp
  have n2 : (0:ℝ) < ‖p‖ ^ 2 := by positivity
  set z := ht (ax 1) p with hz
  have hc : ∀ X : ℝ, ‖p‖ ^ 2 < 3 * (‖p‖ ^ 2 * X) ↔ 1 < 3 * X := fun X => by
    rw [show 3 * (‖p‖ ^ 2 * X) = ‖p‖ ^ 2 * (3 * X) by ring, lt_mul_iff_one_lt_right n2]
  have hc' : ∀ X : ℝ, 3 * (‖p‖ ^ 2 * X) ≤ ‖p‖ ^ 2 ↔ 3 * X ≤ 1 := fun X => by
    rw [show 3 * (‖p‖ ^ 2 * X) = ‖p‖ ^ 2 * (3 * X) by ring, mul_le_iff_le_one_right n2]
  have p1 : ⟪p, ax 1⟫_ℝ ^ 2 = ‖p‖ ^ 2 * z ^ 2 := ht_sq hp
  have p0 : ⟪p, ax 0⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ((1 - z ^ 2) * sin α ^ 2) := by
    have := hα (π / 2); rw [cos_pi_div_two_sub] at this
    simpa [at'] using this
  have p2 : ⟪p, ax 2⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ((1 - z ^ 2) * cos α ^ 2) := by
    have := hα 0; rw [zero_sub, cos_neg] at this
    simpa [at'] using this
  have a1 : |⟪p, ax 1⟫_ℝ| = ‖p‖ * z := by rw [hz, ht]; field_simp
  have a2 : |⟪p, ax 2⟫_ℝ| = ‖p‖ * √((1 - z ^ 2) * cos α ^ 2) := by
    rw [← sqrt_sq_eq_abs, p2, sqrt_mul n2.le, sqrt_sq n.le]
  have q1 := hα (s + π / 2)
  have q2 := hα (s + π / 2 + π / 2)
  rw [show s + π / 2 + π / 2 - α = (s + π / 2 - α) + π / 2 by ring, cos_add_pi_div_two, neg_sq] at q2
  rw [← at_shift, ← hz] at q1 q2
  have l : √3 * (cos β * (‖p‖ * z) + sin β * (‖p‖ * √((1 - z ^ 2) * cos α ^ 2))) ≤ ‖p‖ ↔ √3 * (cos β * z + sin β * √((1 - z ^ 2) * cos α ^ 2)) ≤ 1 := by
    rw [show √3 * (cos β * (‖p‖ * z) + sin β * (‖p‖ * √((1 - z ^ 2) * cos α ^ 2))) = ‖p‖ * (√3 * (cos β * z + sin β * √((1 - z ^ 2) * cos α ^ 2))) by ring]
    exact mul_le_iff_le_one_right n
  simp only [Nn, Mark, mem_ofPred_eq, Cand, q1, q2, p0, p1, a1, a2, hc, not_or, not_lt, hc', l, Q]
  tauto

/-- **The probability over the heights in `[lo, hi)`**, if the arc at every such height has diameter at most `w`. -/
theorem cell_le {β s lo hi w : ℝ} (hl : lo ≤ hi) (w0 : 0 ≤ w)
    (h : ∀ z ∈ Ico lo hi, ∀ u ∈ Ioc 0 π, ∀ u' ∈ Ioc 0 π, Q β s z u → Q β s z u' → |u - u'| ≤ w) :
    π * dir.real (Nn β s ∩ {p | ht (ax 1) p ∈ Ico lo hi}) ≤ (hi - lo) * w := by
  have hπ := pi_pos
  let P : Set (ℝ × ℝ) := {q | q.1 ∈ Ico lo hi ∧ Q β s q.1 q.2}
  have mP : MeasurableSet P := by
    have a1 : MeasurableSet {q : ℝ × ℝ | 1 < 3 * q.1 ^ 2} := measurableSet_lt (by fun_prop) (by fun_prop)
    have a2 : MeasurableSet {q : ℝ × ℝ | 1 < 3 * ((1 - q.1 ^ 2) * sin q.2 ^ 2)} := measurableSet_lt (by fun_prop) (by fun_prop)
    have a3 : MeasurableSet {q : ℝ × ℝ | 3 * ((1 - q.1 ^ 2) * cos (s + π / 2 - q.2) ^ 2) ≤ 1} := measurableSet_le (by fun_prop) (by fun_prop)
    have a4 : MeasurableSet {q : ℝ × ℝ | 3 * ((1 - q.1 ^ 2) * sin (s + π / 2 - q.2) ^ 2) ≤ 1} := measurableSet_le (by fun_prop) (by fun_prop)
    have a5 : MeasurableSet {q : ℝ × ℝ | √3 * (cos β * q.1 + sin β * √((1 - q.1 ^ 2) * cos q.2 ^ 2)) ≤ 1} := measurableSet_le (by fun_prop) (by fun_prop)
    exact (measurable_fst measurableSet_Ico).inter (a1.inter (a2.inter (a3.inter (a4.inter a5))))
  have b1 : MeasurableSet {p : E | √3 * (cos β * |⟪p, ax 1⟫_ℝ| + sin β * |⟪p, ax 2⟫_ℝ|) ≤ ‖p‖} := measurableSet_le (by fun_prop) (by fun_prop)
  have mN : MeasurableSet (Nn β s) := (m_mark s).inter b1
  have key := polar fr' (A := Nn β s ∩ {p | ht (ax 1) p ∈ Ico lo hi}) (mN.inter (measurable_ht _ measurableSet_Ico)) mP
    (fun z u => by
      have e : s + π / 2 - (u + π) = (s + π / 2 - u) - π := by ring
      simp only [P, Q, mem_ofPred_eq, e, cos_sub_pi, sin_sub_pi, sin_add_pi, cos_add_pi, neg_sq])
    (fun p hp α hα => by
      simp only [mem_inter_iff, mem_ofPred_eq, P, char hp hα]; tauto)
  let R : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (0:ℝ) 1 ∧ q ∈ P}
  have mR : MeasurableSet R := (measurable_fst measurableSet_Icc).inter mP
  have k2 : ∫⁻ u in Ioc 0 π, volume {z | z ∈ Icc (0:ℝ) 1 ∧ (z, u) ∈ P} = ∫⁻ z, (volume.restrict (Ioc 0 π)) {u | (z, u) ∈ R} := by
    have a := Measure.prod_apply (μ := (volume : Measure ℝ)) (ν := volume.restrict (Ioc 0 π)) mR
    have b := Measure.prod_apply_symm (μ := (volume : Measure ℝ)) (ν := volume.restrict (Ioc 0 π)) mR
    exact b.symm.trans a
  have k3 : ∀ z, (volume.restrict (Ioc 0 π)) {u | (z, u) ∈ R} ≤ (Ico lo hi).indicator (fun _ => ENNReal.ofReal w) z := by
    intro z
    by_cases hz : z ∈ Ico lo hi
    · have mz : MeasurableSet {u | (z, u) ∈ R} := measurable_prodMk_left mR
      rw [indicator_of_mem hz, Measure.restrict_apply mz]
      refine (Real.volume_le_diam _).trans (Metric.ediam_le fun u hu u' hu' => ?_)
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (h z hz u hu.2 u' hu'.2 hu.1.2.2 hu'.1.2.2)
    · rw [indicator_of_notMem hz]
      have : {u | (z, u) ∈ R} = ∅ := by
        ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun g => hz g.2.1
      rw [this]; simp
  have k4 : ENNReal.ofReal π * dir (Nn β s ∩ {p | ht (ax 1) p ∈ Ico lo hi}) ≤ ENNReal.ofReal ((hi - lo) * w) := by
    rw [key, k2]
    refine (lintegral_mono k3).trans ?_
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico, mul_comm, ENNReal.ofReal_mul (by linarith)]
  have k5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top k4
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal (mul_nonneg (by linarith) w0)] at k5

/-! ### The arc at one height -/

/-- Only the distance of `x`, `y` counts. -/
lemma arc_near {M u u' : ℝ} (hu : u ∈ Ioc 0 π) (hu' : u' ∈ Ioc 0 π) (h : |cos u| ≤ M) (h' : |cos u'| ≤ M) : |u - u'| ≤ 2 * arcsin M := by
  have k : ∀ v ∈ Ioc 0 π, |cos v| ≤ M → |π / 2 - v| ≤ arcsin M := fun v hv h => by
    have e : π / 2 - v = arcsin (cos v) := by
      rw [← sin_pi_div_two_sub, arcsin_sin (by linarith [hv.2]) (by linarith [hv.1])]
    rw [e, abs_le]
    refine ⟨?_, monotone_arcsin (abs_le.1 h).2⟩
    rw [← arcsin_neg]; exact monotone_arcsin (abs_le.1 h).1
  have a := abs_le.1 (k u hu h); have b := abs_le.1 (k u' hu' h')
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- Two points of the circle in the gaps of width `2 q - 1`: their distance `k` is small or large. -/
lemma gap {C D C' D' k q : ℝ} (r3 : D ^ 2 + C ^ 2 = 1) (r4 : D' ^ 2 + C' ^ 2 = 1) (b : C ^ 2 ≤ q) (c : D ^ 2 ≤ q) (b' : C' ^ 2 ≤ q) (c' : D' ^ 2 ≤ q)
    (qh : 1 ≤ 2 * q) (q1 : q ≤ 1) (d2 : k = C * C' + D * D') (k1 : 2 * q - 1 < k) : 1 - (2 * q - 1) ^ 2 ≤ k ^ 2 := by
  have k2 : k ^ 2 = C ^ 2 * C' ^ 2 + D ^ 2 * D' ^ 2 + 2 * (C * D) * (C' * D') := by rw [d2]; ring
  have w1 : (2 * (C * D)) ^ 2 = 1 - (C ^ 2 - D ^ 2) ^ 2 := by linear_combination -(-(C ^ 2 + D ^ 2) - 1) * r3
  have w2 : (2 * (C' * D')) ^ 2 = 1 - (C' ^ 2 - D' ^ 2) ^ 2 := by linear_combination -(-(C' ^ 2 + D' ^ 2) - 1) * r4
  have w3 : 2 * k ^ 2 - 1 = (C ^ 2 - D ^ 2) * (C' ^ 2 - D' ^ 2) + (2 * (C * D)) * (2 * (C' * D')) := by
    rw [k2]
    have e3 : D ^ 2 = 1 - C ^ 2 := by linarith
    have e4 : D' ^ 2 = 1 - C' ^ 2 := by linarith
    rw [e3, e4]; ring
  have v1 : |C ^ 2 - D ^ 2| ≤ 2 * q - 1 := by rw [abs_le]; constructor <;> linarith
  have v2 : |C' ^ 2 - D' ^ 2| ≤ 2 * q - 1 := by rw [abs_le]; constructor <;> linarith
  set x := C ^ 2 - D ^ 2; set x' := C' ^ 2 - D' ^ 2; set y := 2 * (C * D); set y' := 2 * (C' * D')
  have v3 : |x * x'| ≤ (2 * q - 1) ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul v1 v2 (abs_nonneg _) (by linarith)
  have v4 : 1 - (2 * q - 1) ^ 2 ≤ |y * y'| := by
    have q4 : 0 ≤ 1 - (2 * q - 1) ^ 2 := by nlinarith
    have x1 : x ^ 2 ≤ (2 * q - 1) ^ 2 := sq_le_sq' (abs_le.1 v1).1 (abs_le.1 v1).2
    have x2 : x' ^ 2 ≤ (2 * q - 1) ^ 2 := sq_le_sq' (abs_le.1 v2).1 (abs_le.1 v2).2
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs, mul_pow, w1, w2, sq (1 - (2 * q - 1) ^ 2)]
    exact mul_le_mul (by linarith) (by linarith) q4 (by linarith)
  have k0 : 0 < k := by linarith
  have k3 : 1 - (2 * q - 1) ^ 2 ≤ k ^ 2 := by
    rcases abs_cases (y * y') with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at v4; linarith [(abs_le.1 v3).1]
    · exfalso
      rw [e] at v4
      have : k ^ 2 ≤ (2 * q - 1) ^ 2 := by linarith [(abs_le.1 v3).2]
      exact absurd (pow_lt_pow_left₀ k1 (by linarith) two_ne_zero) (not_lt.2 this)
  exact k3

/-- Only the marks count: the arc lies in one of the gaps between the two bases. -/
lemma arc_mark {β s z M u u' : ℝ} (hu : u ∈ Ioc 0 π) (hu' : u' ∈ Ioc 0 π) (h : Q β s z u) (h' : Q β s z u') (M0 : 0 ≤ M) (M1 : 2 * M ^ 2 ≤ 1)
    (hM : (1 - 2 * M ^ 2) ^ 2 * (3 - 3 * z ^ 2) ^ 2 ≤ 4 * (2 - 3 * z ^ 2)) : |u - u'| ≤ 2 * arcsin M := by
  obtain ⟨z1, a, b, c, -⟩ := h
  obtain ⟨-, a', b', c', -⟩ := h'
  have r1 := sin_sq_add_cos_sq u
  have r2 := sin_sq_add_cos_sq u'
  have d1 := cos_sub u u'
  have s1 : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2
  have s2 : 0 ≤ sin u' := sin_nonneg_of_nonneg_of_le_pi hu'.1.le hu'.2
  have d2 : cos (u - u') = cos (s + π / 2 - u) * cos (s + π / 2 - u') + sin (s + π / 2 - u) * sin (s + π / 2 - u') := by
    rw [← cos_sub, ← cos_neg]; congr 1; ring
  have r3 := sin_sq_add_cos_sq (s + π / 2 - u)
  have r4 := sin_sq_add_cos_sq (s + π / 2 - u')
  set S := sin u; set S' := sin u'; set K := cos u; set K' := cos u'
  set C := cos (s + π / 2 - u); set C' := cos (s + π / 2 - u'); set D := sin (s + π / 2 - u); set D' := sin (s + π / 2 - u')
  set k := cos (u - u')
  set r := 1 - z ^ 2 with hr
  have r0 : 0 < r := by
    by_contra hh
    nlinarith [mul_nonneg (not_lt.1 hh |> neg_nonneg.2) (sq_nonneg S)]
  -- c2 = 1 / (3 r)
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / (3 * r) := ⟨_, rfl⟩
  have q3 : 3 * (r * q) = 1 := by rw [hq]; field_simp
  have q0 : 0 < q := by rw [hq]; positivity
  have t1 : ∀ X, 1 < 3 * (r * X) → q < X := fun X h => by
    by_contra hh; nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hh) r0.le]
  have t2 : ∀ X, 3 * (r * X) ≤ 1 → X ≤ q := fun X h => by
    by_contra hh; nlinarith [mul_lt_mul_of_pos_left (not_le.1 hh) r0]
  have a := t1 _ a; have a' := t1 _ a'; have b := t2 _ b; have b' := t2 _ b'; have c := t2 _ c; have c' := t2 _ c'
  have qh : 1 ≤ 2 * q := by linarith
  have q1 : q < 1 := by linarith [sq_nonneg K]
  -- `k > 2 q - 1`
  have k1 : 2 * q - 1 < k := by
    have e1 : q < S * S' := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, sq q]; exact mul_lt_mul'' a a' q0.le q0.le
    have e2 : -(1 - q) ≤ K * K' := by linarith [sq_nonneg (K + K'), show (K + K') ^ 2 = K ^ 2 + K' ^ 2 + 2 * (K * K') by ring]
    rw [d1]; linarith
  -- `k ^ 2 ≤ (2 q - 1) ^ 2` or `k ^ 2 ≥ 1 - (2 q - 1) ^ 2`
  have k3 : 1 - (2 * q - 1) ^ 2 ≤ k ^ 2 := gap r3 r4 b c b' c' qh q1.le d2 k1
  have k4 : 1 - 2 * M ^ 2 ≤ k := by
    refine abs_le_of_sq_le_sq' (le_trans ?_ k3) (by linarith) |>.2
    have e : (1 - 2 * M ^ 2) ^ 2 * (3 * r) ^ 2 ≤ 4 * (3 * r - 1) := by rw [hr]; rw [show 3 * (1 - z ^ 2) = 3 - 3 * z ^ 2 by ring]; linarith [hM]
    have := mul_le_mul_of_nonneg_right e (sq_nonneg q)
    have e2 : (1 - 2 * M ^ 2) ^ 2 * (3 * r) ^ 2 * q ^ 2 = (1 - 2 * M ^ 2) ^ 2 := by
      linear_combination (1 - 2 * M ^ 2) ^ 2 * (3 * (r * q) + 1) * q3
    have e3 : 4 * (3 * r - 1) * q ^ 2 = 1 - (2 * q - 1) ^ 2 := by linear_combination 4 * q * q3
    rw [e2, e3] at this; exact this
  have M2 : M ≤ 1 := (pow_le_one_iff_of_nonneg M0 two_ne_zero).1 (by linarith [sq_nonneg M])
  by_contra hh
  have hh := not_le.1 hh
  have g0 := arcsin_nonneg.2 M0
  have lt := cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * arcsin M) (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]) hh
  rw [cos_abs, cos_two_mul, cos_sq', sin_arcsin (by linarith) M2] at lt
  linarith

end TwentyFiveExtra
