import SavingsProof.Area

/-!
# `LL`, `CC`, `JJ` as integrals over one angle

`ll_le`, `cc_le`, `jj_le`: the bounds (they are the exact values, but only `≤` is needed).  `near_le`, `far_le`: the integral for `JJ` without the positive part.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace SavingsProof

open TriangleRules (E)
open TwoAverages Polygon Mates SharedWinner WeightedWinners BlockedCandidates
open PatternRule (dir)

/-- The height at which a ray at the azimuth distance `s` stops to be stronger than the pole. -/
noncomputable def ff (s : ℝ) : ℝ := √(cos s ^ 2 / (1 + cos s ^ 2))

lemma ff_arg (s : ℝ) : 0 ≤ cos s ^ 2 / (1 + cos s ^ 2) := by positivity

lemma ff_eq (s : ℝ) : |wave 1 s| = ff s := by
  unfold wave ff
  rw [one_mul, abs_div, abs_of_pos (root_pos _), sqrt_div (sq_nonneg _), sqrt_sq_eq_abs]

lemma cont_ff : Continuous ff := by
  have : ff = fun s => |wave 1 s| := funext fun s => (ff_eq s).symm
  rw [this]; exact (continuous_wave 1).abs

lemma le_ff {z s : ℝ} (z0 : 0 ≤ z) (h : z ^ 2 ≤ (1 - z ^ 2) * cos s ^ 2) : z ≤ ff s := by
  refine le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (by positivity)]; linarith

lemma ff_le {z s : ℝ} (z0 : 0 ≤ z) (h : (1 - z ^ 2) * cos s ^ 2 ≤ z ^ 2) : ff s ≤ z := by
  refine sqrt_le_iff.2 ⟨z0, ?_⟩
  rw [div_le_iff₀ (by positivity)]; linarith

lemma ff_mono {s t : ℝ} (h : cos t ^ 2 ≤ cos s ^ 2) : ff t ≤ ff s := by
  refine sqrt_le_sqrt ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

lemma ff_anti {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ π / 2) : ff t ≤ ff s :=
  ff_mono (pow_le_pow_left₀ (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1) (cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h) 2)

lemma m_share' (v : E) : Measurable fun p : E => TakeOver.share p v := m_share v

lemma m_and {X : Type} [MeasurableSpace X] {p q : X → Prop} (h1 : MeasurableSet {x | p x}) (h2 : MeasurableSet {x | q x}) : MeasurableSet {x | p x ∧ q x} := h1.inter h2
lemma m_nor {X : Type} [MeasurableSpace X] {p q : X → Prop} (h1 : MeasurableSet {x | p x}) (h2 : MeasurableSet {x | q x}) : MeasurableSet {x | ¬(p x ∨ q x)} :=
  (h1.union h2).compl

/-- The shares at a direction of height `z` and azimuth `α`. -/
lemma sh_at {a b c p : E} (h : Frame a b c) {α : ℝ} (hα : Az a b c p α) (t : ℝ) :
    TakeOver.share p (at' b c t) = ‖p‖ ^ 2 * ((1 - ht a p ^ 2) * cos (t - α) ^ 2) := by
  have n : ‖at' b c t‖ = 1 := by
    have := h.turn t; exact this.nb
  rw [share_sq n, hα t]

lemma at0 (b c : E) : at' b c 0 = b := by simp [at']
lemma at1 (b c : E) : at' b c (π / 2) = c := by simp [at']

/-- The frame with the private ray at the pole. -/
lemma frV : Frame (ax 1) (ax 0) (ax 2) := frame_rot frame_ax

theorem ll_le {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ π / 2) : LL θ ≤ 10 ^ 7 / π * Ps ff θ := by
  have hπ := pi_pos
  have h := frV
  have sP : ∀ {p : E}, p ≠ 0 → TakeOver.share p (ax 1) = ‖p‖ ^ 2 * ht (ax 1) p ^ 2 := fun hp => by rw [share_sq h.na, ht_sq hp]
  have m : MeasurableSet (ReflectedRepairs.Lost (ax 1) (ax 0) (ax 2) (at' (ax 0) (ax 2) θ)) :=
    ((measurableSet_lt (m_share' _) (m_share' _)).inter (measurableSet_lt (m_share' _) (m_share' _))).inter (measurableSet_lt (m_share' _) (m_share' _))
  have key := band cont_ff h m
    (P := {q : ℝ × ℝ | ((1 - q.1 ^ 2) * cos (0 - q.2) ^ 2 < q.1 ^ 2 ∧ (1 - q.1 ^ 2) * cos (π / 2 - q.2) ^ 2 < q.1 ^ 2) ∧
      q.1 ^ 2 < (1 - q.1 ^ 2) * cos (θ - q.2) ^ 2})
    (((measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))).inter (measurableSet_lt (by fun_prop) (by fun_prop)))
    (fun z u => by
      have e : ∀ t : ℝ, cos (t - (u + π)) ^ 2 = cos (t - u) ^ 2 := fun t => by
        rw [show t - (u + π) = t - u - π by ring, cos_sub_pi, neg_sq]
      simp only [mem_ofPred_eq, e])
    (fun p hp α hα => by
      have n : (0:ℝ) < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
      have a := sh_at h hα 0; have b := sh_at h hα (π / 2)
      rw [at0] at a; rw [at1] at b
      simp only [ReflectedRepairs.Lost, mem_ofPred_eq, a, b, sP hp, sh_at h hα θ, mul_lt_mul_iff_right₀ n])
    (κ := 0) t0 t1 (fun s => by unfold ff; rw [cos_neg]) (fun s => by unfold ff; rw [cos_add_pi, neg_sq]) (fun s t => ff_anti)
    (fun z u z0 z1 hz => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hz
      rw [zero_sub, cos_neg] at h1
      rw [← cos_neg, neg_sub] at h2 h3
      simp only [zero_add]
      exact ⟨ff_le z0 h1.le, ff_le z0 h2.le, le_ff z0 h3.le⟩)
  unfold BlockedCandidates.LL
  calc _ = 10 ^ 7 / π * (π * dir.real (ReflectedRepairs.Lost (ax 1) (ax 0) (ax 2) (at' (ax 0) (ax 2) θ))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

theorem cc_le {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ π / 2) : CC θ ≤ 10 ^ 7 / 2 / π * Ps kk θ := by
  have hπ := pi_pos
  have h := frV
  have m : MeasurableSet {p : E | (Cand p (ax 1) ∧ Cand p (at' (ax 0) (ax 2) θ)) ∧ ¬(Cand p (ax 0) ∨ Cand p (ax 2))} :=
    ((measurable_cand _).inter (measurable_cand _)).inter ((measurable_cand _).union (measurable_cand _)).compl
  have ck := continuous_kk
  have key := band ck h m
    (P := {q : ℝ × ℝ | (z1 < q.1 ∧ q.1 < z1 + kk (θ - q.2)) ∧ ¬(q.1 < z1 + kk (0 - q.2) ∨ q.1 < z1 + kk (π / 2 - q.2))})
    (m_and (m_and (measurableSet_lt (by fun_prop) (by fun_prop)) (measurableSet_lt (by fun_prop) (by fun_prop)))
      (m_nor (measurableSet_lt (by fun_prop) (by fun_prop)) (measurableSet_lt (by fun_prop) (by fun_prop))))
    (fun z u => by
      have e : ∀ t : ℝ, kk (t - (u + π)) = kk (t - u) := fun t => by rw [← kk_per (t - (u + π))]; congr 1; ring
      simp only [mem_ofPred_eq, e])
    (fun p hp α hα => by
      simp only [mem_ofPred_eq, cand_pole (a := ax 1) hp]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have a := cand_at h.na hp hα 0 h1; have b := cand_at h.na hp hα (π / 2) h1
        rw [at0] at a; rw [at1] at b
        exact ⟨⟨h1, (cand_at h.na hp hα θ h1).1 h2⟩, by rwa [a, b] at h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have a := cand_at h.na hp hα 0 h1; have b := cand_at h.na hp hα (π / 2) h1
        rw [at0] at a; rw [at1] at b
        exact ⟨⟨h1, (cand_at h.na hp hα θ h1).2 h2⟩, by rwa [a, b]⟩)
    (κ := z1) t0 t1 kk_neg kk_per (fun s t h0 h h1 => kk_anti (by rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans h)]) (by rwa [abs_of_nonneg (h0.trans h)]))
    (fun z u z0 z1 hz => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hz
      rw [zero_sub, kk_neg, not_or, not_lt, not_lt] at h3
      rw [← kk_neg, neg_sub] at h2
      rw [← kk_neg (u - π / 2), neg_sub]
      exact ⟨h3.1, h3.2, h2.le⟩)
  unfold CC
  calc _ = 10 ^ 7 / 2 / π * (π * dir.real {p : E | (Cand p (ax 1) ∧ Cand p (at' (ax 0) (ax 2) θ)) ∧ ¬(Cand p (ax 0) ∨ Cand p (ax 2))}) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

/-- The height at which the share of the mate is `1/2`; `0` if this happens at no height. -/
noncomputable def hh2 (u : ℝ) : ℝ := √(1 - 1 / (2 * max (cos u ^ 2) (1 / 2)))

lemma cont_hh2 : Continuous hh2 := by
  unfold hh2
  refine continuous_sqrt.comp (continuous_const.sub (Continuous.div continuous_const (by fun_prop) fun u => ?_))
  have p : (0:ℝ) < max (cos u ^ 2) (1 / 2) := lt_max_of_lt_right (by norm_num)
  positivity

lemma hh2_eq {u : ℝ} (h : 1 / 2 ≤ cos u ^ 2) : hh2 u = √(1 - 1 / (2 * cos u ^ 2)) := by unfold hh2; rw [max_eq_left h]

lemma refl_at (p : E) (θ : ℝ) : TakeOver.share (StarBases.refl (ax 0) p) (at' (ax 0) (ax 2) θ) = TakeOver.share p (at' (ax 0) (ax 2) (-θ)) := by
  have h := frame_ax
  have n : ∀ t, ‖at' (ax 0) (ax 2) t‖ = 1 := fun t => (frV.turn t).nb
  rw [share_sq (n _), share_sq (n _), refl_apply h.na]
  unfold at'
  rw [cos_neg, sin_neg]
  simp only [inner_sub_left, inner_add_right, inner_smul_right, real_inner_smul_left, h.ac, inner_self_one h.na, real_inner_comm p (ax 0)]
  ring

lemma refl_ax1 (p : E) : TakeOver.share (StarBases.refl (ax 0) p) (ax 1) = TakeOver.share p (ax 1) := by
  have h := frame_ax
  rw [share_sq h.nb, share_sq h.nb, refl_apply h.na, inner_sub_left, real_inner_smul_left, h.ab, mul_zero, sub_zero]

theorem jj_le (θ : ℝ) : JJ θ ≤ 2 * 10 ^ 7 / π * ∫ u in (0:ℝ)..(π / 4), max (|wave 1 (u + θ)| - hh2 u) 0 := by
  have hπ := pi_pos
  have h := frV
  have m := m_bad (ax 0) (ax 1) (ax 2) (at' (ax 0) (ax 2) θ)
  have key := petal h m
    (P := {q : ℝ × ℝ | ((q.1 ^ 2 < (1 - q.1 ^ 2) * cos (0 - q.2) ^ 2 ∧ (1 - q.1 ^ 2) * cos (π / 2 - q.2) ^ 2 < (1 - q.1 ^ 2) * cos (0 - q.2) ^ 2) ∧
      2 * ((1 - q.1 ^ 2) * cos (0 - q.2) ^ 2) ≤ 1) ∧ q.1 ^ 2 ≤ (1 - q.1 ^ 2) * cos (θ - q.2) ^ 2 ∧ q.1 ^ 2 ≤ (1 - q.1 ^ 2) * cos (-θ - q.2) ^ 2})
    (m_and (m_and (m_and (measurableSet_lt (by fun_prop) (by fun_prop)) (measurableSet_lt (by fun_prop) (by fun_prop))) (measurableSet_le (by fun_prop) (by fun_prop)))
      (m_and (measurableSet_le (by fun_prop) (by fun_prop)) (measurableSet_le (by fun_prop) (by fun_prop))))
    (fun z u => by
      have e : ∀ t : ℝ, cos (t - (u + π)) ^ 2 = cos (t - u) ^ 2 := fun t => by
        rw [show t - (u + π) = t - u - π by ring, cos_sub_pi, neg_sq]
      simp only [mem_ofPred_eq, e])
    (fun p hp α hα => by
      have n : (0:ℝ) < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
      have a := sh_at h hα 0; have b := sh_at h hα (π / 2)
      rw [at0] at a; rw [at1] at b
      have sP : TakeOver.share p (ax 1) = ‖p‖ ^ 2 * ht (ax 1) p ^ 2 := by rw [share_sq h.na, ht_sq hp]
      have two : ∀ x : ℝ, 2 * (‖p‖ ^ 2 * x) ≤ ‖p‖ ^ 2 ↔ 2 * x ≤ 1 := fun x => by
        rw [show 2 * (‖p‖ ^ 2 * x) = ‖p‖ ^ 2 * (2 * x) by ring]; exact mul_le_iff_le_one_right n
      simp only [BadS, SinksCandidates.Blocked, mem_inter_iff, mem_ofPred_eq, refl_at, refl_ax1, a, b, sP, sh_at h hα, mul_lt_mul_iff_right₀ n, two, not_lt,
        mul_le_mul_iff_right₀ n])
    (θ := θ) (w := wave 1) (H := hh2) (continuous_wave 1) cont_hh2
    (fun s => by unfold wave; rw [cos_pi_sub, mul_neg, neg_sq, neg_div, abs_neg]) (fun s => by unfold hh2; rw [cos_pi_sub, neg_sq])
    (fun z u z0 z1 hz => by
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hz
      rw [zero_sub, cos_neg] at h1 h2 h3
      rw [cos_pi_div_two_sub] at h2
      rw [← cos_neg, neg_sub] at h4
      rw [← cos_neg, show -(-θ - u) = u + θ by ring] at h5
      have q0 : 0 < 1 - z ^ 2 := by nlinarith [sq_nonneg (cos u), sq_nonneg z]
      have cs := lt_of_mul_lt_mul_left h2 q0.le
      have c1 : 1 / 2 ≤ cos u ^ 2 := by linarith [sin_sq_add_cos_sq u]
      refine ⟨cs, ?_, by rw [ff_eq]; exact le_ff z0 h5, by rw [ff_eq]; exact le_ff z0 h4⟩
      rw [hh2_eq c1]
      refine sqrt_le_iff.2 ⟨z0, ?_⟩
      have : 1 - z ^ 2 ≤ 1 / (2 * cos u ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith)
  have e : JJ θ = 10 ^ 7 * dir.real (BadS (ax 0) (ax 1) (ax 2) (at' (ax 0) (ax 2) θ)) := rfl
  rw [e]
  calc _ = 10 ^ 7 / π * (π * dir.real (BadS (ax 0) (ax 1) (ax 2) (at' (ax 0) (ax 2) θ))) := by field_simp
    _ ≤ 10 ^ 7 / π * _ := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-! ### The point where the integrand changes its sign -/

/-- The azimuth where the great circle meets the circle of share `1/2`. -/
noncomputable def u0 (θ : ℝ) : ℝ := arctan (sin θ / (√2 - cos θ))

lemma root2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
lemma root2_gt : 1 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
lemma den_pos (θ : ℝ) : 0 < √2 - cos θ := by linarith [root2_gt, cos_le_one θ]

lemma cos_u {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ π / 4) : 0 < cos u ∧ 1 / 2 ≤ cos u ^ 2 := by
  have hπ := pi_pos
  have c0 : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨c0, ?_⟩
  have := (sin_sq_le h0 h1).2
  linarith [sin_sq_add_cos_sq u]

lemma factor (u θ : ℝ) : cos (u + θ) ^ 2 - (cos u ^ 2 - sin u ^ 2) =
    ((√2 - cos θ) * sin u - sin θ * cos u) * ((√2 + cos θ) * sin u + sin θ * cos u) := by
  have a := sin_sq_add_cos_sq θ
  rw [cos_add]
  linear_combination (cos u ^ 2 + sin u ^ 2) * a - sin u ^ 2 * root2

section
variable {u θ : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ π / 4) (t0 : 0 ≤ θ) (t1 : θ ≤ π / 2)
include h0 h1 t0 t1

lemma above (h : u0 θ ≤ u) : hh2 u ≤ |wave 1 (u + θ)| := by
  have hπ := pi_pos
  obtain ⟨c0, c1⟩ := cos_u h0 h1
  have s0 : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have S0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi t0 (by linarith)
  have C0 : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) t1
  have t : sin θ / (√2 - cos θ) ≤ tan u := by
    rw [← tan_arctan (sin θ / _)]
    exact strictMonoOn_tan.monotoneOn (arctan_mem_Ioo _) ⟨by linarith, by linarith⟩ h
  rw [tan_eq_sin_div_cos, div_le_div_iff₀ (den_pos θ) c0] at t
  have f := factor u θ
  have : 0 ≤ ((√2 - cos θ) * sin u - sin θ * cos u) * ((√2 + cos θ) * sin u + sin θ * cos u) := by
    have := sub_nonneg.2 t
    refine mul_nonneg (by linarith) (by positivity)
  rw [ff_eq, hh2_eq c1]; unfold ff
  refine sqrt_le_sqrt ?_
  have e := sin_sq_add_cos_sq u
  generalize cos (u + θ) ^ 2 = D at *
  have D0 : cos u ^ 2 - sin u ^ 2 ≤ D := by linarith
  have D1 : 0 ≤ D := by linarith
  rw [show 1 - 1 / (2 * cos u ^ 2) = (2 * cos u ^ 2 - 1) / (2 * cos u ^ 2) by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma below (h : u ≤ u0 θ) : |wave 1 (u + θ)| ≤ hh2 u := by
  have hπ := pi_pos
  obtain ⟨c0, c1⟩ := cos_u h0 h1
  have s0 : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have S0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi t0 (by linarith)
  have C0 : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) t1
  have t : tan u ≤ sin θ / (√2 - cos θ) := by
    rw [← tan_arctan (sin θ / _)]
    exact strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ (arctan_mem_Ioo _) h
  rw [tan_eq_sin_div_cos, div_le_div_iff₀ c0 (den_pos θ)] at t
  have f := factor u θ
  have : ((√2 - cos θ) * sin u - sin θ * cos u) * ((√2 + cos θ) * sin u + sin θ * cos u) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [ff_eq, hh2_eq c1]; unfold ff
  refine sqrt_le_sqrt ?_
  have e := sin_sq_add_cos_sq u
  have D1 := sq_nonneg (cos (u + θ))
  generalize cos (u + θ) ^ 2 = D at *
  have D0 : D ≤ cos u ^ 2 - sin u ^ 2 := by linarith
  rw [show 1 - 1 / (2 * cos u ^ 2) = (2 * cos u ^ 2 - 1) / (2 * cos u ^ 2) by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
end

lemma u0_mem {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ π / 2) : 0 ≤ u0 θ ∧ u0 θ ≤ π / 4 := by
  have S0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi t0 (by linarith [pi_pos])
  have d := den_pos θ
  refine ⟨arctan_nonneg.2 (by positivity), ?_⟩
  rw [← arctan_one]
  refine arctan_strictMono.monotone ?_
  rw [div_le_one d]
  have := sin_sq_add_cos_sq θ
  nlinarith [root2, sq_nonneg (sin θ - cos θ), sqrt_nonneg (2:ℝ), abs_le_of_sq_le_sq (a := sin θ + cos θ) (b := √2) (by nlinarith [root2, sq_nonneg (sin θ - cos θ)]) (sqrt_nonneg 2)]

/-- The integral with a fixed sign `σ` of the wave. -/
noncomputable def Ph (σ θ : ℝ) : ℝ := σ * (Pr (wave 1) (π / 4 + θ) - Pr (wave 1) (u0 θ + θ)) - (Pr hh2 (π / 4) - Pr hh2 (u0 θ))

lemma ph_ge {σ θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ π / 2) (hσ : ∀ u, u0 θ ≤ u → u ≤ π / 4 → |wave 1 (u + θ)| = σ * wave 1 (u + θ)) :
    ∫ u in (0:ℝ)..(π / 4), max (|wave 1 (u + θ)| - hh2 u) 0 ≤ Ph σ θ := by
  obtain ⟨a, b⟩ := u0_mem t0 t1
  have cw := continuous_wave 1
  have ch := cont_hh2
  have cD : Continuous fun u => max (|wave 1 (u + θ)| - hh2 u) 0 := by fun_prop
  have cs : Continuous fun u => wave 1 (u + θ) := by fun_prop
  have cs' : Continuous fun u => σ * wave 1 (u + θ) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (cD.intervalIntegrable 0 (u0 θ)) (cD.intervalIntegrable (u0 θ) (π / 4))]
  have i1 : ∫ u in (0:ℝ)..(u0 θ), max (|wave 1 (u + θ)| - hh2 u) 0 ≤ ∫ u in (0:ℝ)..(u0 θ), (0:ℝ) :=
    intervalIntegral.integral_mono_on a (cD.intervalIntegrable _ _) (by simp) fun u hu =>
      max_le (by linarith [below hu.1 (hu.2.trans b) t0 t1 hu.2]) le_rfl
  have i2 : ∫ u in (u0 θ)..(π / 4), max (|wave 1 (u + θ)| - hh2 u) 0 ≤ ∫ u in (u0 θ)..(π / 4), (σ * wave 1 (u + θ) - hh2 u) :=
    intervalIntegral.integral_mono_on b (cD.intervalIntegrable _ _) ((cs'.sub ch).intervalIntegrable _ _) fun u hu => by
      have := above (a.trans hu.1) hu.2 t0 t1 hu.1
      rw [← hσ u hu.1 hu.2]
      exact max_le le_rfl (by linarith)
  rw [intervalIntegral.integral_sub (cs'.intervalIntegrable _ _) (ch.intervalIntegrable _ _), pr_sub ch, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun u => wave 1 u), pr_sub cw] at i2
  simp only [intervalIntegral.integral_zero] at i1
  unfold Ph; linarith

theorem jj_near {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ π / 4) : JJ θ ≤ 2 * 10 ^ 7 / π * Ph 1 θ := by
  have hπ := pi_pos
  refine (jj_le θ).trans (mul_le_mul_of_nonneg_left (ph_ge t0 (by linarith) fun u h1 h2 => ?_) (by positivity))
  have := (u0_mem t0 (by linarith)).1
  have c : 0 ≤ cos (u + θ) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  rw [one_mul, abs_of_nonneg (by unfold wave; positivity)]

/-- At the crossing the wave has the value `(√2 cos θ - 1) / (√2 (√2 - cos θ))`. -/
lemma wave_cross (θ : ℝ) : wave 1 (u0 θ + θ) = (√2 * cos θ - 1) / (√2 * (√2 - cos θ)) := by
  have d := den_pos θ
  have r := root2
  have r0 : 0 < √2 := by linarith [root2_gt]
  have a := sin_sq_add_cos_sq θ
  set x := sin θ / (√2 - cos θ) with hx
  have p : 0 < 1 + x ^ 2 := by positivity
  have q := sqrt_pos.2 p
  have q2 := sq_sqrt p.le
  have ex : x * (√2 - cos θ) = sin θ := by rw [hx]; field_simp
  have c : cos (u0 θ + θ) = (√2 * cos θ - 1) / (√2 - cos θ) / √(1 + x ^ 2) := by
    unfold u0; rw [← hx, cos_add, cos_arctan, sin_arctan]
    field_simp
    have : x * sin θ * (√2 - cos θ) = sin θ ^ 2 := by linear_combination sin θ * ex
    linear_combination (-1 : ℝ) * this - a
  set y := (√2 * cos θ - 1) / (√2 - cos θ) with hy
  have ey : y * (√2 - cos θ) = √2 * cos θ - 1 := by rw [hy]; field_simp
  have xy : x ^ 2 + y ^ 2 = 1 := by
    rw [hx, hy, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
    linear_combination a + (cos θ ^ 2 - 1) * r
  unfold wave
  rw [one_mul, c]
  have e : 1 + (y / √(1 + x ^ 2)) ^ 2 = (√2 / √(1 + x ^ 2)) ^ 2 := by
    rw [div_pow y, div_pow √2, q2, r, eq_div_iff p.ne', add_mul, div_mul_cancel₀ _ p.ne']; linarith
  rw [e, sqrt_sq (by positivity)]
  rw [div_div_div_cancel_right₀ q.ne', hy, div_div, mul_comm (√2 - cos θ)]

/-- At the crossing the two heights agree. -/
lemma cross_eq {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ π / 2) : hh2 (u0 θ) = |wave 1 (u0 θ + θ)| :=
  have m := u0_mem t0 t1
  le_antisymm (above m.1 m.2 t0 t1 le_rfl) (below m.1 m.2 t0 t1 le_rfl)

lemma cross_sign (θ : ℝ) : (1 ≤ √2 * cos θ → 0 ≤ wave 1 (u0 θ + θ)) ∧ (√2 * cos θ ≤ 1 → wave 1 (u0 θ + θ) ≤ 0) := by
  have d := den_pos θ
  have r0 : 0 < √2 := by linarith [root2_gt]
  rw [wave_cross]
  exact ⟨fun h => div_nonneg (by linarith) (by positivity), fun h => div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)⟩

theorem jj_far {θ : ℝ} (t0 : π / 4 ≤ θ) (t1 : θ ≤ π / 2) : JJ θ ≤ 2 * 10 ^ 7 / π * Ph (-1) θ := by
  have hπ := pi_pos
  have r0 : 0 < √2 := by linarith [root2_gt]
  refine (jj_le θ).trans (mul_le_mul_of_nonneg_left (ph_ge (by linarith) t1 fun u h1 h2 => ?_) (by positivity))
  have m := u0_mem (θ := θ) (by linarith) t1
  have c1 : √2 * cos θ ≤ 1 := by
    have := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) t0
    rw [cos_pi_div_four] at this
    nlinarith [root2]
  have w := (cross_sign θ).2 c1
  have c0 : cos (u0 θ + θ) ≤ 0 := by
    by_contra h
    push Not at h
    have : 0 < wave 1 (u0 θ + θ) := by unfold wave; positivity
    linarith
  have c : cos (u + θ) ≤ 0 := (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)).trans c0
  rw [neg_one_mul, abs_of_nonpos]
  unfold wave
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _)

/-- **The derivative**: the crossing point does not contribute. -/
theorem hasDerivAt_ph {σ θ : ℝ} (hσ : hh2 (u0 θ) = σ * wave 1 (u0 θ + θ)) :
    HasDerivAt (Ph σ) (σ * (wave 1 (π / 4 + θ) - wave 1 (u0 θ + θ))) θ := by
  have d := den_pos θ
  obtain ⟨u', hu⟩ : ∃ u', HasDerivAt u0 u' θ :=
    ⟨_, ((hasDerivAt_sin θ).div ((hasDerivAt_cos θ).const_sub √2) d.ne').arctan⟩
  have w1 := (hasDerivAt_pr (continuous_wave 1) (π / 4 + θ)).comp θ ((hasDerivAt_id θ).const_add (π / 4))
  have k : HasDerivAt (fun θ => u0 θ + θ) (u' + 1) θ := hu.add (hasDerivAt_id θ)
  have w2 := HasDerivAt.comp (h₂ := Pr (wave 1)) (h := fun θ => u0 θ + θ) θ (hasDerivAt_pr (continuous_wave 1) (u0 θ + θ)) k
  have w3 := (hasDerivAt_pr cont_hh2 (u0 θ)).comp θ hu
  refine (((w1.sub w2).const_mul σ).sub (w3.const_sub (Pr hh2 (π / 4)))).congr_deriv ?_
  rw [hσ]; ring

end SavingsProof
