import ArcCharges.Statement
import FrameRings.Space
import OneCut.Main
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Arcs on the loop of a ray and their lengths -/

open scoped InnerProductSpace
open TriangleRules BowTies FrameRings MeasureTheory Real Set

namespace ArcCharges

/-! ### Coordinates in a frame -/

section Frame
variable {v f g : E}

theorem unit_self {f : E} (h : ‖f‖ = 1) : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h]; norm_num

theorem IsFrame.swap (h : IsFrame v f g) : IsFrame v g f :=
  ⟨h.g_unit, h.f_unit, h.g_orth, h.f_orth, by rw [real_inner_comm]; exact h.orth⟩

/-- A vector at a right angle to `v` is given by its two coordinates. -/
theorem IsFrame.eq (h : IsFrame v f g) (hv : v ≠ 0) {a : E} (ha : ⟪v, a⟫_ℝ = 0) : a = ⟪a, f⟫_ℝ • f + ⟪a, g⟫_ℝ • g := by
  have hA : IsAxes ![v, f, g] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact hv
      · intro e; have := h.f_unit; simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at e; rw [e] at this; simp at this
      · intro e; have := h.g_unit; have e : g = 0 := e; rw [e] at this; simp at this
    · have h1 := h.f_orth
      have h2 := h.g_orth
      have h3 := h.orth
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | rwa [real_inner_comm]
  rw [← sub_eq_zero]
  refine hA.eq_zero fun i => ?_
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  fin_cases i
  · show ⟪a, v⟫_ℝ - (_ * ⟪f, v⟫_ℝ + _ * ⟪g, v⟫_ℝ) = 0
    rw [h.f_orth, h.g_orth, real_inner_comm, ha]; ring
  · show ⟪a, f⟫_ℝ - (_ * ⟪f, f⟫_ℝ + _ * ⟪g, f⟫_ℝ) = 0
    rw [unit_self h.f_unit, h.swap.orth]; ring
  · show ⟪a, g⟫_ℝ - (_ * ⟪f, g⟫_ℝ + _ * ⟪g, g⟫_ℝ) = 0
    rw [unit_self h.g_unit, h.orth]; ring

theorem IsFrame.inner (h : IsFrame v f g) (hv : v ≠ 0) {a b : E} (ha : ⟪v, a⟫_ℝ = 0) :
    ⟪a, b⟫_ℝ = ⟪a, f⟫_ℝ * ⟪b, f⟫_ℝ + ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ := by
  conv_lhs => rw [h.eq hv ha]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm b f, real_inner_comm b g]

/-- Perpendicular neighbours have opposite bits. -/
theorem IsFrame.opposite (h : IsFrame v f g) (hv : v ≠ 0) {a b : E} (ha : ⟪v, a⟫_ℝ = 0) (hab : ⟪a, b⟫_ℝ = 0)
    (a0 : mark f g a ≠ 0) (b0 : mark f g b ≠ 0) : mark f g a * mark f g b < 0 := by
  rw [h.inner hv ha] at hab
  have : mark f g a * mark f g b = -(⟪a, f⟫_ℝ * ⟪b, f⟫_ℝ) ^ 2 := by
    unfold mark; linear_combination (⟪a, f⟫_ℝ * ⟪b, f⟫_ℝ) * hab
  have h1 : mark f g a * mark f g b ≠ 0 := mul_ne_zero a0 b0
  rw [this] at h1 ⊢
  have := sq_nonneg (⟪a, f⟫_ℝ * ⟪b, f⟫_ℝ)
  exact lt_of_le_of_ne (by linarith) h1

theorem bit_ne_iff {a b : E} (ha : mark f g a ≠ 0) (hb : mark f g b ≠ 0) : bit f g a ≠ bit f g b ↔ mark f g a * mark f g b < 0 := by
  unfold bit
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · simp [h1.not_gt, h2.not_gt, (mul_pos_of_neg_of_neg h1 h2).le]
  · simp [h1.not_gt, h2, mul_neg_of_neg_of_pos h1 h2]
  · simp [h1, h2.not_gt, mul_neg_of_pos_of_neg h1 h2]
  · simp [h1, h2, (mul_pos h1 h2).le]

/-- **The bits say which arc contains the frame** (section 3).  Choose the vector of the line `b` with `⟪a, b⟫ > 0`.  The arc A, the lines strictly
between `a` and `b` in the acute angle, contains an axis of the frame exactly if the bits differ. -/
theorem IsFrame.mem_arc_iff (h : IsFrame v f g) (hv : v ≠ 0) {a b : E} (ha : ⟪v, a⟫_ℝ = 0) (hb : ⟪v, b⟫_ℝ = 0) (hab : 0 < ⟪a, b⟫_ℝ)
    (a0 : mark f g a ≠ 0) (b0 : mark f g b ≠ 0) :
    bit f g a ≠ bit f g b ↔ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ (Parallel f (s • a + t • b) ∨ Parallel g (s • a + t • b)) := by
  rw [bit_ne_iff a0 b0]
  have key : ∀ {f g : E}, IsFrame v f g → mark f g a ≠ 0 → mark f g b ≠ 0 → ∀ {s t : ℝ}, 0 < s → 0 < t → Parallel f (s • a + t • b) →
      mark f g a * mark f g b < 0 := by
    intro f g h a0 b0 s t s0 t0 ⟨r, hr⟩
    have e : s * ⟪a, g⟫_ℝ + t * ⟪b, g⟫_ℝ = 0 := by
      have := congrArg (fun z => ⟪z, g⟫_ℝ) hr
      simpa only [inner_add_left, real_inner_smul_left, h.orth, mul_zero] using this
    rw [h.inner hv ha] at hab
    have ag : ⟪a, g⟫_ℝ ≠ 0 := right_ne_zero_of_mul a0
    have n : ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ < 0 := by
      have : t * (⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ) = -(s * ⟪a, g⟫_ℝ ^ 2) := by linear_combination ⟪a, g⟫_ℝ * e
      have p : 0 < s * ⟪a, g⟫_ℝ ^ 2 := by positivity
      by_contra k
      have := mul_nonneg t0.le (not_lt.1 k)
      linarith
    have : mark f g a * mark f g b = (⟪a, f⟫_ℝ * ⟪b, f⟫_ℝ) * (⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ) := by unfold mark; ring
    rw [this]; exact mul_neg_of_pos_of_neg (by linarith) n
  have conv : ∀ {f g : E}, IsFrame v f g → ⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ < 0 → ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ Parallel f (s • a + t • b) := by
    intro f g h n
    have a1 : ⟪a, g⟫_ℝ ≠ 0 := left_ne_zero_of_mul n.ne
    have b1 : ⟪b, g⟫_ℝ ≠ 0 := right_ne_zero_of_mul n.ne
    refine ⟨|⟪b, g⟫_ℝ|, |⟪a, g⟫_ℝ|, abs_pos.2 b1, abs_pos.2 a1, |⟪b, g⟫_ℝ| * ⟪a, f⟫_ℝ + |⟪a, g⟫_ℝ| * ⟪b, f⟫_ℝ, ?_⟩
    have z : |⟪b, g⟫_ℝ| * ⟪a, g⟫_ℝ + |⟪a, g⟫_ℝ| * ⟪b, g⟫_ℝ = 0 := by
      rcases mul_neg_iff.1 n with ⟨p, q⟩ | ⟨p, q⟩
      · rw [abs_of_pos p, abs_of_neg q]; ring
      · rw [abs_of_neg p, abs_of_pos q]; ring
    nth_rw 1 [h.eq hv ha]
    nth_rw 2 [h.eq hv hb]
    have : ∀ p q a₁ a₂ b₁ b₂ : ℝ, p • (a₁ • f + a₂ • g) + q • (b₁ • f + b₂ • g) = (p * a₁ + q * b₁) • f + (p * a₂ + q * b₂) • g := by
      intros; module
    rw [this, z, zero_smul, add_zero]
  constructor
  · intro n
    have e : mark f g a * mark f g b = (⟪a, f⟫_ℝ * ⟪b, f⟫_ℝ) * (⟪a, g⟫_ℝ * ⟪b, g⟫_ℝ) := by unfold mark; ring
    rw [e] at n
    rcases mul_neg_iff.1 n with ⟨-, q⟩ | ⟨p, -⟩
    · obtain ⟨s, t, s0, t0, k⟩ := conv h q; exact ⟨s, t, s0, t0, Or.inl k⟩
    · obtain ⟨s, t, s0, t0, k⟩ := conv h.swap p; exact ⟨s, t, s0, t0, Or.inr k⟩
  · rintro ⟨s, t, s0, t0, k | k⟩
    · exact key h a0 b0 s0 t0 k
    · have e : ∀ c, mark f g c = mark g f c := fun c => mul_comm _ _
      rw [e, e]; exact key h.swap (by rwa [← e]) (by rwa [← e]) s0 t0 k

end Frame

/-! ### Length: one variable -/

/-- The sign function whose sign says if the arc contains the frame at the angle `θ`. -/
noncomputable def twist (α β θ : ℝ) : ℝ := sin (2 * (α - θ)) * sin (2 * (β - θ))

theorem twist_cont (α β : ℝ) : Continuous (twist α β) := by unfold twist; fun_prop

theorem twist_per (α β : ℝ) : Function.Periodic (twist α β) (π / 2) := by
  intro θ
  unfold twist
  rw [show 2 * (α - (θ + π / 2)) = 2 * (α - θ) - π by ring, show 2 * (β - (θ + π / 2)) = 2 * (β - θ) - π by ring, sin_sub_pi, sin_sub_pi]
  ring

/-- The arc A of `α`, `β` as a function on the loop: 1 inside, 0 outside. -/
noncomputable def arcA (α β : ℝ) : ℝ → ℝ := {θ | twist α β θ < 0}.indicator 1

theorem arcA_meas (α β : ℝ) : MeasurableSet {θ | twist α β θ < 0} := (isOpen_lt (twist_cont α β) continuous_const).measurableSet

theorem ind_int {s : Set ℝ} (hs : MeasurableSet s) (a b : ℝ) : IntervalIntegrable (s.indicator (1 : ℝ → ℝ)) volume a b := by
  constructor <;> exact (integrable_const (1 : ℝ)).indicator hs

theorem arcA_per (α β : ℝ) : Function.Periodic (arcA α β) (π / 2) := by
  intro θ
  unfold arcA
  simp only [indicator, mem_ofPred_eq, twist_per α β θ]
  rfl

theorem arcA_zero {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < π) : ∫ θ in (0 : ℝ)..π / 2, arcA 0 δ θ = min δ (π - δ) := by
  have hp := pi_pos
  rcases le_total δ (π / 2) with h | h
  · rw [min_eq_left (by linarith)]
    have e : ∫ θ in (0 : ℝ)..π / 2, arcA 0 δ θ = ∫ θ in (0 : ℝ)..π / 2, (Iio δ).indicator (1 : ℝ → ℝ) θ := by
      refine intervalIntegral.integral_congr_ae ?_
      have n : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ π / 2 := by simp [ae_iff, measure_singleton]
      have n' : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ δ := by simp [ae_iff, measure_singleton]
      filter_upwards [n, n'] with θ h2 h2' hθ
      rw [uIoc_of_le (by positivity)] at hθ
      have h3 : θ < π / 2 := lt_of_le_of_ne hθ.2 h2
      have s1 : sin (2 * (0 - θ)) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.1]) (by linarith)
      unfold arcA
      simp only [indicator, mem_ofPred_eq, mem_Iio, twist]
      congr 1
      rw [eq_iff_iff]
      constructor
      · intro k
        by_contra k'
        have : sin (2 * (δ - θ)) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
        nlinarith
      · intro k
        exact mul_neg_of_neg_of_pos s1 (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.1]))
    rw [e, ← intervalIntegral.integral_add_adjacent_intervals (b := δ) (ind_int measurableSet_Iio _ _) (ind_int measurableSet_Iio _ _)]
    have a : ∫ θ in (0 : ℝ)..δ, (Iio δ).indicator (1 : ℝ → ℝ) θ = ∫ θ in (0 : ℝ)..δ, 1 := by
      refine intervalIntegral.integral_congr_ae ?_
      have n' : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ δ := by simp [ae_iff, measure_singleton]
      filter_upwards [n'] with θ h2' hθ
      rw [uIoc_of_le h0] at hθ
      simp [indicator, lt_of_le_of_ne hθ.2 h2']
    have b : ∫ θ in δ..π / 2, (Iio δ).indicator (1 : ℝ → ℝ) θ = ∫ θ in δ..π / 2, 0 := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
      rw [uIoc_of_le h] at hθ
      simp [indicator, hθ.1.le]
    rw [a, b]; simp
  · rw [min_eq_right (by linarith)]
    have e : ∫ θ in (0 : ℝ)..π / 2, arcA 0 δ θ = ∫ θ in (0 : ℝ)..π / 2, (Ioi (δ - π / 2)).indicator (1 : ℝ → ℝ) θ := by
      refine intervalIntegral.integral_congr_ae ?_
      have n : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ π / 2 := by simp [ae_iff, measure_singleton]
      filter_upwards [n] with θ h2 hθ
      rw [uIoc_of_le (by positivity)] at hθ
      have h3 : θ < π / 2 := lt_of_le_of_ne hθ.2 h2
      have s1 : sin (2 * (0 - θ)) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.1]) (by linarith)
      unfold arcA
      simp only [indicator, mem_ofPred_eq, mem_Ioi, twist]
      congr 1
      rw [eq_iff_iff]
      constructor
      · intro k
        by_contra k'
        have : 0 ≤ sin (2 * (δ - θ) - π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1])
        rw [sin_sub_pi] at this
        nlinarith
      · intro k
        exact mul_neg_of_neg_of_pos s1 (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.1]))
    have h4 : δ - π / 2 ≤ π / 2 := by linarith
    rw [e, ← intervalIntegral.integral_add_adjacent_intervals (b := δ - π / 2) (ind_int measurableSet_Ioi _ _) (ind_int measurableSet_Ioi _ _)]
    have a : ∫ θ in (0 : ℝ)..δ - π / 2, (Ioi (δ - π / 2)).indicator (1 : ℝ → ℝ) θ = ∫ θ in (0 : ℝ)..δ - π / 2, 0 := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
      rw [uIoc_of_le (by linarith)] at hθ
      simp [indicator, hθ.2]
    have b : ∫ θ in δ - π / 2..π / 2, (Ioi (δ - π / 2)).indicator (1 : ℝ → ℝ) θ = ∫ θ in δ - π / 2..π / 2, 1 := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
      rw [uIoc_of_le h4] at hθ
      simp only [indicator, mem_Ioi, hθ.1, ite_true, Pi.one_apply]
    rw [a, b]; simp; ring

/-- **The length of the arc A** between the marks of two lines at the angles `α`, `β`. -/
theorem arcA_integral (α β : ℝ) : ∫ θ in (0 : ℝ)..π / 2, arcA α β θ = arccos |cos (α - β)| := by
  have hp := pi_pos
  -- start the loop at `α`
  have h1 := (arcA_per α β).intervalIntegral_add_eq 0 α
  rw [zero_add] at h1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, toIcoMod hp 0 (β - α) = β - α - n * π := ⟨toIcoDiv hp 0 (β - α), by rw [toIcoMod, zsmul_eq_mul]⟩
  have hm := toIcoMod_mem_Ico hp 0 (β - α)
  rw [zero_add, hn] at hm
  set δ := β - α - n * π with hδ
  have h2 : ∫ θ in α..α + π / 2, arcA α β θ = ∫ θ in (0 : ℝ)..π / 2, arcA 0 δ θ := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := π / 2) (arcA α β) α
    rw [zero_add, add_comm (π / 2)] at this
    rw [← this]
    congr 1; funext θ
    have : twist α β (θ + α) = twist 0 δ θ := by
      unfold twist
      rw [show 2 * (α - (θ + α)) = 2 * (0 - θ) by ring, show 2 * (β - (θ + α)) = 2 * (δ - θ) + n * (2 * π) by rw [hδ]; ring, sin_add_int_mul_two_pi]
    simp only [arcA, indicator, mem_ofPred_eq, this]; rfl
  rw [h1, h2, arcA_zero hm.1 hm.2]
  have c : |cos (α - β)| = |cos δ| := by
    rw [← cos_neg, show -(α - β) = δ + n * π by rw [hδ]; ring, cos_add_int_mul_pi, abs_mul, abs_zpow]; simp
  rw [c]
  rcases le_total δ (π / 2) with h | h
  · rw [min_eq_left (by linarith), abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hm.1]) h), arccos_cos hm.1 hm.2.le]
  · rw [min_eq_right (by linarith), abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hm.2])), ← cos_pi_sub,
      arccos_cos (by linarith [hm.2]) (by linarith [hm.1])]

/-- Only countably many angles are zeros. -/
theorem sin_ae (α : ℝ) : ∀ᵐ θ ∂(volume : Measure ℝ), sin (2 * (α - θ)) ≠ 0 := by
  have : {θ : ℝ | sin (2 * (α - θ)) = 0} ⊆ range fun n : ℤ => α - n * π / 2 := by
    intro θ h
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
    exact ⟨n, by show α - n * π / 2 = θ; linarith⟩
  have c := ((countable_range _).mono this).ae_notMem (volume : Measure ℝ)
  filter_upwards [c] with θ h using h

/-! ### The loop of a ray, with an angle as parameter -/

/-- The frame at the angle `θ`. -/
noncomputable def fr (e₁ e₂ : E) (θ : ℝ) : E × E := (cos θ • e₁ + sin θ • e₂, -sin θ • e₁ + cos θ • e₂)

theorem fr_isFrame {v e₁ e₂ : E} (h : IsFrame v e₁ e₂) (θ : ℝ) : IsFrame v (fr e₁ e₂ θ).1 (fr e₁ e₂ θ).2 := by
  have a := unit_self h.f_unit
  have b := unit_self h.g_unit
  have c := h.orth
  have c' := h.swap.orth
  have t := sin_sq_add_cos_sq θ
  have n : ∀ z : E, ⟪z, z⟫_ℝ = 1 → ‖z‖ = 1 := fun z hz => by
    rw [real_inner_self_eq_norm_sq] at hz
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hz
  refine ⟨n _ ?_, n _ ?_, ?_, ?_, ?_⟩ <;>
    simp only [fr, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, a, b, c, c', h.f_orth, h.g_orth]
  · linarith
  · linarith
  · ring
  · ring
  · ring

/-- Every loop has a parametrisation. -/
theorem exists_isFrame {v : E} (hv : v ≠ 0) : ∃ f g : E, IsFrame v f g := by
  obtain ⟨w, hw⟩ : ∃ w : E, ∀ r : ℝ, w ≠ r • v := by
    by_contra hn
    push Not at hn
    obtain ⟨p, hp⟩ := hn (EuclideanSpace.single 0 1)
    obtain ⟨q, hq⟩ := hn (EuclideanSpace.single 1 1)
    have a0 := congrArg (fun z : E => z 0) hp
    have a1 := congrArg (fun z : E => z 1) hp
    have b1 := congrArg (fun z : E => z 1) hq
    simp at a0 a1 b1
    rcases a1 with h | h
    · rw [h] at a0; simp at a0
    · rw [h] at b1; simp at b1
  obtain ⟨p, p0, hp, -⟩ := OneCut.exists_perp2 hv hw
  have hq : ∀ r : ℝ, p ≠ r • v := by
    intro r e
    rw [e, real_inner_smul_left] at hp
    rcases mul_eq_zero.1 hp with h | h
    · rw [h, zero_smul] at e; exact p0 e
    · exact hv (inner_self_eq_zero.1 h)
  obtain ⟨q, q0, h1, h2⟩ := OneCut.exists_perp2 hv hq
  have u : ∀ z : E, z ≠ 0 → ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := fun z hz => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  refine ⟨(‖p‖⁻¹ : ℝ) • p, (‖q‖⁻¹ : ℝ) • q, u p p0, u q q0, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, hp, mul_zero]
  · rw [real_inner_smul_left, h1, mul_zero]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, h2, mul_zero, mul_zero]

/-- Polar coordinates on the loop. -/
theorem polar {v e₁ e₂ a : E} (h : IsFrame v e₁ e₂) (hv : v ≠ 0) (ha : ⟪v, a⟫_ℝ = 0) (a0 : a ≠ 0) :
    ∃ α : ℝ, (∀ θ, mark (fr e₁ e₂ θ).1 (fr e₁ e₂ θ).2 a = ‖a‖ ^ 2 / 2 * sin (2 * (α - θ))) ∧ ⟪a, e₁⟫_ℝ = ‖a‖ * cos α ∧ ⟪a, e₂⟫_ℝ = ‖a‖ * sin α := by
  let z : ℂ := ⟨⟪a, e₁⟫_ℝ, ⟪a, e₂⟫_ℝ⟩
  have nz : ‖z‖ = ‖a‖ := by
    have h1 : ‖z‖ ^ 2 = ‖a‖ ^ 2 := by
      have e : ‖z‖ ^ 2 = ⟪a, e₁⟫_ℝ * ⟪a, e₁⟫_ℝ + ⟪a, e₂⟫_ℝ * ⟪a, e₂⟫_ℝ := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      rw [e, ← real_inner_self_eq_norm_sq, ← h.inner hv ha]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  have c : ⟪a, e₁⟫_ℝ = ‖a‖ * cos z.arg := by rw [← nz, Complex.norm_mul_cos_arg]
  have s : ⟪a, e₂⟫_ℝ = ‖a‖ * sin z.arg := by rw [← nz, Complex.norm_mul_sin_arg]
  refine ⟨z.arg, fun θ => ?_, c, s⟩
  unfold mark fr
  simp only [inner_add_right, real_inner_smul_right, c, s]
  rw [sin_two_mul, sin_sub, cos_sub]; ring

/-- `arc_length`: **the frames at `θ` in a quarter-turn that lie in an arc, counted by length.** -/
theorem arc_length {V : Type*} {x : V → E} {τ : Turn V} {e₁ e₂ : E} (h : IsFrame (x τ.pivot) e₁ e₂) (hv : x τ.pivot ≠ 0)
    (ha : ⟪x τ.pivot, x τ.left⟫_ℝ = 0) (hb : ⟪x τ.pivot, x τ.right⟫_ℝ = 0) (a0 : x τ.left ≠ 0) (b0 : x τ.right ≠ 0) :
    IntervalIntegrable (fun θ => if τ.hit (fun a => bit (fr e₁ e₂ θ).1 (fr e₁ e₂ θ).2 (x a)) then (1 : ℝ) else 0) volume 0 (π / 2) ∧
    ∫ θ in (0 : ℝ)..π / 2, (if τ.hit (fun a => bit (fr e₁ e₂ θ).1 (fr e₁ e₂ θ).2 (x a)) then (1 : ℝ) else 0) = τ.length x := by
  obtain ⟨α, ma, ca, sa⟩ := polar h hv ha a0
  obtain ⟨β, mb, cb, sb⟩ := polar h hv hb b0
  have pa : 0 < ‖x τ.left‖ := norm_pos_iff.2 a0
  have pb : 0 < ‖x τ.right‖ := norm_pos_iff.2 b0
  have len : lineAngle (x τ.left) (x τ.right) = arccos |cos (α - β)| := by
    rw [lineAngle_eq]
    congr 1
    rw [← sqrt_sq_eq_abs]
    congr 1
    unfold cosSq
    rw [h.inner hv ha, ca, sa, cb, sb, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, cos_sub]
    field_simp
  have key : ∀ᵐ θ ∂(volume : Measure ℝ), (if τ.hit (fun a => bit (fr e₁ e₂ θ).1 (fr e₁ e₂ θ).2 (x a)) then (1 : ℝ) else 0) =
      if τ.far then 1 - arcA α β θ else arcA α β θ := by
    filter_upwards [sin_ae α, sin_ae β] with θ h1 h2
    have m1 : mark (fr e₁ e₂ θ).1 (fr e₁ e₂ θ).2 (x τ.left) ≠ 0 := by rw [ma]; exact mul_ne_zero (by positivity) h1
    have m2 : mark (fr e₁ e₂ θ).1 (fr e₁ e₂ θ).2 (x τ.right) ≠ 0 := by rw [mb]; exact mul_ne_zero (by positivity) h2
    have k := bit_ne_iff m1 m2
    have k2 : mark (fr e₁ e₂ θ).1 (fr e₁ e₂ θ).2 (x τ.left) * mark (fr e₁ e₂ θ).1 (fr e₁ e₂ θ).2 (x τ.right) < 0 ↔ twist α β θ < 0 := by
      rw [ma, mb, show ‖x τ.left‖ ^ 2 / 2 * sin (2 * (α - θ)) * (‖x τ.right‖ ^ 2 / 2 * sin (2 * (β - θ))) =
        (‖x τ.left‖ ^ 2 / 2 * (‖x τ.right‖ ^ 2 / 2)) * twist α β θ by unfold twist; ring]
      have p : 0 < ‖x τ.left‖ ^ 2 / 2 * (‖x τ.right‖ ^ 2 / 2) := by positivity
      exact ⟨fun h => by by_contra n; exact absurd (mul_nonneg p.le (not_lt.1 n)) (not_le.2 h), mul_neg_of_pos_of_neg p⟩
    rw [k2] at k
    unfold Turn.hit arcA
    by_cases t : twist α β θ < 0
    · have := k.2 t
      cases τ.far <;> simp [indicator, t, this]
    · have e := not_not.1 fun n => t (k.1 n)
      cases τ.far <;> simp [indicator, t, e]
  have i1 : IntervalIntegrable (arcA α β) volume 0 (π / 2) := ind_int (arcA_meas α β) _ _
  have i2 : IntervalIntegrable (fun θ => if τ.far then 1 - arcA α β θ else arcA α β θ) volume 0 (π / 2) := by
    cases τ.far
    · simpa using i1
    · simpa using intervalIntegrable_const.sub i1
  constructor
  · refine i2.congr_ae ?_
    exact ae_restrict_of_ae (key.mono fun θ h => h.symm)
  · rw [intervalIntegral.integral_congr_ae (key.mono fun θ h _ => h)]
    unfold Turn.length
    rw [len]
    cases τ.far
    · simpa using arcA_integral α β
    · simp only [ite_true]
      rw [intervalIntegral.integral_sub intervalIntegrable_const i1, arcA_integral]; simp

end ArcCharges
