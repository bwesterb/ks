import CapCircles.Statement
import CapCircles.Cosine

/-!
# One circle: lower bound for the share, and the share is what a ray cuts out
-/

open scoped InnerProductSpace Real
open TriangleRules Exchange ThreeSquares MeasureTheory

namespace CapCircles

/-- The integrand of `share`. -/
noncomputable def hit (C D θ : ℝ) : ℝ := if 1 < 2 * (C + D * Real.cos θ) ^ 2 then 1 else 0

theorem hit_nonneg (C D θ : ℝ) : 0 ≤ hit C D θ := by unfold hit; split_ifs <;> norm_num

theorem hit_le (C D θ : ℝ) : hit C D θ ≤ 1 := by unfold hit; split_ifs <;> norm_num

theorem hit_measurable (C D : ℝ) : Measurable (hit C D) := by
  unfold hit
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
    measurable_const

theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ t, 0 ≤ f t)
    (h1 : ∀ t, f t ≤ 1) (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => by
    simp only [Real.norm_eq_abs, abs_one, abs_of_nonneg (h0 t)]; exact h1 t

theorem hit_integrable (C D a b : ℝ) : IntervalIntegrable (hit C D) volume a b :=
  intervalIntegrable_of_bdd (hit_measurable C D) (hit_nonneg C D) (hit_le C D) a b

theorem share_eq (C S c : ℝ) :
    share C S c = (2 * π)⁻¹ * ∫ θ in (-π)..π, hit (C * c) (S * √(1 - c ^ 2)) θ := rfl

theorem share_nonneg (C S c : ℝ) : 0 ≤ share C S c := by
  rw [share_eq]
  have := Real.pi_pos
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith) fun θ _ => hit_nonneg _ _ θ)

/-- **Monotone in the ray.**  `(p, q)` a point of the unit circle.  If the azimuth `α` is reached from
a ray with cosine `p`, it is reached from every ray with cosine `c ≥ p`: the points of the unit circle
with `C c + S k s ≥ ρ` form an arc, and `(1, 0)` is in it. -/
theorem arc_up {C S k ρ p q c s : ℝ} (hC : ρ ≤ C) (hρ : 0 ≤ ρ) (hp : 0 ≤ p) (hq : 0 < q)
    (hpq : p ^ 2 + q ^ 2 = 1) (hc : p ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (h : ρ ≤ C * p + S * k * q) : ρ ≤ C * c + S * k * s := by
  have hsq : s ≤ q := by
    apply le_of_sq_le_sq _ hq.le
    nlinarith
  have h1 : 0 ≤ q * c - p * s := by nlinarith [mul_le_mul hc hsq hs (hp.trans hc)]
  have hp1 : p ≤ 1 := hc.trans hc1
  have h2 : q * (1 - c) ≤ s * (1 - p) := by
    apply le_of_sq_le_sq _ (mul_nonneg hs (by linarith))
    have e1 : (s * (1 - p)) ^ 2 = (1 - c) * (1 - p) * ((1 + c) * (1 - p)) := by
      rw [mul_pow, show s ^ 2 = 1 - c ^ 2 by linarith]; ring
    have e2 : (q * (1 - c)) ^ 2 = (1 - c) * (1 - p) * ((1 + p) * (1 - c)) := by
      rw [mul_pow, show q ^ 2 = 1 - p ^ 2 by linarith]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h3 : q * ρ ≤ q * (C * c + S * k * s) := by
    have e : q * (C * c + S * k * s) = C * (q * c - p * s) + s * (C * p + S * k * q) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hC h1, mul_le_mul_of_nonneg_left h hs,
      mul_le_mul_of_nonneg_left (show q ≤ q * c - p * s + s by linarith) hρ]
  exact le_of_mul_le_mul_left h3 hq

/-- **Lower bound for the share.**  If the azimuth `α` is reached from a ray with cosine `p`, the share
is at least `α / π` for every ray with cosine `c ≥ p`. -/
theorem share_ge {C S ρ p q c α k : ℝ} (hρ : 0 ≤ ρ) (hρ2 : 1 ≤ 2 * ρ ^ 2) (hC : ρ < C) (hS : 0 < S)
    (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ^ 2 + q ^ 2 = 1) (hc : p ≤ c) (hc1 : c ≤ 1) (hα : 0 ≤ α)
    (hαπ : α ≤ π) (hk : k ≤ Real.cos α) (h : ρ ≤ C * p + S * k * q) : α / π ≤ share C S c := by
  have hπ := Real.pi_pos
  have hc0 : 0 ≤ c := hp.trans hc
  have hs2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs := Real.sqrt_nonneg (1 - c ^ 2)
  set s := √(1 - c ^ 2) with hsdef
  have key : ∀ θ ∈ Set.Ioo (-α) α, (1 : ℝ) ≤ hit (C * c) (S * s) θ := by
    intro θ hθ
    have h1 : Real.cos α < Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hαπ (abs_lt.2 hθ)
    have h2 := arc_up hC.le hρ hp hq hpq hc hc1 hs (by linarith) h
    have h3 : ρ < C * c + S * s * Real.cos θ := by
      rcases hs.eq_or_lt with h0 | h0
      · have : c = 1 := by
          rw [← h0] at hs2
          nlinarith
        rw [← h0, this]; linarith
      · nlinarith [mul_pos (mul_pos hS h0) (show 0 < Real.cos θ - k by linarith)]
    unfold hit
    rw [ite_eq_left (by nlinarith)]
  have h1 : ∫ _ in (-α)..α, (1 : ℝ) ≤ ∫ θ in (-α)..α, hit (C * c) (S * s) θ :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
      (hit_integrable _ _ _ _) key
  have h2 : ∫ θ in (-α)..α, hit (C * c) (S * s) θ ≤ ∫ θ in (-π)..π, hit (C * c) (S * s) θ :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hαπ
      (Filter.Eventually.of_forall fun θ => hit_nonneg _ _ θ) (hit_integrable _ _ _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  rw [share_eq, div_eq_inv_mul, mul_inv]
  have h3 := h1.trans h2
  have h4 : π⁻¹ * α = 2⁻¹ * π⁻¹ * (α - -α) := by ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-! ### Rays -/

/-- A place on a circle around `e 0`. -/
noncomputable def onCircle (e : OrthonormalBasis (Fin 3) ℝ E) (C S θ : ℝ) : E :=
  C • e 0 + (S * Real.cos θ) • e 1 + (S * Real.sin θ) • e 2

theorem onCircle_norm (e : OrthonormalBasis (Fin 3) ℝ E) {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) (θ : ℝ) :
    ‖onCircle e C S θ‖ ^ 2 = 1 := by
  have ho : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.1 e.orthonormal
  rw [← real_inner_self_eq_norm_sq]
  unfold onCircle
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, ho]
  simp
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem onCircle_inner (e : OrthonormalBasis (Fin 3) ℝ E) (C S θ : ℝ) (b : E) :
    ⟪onCircle e C S θ, b⟫_ℝ = C * ⟪e 0, b⟫_ℝ + S * (⟪e 1, b⟫_ℝ * Real.cos θ + ⟪e 2, b⟫_ℝ * Real.sin θ) := by
  unfold onCircle
  simp only [inner_add_left, inner_smul_left]
  simp
  ring

open Classical in
/-- 1 if `b` is less than 45 degrees from the place `θ` of the circle, else 0. -/
noncomputable def nearC (e : OrthonormalBasis (Fin 3) ℝ E) (C S : ℝ) (b : E) (θ : ℝ) : ℝ :=
  if Near (onCircle e C S θ) b then 1 else 0

/-- On the circle, a ray is seen as a shifted copy of `hit`. -/
theorem exists_shift (e : OrthonormalBasis (Fin 3) ℝ E) {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) {b : E}
    (hb : b ≠ 0) : ∃ φ : ℝ, ∀ θ, nearC e C S b θ =
      hit (C * √(cosSq (e 0) b)) (S * √(1 - √(cosSq (e 0) b) ^ 2)) (θ - φ) := by
  have hn : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hsum : ⟪e 0, b⟫_ℝ ^ 2 + (⟪e 1, b⟫_ℝ ^ 2 + ⟪e 2, b⟫_ℝ ^ 2) = ‖b‖ ^ 2 := by
    have := e.sum_sq_norm_inner_right b
    rw [Fin.sum_univ_three] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    linarith
  have e0 : ‖e 0‖ = 1 := e.orthonormal.1 0
  have hc2 : cosSq (e 0) b = (⟪e 0, b⟫_ℝ / ‖b‖) ^ 2 := by
    unfold cosSq; rw [e0, div_pow]; ring
  set y := ⟪e 0, b⟫_ℝ / ‖b‖ with hy
  let z : ℂ := ⟨⟪e 1, b⟫_ℝ / ‖b‖, ⟪e 2, b⟫_ℝ / ‖b‖⟩
  have hz : ‖z‖ = √(1 - y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [z, hy]
    field_simp
    linarith
  have z1 : √(1 - y ^ 2) * Real.cos z.arg = ⟪e 1, b⟫_ℝ / ‖b‖ := by
    rw [← hz]; exact Complex.norm_mul_cos_arg z
  have z2 : √(1 - y ^ 2) * Real.sin z.arg = ⟪e 2, b⟫_ℝ / ‖b‖ := by
    rw [← hz]; exact Complex.norm_mul_sin_arg z
  rw [hc2, Real.sqrt_sq_eq_abs, sq_abs]
  have hN : ∀ θ, Near (onCircle e C S θ) b ↔
      1 < 2 * (C * y + S * √(1 - y ^ 2) * Real.cos (θ - z.arg)) ^ 2 := by
    intro θ
    unfold Near
    rw [onCircle_norm e h, onCircle_inner]
    have : C * ⟪e 0, b⟫_ℝ + S * (⟪e 1, b⟫_ℝ * Real.cos θ + ⟪e 2, b⟫_ℝ * Real.sin θ) =
        ‖b‖ * (C * y + S * √(1 - y ^ 2) * Real.cos (θ - z.arg)) := by
      rw [Real.cos_sub]
      have : C * y + S * √(1 - y ^ 2) * (Real.cos θ * Real.cos z.arg + Real.sin θ * Real.sin z.arg) =
          C * y + S * ((√(1 - y ^ 2) * Real.cos z.arg) * Real.cos θ +
            (√(1 - y ^ 2) * Real.sin z.arg) * Real.sin θ) := by ring
      rw [this, z1, z2, hy]
      field_simp
    rw [this, mul_pow, one_mul]
    constructor
    · intro h
      have : ‖b‖ ^ 2 * 1 < ‖b‖ ^ 2 *
          (2 * (C * y + S * √(1 - y ^ 2) * Real.cos (θ - z.arg)) ^ 2) := by linarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    · intro h
      have := mul_lt_mul_of_pos_left h (show 0 < ‖b‖ ^ 2 by positivity)
      linarith
  rcases le_total 0 y with hy0 | hy0
  · refine ⟨z.arg, fun θ => ?_⟩
    unfold nearC hit
    rw [abs_of_nonneg hy0]
    simp only [hN θ]
  · refine ⟨z.arg + π, fun θ => ?_⟩
    unfold nearC hit
    rw [abs_of_nonpos hy0]
    have : (C * -y + S * √(1 - y ^ 2) * Real.cos (θ - (z.arg + π))) ^ 2 =
        (C * y + S * √(1 - y ^ 2) * Real.cos (θ - z.arg)) ^ 2 := by
      rw [← sub_sub, Real.cos_sub_pi]; ring
    simp only [hN θ, this]

theorem nearC_measurable (e : OrthonormalBasis (Fin 3) ℝ E) {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) {b : E}
    (hb : b ≠ 0) : Measurable (nearC e C S b) := by
  obtain ⟨φ, hφ⟩ := exists_shift e h hb
  rw [funext hφ]
  exact (hit_measurable _ _).comp (measurable_id.sub_const φ)

theorem nearC_integrable (e : OrthonormalBasis (Fin 3) ℝ E) {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) {b : E}
    (hb : b ≠ 0) (u v : ℝ) : IntervalIntegrable (nearC e C S b) volume u v :=
  intervalIntegrable_of_bdd (nearC_measurable e h hb)
    (fun θ => by unfold nearC; split_ifs <;> norm_num)
    (fun θ => by unfold nearC; split_ifs <;> norm_num) u v

/-- **The share is what the ray cuts out of the circle.** -/
theorem integral_nearC (e : OrthonormalBasis (Fin 3) ℝ E) {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) {b : E}
    (hb : b ≠ 0) : (2 * π)⁻¹ * ∫ θ in (-π)..π, nearC e C S b θ = share C S √(cosSq (e 0) b) := by
  obtain ⟨φ, hφ⟩ := exists_shift e h hb
  rw [share_eq]
  congr 1
  simp only [hφ]
  set g := hit (C * √(cosSq (e 0) b)) (S * √(1 - √(cosSq (e 0) b) ^ 2)) with hg
  have hper : Function.Periodic g (2 * π) := fun θ => by
    simp only [hg, hit, Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun θ => g θ) φ]
  have := hper.intervalIntegral_add_eq (-π - φ) (-π)
  rw [show -π - φ + 2 * π = π - φ by ring, show -π + 2 * π = π by ring] at this
  exact this

end CapCircles
