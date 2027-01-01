import UnequalIntervals.Main
import FiveFurther.Matching

/-! # Unequal intervals in any orthogonal frame, without roots -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace UnequalIntervals

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V}

/-- Bounds of `v` in the frame `e₁, e₂, e₃`: `[-a, c]` for the slope `v·e₃ / v·e₂`, `[-b, d]` for `(v·e₃ - σ v·e₁) / v·e₂`. -/
def InF (e₁ e₂ e₃ : E) (σ a b c d : ℝ) (v : E) : Prop := ⟪v, e₂⟫_ℝ ≠ 0 ∧ -a * ⟪v, e₂⟫_ℝ ^ 2 ≤ ⟪v, e₃⟫_ℝ * ⟪v, e₂⟫_ℝ ∧ ⟪v, e₃⟫_ℝ * ⟪v, e₂⟫_ℝ ≤ c * ⟪v, e₂⟫_ℝ ^ 2 ∧
  -b * ⟪v, e₂⟫_ℝ ^ 2 ≤ (⟪v, e₃⟫_ℝ - σ * ⟪v, e₁⟫_ℝ) * ⟪v, e₂⟫_ℝ ∧ (⟪v, e₃⟫_ℝ - σ * ⟪v, e₁⟫_ℝ) * ⟪v, e₂⟫_ℝ ≤ d * ⟪v, e₂⟫_ℝ ^ 2

/-- **064zu in an orthogonal frame.**  The centres are multiples of `e₁`, `e₁ + s e₃`, `g = t e₁ + h e₂ + e₃`; `a, c` bound the slopes in the first plane, `b, d` those in the second, multiplied by `1 + sσ`, where `σ e₁² = s e₃²`. -/
theorem unequal (k : Five x F t₀ single z ax) {m n o : Fin 5} (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o) {j : Fin 3} (hj : ∀ p, p ≠ m → p ≠ n → p ≠ o → single p ≠ some j)
    {e₁ e₂ e₃ : E} (e10 : e₁ ≠ 0) (e20 : e₂ ≠ 0) (e30 : e₃ ≠ 0) (o12 : ⟪e₁, e₂⟫_ℝ = 0) (o13 : ⟪e₁, e₃⟫_ℝ = 0) (o23 : ⟪e₂, e₃⟫_ℝ = 0)
    {γ₁ γ₂ γ₃ s t h σ a b c d : ℝ} (g1 : γ₁ ≠ 0) (g2 : γ₂ ≠ 0) (g3 : γ₃ ≠ 0) (hA : x (z m) = γ₁ • e₁) (hD : x (z n) = γ₂ • (e₁ + s • e₃)) {g : E} (gd : g = t • e₁ + h • e₂ + e₃) (hG : x (z o) = γ₃ • g)
    (hσ : σ * ⟪e₁, e₁⟫_ℝ = s * ⟪e₃, e₃⟫_ℝ) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (h0 : 0 ≤ h) (st : s * t < 1) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (hb : h * (1 + s * σ) ≤ b * (1 - s * t))
    (ac : a * c * ⟪e₂, e₂⟫_ℝ < ⟪e₃, e₃⟫_ℝ) (ad : a * d * ⟪e₂, e₂⟫_ℝ < (1 + s * σ) * ⟪e₃, e₃⟫_ℝ) (bc : b * c * ⟪e₂, e₂⟫_ℝ < (1 + s * σ) * ⟪e₃, e₃⟫_ℝ) (bd : b * d * ⟪e₂, e₂⟫_ℝ < (1 + s * σ) * ⟪e₃, e₃⟫_ℝ)
    (f : E) (hf : ∃ κ : ℝ, κ ≠ 0 ∧ x (ax j) = κ • f) (f2 : ⟪f, e₂⟫_ℝ ≠ 0)
    (fK : (⟪f, e₁⟫_ℝ = 0 ∧ -a * ⟪f, e₂⟫_ℝ ^ 2 ≤ ⟪f, e₃⟫_ℝ * ⟪f, e₂⟫_ℝ ∧ ⟪f, e₃⟫_ℝ * ⟪f, e₂⟫_ℝ ≤ c * ⟪f, e₂⟫_ℝ ^ 2) ∨
      (⟪f, e₁⟫_ℝ + s * ⟪f, e₃⟫_ℝ = 0 ∧ -b * ⟪f, e₂⟫_ℝ ^ 2 ≤ (⟪f, e₃⟫_ℝ - σ * ⟪f, e₁⟫_ℝ) * ⟪f, e₂⟫_ℝ ∧ (⟪f, e₃⟫_ℝ - σ * ⟪f, e₁⟫_ℝ) * ⟪f, e₂⟫_ℝ ≤ d * ⟪f, e₂⟫_ℝ ^ 2))
    (q1 : ∀ p, p ≠ m → p ≠ n → p ≠ o → InF e₁ e₂ e₃ σ a b c d (x (z p)) ∧ InF e₁ e₂ e₃ σ a b c d (pj g (x (z p))))
    (q2 : ∀ p q, p ≠ m → p ≠ n → p ≠ o → q ≠ m → q ≠ n → q ≠ o → p < q → 0 < ⟪pj g (x (z p)), e₂⟫_ℝ * ⟪pj g (x (z q)), e₂⟫_ℝ * ⟪pj g (x (z p)), x (z q)⟫_ℝ) : False := by
  have E1 : 0 < ⟪e₁, e₁⟫_ℝ := real_inner_self_pos.2 e10
  have E2 : 0 < ⟪e₂, e₂⟫_ℝ := real_inner_self_pos.2 e20
  have E3 : 0 < ⟪e₃, e₃⟫_ℝ := real_inner_self_pos.2 e30
  obtain ⟨r₁, r10, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = ⟪e₁, e₁⟫_ℝ := ⟨√_, Real.sqrt_pos.2 E1, Real.sq_sqrt E1.le⟩
  obtain ⟨r₂, r20, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = ⟪e₂, e₂⟫_ℝ := ⟨√_, Real.sqrt_pos.2 E2, Real.sq_sqrt E2.le⟩
  obtain ⟨r₃, r30, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = ⟪e₃, e₃⟫_ℝ := ⟨√_, Real.sqrt_pos.2 E3, Real.sq_sqrt E3.le⟩
  have o21 : ⟪e₂, e₁⟫_ℝ = 0 := isy o12
  have o31 : ⟪e₃, e₁⟫_ℝ = 0 := isy o13
  have o32 : ⟪e₃, e₂⟫_ℝ = 0 := isy o23
  rw [← hr2, ← hr3] at ac ad bc bd
  rw [← hr1, ← hr3] at hσ
  -- the isometry
  let T : E → E := fun v => !₂[⟪v, e₁⟫_ℝ / r₁, ⟪v, e₂⟫_ℝ / r₂, ⟪v, e₃⟫_ℝ / r₃]
  have fr : IsFrame (r₁⁻¹ • e₁) (r₂⁻¹ • e₂) (r₃⁻¹ • e₃) := by
    have n : ∀ (r : ℝ) (e : E), 0 < r → r ^ 2 = ⟪e, e⟫_ℝ → ‖r⁻¹ • e‖ = 1 := fun r e h h' => by
      have : r = ‖e‖ := by rw [real_inner_self_eq_norm_sq] at h'; exact (sq_eq_sq₀ h.le (norm_nonneg _)).1 h'
      rw [norm_smul, this, norm_inv, norm_norm, inv_mul_cancel₀ (by rw [← this]; exact h.ne')]
    refine ⟨n _ _ r10 hr1, n _ _ r20 hr2, n _ _ r30 hr3, ?_, ?_, ?_⟩ <;> simp only [real_inner_smul_left, real_inner_smul_right, o12, o13, o23, mul_zero]
  have Ti : ∀ v w : E, ⟪T v, T w⟫_ℝ = ⟪v, w⟫_ℝ := fun v w => by
    rw [show ⟪v, w⟫_ℝ = _ from FiveFurther.frame_inner fr v w]
    change ⟪(!₂[_, _, _] : E), !₂[_, _, _]⟫_ℝ = _
    rw [ip3]; simp only [real_inner_smul_right, div_eq_mul_inv]; ring
  have Ts : ∀ (r : ℝ) (v : E), T (r • v) = r • T v := fun r v => by
    ext i; fin_cases i <;> simp [T, real_inner_smul_left, mul_div_assoc]
  have Tsub : ∀ v w : E, T (v - w) = T v - T w := fun v w => by
    ext i; fin_cases i <;> simp [T, inner_sub_left, sub_div]
  have Tp : ∀ c v : E, T (pj c v) = pj (T c) (T v) := fun c v => by unfold pj; rw [Tsub, Ts, Ts, Ti, Ti]
  have k' : Five (fun v => T (x v)) F t₀ single z ax := k.same (l := fun _ => 1) ⟨fun _ => one_ne_zero, fun v w => by rw [Ti]; ring⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r₂ / r₃ := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρ3 : ρ * r₃ = r₂ := by rw [hρ]; field_simp
  obtain ⟨S, hS⟩ : ∃ S, S = s * r₃ / r₁ := ⟨_, rfl⟩
  have S1 : S * r₁ = s * r₃ := by rw [hS]; field_simp
  have S3 : S * r₃ = σ * r₁ := by
    refine mul_right_cancel₀ r10.ne' ?_
    have : S * r₃ * r₁ = (S * r₁) * r₃ := by ring
    rw [this, S1]; linear_combination (-1 : ℝ) * hσ
  obtain ⟨t', ht'⟩ : ∃ t', t' = t * r₁ / r₃ := ⟨_, rfl⟩
  have t3 : t' * r₃ = t * r₁ := by rw [ht']; field_simp
  have SS : S ^ 2 = s * σ := by
    refine mul_right_cancel₀ (mul_pos r10 r30).ne' ?_
    have : S ^ 2 * (r₁ * r₃) = (S * r₁) * (S * r₃) := by ring
    rw [this, S1, S3]; ring
  have St : S * t' = s * t := by
    refine mul_right_cancel₀ (mul_pos r10 r30).ne' ?_
    have : S * t' * (r₁ * r₃) = (S * r₁) * (t' * r₃) := by ring
    rw [this, S1, t3]; ring
  have rr : ∀ p q : ℝ, ∀ W : ℝ, p * q * r₂ ^ 2 < W * r₃ ^ 2 → ρ * p * (ρ * q) < W := fun p q W H => by
    refine lt_of_mul_lt_mul_right (?_ : _ * r₃ ^ 2 < _ * r₃ ^ 2) (by positivity)
    have : ρ * p * (ρ * q) * r₃ ^ 2 = p * q * (ρ * r₃) ^ 2 := by ring
    rw [this, ρ3]; exact H
  -- bounds of a vector
  have bn : ∀ v : E, ∀ p q : ℝ, (-p * ⟪v, e₂⟫_ℝ ^ 2 ≤ ⟪v, e₃⟫_ℝ * ⟪v, e₂⟫_ℝ → -(ρ * p) * (T v 1) ^ 2 ≤ T v 2 * T v 1) ∧ (⟪v, e₃⟫_ℝ * ⟪v, e₂⟫_ℝ ≤ q * ⟪v, e₂⟫_ℝ ^ 2 → T v 2 * T v 1 ≤ ρ * q * (T v 1) ^ 2) ∧
      (-p * ⟪v, e₂⟫_ℝ ^ 2 ≤ (⟪v, e₃⟫_ℝ - σ * ⟪v, e₁⟫_ℝ) * ⟪v, e₂⟫_ℝ → -(ρ * p) * (T v 1) ^ 2 ≤ (T v 2 - S * T v 0) * T v 1) ∧ ((⟪v, e₃⟫_ℝ - σ * ⟪v, e₁⟫_ℝ) * ⟪v, e₂⟫_ℝ ≤ q * ⟪v, e₂⟫_ℝ ^ 2 → (T v 2 - S * T v 0) * T v 1 ≤ ρ * q * (T v 1) ^ 2) := fun v p q => by
    have T0 : T v 0 * r₁ = ⟪v, e₁⟫_ℝ := by change _ / r₁ * r₁ = _; field_simp
    have T1 : T v 1 * r₂ = ⟪v, e₂⟫_ℝ := by change _ / r₂ * r₂ = _; field_simp
    have T2 : T v 2 * r₃ = ⟪v, e₃⟫_ℝ := by change _ / r₃ * r₃ = _; field_simp
    generalize T v 0 = A at *; generalize T v 1 = B at *; generalize T v 2 = C at *
    rw [← T0, ← T1, ← T2]
    have pp : 0 < r₂ * r₃ := by positivity
    have u : ∀ p, p * (B * r₂) ^ 2 = ρ * p * B ^ 2 * (r₂ * r₃) := fun p => by rw [← ρ3]; ring
    have w : (C * r₃ - σ * (A * r₁)) * (B * r₂) = (C - S * A) * B * (r₂ * r₃) := by linear_combination (A * B * r₂) * S3
    have w' : C * r₃ * (B * r₂) = C * B * (r₂ * r₃) := by ring
    rw [w, w', neg_mul, u, u]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> refine le_of_mul_le_mul_right (?_ : _ * (r₂ * r₃) ≤ _ * (r₂ * r₃)) pp <;> linarith
  have i0 : ∀ v : E, ⟪v, e₂⟫_ℝ ≠ 0 → T v 1 ≠ 0 := fun v h => by change _ / r₂ ≠ 0; exact div_ne_zero h r20.ne'
  have inn : ∀ v, InF e₁ e₂ e₃ σ a b c d v → In S (ρ * a) (ρ * b) (ρ * c) (ρ * d) (T v) := by
    rintro v ⟨h1, h2, h3, h4, h5⟩
    exact ⟨i0 v h1, (bn v a c).1 h2, (bn v a c).2.1 h3, (bn v b d).2.2.1 h4, (bn v b d).2.2.2 h5⟩
  have Tg : T g = r₃ • !₂[t', ρ * h, 1] := by
    have u0 : ⟪g, e₁⟫_ℝ = t * r₁ ^ 2 := by rw [gd]; simp only [inner_add_left, real_inner_smul_left, o21, o31, hr1]; ring
    have u1 : ⟪g, e₂⟫_ℝ = h * r₂ ^ 2 := by rw [gd]; simp only [inner_add_left, real_inner_smul_left, o12, o32, hr2]; ring
    have u2 : ⟪g, e₃⟫_ℝ = r₃ ^ 2 := by rw [gd]; simp only [inner_add_left, real_inner_smul_left, o13, o23, hr3]; ring
    change !₂[_, _, _] = _; rw [smv, u0, u1, u2]
    refine v3 ?_ ?_ ?_
    · rw [div_eq_iff r10.ne']; linear_combination (-r₁) * t3
    · rw [div_eq_iff r20.ne']; linear_combination (-(h * r₂)) * ρ3
    · rw [div_eq_iff r30.ne']; ring
  have sc : ∀ v : E, T (pj g v) = r₃ ^ 2 • pj !₂[t', ρ * h, 1] (T v) := fun v => by rw [Tp, Tg, pjs]
  have r32 : 0 < r₃ ^ 2 := by positivity
  refine unequal_frame k' mn mo no hj (γ₁ := γ₁ * r₁) (γ₂ := γ₂ * r₁) (γ₃ := γ₃ * r₃) (s := S) (t := t') (h := ρ * h) (a := ρ * a) (b := ρ * b) (c := ρ * c) (d := ρ * d)
    (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ (by rw [hS]; positivity) (by rw [ht']; positivity) (by positivity) (by rw [St]; exact st) (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ (T f) ?_ ?_ ?_ ?_
  · change T (x (z m)) = _
    rw [hA, Ts]; change γ₁ • !₂[_, _, _] = _; rw [smv, smv, o12, o13, ← hr1]; exact v3 (by field_simp) (by simp) (by simp)
  · change T (x (z n)) = _
    rw [hD, Ts]; change γ₂ • !₂[_, _, _] = _
    rw [smv, smv]; simp only [inner_add_left, real_inner_smul_left, o12, o13, o31, o32, ← hr1, ← hr3]
    refine v3 (by field_simp; ring) (by simp) ?_
    have : (0 + s * r₃ ^ 2) / r₃ = S * r₁ := by rw [S1]; field_simp; ring
    rw [this]; ring
  · change T (x (z o)) = _
    rw [hG, Ts, Tg, smul_smul]
  · rw [SS, St]; have := mul_le_mul_of_nonneg_left hb ρ0.le; linarith
  · exact rr _ _ _ (by rw [one_mul]; exact ac)
  · rw [SS]; exact rr _ _ _ ad
  · rw [SS]; exact rr _ _ _ bc
  · rw [SS]; exact rr _ _ _ bd
  · obtain ⟨κ, κ0, e⟩ := hf; exact ⟨κ, κ0, by change T (x (ax j)) = _; rw [e, Ts]⟩
  · rcases fK with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨by change _ / r₁ = 0; rw [h1, zero_div], i0 f f2, (bn f a c).1 h2, (bn f a c).2.1 h3⟩
    · right; refine ⟨?_, i0 f f2, (bn f b d).2.2.1 h2, (bn f b d).2.2.2 h3⟩
      change ⟪f, e₁⟫_ℝ / r₁ + S * (⟪f, e₃⟫_ℝ / r₃) = 0
      rw [hS, show ⟪f, e₁⟫_ℝ = -(s * ⟪f, e₃⟫_ℝ) by linarith]; field_simp; ring
  · intro p p1 p2 p3
    obtain ⟨r1, r2⟩ := q1 p p1 p2 p3
    refine ⟨inn _ r1, ?_⟩
    have := inn _ r2
    rw [sc] at this
    obtain ⟨h1, h2, h3, h4, h5⟩ := this
    simp only [PiLp.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5
    have q4 : 0 < (r₃ ^ 2) ^ 2 := by positivity
    refine ⟨right_ne_zero_of_mul h1, ?_, ?_, ?_, ?_⟩ <;> refine le_of_mul_le_mul_left (?_ : (r₃ ^ 2) ^ 2 * _ ≤ (r₃ ^ 2) ^ 2 * _) q4 <;> linarith
  · intro p q p1 p2 p3 s1 s2 s3 lt
    have := q2 p q p1 p2 p3 s1 s2 s3 lt
    have T1 : ∀ v : E, ⟪v, e₂⟫_ℝ = T v 1 * r₂ := fun v => by change _ = _ / r₂ * r₂; field_simp
    rw [T1, T1, ← Ti (pj g _), sc, sc, real_inner_smul_left] at this
    simp only [PiLp.smul_apply, smul_eq_mul] at this
    change 0 < _ * _ * ⟪_, T (x (z q))⟫_ℝ
    have q6 : 0 < (r₃ ^ 2) ^ 3 * r₂ ^ 2 := by positivity
    refine (mul_pos_iff_of_pos_left q6).1 ?_
    linarith

end UnequalIntervals
