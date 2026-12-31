import TypeCosts.Patterns
import TypeCosts.Rays

/-!
# Sections 2 and 3 of 057b: eight of the nine patterns are impossible for rays
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open SevenApart (noSquare nn nn_norm nn_orth)

set_option linter.unusedVariables false

namespace TypeCosts

/-- Coordinates in which `A = (0,0,1)`, `B = (1,0,0)`, `C = (0,1,0)`, `D = (1,t,0)`, `E = (-t,1,0)`, `t > 0`, up to length. -/
structure Coord {V : Type} (R : V → V → Prop) (A B C D E : V) (t : ℝ) (X Y Z : V → ℝ) : Prop where
  pos : 0 < t
  symm : ∀ a b, R a b → R b a
  orth : ∀ a b, R a b → X a * X b + Y a * Y b + Z a * Z b = 0
  atA : ∀ a, R A a → Z a = 0
  atB : ∀ a, R B a → X a = 0
  atC : ∀ a, R C a → Y a = 0
  atD : ∀ a, R D a → X a = -t * Y a
  atE : ∀ a, R E a → Y a = t * X a
  nA : ∀ a, a ≠ A → X a = 0 → Y a ≠ 0
  nB : ∀ a, a ≠ B → Y a = 0 → Z a ≠ 0
  nC : ∀ a, a ≠ C → X a = 0 → Z a ≠ 0
  nD : ∀ a, a ≠ D → Y a = t * X a → Z a ≠ 0
  nE : ∀ a, a ≠ E → X a = -t * Y a → Z a ≠ 0

theorem coord_exists {V : Type} {x : V → E} (hx : IsRays x) {A B C D F : V} (AB : (orthGraph x).Adj A B) (AC : (orthGraph x).Adj A C)
    (BC : (orthGraph x).Adj B C) (AD : (orthGraph x).Adj A D) (AF : (orthGraph x).Adj A F) (DF : (orthGraph x).Adj D F)
    (nBD : ¬(orthGraph x).Adj B D) (hBD : B ≠ D) : ∃ t X Y Z, Coord (orthGraph x).Adj A B C D F t X Y Z := by
  set a := nn (x A)
  set b := nn (x B)
  set c := nn (x C)
  have inn : ∀ e f : E, ⟪e, f⟫_ℝ = ⟪e, a⟫_ℝ * ⟪f, a⟫_ℝ + ⟪e, b⟫_ℝ * ⟪f, b⟫_ℝ + ⟪e, c⟫_ℝ * ⟪f, c⟫_ℝ := fun e f => base_inner hx AB AC BC e f
  have nz : ∀ w, ‖x w‖ ≠ 0 := fun w => norm_ne_zero_iff.2 (hx.ne_zero w)
  have sc : ∀ w (e : E), ⟪e, nn (x w)⟫_ℝ = ‖x w‖⁻¹ * ⟪e, x w⟫_ℝ := fun w e => by unfold SevenApart.nn; rw [real_inner_smul_right]
  have sc0 : ∀ w (e : E), ⟪e, x w⟫_ℝ = 0 → ⟪e, nn (x w)⟫_ℝ = 0 := fun w e h => by rw [sc, h, mul_zero]
  have za : ∀ w, (orthGraph x).Adj A w → ⟪x w, a⟫_ℝ = 0 := fun w h => sc0 A _ h.symm.2
  have zb : ∀ w, (orthGraph x).Adj B w → ⟪x w, b⟫_ℝ = 0 := fun w h => sc0 B _ h.symm.2
  have zc : ∀ w, (orthGraph x).Adj C w → ⟪x w, c⟫_ℝ = 0 := fun w h => sc0 C _ h.symm.2
  -- two equal directions
  have par : ∀ w w', w ≠ w' → ∀ s : ℝ, ⟪x w', a⟫_ℝ = s * ⟪x w, a⟫_ℝ → ⟪x w', b⟫_ℝ = s * ⟪x w, b⟫_ℝ → ⟪x w', c⟫_ℝ = s * ⟪x w, c⟫_ℝ → False := by
    intro w w' hw s h1 h2 h3
    refine hx.not_parallel w w' hw s (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))
    rw [inn]
    simp only [inner_sub_left, real_inner_smul_left]
    rw [h1, h2, h3]; ring
  have aa : ⟪x A, a⟫_ℝ ≠ 0 := by
    intro h; rw [sc, real_inner_self_eq_norm_sq] at h
    exact (mul_ne_zero (inv_ne_zero (nz A)) (pow_ne_zero 2 (nz A))) h
  have bb : ⟪x B, b⟫_ℝ ≠ 0 := by
    intro h; rw [sc, real_inner_self_eq_norm_sq] at h
    exact (mul_ne_zero (inv_ne_zero (nz B)) (pow_ne_zero 2 (nz B))) h
  have cc : ⟪x C, c⟫_ℝ ≠ 0 := by
    intro h; rw [sc, real_inner_self_eq_norm_sq] at h
    exact (mul_ne_zero (inv_ne_zero (nz C)) (pow_ne_zero 2 (nz C))) h
  have ab := zb A AB.symm; have ac := zc A AC.symm
  have ba := za B AB; have bc := zc B BC.symm
  have ca := za C AC; have cb := zb C BC
  have da := za D AD; have fa := za F AF
  have db : ⟪x D, b⟫_ℝ ≠ 0 := by
    rw [sc, real_inner_comm]
    exact mul_ne_zero (inv_ne_zero (nz B)) (inner_ne hBD nBD)
  have dc : ⟪x D, c⟫_ℝ ≠ 0 := fun h =>
    par B D hBD (⟪x D, b⟫_ℝ / ⟪x B, b⟫_ℝ) (by rw [da, ba, mul_zero]) (by field_simp) (by rw [h, bc, mul_zero])
  have dF := inn (x D) (x F)
  rw [DF.2, da, fa] at dF
  set p := ⟪x D, b⟫_ℝ
  set q := ⟪x D, c⟫_ℝ
  -- the sign of `C`
  obtain ⟨s, s1, st⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 < s * q / p := by
    rcases lt_or_gt_of_ne (div_ne_zero dc db) with h | h
    · exact ⟨-1, by norm_num, by rw [neg_one_mul, neg_div]; linarith⟩
    · exact ⟨1, by norm_num, by rwa [one_mul]⟩
  have s0 : s ≠ 0 := by rintro rfl; norm_num at s1
  set t := s * q / p with ht
  have tp : t * p = s * q := by rw [ht]; field_simp
  have t0 := st.ne'
  have sq' : q = s * t * p := by linear_combination (-q) * s1 - s * tp
  have fb : ⟪x F, b⟫_ℝ = -t * (s * ⟪x F, c⟫_ℝ) := by
    refine mul_left_cancel₀ db ?_
    linear_combination -dF - ⟪x F, c⟫_ℝ * sq'
  have fc : ⟪x F, c⟫_ℝ ≠ 0 := fun h => by
    refine hx.ne_zero F (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    rw [inn, fa, fb, h]; ring
  refine ⟨t, fun w => ⟪x w, b⟫_ℝ, fun w => s * ⟪x w, c⟫_ℝ, fun w => ⟪x w, a⟫_ℝ, st, fun _ _ h => h.symm, fun w w' h => ?_, za, zb,
    fun w h => by simp only [zc w h, mul_zero], fun w h => ?_, fun w h => ?_, fun w hw h1 h2 => ?_, fun w hw h1 h2 => ?_, fun w hw h1 h2 => ?_, fun w hw h1 h2 => ?_,
    fun w hw h1 h2 => ?_⟩
  · have := inn (x w) (x w'); rw [h.2] at this; linear_combination -this + ⟪x w, c⟫_ℝ * ⟪x w', c⟫_ℝ * s1
  · have := inn (x D) (x w); rw [h.2, da] at this
    refine mul_left_cancel₀ db ?_
    linear_combination -this - ⟪x w, c⟫_ℝ * sq'
  · have := inn (x F) (x w); rw [h.2, fa, fb] at this
    refine mul_left_cancel₀ fc ?_
    linear_combination -s * this + ⟪x F, c⟫_ℝ * (t * ⟪x w, b⟫_ℝ) * s1
  · have h2 := (mul_eq_zero.1 h2).resolve_left s0
    exact par A w (Ne.symm hw) (⟪x w, a⟫_ℝ / ⟪x A, a⟫_ℝ) (by field_simp) (by rw [ab, mul_zero]; exact h1) (by rw [ac, mul_zero]; exact h2)
  · have h1 := (mul_eq_zero.1 h1).resolve_left s0
    exact par B w (Ne.symm hw) (⟪x w, b⟫_ℝ / ⟪x B, b⟫_ℝ) (by rw [ba, mul_zero]; exact h2) (by field_simp) (by rw [bc, mul_zero]; exact h1)
  · exact par C w (Ne.symm hw) (⟪x w, c⟫_ℝ / ⟪x C, c⟫_ℝ) (by rw [ca, mul_zero]; exact h2) (by rw [cb, mul_zero]; exact h1) (by field_simp)
  · refine par D w (Ne.symm hw) (⟪x w, b⟫_ℝ / p) (by rw [da, mul_zero]; exact h2) (by field_simp; rfl) ?_
    change _ = _ * q
    rw [sq']; field_simp
    linear_combination s * h1 - ⟪x w, c⟫_ℝ * s1
  · refine par F w (Ne.symm hw) (⟪x w, c⟫_ℝ / ⟪x F, c⟫_ℝ) (by rw [fa, mul_zero]; exact h2) ?_ (by field_simp)
    rw [fb, h1]; field_simp

namespace Coord
variable {V : Type} {R : V → V → Prop} {A B C D E : V} {t : ℝ} {X Y Z : V → ℝ}

theorem ne0 (h : Coord R A B C D E t X Y Z) (AB : A ≠ B) (w : V) : ¬(X w = 0 ∧ Y w = 0 ∧ Z w = 0) := by
  rintro ⟨h1, h2, h3⟩
  by_cases e : w = A
  · exact h.nB w (fun k => AB (e.symm.trans k)) h2 h3
  · exact h.nA w e h1 h2

/-- Row `B, D`: first slot `(0,1,u)`, second `(-t,1,-1/u)`, output `(S(u), t u, -t)`; `u' = 1/u`. -/
theorem outBD (h : Coord R A B C D E t X Y Z) (AB : A ≠ B) {i j k : V} (iA : i ≠ A) (iC : i ≠ C) (jA : j ≠ A) (jE : j ≠ E) (hi : R B i) (hj : R D j)
    (ij : R i j) (ik : R i k) (jk : R j k) : ∃ u u' p q r, u * u' = 1 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ (X i = 0 ∧ Y i = p ∧ Z i = p * u) ∧
      (X j = q * -t ∧ Y j = q ∧ Z j = q * -u') ∧ X k = r * (u + u') ∧ Y k = r * (t * u) ∧ Z k = r * -t := by
  have t0 := h.pos.ne'
  have x1 := h.atB i hi
  have y1 := h.nA i iA x1
  have z1 := h.nC i iC x1
  have x2 := h.atD j hj
  have y2 : Y j ≠ 0 := fun e => h.nA j jA (by rw [x2, e, mul_zero]) e
  have o1 := h.orth i j ij
  have o2 := h.orth i k ik
  have o3 := h.orth j k jk
  rw [x1] at o1 o2
  rw [x2] at o3
  have z2 : Z j = Y j * -(Y i / Z i) := by field_simp; linarith
  have y3 : Y k = -Z k / t * (t * (Z i / Y i)) := by field_simp; linarith
  have x3 : X k = -Z k / t * (Z i / Y i + Y i / Z i) := by
    rw [z2, y3] at o3
    have : Y j * (-t * X k - Z k * (Z i / Y i + Y i / Z i)) = 0 := by
      rw [← o3]; field_simp; ring
    have := (mul_eq_zero.1 this).resolve_left y2
    field_simp at this ⊢; linarith
  refine ⟨Z i / Y i, Y i / Z i, Y i, Y j, -Z k / t, by field_simp, y1, y2, fun e => ?_, ⟨x1, rfl, by field_simp⟩, ⟨by rw [x2]; ring, rfl, z2⟩, x3, y3, by field_simp⟩
  have zk : Z k = 0 := by have := (div_eq_zero_iff.1 e).resolve_right t0; linarith
  exact h.ne0 AB k ⟨by rw [x3, e, zero_mul], by rw [y3, e, zero_mul], zk⟩

/-- Row `B, E`: `(0,1,u)`, `(-1,-t,t/u)`, output `(-t S(u), u, -1)`. -/
theorem outBE (h : Coord R A B C D E t X Y Z) (AB : A ≠ B) {i j k : V} (iA : i ≠ A) (iC : i ≠ C) (jA : j ≠ A) (jD : j ≠ D) (hi : R B i) (hj : R E j)
    (ij : R i j) (ik : R i k) (jk : R j k) : ∃ u u' p q r, u * u' = 1 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ (X i = 0 ∧ Y i = p ∧ Z i = p * u) ∧
      (X j = q * -1 ∧ Y j = q * -t ∧ Z j = q * (t * u')) ∧ X k = r * (-t * (u + u')) ∧ Y k = r * u ∧ Z k = r * -1 := by
  have t0 := h.pos.ne'
  have x1 := h.atB i hi
  have y1 := h.nA i iA x1
  have z1 := h.nC i iC x1
  have y2 := h.atE j hj
  have x2 : X j ≠ 0 := fun e => h.nA j jA e (by rw [y2, e, mul_zero])
  have o1 := h.orth i j ij
  have o2 := h.orth i k ik
  have o3 := h.orth j k jk
  rw [x1, y2] at o1
  rw [x1] at o2
  rw [y2] at o3
  have z2 : Z j = -X j * (t * (Y i / Z i)) := by field_simp; linarith
  have y3 : Y k = -Z k * (Z i / Y i) := by field_simp; linarith
  have x3 : X k = -Z k * (-t * (Z i / Y i + Y i / Z i)) := by
    rw [z2, y3] at o3
    have : X j * (X k - t * Z k * (Z i / Y i + Y i / Z i)) = 0 := by rw [← o3]; field_simp; ring
    have := (mul_eq_zero.1 this).resolve_left x2
    linarith
  refine ⟨Z i / Y i, Y i / Z i, Y i, -X j, -Z k, by field_simp, y1, neg_ne_zero.2 x2, fun e => ?_, ⟨x1, rfl, by field_simp⟩, ⟨by ring, by rw [y2]; ring, z2⟩, x3, y3, by ring⟩
  exact h.ne0 AB k ⟨by rw [x3, e, zero_mul], by rw [y3, e, zero_mul], neg_eq_zero.1 e⟩

/-- Row `C, D`: `(-1,0,u)`, `(-t,1,-t/u)`, output `(u, t S(u), 1)`. -/
theorem outCD (h : Coord R A B C D E t X Y Z) (AB : A ≠ B) {i j k : V} (iA : i ≠ A) (iB : i ≠ B) (jA : j ≠ A) (jE : j ≠ E) (hi : R C i) (hj : R D j)
    (ij : R i j) (ik : R i k) (jk : R j k) : ∃ u u' p q r, u * u' = 1 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ (X i = p * -1 ∧ Y i = 0 ∧ Z i = p * u) ∧
      (X j = q * -t ∧ Y j = q ∧ Z j = q * (-t * u')) ∧ X k = r * u ∧ Y k = r * (t * (u + u')) ∧ Z k = r := by
  have t0 := h.pos.ne'
  have y1 := h.atC i hi
  have x1 : X i ≠ 0 := fun e => h.nA i iA e y1
  have z1 := h.nB i iB y1
  have x2 := h.atD j hj
  have y2 : Y j ≠ 0 := fun e => h.nA j jA (by rw [x2, e, mul_zero]) e
  have o1 := h.orth i j ij
  have o2 := h.orth i k ik
  have o3 := h.orth j k jk
  rw [y1, x2] at o1
  rw [y1] at o2
  rw [x2] at o3
  have z2 : Z j = Y j * (-t * (-X i / Z i)) := by field_simp; linarith
  have x3 : X k = Z k * (Z i / -X i) := by field_simp; linarith
  have y3 : Y k = Z k * (t * (Z i / -X i + -X i / Z i)) := by
    rw [z2, x3] at o3
    have : Y j * (Y k - t * Z k * (Z i / -X i + -X i / Z i)) = 0 := by rw [← o3]; field_simp; ring
    have := (mul_eq_zero.1 this).resolve_left y2
    linarith
  refine ⟨Z i / -X i, -X i / Z i, -X i, Y j, Z k, by field_simp, neg_ne_zero.2 x1, y2, fun e => ?_, ⟨by ring, y1, by field_simp⟩, ⟨by rw [x2]; ring, rfl, z2⟩, x3, y3, rfl⟩
  exact h.ne0 AB k ⟨by rw [x3, e, zero_mul], by rw [y3, e, zero_mul], e⟩

end Coord

/-! ### Signs -/

theorem sign_pos {u u' : ℝ} (h : u * u' = 1) : 0 < u * (u + u') := by nlinarith [sq_nonneg u]

/-- A `B, E` output and a `C, D` output are not both at a right angle to a horizontal ray (or equal). -/
theorem sign_rule {t u u' w w' r r' g₁ g₂ : ℝ} (t0 : 0 < t) (hu : u * u' = 1) (hw : w * w' = 1) (hr : r ≠ 0) (hr' : r' ≠ 0)
    (h1 : g₁ * (r * (-t * (u + u'))) + g₂ * (r * u) = 0) (h2 : g₁ * (r' * w) + g₂ * (r' * (t * (w + w'))) = 0) : g₁ = 0 ∧ g₂ = 0 := by
  have pu := mul_pos t0 (sign_pos hu)
  have pw := mul_pos t0 (sign_pos hw)
  have u0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu
  have w0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have e1 : g₁ * (-t * (u + u')) + g₂ * u = 0 := mul_left_cancel₀ hr (by linear_combination h1)
  have e2 : g₁ * w + g₂ * (t * (w + w')) = 0 := mul_left_cancel₀ hr' (by linear_combination h2)
  have a1 : g₁ * (t * (u * (u + u'))) = g₂ * u ^ 2 := by linear_combination -u * e1
  have a2 : g₁ * w ^ 2 = -(g₂ * (t * (w * (w + w')))) := by linear_combination w * e2
  have b1 : 0 ≤ g₁ * g₂ := by
    by_contra hn
    push Not at hn
    have : g₁ * g₂ * (t * (u * (u + u'))) = g₂ ^ 2 * u ^ 2 := by linear_combination g₂ * a1
    nlinarith [mul_neg_of_neg_of_pos hn pu, mul_nonneg (sq_nonneg g₂) (sq_nonneg u)]
  have b2 : g₁ * g₂ * w ^ 2 = -(g₂ ^ 2 * (t * (w * (w + w')))) := by linear_combination g₂ * a2
  have g2 : g₂ = 0 := by
    have k1 := mul_nonneg b1 (sq_nonneg w)
    have k2 : g₂ ^ 2 * (t * (w * (w + w'))) ≤ 0 := by linarith
    have k3 : g₂ ^ 2 ≤ 0 := by
      by_contra hn; push Not at hn; nlinarith [mul_pos hn pw]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm k3 (sq_nonneg _))
  refine ⟨?_, g2⟩
  rw [g2, zero_mul, neg_zero] at a2
  exact (mul_eq_zero.1 a2).resolve_right (pow_ne_zero 2 w0)

theorem pos_aux {t v v' : ℝ} (tp : 0 < t) (hv : v * v' = 1) : 0 < v * (t ^ 2 * (v + v') + v) := by
  have := mul_pos (pow_pos tp 2) (sign_pos hv)
  have := sq_nonneg v
  rw [show v * (t ^ 2 * (v + v') + v) = t ^ 2 * (v * (v + v')) + v ^ 2 by ring]
  linarith

/-- The equations of case 5. -/
theorem alg5 {t u u' v v' w w' a a' b b' : ℝ} (tp : 0 < t) (hu : u * u' = 1) (hv : v * v' = 1) (hw : w * w' = 1) (x14 : a ≠ 0) (x15 : b ≠ 0)
    (FN' : t * (w + w') + u = 0) (GK' : t ^ 2 * (v + v') + v + u' = 0) (KO' : -t * (v + v') * a - a' = 0)
    (NP' : w * b + t ^ 2 * (w + w') * b + b' = 0) (o1 : a * b + 0 * (t * b) + a' * b' = 0) : False := by
  -- signs: `v w > 0` and `v w < 0`
  have pv := sign_pos hv; have pw := sign_pos hw
  have v0 : v ≠ 0 := left_ne_zero_of_mul_eq_one hv
  have w0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have E1 : t * (w + w') * (t ^ 2 * (v + v') + v) = 1 := by linear_combination hu + (t ^ 2 * (v + v') + v) * FN' - u * GK'
  have E2 : t * (v + v') * (w + t ^ 2 * (w + w')) = -1 := by
    refine mul_left_cancel₀ (mul_ne_zero x14 x15) ?_
    linear_combination (-(w * b + t ^ 2 * (w + w') * b)) * KO' - a' * NP' + o1
  have a1 : 0 < w * (w + w') * (v * (t ^ 2 * (v + v') + v)) := by
    exact mul_pos pw (pos_aux tp hv)
  have a2 : 0 < v * (v + v') * (w * (w + t ^ 2 * (w + w'))) := by
    have := pos_aux tp hw; rw [add_comm] at this
    exact mul_pos pv this
  have b1 : t * (w * (w + w') * (v * (t ^ 2 * (v + v') + v))) = v * w := by linear_combination v * w * E1
  have b2 : t * (v * (v + v') * (w * (w + t ^ 2 * (w + w')))) = -(v * w) := by linear_combination v * w * E2
  linarith [mul_pos tp a1, mul_pos tp a2]

/-- The equations of case 6. -/
theorem alg6 {t u u' v v' w w' z z' : ℝ} (tp : 0 < t) (hu : u * u' = 1) (hv : v * v' = 1) (hw : w * w' = 1) (hz : z * z' = 1)
    (FN' : t * (w + w') + u = 0) (GQ' : -z - t ^ 2 * (z + z') + t * u' = 0) (IQ' : t * (z + z') + v = 0)
    (JN' : -w - t ^ 2 * (w + w') + t * v' = 0) : False := by
  -- `(w + w')(z + t² S(z)) = -1` and the reverse
  have t0 := tp.ne'
  have E1 : (w + w') * (z + t ^ 2 * (z + z')) = -1 := by
    refine mul_left_cancel₀ t0 ?_
    linear_combination (-t) * hu + (z + t ^ 2 * (z + z')) * FN' + u * GQ'
  have E2 : (z + z') * (w + t ^ 2 * (w + w')) = -1 := by
    refine mul_left_cancel₀ t0 ?_
    linear_combination (-t) * hv + (w + t ^ 2 * (w + w')) * IQ' + v * JN'
  -- subtract: `w' z = z' w`, so `z² = w²`, and then `E1` is impossible
  have e : w' * z = z' * w := by linear_combination E1 - E2
  have sq : z ^ 2 = w ^ 2 := by linear_combination (w * z) * e + (-z ^ 2) * hw + w ^ 2 * hz
  have pz := sign_pos hz; have pw := sign_pos hw
  have : (w + w') * (z + t ^ 2 * (z + z')) = -1 := E1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with k | k
  · subst k
    have : z' = w' := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hz) (hz.trans hw.symm)
    subst this
    nlinarith [sq_nonneg (z + z'), mul_nonneg (sq_nonneg t) (sq_nonneg (z + z'))]
  · have k' : z' = -w' := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hz) (by rw [hz, k]; linear_combination -hw)
    rw [k, k'] at E1
    -- `(w + w') w + t² (w + w')² = 1` but `(w + w') w = w² + 1`
    nlinarith [sq_nonneg w, mul_pos (pow_pos tp 2) (show 0 < (w + w') ^ 2 by
      have : w + w' ≠ 0 := fun k => by rw [k, mul_zero] at pw; exact lt_irrefl _ pw
      positivity)]

/-- The equations of case 8. -/
theorem alg8 {t u u' w w' z z' r : ℝ} (tp : 0 < t) (hu : u * u' = 1) (hw : w * w' = 1) (hz : z * z' = 1) (HL' : w = t * (u + u'))
    (HP' : t ^ 2 * (u + u') + u + t * z' = 0) (hr : r = t * (z + w')) (main : w * (1 + r ^ 2) + z * (u * r - 1) = 0) : False := by
  -- signs
  have pu := sign_pos hu
  have u0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu
  have uz : u * z < 0 := by
    -- `t z' = -(u + t w)`
    have : t * (u * z') = -(u ^ 2 + t ^ 2 * (u * (u + u'))) := by linear_combination u * HP'
    have k1 : u * z' < 0 := by
      by_contra hn; push Not at hn
      linarith [mul_nonneg tp.le hn, mul_pos (pow_pos tp 2) pu, sq_nonneg u]
    have k2 : u * z = (u * z') * z ^ 2 := by linear_combination (-u * z) * hz
    rw [k2]; exact mul_neg_of_neg_of_pos k1 (sq_pos_of_ne_zero (left_ne_zero_of_mul_eq_one hz))
  have uw : 0 < u * w := by rw [HL', show u * (t * (u + u')) = t * (u * (u + u')) by ring]; exact mul_pos tp pu
  have uwp : t * (u * w') < 1 := by
    -- `t u = u w / S(u)`
    have k1 : t * (u * w') * (u * (u + u')) = u ^ 2 := by
      have : t * (u + u') * w' = 1 := by rw [← HL']; exact hw
      linear_combination u ^ 2 * this
    have k2 : u * (u + u') = u ^ 2 + 1 := by linear_combination hu
    rw [k2] at k1
    by_contra hn; push Not at hn
    linarith [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ u ^ 2 + 1)]
  have ur : u * r < 1 := by
    have : u * r = t * (u * z) + t * (u * w') := by rw [hr]; ring
    rw [this]; linarith [mul_neg_of_pos_of_neg tp uz]
  have c1 : 0 < u * w * (1 + r ^ 2) := by positivity
  have c2 : 0 < u * z * (u * r - 1) := mul_pos_of_neg_of_neg uz (by linarith)
  have : u * w * (1 + r ^ 2) + u * z * (u * r - 1) = 0 := by linear_combination u * main
  linarith

/-! ### The patterns -/

set_option maxHeartbeats 1000000

section Cases
variable {V : Type} {R : V → V → Prop} {φ : ℕ → V} {t : ℝ} {X Y Z : V → ℝ} {n : ℕ}

/-- All edges of a pattern: inside the triples and added. -/
def Pattern.edges (P : Pattern) : List (ℕ × ℕ) := P.added ++ P.triples.flatMap fun s => [(s.1, s.2.1), (s.1, s.2.2), (s.2.1, s.2.2)]

/-- The names in coordinates. -/
structure Named (R : V → V → Prop) (φ : ℕ → V) (n : ℕ) (L : List (ℕ × ℕ)) (t : ℝ) (X Y Z : V → ℝ) : Prop where
  co : Coord R (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) t X Y Z
  ne : ∀ i j, i < n ∧ j < n ∧ i ≠ j → φ i ≠ φ j
  ed : ∀ e ∈ L, R (φ e.1) (φ e.2)

theorem cancel2 {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a * b * c = 0) : c = 0 := (mul_eq_zero.1 h).resolve_left (mul_ne_zero ha hb)

variable {L : List (ℕ × ℕ)}

/-- A horizontal ray `g` at a right angle to a `B, E` output and to a `C, D` output. -/
theorem no_flat (h : Named R φ n L t X Y Z) (h01 : φ 0 ≠ φ 1) {i j k i' j' k' g : ℕ}
    (hn : (i < n ∧ 0 < n ∧ i ≠ 0) ∧ (i < n ∧ 2 < n ∧ i ≠ 2) ∧ (j < n ∧ 0 < n ∧ j ≠ 0) ∧ (j < n ∧ 3 < n ∧ j ≠ 3) ∧
      (i' < n ∧ 0 < n ∧ i' ≠ 0) ∧ (i' < n ∧ 1 < n ∧ i' ≠ 1) ∧ (j' < n ∧ 0 < n ∧ j' ≠ 0) ∧ (j' < n ∧ 4 < n ∧ j' ≠ 4))
    (he : (1, i) ∈ L ∧ (4, j) ∈ L ∧ (i, j) ∈ L ∧ (i, k) ∈ L ∧ (j, k) ∈ L ∧ (2, i') ∈ L ∧ (3, j') ∈ L ∧ (i', j') ∈ L ∧ (i', k') ∈ L ∧ (j', k') ∈ L)
    (hg : (0, g) ∈ L ∧ (g, k) ∈ L ∧ (g, k') ∈ L) : False := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hn
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := he
  obtain ⟨g1, g2, g3⟩ := hg
  obtain ⟨u, u', p, q, r, hu, -, -, r0, -, -, x1, y1, z1⟩ := h.co.outBE h01 (h.ne _ _ n1) (h.ne _ _ n2) (h.ne _ _ n3) (h.ne _ _ n4) (h.ed _ e1) (h.ed _ e2)
    (h.ed _ e3) (h.ed _ e4) (h.ed _ e5)
  obtain ⟨w, w', p', q', r', hw, -, -, r0', -, -, x2, y2, z2⟩ := h.co.outCD h01 (h.ne _ _ n5) (h.ne _ _ n6) (h.ne _ _ n7) (h.ne _ _ n8) (h.ed _ e6) (h.ed _ e7)
    (h.ed _ e8) (h.ed _ e9) (h.ed _ e10)
  have z0 := h.co.atA _ (h.ed _ g1)
  have o1 := h.co.orth _ _ (h.ed _ g2)
  have o2 := h.co.orth _ _ (h.ed _ g3)
  simp only at x1 y1 x2 y2 z0 o1 o2
  rw [z0, zero_mul, add_zero, x1, y1] at o1
  rw [z0, zero_mul, add_zero, x2, y2] at o2
  obtain ⟨k1, k2⟩ := sign_rule h.co.pos hu hw r0 r0' o1 o2
  exact h.co.ne0 h01 _ ⟨k1, k2, z0⟩

/-- One ray that is a `B, E` output and a `C, D` output. -/
theorem no_both (h : Named R φ n L t X Y Z) (h01 : φ 0 ≠ φ 1) {i j k i' j' : ℕ}
    (hn : (i < n ∧ 0 < n ∧ i ≠ 0) ∧ (i < n ∧ 2 < n ∧ i ≠ 2) ∧ (j < n ∧ 0 < n ∧ j ≠ 0) ∧ (j < n ∧ 3 < n ∧ j ≠ 3) ∧
      (i' < n ∧ 0 < n ∧ i' ≠ 0) ∧ (i' < n ∧ 1 < n ∧ i' ≠ 1) ∧ (j' < n ∧ 0 < n ∧ j' ≠ 0) ∧ (j' < n ∧ 4 < n ∧ j' ≠ 4))
    (he : (1, i) ∈ L ∧ (4, j) ∈ L ∧ (i, j) ∈ L ∧ (k, i) ∈ L ∧ (k, j) ∈ L ∧ (2, i') ∈ L ∧ (3, j') ∈ L ∧ (i', j') ∈ L ∧ (k, i') ∈ L ∧ (k, j') ∈ L) :
    False := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hn
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := he
  have sy := h.co.symm
  obtain ⟨u, u', p, q, r, hu, -, -, r0, -, -, x1, y1, z1⟩ := h.co.outBE h01 (h.ne _ _ n1) (h.ne _ _ n2) (h.ne _ _ n3) (h.ne _ _ n4) (h.ed _ e1) (h.ed _ e2)
    (h.ed _ e3) (sy _ _ (h.ed _ e4)) (sy _ _ (h.ed _ e5))
  obtain ⟨w, w', p', q', r', hw, -, -, r0', -, -, x2, y2, z2⟩ := h.co.outCD h01 (h.ne _ _ n5) (h.ne _ _ n6) (h.ne _ _ n7) (h.ne _ _ n8) (h.ed _ e6) (h.ed _ e7)
    (h.ed _ e8) (sy _ _ (h.ed _ e9)) (sy _ _ (h.ed _ e10))
  simp only at x1 y1 x2 y2
  -- the horizontal vector at a right angle to its projection
  obtain ⟨k1, k2⟩ := sign_rule (g₁ := Y (φ k)) (g₂ := -X (φ k)) h.co.pos hu hw r0 r0' (by rw [← x1, ← y1]; ring) (by rw [← x2, ← y2]; ring)
  have w0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hw
  rw [x2] at k2
  exact mul_ne_zero r0' w0 (neg_eq_zero.1 k2)

theorem mem_edges {P : Pattern} {e : ℕ × ℕ} (h : (P.edges.contains e) = true) : e ∈ P.edges := by simpa using h

theorem no5 (h : Named R φ 17 (Pattern.edges ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
      [(1, 5), (1, 8), (2, 11), (2, 14), (3, 6), (3, 12), (4, 9), (4, 15), (5, 13), (6, 10), (7, 16), (10, 14), (13, 15)]⟩) t X Y Z) : False := by
  have h01 := h.ne 0 1 (by decide)
  have ed := fun i j hij => h.ed (i, j) hij
  have tp := h.co.pos
  obtain ⟨u, u', p₁, q₁, r₁, hu, p10, q10, -, ⟨x5, y5, z5⟩, ⟨x6, y6, z6⟩, -⟩ := h.co.outBD h01 (h.ne 5 0 (by decide)) (h.ne 5 2 (by decide)) (h.ne 6 0 (by decide))
    (h.ne 6 4 (by decide)) (ed 1 5 (by decide)) (ed 3 6 (by decide)) (ed 5 6 (by decide)) (ed 5 7 (by decide)) (ed 6 7 (by decide))
  obtain ⟨v, v', p₂, q₂, r₂, hv, -, -, r20, -, -, x10, y10, z10⟩ := h.co.outBE h01 (h.ne 8 0 (by decide)) (h.ne 8 2 (by decide)) (h.ne 9 0 (by decide))
    (h.ne 9 3 (by decide)) (ed 1 8 (by decide)) (ed 4 9 (by decide)) (ed 8 9 (by decide)) (ed 8 10 (by decide)) (ed 9 10 (by decide))
  obtain ⟨w, w', p₃, q₃, r₃, hw, -, -, r30, -, -, x13, y13, z13⟩ := h.co.outCD h01 (h.ne 11 0 (by decide)) (h.ne 11 1 (by decide)) (h.ne 12 0 (by decide))
    (h.ne 12 4 (by decide)) (ed 2 11 (by decide)) (ed 3 12 (by decide)) (ed 11 12 (by decide)) (ed 11 13 (by decide)) (ed 12 13 (by decide))
  -- `O = (-1, 0, z)`, `P = (-1, -t, z₂)`, `z z₂ = -1`
  have y14 := h.co.atC _ (ed 2 14 (by decide))
  have x14 : X (φ 14) ≠ 0 := fun e => h.co.nA _ (h.ne 14 0 (by decide)) e y14
  have y15 := h.co.atE _ (ed 4 15 (by decide))
  have x15 : X (φ 15) ≠ 0 := fun e => h.co.nA _ (h.ne 15 0 (by decide)) e (by rw [y15, e, mul_zero])
  have o1 := h.co.orth _ _ (ed 14 15 (by decide))
  have FN := h.co.orth _ _ (ed 5 13 (by decide))
  have GK := h.co.orth _ _ (ed 6 10 (by decide))
  have KO := h.co.orth _ _ (ed 10 14 (by decide))
  have NP := h.co.orth _ _ (ed 13 15 (by decide))
  simp only at *
  rw [x5, y5, z5, x13, y13, z13] at FN
  rw [x6, y6, z6, x10, y10, z10] at GK
  rw [x10, z10, y14] at KO
  rw [x13, y13, z13, y15] at NP
  rw [y14] at o1
  have FN' : t * (w + w') + u = 0 := cancel2 p10 r30 (by linear_combination FN)
  have GK' : t ^ 2 * (v + v') + v + u' = 0 := cancel2 q10 r20 (by linear_combination GK)
  have KO' : -t * (v + v') * X (φ 14) - Z (φ 14) = 0 := (mul_eq_zero.1 (show r₂ * _ = 0 by linear_combination KO)).resolve_left r20
  have NP' : w * X (φ 15) + t ^ 2 * (w + w') * X (φ 15) + Z (φ 15) = 0 := (mul_eq_zero.1 (show r₃ * _ = 0 by linear_combination NP)).resolve_left r30
  exact alg5 tp hu hv hw x14 x15 FN' GK' KO' NP' (by linear_combination o1)

theorem no6 (h : Named R φ 17 (Pattern.edges ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
      [(1, 5), (1, 8), (2, 11), (2, 14), (3, 12), (3, 15), (4, 6), (4, 9), (5, 13), (6, 16), (7, 10), (8, 16), (9, 13)]⟩) t X Y Z) : False := by
  have h01 := h.ne 0 1 (by decide)
  have ed := fun i j hij => h.ed (i, j) hij
  have tp := h.co.pos
  obtain ⟨u, u', p₁, q₁, r₁, hu, p10, q10, -, ⟨x5, y5, z5⟩, ⟨x6, y6, z6⟩, -⟩ := h.co.outBE h01 (h.ne 5 0 (by decide)) (h.ne 5 2 (by decide)) (h.ne 6 0 (by decide))
    (h.ne 6 3 (by decide)) (ed 1 5 (by decide)) (ed 4 6 (by decide)) (ed 5 6 (by decide)) (ed 5 7 (by decide)) (ed 6 7 (by decide))
  obtain ⟨v, v', p₂, q₂, r₂, hv, p20, q20, -, ⟨x8, y8, z8⟩, ⟨x9, y9, z9⟩, -⟩ := h.co.outBE h01 (h.ne 8 0 (by decide)) (h.ne 8 2 (by decide)) (h.ne 9 0 (by decide))
    (h.ne 9 3 (by decide)) (ed 1 8 (by decide)) (ed 4 9 (by decide)) (ed 8 9 (by decide)) (ed 8 10 (by decide)) (ed 9 10 (by decide))
  obtain ⟨w, w', p₃, q₃, r₃, hw, -, -, r30, -, -, x13, y13, z13⟩ := h.co.outCD h01 (h.ne 11 0 (by decide)) (h.ne 11 1 (by decide)) (h.ne 12 0 (by decide))
    (h.ne 12 4 (by decide)) (ed 2 11 (by decide)) (ed 3 12 (by decide)) (ed 11 12 (by decide)) (ed 11 13 (by decide)) (ed 12 13 (by decide))
  obtain ⟨z, z', p₄, q₄, r₄, hz, -, -, r40, -, -, x16, y16, z16⟩ := h.co.outCD h01 (h.ne 14 0 (by decide)) (h.ne 14 1 (by decide)) (h.ne 15 0 (by decide))
    (h.ne 15 4 (by decide)) (ed 2 14 (by decide)) (ed 3 15 (by decide)) (ed 14 15 (by decide)) (ed 14 16 (by decide)) (ed 15 16 (by decide))
  have FN := h.co.orth _ _ (ed 5 13 (by decide))
  have GQ := h.co.orth _ _ (ed 6 16 (by decide))
  have IQ := h.co.orth _ _ (ed 8 16 (by decide))
  have JN := h.co.orth _ _ (ed 9 13 (by decide))
  simp only at *
  rw [x5, y5, z5, x13, y13, z13] at FN
  rw [x6, y6, z6, x16, y16, z16] at GQ
  rw [x8, y8, z8, x16, y16, z16] at IQ
  rw [x9, y9, z9, x13, y13, z13] at JN
  have FN' : t * (w + w') + u = 0 := cancel2 p10 r30 (by linear_combination FN)
  have GQ' : -z - t ^ 2 * (z + z') + t * u' = 0 := cancel2 q10 r40 (by linear_combination GQ)
  have IQ' : t * (z + z') + v = 0 := cancel2 p20 r40 (by linear_combination IQ)
  have JN' : -w - t ^ 2 * (w + w') + t * v' = 0 := cancel2 q20 r30 (by linear_combination JN)
  exact alg6 tp hu hv hw hz FN' GQ' IQ' JN'

theorem no8 (h : Named R φ 17 (Pattern.edges ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
      [(1, 5), (1, 8), (2, 11), (2, 14), (3, 12), (3, 15), (4, 6), (7, 9), (7, 11), (7, 15), (10, 12), (10, 14), (13, 16)]⟩) t X Y Z) : False := by
  have h01 := h.ne 0 1 (by decide)
  have ed := fun i j hij => h.ed (i, j) hij
  have tp := h.co.pos
  obtain ⟨u, u', p₁, q₁, r₁, hu, -, -, r10, -, -, x7, y7, z7⟩ := h.co.outBE h01 (h.ne 5 0 (by decide)) (h.ne 5 2 (by decide)) (h.ne 6 0 (by decide))
    (h.ne 6 3 (by decide)) (ed 1 5 (by decide)) (ed 4 6 (by decide)) (ed 5 6 (by decide)) (ed 5 7 (by decide)) (ed 6 7 (by decide))
  obtain ⟨w, w', p₃, q₃, r₃, hw, p30, q30, -, ⟨x11, y11, z11⟩, ⟨x12, y12, z12⟩, -⟩ := h.co.outCD h01 (h.ne 11 0 (by decide)) (h.ne 11 1 (by decide))
    (h.ne 12 0 (by decide)) (h.ne 12 4 (by decide)) (ed 2 11 (by decide)) (ed 3 12 (by decide)) (ed 11 12 (by decide)) (ed 11 13 (by decide)) (ed 12 13 (by decide))
  obtain ⟨z, z', p₄, q₄, r₄, hz, p40, q40, -, ⟨x14, y14, z14⟩, ⟨x15, y15, z15⟩, -⟩ := h.co.outCD h01 (h.ne 14 0 (by decide)) (h.ne 14 1 (by decide))
    (h.ne 15 0 (by decide)) (h.ne 15 4 (by decide)) (ed 2 14 (by decide)) (ed 3 15 (by decide)) (ed 14 15 (by decide)) (ed 14 16 (by decide)) (ed 15 16 (by decide))
  have HL := h.co.orth _ _ (ed 7 11 (by decide))
  have HP := h.co.orth _ _ (ed 7 15 (by decide))
  have KM := h.co.orth _ _ (ed 10 12 (by decide))
  have KO := h.co.orth _ _ (ed 10 14 (by decide))
  have HJ := h.co.orth _ _ (ed 7 9 (by decide))
  have IJ := h.co.orth _ _ (ed 8 9 (by decide))
  have IK := h.co.orth _ _ (ed 8 10 (by decide))
  have JK := h.co.orth _ _ (ed 9 10 (by decide))
  have x8 := h.co.atB _ (ed 1 8 (by decide))
  have y8 := h.co.nA _ (h.ne 8 0 (by decide)) x8
  simp only at *
  rw [x7, y7, z7, x11, y11, z11] at HL
  rw [x7, y7, z7, x15, y15, z15] at HP
  rw [x12, y12, z12] at KM
  rw [x14, y14, z14] at KO
  rw [x7, y7, z7] at HJ
  rw [x8] at IJ IK
  have HL' : w = t * (u + u') := by have := cancel2 r10 p30 (c := t * (u + u') - w) (by linear_combination HL); linarith
  have HP' : t ^ 2 * (u + u') + u + t * z' = 0 := cancel2 r10 q40 (by linear_combination HP)
  have KM' : Y (φ 10) = t * X (φ 10) + t * w' * Z (φ 10) := mul_left_cancel₀ q30 (by linear_combination KM)
  have KO' : X (φ 10) = z * Z (φ 10) := mul_left_cancel₀ p40 (by linear_combination -KO)
  have HJ' : -w * X (φ 9) + u * Y (φ 9) - Z (φ 9) = 0 := (mul_eq_zero.1 (show r₁ * _ = 0 by rw [HL']; linear_combination HJ)).resolve_left r10
  -- `K = κ (z, r, 1)`
  set κ := Z (φ 10)
  set r := t * (z + w') with hr
  have yk : Y (φ 10) = r * κ := by rw [KM', KO', hr]; ring
  have κ0 : κ ≠ 0 := fun e => h.co.ne0 h01 (φ 10) ⟨by rw [KO', e, mul_zero], by rw [yk, e, mul_zero], e⟩
  rw [yk] at IK
  rw [KO', yk] at JK
  have IK' : Z (φ 8) = -r * Y (φ 8) := mul_right_cancel₀ κ0 (by linear_combination IK)
  have JK' : z * X (φ 9) + r * Y (φ 9) + Z (φ 9) = 0 := (mul_eq_zero.1 (show κ * _ = 0 by linear_combination JK)).resolve_left κ0
  rw [IK'] at IJ
  have IJ' : Y (φ 9) = r * Z (φ 9) := mul_left_cancel₀ y8 (by linear_combination IJ)
  have z0 : z ≠ 0 := left_ne_zero_of_mul_eq_one hz
  have j0 : Z (φ 9) ≠ 0 := fun e => by
    rw [e, mul_zero] at IJ'
    rw [IJ', e] at JK'
    exact h.co.ne0 h01 (φ 9) ⟨(mul_eq_zero.1 (show z * X (φ 9) = 0 by linarith)).resolve_left z0, IJ', e⟩
  have main : w * (1 + r ^ 2) + z * (u * r - 1) = 0 := by
    refine (mul_eq_zero.1 (show Z (φ 9) * _ = 0 from ?_)).resolve_left j0
    linear_combination z * HJ' + w * JK' - (z * u + w * r) * IJ'
  exact alg8 tp hu hw hz HL' HP' hr main

end Cases

end TypeCosts
