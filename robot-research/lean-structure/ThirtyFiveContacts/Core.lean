import ThirtyFiveContacts.Slice

/-! # The two tests at one frame (section 1 of the text) -/

open Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThirtyFiveContacts
open Polygon (Frame)

/-! ### Angles up to multiples of `π` -/

/-- The same direction up to sign gives the same `cos (ψ + 6 ·)`. -/
lemma pol {A B α β : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hc : A * Real.cos α = B * Real.cos β) (hs : A * Real.sin α = B * Real.sin β)
    (ψ : ℝ) : Real.cos (ψ + 6 * α) = Real.cos (ψ + 6 * β) := by
  have : A * B * Real.sin (α - β) = 0 := by
    rw [Real.sin_sub]; linear_combination B * Real.cos β * hs - B * Real.sin β * hc
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hA hB))
  rw [show ψ + 6 * α = ψ + 6 * β + ((3 * n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith, Real.cos_add_int_mul_two_pi]

/-- The radius that goes with `v`. -/
lemma v_polar {t r : ℝ} (ht : t ≠ 0) : ∃ R : ℝ, 0 < R ∧ t * Real.cos r = R * Real.cos (v t r) ∧ Real.sin r = R * Real.sin (v t r) := by
  set w : ℂ := ⟨t * Real.cos r, Real.sin r⟩ with hw
  refine ⟨‖w‖, norm_pos_iff.2 fun h => ?_, (Complex.norm_mul_cos_arg w).symm, (Complex.norm_mul_sin_arg w).symm⟩
  have h1 : t * Real.cos r = 0 := congrArg Complex.re h
  have h2 : Real.sin r = 0 := congrArg Complex.im h
  have h3 := (mul_eq_zero.1 h1).resolve_left ht
  have := Real.sin_sq_add_cos_sq r
  rw [h2, h3] at this; norm_num at this

/-- The score of a mate at the relative angle `ρ` (any real number). -/
noncomputable def mate (t ψ ρ : ℝ) : ℝ := √(1 - t ^ 2) * |Real.cos ρ| + ε * Real.cos (ψ + 6 * v t ρ)

lemma mate_pi {t : ℝ} (ht : t ≠ 0) (ψ ρ : ℝ) : mate t ψ (ρ + Real.pi) = mate t ψ ρ := by
  obtain ⟨R, hR, e1, e2⟩ := v_polar (r := ρ) ht
  obtain ⟨R', hR', e1', e2'⟩ := v_polar (r := ρ + Real.pi) ht
  rw [Real.cos_add_pi] at e1'
  rw [Real.sin_add_pi] at e2'
  unfold mate
  rw [Real.cos_add_pi, abs_neg, pol (A := R') (B := -R) (β := v t ρ) hR'.ne' (neg_ne_zero.2 hR.ne') (by linarith) (by linarith)]

/-- **The test (2) is the comparison with both mates**, whatever multiple of `π/2` is taken off. -/
lemma test_iff {t : ℝ} (ht : 0 < t) (ψ ρ : ℝ) : Test t ψ (red ρ) ↔
    mate t ψ ρ < t + ε * Real.cos ψ ∧ mate t ψ (ρ - Real.pi / 2) < t + ε * Real.cos ψ := by
  have hπ := Real.pi_pos
  set P : ℝ → Prop := fun ρ => mate t ψ ρ < t + ε * Real.cos ψ ∧ mate t ψ (ρ - Real.pi / 2) < t + ε * Real.cos ψ with hP
  have per : Function.Periodic P (Real.pi / 2) := fun ρ => by
    simp only [hP]
    rw [add_sub_cancel_right, ← mate_pi ht.ne' ψ (ρ - Real.pi / 2), show ρ - Real.pi / 2 + Real.pi = ρ + Real.pi / 2 by ring]
    exact propext and_comm
  have e : P (red ρ) = P ρ := by
    unfold red
    rw [← self_sub_toIcoDiv_zsmul]; exact per.sub_zsmul_eq _
  change _ ↔ P ρ
  rw [← e]
  have m := toIcoMod_mem_Ico (half_pos hπ) 0 ρ
  rw [zero_add] at m
  change red ρ ∈ _ at m
  set r := red ρ
  have c0 : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith [m.1], m.2.le⟩
  have s0 : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi m.1 (by linarith [m.2])
  simp only [hP, Test, mate]
  rw [abs_of_nonneg c0, Real.cos_sub_pi_div_two, abs_of_nonneg s0]
  obtain ⟨R, hR, e1, e2⟩ := v_polar (r := Real.pi / 2 - r) ht.ne'
  obtain ⟨R', hR', e1', e2'⟩ := v_polar (r := r - Real.pi / 2) ht.ne'
  rw [Real.cos_pi_div_two_sub] at e1
  rw [Real.sin_pi_div_two_sub] at e2
  rw [Real.cos_sub_pi_div_two] at e1'
  rw [Real.sin_sub_pi_div_two] at e2'
  rw [show ψ - 6 * v t (Real.pi / 2 - r) = ψ + 6 * -v t (Real.pi / 2 - r) by ring,
    pol (α := v t (r - Real.pi / 2)) (β := -v t (Real.pi / 2 - r)) hR'.ne' hR.ne' (by rw [Real.cos_neg]; linarith) (by rw [Real.sin_neg]; linarith)]

/-! ### The scores at the pole `(t, L cos s, L sin s)` -/

/-- The mate of `x` at the angle `a`. -/
noncomputable def mx (y z : E) (a : ℝ) : E := Real.cos a • y + Real.sin a • z

section Point
variable {x y z : E} {t s : ℝ}

/-- The second axis at the pole `pnt x y z t s`: towards `x`. -/
noncomputable def ax2 (x y z : E) (t s : ℝ) : E := √(1 - t ^ 2) • x + (-(t * Real.cos s)) • y + (-(t * Real.sin s)) • z
/-- The third axis. -/
noncomputable def ax3 (y z : E) (s : ℝ) : E := Real.sin s • y + (-Real.cos s) • z

lemma inner_three (h : Frame x y z) (a b c a' b' c' : ℝ) :
    ⟪a • x + b • y + c • z, a' • x + b' • y + c' • z⟫_ℝ = a * a' + b * b' + c * c' := by
  have aa := Polygon.inner_self_one h.na
  have bb := Polygon.inner_self_one h.nb
  have cc := Polygon.inner_self_one h.nc
  have ba := (real_inner_comm x y).trans h.ab
  have ca := (real_inner_comm x z).trans h.ac
  have cb := (real_inner_comm y z).trans h.bc
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, aa, bb, cc, ba, ca, cb, h.ab, h.ac, h.bc]
  ring

lemma ax3_eq (x : E) : ax3 y z s = (0:ℝ) • x + Real.sin s • y + (-Real.cos s) • z := by unfold ax3; simp
lemma mx_eq (x : E) (a : ℝ) : mx y z a = (0:ℝ) • x + Real.cos a • y + Real.sin a • z := by unfold mx; simp
lemma my_eq (y : E) (b : ℝ) : mx x z b = Real.cos b • x + (0:ℝ) • y + Real.sin b • z := by unfold mx; simp
lemma x_eq (x y z : E) : x = (1:ℝ) • x + (0:ℝ) • y + (0:ℝ) • z := by simp
lemma y_eq (x y z : E) : y = (0:ℝ) • x + (1:ℝ) • y + (0:ℝ) • z := by simp

lemma root (ht : t ∈ Ioo (0:ℝ) 1) : 0 < √(1 - t ^ 2) ∧ √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := by
  have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  exact ⟨Real.sqrt_pos.2 this, Real.sq_sqrt this.le⟩

lemma frame_at (h : Frame x y z) (ht : t ∈ Ioo (0:ℝ) 1) (s : ℝ) : Frame (pnt x y z t s) (ax2 x y z t s) (ax3 y z s) := by
  obtain ⟨-, L2⟩ := root ht
  have cs := Real.sin_sq_add_cos_sq s
  refine ⟨Polygon.norm_one ?_, Polygon.norm_one ?_, Polygon.norm_one ?_, ?_, ?_, ?_⟩ <;>
    simp only [ax3_eq x, pnt, ax2] <;> rw [inner_three h]
  · linear_combination L2 + √(1 - t ^ 2) ^ 2 * cs
  · linear_combination L2 + t ^ 2 * cs
  · linear_combination cs
  · linear_combination -(t * √(1 - t ^ 2)) * cs
  · ring
  · ring

variable {q : E} {k θ : ℝ}

/-- `x` itself. -/
lemma score_x (h : Frame x y z) (ht : t ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (qb : ⟪q, ax2 x y z t s⟫_ℝ = k * Real.cos θ)
    (qc : ⟪q, ax3 y z s⟫_ℝ = k * Real.sin θ) : score (pnt x y z t s) q x = t + ε * Real.cos (-(6 * θ)) := by
  obtain ⟨L0, L2⟩ := root ht
  rw [score_planar (frame_at h ht s) h.na (R := √(1 - t ^ 2)) (δ := 0) L0 hk ?_ ?_ qb qc]
  · congr 2
    · rw [(pnt_inner h t s).1, abs_of_pos ht.1]
    · congr 1; ring
  · nth_rw 1 [x_eq x y z]; unfold ax2; rw [inner_three h, Real.cos_zero]; ring
  · nth_rw 1 [x_eq x y z]; rw [ax3_eq x, inner_three h, Real.sin_zero]; ring

/-- The mates of `x`. -/
lemma score_mx (h : Frame x y z) (ht : t ∈ Ioo (0:ℝ) 1) (hk : 0 < k) (qb : ⟪q, ax2 x y z t s⟫_ℝ = k * Real.cos θ)
    (qc : ⟪q, ax3 y z s⟫_ℝ = k * Real.sin θ) (a : ℝ) :
    score (pnt x y z t s) q (mx y z a) = mate t (-(6 * θ)) (a - s) := by
  obtain ⟨L0, L2⟩ := root ht
  obtain ⟨R, hR, e1, e2⟩ := v_polar (r := a - s) ht.1.ne'
  have ca := Real.sin_sq_add_cos_sq a
  rw [score_planar (frame_at h ht s) ?_ (R := R) (δ := v t (a - s) + Real.pi) hR hk ?_ ?_ qb qc, mate]
  · congr 2
    · unfold pnt; rw [mx_eq x, inner_three h, ← abs_of_pos L0, ← abs_mul, abs_of_pos L0]; congr 1
      rw [Real.cos_sub]; ring
    · rw [show 6 * (v t (a - s) + Real.pi - θ) = -(6 * θ) + 6 * v t (a - s) + (3:ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi]
  · refine Polygon.norm_one ?_; rw [mx_eq x, inner_three h]; linear_combination ca
  · rw [mx_eq x, Real.cos_add_pi]; unfold ax2; rw [inner_three h]
    rw [Real.cos_sub] at e1; linear_combination -e1
  · rw [mx_eq x, ax3_eq x, inner_three h, Real.sin_add_pi]
    rw [Real.sin_sub] at e2; linear_combination -e2

/-- The height of the pole over `y`, and the polar form of the other two coordinates. -/
lemma height_y (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)) :
    √(1 - t ^ 2) * Real.cos s ∈ Ioo (0:ℝ) 1 ∧
    t = √(1 - (√(1 - t ^ 2) * Real.cos s) ^ 2) * Real.cos (Complex.arg ⟨t, √(1 - t ^ 2) * Real.sin s⟩) ∧
    √(1 - t ^ 2) * Real.sin s = √(1 - (√(1 - t ^ 2) * Real.cos s) ^ 2) * Real.sin (Complex.arg ⟨t, √(1 - t ^ 2) * Real.sin s⟩) := by
  obtain ⟨L0, L2⟩ := root ht
  have c0 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  have cs := Real.sin_sq_add_cos_sq s
  set w : ℂ := ⟨t, √(1 - t ^ 2) * Real.sin s⟩ with hw
  have n : ‖w‖ = √(1 - (√(1 - t ^ 2) * Real.cos s) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg w), Complex.sq_norm, Complex.normSq_apply]
    congr 1; simp only [hw]; linear_combination √(1 - t ^ 2) ^ 2 * cs + L2
  refine ⟨⟨mul_pos L0 c0, ?_⟩, ?_, ?_⟩
  · have : (√(1 - t ^ 2) * Real.cos s) ^ 2 < 1 := by
      have : (√(1 - t ^ 2) * Real.cos s) ^ 2 ≤ √(1 - t ^ 2) ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
      nlinarith [ht.1]
    exact (sq_lt_one_iff₀ (mul_pos L0 c0).le).1 this
  · rw [← n]; exact (Complex.norm_mul_cos_arg w).symm
  · rw [← n]; exact (Complex.norm_mul_sin_arg w).symm

/-- `y`, with the shared spin `ψ' = 6 v(t,s) - ψ`. -/
lemma score_y (h : Frame x y z) (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)) (hk : 0 < k)
    (qb : ⟪q, ax2 x y z t s⟫_ℝ = k * Real.cos θ) (qc : ⟪q, ax3 y z s⟫_ℝ = k * Real.sin θ) :
    score (pnt x y z t s) q y = √(1 - t ^ 2) * Real.cos s + ε * Real.cos (6 * v t s - -(6 * θ)) := by
  obtain ⟨R, hR, e1, e2⟩ := v_polar (r := s) ht.1.ne'
  rw [score_planar (frame_at h ht s) h.nb (R := R) (δ := Real.pi - v t s) hR hk ?_ ?_ qb qc]
  · congr 2
    · rw [(pnt_inner h t s).2.1, abs_of_pos (height_y ht hs).1.1]
    · rw [show 6 * (Real.pi - v t s - θ) = -(6 * v t s - -(6 * θ)) + (3:ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
  · nth_rw 1 [y_eq x y z]; unfold ax2; rw [inner_three h, Real.cos_pi_sub]; linear_combination -e1
  · nth_rw 1 [y_eq x y z]; rw [ax3_eq x, inner_three h, Real.sin_pi_sub]; linear_combination e2

/-- The mates of `y`. -/
lemma score_my (h : Frame x y z) (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)) (hk : 0 < k)
    (qb : ⟪q, ax2 x y z t s⟫_ℝ = k * Real.cos θ) (qc : ⟪q, ax3 y z s⟫_ℝ = k * Real.sin θ) (b : ℝ) :
    score (pnt x y z t s) q (mx x z b) =
      mate (√(1 - t ^ 2) * Real.cos s) (6 * v t s - -(6 * θ)) (b - Complex.arg ⟨t, √(1 - t ^ 2) * Real.sin s⟩) := by
  obtain ⟨L0, L2⟩ := root ht
  obtain ⟨Y1, tp, zp⟩ := height_y ht hs
  have c0 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  obtain ⟨M0, M2⟩ := root Y1
  set L := √(1 - t ^ 2) with hL
  set Y := L * Real.cos s with hY
  set M := √(1 - Y ^ 2) with hM
  set η := Complex.arg ⟨t, L * Real.sin s⟩ with hη
  set σ := b - η with hσ
  obtain ⟨R, hR, e1, e2⟩ := v_polar (r := s) ht.1.ne'
  obtain ⟨R', hR', e1', e2'⟩ := v_polar (r := σ) Y1.1.ne'
  have cb := Real.sin_sq_add_cos_sq b
  have cs := Real.sin_sq_add_cos_sq s
  have hc : M * Real.cos σ = t * Real.cos b + L * Real.sin s * Real.sin b := by
    rw [hσ, Real.cos_sub]; linear_combination -Real.cos b * tp - Real.sin b * zp
  have hsn : M * Real.sin σ = t * Real.sin b - L * Real.sin s * Real.cos b := by
    rw [hσ, Real.sin_sub]; linear_combination -Real.sin b * tp + Real.cos b * zp
  have a1 : (t * Real.cos s) ^ 2 + Real.sin s ^ 2 = R ^ 2 := by
    linear_combination (t * Real.cos s + R * Real.cos (v t s)) * e1 + (Real.sin s + R * Real.sin (v t s)) * e2 +
      R ^ 2 * Real.sin_sq_add_cos_sq (v t s)
  -- the part of the mate orthogonal to the pole
  set w : ℂ := ⟨L * Real.cos b - t * Real.sin s * Real.sin b, -(Real.cos s * Real.sin b)⟩ with hw
  have w0 : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => by
    have h1 : L * Real.cos b - t * Real.sin s * Real.sin b = 0 := congrArg Complex.re h0
    have h2 : -(Real.cos s * Real.sin b) = 0 := congrArg Complex.im h0
    have h3 : Real.sin b = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left c0.ne'
    rw [h3, mul_zero, sub_zero] at h1
    have h4 := (mul_eq_zero.1 h1).resolve_left L0.ne'
    rw [h3, h4] at cb; norm_num at cb
  have wc : ‖w‖ * Real.cos (Complex.arg w) = L * Real.cos b - t * Real.sin s * Real.sin b := Complex.norm_mul_cos_arg w
  have ws : ‖w‖ * Real.sin (Complex.arg w) = -(Real.cos s * Real.sin b) := Complex.norm_mul_sin_arg w
  set δ := Complex.arg w
  rw [score_planar (frame_at h ht s) ?_ (R := ‖w‖) (δ := δ) w0 hk ?_ ?_ qb qc, mate]
  · congr 2
    · unfold pnt; rw [my_eq y, inner_three h, ← hL, ← hM, show t * Real.cos b + L * Real.cos s * 0 + L * Real.sin s * Real.sin b =
        M * Real.cos σ by rw [hc]; ring, abs_mul, abs_of_pos M0]
    · rw [show 6 * (δ - θ) = -(6 * θ) + 6 * δ by ring,
        pol (A := R * ‖w‖) (B := M * R') (β := -(v t s + v Y σ)) (mul_pos hR w0).ne' (mul_pos M0 hR').ne' ?_ ?_,
        ← Real.cos_neg]
      · congr 1; ring
      · rw [Real.cos_neg, Real.cos_add]
        refine mul_left_cancel₀ hR.ne' ?_
        have : R * (M * R' * (Real.cos (v t s) * Real.cos (v Y σ) - Real.sin (v t s) * Real.sin (v Y σ))) =
            (t * Real.cos s) * (Y * (M * Real.cos σ)) - Real.sin s * (M * Real.sin σ) := by
          rw [e1, e2, show Y * (M * Real.cos σ) = M * (Y * Real.cos σ) by ring, e1', e2']; ring
        rw [this, hc, hsn, show R * (R * ‖w‖ * Real.cos δ) = R ^ 2 * (‖w‖ * Real.cos δ) by ring, wc, ← a1, hY]
        linear_combination -t * Real.sin s * Real.sin b * Real.cos s ^ 2 * L2 - t * Real.sin s * Real.sin b * cs
      · rw [Real.sin_neg, Real.sin_add]
        refine mul_left_cancel₀ hR.ne' ?_
        have : R * (M * R' * -(Real.sin (v t s) * Real.cos (v Y σ) + Real.cos (v t s) * Real.sin (v Y σ))) =
            -(Real.sin s * (Y * (M * Real.cos σ)) + (t * Real.cos s) * (M * Real.sin σ)) := by
          rw [e1, e2, show Y * (M * Real.cos σ) = M * (Y * Real.cos σ) by ring, e1', e2']; ring
        rw [this, hc, hsn, show R * (R * ‖w‖ * Real.sin δ) = R ^ 2 * (‖w‖ * Real.sin δ) by ring, ws, ← a1, hY]
        linear_combination Real.cos s * Real.sin b * Real.sin s ^ 2 * L2 - Real.cos s * Real.sin b * t ^ 2 * cs
  · refine Polygon.norm_one ?_; rw [my_eq y, inner_three h]; linear_combination cb
  · rw [my_eq y, wc]; unfold ax2; rw [inner_three h, ← hL]; ring
  · rw [my_eq y, ax3_eq x, inner_three h, ws]; ring

/-- **Section 1 of the text at one frame**: for `t` in `(0,1)`, `s` in `(0, π/2)`, both `x` and `y` win if and only if both tests are
passed, with `ψ = -6θ`. -/
theorem tests_iff (h : Frame x y z) (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)) (hk : 0 < k)
    (qb : ⟪q, ax2 x y z t s⟫_ℝ = k * Real.cos θ) (qc : ⟪q, ax3 y z s⟫_ℝ = k * Real.sin θ) (a b : ℝ) :
    (pnt x y z t s, q) ∈ BothWin x (mx y z a) (mx y z (a - Real.pi / 2)) y (mx x z b) (mx x z (b - Real.pi / 2)) ↔
      Tests a b t s (-(6 * θ)) := by
  unfold Tests
  rw [test_iff ht.1, test_iff (height_y ht hs).1.1]
  show ((_ < _ ∧ _ < _) ∧ (_ < _ ∧ _ < _)) ↔ _
  simp only [score_x h ht hk qb qc, score_mx h ht hk qb qc, score_y h ht hs hk qb qc, score_my h ht hs hk qb qc, sub_right_comm _ (Real.pi / 2)]

end Point

end ThirtyFiveContacts
