import LowOverlap.Taylor
import Mates.Main

/-!
# The gap function between two polynomials, and the inequalities for one angle

All inequalities about angles that the prices of the text need are reduced to polynomials in one variable and checked by `pos`.
-/

open Real
open Mates (f)
open MarkedComparisons (pen)
open TurnsHarmonic (F2 jc)

namespace LowOverlap

theorem chk_u : pos (chk [3.14159265] c12 (der Fu) 1) 0 (1 / 20) 32 = true := by decide +kernel
theorem chk_l : pos (chk [3.14159266] c10 (der Fl) (-1)) 0 (1 / 20) 32 = true := by decide +kernel
theorem chk_1 : pos (add [1] (smul (-1) (mul (smul 3.1416 (der Fu)) (smul 3.1416 (der Fu))))) 0 (1 / 20) 32 = true := by decide +kernel
theorem chk_4 : pos (add [1] (smul (-1) (mul (smul 3.1416 (der Fl)) (smul 3.1416 (der Fl))))) 0 (1 / 20) 32 = true := by decide +kernel
theorem chk_2 : pos (der Fl) 0 (1 / 20) 32 = true := by decide +kernel
theorem chk_3 : pos (der Fu) 0 (1 / 20) 32 = true := by decide +kernel

variable {t : ℝ}

/-- Slightly more than `π / 2`, and `π / 2`, `π / 4` between decimals. -/
lemma pi_lo : (3.14159265 : ℝ) < π := by linarith [pi_gt_d20]
lemma pi_hi : π < (3.14159266 : ℝ) := by linarith [pi_lt_d20]

lemma sin_atan_nonneg (h0 : 0 ≤ t) (h1 : t ≤ 1.6) : 0 ≤ sin (arctan (cos (t / 2))) := by
  have c : 0 ≤ cos (t / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  exact sin_nonneg_of_nonneg_of_le_pi (arctan_nonneg.2 c) (by linarith [arctan_lt_pi_div_two (cos (t / 2)), pi_pos])

lemma F'_le (h0 : 0 ≤ t) (h1 : t ≤ 1.6) : sin (arctan (cos (t / 2))) / π ≤ ev (der Fu) t := by
  have a := pos_sound chk_u (x := t) (by simpa using h0) (by push_cast; linarith)
  have b := pos_sound chk_1 (x := t) (by simpa using h0) (by push_cast; linarith)
  have d := pos_sound chk_3 (x := t) (by simpa using h0) (by push_cast; linarith)
  have c := cos_le_c12 h0
  have e := sin_atan_sq t
  have c1 := neg_one_le_cos t
  simp only [chk, ev_smul, ev_add, ev_mul, List.sum_cons, List.sum_nil] at a b
  simp only [ev] at a b
  push_cast at a b
  set q := ev (der Fu) t
  set s := sin (arctan (cos (t / 2)))
  have s0 : 0 ≤ s := sin_atan_nonneg h0 h1
  rw [div_le_iff₀ pi_pos]
  have W0 : 0 ≤ 3.14159265 * q := by positivity
  have W1 : (3.14159265 * q) ^ 2 ≤ 1 := by nlinarith [mul_nonneg d d]
  have k : s ^ 2 * (3 + cos t) ≤ (3.14159265 * q) ^ 2 * (3 + cos t) := by
    rw [e]; nlinarith [mul_nonneg (sub_nonneg.2 W1) (sub_nonneg.2 c)]
  have k2 := le_of_mul_le_mul_right k (by linarith)
  have := abs_le_of_sq_le_sq k2 W0
  rw [abs_of_nonneg s0] at this
  nlinarith [pi_lo]

lemma le_F' (h0 : 0 ≤ t) (h1 : t ≤ 1.6) : ev (der Fl) t ≤ sin (arctan (cos (t / 2))) / π := by
  have a := pos_sound chk_l (x := t) (by simpa using h0) (by push_cast; linarith)
  have d := pos_sound chk_2 (x := t) (by simpa using h0) (by push_cast; linarith)
  have b := pos_sound chk_4 (x := t) (by simpa using h0) (by push_cast; linarith)
  have c := c10_le_cos h0
  have e := sin_atan_sq t
  have c1 := neg_one_le_cos t
  simp only [chk, ev_smul, ev_add, ev_mul, List.sum_cons, List.sum_nil] at a b
  simp only [ev] at a b
  push_cast at a b
  set q := ev (der Fl) t
  set s := sin (arctan (cos (t / 2)))
  have s0 : 0 ≤ s := sin_atan_nonneg h0 h1
  rw [le_div_iff₀ pi_pos]
  have W0 : 0 ≤ 3.14159266 * q := by positivity
  have k : (3.14159266 * q) ^ 2 * (3 + cos t) ≤ s ^ 2 * (3 + cos t) := by
    rw [e]
    have W1 : (3.14159266 * q) ^ 2 ≤ 1 := by nlinarith [mul_nonneg d d]
    nlinarith [mul_nonneg (sub_nonneg.2 W1) (sub_nonneg.2 c)]
  have k2 := le_of_mul_le_mul_right k (by linarith)
  have := abs_le_of_sq_le_sq k2 s0
  rw [abs_of_nonneg W0] at this
  nlinarith [pi_hi]

lemma mono_of {g g' : ℝ → ℝ} {c : ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) (h : ∀ x, 0 ≤ x → x ≤ c → 0 ≤ g' x) : MonotoneOn g (Set.Icc 0 c) :=
  monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
      rw [(hd y).deriv]; rw [interior_Icc] at hy; exact h y hy.1.le hy.2.le

lemma F_zero : F 0 = 0 := by unfold F f; simp

theorem F_le (h0 : 0 ≤ t) (h1 : t ≤ 1.6) : F t ≤ ev Fu t := by
  have m := mono_of (g := fun t => ev Fu t - F t) (c := 1.6) (fun x => (ev_deriv Fu x).sub (F_deriv x)) fun x h h' => sub_nonneg.2 (F'_le h h')
  have := m (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) (Set.mem_Icc.2 ⟨h0, h1⟩) h0
  simp only [F_zero] at this
  norm_num [ev, Fu] at this ⊢; linarith

theorem le_F (h0 : 0 ≤ t) (h1 : t ≤ 1.6) : ev Fl t ≤ F t := by
  have m := mono_of (g := fun t => F t - ev Fl t) (c := 1.6) (fun x => (F_deriv x).sub (ev_deriv Fl x)) fun x h h' => sub_nonneg.2 (le_F' h h')
  have := m (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) (Set.mem_Icc.2 ⟨h0, h1⟩) h0
  simp only [F_zero] at this
  norm_num [ev, Fl] at this ⊢; linarith

theorem F_mono {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ 1.6) : F s ≤ F t :=
  mono_of (c := 1.6) F_deriv (fun _ h h' => div_nonneg (sin_atan_nonneg h h') pi_pos.le) ⟨h0, h.trans h1⟩ ⟨h0.trans h, h1⟩ h

/-- `F` is concave: a gap that grows by `u` gains less when it is larger. -/
theorem F_concave {s u : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (hu : 0 ≤ u) (h1 : t + u ≤ π) : F (t + u) - F t ≤ F (s + u) - F s := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases hu.eq_or_lt with rfl | hu'
  · simp
  have c := Mates.f_convex
  have m : ∀ z, 0 ≤ z → z ≤ π → z ∈ Set.Icc 0 π := fun z a b => ⟨a, b⟩
  have L : 0 < t + u - s := by linarith
  have k1 := c.2 (m s h0 (by linarith)) (m (t + u) (by linarith) h1) (show 0 ≤ (t - s) / (t + u - s) from div_nonneg (by linarith) L.le) (show 0 ≤ u / (t + u - s) from div_nonneg hu L.le)
    (by field_simp; ring)
  have k2 := c.2 (m s h0 (by linarith)) (m (t + u) (by linarith) h1) (show 0 ≤ u / (t + u - s) from div_nonneg hu L.le) (show 0 ≤ (t - s) / (t + u - s) from div_nonneg (by linarith) L.le)
    (by field_simp; ring)
  have e1 : (t - s) / (t + u - s) * s + u / (t + u - s) * (t + u) = s + u := by field_simp; ring
  have e2 : u / (t + u - s) * s + (t - s) / (t + u - s) * (t + u) = t := by field_simp; ring
  simp only [smul_eq_mul] at k1 k2
  rw [e1] at k1; rw [e2] at k2
  have k3 : (t - s) / (t + u - s) * f s + u / (t + u - s) * f (t + u) + (u / (t + u - s) * f s + (t - s) / (t + u - s) * f (t + u)) = f s + f (t + u) := by
    field_simp; ring
  unfold F
  have : (t + u) / π - t / π = (s + u) / π - s / π := by ring
  linarith

lemma F_half : F (π / 2) = 1 / 3 := by
  have h := Mates.s_zero
  have := pi_pos
  unfold Mates.s at h
  norm_num at h
  unfold F; rw [h]; field_simp; norm_num

/-! ### One blocker -/

/-- Penalty and harmonic term of a blocker at the azimuth `θ` from a mate. -/
noncomputable def cc (θ : ℝ) : ℝ := 18000 * pen θ + 3000 * jc (F2 θ)

/-- `cos² 2β`, `3000 j`, `18000 (1 - √2 tan β)`, from above. -/
def Xq : List ℚ := smul (1 / 2) (add [1] (comp c8 [0, 4]))
def jl : List ℚ := [-77 * 3000 / 64, 210 * 3000 / 64, 35 * 3000 / 64]
def Jq : List ℚ := comp jl Xq
def Dq : List ℚ := add [18000] (smul (-18000 * 1.41421356) t5)

lemma jc_mono {X Y : ℝ} (h0 : 0 ≤ X) (h : X ≤ Y) : 3000 * jc X ≤ ev jl Y := by
  norm_num [jc, ev, jl]; nlinarith

lemma F2_eq (θ : ℝ) : F2 θ = (1 + cos (4 * θ)) / 2 := by
  unfold F2; rw [cos_sq, show 2 * (2 * θ) = 4 * θ by ring]; ring

lemma sqrt_two_lo : (1.41421356 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)

lemma pen_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ π / 4) : 18000 * pen β ≤ max 0 (ev Dq β) := by
  rw [MarkedComparisons.pen_eq (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0, mul_max_of_nonneg _ _ (by norm_num), mul_zero]
  refine max_le_max le_rfl ?_
  have t := t5_le_tan h0 (by linarith [pi_lt_four])
  have T0 : 0 ≤ ev t5 β := by norm_num [ev, t5]; positivity
  have := mul_le_mul sqrt_two_lo t T0 (sqrt_nonneg 2)
  unfold Dq; rw [ev_add, ev_smul]; simp only [ev]; push_cast; linarith

lemma pen_nonneg (θ : ℝ) : 0 ≤ pen θ := MarkedComparisons.pn_nonneg _

theorem cc_le {β B : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ π / 4) (b1 : ev Jq β ≤ B) (b2 : ev (add Jq Dq) β ≤ B) : cc β ≤ B := by
  have p := pen_le h0 h1
  have c := cos_le_c8 (x := 4 * β) (by linarith)
  have j := jc_mono (X := F2 β) (Y := ev Xq β) (sq_nonneg _) (by
    rw [F2_eq]; unfold Xq; rw [ev_smul, ev_add, ev_comp]
    have : ev [0, 4] β = 4 * β := by simp [ev]; ring
    rw [this]; simp only [ev]; push_cast; linarith)
  rw [← ev_comp] at j
  rw [ev_add] at b2
  unfold cc
  rcases max_cases 0 (ev Dq β) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at p <;> unfold Jq at b1 b2 <;> linarith

lemma cc_turn (θ : ℝ) : cc (θ + π / 2) = cc θ := by
  have : cos (2 * (θ + π / 2)) = -cos (2 * θ) := by rw [show 2 * (θ + π / 2) = 2 * θ + π by ring, cos_add_pi]
  unfold cc pen F2; rw [this, abs_neg, neg_sq]
lemma cc_neg (θ : ℝ) : cc (-θ) = cc θ := by
  unfold cc pen F2; rw [show 2 * -θ = -(2 * θ) by ring, cos_neg]
lemma cc_flip (θ : ℝ) : cc (π / 2 - θ) = cc θ := by rw [show π / 2 - θ = -θ + π / 2 by ring, cc_turn, cc_neg]
lemma cc_le_max (θ : ℝ) : cc θ ≤ 25875 := by
  have h1 : pen θ ≤ 1 := by
    unfold pen MarkedComparisons.pn; exact max_le zero_le_one (by linarith [sqrt_nonneg (2 * (1 - |cos (2 * θ)|) / (1 + |cos (2 * θ)|))])
  have h2 := jc_mono (X := F2 θ) (Y := 1) (sq_nonneg _) (cos_sq_le_one _)
  norm_num [ev, jl] at h2
  unfold cc; linarith

/-! ### The inequalities for one angle -/

/-- `10⁷ F`. -/
def F7 : List ℚ := smul 10000000 Fu

/-- `c - p`. -/
def below (c : List ℚ) (p : List ℚ) : List ℚ := add c (smul (-1) p)

end LowOverlap
