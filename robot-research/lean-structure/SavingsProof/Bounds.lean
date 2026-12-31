import SavingsProof.Angle
import SavingsProof.Data

/-!
# The bounds of `LL`, `CC`, `JJ` by polynomials in `T = tan (η/2)`

`ll_poly`, `cc_poly`, `near_poly`, `far_poly`.  Each compares derivatives: that of the integral is an algebraic function of `T`, and a polynomial inequality of `Data.lean` remains.
-/

open MeasureTheory Set Real

namespace SavingsProof

open TwoAverages SharedWinner WeightedWinners BlockedCandidates

/-! ### The parameter -/

/-- The right end `tan (π/8)`. -/
noncomputable def TT : ℝ := √2 - 1

lemma TT_lt : TT * (256 : ℕ) < (107 : ℕ) ∧ TT * (4096 : ℕ) < (1697 : ℕ) := by
  have : √2 < 1.414215 := by rw [sqrt_lt' (by norm_num)]; norm_num
  unfold TT; constructor <;> norm_num <;> linarith

lemma at_TT : arctan TT = π / 8 := by
  have a := root2; have b := root2_gt
  have t : √2 < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have h := tan_two_atan (x := TT) (by unfold TT; linarith) (by unfold TT; linarith)
  have e : 2 * TT / (1 - TT ^ 2) = 1 := by
    have : 1 - TT ^ 2 = 2 * TT := by unfold TT; linear_combination -a
    rw [this, div_self (by unfold TT; linarith)]
  rw [e, arctan_one] at h; linarith

lemma at_le {T : ℝ} (h : T ∈ Icc 0 TT) : 0 ≤ arctan T ∧ arctan T ≤ π / 8 :=
  ⟨arctan_nonneg.2 h.1, by rw [← at_TT]; exact arctan_strictMono.monotone h.2⟩

lemma at_d (T : ℝ) : HasDerivAt arctan (1 / (1 + T ^ 2)) T := hasDerivAt_arctan T

lemma cos2 (T : ℝ) : cos (2 * arctan T) = (1 - T ^ 2) / (1 + T ^ 2) := by
  have p : 0 < 1 + T ^ 2 := by positivity
  rw [cos_two_mul, cos_arctan, div_pow, sq_sqrt p.le]; field_simp; ring

lemma sin2 (T : ℝ) : sin (2 * arctan T) = 2 * T / (1 + T ^ 2) := sin_two_atan

lemma good {l : List ℤ} (h : Good l) {T : ℝ} (hT : T ∈ Icc 0 TT) : 0 ≤ pe l T :=
  tay_all (by norm_num) h hT.1 (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hT.2 (by positivity)) TT_lt.1)

/-! ### `LL` and `CC` -/

lemma root_diff {p q m : ℝ} (q0 : 0 ≤ q) (h : q ≤ p) (m0 : 0 < m) : 2 * m * (p - q) ≤ (√p - √q) * (2 * (p + q) + m ^ 2) := by
  have a := sq_sqrt (q0.trans h); have b := sq_sqrt q0
  have d : 0 ≤ √p - √q := sub_nonneg.2 (sqrt_le_sqrt h)
  have e : p - q = (√p - √q) * (√p + √q) := by linear_combination -a + b
  rw [e, show 2 * m * ((√p - √q) * (√p + √q)) = (√p - √q) * (2 * m * (√p + √q)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ d
  nlinarith [sq_nonneg (√p + √q - m), sq_nonneg (√p - √q)]

/-- `√2/2` and the lower value used. -/
lemma rho : (0.707106 : ℝ) ≤ √2 / 2 ∧ (√2 / 2) ^ 2 = 1 / 2 := by
  constructor
  · have : (1.414212 : ℝ) ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  · rw [div_pow, root2]; norm_num

lemma ten_pi : (6366197 : ℝ) / 2 ≤ 10 ^ 7 / π ∧ 2 * 10 ^ 7 / π ≤ 6366198 := by
  have a := pi_gt_d20; have b := pi_lt_d20; have p := pi_pos
  constructor
  · rw [div_le_div_iff₀ two_pos p]; norm_num at *; linarith
  · rw [div_le_iff₀ p]; norm_num at *; linarith

/-- The two squares of cosines. -/
lemma cos_pair {T : ℝ} : let c := (1 - T ^ 2) / (1 + T ^ 2); let s := 2 * T / (1 + T ^ 2)
    cos (π / 8 - arctan T) ^ 2 = (1 + √2 / 2 * (c + s)) / 2 ∧ cos (π / 8 + arctan T) ^ 2 = (1 + √2 / 2 * (c - s)) / 2 := by
  intro c s
  have e : ∀ x, cos x ^ 2 = (1 + cos (2 * x)) / 2 := fun x => by rw [cos_two_mul]; ring
  constructor
  · rw [e, show 2 * (π / 8 - arctan T) = π / 4 - 2 * arctan T by ring, cos_sub, cos2, sin2, cos_pi_div_four, sin_pi_div_four]; ring
  · rw [e, show 2 * (π / 8 + arctan T) = π / 4 + 2 * arctan T by ring, cos_add, cos2, sin2, cos_pi_div_four, sin_pi_div_four]; ring

/-- The last step for both functions: `k` is the constant in front. -/
lemma slope {k m T Z0 Z1 R D : ℝ} (k0 : 0 < k) (m0 : 0 < m) (hT : 0 ≤ T) (Z0p : 0 < Z0) (Z1p : 0 ≤ Z1)
    (hd : 2 * m * (√2 / 2 * (2 * T / (1 + T ^ 2))) ≤ R * (Z0 + Z1 * (√2 / 2)))
    (h : D * ((1 + T ^ 2) ^ 2 * (Z0 + Z1 * 0.707106)) ≤ 6366197 * k * 4 * m * 0.707106 * T) :
    D ≤ 10 ^ 7 / π * k * (2 / (1 + T ^ 2) * R) := by
  obtain ⟨r, -⟩ := rho
  have e : 0 < 1 + T ^ 2 := by positivity
  set ρ := √2 / 2
  have r0 : 0 < ρ := by linarith
  have W0 : 0 < Z0 + Z1 * 0.707106 := by positivity
  have W : 0 < Z0 + Z1 * ρ := by positivity
  have h1 : D ≤ 6366197 * k * 4 * m * 0.707106 * T / ((1 + T ^ 2) ^ 2 * (Z0 + Z1 * 0.707106)) := by rwa [le_div_iff₀ (by positivity)]
  have h2 : 0.707106 / (Z0 + Z1 * 0.707106) ≤ ρ / (Z0 + Z1 * ρ) := by
    rw [div_le_div_iff₀ W0 W]; nlinarith [mul_le_mul_of_nonneg_right r Z0p.le]
  have h3 : 2 * m * (ρ * (2 * T / (1 + T ^ 2))) / (Z0 + Z1 * ρ) ≤ R := by rwa [div_le_iff₀ W]
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / (1 + T ^ 2) by positivity)
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 6366197 / 2 * k by positivity)
  have R0 : 0 ≤ R := le_trans (by positivity) h3
  have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ten_pi.1 k0.le) (show 0 ≤ 2 / (1 + T ^ 2) * R by positivity)
  refine h1.trans (le_trans ?_ (h5.trans h6))
  calc _ = 6366197 * k * 4 * m * T / (1 + T ^ 2) ^ 2 * (0.707106 / (Z0 + Z1 * 0.707106)) := by field_simp
    _ ≤ 6366197 * k * 4 * m * T / (1 + T ^ 2) ^ 2 * (ρ / (Z0 + Z1 * ρ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp; ring

lemma cs_facts {T : ℝ} (hT : T ∈ Icc 0 TT) : 0 ≤ (1 - T ^ 2) / (1 + T ^ 2) ∧ 0 ≤ 2 * T / (1 + T ^ 2) ∧
    ((1 - T ^ 2) / (1 + T ^ 2)) ^ 2 + (2 * T / (1 + T ^ 2)) ^ 2 = 1 ∧ 2 * T / (1 + T ^ 2) ≤ (1 - T ^ 2) / (1 + T ^ 2) := by
  obtain ⟨T0, T1⟩ := hT
  have t : (T + 1) ^ 2 ≤ 2 := by rw [← root2]; exact pow_le_pow_left₀ (by linarith) (by unfold TT at T1; linarith) 2
  have e : 0 < 1 + T ^ 2 := by positivity
  refine ⟨div_nonneg (by nlinarith) e.le, by positivity, by field_simp; ring, ?_⟩
  exact div_le_div_of_nonneg_right (by nlinarith) e.le

/-- The derivative of `Ps φ` along the parameter. -/
lemma ps_deriv {φ : ℝ → ℝ} (c : Continuous φ) (T : ℝ) : HasDerivAt (fun T => Ps φ (π / 4 - 2 * arctan T))
    (-(2 / (1 + T ^ 2) * (φ (π / 8 - arctan T) - φ (π / 8 + arctan T)))) T := by
  have a := at_d T
  have h1 := (hasDerivAt_pr c (π / 8 - arctan T)).comp T (a.const_sub (π / 8))
  have h2 := (hasDerivAt_pr c (π / 8 + arctan T)).comp T (a.const_add (π / 8))
  refine ((((h1.const_mul 2).add (h2.const_mul 2)).sub_const (2 * Pr φ (π / 4))).congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun x => ?_)
  simp only [Ps, Pi.add_apply, Function.comp]
  rw [show (π / 4 - 2 * arctan x) / 2 = π / 8 - arctan x by ring, show π / 4 - (π / 8 - arctan x) = π / 8 + arctan x by ring]

lemma ps_symm (φ : ℝ → ℝ) (θ : ℝ) : Ps φ (π / 2 - θ) = Ps φ θ := by
  unfold Ps
  rw [show (π / 2 - θ) / 2 = π / 4 - θ / 2 by ring, show π / 4 - (π / 4 - θ / 2) = θ / 2 by ring]; ring

lemma pr_ff {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) : Pr ff x = arcsin (sin x / √2) := by
  have r := root2
  have r0 : 0 < √2 := by linarith [root2_gt]
  unfold Pr
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => arcsin (sin x / √2)) (fun s hs => ?_) (cont_ff.intervalIntegrable _ _)]
  · simp
  rw [uIcc_of_le h0] at hs
  have c0 : 0 ≤ cos s := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hs.1, pi_pos]) (hs.2.trans h1)
  have a := sin_sq_add_cos_sq s
  have q : (sin s / √2) ^ 2 = sin s ^ 2 / 2 := by rw [div_pow, r]
  have lt : (sin s / √2) ^ 2 < 1 := by rw [q]; nlinarith [sq_nonneg (cos s)]
  have n1 : sin s / √2 ≠ -1 := fun e => by rw [e] at lt; norm_num at lt
  have n2 : sin s / √2 ≠ 1 := fun e => by rw [e] at lt; norm_num at lt
  refine ((hasDerivAt_arcsin n1 n2).comp s ((hasDerivAt_sin s).div_const √2)).congr_deriv ?_
  unfold ff
  have p : 0 < 1 + cos s ^ 2 := by positivity
  rw [q, show 1 - sin s ^ 2 / 2 = (1 + cos s ^ 2) / 2 by linear_combination (-1 / 2) * a, sqrt_div p.le, sqrt_div (sq_nonneg _), sqrt_sq c0]
  field_simp

/-- **`LL` in thousandths**, at both angles. -/
theorem ll_poly {T : ℝ} (hT : T ∈ Icc 0 TT) : 1000 * BlockedCandidates.LL (π / 4 - 2 * arctan T) ≤ pe pL T ∧ 1000 * BlockedCandidates.LL (π / 4 + 2 * arctan T) ≤ pe pL T := by
  have hπ := pi_pos
  have key : 1000 * (10 ^ 7 / π) * Ps ff (π / 4 - 2 * arctan T) ≤ pe pL T := by
    refine mono_bound (M := TT) (F := fun T => Ps ff (π / 4 - 2 * arctan T)) (fun T _ => ps_deriv cont_ff T) ?_ (fun T hT => ?_) hT
    · have e : TwoWinners.A0 = 1 / π * Ps ff (π / 4) := by
        unfold TwoWinners.A0 TwoWinners.gapF Ps
        rw [show π / 4 - π / 4 / 2 = π / 8 by ring, show π / 4 / 2 = π / 8 by ring, show π / 2 / 2 = π / 4 by ring, pr_ff (by positivity) (by linarith),
          pr_ff (by positivity) (by linarith)]
        ring
      have a := SixCycles.A0_le' frame_ax
      simp only [arctan_zero, mul_zero, sub_zero, pL, pe_cons, zero_mul, add_zero]
      rw [e] at a
      push_cast
      calc _ = 10 ^ 10 * (1 / π * Ps ff (π / 4)) := by ring
        _ ≤ 10 ^ 10 * (155524 / 10 ^ 7) := by gcongr
        _ ≤ _ := by norm_num
    · obtain ⟨c0, s0, sq, sc⟩ := cs_facts hT
      obtain ⟨p1, p2⟩ := cos_pair (T := T)
      have T0 := hT.1
      have e0 : 0 < 1 + T ^ 2 := by positivity
      have ce : (1 - T ^ 2) / (1 + T ^ 2) * (1 + T ^ 2) = 1 - T ^ 2 := by field_simp
      have P := good ok_L hT
      simp only [pe_add, pe_mul] at P
      have w : pe wL T = 10 ^ 12 * ((1 + T ^ 2) ^ 2 * ((3 + ((1 - T ^ 2) / (1 + T ^ 2)) ^ 2 - 1 / 2 + 1.357 ^ 2 * (9 / 4 + (2 * ((1 - T ^ 2) / (1 + T ^ 2)) ^ 2 - 1) / 8)) +
          (1 - T ^ 2) / (1 + T ^ 2) * (4 + 1.5 * 1.357 ^ 2) * 0.707106)) := by
        simp only [wL, pe_cons, pe_nil]; push_cast; field_simp; ring
      rw [w] at P
      simp only [pe_cons, pe_nil] at P
      set c := (1 - T ^ 2) / (1 + T ^ 2)
      have r := rho
      have r0 : 0 < √2 / 2 := by linarith [r.1]
      have cl : c ≤ 1 := by nlinarith
      have A0 : 0 ≤ (1 + √2 / 2 * (c - 2 * T / (1 + T ^ 2))) / 2 := by have := mul_nonneg r0.le (sub_nonneg.2 sc); linarith
      have AB : (1 + √2 / 2 * (c - 2 * T / (1 + T ^ 2))) / 2 ≤ (1 + √2 / 2 * (c + 2 * T / (1 + T ^ 2))) / 2 := by nlinarith [mul_nonneg r0.le s0]
      have R : 0 ≤ ff (π / 8 - arctan T) - ff (π / 8 + arctan T) := by
        rw [sub_nonneg]; exact ff_mono (by rw [p1, p2]; exact AB)
      have := slope (k := 1) (m := 1.357) (T := T) (R := ff (π / 8 - arctan T) - ff (π / 8 + arctan T)) (D := -(pe (der pL) T) / 1000)
        (Z0 := 3 + c ^ 2 - 1 / 2 + 1.357 ^ 2 * (9 / 4 + (2 * c ^ 2 - 1) / 8)) (Z1 := c * (4 + 1.5 * 1.357 ^ 2)) one_pos (by norm_num) T0
        (by nlinarith [sq_nonneg c]) (by positivity) ?_ ?_
      · calc _ = -(1000 * (10 ^ 7 / π * 1 * (2 / (1 + T ^ 2) * (ff (π / 8 - arctan T) - ff (π / 8 + arctan T))))) := by ring
          _ ≤ _ := by linarith
      · unfold ff at R ⊢
        rw [p1, p2] at R ⊢
        set s := 2 * T / (1 + T ^ 2)
        set A := (1 + √2 / 2 * (c + s)) / 2 with hA
        set B := (1 + √2 / 2 * (c - s)) / 2 with hB
        have A1 : 0 ≤ A := A0.trans AB
        have d := root_diff (p := A / (1 + A)) (q := B / (1 + B)) (m := 1.357) (by positivity)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith) (by norm_num)
        have q : 0 < (1 + A) * (1 + B) := by positivity
        have d := mul_le_mul_of_nonneg_right d q.le
        have e1 : 2 * 1.357 * (A / (1 + A) - B / (1 + B)) * ((1 + A) * (1 + B)) = 2 * 1.357 * (A - B) := by field_simp; ring
        have e2 : (2 * (A / (1 + A) + B / (1 + B)) + 1.357 ^ 2) * ((1 + A) * (1 + B)) = 2 * (A + B + 2 * (A * B)) + 1.357 ^ 2 * (1 + (A + B) + A * B) := by
          field_simp; ring
        rw [e1, mul_assoc (√_ - √_) _ ((1 + A) * (1 + B)), e2] at d
        have k1 : A - B = √2 / 2 * s := by rw [hA, hB]; ring
        have k2 : A + B = 1 + √2 / 2 * c := by rw [hA, hB]; ring
        have k3 : A * B = (1 + 2 * (√2 / 2 * c) + (2 * c ^ 2 - 1) / 2) / 4 := by
          rw [hA, hB]; linear_combination (c ^ 2 - s ^ 2) / 4 * r.2 - sq / 8
        rw [k1, k2, k3] at d
        refine d.trans (le_of_eq ?_); ring
      · push_cast at P
        have : 0 ≤ 1 + T ^ 2 := e0.le
        linarith
  have m := at_le hT
  have a := ll_le (θ := π / 4 - 2 * arctan T) (by linarith) (by linarith)
  have b := ll_le (θ := π / 4 + 2 * arctan T) (by linarith) (by linarith)
  rw [show π / 4 + 2 * arctan T = π / 2 - (π / 4 - 2 * arctan T) by ring, ps_symm] at b
  rw [show π / 4 + 2 * arctan T = π / 2 - (π / 4 - 2 * arctan T) by ring]
  constructor <;> linarith

lemma kk_ff {x : ℝ} (h : 1 / 2 ≤ cos x ^ 2) : kk x = √(1 - 1 / (3 * cos x ^ 2)) - z1 := by unfold kk; rw [max_eq_left h]

/-- **`CC` in thousandths**, at both angles. -/
theorem cc_poly {T : ℝ} (hT : T ∈ Icc 0 TT) : 1000 * CC (π / 4 - 2 * arctan T) ≤ pe pC T ∧ 1000 * CC (π / 4 + 2 * arctan T) ≤ pe pC T := by
  have hπ := pi_pos
  have key : 1000 * (10 ^ 7 / 2 / π) * Ps kk (π / 4 - 2 * arctan T) ≤ pe pC T := by
    refine mono_bound (M := TT) (F := fun T => Ps kk (π / 4 - 2 * arctan T)) (fun T _ => ps_deriv continuous_kk T) ?_ (fun T hT => ?_) hT
    · have p : ∀ x, Pr kk x = K 0 - K x := fun x => K_sub 0 x
      have a := abs_le.1 (K_table (j := 0) (by norm_num))
      have b := abs_le.1 (K_table (j := 120) (by norm_num))
      have v0 : kv 0 = 44658198738 / 10 ^ 12 := by unfold kv; rw [show kT.getD 0 0 = 44658198738 by decide +kernel]; norm_num
      have v1 : (16180 : ℝ) / 10 ^ 12 ≤ kv 120 := by
        unfold kv; rw [div_le_div_iff_of_pos_right (by norm_num)]
        exact_mod_cast (show (16180 : ℤ) ≤ kT.getD 120 0 by decide +kernel)
      have v2 : (2 * 44658198738 - 24592400000 : ℝ) / 4 / 10 ^ 12 ≤ kv 120 := by
        have : (4 * kT.getD 120 0 : ℤ) ≥ 2 * 44658198738 - 24592400000 := by decide +kernel
        have : (4 * (kT.getD 120 0 : ℤ) : ℝ) ≥ 2 * 44658198738 - 24592400000 := by exact_mod_cast this
        unfold kv; rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith
      rw [show ((0 : ℕ) : ℝ) * (TenRequired.hD / 2) = 0 by simp] at a
      rw [show ((120 : ℕ) : ℝ) * (TenRequired.hD / 2) = π / 8 by unfold TenRequired.hD; push_cast; ring] at b
      simp only [arctan_zero, mul_zero, sub_zero, pC, pe_cons, zero_mul, add_zero]
      unfold Ps
      rw [show π / 4 - π / 4 / 2 = π / 8 by ring, show π / 4 / 2 = π / 8 by ring, p, p, K_far le_rfl (by linarith)]
      push_cast
      calc _ = 10 ^ 10 / 2 * (2 * (K 0 / π) - 4 * (K (π / 8) / π)) := by field_simp; ring
        _ ≤ _ := by rw [v0] at a; norm_num at a b v2 ⊢; linarith [a.2, b.1]
    · obtain ⟨c0, s0, sq, sc⟩ := cs_facts hT
      obtain ⟨p1, p2⟩ := cos_pair (T := T)
      have T0 := hT.1
      have e0 : 0 < 1 + T ^ 2 := by positivity
      have P := good ok_C hT
      simp only [pe_add, pe_mul] at P
      have w : pe wC T = 10 ^ 12 * ((1 + T ^ 2) ^ 2 * (((12 + 3 * 1.55 ^ 2) / 4 * (1 + (2 * ((1 - T ^ 2) / (1 + T ^ 2)) ^ 2 - 1) / 2) - 2) +
          (1 - T ^ 2) / (1 + T ^ 2) * ((12 + 3 * 1.55 ^ 2) / 2 - 2) * 0.707106)) := by
        simp only [wC, pe_cons, pe_nil]; push_cast; field_simp; ring
      rw [w] at P
      simp only [pe_cons, pe_nil] at P
      set c := (1 - T ^ 2) / (1 + T ^ 2)
      have r := rho
      have r0 : 0 < √2 / 2 := by linarith [r.1]
      have A0 : 1 / 2 ≤ (1 + √2 / 2 * (c - 2 * T / (1 + T ^ 2))) / 2 := by have := mul_nonneg r0.le (sub_nonneg.2 sc); linarith
      have AB : (1 + √2 / 2 * (c - 2 * T / (1 + T ^ 2))) / 2 ≤ (1 + √2 / 2 * (c + 2 * T / (1 + T ^ 2))) / 2 := by nlinarith [mul_nonneg r0.le s0]
      have R : 0 ≤ kk (π / 8 - arctan T) - kk (π / 8 + arctan T) := by
        rw [sub_nonneg]; exact kk_mono (by rw [p1, p2]; exact AB)
      have := slope (k := 1 / 2) (m := 1.55) (T := T) (R := kk (π / 8 - arctan T) - kk (π / 8 + arctan T)) (D := -(pe (der pC) T) / 1000)
        (Z0 := (12 + 3 * 1.55 ^ 2) / 4 * (1 + (2 * c ^ 2 - 1) / 2) - 2) (Z1 := c * ((12 + 3 * 1.55 ^ 2) / 2 - 2)) (by norm_num) (by norm_num) T0
        (by nlinarith [sq_nonneg c]) (mul_nonneg c0 (by norm_num)) ?_ ?_
      · calc _ = -(1000 * (10 ^ 7 / π * (1 / 2) * (2 / (1 + T ^ 2) * (kk (π / 8 - arctan T) - kk (π / 8 + arctan T))))) := by ring
          _ ≤ _ := by linarith
      · rw [kk_ff (by rw [p1]; exact A0.trans AB), kk_ff (by rw [p2]; exact A0), p1, p2, sub_sub_sub_cancel_right]
        set s := 2 * T / (1 + T ^ 2)
        set A := (1 + √2 / 2 * (c + s)) / 2 with hA
        set B := (1 + √2 / 2 * (c - s)) / 2 with hB
        have B1 : 0 < B := by linarith
        have A1 : 0 < A := by linarith
        have d := root_diff (p := 1 - 1 / (3 * A)) (q := 1 - 1 / (3 * B)) (m := 1.55)
          (by rw [sub_nonneg, div_le_one (by positivity)]; linarith) (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) _) (by norm_num)
        have q : 0 < 3 * A * B := by positivity
        have d := mul_le_mul_of_nonneg_right d q.le
        have e1 : 2 * 1.55 * (1 - 1 / (3 * A) - (1 - 1 / (3 * B))) * (3 * A * B) = 2 * 1.55 * (A - B) := by field_simp; ring
        have e2 : (2 * (1 - 1 / (3 * A) + (1 - 1 / (3 * B))) + 1.55 ^ 2) * (3 * A * B) = (12 + 3 * 1.55 ^ 2) * (A * B) - 2 * (A + B) := by field_simp; ring
        rw [e1, mul_assoc (√_ - √_) _ (3 * A * B), e2] at d
        have k1 : A - B = √2 / 2 * s := by rw [hA, hB]; ring
        have k2 : A + B = 1 + √2 / 2 * c := by rw [hA, hB]; ring
        have k3 : A * B = (1 + 2 * (√2 / 2 * c) + (2 * c ^ 2 - 1) / 2) / 4 := by
          rw [hA, hB]; linear_combination (c ^ 2 - s ^ 2) / 4 * r.2 - sq / 8
        rw [k1, k2, k3] at d
        refine d.trans (le_of_eq ?_); ring
      · push_cast at P
        linarith
  have m := at_le hT
  have a := cc_le (θ := π / 4 - 2 * arctan T) (by linarith) (by linarith)
  have b := cc_le (θ := π / 4 + 2 * arctan T) (by linarith) (by linarith)
  rw [show π / 4 + 2 * arctan T = π / 2 - (π / 4 - 2 * arctan T) by ring, ps_symm] at b
  rw [show π / 4 + 2 * arctan T = π / 2 - (π / 4 - 2 * arctan T) by ring]
  constructor <;> linarith

end SavingsProof
