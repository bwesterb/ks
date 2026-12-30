import WeightedWinners.SingleNum

/-!
# One blocker, exactly

`share_single`: `a` wins the base `a, m, n` and is beaten by `u` when the strength of `u` is multiplied by
`r`.  Both signs of `a` and `u` give the same spherical triangle; its area is known (Girard).  The bound
`S - K F` with `F = cos² (2 (θ - φ))` is 1 near a mate and 0 in the middle between the mates.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace WeightedWinners

open TriangleRules (E)
open StarBases PatternRule Polygon Mates SharedWinner Real

/-- `S - K F` bounds the share, all numbers in `10⁻⁷`. -/
structure SingleOK (r S K : ℝ) : Prop where
  bd : ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ AngleOK S K P Q ∧ 2 * (1 + r ^ 2) * (P + Q) ≤ 1 + r ∧
    ∀ s, 1 ≤ s → s ≤ 141422 / 100000 → PolyH r P Q s ≤ 0
  r0 : 0 < r
  K0 : 0 ≤ K
  KS : K ≤ S
  S1 : S ≤ 10 ^ 6

theorem single_one : SingleOK 1 155525 58800 :=
  ⟨⟨_, _, by norm_num, by norm_num, angle_one, by norm_num, fun _ => poly_one⟩, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
theorem single_high : SingleOK (1037 / 1000) 189600 58800 :=
  ⟨⟨_, _, by norm_num, by norm_num, angle_high, by norm_num, fun _ => poly_high⟩, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
theorem single_low : SingleOK (39 / 40) 133700 58800 :=
  ⟨⟨_, _, by norm_num, by norm_num, angle_low, by norm_num, fun _ => poly_low⟩, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
/-- The analytic part: the area of the triangle. -/
lemma arccos_add {r S K c s : ℝ} (h : SingleOK r S K) (c0 : 0 ≤ c) (s0 : 0 ≤ s) (sq : c ^ 2 + s ^ 2 = 1) :
    arccos ((1 + r * c) / √(2 * (1 + r ^ 2))) + arccos ((1 + r * s) / √(2 * (1 + r ^ 2))) ≤
      π / 3 + π * (S - K * (1 - 2 * c ^ 2) ^ 2) / 10 ^ 7 := by
  obtain ⟨⟨P, Q, P0, Q0, hA, hl, hp⟩, r0, K0, KS, S1⟩ := h
  have hπ := pi_pos
  set N := √(2 * (1 + r ^ 2)) with hN
  have N0 : 0 < N := sqrt_pos.2 (by positivity)
  have N2 : N ^ 2 = 2 * (1 + r ^ 2) := sq_sqrt (by positivity)
  set A := (1 + r * c) / N with hAd
  set B := (1 + r * s) / N with hBd
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  set F := (1 - 2 * c ^ 2) ^ 2 with hF
  have F0 : 0 ≤ F := sq_nonneg _
  have F1 : F ≤ 1 := by
    have : c ^ 2 ≤ 1 := by nlinarith
    rw [hF]; nlinarith [sq_nonneg c]
  set σ := c + s with hσ
  have σ2 : σ ^ 2 = 1 + 2 * (c * s) := by rw [hσ]; linear_combination sq
  have cs0 := mul_nonneg c0 s0
  have σ1 : 1 ≤ σ := by nlinarith
  have σ3 : σ ≤ 141422 / 100000 := by nlinarith [sq_nonneg (c - s)]
  have eF : F = σ ^ 2 * (2 - σ ^ 2) := by
    rw [σ2, hF]; linear_combination (4 * c ^ 2) * sq
  have H := hp σ σ1 σ3
  have ang := hA F F0
  set G := P + Q * F with hG
  have G0 : 0 ≤ G := by positivity
  have GP : G ≤ P + Q := by rw [hG]; nlinarith
  have eAB : N ^ 2 * (A * B) = 1 + r * σ + r ^ 2 * ((σ ^ 2 - 1) / 2) := by
    rw [hAd, hBd, σ2, hσ]; field_simp; ring
  have eA : N ^ 2 * A ^ 2 = (1 + r * c) ^ 2 := by rw [hAd]; field_simp
  have eB : N ^ 2 * B ^ 2 = (1 + r * s) ^ 2 := by rw [hBd]; field_simp
  have n2 : 0 < N ^ 2 := by positivity
  have g1 : G ≤ A * B := by
    refine le_of_mul_le_mul_left ?_ n2
    rw [eAB, σ2, N2]
    have : 2 * (1 + r ^ 2) * G ≤ 2 * (1 + r ^ 2) * (P + Q) := mul_le_mul_of_nonneg_left GP (by positivity)
    have : r * 1 ≤ r * σ := mul_le_mul_of_nonneg_left σ1 r0.le
    have : 0 ≤ r ^ 2 * (c * s) := by positivity
    linarith
  have g2 : (1 - A ^ 2) * (1 - B ^ 2) ≤ (A * B - G) ^ 2 := by
    have : 0 ≤ N ^ 2 * ((A * B - G) ^ 2 - (1 - A ^ 2) * (1 - B ^ 2)) := by
      have e : N ^ 2 * ((A * B - G) ^ 2 - (1 - A ^ 2) * (1 - B ^ 2)) =
          N ^ 2 * A ^ 2 + N ^ 2 * B ^ 2 - N ^ 2 - 2 * (N ^ 2 * (A * B)) * G + N ^ 2 * G ^ 2 := by ring
      rw [e, eA, eB, eAB, N2]
      unfold PolyH at H
      rw [← eF] at H
      have e2 : (1 + r * c) ^ 2 + (1 + r * s) ^ 2 = 2 + 2 * r * σ + r ^ 2 := by
        rw [hσ]; linear_combination r ^ 2 * sq
      have q1 : 0 ≤ 2 * (1 + r ^ 2) * (Q * F) ^ 2 := by positivity
      have : 2 * (1 + r ^ 2) * G ^ 2 = 2 * (1 + r ^ 2) * (P ^ 2 + 2 * P * Q * F) + 2 * (1 + r ^ 2) * (Q * F) ^ 2 := by
        rw [hG]; ring
      rw [this]
      have H' : r ^ 2 - 2 * r * σ + 2 * (1 + r * σ + r ^ 2 * ((σ ^ 2 - 1) / 2)) * G -
          2 * (1 + r ^ 2) * (P ^ 2 + 2 * P * Q * F) ≤ 0 := H
      rw [e2]
      linarith
    have := (mul_nonneg_iff_of_pos_left n2).1 this
    linarith
  have hr : √(1 - A ^ 2) * √(1 - B ^ 2) ≤ A * B - G := by
    rcases le_or_gt (1 - A ^ 2) 0 with h | h
    · rw [sqrt_eq_zero_of_nonpos h, zero_mul]; linarith
    · rw [← sqrt_mul h.le]
      exact (sqrt_le_sqrt g2).trans_eq (sqrt_sq (by linarith))
  have A1 : A ≤ 1 := by
    rw [hAd, div_le_one N0]
    refine le_of_sq_le_sq ?_ N0.le
    rw [N2]
    have : c ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1 - r * c), sq_nonneg r]
  have B1 : B ≤ 1 := by
    rw [hBd, div_le_one N0]
    refine le_of_sq_le_sq ?_ N0.le
    rw [N2]
    have : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1 - r * s), sq_nonneg r]
  set Λ := π / 3 + π * (S - K * F) / 10 ^ 7 with hΛ
  have KF : 0 ≤ S - K * F := by nlinarith
  have KF' : S - K * F ≤ 10 ^ 6 := by nlinarith [mul_nonneg K0 F0]
  have L0 : 0 ≤ Λ := by positivity
  have L1 : Λ ≤ π := by
    have : π * (S - K * F) ≤ π * 10 ^ 6 := mul_le_mul_of_nonneg_left KF' hπ.le
    rw [hΛ]; norm_num at *; linarith
  have a1 : arccos A ≤ π / 2 := arccos_le_pi_div_two.2 A0
  have b1 : arccos B ≤ π / 2 := arccos_le_pi_div_two.2 B0
  by_contra hlt
  push Not at hlt
  have := strictAntiOn_cos ⟨L0, L1⟩ ⟨add_nonneg (arccos_nonneg A) (arccos_nonneg B), by linarith⟩ hlt
  rw [cos_add, cos_arccos (by linarith) A1, cos_arccos (by linarith) B1, sin_arccos, sin_arccos] at this
  linarith

/-- The directions at which `a` wins the base `a, m, n` and is beaten by `u`, with factor `r`. -/
def One (a m n u : E) (r : ℝ) : Set E :=
  {p | ⟪p, m⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, n⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, a⟫_ℝ ^ 2 < r ^ 2 * ⟪p, u⟫_ℝ ^ 2}

/-- One of the four triangles. -/
lemma sh_triangle {a m n : E} (h : Frame a m n) {r S K c s : ℝ} (ok : SingleOK r S K) (c0 : 0 ≤ c) (s0 : 0 ≤ s)
    (sq : c ^ 2 + s ^ 2 = 1) (nd : 1 + r * c < √(2 * (1 + r ^ 2))) (nd' : 1 + r * s < √(2 * (1 + r ^ 2))) :
    sh {p | 0 < ⟪p, a - m⟫_ℝ ∧ 0 < ⟪p, a - n⟫_ℝ ∧ 0 < ⟪p, r • (c • m + s • n) - a⟫_ℝ} ≤
      (S - K * (1 - 2 * c ^ 2) ^ 2) / 10 ^ 7 / 4 := by
  have hπ := pi_pos
  have r0 := ok.r0
  have aa := inner_self_one h.na
  have mm := inner_self_one h.nb
  have nn := inner_self_one h.nc
  have am := h.ab
  have an := h.ac
  have mn := h.bc
  have ma : ⟪m, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact am
  have na : ⟪n, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact an
  have nm : ⟪n, m⟫_ℝ = 0 := by rw [real_inner_comm]; exact mn
  set w := r • (c • m + s • n) - a with hw
  have n1 : ‖a - m‖ = √2 := by
    rw [← sqrt_sq (norm_nonneg (a - m)), ← real_inner_self_eq_norm_sq]
    congr 1; simp only [inner_sub_left, inner_sub_right, aa, mm, am, ma]; norm_num
  have n2 : ‖a - n‖ = √2 := by
    rw [← sqrt_sq (norm_nonneg (a - n)), ← real_inner_self_eq_norm_sq]
    congr 1; simp only [inner_sub_left, inner_sub_right, aa, nn, an, na]; norm_num
  have n3 : ‖w‖ = √(1 + r ^ 2) := by
    rw [← sqrt_sq (norm_nonneg w), ← real_inner_self_eq_norm_sq]
    congr 1
    simp only [hw, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_right,
      real_inner_smul_left, aa, nn, mm, an, na, am, ma, mn, nm]
    linear_combination r ^ 2 * sq
  have p2 : 0 < √(2:ℝ) := by positivity
  have p3 : 0 < √(1 + r ^ 2) := by positivity
  have s2 : √(2:ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
  have s3 : √(2:ℝ) * √(1 + r ^ 2) = √(2 * (1 + r ^ 2)) := (sqrt_mul (by norm_num) _).symm
  have k1 : ‖(√2)⁻¹ • (a - m)‖ = 1 := by rw [norm_smul, n1, norm_of_nonneg (by positivity)]; field_simp
  have k2 : ‖(√2)⁻¹ • (a - n)‖ = 1 := by rw [norm_smul, n2, norm_of_nonneg (by positivity)]; field_simp
  have k3 : ‖(√(1 + r ^ 2))⁻¹ • w‖ = 1 := by rw [norm_smul, n3, norm_of_nonneg (by positivity)]; field_simp
  have i1 : ⟪(√2)⁻¹ • (a - m), (√2)⁻¹ • (a - n)⟫_ℝ = 1 / 2 := by
    rw [real_inner_smul_left, inner_smul_right]
    simp only [inner_sub_left, inner_sub_right, aa, an, ma, mn]
    rw [← mul_assoc, ← mul_inv, s2]; norm_num
  have i2 : ⟪(√2)⁻¹ • (a - m), (√(1 + r ^ 2))⁻¹ • w⟫_ℝ = -((1 + r * c) / √(2 * (1 + r ^ 2))) := by
    rw [real_inner_smul_left, inner_smul_right, ← s3]
    simp only [hw, inner_sub_left, inner_sub_right, inner_add_right, inner_smul_right, aa, an, am, ma, mm, mn]
    field_simp; ring
  have i3 : ⟪(√2)⁻¹ • (a - n), (√(1 + r ^ 2))⁻¹ • w⟫_ℝ = -((1 + r * s) / √(2 * (1 + r ^ 2))) := by
    rw [real_inner_smul_left, inner_smul_right, ← s3]
    simp only [hw, inner_sub_left, inner_sub_right, inner_add_right, inner_smul_right, aa, an, am, na, nn, nm]
    field_simp; ring
  have N0 : 0 < √(2 * (1 + r ^ 2)) := by positivity
  have t : {p | 0 < ⟪p, a - m⟫_ℝ ∧ 0 < ⟪p, a - n⟫_ℝ ∧ 0 < ⟪p, w⟫_ℝ} =
      {p | 0 < ⟪p, (√2)⁻¹ • (a - m)⟫_ℝ ∧ 0 < ⟪p, (√2)⁻¹ • (a - n)⟫_ℝ ∧ 0 < ⟪p, (√(1 + r ^ 2))⁻¹ • w⟫_ℝ} := by
    ext p
    simp only [mem_ofPred_eq, inner_smul_right]
    rw [mul_pos_iff_of_pos_left (by positivity), mul_pos_iff_of_pos_left (by positivity),
      mul_pos_iff_of_pos_left (by positivity)]
  have j : ∀ z : ℝ, 0 ≤ z → 1 + r * z < √(2 * (1 + r ^ 2)) → |-((1 + r * z) / √(2 * (1 + r ^ 2)))| < 1 := by
    intro z z0 hz
    rw [abs_neg, abs_of_nonneg (by positivity), div_lt_one N0]; exact hz
  rw [t, sh_tri_eq k1 k2 k3 (by rw [i1]; norm_num [abs_of_pos]) (by rw [i2]; exact j c c0 nd)
    (by rw [i3]; exact j s s0 nd'), i1, i2, i3, arccos_neg, arccos_neg]
  have h3 : arccos (1 / 2) = π / 3 := by
    rw [← cos_pi_div_three]; exact arccos_cos (by positivity) (by linarith)
  have := arccos_add ok c0 s0 sq
  rw [h3]
  have e : (S - K * (1 - 2 * c ^ 2) ^ 2) / 10 ^ 7 / 4 = π * (S - K * (1 - 2 * c ^ 2) ^ 2) / 10 ^ 7 / (4 * π) := by
    field_simp
  rw [e, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
  linarith

lemma mside (w : E) : MeasurableSet {p : E | 0 < ⟪p, w⟫_ℝ} := measurableSet_lt (by fun_prop) (by fun_prop)

/-- The case of non-negative coordinates. -/
lemma sh_one_pos {a m n : E} (h : Frame a m n) {r S K c s : ℝ} (ok : SingleOK r S K) (c0 : 0 ≤ c) (s0 : 0 ≤ s)
    (sq : c ^ 2 + s ^ 2 = 1) :
    sh (One a m n (c • m + s • n) r) ≤ (S - K * (1 - 2 * c ^ 2) ^ 2) / 10 ^ 7 := by
  have r0 := ok.r0
  have N2 : √(2 * (1 + r ^ 2)) ^ 2 = 2 * (1 + r ^ 2) := sq_sqrt (by positivity)
  have c1 : c ^ 2 ≤ 1 := by nlinarith
  have s1 : s ^ 2 ≤ 1 := by nlinarith
  have val : 0 ≤ (S - K * (1 - 2 * c ^ 2) ^ 2) / 10 ^ 7 := by
    have K0 := ok.K0; have KS := ok.KS
    have : (1 - 2 * c ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
    apply div_nonneg _ (by norm_num); nlinarith
  -- `u` on a mate: nothing to lose
  have deg : ∀ {z w : ℝ}, 0 ≤ z → 0 ≤ w → z ^ 2 + w ^ 2 = 1 → ¬(1 + r * z < √(2 * (1 + r ^ 2))) → z = 1 ∧ r = 1 ∧ w = 0 := by
    intro z w z0 w0 hzw hn
    push Not at hn
    have := pow_le_pow_left₀ (sqrt_nonneg _) hn 2
    rw [N2] at this
    have e : (1 - r * z) ^ 2 + 2 * r ^ 2 * w ^ 2 ≤ 0 := by
      have : w ^ 2 = 1 - z ^ 2 := by linarith
      rw [this]; nlinarith
    have w2 : 2 * r ^ 2 * w ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (1 - r * z)]) (by positivity)
    have w3 : w = 0 := by
      have : w ^ 2 = 0 := by
        rcases mul_eq_zero.1 w2 with h | h
        · nlinarith [pow_pos r0 2]
        · exact h
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have z3 : z = 1 := by rw [w3] at hzw; nlinarith
    refine ⟨z3, ?_, w3⟩
    rw [z3, w3] at e; nlinarith [sq_nonneg (1 - r * 1)]
  by_cases nd : 1 + r * c < √(2 * (1 + r ^ 2))
  swap
  · obtain ⟨e1, e2, e3⟩ := deg c0 s0 sq nd
    have : One a m n (c • m + s • n) r = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨h1, -, h3⟩ := hp
      rw [e1, e2, e3] at h3; simp at h3; linarith
    rw [this]; simpa [sh] using val
  by_cases nd' : 1 + r * s < √(2 * (1 + r ^ 2))
  swap
  · obtain ⟨e1, e2, e3⟩ := deg s0 c0 (by linarith) nd'
    have : One a m n (c • m + s • n) r = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨-, h1, h3⟩ := hp
      rw [e1, e2, e3] at h3; simp at h3; linarith
    rw [this]; simpa [sh] using val
  set u := c • m + s • n with hu
  have T1 := sh_triangle h ok c0 s0 sq nd nd'
  have fr' : Frame a (-m) (-n) := ⟨h.na, by rw [norm_neg]; exact h.nb, by rw [norm_neg]; exact h.nc,
    by rw [inner_neg_right, h.ab, neg_zero], by rw [inner_neg_right, h.ac, neg_zero],
    by rw [inner_neg_left, inner_neg_right, h.bc]; simp⟩
  have T2 := sh_triangle fr' ok c0 s0 sq nd nd'
  rw [show c • -m + s • -n = -u by rw [hu, smul_neg, smul_neg]; abel, sub_neg_eq_add, sub_neg_eq_add, smul_neg] at T2
  set A := {p | 0 < ⟪p, a - m⟫_ℝ ∧ 0 < ⟪p, a - n⟫_ℝ ∧ 0 < ⟪p, r • u - a⟫_ℝ} with hA
  set B := {p | 0 < ⟪p, a + m⟫_ℝ ∧ 0 < ⟪p, a + n⟫_ℝ ∧ 0 < ⟪p, -(r • u) - a⟫_ℝ} with hB
  have half := sh_split (ne_zero_of_one h.na) (One a m n u r)
  have key : ∀ p, p ∈ One a m n u r → 0 < ⟪p, a⟫_ℝ → p ∈ A ∪ B := by
    rintro p ⟨h1, h2, h3⟩ h0
    have g1 := abs_lt.1 (abs_lt_of_sq_lt_sq h1 h0.le)
    have g2 := abs_lt.1 (abs_lt_of_sq_lt_sq h2 h0.le)
    rw [← mul_pow] at h3
    have g3 : ⟪p, a⟫_ℝ < |r * ⟪p, u⟫_ℝ| := by
      have := sq_lt_sq.1 h3; rwa [abs_of_pos h0] at this
    rcases lt_abs.1 g3 with g | g
    · left
      simp only [hA, mem_ofPred_eq, inner_sub_right, inner_smul_right]
      exact ⟨by linarith [g1.2], by linarith [g2.2], by linarith⟩
    · right
      simp only [hB, mem_ofPred_eq, inner_sub_right, inner_add_right, inner_neg_right, inner_smul_right]
      exact ⟨by linarith [g1.1], by linarith [g2.1], by linarith⟩
  have mA : MeasurableSet A := by
    rw [hA]; simp only [ofPred_and]
    exact (mside _).inter ((mside _).inter (mside _))
  have mB : MeasurableSet B := by
    rw [hB]; simp only [ofPred_and]
    exact (mside _).inter ((mside _).inter (mside _))
  have un2 : sh (A ∪ B) ≤ sh A + sh B := by
    rw [← dir_real, ← dir_real, ← dir_real]; exact measureReal_union_le _ _
  have p1 : sh {p | p ∈ One a m n u r ∧ 0 < ⟪p, a⟫_ℝ} ≤ sh A + sh B :=
    (sh_mono fun p hp => key p hp.1 hp.2).trans un2
  have p2 : sh {p | p ∈ One a m n u r ∧ ⟪p, a⟫_ℝ < 0} ≤ sh A + sh B := by
    rw [← sh_neg]
    refine (sh_mono fun p hp => ?_).trans un2
    obtain ⟨h1, h2⟩ := hp
    refine key p ?_ (by simpa using h2)
    simpa [One] using h1
  linarith

/-- **One blocker**: bound with the dependence on the position. -/
theorem sh_one {a m n : E} (h : Frame a m n) {r S K : ℝ} (ok : SingleOK r S K) {c s : ℝ} (sq : c ^ 2 + s ^ 2 = 1) :
    dir.real (One a m n (c • m + s • n) r) ≤ (S - K * (1 - 2 * c ^ 2) ^ 2) / 10 ^ 7 := by
  rw [dir_real]
  -- change the signs of the mates
  obtain ⟨δ, dδ, hδ⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ c = |c| * δ := by
    rcases abs_cases c with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨ε, dε, hε⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ s = |s| * δ := by
    rcases abs_cases s with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, Or.inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have nδ : δ ^ 2 = 1 := by rcases dδ with rfl | rfl <;> norm_num
  have nε : ε ^ 2 = 1 := by rcases dε with rfl | rfl <;> norm_num
  have aδ : ‖δ‖ = 1 := by rcases dδ with rfl | rfl <;> simp
  have aε : ‖ε‖ = 1 := by rcases dε with rfl | rfl <;> simp
  have fr : Frame a (δ • m) (ε • n) := ⟨h.na, by rw [norm_smul, aδ, h.nb, one_mul],
    by rw [norm_smul, aε, h.nc, one_mul], by rw [inner_smul_right, h.ab, mul_zero],
    by rw [inner_smul_right, h.ac, mul_zero], by rw [inner_smul_right, real_inner_smul_left, h.bc]; ring⟩
  have := sh_one_pos fr ok (abs_nonneg c) (abs_nonneg s) (by rw [sq_abs, sq_abs]; exact sq)
  rw [smul_smul, smul_smul, ← hδ, ← hε, sq_abs] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ext p
  simp only [One, mem_ofPred_eq, inner_smul_right, mul_pow, nδ, nε, one_mul]

end WeightedWinners
