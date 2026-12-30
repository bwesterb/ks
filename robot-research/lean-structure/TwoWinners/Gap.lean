import TwoWinners.Statement
import WeightedWinners.Single

/-!
# One end: the angles, and the concavity

`one_end` is the area behind `WeightedWinners.sh_one` (026), with the angles kept; the proof is adapted from
there.  `end_le`: the loss `g d²` of 044, (3).
-/

open MeasureTheory Set Real
open scoped InnerProductSpace
open TriangleRules (E)

namespace TwoWinners

open Polygon StarBases PatternRule TakeOver Mates
open WeightedWinners (One mside)

/-- The share of the event of one end: the ray wins its base and is weaker than a blocker with the factor `r`,
at the angle with cosine `c` and sine `s` from a mate. -/
noncomputable def ends (r c s : ℝ) : ℝ :=
  (arccos ((1 + r * c) / √(2 * (1 + r ^ 2))) + arccos ((1 + r * s) / √(2 * (1 + r ^ 2)))) / π - 1 / 3

/-- One of the four triangles. -/
theorem sh_triangle_eq {a m n : E} (h : Frame a m n) {r c s : ℝ} (r0 : 0 < r) (c0 : 0 ≤ c) (s0 : 0 ≤ s)
    (sq : c ^ 2 + s ^ 2 = 1) (nd : 1 + r * c < √(2 * (1 + r ^ 2))) (nd' : 1 + r * s < √(2 * (1 + r ^ 2))) :
    sh {p | 0 < ⟪p, a - m⟫_ℝ ∧ 0 < ⟪p, a - n⟫_ℝ ∧ 0 < ⟪p, r • (c • m + s • n) - a⟫_ℝ} =
      ends r c s / 4 := by
  have hπ := pi_pos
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
  rw [h3]; unfold ends
  field_simp; ring


lemma sh_triangle {a m n : E} (h : Frame a m n) {r c s : ℝ} (r0 : 0 < r) (c0 : 0 ≤ c) (s0 : 0 ≤ s)
    (sq : c ^ 2 + s ^ 2 = 1) (nd : 1 + r * c < √(2 * (1 + r ^ 2))) (nd' : 1 + r * s < √(2 * (1 + r ^ 2))) :
    sh {p | 0 < ⟪p, a - m⟫_ℝ ∧ 0 < ⟪p, a - n⟫_ℝ ∧ 0 < ⟪p, r • (c • m + s • n) - a⟫_ℝ} ≤
      ends r c s / 4 := (sh_triangle_eq h r0 c0 s0 sq nd nd').le

/-- The case of non-negative coordinates. -/
lemma sh_one_pos {a m n : E} (h : Frame a m n) {r c s : ℝ} (r0 : 0 < r) (c0 : 0 ≤ c) (s0 : 0 ≤ s)
    (sq : c ^ 2 + s ^ 2 = 1) :
    sh (One a m n (c • m + s • n) r) ≤ ends r c s := by
  have N2 : √(2 * (1 + r ^ 2)) ^ 2 = 2 * (1 + r ^ 2) := sq_sqrt (by positivity)
  have c1 : c ^ 2 ≤ 1 := by nlinarith
  have s1 : s ^ 2 ≤ 1 := by nlinarith
  have n4 : √(2 * (1 + (1:ℝ) ^ 2)) = 2 := by
    rw [show 2 * (1 + (1:ℝ) ^ 2) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have a3 : arccos (1 / 2) = π / 3 := by
    rw [← cos_pi_div_three]; exact arccos_cos (by positivity) (by linarith [pi_pos])
  have val1 : ends 1 1 0 = 0 := by
    unfold ends; rw [n4, show (1 + 1 * 1 : ℝ) / 2 = 1 by norm_num, show (1 + 1 * 0 : ℝ) / 2 = 1 / 2 by norm_num,
      arccos_one, a3]; field_simp; ring
  have val2 : ends 1 0 1 = 0 := by
    unfold ends; rw [n4, show (1 + 1 * 1 : ℝ) / 2 = 1 by norm_num, show (1 + 1 * 0 : ℝ) / 2 = 1 / 2 by norm_num,
      arccos_one, a3]; field_simp; ring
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
    rw [this, e1, e2, e3, val1]; simp [sh]
  by_cases nd' : 1 + r * s < √(2 * (1 + r ^ 2))
  swap
  · obtain ⟨e1, e2, e3⟩ := deg s0 c0 (by linarith) nd'
    have : One a m n (c • m + s • n) r = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨-, h1, h3⟩ := hp
      rw [e1, e2, e3] at h3; simp at h3; linarith
    rw [this, e1, e2, e3, val2]; simp [sh]
  set u := c • m + s • n with hu
  have T1 := sh_triangle h r0 c0 s0 sq nd nd'
  have fr' : Frame a (-m) (-n) := ⟨h.na, by rw [norm_neg]; exact h.nb, by rw [norm_neg]; exact h.nc,
    by rw [inner_neg_right, h.ab, neg_zero], by rw [inner_neg_right, h.ac, neg_zero],
    by rw [inner_neg_left, inner_neg_right, h.bc]; simp⟩
  have T2 := sh_triangle fr' r0 c0 s0 sq nd nd'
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
    simpa [WeightedWinners.One] using h1
  linarith

/-- **One blocker, exactly the angles.** -/
theorem one_end {a m n : E} (h : Frame a m n) {r c s : ℝ} (r0 : 0 < r) (sq : c ^ 2 + s ^ 2 = 1) :
    dir.real (One a m n (c • m + s • n) r) ≤ ends r |c| |s| := by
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
  have := sh_one_pos fr r0 (abs_nonneg c) (abs_nonneg s) (by rw [sq_abs, sq_abs]; exact sq)
  rw [smul_smul, smul_smul, ← hδ, ← hε] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ext p
  simp only [WeightedWinners.One, mem_ofPred_eq, inner_smul_right, mul_pow, nδ, nε, one_mul]

/-! ### Concavity -/

open WeightedWinners (wave wave' wave'' hasDerivAt_wave hasDerivAt_wave' root_pos)

/-- `π f`, with `f` the gap function. -/
noncomputable def gf (t : ℝ) : ℝ := arccos ((1 + cos t) / 2)

theorem gf_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) : gapF t = gf t / π := by
  have hπ := pi_pos
  have s0 : 0 ≤ sin (t / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s1 := sin_le_one (t / 2)
  have r2 : 0 < √2 := by positivity
  have w0 : 0 ≤ sin (t / 2) / √2 := by positivity
  have w1 : sin (t / 2) / √2 ≤ 1 := by
    rw [div_le_one r2]; exact s1.trans (Real.one_le_sqrt.2 (by norm_num))
  have a0 := arcsin_nonneg.2 w0
  have a1 := arcsin_le_pi_div_two (sin (t / 2) / √2)
  have : gf t = 2 * arcsin (sin (t / 2) / √2) := by
    unfold gf
    rw [← arccos_cos (x := 2 * arcsin (sin (t / 2) / √2)) (by linarith) (by linarith)]
    congr 1
    rw [cos_two_mul, cos_sq', sin_arcsin (by linarith) w1, div_pow, sq_sqrt (by norm_num)]
    have : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
      rw [show t = 2 * (t / 2) by ring, cos_two_mul, cos_sq']; ring_nf
    rw [this]; ring
  rw [gapF, this]

theorem hasDerivAt_gf {t : ℝ} (h0 : 0 < t) (h1 : t < π) : HasDerivAt gf (wave 1 (t / 2)) t := by
  have hs : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (t / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sq := sin_sq_add_cos_sq (t / 2)
  have ct : cos t = 2 * cos (t / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  have st : sin t = 2 * sin (t / 2) * cos (t / 2) := by rw [← sin_two_mul]; ring_nf
  have e : (1 + cos t) / 2 = cos (t / 2) ^ 2 := by rw [ct]; ring
  have d : HasDerivAt (fun t => (1 + cos t) / 2) (-sin t / 2) t := ((hasDerivAt_cos t).const_add 1).div_const 2
  have a := (hasDerivAt_arccos (x := (1 + cos t) / 2) (by rw [e]; nlinarith) (by rw [e]; nlinarith)).comp t d
  refine a.congr_deriv ?_
  rw [e, st]
  have : √(1 - (cos (t / 2) ^ 2) ^ 2) = sin (t / 2) * √(1 + (1 * cos (t / 2)) ^ 2) := by
    rw [show 1 - (cos (t / 2) ^ 2) ^ 2 = sin (t / 2) ^ 2 * (1 + (1 * cos (t / 2)) ^ 2) by
      rw [one_mul]; linear_combination (-1 - cos (t / 2) ^ 2) * sq, sqrt_mul (by positivity), sqrt_sq hs.le]
  rw [this, wave]
  have := root_pos (1 * cos (t / 2))
  field_simp

/-- The second derivative of the wave is decreasing on `[0, π/4]`. -/
theorem wave''_anti {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ π / 4) : wave'' 1 t ≤ wave'' 1 s := by
  have hπ := pi_pos
  have hc : cos t ≤ cos s := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h
  have ht : √2 / 2 ≤ cos t := by
    rw [← cos_pi_div_four]; exact cos_le_cos_of_nonneg_of_le_pi (h0.trans h) (by linarith) h1
  have t2 : 1 / 2 ≤ cos t ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) ht 2
    rw [div_pow, sq_sqrt (by norm_num)] at this; linarith
  have t0 : 0 < cos t := lt_of_lt_of_le (by positivity) ht
  have s0 : 0 < cos s := t0.trans_le hc
  have s1 := cos_le_one s
  have cc : cos t ^ 2 ≤ cos s ^ 2 := pow_le_pow_left₀ t0.le hc 2
  have key : cos s / √(1 + (1 * cos s) ^ 2) ^ 5 ≤ cos t / √(1 + (1 * cos t) ^ 2) ^ 5 := by
    have p1 := root_pos (1 * cos s)
    have p2 := root_pos (1 * cos t)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm 5 2, pow_mul, pow_mul, sq_sqrt (by positivity),
      sq_sqrt (by positivity), one_mul, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    generalize cos s ^ 2 = a at *
    generalize cos t ^ 2 = b at *
    have e : b * (1 + a) ^ 5 - a * (1 + b) ^ 5 = (a - b) * (-1 + a * b * (10 + 10 * (a + b) +
      5 * (a ^ 2 + a * b + b ^ 2) + (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3))) := by ring
    have ab : 1 / 4 ≤ a * b := by nlinarith
    have a0 : 0 ≤ a := by linarith
    have b0 : 0 ≤ b := by linarith
    have k : 0 ≤ 10 * (a + b) + 5 * (a ^ 2 + a * b + b ^ 2) + (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by positivity
    have : 0 ≤ (a - b) * (-1 + a * b * (10 + 10 * (a + b) +
      5 * (a ^ 2 + a * b + b ^ 2) + (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3))) := by
      refine mul_nonneg (by linarith) ?_
      nlinarith [mul_nonneg (show 0 ≤ a * b by positivity) k]
    linarith
  have fac : ∀ x, wave'' 1 x = -((4 - 2 * cos x ^ 2) * (cos x / √(1 + (1 * cos x) ^ 2) ^ 5)) := by
    intro x; unfold wave''; have := root_pos (1 * cos x); field_simp; ring
  rw [fac, fac, neg_le_neg_iff]
  have := mul_le_mul (show 4 - 2 * cos s ^ 2 ≤ 4 - 2 * cos t ^ 2 by linarith) key
    (div_nonneg s0.le (by positivity)) (by nlinarith [cos_le_one t])
  exact this

/-- (3) of the text, times `π`. -/
theorem gf_concave {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ π / 4) :
    gf (π / 4 + d) + gf (π / 4 - d) + π * gg * d ^ 2 ≤ 2 * gf (π / 4) := by
  have hπ := pi_pos
  -- the three derivatives
  let H : ℝ → ℝ := fun d => gf (π / 4 + d) + gf (π / 4 - d) + π * gg * d ^ 2
  let H1 : ℝ → ℝ := fun d => wave 1 ((π / 4 + d) / 2) - wave 1 ((π / 4 - d) / 2) + 2 * (π * gg) * d
  let H2 : ℝ → ℝ := fun d => wave' 1 ((π / 4 + d) / 2) / 2 + wave' 1 ((π / 4 - d) / 2) / 2 + 2 * (π * gg)
  have lp : ∀ d, HasDerivAt (fun d => (π / 4 + d) / 2) (1 / 2) d := fun d =>
    ((hasDerivAt_id d).const_add (π / 4)).div_const 2
  have lm : ∀ d, HasDerivAt (fun d => (π / 4 - d) / 2) (-1 / 2) d := fun d =>
    ((hasDerivAt_id d).const_sub (π / 4)).div_const 2
  have dH2 : ∀ d, HasDerivAt H2 (wave'' 1 ((π / 4 + d) / 2) / 4 - wave'' 1 ((π / 4 - d) / 2) / 4) d := by
    intro d
    refine ((((hasDerivAt_wave' 1 _).comp d (lp d)).div_const 2).add
      (((hasDerivAt_wave' 1 _).comp d (lm d)).div_const 2) |>.add_const _).congr_deriv ?_
    ring
  have dH1 : ∀ d, HasDerivAt H1 (H2 d) d := by
    intro d
    refine ((((hasDerivAt_wave 1 _).comp d (lp d))).sub ((hasDerivAt_wave 1 _).comp d (lm d)) |>.add
      ((hasDerivAt_id d).const_mul _)).congr_deriv ?_
    simp only [H2]; ring
  have dH : ∀ d ∈ Ioo 0 (π / 4), HasDerivAt H (H1 d) d := by
    rintro d ⟨a, b⟩
    have p1 : HasDerivAt (fun d => π / 4 + d) 1 d := (hasDerivAt_id d).const_add _
    have p2 : HasDerivAt (fun d => π / 4 - d) (-1) d := (hasDerivAt_id d).const_sub _
    refine (((hasDerivAt_gf (by linarith) (by linarith)).comp d p1).add
      ((hasDerivAt_gf (by linarith) (by linarith)).comp d p2) |>.add ((hasDerivAt_pow 2 d).const_mul _)).congr_deriv ?_
    simp only [H1]; push_cast; ring
  have int : interior (Icc 0 (π / 4)) = Ioo 0 (π / 4) := interior_Icc
  have z0 : (0:ℝ) ∈ Icc 0 (π / 4) := ⟨le_rfl, by positivity⟩
  have a2 : AntitoneOn H2 (Icc 0 (π / 4)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun d _ => (dH2 d).continuousAt.continuousWithinAt)
      (fun d _ => (dH2 d).differentiableAt.differentiableWithinAt) fun d hd => ?_
    rw [int] at hd
    rw [(dH2 d).deriv]
    have := wave''_anti (s := (π / 4 - d) / 2) (t := (π / 4 + d) / 2) (by linarith [hd.2]) (by linarith [hd.1])
      (by linarith [hd.2])
    linarith
  have e2 : H2 0 = 0 := by
    simp only [H2, add_zero, sub_zero]
    unfold wave' gg
    rw [show π / 4 / 2 = π / 8 by ring, one_mul, one_mul]
    have := root_pos (cos (π / 8))
    field_simp; ring
  have a1 : AntitoneOn H1 (Icc 0 (π / 4)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun d _ => (dH1 d).continuousAt.continuousWithinAt)
      (fun d _ => (dH1 d).differentiableAt.differentiableWithinAt) fun d hd => ?_
    rw [int] at hd
    rw [(dH1 d).deriv, ← e2]
    exact a2 z0 ⟨hd.1.le, hd.2.le⟩ hd.1.le
  have e1 : H1 0 = 0 := by simp [H1]
  have cg : Continuous gf := by unfold gf; exact continuous_arccos.comp (by fun_prop)
  have a0 : AntitoneOn H (Icc 0 (π / 4)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (Continuous.continuousOn ?_)
      (fun d hd => ?_) fun d hd => ?_
    · exact ((cg.comp (by fun_prop)).add (cg.comp (by fun_prop))).add (by fun_prop)
    · rw [int] at hd; exact (dH d hd).differentiableAt.differentiableWithinAt
    · rw [int] at hd
      rw [(dH d hd).deriv, ← e1]
      exact a1 z0 ⟨hd.1.le, hd.2.le⟩ hd.1.le
  have := a0 z0 ⟨h0, h1⟩ h0
  have e0 : H 0 = 2 * gf (π / 4) := by simp only [H, add_zero, sub_zero]; ring
  rw [e0] at this; exact this

/-- **One end**: at most `A₀ - g d²`, at the angle `π/4 + d` from a mate. -/
theorem end_le {d : ℝ} (h1 : |d| ≤ π / 4) : ends 1 |cos (π / 4 + d)| |sin (π / 4 + d)| ≤ A0 - gg * d ^ 2 := by
  have hπ := pi_pos
  have hd := abs_le.1 h1
  have c0 : 0 ≤ cos (π / 4 + d) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have s0 : 0 ≤ sin (π / 4 + d) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have n4 : √(2 * (1 + (1:ℝ) ^ 2)) = 2 := by
    rw [show 2 * (1 + (1:ℝ) ^ 2) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have e : sin (π / 4 + d) = cos (π / 4 - d) := by rw [← cos_pi_div_two_sub]; ring_nf
  have a3 : gf (π / 2) = π / 3 := by
    unfold gf; rw [cos_pi_div_two, add_zero, ← cos_pi_div_three]; exact arccos_cos (by positivity) (by linarith)
  have E1 : ends 1 |cos (π / 4 + d)| |sin (π / 4 + d)| = (gf (π / 4 + d) + gf (π / 4 - d)) / π - 1 / 3 := by
    rw [abs_of_nonneg c0, abs_of_nonneg s0, ends, n4, one_mul, one_mul, e]; rfl
  have key : gf (π / 4 + d) + gf (π / 4 - d) + π * gg * d ^ 2 ≤ 2 * gf (π / 4) := by
    rcases le_total 0 d with h | h
    · exact gf_concave h hd.2
    · have := gf_concave (d := -d) (by linarith) (by linarith)
      rw [neg_sq, sub_neg_eq_add, ← sub_eq_add_neg] at this; linarith
  rw [E1, A0, gf_eq (by positivity) (by linarith), gf_eq (by positivity) (by linarith), a3]
  have : (gf (π / 4 + d) + gf (π / 4 - d)) / π ≤ (2 * gf (π / 4) - π * gg * d ^ 2) / π :=
    div_le_div_of_nonneg_right (by linarith) hπ.le
  have e' : (2 * gf (π / 4) - π * gg * d ^ 2) / π = 2 * (gf (π / 4) / π) - gg * d ^ 2 := by field_simp
  have e'' : π / 3 / π = 1 / 3 := by field_simp
  rw [e''] ; linarith

end TwoWinners
