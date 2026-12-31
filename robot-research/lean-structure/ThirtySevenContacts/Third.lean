import ThirtySevenContacts.Statement
import ThirtyFiveContacts.Range

/-! # Section 1: a winner has height at least `1/√3`; spinning switches between two choices -/

open Set MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThirtySevenContacts
open ThirtyFiveContacts
open Polygon (Frame)

lemma third_sq : (1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma third_pos : 0 < 1 / √3 := by positivity
lemma third_gt : 7 / 16 < 1 / √3 := by
  by_contra h
  have := pow_le_pow_left₀ third_pos.le (not_lt.1 h) 2
  rw [third_sq] at this; norm_num at this
lemma third_lt : 1 / √3 < 1 := by
  by_contra h
  have := pow_le_pow_left₀ zero_le_one (not_lt.1 h) 2
  rw [third_sq] at this; norm_num at this

/-- **At the height `1/√3` the higher mate scores at least as much**, at every spin. -/
theorem edge {ρ : ℝ} (hρ : ρ ∈ Icc 0 (Real.pi / 4)) (φ : ℝ) :
    1 / √3 + ε * Real.cos φ ≤ √(1 - (1 / √3) ^ 2) * Real.cos ρ + ε * Real.cos (φ + 6 * v (1 / √3) ρ) := by
  have hπ := Real.pi_pos
  have t0 := third_pos
  have t2 := third_sq
  obtain ⟨R, hR, e1, e2⟩ := v_polar (r := ρ) t0.ne'
  set t := 1 / √3
  set w := v t ρ
  have s0 : 0 ≤ Real.sin ρ := Real.sin_nonneg_of_nonneg_of_le_pi hρ.1 (by linarith [hρ.2])
  have c0 : √2 / 2 ≤ Real.cos ρ := by
    rw [← Real.cos_pi_div_four]; exact Real.cos_le_cos_of_nonneg_of_le_pi hρ.1 (by linarith) hρ.2
  have c1 := Real.cos_le_one ρ
  have cs := Real.sin_sq_add_cos_sq ρ
  set c := Real.cos ρ
  set s := Real.sin ρ
  have q2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have q0 : 0 < √2 := by positivity
  have q1 : √2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have L : √(1 - t ^ 2) = √2 * t := by
    rw [t2, ← Real.sqrt_sq (mul_pos q0 t0).le, mul_pow, q2, t2]; norm_num
  have R2 : R ^ 2 = (1 + 2 * s ^ 2) / 3 := by
    have := Real.sin_sq_add_cos_sq w
    have k : (t * c) ^ 2 + s ^ 2 = R ^ 2 := by rw [e1, e2]; linear_combination R ^ 2 * this
    rw [← k, mul_pow, t2]; linear_combination (1 / 3) * cs
  have g : 0 ≤ √2 * c - 1 := by nlinarith
  have g2 : (√2 * c - 1) * (√2 * c + 1) = 1 - 2 * s ^ 2 := by linear_combination c ^ 2 * q2 + 2 * cs
  -- the triple angle
  have s3 : R ^ 3 * Real.sin (3 * w) = s * (1 - 2 * s ^ 2) := by
    rw [Real.sin_three_mul, show R ^ 3 * (3 * Real.sin w - 4 * Real.sin w ^ 3) = 3 * R ^ 2 * (R * Real.sin w) - 4 * (R * Real.sin w) ^ 3 by ring,
      ← e2, R2]; ring
  have R3 : 0 < R ^ 3 := by positivity
  have s3' : 0 ≤ Real.sin (3 * w) := by
    have : 0 ≤ R ^ 3 * Real.sin (3 * w) := by rw [s3, ← g2]; exact mul_nonneg s0 (mul_nonneg g (by nlinarith))
    exact nonneg_of_mul_nonneg_right this R3
  -- `s ≤ √(2/27) (1+2s²)^(3/2)`
  have am : s ^ 2 / 6 ≤ (t * R ^ 3) ^ 2 := by
    rw [mul_pow, t2, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, R2]
    nlinarith [mul_nonneg (sq_nonneg (4 * s ^ 2 - 1)) (add_nonneg zero_le_one (sq_nonneg s)), sq_nonneg s, sq_nonneg (4 * s ^ 2 - 1)]
  have key : 2 * ε * s * (√2 * c + 1) ≤ t * R ^ 3 := by
    have a : 2 * ε * s * (√2 * c + 1) ≤ 0.3912 * s := by
      unfold ε
      have : √2 * c + 1 ≤ 2.4143 := by nlinarith
      nlinarith
    refine a.trans (le_of_sq_le_sq ?_ (by positivity))
    refine le_trans ?_ am
    nlinarith [sq_nonneg s]
  have main : 2 * ε * Real.sin (3 * w) ≤ t * (√2 * c - 1) := by
    refine le_of_mul_le_mul_left ?_ R3
    calc R ^ 3 * (2 * ε * Real.sin (3 * w)) = 2 * ε * (R ^ 3 * Real.sin (3 * w)) := by ring
      _ = 2 * ε * s * (√2 * c + 1) * (√2 * c - 1) := by rw [s3, ← g2]; ring
      _ ≤ t * R ^ 3 * (√2 * c - 1) := mul_le_mul_of_nonneg_right key g
      _ = _ := by ring
  have dif : Real.cos φ - Real.cos (φ + 6 * w) ≤ 2 * Real.sin (3 * w) := by
    rw [Real.cos_sub_cos, show (φ + (φ + 6 * w)) / 2 = φ + 3 * w by ring, show (φ - (φ + 6 * w)) / 2 = -(3 * w) by ring, Real.sin_neg]
    nlinarith [Real.sin_le_one (φ + 3 * w)]
  have := mul_le_mul_of_nonneg_left dif ε_pos.le
  rw [L]; linarith

/-- **Strict monotonicity** of the advantage of the tested ray over a mate. -/
theorem gain {t₁ t₂ ρ : ℝ} (h1 : 3 * ε < t₁) (h2 : t₁ < t₂) (h3 : t₂ ≤ 1) (hr : ρ ∈ Icc 0 (Real.pi / 2)) (φ : ℝ) :
    √(1 - t₂ ^ 2) * Real.cos ρ + ε * Real.cos (φ + 6 * v t₂ ρ) - t₂ < √(1 - t₁ ^ 2) * Real.cos ρ + ε * Real.cos (φ + 6 * v t₁ ρ) - t₁ := by
  have e0 := ε_pos
  have t0 : 0 < t₁ := by linarith
  have k1 : 0 ≤ Real.cos ρ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩
  have L : √(1 - t₂ ^ 2) ≤ √(1 - t₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  obtain ⟨q1, q2⟩ := v_diff t0 h2.le hr
  have a1 := (le_abs_self _).trans (Real.abs_cos_sub_cos_le (φ + 6 * v t₂ ρ) (φ + 6 * v t₁ ρ))
  rw [show φ + 6 * v t₂ ρ - (φ + 6 * v t₁ ρ) = -(6 * (v t₁ ρ - v t₂ ρ)) by ring, abs_neg, abs_of_nonneg (by linarith)] at a1
  have bd : ε * (6 * ((t₂ - t₁) / (2 * t₁))) < t₂ - t₁ := by
    rw [show ε * (6 * ((t₂ - t₁) / (2 * t₁))) = 3 * ε / t₁ * (t₂ - t₁) by field_simp; ring]
    exact mul_lt_of_lt_one_left (by linarith) ((div_lt_one t0).2 h1)
  have a2 := mul_le_mul_of_nonneg_left (a1.trans (mul_le_mul_of_nonneg_left q2 (by norm_num : (0:ℝ) ≤ 6))) e0.le
  have a3 := mul_le_mul_of_nonneg_right L k1
  linarith

/-- **Below `1/√3` the higher mate scores strictly more**, at every spin. -/
theorem beats {t ρ : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / √3) (hρ : ρ ∈ Icc 0 (Real.pi / 4)) (φ : ℝ) :
    t + ε * Real.cos φ < √(1 - t ^ 2) * Real.cos ρ + ε * Real.cos (φ + 6 * v t ρ) := by
  have hπ := Real.pi_pos
  by_cases h : 7 / 16 < t
  · have := gain (t₁ := t) (ρ := ρ) (by unfold ε; linarith) h1 third_lt.le ⟨hρ.1, by linarith [hρ.2]⟩ φ
    have := edge hρ φ
    linarith
  · have h := not_lt.1 h
    have c0 : √2 / 2 ≤ Real.cos ρ := by
      rw [← Real.cos_pi_div_four]; exact Real.cos_le_cos_of_nonneg_of_le_pi hρ.1 (by linarith) hρ.2
    have q0 : 0 < √2 := by positivity
    have L2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    have L0 := Real.sqrt_nonneg (1 - t ^ 2)
    have k : 0.63 ≤ √(1 - t ^ 2) * (√2 / 2) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, L2, div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    have := mul_le_mul_of_nonneg_left c0 L0
    have b1 := Real.neg_one_le_cos (φ + 6 * v t ρ)
    have b2 := Real.cos_le_one φ
    unfold ε; linarith

theorem winner_high : WinnerHigh := by
  intro t ψ r h0 h1 hr ⟨g1, g2⟩
  by_contra hc
  have hc := not_le.1 hc
  rcases le_total r (Real.pi / 4) with q | q
  · have := beats h0 hc ⟨hr.1, q⟩ ψ; linarith
  · have := beats h0 hc (ρ := Real.pi / 2 - r) ⟨by linarith [hr.2], by linarith⟩ (-ψ)
    rw [Real.cos_neg, Real.cos_pi_div_two_sub, show -ψ + 6 * v t (Real.pi / 2 - r) = -(ψ - 6 * v t (Real.pi / 2 - r)) by ring, Real.cos_neg] at this
    linarith

/-! ### In a frame -/

lemma beaten_pos {a m n p q : E} (h : Frame n a m) (np : ‖p‖ = 1) (pn : 0 < ⟪p, n⟫_ℝ) (pa : 0 < ⟪p, a⟫_ℝ) (pm : 0 < ⟪p, m⟫_ℝ)
    (lt : ⟪p, n⟫_ℝ < 1 / √3) (hq : perp p q ≠ 0) : score p q n < score p q a ∨ score p q n < score p q m := by
  have hπ := Real.pi_pos
  have nm := h.norm_sq p
  rw [np] at nm
  have ht : ⟪p, n⟫_ℝ ∈ Ioo (0:ℝ) 1 := ⟨pn, lt.trans third_lt⟩
  have ex := frame_expand h p
  set t := ⟪p, n⟫_ℝ
  obtain ⟨L0, L2⟩ := root ht
  set w : ℂ := ⟨⟪p, a⟫_ℝ, ⟪p, m⟫_ℝ⟩ with hw
  have nw : ‖w‖ = √(1 - t ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg w), Complex.sq_norm, Complex.normSq_apply]; congr 1; simp only [hw]; linarith
  set s := Complex.arg w with hs
  have e1 : ⟪p, a⟫_ℝ = √(1 - t ^ 2) * Real.cos s := by rw [← nw]; exact (Complex.norm_mul_cos_arg w).symm
  have e2 : ⟪p, m⟫_ℝ = √(1 - t ^ 2) * Real.sin s := by rw [← nw]; exact (Complex.norm_mul_sin_arg w).symm
  have hsm : s ∈ Icc 0 (Real.pi / 2) := ⟨Complex.arg_nonneg_iff.2 pm.le, (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 pa.le)).2⟩
  have ep : p = pnt n a m t s := by unfold pnt; rw [← e1, ← e2]; exact ex
  have F := frame_at h ht s
  rw [← ep] at F
  set W : ℂ := ⟨⟪q, ax2 n a m t s⟫_ℝ, ⟪q, ax3 a m s⟫_ℝ⟩ with hW
  have W0 : 0 < ‖W‖ := norm_pos_iff.2 fun h0 => hq (by
    have h1 : ⟪q, ax2 n a m t s⟫_ℝ = 0 := congrArg Complex.re h0
    have h2 : ⟪q, ax3 a m s⟫_ℝ = 0 := congrArg Complex.im h0
    have := frame_expand F q
    rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at this
    unfold perp; rw [np, real_inner_comm q p]; nth_rw 1 [this]; simp)
  have qb : ⟪q, ax2 n a m t s⟫_ℝ = ‖W‖ * Real.cos (Complex.arg W) := (Complex.norm_mul_cos_arg W).symm
  have qc : ⟪q, ax3 a m s⟫_ℝ = ‖W‖ * Real.sin (Complex.arg W) := (Complex.norm_mul_sin_arg W).symm
  set θ := Complex.arg W
  have sn := score_x h ht W0 qb qc
  have sa := score_mx h ht W0 qb qc 0
  have sm := score_mx h ht W0 qb qc (Real.pi / 2)
  rw [show mx a m 0 = a by unfold mx; simp] at sa
  rw [show mx a m (Real.pi / 2) = m by unfold mx; simp] at sm
  rw [← ep] at sn sa sm
  rw [sn, sa, sm]
  set ψ := -(6 * θ)
  have c0 : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hsm.1], hsm.2⟩
  have s0 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hsm.1 (by linarith [hsm.2])
  unfold mate
  rcases le_total s (Real.pi / 4) with k | k
  · left
    have := beats pn.le lt ⟨hsm.1, k⟩ (-ψ)
    obtain ⟨R, hR, a1, a2⟩ := v_polar (r := s) pn.ne'
    obtain ⟨R', hR', b1, b2⟩ := v_polar (r := 0 - s) pn.ne'
    rw [zero_sub, Real.cos_neg] at b1
    rw [zero_sub, Real.sin_neg] at b2
    rw [zero_sub, Real.cos_neg s, abs_of_nonneg c0, pol (α := v t (-s)) (β := -v t s) hR'.ne' hR.ne' (by rw [Real.cos_neg]; linarith) (by rw [Real.sin_neg]; linarith),
      show ψ + 6 * -v t s = -(-ψ + 6 * v t s) by ring, Real.cos_neg (-ψ + 6 * v t s)]
    rwa [Real.cos_neg ψ] at this
  · right
    have := beats pn.le lt (ρ := Real.pi / 2 - s) ⟨by linarith [hsm.2], by linarith⟩ ψ
    rw [abs_of_nonneg (by rw [Real.cos_pi_div_two_sub]; exact s0)]
    exact this

/-- **A ray lower than `1/√3` is beaten by one of its two mates**, at every spin. -/
theorem beaten {a m n p q : E} (h : Frame a m n) (np : ‖p‖ = 1) (pa : ⟪p, a⟫_ℝ ≠ 0) (pm : ⟪p, m⟫_ℝ ≠ 0) (pn : ⟪p, n⟫_ℝ ≠ 0)
    (lt : |⟪p, n⟫_ℝ| < 1 / √3) (hq : perp p q ≠ 0) : score p q n < score p q a ∨ score p q n < score p q m := by
  have sgn : ∀ {u : E}, ⟪p, u⟫_ℝ ≠ 0 → ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ⟪p, c • u⟫_ℝ = |⟪p, u⟫_ℝ| := fun {u} hu => by
    rcases lt_or_gt_of_ne hu with k | k
    · exact ⟨-1, .inr rfl, by rw [inner_smul_right, abs_of_neg k]; ring⟩
    · exact ⟨1, .inl rfl, by rw [inner_smul_right, abs_of_pos k]; ring⟩
  obtain ⟨c₁, h1, e1⟩ := sgn pa
  obtain ⟨c₂, h2, e2⟩ := sgn pm
  obtain ⟨c₃, h3, e3⟩ := sgn pn
  have n1 : ∀ {c : ℝ}, (c = 1 ∨ c = -1) → c ≠ 0 ∧ |c| = 1 := by rintro c (rfl | rfl) <;> norm_num
  have F : Frame (c₃ • n) (c₁ • a) (c₂ • m) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, (n1 h3).2, h.nc, one_mul]
    · rw [norm_smul, Real.norm_eq_abs, (n1 h1).2, h.na, one_mul]
    · rw [norm_smul, Real.norm_eq_abs, (n1 h2).2, h.nb, one_mul]
    · rw [real_inner_smul_left, inner_smul_right, real_inner_comm, h.ac]; ring
    · rw [real_inner_smul_left, inner_smul_right, real_inner_comm, h.bc]; ring
    · rw [real_inner_smul_left, inner_smul_right, h.ab]; ring
  have := beaten_pos (q := q) F np (by rw [e3]; exact abs_pos.2 pn) (by rw [e1]; exact abs_pos.2 pa) (by rw [e2]; exact abs_pos.2 pm)
    (by rw [e3]; exact lt) hq
  rwa [score_smul (n1 h1).1, score_smul (n1 h2).1, score_smul (n1 h3).1] at this

/-- The azimuth of `u` in the frame `p, e, f`. -/
lemma planar {p e f u : E} (F : Frame p e f) (nu : ‖u‖ = 1) (hu : perp p u ≠ 0) :
    ∃ δ : ℝ, ∀ θ : ℝ, score p (Real.cos θ • e + Real.sin θ • f) u = |⟪p, u⟫_ℝ| + ε * Real.cos (6 * (δ - θ)) := by
  set W : ℂ := ⟨⟪u, e⟫_ℝ, ⟪u, f⟫_ℝ⟩ with hW
  have W0 : 0 < ‖W‖ := norm_pos_iff.2 fun h0 => hu (by
    have h1 : ⟪u, e⟫_ℝ = 0 := congrArg Complex.re h0
    have h2 : ⟪u, f⟫_ℝ = 0 := congrArg Complex.im h0
    have := frame_expand F u
    rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at this
    unfold perp; rw [F.na, real_inner_comm u p]; nth_rw 1 [this]; simp)
  refine ⟨Complex.arg W, fun θ => score_planar F nu W0 one_pos (Complex.norm_mul_cos_arg W).symm (Complex.norm_mul_sin_arg W).symm ?_ ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, Polygon.inner_self_one F.nb, real_inner_comm, F.bc]; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, Polygon.inner_self_one F.nc, F.bc]; ring

lemma perp_ne {p u w : E} (hu : ⟪u, w⟫_ℝ = 0) (hw : ⟪p, w⟫_ℝ ≠ 0) (u0 : u ≠ 0) : perp p u ≠ 0 := fun h => by
  have k := perp_eq_zero h
  rw [k, real_inner_smul_left] at hu
  rw [(mul_eq_zero.1 hu).resolve_right hw, zero_smul] at k
  exact u0 k

theorem two_choices : TwoChoices := by
  intro a m n p e f h F pa pm pn lt
  obtain ⟨α, hα⟩ := planar F h.na (perp_ne h.ab pm (frame_ne h))
  obtain ⟨μ, hμ⟩ := planar F h.nb (perp_ne ((real_inner_comm a m).trans h.ab) pa (by rintro rfl; have := h.nb; simp at this))
  set W : ℂ := ⟨ε * (Real.cos (6 * α) - Real.cos (6 * μ)), ε * (Real.sin (6 * α) - Real.sin (6 * μ))⟩ with hW
  refine ⟨|⟪p, a⟫_ℝ| - |⟪p, m⟫_ℝ|, ‖W‖, Complex.arg W, fun θ => ?_⟩
  have hq : perp p (Real.cos θ • e + Real.sin θ • f) ≠ 0 := fun h0 => by
    have k := perp_eq_zero h0
    have o : ⟪p, Real.cos θ • e + Real.sin θ • f⟫_ℝ = 0 := by rw [inner_add_right, inner_smul_right, inner_smul_right, F.ab, F.ac]; ring
    rw [o, zero_div, zero_smul] at k
    have k1 := congrArg (fun w => ⟪w, e⟫_ℝ) k
    have k2 := congrArg (fun w => ⟪w, f⟫_ℝ) k
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, Polygon.inner_self_one F.nb, Polygon.inner_self_one F.nc, F.bc,
      (real_inner_comm e f).trans F.bc] at k1 k2
    have := Real.sin_sq_add_cos_sq θ
    rw [show Real.cos θ = 0 by linarith, show Real.sin θ = 0 by linarith] at this
    norm_num at this
  have b := beaten h F.na pa pm pn lt hq
  intro g
  have d : g a - g m = |⟪p, a⟫_ℝ| - |⟪p, m⟫_ℝ| + ‖W‖ * Real.cos (6 * θ - Complex.arg W) := by
    simp only [g]
    rw [hα, hμ, Real.cos_sub (6 * θ), show ‖W‖ * (Real.cos (6 * θ) * Real.cos (Complex.arg W) + Real.sin (6 * θ) * Real.sin (Complex.arg W)) =
      Real.cos (6 * θ) * (‖W‖ * Real.cos (Complex.arg W)) + Real.sin (6 * θ) * (‖W‖ * Real.sin (Complex.arg W)) by ring,
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, mul_sub, mul_sub, Real.cos_sub, Real.cos_sub]
    simp only [hW]; ring
  change g n < g a ∨ g n < g m at b
  rw [← d]
  refine ⟨⟨fun k => by linarith [k.1], fun k => ⟨by linarith, ?_⟩⟩, ⟨fun k => by linarith [k.1], fun k => ⟨by linarith, ?_⟩⟩, fun k => ?_⟩
  · rcases b with b | b <;> linarith
  · rcases b with b | b <;> linarith
  · rcases b with b | b <;> linarith [k.1, k.2]

theorem almost_every_pole : AlmostEveryPole := by
  intro a m n h
  have N : ∀ {w : E}, w ≠ 0 → ∀ᵐ p ∂PatternRule.dir, ⟪p, w⟫_ℝ ≠ 0 := fun {w} hw => by rw [ae_iff]; simpa using plane_null hw
  have m0 : m ≠ 0 := by rintro rfl; have := h.nb; simp at this
  have n0 : n ≠ 0 := by rintro rfl; have := h.nc; simp at this
  have d1 : a - m ≠ 0 := fun k => by
    have := h.ab; rw [sub_eq_zero.1 k, Polygon.inner_self_one h.nb] at this; norm_num at this
  have d2 : a + m ≠ 0 := fun k => by
    have := h.ab; rw [eq_neg_of_add_eq_zero_left k, inner_neg_left, Polygon.inner_self_one h.nb] at this; norm_num at this
  filter_upwards [N (frame_ne h), N m0, N n0, N d1, N d2] with p h1 h2 h3 h4 h5
  refine ⟨⟨h1, h2, h3⟩, ?_⟩
  by_contra! hc
  obtain ⟨g1, g2, g3⟩ := hc
  have nm := h.norm_sq p
  have k0 : 0 ≤ ‖p‖ / √3 := by positivity
  have sq : (‖p‖ / √3) ^ 2 = ‖p‖ ^ 2 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have q1 := pow_le_pow_left₀ k0 g1 2
  have q2 := pow_le_pow_left₀ k0 g2 2
  have q3 := pow_le_pow_left₀ k0 g3 2
  rw [sq_abs, sq] at q1 q2 q3
  have : ⟪p, a⟫_ℝ ^ 2 = ⟪p, m⟫_ℝ ^ 2 := by linarith
  rw [inner_sub_right] at h4
  rw [inner_add_right] at h5
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with k | k
  · exact h4 (by linarith)
  · exact h5 (by linarith)

end ThirtySevenContacts
