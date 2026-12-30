import TwoWinners.Sharp

/-! # Both constants of the angular theorem are sharp: the limit -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
open TriangleRules (E)

namespace TwoWinners

open Polygon (Frame sg inner_self_one)
open StarBases (sh sh_mono sh_nonneg)
open WeightedWinners (One mside wave wave' hasDerivAt_wave root_pos)
open PatternRule (dir dir_real)

theorem half_nonneg {θ s : ℝ} (h : Half θ s) : 0 ≤ Real.cos θ ∧ 0 ≤ Real.sin θ := by
  have w : 0 < √2 * rS s := mul_pos (by positivity) (rS_pos _)
  have h1 := rE_nonneg h.low h.up; have h2 := rC_nonneg h.low h.up
  rw [← h.sin] at h1; rw [← h.cos] at h2
  exact ⟨nonneg_of_mul_nonneg_right h2 w, nonneg_of_mul_nonneg_right h1 w⟩

theorem to_loss {a b c : E} {θ φ : ℝ} (h1 : 0 ≤ Real.cos θ) (h2 : 0 ≤ Real.sin θ)
    (h3 : 0 ≤ Real.cos φ) (h4 : 0 ≤ Real.sin φ) {p : E} (p1 : 0 ≤ ⟪p, a⟫_ℝ) (p2 : 0 ≤ ⟪p, b⟫_ℝ) (p3 : 0 ≤ ⟪p, c⟫_ℝ)
    (h : ⟪p, a⟫_ℝ ^ 2 < ⟪p, b⟫_ℝ ^ 2 ∧ p ∈ WA a b c θ ∧ p ∉ WA b a c φ) : p ∈ Loss a b c θ φ := by
  obtain ⟨g1, ⟨g2, -⟩, g3⟩ := h
  have ab : ⟪p, a⟫_ℝ < ⟪p, b⟫_ℝ := lt_of_pow_lt_pow_left₀ 2 p2 g1
  have a1 : ⟪p, b⟫_ℝ * Real.cos θ + ⟪p, c⟫_ℝ * Real.sin θ < ⟪p, a⟫_ℝ := lt_of_pow_lt_pow_left₀ 2 p1 g2
  refine ⟨p1, p2, p3, ab.le, a1.le, ?_⟩
  by_contra hn
  have hn := not_le.1 hn
  refine g3 ⟨?_, ?_⟩
  · refine sq_lt_sq.2 ?_
    rw [abs_of_nonneg p2]
    refine abs_lt.2 ⟨?_, hn⟩
    have := mul_nonneg p1 h3; have := mul_nonneg p3 h4; linarith
  · refine sq_lt_sq.2 ?_
    rw [abs_of_nonneg p2]
    have s1 := mul_nonneg p1 (show 0 ≤ 1 - Real.sin φ by linarith [Real.sin_le_one φ])
    have c1 := mul_nonneg p3 (show 0 ≤ 1 - Real.cos φ by linarith [Real.cos_le_one φ])
    have c2 := mul_nonneg p3 h3
    have a0 := mul_nonneg p1 h4
    have cs : 1 ≤ Real.cos θ + Real.sin θ := by
      nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg h1 h2]
    have cb : ⟪p, c⟫_ℝ < ⟪p, b⟫_ℝ := by
      by_contra hh
      have hh := not_lt.1 hh
      have := mul_le_mul_of_nonneg_right hh h2
      have := mul_le_mul_of_nonneg_left cs p2
      linarith
    exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem sgn (x : ℝ) : ∃ i, 0 ≤ sg i * x := by
  rcases le_total 0 x with h | h
  · exact ⟨true, by simpa [sg] using h⟩
  · exact ⟨false, by simpa [sg] using h⟩

/-- The loss for `θ = π/4 + d`, `φ = π/4`, from above. -/
theorem JJ_le {a b c : E} (F : Frame a b c) {d : ℝ} (d0 : 0 < d) (d1 : d < Real.pi / 4) :
    dir.real (JJ a b c (Real.pi / 4 + d) (Real.pi / 4 + 0)) ≤
      4 * (Real.tan (d / 2) ^ 2 * (RR (Real.tan (d / 2)) 0 + RR 0 (-Real.tan (d / 2)))) := by
  set s := Real.tan (d / 2) with hs
  have hπ := Real.pi_pos
  have s0 : 0 < s := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have g1 := q_gt
  have tan_sg : ∀ i j : Bool, Real.tan (sg i * sg j * d / 2) = sg i * sg j * s := by
    intro i j
    have : Real.tan (-d / 2) = -s := by rw [neg_div, Real.tan_neg]
    cases i <;> cases j <;> simp [sg, this, hs]
  have ab : ∀ i j : Bool, |sg i * sg j * d| ≤ Real.pi / 4 := by
    intro i j; have : |sg i * sg j * d| = |d| := by cases i <;> cases j <;> simp [sg]
    rw [this, abs_of_pos d0]; exact d1.le
  have Hs : ∀ i j, Half (Real.pi / 4 + sg i * sg j * d) (sg i * sg j * s) := fun i j => by
    rw [← tan_sg]; exact half_tan (ab i j)
  have H0 : ∀ i j, Half (Real.pi / 4 + sg i * sg j * 0) 0 := fun i j => by
    have := half_tan (d := sg i * sg j * 0) (by simp; positivity)
    simpa using this
  have s1 : s < √2 - 1 := by
    -- strictly: otherwise `cos (π/4 + d) = 0`
    have H := half_tan (d := d) (by rw [abs_of_pos d0]; exact d1.le)
    have c0 : 0 < Real.cos (Real.pi / 4 + d) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have : 0 < rC s := by rw [hs, ← H.cos]; exact mul_pos (mul_pos (by positivity) (rS_pos _)) c0
    unfold rC at this; have := q2; nlinarith
  have bd : ∀ i j : Bool, -(√2 - 1) < sg i * sg j * s ∧ sg i * sg j * s < √2 - 1 ∧ sg i * sg j * s ≠ 0 := by
    intro i j; cases i <;> cases j <;> simp only [sg, ite_true, ite_false, Bool.false_eq_true] <;>
      refine ⟨by linarith, by linarith, ?_⟩ <;> first | (apply ne_of_gt; linarith) | (apply ne_of_lt; linarith)
  let Q : Bool × Bool × Bool → Set E := fun q =>
    Loss (sg q.1 • a) (sg q.2.1 • b) (sg q.2.2 • c) (Real.pi / 4 + sg q.2.1 * sg q.2.2 * d) (Real.pi / 4 + sg q.1 * sg q.2.2 * 0) ∪
      Loss (sg q.2.1 • b) (sg q.1 • a) (sg q.2.2 • c) (Real.pi / 4 + sg q.1 * sg q.2.2 * 0) (Real.pi / 4 + sg q.2.1 * sg q.2.2 * d)
  have sub : JJ a b c (Real.pi / 4 + d) (Real.pi / 4 + 0) ⊆ ⋃ q ∈ (Finset.univ : Finset (Bool × Bool × Bool)), Q q := by
    intro p hp
    obtain ⟨i, hi⟩ := sgn ⟪p, a⟫_ℝ
    obtain ⟨j, hj⟩ := sgn ⟪p, b⟫_ℝ
    obtain ⟨k, hk⟩ := sgn ⟪p, c⟫_ℝ
    rw [← inner_smul_right] at hi hj hk
    rw [← JJ_sign a b c d 0 i j k] at hp
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    refine ⟨(i, j, k), ?_⟩
    have n1 := half_nonneg (Hs j k); have n2 := half_nonneg (H0 i k)
    rcases hp with h | h
    · exact Or.inl (to_loss n1.1 n1.2 n2.1 n2.2 hi hj hk h)
    · exact Or.inr (to_loss n2.1 n2.2 n1.1 n1.2 hj hi hk h)
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have each : ∀ q : Bool × Bool × Bool, dir.real (Q q) ≤
      (if 0 < sg q.2.1 * sg q.2.2 * s then (sg q.2.1 * sg q.2.2 * s - 0) ^ 2 * RR (sg q.2.1 * sg q.2.2 * s) 0 else 0) +
      (if sg q.2.1 * sg q.2.2 * s < 0 then (0 - sg q.2.1 * sg q.2.2 * s) ^ 2 * RR 0 (sg q.2.1 * sg q.2.2 * s) else 0) := by
    rintro ⟨i, j, k⟩
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [dir_real]
      exact loss_le (frame_sign F i j k) (Hs j k) (H0 i k) (bd j k).1 (bd j k).2.1 (by linarith) (by linarith) (bd j k).2.2
    · have G := frame_sign F i j k
      have F' : Frame (sg j • b) (sg i • a) (sg k • c) := ⟨G.nb, G.na, G.nc, by rw [real_inner_comm]; exact G.ab, G.bc, G.ac⟩
      rw [dir_real]
      exact loss_le F' (H0 i k) (Hs j k) (by linarith) (by linarith) (bd j k).1 (bd j k).2.1 (bd j k).2.2.symm
  refine (Finset.sum_le_sum fun q _ => each q).trans (le_of_eq ?_)
  have n0 : ¬(0 < -s) := by linarith
  have n1 : ¬(s < 0) := by linarith
  have n2 : -s < 0 := by linarith
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sg, ite_true, ite_false, Bool.false_eq_true,
    one_mul, mul_one, neg_mul, mul_neg, neg_neg, s0, n0, n1, n2]
  ring

/-- **What the price says** for `α = π/4 + d` (or `π/4 - d`), `β = π/4`. -/
theorem price_at {A K : ℝ} (hp : ContactPrice A K) {d : ℝ} (d0 : 0 < d) (d1 : d < Real.pi / 4) :
    2 * A0 + (gf (Real.pi / 4 + d) + gf (Real.pi / 4 - d) - 2 * gf (Real.pi / 4)) / Real.pi -
      4 * (Real.tan (d / 2) ^ 2 * (RR (Real.tan (d / 2)) 0 + RR 0 (-Real.tan (d / 2)))) + K * Real.sin (2 * d) ^ 2 ≤ 2 * A := by
  have hπ := Real.pi_pos
  let a : E := EuclideanSpace.single 0 1
  let b : E := EuclideanSpace.single 1 1
  let c : E := EuclideanSpace.single 2 1
  have F : Frame a b c := by constructor <;> simp [a, b, c, EuclideanSpace.inner_single_left]
  -- mates of a first ray at the angle `θ` from the second one
  have mk : ∀ (a b c : E) (_ : Frame a b c) (θ : ℝ), Frame a (Real.cos θ • b + Real.sin θ • c) (Real.sin θ • b - Real.cos θ • c) ∧
      Win a (Real.cos θ • b + Real.sin θ • c) (Real.sin θ • b - Real.cos θ • c) = WA a b c θ ∧
      b = Real.cos θ • (Real.cos θ • b + Real.sin θ • c) + Real.sin θ • (Real.sin θ • b - Real.cos θ • c) ∧
      ⟪b, Real.cos θ • b + Real.sin θ • c⟫_ℝ = Real.cos θ := by
    intro a b c F θ
    have bb := inner_self_one F.nb
    have cc := inner_self_one F.nc
    have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.bc
    have sq := Real.sin_sq_add_cos_sq θ
    have nrm : ∀ v : E, ⟪v, v⟫_ℝ = 1 → ‖v‖ = 1 := fun v h => by
      rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg v]
    refine ⟨⟨F.na, nrm _ ?_, nrm _ ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, bb, cc, F.bc, cb]
      linear_combination sq
    · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right, bb, cc, F.bc, cb]
      linear_combination sq
    · simp only [inner_add_right, inner_smul_right, F.ab, F.ac]; ring
    · simp only [inner_sub_right, inner_smul_right, F.ab, F.ac]; ring
    · simp only [inner_add_left, inner_sub_right, real_inner_smul_left, inner_smul_right, bb, cc, F.bc, cb]; ring
    · ext p
      simp only [Win, WA, mem_ofPred_eq, inner_add_right, inner_sub_right, inner_smul_right, mul_comm (Real.cos θ),
        mul_comm (Real.sin θ)]
    · have : Real.cos θ • (Real.cos θ • b + Real.sin θ • c) + Real.sin θ • (Real.sin θ • b - Real.cos θ • c) =
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) • b := by module
      rw [this, sq, one_smul]
    · simp only [inner_add_right, inner_smul_right, bb, F.bc]; ring
  have F' : Frame b a c := ⟨F.nb, F.na, F.nc, by rw [real_inner_comm]; exact F.ab, F.bc, F.ac⟩
  obtain ⟨f1, w1, e1, i1⟩ := mk a b c F (Real.pi / 4 + d)
  obtain ⟨f2, w2, e2, i2⟩ := mk b a c F' (Real.pi / 4 + 0)
  have P := hp _ _ _ _ _ _ f1 f2 F.ab
  rw [i1, i2, w1, w2] at P
  have pos : ∀ d, 0 ≤ d → d < Real.pi / 4 → 0 < Real.cos (Real.pi / 4 + d) ∧ 0 < Real.sin (Real.pi / 4 + d) := fun d h h' =>
    ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  obtain ⟨c1, s1⟩ := pos d d0.le d1
  obtain ⟨c2, s2⟩ := pos 0 le_rfl (by positivity)
  have O1 := one_end_ge f1 c1 s1 (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _)
  have O2 := one_end_ge f2 c2 s2 (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _)
  rw [← e1] at O1; rw [← e2] at O2
  set M1 := Real.cos (Real.pi / 4 + d) • b + Real.sin (Real.pi / 4 + d) • c
  set N1 := Real.sin (Real.pi / 4 + d) • b - Real.cos (Real.pi / 4 + d) • c
  set M2 := Real.cos (Real.pi / 4 + 0) • a + Real.sin (Real.pi / 4 + 0) • c
  set N2 := Real.sin (Real.pi / 4 + 0) • a - Real.cos (Real.pi / 4 + 0) • c
  have mO : ∀ a m n b : E, MeasurableSet (One a m n b 1) := fun a m n b => by
    unfold WeightedWinners.One; simp only [ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop)))
  have dis : Disjoint (One a M1 N1 b 1) (One b M2 N2 a 1) := by
    refine disjoint_left.2 fun p h h' => ?_
    have h1 := h.2.2; have h2 := h'.2.2
    rw [one_pow, one_mul] at h1 h2; linarith
  have sub : One a M1 N1 b 1 ∪ One b M2 N2 a 1 ⊆ (WA a b c (Real.pi / 4 + d) ∩ WA b a c (Real.pi / 4 + 0)) ∪
      JJ a b c (Real.pi / 4 + d) (Real.pi / 4 + 0) := by
    rintro p (h | h)
    · have h1 : p ∈ WA a b c (Real.pi / 4 + d) := by rw [← w1]; exact ⟨h.1, h.2.1⟩
      have h3 := h.2.2; rw [one_pow, one_mul] at h3
      by_cases h2 : p ∈ WA b a c (Real.pi / 4 + 0)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h3, h1, h2⟩)
    · have h1 : p ∈ WA b a c (Real.pi / 4 + 0) := by rw [← w2]; exact ⟨h.1, h.2.1⟩
      have h3 := h.2.2; rw [one_pow, one_mul] at h3
      by_cases h2 : p ∈ WA a b c (Real.pi / 4 + d)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr ⟨h3, h1, h2⟩)
  have T := (measureReal_mono (μ := dir) sub).trans (measureReal_union_le _ _)
  rw [measureReal_union dis (mO _ _ _ _)] at T
  have J := JJ_le F d0 d1
  have n4 : √(2 * (1 + (1:ℝ) ^ 2)) = 2 := by
    rw [show 2 * (1 + (1:ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have en : ∀ d, ends 1 (Real.cos (Real.pi / 4 + d)) (Real.sin (Real.pi / 4 + d)) =
      (gf (Real.pi / 4 + d) + gf (Real.pi / 4 - d)) / Real.pi - 1 / 3 := by
    intro d
    have e : Real.sin (Real.pi / 4 + d) = Real.cos (Real.pi / 4 - d) := by rw [← Real.cos_pi_div_two_sub]; ring_nf
    rw [ends, n4, one_mul, one_mul, e]; rfl
  have a3 : gf (Real.pi / 2) = Real.pi / 3 := by
    unfold gf; rw [Real.cos_pi_div_two, add_zero, ← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith)
  have A1 : A0 = 2 * (gf (Real.pi / 4) / Real.pi) - 1 / 3 := by
    rw [A0, gf_eq (by positivity) (by linarith), gf_eq (by positivity) (by linarith), a3]
    congr 1; field_simp
  have en1 := en d; have en2 := en 0
  rw [add_div] at en1; rw [add_zero, sub_zero, add_div] at en2
  rw [add_zero] at O2 T J P
  have cq : 2 * Real.cos (Real.pi / 4) ^ 2 = 1 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have cs : (1 - 2 * Real.cos (Real.pi / 4 + d) ^ 2) ^ 2 = Real.sin (2 * d) ^ 2 := by
    have : 1 - 2 * Real.cos (Real.pi / 4 + d) ^ 2 = Real.sin (2 * d) := by
      have := Real.cos_two_mul (Real.pi / 4 + d)
      rw [show 2 * (Real.pi / 4 + d) = 2 * d + Real.pi / 2 by ring, Real.cos_add_pi_div_two] at this
      linarith
    rw [this]
  rw [cs, cq] at P
  rw [sub_div, add_div, A1, mul_div_assoc]
  linarith

/-! ### The limit -/

theorem gf_limit : Tendsto (fun d => (gf (Real.pi / 4 + d) + gf (Real.pi / 4 - d) - 2 * gf (Real.pi / 4)) / d ^ 2)
    (𝓝[>] 0) (𝓝 (-(Real.pi * gg))) := by
  have hπ := Real.pi_pos
  let H1 : ℝ → ℝ := fun d => wave 1 ((Real.pi / 4 + d) / 2) - wave 1 ((Real.pi / 4 - d) / 2)
  have lp : ∀ d, HasDerivAt (fun d => (Real.pi / 4 + d) / 2) (1 / 2) d := fun d =>
    ((hasDerivAt_id d).const_add (Real.pi / 4)).div_const 2
  have lm : ∀ d, HasDerivAt (fun d => (Real.pi / 4 - d) / 2) (-1 / 2) d := fun d =>
    ((hasDerivAt_id d).const_sub (Real.pi / 4)).div_const 2
  have ev : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 (Real.pi / 4) := Ioo_mem_nhdsGT (by positivity)
  have cg : Continuous gf := by unfold gf; exact Real.continuous_arccos.comp (by fun_prop)
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := H1) (g' := fun d => 2 * d) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ev] with d hd
    have p1 : HasDerivAt (fun d => Real.pi / 4 + d) 1 d := (hasDerivAt_id d).const_add _
    have p2 : HasDerivAt (fun d => Real.pi / 4 - d) (-1) d := (hasDerivAt_id d).const_sub _
    refine (((hasDerivAt_gf (by linarith [hd.1]) (by linarith [hd.2])).comp d p1).add
      ((hasDerivAt_gf (by linarith [hd.2]) (by linarith [hd.1])).comp d p2) |>.sub_const _).congr_deriv ?_
    simp only [H1]; ring
  · filter_upwards with d
    exact (hasDerivAt_pow 2 d).congr_deriv (by push_cast; ring)
  · filter_upwards [ev] with d hd; exact mul_ne_zero two_ne_zero hd.1.ne'
  · have : ContinuousAt (fun d => gf (Real.pi / 4 + d) + gf (Real.pi / 4 - d) - 2 * gf (Real.pi / 4)) 0 :=
      (((cg.comp (by fun_prop)).add (cg.comp (by fun_prop))).sub continuous_const).continuousAt
    have h := this.tendsto
    simp only [add_zero, sub_zero] at h
    rw [show gf (Real.pi / 4) + gf (Real.pi / 4) - 2 * gf (Real.pi / 4) = 0 by ring] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have : ContinuousAt (fun d : ℝ => d ^ 2) 0 := by fun_prop
    have h := this.tendsto
    rw [zero_pow two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have dH : HasDerivAt H1 (wave' 1 (Real.pi / 8)) 0 := by
      refine (((hasDerivAt_wave 1 _).comp 0 (lp 0)).sub ((hasDerivAt_wave 1 _).comp 0 (lm 0))).congr_deriv ?_
      rw [add_zero, sub_zero, show Real.pi / 4 / 2 = Real.pi / 8 by ring]; ring
    have h := (hasDerivAt_iff_tendsto_slope_zero.1 dH).mono_left (nhdsWithin_mono 0 (fun x (hx : 0 < x) => hx.ne'))
    have z : H1 0 = 0 := by simp [H1]
    simp only [zero_add, z, sub_zero, smul_eq_mul] at h
    have h2 := h.div_const 2
    have e : wave' 1 (Real.pi / 8) / 2 = -(Real.pi * gg) := by
      unfold wave' gg; rw [one_mul]
      have := root_pos (Real.cos (Real.pi / 8))
      field_simp
    rw [e] at h2
    refine h2.congr fun d => ?_
    rw [inv_mul_eq_div, div_div, mul_comm d 2]

set_option maxHeartbeats 1000000 in
/-- **Both constants are sharp.** -/
theorem sharp : SharpTheorem := by
  have hπ := Real.pi_pos
  have g1 := q_gt; have g2 := q_lt
  have r0 := rm_pos
  have ev : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 (Real.pi / 4) := Ioo_mem_nhdsGT (by positivity)
  have dT : HasDerivAt (fun d => Real.tan (d / 2)) (1 / 2) 0 := by
    have h : HasDerivAt Real.tan (1 / Real.cos ((0:ℝ) / 2) ^ 2) ((0:ℝ) / 2) := Real.hasDerivAt_tan (by simp)
    have k := h.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).div_const 2)
    exact k.congr_deriv (by simp)
  have tT : Tendsto (fun d => Real.tan (d / 2)) (𝓝[>] 0) (𝓝 0) := by
    have := dT.continuousAt.tendsto; simp only [zero_div, Real.tan_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have sl : ∀ (f : ℝ → ℝ) (f' : ℝ), HasDerivAt f f' 0 → f 0 = 0 → Tendsto (fun d => f d / d) (𝓝[>] 0) (𝓝 f') := by
    intro f f' h h0
    have h := (hasDerivAt_iff_tendsto_slope_zero.1 h).mono_left (nhdsWithin_mono 0 (fun x (hx : 0 < x) => hx.ne'))
    simp only [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div] at h; exact h
  have sT := sl _ _ dT (by simp)
  have dS : HasDerivAt (fun d => Real.sin (2 * d)) 2 0 := by
    have h := (Real.hasDerivAt_sin (2 * 0)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_mul 2)
    exact h.congr_deriv (by simp)
  have sS := sl _ _ dS (by simp)
  -- the density at the corner
  have R0 : RR 0 0 = (10 * √2 - 14) / (2 * (Real.pi * rm ^ 3)) := by
    have e6 : rm ^ 2 = 5 - 2 * √2 := by rw [pow_two]; exact rm_sq
    have hA : 5 - 2 * √2 - (√2 - 1) * 0 = rm ^ 2 := by rw [e6]; ring
    have hC : cx 0 0 + cy 0 0 + (√2 - 1) * cz 0 0 = (√2 + 1) * rm ^ 2 := by
      rw [e6]; unfold cx cy cz rE rC rS; linear_combination 2 * q2
    have e : RR 0 0 = 8 * ((√2 - 1) * (√2 - 1)) * rm ^ 3 / (8 * Real.pi * (rm ^ 2 * rm ^ 2 * ((√2 + 1) * rm ^ 2))) := by
      rw [RR, hA, hC, add_zero]
    rw [e]
    have : 0 < √2 + 1 := by linarith
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-64 * (Real.pi * rm ^ 6)) * q2
  have cR : ContinuousAt (fun p : ℝ × ℝ => RR p.1 p.2) (0, 0) := by
    unfold RR cx cy cz rE rC rS
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp only [mul_zero, sub_zero, add_zero, mul_one]
    have : 0 < 5 - 2 * √2 := by linarith
    have : 0 < √2 - 1 := by linarith
    have : 0 < √2 + 1 + (√2 + 1) + (√2 - 1) * (2 - 1) := by linarith
    positivity
  have R1 : Tendsto (fun d => RR (Real.tan (d / 2)) 0) (𝓝[>] 0) (𝓝 (RR 0 0)) :=
    cR.tendsto.comp (tT.prodMk_nhds tendsto_const_nhds)
  have R2 : Tendsto (fun d => RR 0 (-Real.tan (d / 2))) (𝓝[>] 0) (𝓝 (RR 0 0)) := by
    have : Tendsto (fun d => -Real.tan (d / 2)) (𝓝[>] 0) (𝓝 0) := by simpa using tT.neg
    exact cR.tendsto.comp ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds this)
  -- everything divided by `d²`
  have L : ∀ K, Tendsto (fun d => (gf (Real.pi / 4 + d) + gf (Real.pi / 4 - d) - 2 * gf (Real.pi / 4)) / d ^ 2 / Real.pi -
      4 * ((Real.tan (d / 2) / d) ^ 2 * (RR (Real.tan (d / 2)) 0 + RR 0 (-Real.tan (d / 2)))) +
        K * (Real.sin (2 * d) / d) ^ 2) (𝓝[>] 0) (𝓝 (4 * (K - KK))) := by
    intro K
    have h := ((gf_limit.div_const Real.pi).sub (((sT.pow 2).mul (R1.add R2)).const_mul 4)).add ((sS.pow 2).const_mul K)
    convert h using 2
    have k := KK_eq
    rw [R0, mul_sub, k, neg_div, mul_div_assoc, gg_eq]
    field_simp; ring
  have ineq : ∀ A K, ContactPrice A K → ∀ᶠ d in 𝓝[>] (0:ℝ),
      ((gf (Real.pi / 4 + d) + gf (Real.pi / 4 - d) - 2 * gf (Real.pi / 4)) / d ^ 2 / Real.pi -
      4 * ((Real.tan (d / 2) / d) ^ 2 * (RR (Real.tan (d / 2)) 0 + RR 0 (-Real.tan (d / 2)))) +
        K * (Real.sin (2 * d) / d) ^ 2) * d ^ 2 ≤ 2 * A - 2 * A0 := by
    intro A K hp
    filter_upwards [ev] with d hd
    have := price_at hp hd.1 hd.2
    have d0 := hd.1.ne'
    have e : ((gf (Real.pi / 4 + d) + gf (Real.pi / 4 - d) - 2 * gf (Real.pi / 4)) / d ^ 2 / Real.pi -
      4 * ((Real.tan (d / 2) / d) ^ 2 * (RR (Real.tan (d / 2)) 0 + RR 0 (-Real.tan (d / 2)))) +
        K * (Real.sin (2 * d) / d) ^ 2) * d ^ 2 =
        (gf (Real.pi / 4 + d) + gf (Real.pi / 4 - d) - 2 * gf (Real.pi / 4)) / Real.pi -
      4 * (Real.tan (d / 2) ^ 2 * (RR (Real.tan (d / 2)) 0 + RR 0 (-Real.tan (d / 2)))) + K * Real.sin (2 * d) ^ 2 := by
      field_simp
    rw [e]; linarith
  constructor
  · intro A K hp
    have t2 : Tendsto (fun d : ℝ => d ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : ContinuousAt (fun d : ℝ => d ^ 2) 0 := by fun_prop
      have h := this.tendsto; rw [zero_pow two_ne_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have := le_of_tendsto ((L K).mul t2) (ineq A K hp)
    rw [mul_zero] at this; linarith
  · intro K hp
    have : 4 * (K - KK) ≤ 0 := by
      refine le_of_tendsto (L K) ?_
      filter_upwards [ineq A0 K hp, ev] with d h hd
      rw [sub_self] at h
      exact nonpos_of_mul_nonpos_left h (pow_pos hd.1 2)
    linarith

end TwoWinners
