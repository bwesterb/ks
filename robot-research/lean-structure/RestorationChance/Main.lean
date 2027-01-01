import RestorationChance.Two

/-! # The 48 signed permutations and the theorem -/

open TriangleRules FrameCover HoleLimits RestoredHoles MeasureTheory
open scoped InnerProductSpace ENNReal

namespace RestorationChance

/-- A signed permutation of the three rays of a frame. -/
abbrev Sp := Equiv.Perm (Fin 3) × (Fin 3 → Bool)
def sg (b : Bool) : ℝ := if b then -1 else 1
noncomputable def act (g : Sp) (e : Fin 3 → E) : Fin 3 → E := fun i => sg (g.2 i) • e (g.1 i)
/-- The determinant of the coordinates of a frame. -/
noncomputable def ori (e : Fin 3 → E) : ℝ := Matrix.det (Matrix.of fun i j => e j i)

theorem sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]
theorem sg_abs (b : Bool) : |sg b| = 1 := by rcases sg_cases b with h | h <;> simp [h]
theorem sg_sq (b : Bool) : sg b * sg b = 1 := by rcases sg_cases b with h | h <;> simp [h]

theorem coo_act (g : Sp) (e : Fin 3 → E) (y : E) (i : Fin 3) : coo (act g e) y i = sg (g.2 i) * coo e y (g.1 i) := by
  unfold coo act; rw [real_inner_smul_right]

theorem mx_le {c : Fin 3 → ℝ} {k : ℝ} : mx c ≤ k ↔ ∀ i, |c i| ≤ k := by
  unfold mx; rw [max_le_iff, max_le_iff, Fin.forall_fin_succ, Fin.forall_fin_two]; rfl

theorem abs_act (g : Sp) (e : Fin 3 → E) (y : E) (i : Fin 3) : |coo (act g e) y i| = |coo e y (g.1 i)| := by rw [coo_act, abs_mul, sg_abs, one_mul]

theorem mx_act (g : Sp) (e : Fin 3 → E) (y : E) : mx (coo (act g e) y) = mx (coo e y) := by
  refine le_antisymm (mx_le.2 fun i => ?_) (mx_le.2 fun i => ?_)
  · rw [abs_act]; exact mx_le.1 le_rfl _
  · have := mx_le.1 (le_refl (mx (coo (act g e) y))) (g.1.symm i)
    rwa [abs_act, Equiv.apply_symm_apply] at this

theorem nn_act (g : Sp) (e : Fin 3 → E) (y : E) : nn (coo (act g e) y) = nn (coo e y) := by
  have h : ∀ c : Fin 3 → ℝ, nn c = ∑ i, |c i| := fun c => by unfold nn; rw [Fin.sum_univ_three]
  rw [h, h]; simp only [abs_act]; exact Equiv.sum_comp g.1 fun i => |coo e y i|

theorem beats_act (g : Sp) (e : Fin 3 → E) {y x : E} (h : Beats (coo (act g e) y) (coo (act g e) x)) : Beats (coo e y) (coo e x) := by
  obtain ⟨⟨i, h1, h2⟩, h3⟩ := h
  rw [abs_act, mx_act] at h1 h2
  rw [nn_act, nn_act, mx_act, mx_act] at h3
  exact ⟨⟨g.1 i, h1, h2⟩, h3⟩

/-- The event does not depend on the order and the signs of the rays of the frame. -/
theorem evt_act (g : Sp) {e : Fin 3 → E} {X Y N : E} {a b : ℝ} (h : act g e ∈ Evt X Y N a b) : e ∈ Evt X Y N a b := by
  obtain ⟨i, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  have ne : ∀ j, j ≠ g.1 i → g.1.symm j ≠ i := fun j hj k => hj (by rw [← k, Equiv.apply_symm_apply])
  have ps : ∀ y, coo (act g e) y i * coo (act g e) N i = coo e y (g.1 i) * coo e N (g.1 i) := fun y => by
    rw [coo_act, coo_act]; linear_combination (coo e y (g.1 i) * coo e N (g.1 i)) * sg_sq (g.2 i)
  refine ⟨g.1 i, ⟨fun j hj => ?_, fun j hj => ?_⟩, ⟨by rw [← ps]; exact h3, by rw [← ps]; exact h4⟩, ⟨beats_act g e h5, beats_act g e h6⟩, fun t ht => ?_⟩
  · have := h1 _ (ne j hj); rwa [abs_act, abs_act, Equiv.apply_symm_apply] at this
  · have := h2 _ (ne j hj); rwa [abs_act, abs_act, Equiv.apply_symm_apply] at this
  · have := h7 t ht; rwa [abs_act, mx_act] at this

theorem act_on (g : Sp) (e : Fin 3 → E) (he : Orthonormal ℝ e) : Orthonormal ℝ (act g e) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · show ‖sg (g.2 i) • e (g.1 i)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, sg_abs, he.1, one_mul]
  · show ⟪sg (g.2 i) • e (g.1 i), sg (g.2 j) • e (g.1 j)⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, he.2 (g.1.injective.ne hij)]; simp

theorem act_map (g : Sp) (S : E ≃ₗᵢ[ℝ] E) (e : Fin 3 → E) : act g (fun i => S (e i)) = fun i => S (act g e i) := by
  ext1 i; show _ • S _ = S (_ • _); rw [map_smul]

theorem meas_act (g : Sp) : Measurable (act g) := by
  refine measurable_pi_iff.2 fun i => ?_
  show Measurable fun e : Fin 3 → E => sg (g.2 i) • e (g.1 i)
  fun_prop

theorem ori_map (S : E ≃ₗᵢ[ℝ] E) (d : LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = 1) (e : Fin 3 → E) : ori (fun i => S (e i)) = ori e := by
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h : ∀ f : Fin 3 → E, ori f = B.det f := fun f => by
    rw [Module.Basis.det_apply]; unfold ori; congr 1
  have k := B.det_comp (S.toLinearEquiv : E →ₗ[ℝ] E) e
  rw [d, one_mul] at k
  rw [h, h]; exact k

theorem meas_ori : Measurable ori := by
  have c : ∀ i j, Measurable fun e : Fin 3 → E => e j i := fun i j => by
    have : Continuous fun e : Fin 3 → E => e j i := by fun_prop
    exact this.measurable
  unfold ori; simp only [Matrix.det_fin_three, Matrix.of_apply]
  have := c 0 0; have := c 0 1; have := c 0 2; have := c 1 0; have := c 1 1; have := c 1 2; have := c 2 0; have := c 2 1; have := c 2 2
  fun_prop

/-- The coordinates of the axes form an orthogonal matrix; for a right-handed frame its third row is the vector product of the first two. -/
theorem frame_facts {f : Fin 3 → E} (hf : Orthonormal ℝ f) : ori f ≠ 0 ∧ (0 < ori f →
    f 0 2 = f 1 0 * f 2 1 - f 2 0 * f 1 1 ∧ f 1 2 = f 2 0 * f 0 1 - f 0 0 * f 2 1 ∧ f 2 2 = f 0 0 * f 1 1 - f 1 0 * f 0 1) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => f j i
  have h1 : M.transpose * M = 1 := by
    ext i j
    have := (orthonormal_iff_ite.1 hf) i j
    rw [PiLp.inner_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [M, mul_comm]
  have hd : M.det * M.det = 1 := by have := congrArg Matrix.det h1; rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have od : ori f = M.det := rfl
  refine ⟨fun h => by rw [od] at h; rw [h] at hd; simp at hd, fun h => ?_⟩
  rw [od] at h
  have d1 : M.det = 1 := by nlinarith
  have ad : M.adjugate = M.transpose := by
    have h2 : M * M.transpose = 1 := mul_eq_one_comm.1 h1
    calc M.adjugate = M.adjugate * (M * M.transpose) := by rw [h2, Matrix.mul_one]
      _ = M.transpose := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, d1, one_smul, Matrix.one_mul]
  have e : ∀ i, M.adjugate i 2 = f i 2 := fun i => by rw [ad]; rfl
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  rw [Matrix.adjugate_fin_three] at e0 e1 e2
  simp [M] at e0 e1 e2
  exact ⟨by linarith, by linarith, by linarith⟩

variable {a b : ℝ}

/-- A right-handed frame whose coordinates lie in the region is in the event. -/
theorem evt_of_Cs (ha : Real.pi / 18 ≤ a) (ha' : a ≤ Real.pi / 3) (hb : 0 < b) (hb' : b < Real.pi / 3) {f : Fin 3 → E} (hf : Orthonormal ℝ f) (o : 0 < ori f)
    (h : (co f (ax 0), co f (ax 1)) ∈ Cs a b) : f ∈ Evt (ax 0) (ax 1) (ax 2) a b := by
  obtain ⟨k0, k1, k2⟩ := (frame_facts hf).2 o
  have c : ∀ i j, coo f (ax j) i = f i j := fun i j => by unfold coo ax; simp [EuclideanSpace.inner_single_left]
  have c' : ∀ i j, co f (ax j) i = f i j := fun i j => c i j
  obtain ⟨x2, y2, nX, nY, o2, H⟩ := h
  simp only [c'] at x2 y2 H
  have nX2 : f 0 0 ^ 2 + f 1 0 ^ 2 + f 2 0 ^ 2 = 1 := by
    have : ‖co f (ax 0)‖ ^ 2 = 1 := by rw [nX]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at this; simpa only [c'] using this
  have nY2 : f 0 1 ^ 2 + f 1 1 ^ 2 + f 2 1 ^ 2 = 1 := by
    have : ‖co f (ax 1)‖ ^ 2 = 1 := by rw [nY]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at this; simpa only [c'] using this
  have o3 : f 0 0 * f 0 1 + f 1 0 * f 1 1 + f 2 0 * f 2 1 = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, c'] at o2
    simp at o2; linarith
  have q0 := H.p0.trans H.pq
  have rel := vrel (p := f 0 0 / f 2 0) (u := -(f 0 1) / f 2 1) q0
  have hv : vv (f 0 0 / f 2 0) (f 1 0 / f 2 0) (-(f 0 1) / f 2 1) = -(f 1 1) / f 2 1 := by
    refine mul_left_cancel₀ q0.ne' ?_
    have : f 0 0 / f 2 0 * (-(f 0 1) / f 2 1) + f 1 0 / f 2 0 * (-(f 1 1) / f 2 1) = 1 := by
      field_simp; linarith
    linarith
  have hR : (RR (f 0 0 / f 2 0) (f 1 0 / f 2 0))⁻¹ = f 2 0 := by
    have : 1 + (f 0 0 / f 2 0) ^ 2 + (f 1 0 / f 2 0) ^ 2 = ((f 2 0)⁻¹) ^ 2 := by field_simp; linarith
    unfold RR; rw [this, Real.sqrt_sq (by positivity), inv_inv]
  have hW : (WW (f 0 0 / f 2 0) (f 1 0 / f 2 0) (-(f 0 1) / f 2 1))⁻¹ = f 2 1 := by
    have : 1 + (-(f 0 1) / f 2 1) ^ 2 + (-(f 1 1) / f 2 1) ^ 2 = ((f 2 1)⁻¹) ^ 2 := by field_simp; linarith
    unfold WW; rw [hv, this, Real.sqrt_sq (by positivity), inv_inv]
  refine evt_of_region ha ha' hb hb' H ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [hR, hW, hv, c]
  · field_simp
  · field_simp
  · field_simp
  · field_simp
  · rw [k0]; field_simp; ring
  · rw [k1]; field_simp; ring
  · rw [k2]; field_simp; ring

/-- The part of the event that belongs to one signed permutation. -/
def Part (a b : ℝ) (g : Sp) : Set (Fin 3 → E) := {e | e ∈ {e | 0 < ori (act g e)} ∧ (co (act g e) (ax 0), co (act g e) (ax 1)) ∈ Cs a b}

theorem meas_D (g : Sp) : MeasurableSet {e : Fin 3 → E | 0 < ori (act g e)} := measurableSet_lt measurable_const (meas_ori.comp (meas_act g))

theorem meas_Part (a b : ℝ) (g : Sp) : MeasurableSet (Part a b g) := by
  have m : ∀ y : E, Measurable fun e => co (act g e) y := fun y => meas_co.comp ((meas_act g).prodMk measurable_const)
  exact (meas_D g).inter (((m _).prodMk (m _)) (meas_Cs a b))

/-- The parts are disjoint. -/
theorem part_disj (a b : ℝ) : Pairwise (Function.onFun Disjoint (Part a b)) := by
  have key : ∀ (g : Sp) (e : Fin 3 → E), e ∈ Part a b g → (∀ i, 0 < sg (g.2 i) * coo e (ax 0) (g.1 i)) ∧ |coo e (ax 0) (g.1 0)| < |coo e (ax 0) (g.1 1)| ∧ |coo e (ax 0) (g.1 1)| < |coo e (ax 0) (g.1 2)| := by
    rintro g e ⟨-, x2, -, -, -, -, H⟩
    have c : ∀ i, co (act g e) (ax 0) i = sg (g.2 i) * coo e (ax 0) (g.1 i) := fun i => coo_act g e _ i
    have q0 := H.p0.trans H.pq
    have p0 := H.p0; have pq := H.pq; have q1 := H.q1
    simp only at x2 p0 pq q1 q0
    have z0 : 0 < co (act g e) (ax 0) 0 := (div_pos_iff_of_pos_right x2).1 p0
    have z1 : 0 < co (act g e) (ax 0) 1 := (div_pos_iff_of_pos_right x2).1 q0
    have l1 := (div_lt_div_iff_of_pos_right x2).1 pq
    have l2 := (div_lt_one x2).1 q1
    rw [← abs_act, ← abs_act, ← abs_act]
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [← c]; fin_cases i
      · exact z0
      · exact z1
      · exact x2
    · show |co (act g e) (ax 0) 0| < |co (act g e) (ax 0) 1|
      rwa [abs_of_pos z0, abs_of_pos z1]
    · show |co (act g e) (ax 0) 1| < |co (act g e) (ax 0) 2|
      rwa [abs_of_pos z1, abs_of_pos x2]
  intro g g' n
  refine Set.disjoint_left.2 fun e h h' => n ?_
  obtain ⟨s, l1, l2⟩ := key g e h
  obtain ⟨s', l1', l2'⟩ := key g' e h'
  have perm : ∀ (σ τ : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ), r (σ 0) < r (σ 1) → r (σ 1) < r (σ 2) → r (τ 0) < r (τ 1) → r (τ 1) < r (τ 2) → σ = τ := by
    intro σ τ r h1 h2 h3 h4
    have mono : ∀ ρ : Equiv.Perm (Fin 3), r (ρ 0) < r (ρ 1) → r (ρ 1) < r (ρ 2) → StrictMono (r ∘ ρ) := fun ρ a b => by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i
      · exact a
      · exact b
    have := StrictMono.range_inj (mono σ h1 h2) (mono τ h3 h4)
    have e := this.1 (by rw [Set.range_comp, Set.range_comp, σ.surjective.range_eq, τ.surjective.range_eq])
    have inj : Function.Injective r := by
      have i := (mono σ h1 h2).injective
      intro x y hxy
      have := @i (σ.symm x) (σ.symm y) (by simpa using hxy)
      exact σ.symm.injective this
    exact Equiv.ext fun i => inj (congrFun e i)
  have e1 := perm g.1 g'.1 (fun i => |coo e (ax 0) i|) l1 l2 l1' l2'
  refine Prod.ext e1 (funext fun i => ?_)
  have h1 := s i; have h2 := s' i
  rw [← e1] at h2
  cases h3 : g.2 i <;> cases h4 : g'.2 i <;> simp [sg, h3, h4] at h1 h2 ⊢ <;> linarith

/-- Changing the sign of the first ray. -/
def flip (g : Sp) : Sp := (g.1, Function.update g.2 0 (!g.2 0))
theorem flip_flip (g : Sp) : flip (flip g) = g := by
  refine Prod.ext rfl ?_; simp [flip]
theorem ori_flip (g : Sp) (e : Fin 3 → E) : ori (act (flip g) e) = -ori (act g e) := by
  have h0 : ∀ j, act (flip g) e 0 j = -act g e 0 j := fun j => by
    show (sg (Function.update g.2 0 (!g.2 0) 0) • e (g.1 0)) j = -(sg (g.2 0) • e (g.1 0)) j
    rw [Function.update_self]; cases g.2 0 <;> simp [sg]
  have h1 : ∀ i j, i ≠ 0 → act (flip g) e i j = act g e i j := fun i j hi => by
    show (sg (Function.update g.2 0 (!g.2 0) i) • e (g.1 i)) j = (sg (g.2 i) • e (g.1 i)) j
    rw [Function.update_of_ne hi]
  unfold ori; simp only [Matrix.det_fin_three, Matrix.of_apply, h0, h1 1 _ (by decide), h1 2 _ (by decide)]; ring

/-- Half of the signed permutations make a given frame right-handed. -/
theorem sum_D {μ : Measure (Fin 3 → E)} (h : Uniform μ) : 24 ≤ ∑ g : Sp, μ {e | 0 < ori (act g e)} := by
  have := h.prob
  have pair : ∀ g, 1 ≤ μ {e | 0 < ori (act g e)} + μ {e | 0 < ori (act (flip g) e)} := fun g => by
    refine le_trans ?_ (measure_union_le _ _)
    rw [← measure_univ (μ := μ)]
    refine measure_mono_ae ?_
    filter_upwards [h.orthonormal] with e he _
    have := (frame_facts (act_on g e he)).1
    rcases lt_or_gt_of_ne this with k | k
    · right; show 0 < ori (act (flip g) e); rw [ori_flip]; linarith
    · left; exact k
  have s := Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset Sp)) => pair g
  have q : ∑ g : Sp, μ {e | 0 < ori (act (flip g) e)} = ∑ g : Sp, μ {e | 0 < ori (act g e)} :=
    Equiv.sum_comp (⟨flip, flip, flip_flip, flip_flip⟩ : Sp ≃ Sp) fun g => μ {e | 0 < ori (act g e)}
  rw [Finset.sum_add_distrib, q, Finset.sum_const, Finset.card_univ] at s
  have c : Fintype.card Sp = 48 := by simp [Sp, Fintype.card_perm, Nat.factorial]
  rw [c, ← two_mul] at s
  have : (2 : ℝ≥0∞) * 24 ≤ 2 * ∑ g : Sp, μ {e | 0 < ori (act g e)} := by refine le_trans (le_of_eq ?_) s; norm_num
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 this

/-- **The chance of the event is at least the integral of section 7.** -/
theorem integral_le {μ : Measure (Fin 3 → E)} (h : Uniform μ) (ha : Real.pi / 18 ≤ a) (ha' : a ≤ Real.pi / 3) (hb : 0 < b) (hb' : b < Real.pi / 3) :
    integral a b ≤ μ (Evt (ax 0) (ax 1) (ax 2) a b) := by
  have := h.prob
  have pi := Real.pi_pos
  have cover : ∑ g, μ (Part a b g) ≤ μ (Evt (ax 0) (ax 1) (ax 2) a b) := by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion (part_disj a b) (meas_Part a b)]
    refine measure_mono_ae ?_
    filter_upwards [h.orthonormal] with e he k
    obtain ⟨g, k1, k2⟩ := Set.mem_iUnion.1 k
    exact evt_act g (evt_of_Cs ha ha' hb hb' (act_on g e he) k1 k2)
  have pc : ∀ g, μ {e | 0 < ori (act g e)} * two (Ks a b) ≤ μ (Part a b g) * two Set.univ := fun g =>
    law2 h (meas_D g) (fun S d e => by show 0 < ori (act g fun i => S (e i)) ↔ 0 < ori (act g e); rw [act_map, ori_map S d]) (meas_act g) (act_on g) (act_map g) (meas_Cs a b)
      (fun z hz => ⟨hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1⟩)
  have s := Finset.sum_le_sum fun g (_ : g ∈ (Finset.univ : Finset Sp)) => pc g
  rw [← Finset.sum_mul, ← Finset.sum_mul] at s
  have t : 24 * (ENNReal.ofReal (2 * Real.pi ^ 2 / 27) * integral a b) ≤ μ (Evt (ax 0) (ax 1) (ax 2) a b) * two Set.univ :=
    (mul_le_mul' (sum_D h) (two_lower a b)).trans (s.trans (mul_le_mul' cover le_rfl))
  have u : two Set.univ = ENNReal.ofReal (16 * Real.pi ^ 2 / 9) := by
    have := ball_finite
    unfold two
    rw [← Set.univ_prod_univ, Measure.prod_prod, TenBases.ballMeasure_univ, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have w : 24 * ENNReal.ofReal (2 * Real.pi ^ 2 / 27) = ENNReal.ofReal (16 * Real.pi ^ 2 / 9) := by
    rw [show (24 : ℝ≥0∞) = ENNReal.ofReal 24 by simp, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [u, ← mul_assoc, w, mul_comm (μ _)] at t
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 t

/-- **Theorem (062d, sections 3 and 7).** -/
theorem chance {F : ℝ → ℝ → ℝ} (h : Lower F) : Chance F := fun _ hμ a b a1 a2 b1 b2 => (h a b a1 a2 b1 b2).trans (integral_le hμ a1 a2 b1 b2)

end RestorationChance
