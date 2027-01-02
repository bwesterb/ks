import RotatingSectors.Statement
import RotatingSectors.Numbers
import RotatingSectors.Circle

/-! # Rotating sectors (math-model 107zk): main theorems

READ THIS.  `theorem107zk`, `random`, `fourteen`, `prescribed`, `test`.  No hypothesis. -/

open scoped InnerProductSpace
open TriangleRules Finset Filter Topology
open Real (exp log cos tan sin arccos)

namespace RotatingSectors

/-! ### A frame with first vector `u` -/

theorem exists_normal (u v : E) : ∃ n : E, ‖n‖ = 1 ∧ ⟪u, n⟫_ℝ = 0 ∧ ⟪v, n⟫_ℝ = 0 := by
  classical
  let S := Submodule.span ℝ (({u, v} : Finset E) : Set E)
  have h1 : Module.finrank ℝ S ≤ 2 := (finrank_span_finset_le_card _).trans Finset.card_le_two
  have h2 := S.finrank_add_finrank_orthogonal
  have h3 : Module.finrank ℝ E = 3 := by simp [E]
  have h4 : Sᗮ ≠ ⊥ := fun h => by rw [h, finrank_bot] at h2; omega
  obtain ⟨n, hn, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
  have a := hn u (Submodule.subset_span (by simp)); have b := hn v (Submodule.subset_span (by simp))
  exact ⟨‖n‖⁻¹ • n, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)], by rw [real_inner_smul_right, a, mul_zero], by rw [real_inner_smul_right, b, mul_zero]⟩

theorem frame {u : E} (h : ‖u‖ = 1) : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ e 0 = u := by
  obtain ⟨p, p1, up, -⟩ := exists_normal u u
  obtain ⟨q, q1, uq, pq⟩ := exists_normal u p
  refine ⟨![u, p, q], ⟨fun i => by fin_cases i <;> assumption, fun i j ij => ?_⟩, rfl⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact up | exact uq | exact pq | (rw [real_inner_comm]; first | exact up | exact uq | exact pq)

/-! ### One height -/

/-- Height, radius and azimuth of a unit vector with positive first coordinate: two such vectors at a right angle. -/
structure Coord (h r a : ℝ) : Prop where
  h0 : 0 < h
  r0 : 0 ≤ r
  one : h ^ 2 + r ^ 2 = 1

/-- The fraction for a ray with height `h` and radius `r`. -/
noncomputable def fr (h r θ : ℝ) : ℝ := if r = 0 then 1 else frac (log (h / r)) θ

/-- The lower bound for `p` times the fraction. -/
noncomputable def low (h r s : ℝ) : ℝ := if r = 0 then 2 * s else kk (log (h / r)) s

theorem fr_mem {h r θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < Real.pi / 2) : 0 ≤ fr h r θ ∧ fr h r θ ≤ 1 := by
  unfold fr; split_ifs; exacts [⟨zero_le_one, le_rfl⟩, ⟨frac_nonneg _ _, frac_le_one h0 h1⟩]

theorem low_le {h r θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < Real.pi / 2) : low h r (sig θ) ≤ pp θ * fr h r θ := by
  unfold low fr; split_ifs; exacts [by rw [mul_one]; exact two_sig_le h0 h1, kk_le h0 h1]

theorem low_cont (h r : ℝ) : Continuous (low h r) := by unfold low; split_ifs; exacts [by fun_prop, kk_cont _]

/-- **A forbidden pair is never selected together.** -/
theorem apart {h r a h' r' a' θ : ℝ} (A : Coord h r a) (A' : Coord h' r' a') (o : h * h' + r * r' * cos (a - a') = 0) (h0 : 0 ≤ θ) (h1 : θ < Real.pi / 2) {φ : UnitAddCircle}
    (i : φ ∈ Metric.ball ((a / (2 * Real.pi) : ℝ) : UnitAddCircle) (fr h r θ / 2)) (i' : φ ∈ Metric.ball ((a' / (2 * Real.pi) : ℝ) : UnitAddCircle) (fr h' r' θ / 2)) : False := by
  have hh := mul_pos A.h0 A'.h0
  have r1 : r ≠ 0 := fun k => by rw [k] at o; simp at o; rcases o with q | q; exacts [A.h0.ne' q, A'.h0.ne' q]
  have r2 : r' ≠ 0 := fun k => by rw [k] at o; simp at o; rcases o with q | q; exacts [A.h0.ne' q, A'.h0.ne' q]
  have p1 := A.r0.lt_of_ne' r1; have p2 := A'.r0.lt_of_ne' r2
  have f1 : 0 < fr h r θ := by have := Metric.pos_of_mem_ball i; linarith
  have f2 : 0 < fr h' r' θ := by have := Metric.pos_of_mem_ball i'; linarith
  obtain ⟨d1, d2⟩ := cos_dist a a'
  have t : ‖((a / (2 * Real.pi) : ℝ) : UnitAddCircle) - ((a' / (2 * Real.pi) : ℝ) : UnitAddCircle)‖ < fr h r θ / 2 + fr h' r' θ / 2 := by
    rw [← dist_eq_norm]
    exact (dist_triangle _ φ _).trans_lt (add_lt_add (by rw [dist_comm]; exact i) i')
  have e : cos (a - a') = -exp (log (h / r) + log (h' / r')) := by
    rw [Real.exp_add, Real.exp_log (div_pos A.h0 p1), Real.exp_log (div_pos A'.h0 p2)]; field_simp; linarith
  have := far h0 h1 (norm_nonneg _) d1 (d2.trans e) (by unfold fr at f1; rwa [ite_eq_right r1] at f1) (by unfold fr at f2; rwa [ite_eq_right r2] at f2)
  unfold fr at t; rw [ite_eq_right r1, ite_eq_right r2] at t; linarith

/-! ### The mixture -/

/-- The mass of one ray up to the height `S`. -/
theorem low_int {h r a S : ℝ} (A : Coord h r a) (S0 : 0 ≤ S) (hS : |log (h / r)| ≤ S) : ∫ s in (0 : ℝ)..S, low h r s * g2 s ≥ h ^ 2 + 2 * ((S + |log (h / r)|) * g1 S - g S) := by
  have g1n := g1_neg S; have gp := g_pos S
  have a0 := abs_nonneg (log (h / r))
  unfold low; split_ifs with k
  · rw [int_two, g_zero]
    have : h ^ 2 = 1 := by have := A.one; rw [k] at this; linarith
    nlinarith
  · have rp := A.r0.lt_of_ne' k
    obtain ⟨b1, b2⟩ := abs_le.1 hS
    rw [int_kk b2 (by linarith)]
    have e : 1 - g (log (h / r)) = h ^ 2 := by
      unfold g; rw [two_mul, Real.exp_add, Real.exp_log (div_pos A.h0 rp)]
      have := A.one; have : r ^ 2 + h ^ 2 ≠ 0 := by rw [add_comm, this]; norm_num
      have h2 : 1 + h / r * (h / r) = 1 / r ^ 2 := by field_simp; linarith [A.one]
      rw [h2, one_div_one_div]; linarith [A.one]
    have le := le_abs_self (log (h / r))
    rw [e]; nlinarith

theorem err_tendsto (c : ℝ) : Tendsto (fun S => 2 * ((S + c) * g1 S - g S)) atTop (𝓝 0) := by
  have e1 : Tendsto (fun S : ℝ => S * exp (-S)) atTop (𝓝 0) := by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have e2 : Tendsto (fun S : ℝ => exp (-S)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have up : Tendsto (fun S : ℝ => 4 * (S * exp (-S)) + (4 * |c| + 2) * exp (-S)) atTop (𝓝 0) := by simpa using (e1.const_mul 4).add (e2.const_mul (4 * |c| + 2))
  refine squeeze_zero_norm' ?_ up
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hS
  have x1 : 1 ≤ exp S := Real.one_le_exp hS
  have xp := Real.exp_pos S
  have x2 : exp (2 * S) = exp S * exp S := by rw [two_mul, Real.exp_add]
  have n : exp (-S) = 1 / exp S := by rw [Real.exp_neg, one_div]
  have g1b : |g1 S| ≤ 2 * exp (-S) := by
    unfold g1; rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity), x2, n, mul_one_div, div_le_div_iff₀ (by positivity) xp]
    nlinarith [mul_pos xp xp, mul_pos (mul_pos xp xp) xp]
  have gb : |g S| ≤ exp (-S) := by
    rw [abs_of_pos (g_pos S)]; unfold g; rw [x2, n]; exact one_div_le_one_div_of_le xp (by nlinarith)
  have q : |S + c| ≤ S + |c| := (abs_add_le _ _).trans (by rw [abs_of_nonneg hS])
  rw [Real.norm_eq_abs, abs_mul, abs_two]
  have m := mul_le_mul q g1b (abs_nonneg _) (by positivity)
  have t := abs_sub (( S + c) * g1 S) (g S)
  rw [abs_mul] at t
  nlinarith

theorem sig_large (B : ℝ) : ∃ Θ, 0 ≤ Θ ∧ Θ < Real.pi / 2 ∧ B ≤ sig Θ := by
  have a := arccos_lt_pi_div_two_of (exp (-(2 * |B|))) (Real.exp_pos _)
  refine ⟨arccos (exp (-(2 * |B|))), Real.arccos_nonneg _, a, ?_⟩
  have := sig_ge (Real.arccos_nonneg _) a
  rw [Real.cos_arccos (by linarith [Real.exp_pos (-(2 * |B|))]) (Real.exp_le_one_iff.2 (by have := abs_nonneg B; linarith)), Real.log_exp] at this
  have := le_abs_self B; linarith
where arccos_lt_pi_div_two_of (y : ℝ) (h : 0 < y) : arccos y < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 h

/-- **The weighted theorem for coordinates.** -/
theorem coords {ι : Type} [Fintype ι] (h r a w : ι → ℝ) (A : ∀ i, Coord (h i) (r i) (a i)) (w0 : ∀ i, 0 ≤ w i) (α : ℝ)
    (ind : ∀ S : Finset ι, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → h i * h j + r i * r j * cos (a i - a j) ≠ 0) → ∑ i ∈ S, w i ≤ α) : ∑ i, w i * h i ^ 2 ≤ 7463 / 6400 * α := by
  have α0 : 0 ≤ α := by have := ind ∅ (by simp); simpa using this
  have one : ∀ θ, 0 ≤ θ → θ < Real.pi / 2 → ∑ i, w i * fr (h i) (r i) θ ≤ α := fun θ h0 h1 =>
    average (fun i => ((a i / (2 * Real.pi) : ℝ) : UnitAddCircle)) _ w α (fun i => (fr_mem h0 h1).1) (fun i => (fr_mem h0 h1).2) fun φ S hS => ind S fun i hi j hj _ o => apart (A i) (A j) o h0 h1 (hS i hi) (hS j hj)
  have pt : ∀ Θ, 0 ≤ Θ → Θ < Real.pi / 2 → (∀ i, |log (h i / r i)| ≤ sig Θ) → ∑ i, w i * (h i ^ 2 + 2 * ((sig Θ + |log (h i / r i)|) * g1 (sig Θ) - g (sig Θ))) ≤ 7463 / 6400 * α := fun Θ h0 h1 big => by
    have cm := mm_cont h1
    have cl : ∀ i, ContinuousOn (fun θ => low (h i) (r i) (sig θ) * mm θ) (Set.Icc 0 Θ) := fun i => ((low_cont _ _).comp_continuousOn (contOn h1).1).mul cm
    have il : ∀ i, IntervalIntegrable (fun θ => w i * (low (h i) (r i) (sig θ) * mm θ)) MeasureTheory.volume 0 Θ := fun i => by
      have := continuousOn_const.mul (cl i) (f := fun _ => w i); rw [← Set.uIcc_of_le h0] at this; exact this.intervalIntegrable
    have ip : IntervalIntegrable (fun θ => α * (pp θ * mm θ)) MeasureTheory.volume 0 Θ := by
      have := continuousOn_const.mul ((contOn h1).2.2.mul cm) (f := fun _ => α); rw [← Set.uIcc_of_le h0] at this; exact this.intervalIntegrable
    have step : ∫ θ in (0 : ℝ)..Θ, ∑ i, w i * (low (h i) (r i) (sig θ) * mm θ) ≤ ∫ θ in (0 : ℝ)..Θ, α * (pp θ * mm θ) := by
      refine intervalIntegral.integral_mono_on h0 (by convert IntervalIntegrable.sum univ fun i _ => il i using 1; ext θ; simp) ip fun θ hθ => ?_
      have t1 := lt_of_le_of_lt hθ.2 h1
      have m0 := mm_nonneg hθ.1 t1
      have p0 : 0 ≤ pp θ := mul_nonneg Real.pi_pos.le (tan_nonneg' hθ.1 t1)
      calc ∑ i, w i * (low (h i) (r i) (sig θ) * mm θ) ≤ ∑ i, w i * (pp θ * fr (h i) (r i) θ * mm θ) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (low_le hθ.1 t1) m0) (w0 i)
        _ = (∑ i, w i * fr (h i) (r i) θ) * (pp θ * mm θ) := by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (one θ hθ.1 t1) (mul_nonneg p0 m0)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun i _ => il i] at step
    have up := mul_le_mul_of_nonneg_left (mass_le h0 h1) α0
    refine le_trans (sum_le_sum fun i _ => ?_) (step.trans (up.trans (le_of_eq (mul_comm _ _))))
    rw [intervalIntegral.integral_const_mul, change (low_cont _ _) h0 h1]
    exact mul_le_mul_of_nonneg_left (low_int (A i) (sig_nonneg h0 h1) (big i)) (w0 i)
  -- the limit
  have lim : Tendsto (fun S => ∑ i, w i * (h i ^ 2 + 2 * ((S + |log (h i / r i)|) * g1 S - g S))) atTop (𝓝 (∑ i, w i * (h i ^ 2 + 0))) :=
    tendsto_finset_sum _ fun i _ => (tendsto_const_nhds.add (err_tendsto _)).const_mul _
  simp only [add_zero] at lim
  by_contra no
  have ev := (lim.eventually (lt_mem_nhds (not_le.1 no))).and (eventually_all.2 fun i => eventually_ge_atTop |log (h i / r i)|)
  obtain ⟨B, hB⟩ := eventually_atTop.1 ev
  obtain ⟨Θ, h0, h1, l⟩ := sig_large B
  obtain ⟨b1, b2⟩ := hB _ l
  exact absurd (pt Θ h0 h1 b2) (not_le.2 b1)

/-! ### The theorems -/

/-- Coordinates of a vector not orthogonal to the unit vector `u`, after normalising and orienting it. -/
theorem exists_coord {u : E} {e : Fin 3 → E} (he : Orthonormal ℝ e) (e0 : e 0 = u) {y : E} (y0 : y ≠ 0) (uy : ⟪u, y⟫_ℝ ≠ 0) :
    ∃ (c h r a : ℝ), c ≠ 0 ∧ Coord h r a ∧ h ^ 2 = proj u y ∧ ⟪e 0, c • y⟫_ℝ = h ∧ ⟪e 1, c • y⟫_ℝ = r * cos a ∧ ⟪e 2, c • y⟫_ℝ = r * sin a := by
  have n0 := norm_pos_iff.2 y0
  have u1 : ‖u‖ = 1 := by rw [← e0]; exact he.1 0
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * ⟪u, y⟫_ℝ := by
    rcases lt_or_gt_of_ne uy with k | k
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  set c : ℝ := σ * ‖y‖⁻¹ with hc
  have σ0 : σ ≠ 0 := fun k => by rw [k] at s1; norm_num at s1
  set z : ℂ := ⟨⟪e 1, c • y⟫_ℝ, ⟪e 2, c • y⟫_ℝ⟩ with hz
  have nrm : ⟪c • y, c • y⟫_ℝ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hc]; field_simp; exact s1
  have hh : ⟪e 0, c • y⟫_ℝ = σ * ⟪u, y⟫_ℝ / ‖y‖ := by rw [e0, real_inner_smul_right, hc]; ring
  refine ⟨c, ⟪e 0, c • y⟫_ℝ, ‖z‖, z.arg, mul_ne_zero σ0 (inv_ne_zero n0.ne'), ⟨by rw [hh]; positivity, norm_nonneg _, ?_⟩, ?_, rfl, ?_, ?_⟩
  · have := FourMarksNine.inner_expand he (c • y) (c • y)
    rw [nrm, Fin.sum_univ_three] at this
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [hz]; linarith
  · rw [hh, proj, u1]; rw [div_pow, mul_pow, s1]; ring
  · rw [Complex.norm_mul_cos_arg]
  · rw [Complex.norm_mul_sin_arg]

theorem proj_norm (u y : E) (h : u ≠ 0) : proj (‖u‖⁻¹ • u) y = proj u y := by
  have := norm_ne_zero_iff.2 h
  unfold proj; rw [real_inner_smul_left, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]; field_simp

/-- **The theorem of 107zk.** -/
theorem theorem107zk : Theorem107zk := by
  classical
  intro V _ x u w x0 u0 w0
  -- a selection of greatest weight
  obtain ⟨S, hS, mx⟩ := exists_max_image ((univ : Finset (Finset V)).filter fun S => Sel x u S) (fun S => ∑ v ∈ S, w v) ⟨∅, mem_filter.2 ⟨mem_univ _, by simp, by simp⟩⟩
  refine ⟨S, (mem_filter.1 hS).2, ?_⟩
  have n0 := norm_ne_zero_iff.2 u0
  have u1 : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  obtain ⟨e, he, e0⟩ := frame u1
  have nz : ∀ i : {v // ⟪u, x v⟫_ℝ ≠ 0}, ⟪‖u‖⁻¹ • u, x i⟫_ℝ ≠ 0 := fun i => by rw [real_inner_smul_left]; exact mul_ne_zero (inv_ne_zero n0) i.2
  choose c h r a c0 A hp e1 e2 e3 using fun i : {v // ⟪u, x v⟫_ℝ ≠ 0} => exists_coord he e0 (x0 i) (nz i)
  have key := coords h r a (fun i => w i) A (fun i => w0 i) (∑ v ∈ S, w v) fun T hT => by
    have := mx (T.map (Function.Embedding.subtype _)) (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
    · rwa [sum_map] at this
    · intro p hp' q hq' pq o
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hp'; obtain ⟨j, hj, rfl⟩ := mem_map.1 hq'
      refine hT i hi j hj (fun k => pq (by rw [k])) ?_
      have ex := FourMarksNine.inner_expand he (c i • x i) (c j • x j)
      rw [Fin.sum_univ_three, e1, e1, e2, e2, e3, e3, real_inner_smul_left, real_inner_smul_right] at ex
      have o' : ⟪x i, x j⟫_ℝ = 0 := o
      rw [o'] at ex; rw [Real.cos_sub]; linarith
    · intro p hp'; obtain ⟨i, -, rfl⟩ := mem_map.1 hp'; exact i.2
  have tot : ∑ v, w v * proj u (x v) = ∑ i : {v // ⟪u, x v⟫_ℝ ≠ 0}, w i * h i ^ 2 := by
    rw [← sum_filter_add_sum_filter_not univ fun v => ⟪u, x v⟫_ℝ ≠ 0, sum_eq_zero (s := univ.filter fun v => ¬⟪u, x v⟫_ℝ ≠ 0) fun v hv => by
      have := not_not.1 (mem_filter.1 hv).2; unfold proj; rw [this]; simp, add_zero, ← sum_subtype_eq_sum_filter]
    exact sum_congr (by ext; simp) fun i _ => by rw [hp i, proj_norm _ _ u0]
  rw [tot]; linarith

/-- The projections on a base add up to one. -/
theorem proj_base {V : Type} {x : V → E} {u : E} (u0 : u ≠ 0) {t : Finset V} (x0 : ∀ v, x v ≠ 0) (h : IsB x t) : ∑ v ∈ t, proj u (x v) = 1 := by
  classical
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.1 h.1
  have n : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (x0 v)
  have o1 := h.2 a (by simp) b (by simp) ab; have o2 := h.2 a (by simp) c (by simp) ac; have o3 := h.2 b (by simp) c (by simp) bc
  let f : V → E := fun v => ‖x v‖⁻¹ • x v
  have f1 : ∀ v, ‖f v‖ = 1 := fun v => by simp only [f]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (n v)]
  have fz : ∀ p q, ⟪x p, x q⟫_ℝ = 0 → ⟪f p, f q⟫_ℝ = 0 := fun p q k => by simp only [f]; rw [real_inner_smul_left, real_inner_smul_right, k]; ring
  have he : Orthonormal ℝ ![f a, f b, f c] := by
    refine ⟨fun i => by fin_cases i <;> exact f1 _, fun i j ij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact fz _ _ o1 | exact fz _ _ o2 | exact fz _ _ o3 | (rw [real_inner_comm]; first | exact fz _ _ o1 | exact fz _ _ o2 | exact fz _ _ o3)
  have ex := FourMarksNine.inner_expand he u u
  rw [Fin.sum_univ_three, real_inner_self_eq_norm_sq] at ex
  have un := norm_ne_zero_iff.2 u0
  have g : ∀ v, proj u (x v) = ⟪f v, u⟫_ℝ * ⟪f v, u⟫_ℝ / ‖u‖ ^ 2 := fun v => by
    have := n v; unfold proj; simp only [f]; rw [real_inner_smul_left, real_inner_comm (x v) u]; field_simp
  rw [sum_insert (by simp [ab, ac]), sum_pair bc, g, g, g, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 un), ex]
  simp; ring

open Classical in
/-- Weights that count available places: the weight of an independent selection is at most the number of bases it meets. -/
theorem count_le {V : Type} [Fintype V] {x : V → E} {S : Finset V} (ind : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) :
    ∑ v ∈ S, (#{t ∈ T | v ∈ t} : ℝ) ≤ #{t ∈ T | ∃ v ∈ t, v ∈ S} := by
  have : ∑ v ∈ S, #{t ∈ T | v ∈ t} ≤ #{t ∈ T | ∃ v ∈ t, v ∈ S} := by
    simp only [card_filter]; rw [sum_comm]
    refine sum_le_sum fun t ht => ?_
    rw [← card_filter]
    have c1 : #{v ∈ S | v ∈ t} ≤ 1 := card_le_one.2 fun a ha b hb => by
      by_contra n
      exact ind a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 n ((hT t ht).2 a (mem_filter.1 ha).2 b (mem_filter.1 hb).2 n)
    split_ifs with k
    · exact c1
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]; exact fun v hv vt => k ⟨v, vt, hv⟩
  exact_mod_cast this

open Classical in
/-- **Section 4.** -/
theorem test : Test := by
  intro V _ x S₀ T u x0 i0 hT mi t3 u0 cond
  let w : V → ℝ := fun v => if ∃ s ∈ S₀, ⟪x s, x v⟫_ℝ = 0 then 0 else #{t ∈ T | v ∈ t}
  have w0 : ∀ v, 0 ≤ w v := fun v => by simp only [w]; split_ifs; exacts [le_rfl, Nat.cast_nonneg _]
  obtain ⟨S, hS, le⟩ := theorem107zk V x u w x0 u0 w0
  let S' := S.filter fun v => w v ≠ 0
  have free : ∀ v ∈ S', ∀ s ∈ S₀, ⟪x s, x v⟫_ℝ ≠ 0 := fun v hv s hs o => by
    have := (mem_filter.1 hv).2; simp only [w] at this; rw [ite_eq_left ⟨s, hs, o⟩] at this; exact this rfl
  have ind' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0 := fun a ha b hb => hS.indep a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
  refine ⟨S₀ ∪ S', subset_union_left, fun a ha b hb n => ?_, ?_⟩
  · rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact i0 a ha b hb n
    · exact free b hb a ha
    · rw [real_inner_comm]; exact free a ha b hb
    · exact ind' a ha b hb n
  have c1 := count_le ind' hT
  have c2 : ∑ v ∈ S, w v = ∑ v ∈ S', w v := (sum_filter_ne_zero S).symm
  have c3 : ∑ v ∈ S', w v ≤ ∑ v ∈ S', (#{t ∈ T | v ∈ t} : ℝ) := sum_le_sum fun v _ => by simp only [w]; split_ifs; exacts [Nat.cast_nonneg _, le_rfl]
  have c4 : #{t ∈ T | ∃ v ∈ t, v ∈ S'} ≤ #{t ∈ T | ∃ v ∈ t, v ∈ S₀ ∪ S'} := card_le_card fun t ht => by
    obtain ⟨a, v, b, c⟩ := mem_filter.1 ht; exact mem_filter.2 ⟨a, v, b, mem_union_right _ c⟩
  -- the total of the available projections
  have tot : ∑ v, w v * proj u (x v) + ∑ t ∈ T, ∑ v ∈ t with ∃ s ∈ S₀, ⟪x s, x v⟫_ℝ = 0, proj u (x v) = #T := by
    have e1 : ∑ v, w v * proj u (x v) = ∑ t ∈ T, ∑ v ∈ t with ¬∃ s ∈ S₀, ⟪x s, x v⟫_ℝ = 0, proj u (x v) := by
      have : ∀ v, w v * proj u (x v) = ∑ t ∈ T, if v ∈ t ∧ ¬∃ s ∈ S₀, ⟪x s, x v⟫_ℝ = 0 then proj u (x v) else 0 := fun v => by
        simp only [w]; by_cases k : ∃ s ∈ S₀, ⟪x s, x v⟫_ℝ = 0
        · rw [ite_eq_left k, zero_mul, sum_eq_zero fun t _ => ite_eq_right fun q => q.2 k]
        · rw [ite_eq_right k, card_filter]; push_cast; rw [sum_mul]
          refine sum_congr rfl fun t _ => ?_
          by_cases q : v ∈ t
          · rw [ite_eq_left q, ite_eq_left ⟨q, k⟩, one_mul]
          · rw [ite_eq_right q, ite_eq_right fun z => q z.1, zero_mul]
      rw [sum_congr rfl fun v _ => this v, sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter]; refine sum_congr (by ext v; simp) fun _ _ => rfl
    rw [e1, ← sum_add_distrib, card_eq_sum_ones]; push_cast
    refine sum_congr rfl fun t ht => ?_
    rw [add_comm, sum_filter_add_sum_filter_not, proj_base u0 x0 (hT t ht)]
  have t3' : (3 : ℝ) ≤ #T := by exact_mod_cast t3
  have c4' : (#{t ∈ T | ∃ v ∈ t, v ∈ S'} : ℝ) ≤ #{t ∈ T | ∃ v ∈ t, v ∈ S₀ ∪ S'} := by exact_mod_cast c4
  have fin : (#T : ℝ) < #{t ∈ T | ∃ v ∈ t, v ∈ S₀ ∪ S'} + 2 := by linarith
  have : #T < #{t ∈ T | ∃ v ∈ t, v ∈ S₀ ∪ S'} + 2 := by exact_mod_cast fin
  omega

open Classical in
/-- **Any direction.** -/
theorem fourteen : Fourteen := by
  intro V _ x u T x0 u0 hT t14
  obtain ⟨S, hS, le⟩ := theorem107zk V x u (fun v => #{t ∈ T | v ∈ t}) x0 u0 fun _ => Nat.cast_nonneg _
  refine ⟨S, hS, ?_⟩
  have c := count_le hS.indep hT
  have tot : ∑ v, (#{t ∈ T | v ∈ t} : ℝ) * proj u (x v) = #T := by
    have : ∀ v, (#{t ∈ T | v ∈ t} : ℝ) * proj u (x v) = ∑ t ∈ T, if v ∈ t then proj u (x v) else 0 := fun v => by
      rw [card_filter]; push_cast; rw [sum_mul]; exact sum_congr rfl fun t _ => by split_ifs <;> simp
    rw [sum_congr rfl fun v _ => this v, sum_comm, card_eq_sum_ones]; push_cast
    refine sum_congr rfl fun t ht => ?_
    rw [← proj_base u0 x0 (hT t ht), ← sum_filter]; exact sum_congr (by ext v; simp) fun _ _ => rfl
  rw [tot] at le
  by_cases z : #T = 0
  · omega
  have z' : (1 : ℝ) ≤ #T := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
  have t14' : (#T : ℝ) ≤ 14 := by exact_mod_cast t14
  have fin : (#T : ℝ) < #{t ∈ T | ∃ v ∈ t, v ∈ S} + 2 := by linarith
  have : #T < #{t ∈ T | ∃ v ∈ t, v ∈ S} + 2 := by exact_mod_cast fin
  omega

open Classical in
/-- **Prescribe one.** -/
theorem prescribed : Prescribed := by
  intro V _ x v₀ T x0 hT t14
  obtain ⟨S, hS, le⟩ := fourteen V x (x v₀) {t ∈ T | v₀ ∉ t} x0 (x0 v₀) (fun t ht => hT t (mem_filter.1 ht).1) t14
  refine ⟨insert v₀ S, mem_insert_self _ _, fun a ha b hb n => ?_, ?_⟩
  · rcases mem_insert.1 ha with e1 | ha <;> rcases mem_insert.1 hb with e2 | hb
    · exact absurd (e1.trans e2.symm) n
    · rw [e1]; exact hS.compat b hb
    · rw [e2, real_inner_comm]; exact hS.compat a ha
    · exact hS.indep a ha b hb n
  · have a := card_filter_add_card_filter_not (s := T) fun t => v₀ ∈ t
    have sub : ({t ∈ T | v₀ ∈ t} : Finset _) ∪ ({t ∈ {t ∈ T | v₀ ∉ t} | ∃ v ∈ t, v ∈ S} : Finset _) ⊆ ({t ∈ T | ∃ v ∈ t, v ∈ insert v₀ S} : Finset _) := fun t ht => by
      rcases mem_union.1 ht with k | k
      · obtain ⟨p, q⟩ := mem_filter.1 k; exact mem_filter.2 ⟨p, v₀, q, mem_insert_self _ _⟩
      · obtain ⟨p, v, q, r⟩ := mem_filter.1 k; exact mem_filter.2 ⟨(mem_filter.1 p).1, v, q, mem_insert_of_mem r⟩
    have := card_le_card sub
    rw [card_union_of_disjoint (by rw [disjoint_left]; intro t p q; exact (mem_filter.1 (mem_filter.1 q).1).2 (mem_filter.1 p).2)] at this
    omega

open Classical in
/-- **The distribution**, by duality (separation of convex sets). -/
theorem random : Random := by
  intro V _ x u x0 u0
  let ind : Finset V → V → ℝ := fun S v => if v ∈ S then 1 else 0
  let F : Finset (Finset V) := {S | Sel x u S}
  let K : Set (V → ℝ) := convexHull ℝ (↑(F.image ind) : Set (V → ℝ))
  let D : Set (V → ℝ) := Set.Ici fun v => 6400 / 7463 * proj u (x v)
  have hit : (K ∩ D).Nonempty := by
    by_contra no
    obtain ⟨f, a, b, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _) ((F.image ind).finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convex_Ici _) isClosed_Ici (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 no) : Disjoint K D)
    let w : V → ℝ := fun v => f (Pi.single v 1)
    have fw : ∀ y : V → ℝ, f y = ∑ v, w v * y v := fun y => by
      have e : y = ∑ v, y v • (Pi.single v 1 : V → ℝ) := by ext z; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [e, map_sum]
      exact sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have w0 : ∀ v, 0 ≤ w v := fun v => by
      by_contra n
      have n := not_le.1 n
      set p : V → ℝ := fun v => 6400 / 7463 * proj u (x v) with hp
      -- go far up in the coordinate `v`
      have m : p + ((f p - b) / (-w v) + 1) • (Pi.single v 1 : V → ℝ) ∈ D := by
        have t : 0 ≤ (f p - b) / (-w v) + 1 := by
          have := h3 p (Set.mem_Ici.2 le_rfl); have := div_nonneg (show 0 ≤ f p - b by linarith) (show 0 ≤ -w v by linarith); linarith
        refine Set.mem_Ici.2 (le_add_of_nonneg_right fun z => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact mul_nonneg t (by rw [Pi.single_apply]; split_ifs <;> norm_num)
      have := h3 _ m
      rw [map_add, map_smul, smul_eq_mul] at this
      have e : ((f p - b) / (-w v) + 1) * w v = -(f p - b) + w v := by have := n.ne; field_simp
      change b < f p + ((f p - b) / (-w v) + 1) * w v at this
      rw [e] at this; linarith
    obtain ⟨S, hS, le⟩ := theorem107zk V x u w x0 u0 w0
    have a1 := h1 (ind S) (subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hS⟩))))
    have a2 := h3 _ (Set.mem_Ici.2 le_rfl : (fun v => 6400 / 7463 * proj u (x v)) ∈ D)
    rw [fw] at a1 a2
    have e1 : ∑ v, w v * ind S v = ∑ v ∈ S, w v := by simp [ind]
    have e2 : ∑ v, w v * (6400 / 7463 * proj u (x v)) = 6400 / 7463 * ∑ v, w v * proj u (x v) := by rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    rw [e1] at a1; rw [e2] at a2; linarith
  obtain ⟨y, yK, yD⟩ := hit
  have inj : Function.Injective ind := fun S T e => by
    ext v; have := congrFun e v; simp only [ind] at this; by_cases p : v ∈ S <;> by_cases q : v ∈ T <;> simp_all
  obtain ⟨ν, n0, n1, n2⟩ := (Finset.mem_convexHull' (s := F.image ind)).1 yK
  rw [sum_image fun a _ b _ e => inj e] at n1 n2
  refine ⟨fun S => if S ∈ F then ν (ind S) else 0, fun S => ?_, ?_, fun S h => ?_, fun v => ?_⟩
  · dsimp only; split_ifs with k; exacts [n0 _ (mem_image_of_mem _ k), le_rfl]
  · rw [← n1, sum_ite_mem, univ_inter]
  · by_contra k; exact h (ite_eq_right fun q => k (mem_filter.1 q).2)
  · refine le_trans (Set.mem_Ici.1 yD v) (le_of_eq ?_)
    rw [← n2, Finset.sum_apply]
    have : ∑ S, (if v ∈ S then (if S ∈ F then ν (ind S) else 0) else 0) = ∑ S, if S ∈ F then (ν (ind S) • ind S) v else 0 := sum_congr rfl fun S _ => by
      simp only [ind, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    exact ((sum_filter _ _).trans (this.trans (by rw [sum_ite_mem, univ_inter]))).symm

end RotatingSectors
