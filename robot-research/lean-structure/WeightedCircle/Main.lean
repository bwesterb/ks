import WeightedCircle.Lists

/-!
# The weighted-circle inequality (math-model 077f, sections 1 and 2): READ THIS
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical

namespace WeightedCircle

open TriangleRules (E)
open Independent Polygon StarBases
open TenBases (ballMeasure)

variable {V : Type} [Fintype V] {ψ : ℕ → ℝ} {n r : ℕ} {a b c : E}

theorem measurable_beats (a b c : E) (ψ : ℕ → ℝ) (n : ℕ) : Measurable (beats a b c ψ n) := by
  have e : beats a b c ψ n = fun p => ∑ j ∈ Finset.range n,
      if ⟪p, a⟫_ℝ ^ 2 ≤ (Real.cos (ψ j) * ⟪p, b⟫_ℝ + Real.sin (ψ j) * ⟪p, c⟫_ℝ) ^ 2 then 1 else 0 := by
    funext p; unfold beats; rw [Finset.card_filter]
  rw [e]
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.ite (measurableSet_le ?_ ?_) measurable_const measurable_const <;> fun_prop

/-- `sh_clip` for any two numbers `n`, `r`. -/
theorem clip_any (h : Frame a b c) (T : n ≠ 0 → Turn ψ n) (r : ℕ) :
    (r : ℝ) - loss ψ n r ≤ ∑ k ∈ Finset.range r, sh {p | beats a b c ψ n p ≤ k} := by
  have le : ∀ p, beats a b c ψ n p ≤ n := fun p => (Finset.card_filter_le _ _).trans (by simp)
  rcases le_or_gt r n with hr | hr
  · by_cases n0 : n = 0
    · subst n0; have : r = 0 := by omega
      subst this; simp [loss]
    · have := sh_clip h (T n0) hr
      unfold loss; rwa [min_eq_left hr]
  · have f : ∑ k ∈ Finset.range r, sh {p | beats a b c ψ n p ≤ k} = ∑ k ∈ Finset.range n, sh {p | beats a b c ψ n p ≤ k} + (r - n : ℕ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hr.le]
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) fun k hk => by
        have := (Finset.mem_Ico.1 hk).1
        rw [show {p | beats a b c ψ n p ≤ k} = univ from eq_univ_of_forall fun p => (le p).trans this, sh_univ]]
      simp
    rw [f, Nat.cast_sub hr.le]
    unfold loss; rw [min_eq_right hr.le]
    by_cases n0 : n = 0
    · subst n0; simp
    · have := sh_clip h (T n0) le_rfl
      linarith

/-- The text's form of `L` for `n < r`. -/
theorem loss_few (T : n ≠ 0 → Turn ψ n) (hr : n < r) : loss ψ n r = n / 2 := by
  have hπ := Real.pi_pos
  by_cases n0 : n = 0
  · subst n0; simp [loss]
  have v : ft Real.pi = 1 / 2 := by
    unfold ft th
    rw [Real.sin_pi_div_two, show (1:ℝ) / √2 = Real.sin (Real.pi / 4) by rw [Real.sin_pi_div_four]; field_simp; exact (Real.sq_sqrt (by norm_num)).symm,
      Real.arcsin_sin (by linarith) (by linarith)]
    field_simp; norm_num
  unfold loss
  rw [min_eq_right hr.le, Finset.sum_congr rfl fun i _ => by rw [(T n0).turn, add_sub_cancel_left, v]]
  simp; ring

/-- The number of the entries that beat `v` is the clipped weight of the stronger neighbours. -/
theorem beats_eq {x : V → E} (h0 : ∀ v, x v ≠ 0) {w : V → ℕ} {v : V} {σ : ℕ → V} (C : CircleList x w v b c ψ σ) (p : E) :
    beats (‖x v‖⁻¹ • x v) b c ψ (len x w v) p =
      ∑ y ∈ (nbrs x v).filter (fun y => y ≠ v ∧ strength x p v ≤ strength x p y), min (w v) (w y) := by
  have F := C.frame
  have nv : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 (h0 v)
  have va : ⟪p, ‖x v‖⁻¹ • x v⟫_ℝ ^ 2 = strength x p v := by
    unfold strength; rw [real_inner_smul_right]; field_simp
  have vj : ∀ j < len x w v, (Real.cos (ψ j) * ⟪p, b⟫_ℝ + Real.sin (ψ j) * ⟪p, c⟫_ℝ) ^ 2 = strength x p (σ j) ∧ σ j ∈ nbrs x v ∧ σ j ≠ v := by
    intro j hj
    obtain ⟨s, s0, e⟩ := C.place j hj
    have o : ⟪x v, x (σ j)⟫_ℝ = 0 := by
      have ab := F.ab; have ac := F.ac
      rw [real_inner_smul_left] at ab ac
      have ab := (mul_eq_zero.1 ab).resolve_left (inv_ne_zero nv)
      have ac := (mul_eq_zero.1 ac).resolve_left (inv_ne_zero nv)
      rw [e, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, ab, ac]; simp
    refine ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, o⟩, fun h => ?_⟩
    · have n1 : ‖x (σ j)‖ ^ 2 = s ^ 2 := by
        rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq (Real.cos (ψ j) • b + Real.sin (ψ j) • c)]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, F.bc, real_inner_comm b c,
          real_inner_self_eq_norm_sq, F.nb, F.nc]
        have := Real.cos_sq_add_sin_sq (ψ j)
        rw [norm_smul, norm_smul, F.nb, F.nc, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        linear_combination s ^ 2 * this
      unfold strength
      rw [n1, e, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      field_simp
    · rw [h] at o; exact h0 v (inner_self_eq_zero.1 o)
  unfold beats
  have e : ((Finset.range (len x w v)).filter fun j => ⟪p, ‖x v‖⁻¹ • x v⟫_ℝ ^ 2 ≤ (Real.cos (ψ j) * ⟪p, b⟫_ℝ + Real.sin (ψ j) * ⟪p, c⟫_ℝ) ^ 2) =
      (Finset.range (len x w v)).filter fun j => strength x p v ≤ strength x p (σ j) := by
    refine Finset.filter_congr fun j hj => ?_
    rw [va, (vj j (Finset.mem_range.1 hj)).1]
  rw [e, Finset.card_eq_sum_card_fiberwise (f := σ) (t := (nbrs x v).filter (fun y => y ≠ v ∧ strength x p v ≤ strength x p y))]
  · refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hy
    rw [← C.times y h1]; congr 1; ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h4, -⟩, h5⟩; exact ⟨h4, h5⟩
    · rintro ⟨h4, h5⟩; exact ⟨⟨h4, h5 ▸ h3⟩, h5⟩
  · intro j hj
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    have := vj j (Finset.mem_range.1 h4)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨this.2.1, this.2.2, h5⟩)

/-- Some pole does at least as well as the average. -/
theorem exists_pole {ι : Type} (I : Finset ι) (A : ι → Set E) (mA : ∀ i, MeasurableSet (A i)) :
    ∃ p, ∑ i ∈ I, sh (A i) ≤ ∑ i ∈ I, (A i).indicator (fun _ => (1:ℝ)) p := by
  have U := TenBases.ballMeasure_univ
  have R : ballMeasure.real univ = 4 / 3 * Real.pi := by
    unfold Measure.real; rw [U, ENNReal.toReal_ofReal (by positivity)]
  haveI : IsFiniteMeasure (ballMeasure : Measure E) := ⟨by rw [U]; exact ENNReal.ofReal_lt_top⟩
  have n0 : (ballMeasure : Measure E) ≠ 0 := fun h => by
    rw [h] at R; simp only [measureReal_zero, Pi.zero_apply] at R; linarith [Real.pi_pos]
  have i1 : ∀ i ∈ I, Integrable ((A i).indicator fun _ => (1:ℝ)) ballMeasure := fun i _ => (integrable_const _).indicator (mA i)
  obtain ⟨p, hp⟩ := exists_average_le n0 (integrable_finsetSum I i1)
  refine ⟨p, le_trans (le_of_eq ?_) (hp.trans (le_of_eq ?_))⟩
  · rw [average_eq, integral_finsetSum _ i1, R, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator (mA i), setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
    unfold sh; rw [div_eq_inv_mul]
  · rfl

/-- **The theorem of 077f, (1).**  For every finite family of nonzero vectors in 3-space and natural weights, and the lists of the circles (they exist:
`exists_list`), some set of rays without a right angle has weight at least `∑ (w v - L v)`. -/
theorem weighted_circle (x : V → E) (h0 : ∀ v, x v ≠ 0) (w : V → ℕ) (b c : V → E) (ψ : V → ℕ → ℝ) (σ : V → ℕ → V)
    (C : ∀ v, CircleList x w v (b v) (c v) (ψ v) (σ v)) :
    ∃ S : Finset V, Indep x S ∧ ∑ v, ((w v : ℝ) - loss (ψ v) (len x w v) (w v)) ≤ ∑ v ∈ S, (w v : ℝ) := by
  let A : (Σ _ : V, ℕ) → Set E := fun i => {p | beats (‖x i.1‖⁻¹ • x i.1) (b i.1) (c i.1) (ψ i.1) (len x w i.1) p ≤ i.2}
  have mA : ∀ i, MeasurableSet (A i) := fun i => measurableSet_le (measurable_beats _ _ _ _ _) measurable_const
  obtain ⟨p, hp⟩ := exists_pole (Finset.univ.sigma fun v => Finset.range (w v)) A mA
  rw [Finset.sum_sigma, Finset.sum_sigma] at hp
  obtain ⟨S, iS, hS⟩ := order_inequality x w (strength x p)
  refine ⟨S, iS, (Finset.sum_le_sum fun v _ => clip_any (C v).frame (C v).turn (w v)).trans (hp.trans ?_)⟩
  have hS : ((∑ v, (w v - ∑ y ∈ (nbrs x v).filter (fun y => y ≠ v ∧ strength x p v ≤ strength x p y), w y) : ℕ) : ℝ) ≤ ((∑ v ∈ S, w v : ℕ) : ℝ) := Nat.cast_le.2 hS
  push_cast at hS
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) hS
  have e : ∑ k ∈ Finset.range (w v), (A ⟨v, k⟩).indicator (fun _ => (1:ℝ)) p =
      (w v : ℝ) - ((min (w v) (beats (‖x v‖⁻¹ • x v) (b v) (c v) (ψ v) (len x w v) p) : ℕ) : ℝ) := by
    rw [← split_clip]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : beats (‖x v‖⁻¹ • x v) (b v) (c v) (ψ v) (len x w v) p ≤ k
    · rw [ite_eq_left h]; exact indicator_of_mem (s := A ⟨v, k⟩) h _
    · rw [ite_eq_right h]; exact indicator_of_notMem (s := A ⟨v, k⟩) h _
  refine (le_of_eq e).trans ?_
  rw [beats_eq h0 (C v), ← Nat.cast_sub (min_le_left _ _)]
  refine Nat.cast_le.2 ?_
  set D := (nbrs x v).filter (fun y => y ≠ v ∧ strength x p v ≤ strength x p y)
  by_cases big : ∃ y ∈ D, w v < w y
  · obtain ⟨y, hy, h⟩ := big
    have := Finset.single_le_sum (f := fun y => min (w v) (w y)) (fun _ _ => Nat.zero_le _) hy
    omega
  · push Not at big
    have : ∑ y ∈ D, min (w v) (w y) = ∑ y ∈ D, w y := Finset.sum_congr rfl fun y hy => min_eq_right (big y hy)
    omega

/-- **(2) of 077f.**  If no set of rays without a right angle meets all the bases of `T`, and `w v` counts the members of `T` through `v`, then
`1 ≤ ∑ (L v - 2 w v / 3)`. -/
theorem uncolourable_cost (x : V → E) (h0 : ∀ v, x v ≠ 0) (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3 ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → ⟪x u, x v⟫_ℝ = 0)
    (no : ∀ S : Finset V, Indep x S → ∃ t ∈ T, Disjoint t S) (b c : V → E) (ψ : V → ℕ → ℝ) (σ : V → ℕ → V)
    (C : ∀ v, CircleList x (fun v => (T.filter fun t => v ∈ t).card) v (b v) (c v) (ψ v) (σ v)) :
    1 ≤ ∑ v, (loss (ψ v) (len x (fun v => (T.filter fun t => v ∈ t).card) v) (T.filter fun t => v ∈ t).card - 2 * ((T.filter fun t => v ∈ t).card : ℝ) / 3) := by
  obtain ⟨S, iS, hS⟩ := weighted_circle x h0 _ b c ψ σ C
  obtain ⟨t₀, ht, dis⟩ := no S iS
  have count : ∀ S : Finset V, ∑ v ∈ S, (T.filter fun t => v ∈ t).card = ∑ t ∈ T, (t ∩ S).card := by
    intro S
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
  have h1 : ∑ v ∈ S, (T.filter fun t => v ∈ t).card + 1 ≤ T.card := by
    rw [count, ← Finset.add_sum_erase _ _ ht, Finset.disjoint_iff_inter_eq_empty.1 dis, Finset.card_empty, zero_add]
    have := Finset.sum_le_card_nsmul (T.erase t₀) (fun t => (t ∩ S).card) 1 fun t h => Finset.card_le_one.2 fun u hu v hv => by
      by_contra ne
      have hu := Finset.mem_inter.1 hu
      have hv := Finset.mem_inter.1 hv
      exact iS u hu.2 v hv.2 ne ((hT t (Finset.mem_of_mem_erase h)).2 u hu.1 v hv.1 ne)
    have c := Finset.card_erase_add_one ht
    simp only [smul_eq_mul, mul_one] at this
    omega
  have h2 : ∑ v, (T.filter fun t => v ∈ t).card = 3 * T.card := by
    rw [count Finset.univ, Finset.sum_congr rfl fun t h => by rw [Finset.inter_univ, (hT t h).1]]; simp [mul_comm]
  have h1 : (∑ v ∈ S, ((T.filter fun t => v ∈ t).card : ℝ)) + 1 ≤ T.card := by exact_mod_cast h1
  have h2 : ∑ v, ((T.filter fun t => v ∈ t).card : ℝ) = 3 * T.card := by exact_mod_cast h2
  rw [Finset.sum_sub_distrib] at hS ⊢
  rw [← Finset.sum_div, ← Finset.mul_sum, h2]
  rw [h2] at hS
  linarith

end WeightedCircle
