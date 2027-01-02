import WeightedCircle.Window

/-!
# The clipped count of a uniform pole

`a, b, c` an orthonormal frame, `ψ` the list of a circle in the plane of `b, c`.  The point `j` beats `a` at the pole `p` when
`⟪p, a⟫² ≤ ⟪p, cos (ψ j) b + sin (ψ j) c⟫²`.  `sh` is the share of the sphere.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace WeightedCircle

open TriangleRules (E)
open Independent StarBases Polygon CapRule
open TenBases (ballMeasure)

variable {ψ : ℕ → ℝ} {n r : ℕ} {a b c : E}

/-- The number of the points that beat `a` at the pole `p`. -/
noncomputable def beats (a b c : E) (ψ : ℕ → ℝ) (n : ℕ) (p : E) : ℕ :=
  ((Finset.range n).filter fun j => ⟪p, a⟫_ℝ ^ 2 ≤ (Real.cos (ψ j) * ⟪p, b⟫_ℝ + Real.sin (ψ j) * ⟪p, c⟫_ℝ) ^ 2).card

theorem beats_neg (p : E) : beats a b c ψ n (-p) = beats a b c ψ n p := by
  unfold beats; congr 1; ext j
  simp only [inner_neg_left, neg_sq, Finset.mem_filter]
  rw [show Real.cos (ψ j) * -⟪p, b⟫_ℝ + Real.sin (ψ j) * -⟪p, c⟫_ℝ = -(Real.cos (ψ j) * ⟪p, b⟫_ℝ + Real.sin (ψ j) * ⟪p, c⟫_ℝ) by ring, neg_sq]

theorem beats_le (h : Frame a b c) {p : E} (h1 : 0 < ⟪p, a⟫_ℝ) : beats a b c ψ n p ≤ count ψ n (ht a p) (an b c p) := by
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨h0, h2⟩ := Finset.mem_filter.1 hj
  refine Finset.mem_filter.2 ⟨h0, ?_⟩
  by_contra h3
  have h3 := not_le.1 h3
  have p0 : p ≠ 0 := by rintro rfl; simp at h1
  have np := norm_pos_iff.2 p0
  obtain ⟨e1, e2⟩ := polar_an h p0
  have h4 := lt_of_gg h3
  have ea : ⟪p, a⟫_ℝ = ‖p‖ * ht a p := by unfold ht; field_simp
  have t1 : 0 ≤ 1 - ht a p ^ 2 := by
    have := real_inner_le_norm p a
    rw [h.na, mul_one] at this
    have : ht a p ≤ 1 := (div_le_one np).2 this
    have : 0 ≤ ht a p := (gg_nonneg _).trans h3.le
    nlinarith
  rw [e1, e2, show Real.cos (ψ j) * (‖p‖ * √(1 - ht a p ^ 2) * Real.cos (an b c p)) +
    Real.sin (ψ j) * (‖p‖ * √(1 - ht a p ^ 2) * Real.sin (an b c p)) =
    ‖p‖ * √(1 - ht a p ^ 2) * Real.cos (an b c p - ψ j) by rw [Real.cos_sub]; ring, ea, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt t1, mul_assoc] at h2
  exact absurd h2 (not_le.2 (mul_lt_mul_of_pos_left h4 (by positivity)))

theorem split_clip (r N : ℕ) : ∑ k ∈ Finset.range r, (if N ≤ k then (1:ℝ) else 0) = r - ((min r N : ℕ) : ℝ) := by
  rw [Finset.sum_boole]
  have : (Finset.range r).filter (fun k => N ≤ k) = Finset.Ico (min r N) r := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico, Nat.cast_sub (min_le_left _ _)]

/-- **The share of the clipped count.** -/
theorem sh_clip (h : Frame a b c) (T : Turn ψ n) (hr : r ≤ n) :
    (r : ℝ) - ∑ i ∈ Finset.range n, ft (ψ (i + r) - ψ i) ≤ ∑ k ∈ Finset.range r, sh {p | beats a b c ψ n p ≤ k} := by
  have hπ := Real.pi_pos
  let P : ℕ → Set (ℝ × ℝ) := fun k => {q | count ψ n q.1 q.2 ≤ k}
  have mP : ∀ k, MeasurableSet (P k) := fun k => measurableSet_le (measurable_count ψ n) measurable_const
  let A : ℕ → Set E := fun k => {p : E | 0 < ⟪p, a⟫_ℝ ∧ (ht a p, an b c p) ∈ P k}
  have mA : ∀ k, MeasurableSet (A k) := fun k =>
    (measurable_side a).inter (((measurable_ht a).prodMk (measurable_an b c)) (mP k))
  have two : ∀ k, 2 * sh (A k) ≤ sh {p | beats a b c ψ n p ≤ k} := by
    intro k
    have sub : A k ∪ {p | -p ∈ A k} ⊆ {p | beats a b c ψ n p ≤ k} := by
      rintro p (hp | hp)
      · exact (beats_le h hp.1).trans hp.2
      · have := (beats_le (ψ := ψ) (n := n) h hp.1).trans hp.2
        rw [beats_neg] at this; exact this
    have mA' : MeasurableSet {p : E | -p ∈ A k} := measurable_neg (mA k)
    have := sh_mono sub
    rw [sh_union (disjoint_left.2 fun p h1 h2 => by
      have := h2.1; rw [inner_neg_left] at this; linarith [h1.1]) mA', sh_neg] at this
    linarith
  set B : Set (ℝ × ℝ) := Ioo (0:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi with hB
  have mB : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have vB : volume B ≠ ⊤ := by
    rw [hB, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have one : ∀ k, 4 * Real.pi * sh (A k) = ∫ q in B, (if count ψ n q.1 q.2 ≤ k then (1:ℝ) else 0) := by
    intro k
    have b1 := ball_cyl h (mP k)
    have e1 : volume (P k ∩ B) = ENNReal.ofReal (volume.real (P k ∩ B)) :=
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top vB (measure_mono inter_subset_right))).symm
    change ballMeasure (A k) = _ at b1
    rw [sh_eq, ← hB, e1, ← ENNReal.ofReal_mul (by norm_num)] at b1
    have b2 := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by positivity) (sh_nonneg _)) (mul_nonneg (by norm_num) measureReal_nonneg)).1 b1
    have e2 : (fun q : ℝ × ℝ => if count ψ n q.1 q.2 ≤ k then (1:ℝ) else 0) = (P k).indicator fun _ => 1 := by
      funext q; simp [indicator_apply, P]
    rw [e2, setIntegral_indicator (mP k), setIntegral_const, smul_eq_mul, mul_one, inter_comm]
    linarith
  have i1 : ∀ k ∈ Finset.range r, Integrable (fun q : ℝ × ℝ => if count ψ n q.1 q.2 ≤ k then (1:ℝ) else 0) (volume.restrict B) := by
    intro k _
    haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact vB.lt_top⟩
    exact Integrable.of_bound (Measurable.ite (mP k) measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => by split_ifs <;> simp)
  have total : 4 * Real.pi * ∑ k ∈ Finset.range r, sh (A k) = ∫ θ in Ioo (-Real.pi) Real.pi, ((r : ℝ) - W ψ n r θ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => one k, ← integral_finsetSum _ i1]
    have i2 := integrable_finsetSum _ i1
    simp only [split_clip] at i2 ⊢
    rw [hB, Measure.volume_eq_prod, ← Measure.prod_restrict] at i2 ⊢
    rw [integral_prod_symm _ i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    change ∫ t in Ioo (0:ℝ) 1, ((r : ℝ) - clip ψ n r (t, θ)) = _
    rw [integral_sub (integrable_const _) (int_clip ψ n r θ)]
    simp [W]
  have dbl : ∫ θ in -Real.pi..Real.pi, W ψ n r θ = 2 * ∫ θ in ψ n..ψ n + Real.pi, W ψ n r θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (int_W ψ n r (-Real.pi) 0) (int_W _ _ _ _ _)]
    have e1 := (W_periodic ψ n r).intervalIntegral_add_eq (-Real.pi) (ψ n)
    have e2 := (W_periodic ψ n r).intervalIntegral_add_eq 0 (ψ n)
    rw [neg_add_cancel] at e1; rw [zero_add] at e2
    rw [e1, e2]; ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_sub (by simp) (int_W _ _ _ _ _), dbl, intervalIntegral.integral_const, smul_eq_mul] at total
  have tot := int_turn T hr
  have e : ∑ j ∈ Finset.range n, 2 * th (ψ (j + r) - ψ j) = Real.pi * ∑ j ∈ Finset.range n, ft (ψ (j + r) - ψ j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    unfold ft; field_simp
  rw [e] at tot
  have s := Finset.sum_le_sum fun k (_ : k ∈ Finset.range r) => two k
  rw [← Finset.mul_sum] at s
  refine le_trans ?_ s
  set S := ∑ j ∈ Finset.range n, ft (ψ (j + r) - ψ j)
  have : Real.pi * (r - S) ≤ Real.pi * (2 * ∑ k ∈ Finset.range r, sh (A k)) := by nlinarith
  exact le_of_mul_le_mul_left this hπ

end WeightedCircle
