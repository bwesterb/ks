import OddCycleMean.Edges

/-!
# An upper bound from a partition of the sphere

The half sphere is cut into `24 × 6` cells (azimuth steps of 15 degrees, heights in steps of `1/6`, pole `K`).  Any choice of one of the four
rays on every cell gives an upper bound for the mean of the least squared cosine (`grid_le`), and this bound is a quadratic form in `Z` and in `W`.
This replaces the wall integral (5) of the text.
-/

open MeasureTheory Set TriangleRules
open Polygon StarBases PatternRule
open scoped InnerProductSpace ENNReal

namespace OddCycleMean

/-- Coordinates with respect to `X, Y, K`. -/
structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

/-- `(p·v)²` for the unit vector `p` of height `z` and azimuth `u`. -/
noncomputable def form (v : Vec) (z u : ℝ) : ℝ := (√(1 - z ^ 2) * (v.x * Real.cos u + v.y * Real.sin u) + z * v.z) ^ 2

lemma continuous_form (v : Vec) : Continuous fun q : ℝ × ℝ => form v q.1 q.2 := by unfold form; fun_prop

/-- `∫∫ form` over the cell `[p, q] × [α, β]`. -/
noncomputable def cell (v : Vec) (α β p q : ℝ) : ℝ :=
  (q - q ^ 3 / 3 - (p - p ^ 3 / 3)) * (v.x ^ 2 * ((β - α) / 2 + (Real.sin (2 * β) - Real.sin (2 * α)) / 4) +
    v.y ^ 2 * ((β - α) / 2 - (Real.sin (2 * β) - Real.sin (2 * α)) / 4) - 2 * v.x * v.y * ((Real.cos (2 * β) - Real.cos (2 * α)) / 4)) +
  2 * ((√(1 - p ^ 2) ^ 3 - √(1 - q ^ 2) ^ 3) / 3) * v.z * (v.x * (Real.sin β - Real.sin α) - v.y * (Real.cos β - Real.cos α)) +
  (q ^ 3 - p ^ 3) / 3 * v.z ^ 2 * (β - α)

lemma int_cell (v : Vec) (α β : ℝ) {p q : ℝ} (p0 : 0 ≤ p) (pq : p ≤ q) (q1 : q ≤ 1) :
    ∫ u in α..β, ∫ z in p..q, form v z u = cell v α β p q := by
  have inner : ∀ u, ∫ z in p..q, form v z u = (q - q ^ 3 / 3 - (p - p ^ 3 / 3)) * (v.x * Real.cos u + v.y * Real.sin u) ^ 2 +
      2 * ((√(1 - p ^ 2) ^ 3 - √(1 - q ^ 2) ^ 3) / 3) * v.z * (v.x * Real.cos u + v.y * Real.sin u) + (q ^ 3 - p ^ 3) / 3 * v.z ^ 2 := by
    intro u
    set c := v.x * Real.cos u + v.y * Real.sin u with hc
    have e : ∀ z ∈ uIcc p q, form v z u = (1 - z ^ 2) * c ^ 2 + (z * √(1 - z ^ 2)) * (2 * v.z * c) + z ^ 2 * v.z ^ 2 := by
      intro z hz
      rw [uIcc_of_le pq] at hz
      have := Real.sq_sqrt (show 0 ≤ 1 - z ^ 2 by nlinarith [hz.1, hz.2])
      unfold form; rw [← hc]; linear_combination c ^ 2 * this
    have I : ∀ {f : ℝ → ℝ} {a b : ℝ}, Continuous f → IntervalIntegrable f volume a b := fun h => h.intervalIntegrable _ _
    have h1 : ∫ z in p..q, z * √(1 - z ^ 2) = (√(1 - p ^ 2) ^ 3 - √(1 - q ^ 2) ^ 3) / 3 := by
      have := intervalIntegral.integral_interval_sub_left (f := fun z => z * √(1 - z ^ 2)) (a := 0) (b := q) (c := p) (μ := volume) (I (by fun_prop)) (I (by fun_prop))
      rw [← this, int_height (p0.trans pq) q1, int_height p0 (pq.trans q1)]; ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add (I (by fun_prop)) (I (by fun_prop)),
      intervalIntegral.integral_add (I (by fun_prop)) (I (by fun_prop)), intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, h1, intervalIntegral.integral_sub (I (by fun_prop)) (I (by fun_prop))]
    simp only [intervalIntegral.integral_const, integral_pow, smul_eq_mul]; norm_num; ring
  simp only [inner]
  let F : ℝ → ℝ := fun u => (q - q ^ 3 / 3 - (p - p ^ 3 / 3)) * (v.x ^ 2 * (u / 2 + Real.sin (2 * u) / 4) + v.y ^ 2 * (u / 2 - Real.sin (2 * u) / 4) -
      2 * v.x * v.y * (Real.cos (2 * u) / 4)) + 2 * ((√(1 - p ^ 2) ^ 3 - √(1 - q ^ 2) ^ 3) / 3) * v.z * (v.x * Real.sin u - v.y * Real.cos u) +
      (q ^ 3 - p ^ 3) / 3 * v.z ^ 2 * u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun u _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp only [F, cell]; ring
  · have s2 : HasDerivAt (fun u => Real.sin (2 * u)) (Real.cos (2 * u) * (2 * 1)) u := (Real.hasDerivAt_sin (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)
    have c2 : HasDerivAt (fun u => Real.cos (2 * u)) (-Real.sin (2 * u) * (2 * 1)) u := (Real.hasDerivAt_cos (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)
    have i := hasDerivAt_id u
    have := ((((((i.div_const 2).add (s2.div_const 4)).const_mul (v.x ^ 2)).add (((i.div_const 2).sub (s2.div_const 4)).const_mul (v.y ^ 2))).sub
      ((c2.div_const 4).const_mul (2 * v.x * v.y))).const_mul (q - q ^ 3 / 3 - (p - p ^ 3 / 3))).add
      ((((Real.hasDerivAt_sin u).const_mul v.x).sub ((Real.hasDerivAt_cos u).const_mul v.y)).const_mul (2 * ((√(1 - p ^ 2) ^ 3 - √(1 - q ^ 2) ^ 3) / 3) * v.z))
      |>.add (i.const_mul ((q ^ 3 - p ^ 3) / 3 * v.z ^ 2))
    refine (this : HasDerivAt F _ u).congr_deriv ?_
    rw [Real.sin_two_mul, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq u
    linear_combination (q - q ^ 3 / 3 - (p - p ^ 3 / 3)) * v.y ^ 2 * (-this)

/-- The borders of the cells. -/
noncomputable def ph (i : ℕ) : ℝ := -Real.pi + i * (Real.pi / 12)
noncomputable def hg (j : ℕ) : ℝ := j / 6

/-- The four rays by number. -/
noncomputable def pick (Z W : Vec) (d : ℕ) : Vec := if d = 0 then ⟨1, 0, 0⟩ else if d = 1 then ⟨0, 1, 0⟩ else if d = 2 then Z else W

/-- **The upper bound from a choice on every cell.** -/
theorem grid_le {X Y K : E} (h : Frame K X Y) (Z W : Vec) (s : ℕ → ℕ → ℕ) :
    ∫ p, low4 X Y (Z.x • X + Z.y • Y + Z.z • K) (W.x • X + W.y • Y + W.z • K) p ∂dir ≤
      1 / (2 * Real.pi) * ∑ i ∈ Finset.range 24, ∑ j ∈ Finset.range 6, cell (pick Z W (s i j)) (ph i) (ph (i + 1)) (hg j) (hg (j + 1)) := by
  have hπ := Real.pi_pos
  let Φ : ℝ × ℝ → ℝ := fun q => min (min (form ⟨1, 0, 0⟩ q.1 q.2) (form ⟨0, 1, 0⟩ q.1 q.2)) (min (form Z q.1 q.2) (form W q.1 q.2))
  have cΦ : Continuous Φ := ((continuous_form _).min (continuous_form _)).min ((continuous_form _).min (continuous_form _))
  have Φle : ∀ q d, Φ q ≤ form (pick Z W d) q.1 q.2 := by
    intro q d; unfold pick; split_ifs
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have f0 : ∀ v z u, 0 ≤ form v z u := fun v z u => sq_nonneg _
  have m := mean_cyl h (f := low4 X Y (Z.x • X + Z.y • Y + Z.z • K) (W.x • X + W.y • Y + W.z • K)) (by unfold low4; fun_prop)
    (fun p => by simp only [low4, inner_neg_left, neg_sq, norm_neg]) (fun p => by unfold low4; positivity) cΦ
    (fun q => le_min (le_min (f0 _ _ _) (f0 _ _ _)) (le_min (f0 _ _ _) (f0 _ _ _))) (by
      intro p hp
      have p0 : p ≠ 0 := by rintro rfl; simp at hp
      have n := norm_pos_iff.2 p0
      obtain ⟨e1, e2, e3⟩ := pt_eq h p0
      have key : ∀ v : Vec, ⟪p, v.x • X + v.y • Y + v.z • K⟫_ℝ ^ 2 = ‖p‖ ^ 2 * form v (Independent.ht K p) (Independent.an X Y p) := by
        intro v
        simp only [inner_add_right, real_inner_smul_right, form]
        rw [e1, e2, e3]; ring
      have k1 := key ⟨1, 0, 0⟩
      have k2 := key ⟨0, 1, 0⟩
      simp only [one_smul, zero_smul, add_zero, zero_add] at k1 k2
      have s : 0 ≤ ‖p‖ ^ 2 := by positivity
      rw [low4, k1, k2, key Z, key W, ← mul_min_of_nonneg _ _ s, ← mul_min_of_nonneg _ _ s, ← mul_min_of_nonneg _ _ s,
        mul_div_cancel_left₀ _ (by positivity)])
  rw [m]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have cI : ∀ p q : ℝ, Continuous fun u => ∫ z in p..q, Φ (z, u) := fun p q =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun u z => Φ (z, u)) (by fun_prop) p q
  have cz : ∀ u, Continuous fun z => Φ (z, u) := fun u => by fun_prop
  have e1 : ∀ u, ∫ z in (0:ℝ)..1, Φ (z, u) = ∑ j ∈ Finset.range 6, ∫ z in hg j..hg (j + 1), Φ (z, u) := by
    intro u
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => (cz u).intervalIntegrable _ _]
    simp [hg]
  have e2 : ∫ u in (-Real.pi)..Real.pi, ∫ z in (0:ℝ)..1, Φ (z, u) = ∑ i ∈ Finset.range 24, ∫ u in ph i..ph (i + 1), ∫ z in (0:ℝ)..1, Φ (z, u) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => (cI 0 1).intervalIntegrable _ _]
    congr 1 <;> simp only [ph] <;> push_cast <;> ring
  rw [e2]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [e1]
  rw [intervalIntegral.integral_finsetSum fun j _ => (cI _ _).intervalIntegrable _ _]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have hj' : (j:ℝ) + 1 ≤ 6 := by exact_mod_cast hj
  have p0 : 0 ≤ hg j := by unfold hg; positivity
  have pq : hg j ≤ hg (j + 1) := by unfold hg; push_cast; linarith
  have q1 : hg (j + 1) ≤ 1 := by unfold hg; push_cast; linarith
  rw [← int_cell _ _ _ p0 pq q1]
  have cf := continuous_form (pick Z W (s i j))
  refine intervalIntegral.integral_mono_on (by unfold ph; push_cast; linarith) ((cI _ _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun u z => form _ z u) (by fun_prop) _ _) _ _) fun u _ => ?_
  exact intervalIntegral.integral_mono_on pq ((cz u).intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun z _ => Φle _ _

end OddCycleMean
