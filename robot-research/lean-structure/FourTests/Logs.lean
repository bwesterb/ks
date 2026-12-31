import FourTests.Lists

/-! Section 2: the maximiser of the sum of logarithms, and the equivalence of one frame and an average. -/

open Matrix Filter Topology

namespace FourTests

variable {ι : Type} [Fintype ι]

theorem score_comb (T : Test) (U V : M3) (a b : ℝ) : T.score (a • U + b • V) = a * T.score U + b * T.score V := by
  simp [Test.score, dotProduct, Fin.sum_univ_three, Matrix.col]; ring

theorem score_continuous (T : Test) : Continuous T.score := by
  unfold Test.score Matrix.col dotProduct; fun_prop

/-- The sum of logarithms. -/
noncomputable def logs (T : ι → Test) (a : ι → ℝ) (W : M3) : ℝ := ∑ j, a j * Real.log ((T j).score W - (T j).t)

theorem score_le_one {T : Test} (hx : T.x ⬝ᵥ T.x = 1) {W : M3} (hW : W ∈ Averages) : T.score W ≤ 1 := by
  have h1 := cauchy T.x (W.col T.label)
  have h2 := contraction hW (Pi.single T.label 1)
  simp only [Matrix.mulVec_single_one, dotProduct_single, Pi.single_eq_same, mul_one] at h2
  rw [hx, one_mul] at h1
  unfold Test.score
  by_contra h; push Not at h
  nlinarith

/-- The maximum exists. -/
theorem exists_logMax (T : ι → Test) (a : ι → ℝ) (hT : ∀ j, (T j).Good) (ha : ∀ j, 0 < a j) {W₀ : M3} (h₀ : W₀ ∈ Averages) (hp₀ : Passes T W₀) :
    ∃ W, LogMax T a W := by
  classical
  let K : Set M3 := {W | W ∈ Averages ∧ ∀ j, Real.exp (logs T a W₀ / a j) ≤ (T j).score W - (T j).t}
  have low : ∀ U ∈ Averages, Passes T U → logs T a W₀ ≤ logs T a U → U ∈ K := by
    intro U hU hp hle
    refine ⟨hU, fun j => ?_⟩
    have hm : ∀ j, 0 < (T j).score U - (T j).t := fun j => sub_pos.2 (hp j)
    have h1 : ∀ j, (T j).score U - (T j).t ≤ 1 := fun j => by linarith [score_le_one (hT j).unit hU, (hT j).low, c_pos]
    have : logs T a U ≤ a j * Real.log ((T j).score U - (T j).t) := by
      unfold logs
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have : ∑ k ∈ Finset.univ.erase j, a k * Real.log ((T k).score U - (T k).t) ≤ 0 :=
        Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (ha k).le (Real.log_nonpos (hm k).le (h1 k))
      linarith
    rw [← Real.le_log_iff_exp_le (hm j), div_le_iff₀ (ha j), mul_comm]
    exact hle.trans this
  have hK : IsCompact K := by
    refine compact_averages.inter_right (t := {W | ∀ j, Real.exp (logs T a W₀ / a j) ≤ (T j).score W - (T j).t}) ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const ((score_continuous _).sub continuous_const)
  have posK : ∀ W ∈ K, ∀ j, 0 < (T j).score W - (T j).t := fun W hW j => (Real.exp_pos _).trans_le (hW.2 j)
  obtain ⟨W, hW, hmax⟩ := hK.exists_isMaxOn ⟨W₀, low W₀ h₀ hp₀ le_rfl⟩ (f := logs T a) (by
    unfold logs
    refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (ContinuousOn.log ((score_continuous _).sub continuous_const).continuousOn fun W hW => (posK W hW j).ne'))
  refine ⟨W, hW.1, fun j => sub_pos.1 (posK W hW j), fun U hU hp => ?_⟩
  by_cases hle : logs T a W₀ ≤ logs T a U
  · exact hmax (low U hU hp hle)
  · exact (not_le.1 hle).le.trans (hmax (low W₀ h₀ hp₀ le_rfl))

/-- The derivative at the maximum toward any other average is at most zero. -/
theorem first_order {T : ι → Test} {a : ι → ℝ} {W : M3} (h : LogMax T a W) {U : M3} (hU : U ∈ Averages) :
    ∑ j, a j / ((T j).score W - (T j).t) * ((T j).score U - (T j).score W) ≤ 0 := by
  obtain ⟨hW, hp, hmax⟩ := h
  have hm : ∀ j, 0 < (T j).score W - (T j).t := fun j => sub_pos.2 (hp j)
  let g : ℝ → ℝ := fun s => ∑ j, a j * Real.log ((T j).score W - (T j).t + s * ((T j).score U - (T j).score W))
  have hg : HasDerivAt g (∑ j, a j / ((T j).score W - (T j).t) * ((T j).score U - (T j).score W)) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    have h1 : HasDerivAt (fun s : ℝ => (T j).score W - (T j).t + s * ((T j).score U - (T j).score W)) ((T j).score U - (T j).score W) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((T j).score U - (T j).score W)).const_add ((T j).score W - (T j).t)
    have h2 := (h1.log (by simpa using (hm j).ne')).const_mul (a j)
    convert h2 using 1
    simp; ring
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (g (0 + s) - g 0) ≤ 0 := by
    have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, 0 < (T j).score W - (T j).t + s * ((T j).score U - (T j).score W) := by
      rw [eventually_all]; intro j
      have : ContinuousAt (fun s : ℝ => (T j).score W - (T j).t + s * ((T j).score U - (T j).score W)) 0 := by fun_prop
      exact this.eventually (lt_mem_nhds (by simpa using hm j))
    have e2 : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 := gt_mem_nhds one_pos
    filter_upwards [e1.filter_mono nhdsWithin_le_nhds, e2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h1 h2 h3
    have h3' : 0 < s := h3
    have sc : ∀ j, (T j).score ((1 - s) • W + s • U) - (T j).t = (T j).score W - (T j).t + s * ((T j).score U - (T j).score W) := fun j => by
      rw [score_comb]; ring
    have := hmax ((1 - s) • W + s • U) (convex_convexHull ℝ _ hW hU (by linarith) h3'.le (by ring)) (fun j => by have := h1 j; rw [← sc] at this; exact sub_pos.1 this)
    simp only [sc] at this
    rw [smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    simp only [g, zero_add, zero_mul, add_zero]; linarith
  exact le_of_tendsto hg.tendsto_slope_zero_right ev

theorem weighted {T : ι → Test} {a : ι → ℝ} {W : M3} (h : LogMax T a W) {U : M3} (hU : U ∈ Averages) :
    ∑ j, a j / ((T j).score W - (T j).t) * (T j).score U ≤ ∑ j, a j / ((T j).score W - (T j).t) * (T j).score W := by
  have := first_order h hU
  simp only [mul_sub, Finset.sum_sub_distrib] at this; linarith

theorem logMaximiser : LogMaximiser := by
  intro ι _ T a hT h2 ha ⟨W₀, h₀, hp₀⟩
  obtain ⟨W, hW⟩ := exists_logMax T a hT ha h₀ hp₀
  have hm : ∀ j, 0 < (T j).score W - (T j).t := fun j => sub_pos.2 (hW.2.1 j)
  obtain ⟨hR, huniq⟩ := exposedFace ι T (fun j => a j / ((T j).score W - (T j).t)) (fun j => (hT j).unit) h2 (fun j => div_pos (ha j) (hm j)) W hW.1
    (fun j => (hT j).low.trans_lt (hW.2.1 j)) (fun U hU => weighted hW hU)
  refine ⟨W, ⟨hW, hR⟩, fun U ⟨hU, _⟩ => huniq U hU.1 (le_antisymm (weighted hW hU.1) ?_)⟩
  -- the tangent inequality of the logarithm
  have hu : ∀ j, 0 < (T j).score U - (T j).t := fun j => sub_pos.2 (hU.2.1 j)
  have t : ∀ j, a j * Real.log ((T j).score U - (T j).t) ≤ a j * Real.log ((T j).score W - (T j).t) + (a j / ((T j).score W - (T j).t) * (T j).score U - a j / ((T j).score W - (T j).t) * (T j).score W) := fun j => by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hu j) (hm j))
    rw [Real.log_div (hu j).ne' (hm j).ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (ha j).le
    have h3 : a j * (((T j).score U - (T j).t) / ((T j).score W - (T j).t) - 1) = a j / ((T j).score W - (T j).t) * (T j).score U - a j / ((T j).score W - (T j).t) * (T j).score W := by
      have := (hm j).ne'; field_simp; ring
    rw [h3] at h2; linarith
  have s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => t j
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at s
  have := hU.2.2 W hW.1 hW.2.1
  linarith

/-- **An average of frames passes all the tests exactly if one frame does.** -/
theorem oneFrame : OneFrame := by
  intro ι _ T hT
  refine ⟨fun ⟨R, hR, hp⟩ => ⟨R, subset_convexHull ℝ _ hR, hp⟩, fun ⟨W, hW, hp⟩ => ?_⟩
  by_cases h2 : TwoLabels T
  · obtain ⟨R, ⟨hR, hR'⟩, -⟩ := logMaximiser ι T (fun _ => 1) hT h2 (fun _ => one_pos) ⟨W, hW, hp⟩
    exact ⟨R, hR', hR.2.1⟩
  · exact one_label (fun j => c_pos.le.trans (hT j).low) h2 hW hp

end FourTests
