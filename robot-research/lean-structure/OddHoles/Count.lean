import OddHoles.Average

/-! # The number of odd holes from a mean value (052, (2) and (3)) -/

open MeasureTheory Set TriangleRules Classical
open Polygon StarBases PatternRule
open scoped InnerProductSpace

namespace OddHoles
variable {V : Type} {x : V → E}

lemma leastOn_nonneg (C : Finset V) (p : E) : 0 ≤ leastOn x C p := by
  unfold leastOn; split_ifs with h
  · exact (Finset.le_inf'_iff h _).2 fun v _ => cosSq_nonneg p v
  · exact le_refl _

lemma leastOn_le {C : Finset V} {v : V} (hv : v ∈ C) (p : E) : leastOn x C p ≤ cosSq x p v := by
  rw [leastOn, dite_eq_left ⟨v, hv⟩]; exact Finset.inf'_le _ hv

lemma exists_least {C : Finset V} (h : C.Nonempty) (p : E) : ∃ v ∈ C, leastOn x C p = cosSq x p v := by
  rw [leastOn, dite_eq_left h]; exact Finset.exists_mem_eq_inf' h _

lemma measurable_leastOn (C : Finset V) : Measurable (leastOn x C) := by
  unfold leastOn; split_ifs with h
  · have : (fun p => C.inf' h (cosSq x p)) = C.inf' h fun v p => cosSq x p v := by ext p; rw [Finset.inf'_apply]
    rw [this]
    exact Finset.inf'_induction h _ (fun f hf g hg => hf.inf hg) fun v _ => by unfold cosSq; fun_prop
  · exact measurable_const

lemma cosSq_le_one (hx : BowTies.IsRays x) (p : E) (v : V) : cosSq x p v ≤ 1 := by
  by_cases hp : p = 0
  · simp [cosSq, hp]
  · simpa using (cosWeights hx hp).clique {v} (by simp)

lemma hole_nonempty {G : SimpleGraph V} {C : Finset V} (h : IsOddHole G C) : C.Nonempty := by
  obtain ⟨k, hk, -, e, he⟩ := h
  exact ⟨e ⟨0, by omega⟩, (he _).2 ⟨_, rfl⟩⟩

lemma integrable_leastOn (hx : BowTies.IsRays x) (C : Finset V) : Integrable (leastOn x C) dir := by
  refine Integrable.of_bound (measurable_leastOn C).aestronglyMeasurable 1 (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (leastOn_nonneg C p)]
  by_cases h : C.Nonempty
  · obtain ⟨v, -, e⟩ := exists_least (x := x) h p
    rw [e]; exact cosSq_le_one hx p v
  · simp [leastOn, h]

/-- **From (3) to (2)**: with the mean `β`, the largest multiplicities on the odd holes sum to at least `1/β`. -/
theorem sum_mean [Fintype V] (hd : HolesDecide (orthGraph x)) {β : ℝ} (hβ : HoleMean β) (hx : BowTies.IsRays x) {T : Finset (Finset V)}
    (hT : Turns.Bases x T) (unc : GraphUncolourable (orthGraph x) T) :
    1 ≤ β * ((∑ C ∈ oddHoles x, C.sup (mult T) : ℕ) : ℝ) := by
  have hne : ∀ᵐ p ∂dir, p ≠ 0 := TakeOver.dir_ac.ae_le (Measure.ae_ne volume 0)
  have same : holesIn x univ = oddHoles x := by ext C; simp [holesIn, oddHoles]
  have pt : ∀ p : E, p ≠ 0 → 1 ≤ ∑ C ∈ oddHoles x, ((C.sup (mult T) : ℕ) : ℝ) * leastOn x C p := by
    intro p hp
    have hC : ∀ C ∈ oddHoles x, C.Nonempty := fun C h => hole_nonempty (by simpa [oddHoles] using h)
    have hV : Nonempty V := by
      obtain ⟨t, ht, -⟩ := unc_finset unc (A := ∅) (by simp [Indep])
      obtain ⟨v, -⟩ := Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num : 0 < t.card)
      exact ⟨v⟩
    choose! y y1 y2 using fun C h => exists_least (x := x) (hC C h) p
    have := choice_within hd hx hT hp (W := univ) (fun _ _ _ _ => .inl trivial) (fun A hA _ => unc_finset unc hA) y
      (fun C h => y1 C (same ▸ h))
    rw [same] at this
    refine this.trans (Finset.sum_le_sum fun C h => ?_)
    rw [y2 C h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.le_sup (y1 C h)) (cosSq_nonneg _ _)
  have I : ∀ C ∈ oddHoles x, Integrable (fun p => ((C.sup (mult T) : ℕ) : ℝ) * leastOn x C p) dir := fun C _ => (integrable_leastOn hx C).const_mul _
  calc (1 : ℝ) = ∫ _, 1 ∂dir := by simp
    _ ≤ ∫ p, ∑ C ∈ oddHoles x, ((C.sup (mult T) : ℕ) : ℝ) * leastOn x C p ∂dir :=
        integral_mono_ae (integrable_const _) (integrable_finsetSum _ I) (by filter_upwards [hne] with p hp; exact pt p hp)
    _ = ∑ C ∈ oddHoles x, ((C.sup (mult T) : ℕ) : ℝ) * ∫ p, leastOn x C p ∂dir := by
        rw [integral_finsetSum _ I]; simp only [integral_const_mul]
    _ ≤ ∑ C ∈ oddHoles x, ((C.sup (mult T) : ℕ) : ℝ) * β :=
        Finset.sum_le_sum fun C h => mul_le_mul_of_nonneg_left (hβ x C hx (by simpa [oddHoles] using h)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, Nat.cast_sum]; ring

/-- **Without an isoperimetric inequality**: two neighbours on the hole already give `β = 1/3 - 2/(3π) = 0.1211…`. -/
theorem holeMean_two : HoleMean (1 / 3 - 2 / (3 * Real.pi)) := by
  intro V x C hx hC
  obtain ⟨v, hv⟩ := hole_nonempty hC
  obtain ⟨w, hw, hvw⟩ := hole_next hC hv
  obtain ⟨n, hn⟩ := Polygon.exists_third (norm_un (hx.ne_zero v)) (norm_un (hx.ne_zero w)) (un_frame hx hvw)
  have fr : Frame n (un (x v)) (un (x w)) := hn
  rw [← mean_two fr]
  have hne : ∀ᵐ p ∂dir, p ≠ 0 := TakeOver.dir_ac.ae_le (Measure.ae_ne volume 0)
  have e : ∀ p : E, p ≠ 0 → ∀ u, cosSq x p u = ⟪p, un (x u)⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
    intro p hp u
    have h1 := norm_ne_zero_iff.2 hp
    have h2 := norm_ne_zero_iff.2 (hx.ne_zero u)
    simp only [cosSq, un, real_inner_smul_right]; field_simp
  have le : ∀ p : E, p ≠ 0 → leastOn x C p ≤ low2 (un (x v)) (un (x w)) p := by
    intro p hp
    rw [low2, ← min_div_div_right (by positivity), ← e p hp, ← e p hp]
    exact le_min (leastOn_le hv p) (leastOn_le hw p)
  refine integral_mono_ae (integrable_leastOn hx C) ?_ (by filter_upwards [hne] with p hp; exact le p hp)
  refine Integrable.of_bound measurable_low2.aestronglyMeasurable 1 ?_
  filter_upwards [hne] with p hp
  rw [low2, ← min_div_div_right (by positivity), ← e p hp, ← e p hp, Real.norm_eq_abs, abs_of_nonneg (le_min (cosSq_nonneg _ _) (cosSq_nonneg _ _))]
  exact (min_le_left _ _).trans (cosSq_le_one hx p v)

end OddHoles
