import TwoChoices.Table

/-!
# Further consequences

The general forms of the main theorems are in `Core.lean` (any inner product space, real or complex, clauses with
two orthogonal options), `Bases.lean` (bases of a real or complex space of any finite dimension) and
`TurnCore.lean`.  Here: two consequences in ℝ³.
-/

open scoped InnerProductSpace
open Real TriangleRules Interval

namespace TwoChoices

variable {V : Type} {x : V → E} {T F : Finset (Finset V)}

/-- **The sharper version for a known graph** (math-model 003, last section).  Omit `z t` in every base.  If the
walk omits no ray more than `D` times, the squared cosines with the *different* omitted rays `Z` that occur
add up to at least `(F(r)+F(s)) / 2D`; in particular these rays do not lie in a plane. -/
theorem omitted_rays [DecidableEq V] (hT : Realizes x T) (hu : VectorUncolourable x T) (z : Finset V → V)
    (hz : ∀ t ∈ T, z t ∈ t) :
    ∃ (m : Finset V → ℕ) (r s : ℕ), (∀ t, m t ≤ 2) ∧ Odd r ∧ Odd s ∧ 3 ≤ r ∧ 3 ≤ s ∧
      r + s = 2 * ∑ t ∈ T, m t ∧
      ∀ Z : Finset V, Z = (T.filter fun t => 0 < m t).image z →
      (∀ D : ℕ, 0 < D → (∀ w ∈ Z, ∑ t ∈ T with z t = w, m t ≤ D) → ∀ p : E, p ≠ 0 →
        (oddLoss r + oddLoss s) / (2 * D) ≤ ∑ w ∈ Z, csq p (x w)) ∧
      ∀ p : E, p ≠ 0 → ∃ w ∈ Z, ⟪p, x w⟫_ℝ ≠ 0 := by
  obtain ⟨m, r, s, h1, h2, h3, h4, h5, h6, h⟩ := two_choices_linear hT hu z hz
  refine ⟨m, r, s, h1, h2, h3, h4, h5, h6, ?_⟩
  rintro Z rfl
  set Z := (T.filter fun t => 0 < m t).image z with hZ
  have hsum : ∀ p, ∑ t ∈ T, (m t : ℝ) * csq p (x (z t))
      = ∑ w ∈ Z, (∑ t ∈ T with z t = w, (m t : ℝ)) * csq p (x w) := by
    intro p
    have a1 : ∑ t ∈ T, (m t : ℝ) * csq p (x (z t)) = ∑ t ∈ T.filter (fun t => 0 < m t), (m t : ℝ) * csq p (x (z t)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases Nat.eq_zero_or_pos (m t) with h | h
      · simp [h]
      · simp [h]
    rw [a1, ← Finset.sum_fiberwise_of_maps_to (g := z) (t := Z) fun t ht => Finset.mem_image_of_mem z ht]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases Nat.eq_zero_or_pos (m t) with h | h
    · simp [h]
    · by_cases hw : z t = w
      · simp [h, hw]
      · simp [hw]
  constructor
  · intro D hD hDm p hp
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have := h p hp
    rw [hsum] at this
    have h7 : ∑ w ∈ Z, (∑ t ∈ T with z t = w, (m t : ℝ)) * csq p (x w) ≤ D * ∑ w ∈ Z, csq p (x w) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun w hw =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hDm w hw) (csq_nonneg _ _)
    rw [div_le_iff₀ (by positivity)]; linarith
  · intro p hp
    by_contra! hn
    have := h p hp
    rw [hsum, Finset.sum_eq_zero fun w hw => by unfold csq; rw [hn w hw]; simp] at this
    linarith [oddLoss_pos h4, oddLoss_pos h5]

/-- **One untouched base** and no arrow between options never force `v` to 0, however many touched bases
there are.  (Math-model 007 has more; here it follows from the budget, as `N ≤ 2`.) -/
theorem one_untouched (hF : Realizes x F) {v : V} (hv : x v ≠ 0)
    (hf : Cutting.Forces x (F : Set (Finset V)) v) (h1 : untouched x (x v) F = 1) :
    ∃ u y, IsOption x (x v) F u ∧ IsOption x (x v) F y ∧ Arrow x (x v) F u y := by
  by_contra! hn
  obtain ⟨hU, h2, h3⟩ := turn_budget hF hv hf (paths_one hn) rfl rfl rfl
  have hMU := sum_least_le hv hF
  have hM0 : 0 ≤ ∑ t ∈ F, least x (x v) t := Finset.sum_nonneg fun t _ => least_nonneg _ _
  have := lower_of_check (u := 1) (n := 2) (m := 1 / 3) hU h1.le
    (le_min untouched_le (Nat.le_mul_of_pos_right _ (by omega))) (by rw [h1]; omega) hM0 hMU (h2.trans h3) (by
      have a := turn_lt (y := 1 / 3 / (1 : ℕ)) (θ := 0.62) (by norm_num) (by norm_num)
      have b := turn_lt (y := 1 / 3 / (2 : ℕ)) (θ := 0.43) (by norm_num) (by norm_num)
      push_cast at a b ⊢
      linarith [pi_gt_three])
  rw [h1] at hMU
  norm_num at hMU; linarith

end TwoChoices
