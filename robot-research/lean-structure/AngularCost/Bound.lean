import AngularCost.Price

/-! The inequality, and what equality says about every base. -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting

namespace AngularCost

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Set V} {p : E}

theorem nonempty_of_stuck (h : ¬CanSwitchOff x T A) : T.Nonempty := by
  by_contra e
  rw [Finset.not_nonempty_iff_eq_empty] at e
  exact h ⟨∅, fun _ h => absurd h (Set.notMem_empty _), fun _ _ => Set.notMem_empty _, by simp [e]⟩

/-- A name for the mark of every base. -/
theorem Capped.mark (C : Capped x T A p) (h : ¬CanSwitchOff x T A) : ∃ m : Finset V → V, (∀ t ∈ T, m t ∈ t ∧ m t ∈ A) ∧
    ∀ f : V → ℝ, ∑ s ∈ usedMarks T A, (times T s : ℝ) * f s = ∑ t ∈ T, f (m t) := by
  obtain ⟨t₀, h₀⟩ := nonempty_of_stuck h
  obtain ⟨s₀, -, -⟩ := C.marked t₀ h₀
  have hm : ∀ t : Finset V, ∃ s, t ∈ T → s ∈ t ∧ s ∈ A := fun t => by
    by_cases ht : t ∈ T
    · obtain ⟨s, h1, h2⟩ := C.marked t ht; exact ⟨s, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨s₀, fun k => absurd k ht⟩
  choose m hm using hm
  exact ⟨m, hm, fun f => sum_marks (fun t ht => C.exactly_one ht) f m hm⟩

theorem Capped.orth (C : Capped x T A p) : ∀ t ∈ T, ∀ u ∈ t, ∀ w ∈ t, u ≠ w → ⟪x u, x w⟫_ℝ = 0 := fun t ht => base_orth (C.base t ht)

theorem Capped.sum_loss_le (C : Capped x T A p) (h : ¬CanSwitchOff x T A) :
    ∑ t ∈ T, loss x A p t ≤ ∑ s ∈ usedMarks T A, (times T s : ℝ) * cost p (x s) := by
  obtain ⟨m, hm, e⟩ := C.mark h
  rw [e]; exact Finset.sum_le_sum fun t ht => (C.loss_le ht (hm t ht).1 (hm t ht).2).1

/-- **The angular cost.** -/
theorem Capped.pi_le (C : Capped x T A p) (h : ¬CanSwitchOff x T A) : Real.pi ≤ ∑ s ∈ usedMarks T A, (times T s : ℝ) * cost p (x s) :=
  (spin_bound C.unit C.ne_zero C.orth h).trans (C.sum_loss_le h)

/-- **Equality**: the losses add up to `π`, the loss of every base is the cost of its mark, and every base has a horizontal unmarked ray. -/
theorem Capped.tight (C : Capped x T A p) (h : ¬CanSwitchOff x T A) (eq : ∑ s ∈ usedMarks T A, (times T s : ℝ) * cost p (x s) = Real.pi) :
    ∑ t ∈ T, loss x A p t = Real.pi ∧ (∀ t ∈ T, ∀ s ∈ t, s ∈ A → loss x A p t = cost p (x s)) ∧ ∀ t ∈ T, ∃ w ∈ t, w ∉ A ∧ ⟪p, x w⟫_ℝ = 0 := by
  have h1 := le_antisymm ((C.sum_loss_le h).trans eq.le) (spin_bound C.unit C.ne_zero C.orth h)
  obtain ⟨m, hm, e⟩ := C.mark h
  have h2 : ∀ t ∈ T, loss x A p t = cost p (x (m t)) :=
    (Finset.sum_eq_sum_iff_of_le fun t ht => (C.loss_le ht (hm t ht).1 (hm t ht).2).1).1 (by rw [h1, ← eq, e])
  refine ⟨h1, fun t ht s hs sA => ?_, fun t ht => (C.loss_le ht (hm t ht).1 (hm t ht).2).2 (h2 t ht)⟩
  rw [(C.exactly_one ht).unique ⟨hs, sA⟩ (hm t ht)]; exact h2 t ht

theorem tan_sq_lt_one {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < Real.pi / 4) : Real.tan θ ^ 2 < 1 := by
  have a : 0 ≤ Real.tan θ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 (by linarith [Real.pi_pos])
  have b : Real.tan θ < 1 := by
    rw [← Real.tan_pi_div_four]; exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1
  nlinarith

/-- **The common radius**: if all used marks are within `ρ` of `p`, there are at least three bases and `ρ` is at least the least radius. -/
theorem Capped.radius (C : Capped x T A p) (h : ¬CanSwitchOff x T A) {ρ : ℝ} (hρ : ∀ s ∈ usedMarks T A, lineAngle p (x s) ≤ ρ) (h4 : ρ < Real.pi / 4) :
    3 ≤ T.card ∧ leastRadius T.card ≤ ρ := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm, e⟩ := C.mark h
  have mem : ∀ t ∈ T, m t ∈ usedMarks T A := fun t ht => Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, ht, (hm t ht).1⟩, (hm t ht).2⟩
  obtain ⟨t₀, h₀⟩ := nonempty_of_stuck h
  have r0 : 0 ≤ ρ := (lineAngle_mem _ _).1.trans (hρ _ (mem t₀ h₀))
  have k := C.pi_le h
  rw [e] at k
  have le : ∀ t ∈ T, cost p (x (m t)) ≤ Real.arcsin (Real.tan ρ ^ 2) := fun t ht => by
    have a := (lineAngle_mem p (x (m t))).1
    have b := hρ _ (mem t ht)
    have c : Real.tan (lineAngle p (x (m t))) ≤ Real.tan ρ := by
      rcases b.eq_or_lt with b | b
      · rw [b]
      · exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) b).le
    have d := Real.tan_nonneg_of_nonneg_of_le_pi_div_two a (by linarith)
    exact Real.arcsin_le_arcsin (by gcongr)
  have k2 := k.trans (Finset.sum_le_sum le)
  rw [Finset.sum_const, nsmul_eq_mul] at k2
  have t1 := tan_sq_lt_one r0 h4
  have q : Real.arcsin (Real.tan ρ ^ 2) < Real.pi / 2 := by
    rw [Real.arcsin_lt_pi_div_two]; exact t1
  have q0 : 0 ≤ Real.arcsin (Real.tan ρ ^ 2) := Real.arcsin_nonneg.2 (sq_nonneg _)
  have c3 : 3 ≤ T.card := by
    by_contra! c
    have : (T.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : T.card ≤ 2)
    nlinarith
  refine ⟨c3, ?_⟩
  have cT : (3 : ℝ) ≤ T.card := by exact_mod_cast c3
  have k3 : Real.pi / T.card ≤ Real.arcsin (Real.tan ρ ^ 2) := by rw [div_le_iff₀ (by linarith)]; linarith
  have k4 : Real.sin (Real.pi / T.card) ≤ Real.tan ρ ^ 2 := by
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by have : 0 ≤ Real.pi / T.card := by positivity
                                                       linarith) q.le k3
    rwa [Real.sin_arcsin (by have := sq_nonneg (Real.tan ρ); linarith) t1.le] at this
  have k5 := Real.tan_nonneg_of_nonneg_of_le_pi_div_two r0 (by linarith)
  unfold leastRadius
  calc _ ≤ Real.arctan (Real.tan ρ) := Real.arctan_mono (Real.sqrt_le_iff.2 ⟨k5, k4⟩)
    _ = ρ := Real.arctan_tan (by linarith) (by linarith)

end AngularCost
