import AngularCost.Main

/-!
# Generalisations (not in the text)

`any_marks`: the marked rays may be anywhere, the required sets may be any sets of pairwise perpendicular rays.
`some_marks`: marks in the cap, but required bases without a mark are allowed; each costs `f(b₁) + f(b₂) + f(b₃) - π/2`.
`every_base_needed`: the examples of section 1 are minimal.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches

namespace AngularCost

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Set V} {p : E}

/-- **Any marks, any required sets.**  `A` is any set of rays and `T` any finite list of sets of pairwise perpendicular nonzero rays (bases, right angles, single rays).
If the rays of `A` cannot all be 0, then for every unit vector `p`: `∑_t (π - ∑ (π/2 - f(v))) ≥ π`, the inner sum over the unmarked rays `v` of `t`. -/
theorem any_marks (hp : ‖p‖ = 1) (hx : ∀ v, x v ≠ 0) (hT : ∀ t ∈ T, ∀ u ∈ t, ∀ w ∈ t, u ≠ w → ⟪x u, x w⟫_ℝ = 0) (h : ¬CanSwitchOff x T A) :
    Real.pi ≤ ∑ t ∈ T, (Real.pi - ∑ v ∈ t with v ∉ A, (Real.pi / 2 - tilt p (x v))) := spin_bound hp hx hT h

/-- Every term of `any_marks` is at least 0 (it is half the missed length). -/
theorem any_marks_nonneg (hp : ‖p‖ = 1) (hx : ∀ v, x v ≠ 0) {t : Finset V} (ht : ∀ u ∈ t, ∀ w ∈ t, u ≠ w → ⟪x u, x w⟫_ℝ = 0) :
    0 ≤ Real.pi - ∑ v ∈ t with v ∉ A, (Real.pi / 2 - tilt p (x v)) := loss_nonneg hp hx ht

theorem marks_by_base (f : V → ℝ) : ∑ s ∈ usedMarks T A, (times T s : ℝ) * f s = ∑ t ∈ T, ∑ s ∈ t with s ∈ A, f s := by
  have e : ∀ s, (times T s : ℝ) * f s = ∑ t ∈ T, if s ∈ t then f s else 0 := fun s => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s; simp only [usedMarks, Finset.mem_filter, Finset.mem_biUnion, id]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨t, ht, h.1⟩, h.2⟩, h.1⟩⟩

/-- **Required bases without a mark.**  The marks are in the open cap of 45 degrees; a required base without a mark is charged `f(b₁) + f(b₂) + f(b₃) - π/2`. -/
theorem some_marks (hp : ‖p‖ = 1) (hx : ∀ v, x v ≠ 0) (hT : ∀ t ∈ T, IsBase x t) (cap : ∀ s ∈ A, lineAngle p (x s) < Real.pi / 4) (h : ¬CanSwitchOff x T A) :
    Real.pi ≤ ∑ s ∈ usedMarks T A, (times T s : ℝ) * Real.arcsin (Real.tan (lineAngle p (x s)) ^ 2) +
      ∑ t ∈ T with ∀ s ∈ t, s ∉ A, (∑ v ∈ t, tilt p (x v) - Real.pi / 2) := by
  refine (spin_bound hp hx (fun t ht => base_orth (hT t ht)) h).trans ?_
  rw [marks_by_base fun s => Real.arcsin (Real.tan (lineAngle p (x s)) ^ 2), Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  by_cases c : ∀ s ∈ t, s ∉ A
  · rw [ite_eq_left c, Finset.filter_eq_empty_iff.2 c, Finset.sum_empty, zero_add]
    unfold loss
    rw [Finset.filter_true_of_mem c, Finset.sum_sub_distrib, Finset.sum_const, (hT t ht).2]
    simp only [nsmul_eq_mul]; push_cast; linarith
  · rw [ite_eq_right c, add_zero]
    push Not at c
    obtain ⟨s, hs, sA⟩ := c
    have C : Capped x {t} A p := ⟨hp, hx, fun t' h' => by rw [Finset.mem_singleton.1 h']; exact hT t ht, cap, fun t' h' => by
      rw [Finset.mem_singleton.1 h']; exact ⟨s, hs, sA⟩⟩
    have m : t ∈ ({t} : Finset (Finset V)) := Finset.mem_singleton_self t
    have e : t.filter (· ∈ A) = {s} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun k => (C.exactly_one m).unique k ⟨hs, sA⟩, fun k => k ▸ ⟨hs, sA⟩⟩
    rw [e, Finset.sum_singleton]
    exact (C.loss_le m hs sA).1

/-- **The examples are minimal**: after leaving out any of the `2 m` required bases all marks can be 0. -/
theorem every_base_needed {a b : E} (hp : ‖p‖ = 1) (X : Axes p a b) {m : ℕ} [NeZero m] (hm : m % 4 = 3) {T' : Finset (Finset (Place m))}
    (h : T' ⊂ ringBases m) : CanSwitchOff (ringRay p a b m) T' (ringMarks m) := by
  by_contra k
  have hpi := Real.pi_pos
  have C := ring_capped hp X (m := m) (by omega)
  have C' : Capped (ringRay p a b m) T' (ringMarks m) p := ⟨C.unit, C.ne_zero, fun t ht => C.base t (h.1 ht), C.cap, fun t ht => C.marked t (h.1 ht)⟩
  have l := C'.pi_le k
  obtain ⟨g, hg, e⟩ := C'.mark k
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [e, Finset.sum_congr rfl fun t ht => show cost p (ringRay p a b m (g t)) = Real.pi / (2 * m) by
    unfold cost; rw [ringMark_angle hp X (by omega) (hg t ht).2, (height_mem (by omega)).2.2], Finset.sum_const, nsmul_eq_mul] at l
  have c := Finset.card_lt_card h
  rw [ringBases_card] at c
  have c' : (T'.card : ℝ) < 2 * m := by exact_mod_cast c
  have : (T'.card : ℝ) * (Real.pi / (2 * m)) < 2 * m * (Real.pi / (2 * m)) := mul_lt_mul_of_pos_right c' (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at this
  linarith

end AngularCost
