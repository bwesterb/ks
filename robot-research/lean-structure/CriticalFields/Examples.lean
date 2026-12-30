import CriticalFields.Main
import CriticalFields.Degrees
import CosineField.Examples

/-!
# Controls

* `delete_colourable`: what `IsCriticalKS` says about the rays left after a deletion.
* `critical_not_smallest`: every ray needed does not mean smallest (remark at the start of 049c).
* `six_needed`: the reading-off of section 1 fails without the diagonals `e i + e j`.
* `start_field`: at the whole-number position `F = ℚ`; `mixed_field`: a field on 50 rays with a
  transcendental generator.
-/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace CriticalFields.Examples

/-- **Deleting any ray leaves a set with a colouring.** -/
theorem delete_colourable {V : Type} [Fintype V] {x : V → E} (h : IsCriticalKS x) (q : V) :
    ¬IsKS fun v : {v // v ≠ q} => x v := by
  classical
  intro hk
  obtain ⟨c, -, hc, ht⟩ := h.critical.needed q
  obtain ⟨u, v, w, e1, e2, e3, a, b, d, hu, hv, hw⟩ := hk.uncolourable (Subtype.val ⁻¹' c)
    fun v hv w hw e h0 => hc _ hv _ hw ⟨fun h => e (Subtype.ext h), h0⟩
  have n : ∀ {v w : {v // v ≠ q}}, v ≠ w → v.1 ≠ w.1 := fun e h => e (Subtype.ext h)
  obtain ⟨z, hz, hzc⟩ := ht {u.1, v.1, w.1} (tri_of_adj ⟨n e1, a⟩ ⟨n e2, b⟩ ⟨n e3, d⟩)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨u.2.symm, v.2.symm, w.2.symm⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact hu hzc
  · exact hv hzc
  · exact hw hzc

/-- **Every ray needed, but not smallest**: the 36 rays, because of the 31 of Conway and Kochen. -/
theorem critical_not_smallest : IsCriticalKS start36 ∧ ¬IsSmallestKS start36 :=
  ⟨start36_isCriticalKS, fun h => h.least 31 (by simp) ⟨Fin 31, inferInstance, _, by simp,
    Exchange.Examples.ck_isKS⟩⟩

/-- **The diagonals are needed in section 1**: five rays with the axes among them, and a ratio of
coordinates outside `F`. -/
theorem six_needed : ∃ x : Fin 5 → E, (∀ v, x v ≠ 0) ∧
    (∀ i : Fin 3, ∃ v, ∃ r : ℝ, r ≠ 0 ∧ x v = r • Fields.toE (Pi.single i 1)) ∧
    ∃ v i j, x v i / x v j ∉ cosField x := by
  refine ⟨CosineField.Examples.five, CosineField.Examples.uncolourable_needed.1, fun i => ?_, 4, 0, 2, ?_⟩
  · refine ⟨CosineField.Examples.ax i, 1, one_ne_zero, ?_⟩
    ext j; fin_cases i <;> fin_cases j <;> simp [CosineField.Examples.five, CosineField.Examples.ax, Fields.toE]
  · intro h
    have h' := CosineField.Examples.five_field h
    have e : CosineField.Examples.five 4 0 / CosineField.Examples.five 4 2 = 1 / √2 := by
      simp [CosineField.Examples.five]
    rw [e] at h'
    exact CosineField.Examples.not_mem_Q irrational_sqrt_two (by
      simpa using CosineField.Examples.Q.inv_mem h')

/-- At `t = 4/5` the field is `ℚ`. -/
theorem start_field : cosField (motion (4/5)) = (algebraMap ℚ ℝ).fieldRange := by
  obtain ⟨ε, hε, h⟩ := motion_near
  rw [motion_field (h (4/5) (by simpa using hε)).1.ne_zero, sOf_start]
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    rintro r (rfl | rfl)
    · exact ⟨4/5, by norm_num⟩
    · exact ⟨-8/5, by norm_num⟩
  · rintro _ ⟨q, rfl⟩; simp

/-- `ℚ(√2, π)` on 50 rays, every ray needed. -/
theorem mixed_field : ∃ x : Fin 50 → E, IsCriticalKS x ∧ cosField x = Subfield.closure {√2, Real.pi} := by
  obtain ⟨_, -, h⟩ := fifty_two_generators
  obtain ⟨x, a, -, b⟩ := h √2 Real.pi
  exact ⟨x, a, b⟩

end CriticalFields.Examples
