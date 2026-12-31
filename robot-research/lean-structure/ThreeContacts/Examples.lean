import ThreeContacts.Sharp
import ThreeContacts.Consequences

/-! Controls: the hypothesis "three different rays" cannot be left out. -/

open Matrix

namespace ThreeContacts

/-- Two equal blockers: three placements with three different rays `f 0`. -/
def w0 : Fin 3 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 0, 1], ![1, 0, 0]]
def pl (s : ℝ) : Fin 3 → Fin 3 → ℝ := ![![1, s, 0], ![-s, 1, 0], ![0, 0, 1]]

theorem pl_placement (s : ℝ) : IsPlacement w0 (pl s) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · fin_cases i
    · exact ne_of 0 (by simp [pl])
    · exact ne_of 1 (by simp [pl])
    · exact ne_of 2 (by simp [pl])
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [pl, dot3]
  · fin_cases i <;> simp [pl, w0, dot3]

/-- **Control.**  With two blockers on one ray a loose base can have infinitely many placements. -/
theorem infinite_placements : (rays '' {f | IsPlacement w0 f}).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun s : ℝ => rays (pl s)) (fun s t h => ?_)
    fun s => ⟨_, pl_placement s, rfl⟩
  have h0 : rays (pl s) 0 = rays (pl t) 0 := congrFun h 0
  have : pl t 0 ∈ rays (pl s) 0 := by rw [h0]; exact Submodule.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
  have e0 := congrFun hr 0
  have e1 := congrFun hr 1
  simp [pl] at e0 e1
  rw [e0, one_mul] at e1
  exact e1

/-- Rotation about the third axis, by a rational parameter. -/
noncomputable def spin (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 - s ^ 2) / (1 + s ^ 2), -(2 * s / (1 + s ^ 2)), 0;
     2 * s / (1 + s ^ 2), (1 - s ^ 2) / (1 + s ^ 2), 0; 0, 0, 1]

/-- **Control.**  Three different rays on one side are not enough: with `a 0 = a 1` there can be
infinitely many rotations, even if `b` is a base. -/
theorem infinite_rotations : (∀ i j, i ≠ j → Different (e3 i) (e3 j)) ∧
    (Contacts w0 e3).Infinite := by
  refine ⟨e3_different, Set.infinite_of_injective_forall_mem (f := spin) (fun s t h => ?_) fun s => ?_⟩
  · have p : (1 + s ^ 2) ≠ 0 := by positivity
    have q : (1 + t ^ 2) ≠ 0 := by positivity
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 0
    simp [spin] at h0 h1
    field_simp at h0 h1
    have e : s ^ 2 = t ^ 2 := by linarith
    rw [e] at h1
    exact mul_right_cancel₀ q (by linear_combination h1)
  · have p : (1 + s ^ 2) ≠ 0 := by positivity
    refine ⟨⟨?_, ?_⟩, fun i => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [spin, mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
    · simp [spin, det_fin_three]; field_simp; ring
    · fin_cases i <;> simp only [dot3, mv] <;> simp [spin, w0, e3]

end ThreeContacts
