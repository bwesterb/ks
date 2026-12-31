import MateConic.Main
import LinkedWings.Examples

/-!
# Controls

Over `K = ℚ` with the standard frame:

* `same_base_occurs`, `other_base_occurs`: the hypotheses of the two theorems can be met, with rays in `ℚ(√2)³` that are all different;
* `same_base_needs_unknown`: without "`x` is outside `K`" the first theorem is false for every degree (there `u,v,z` lie in one plane).
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes LinkedWings LinkedWings.Examples

namespace MateConic.Examples

/-- `w a c = a + c √2`.  `u = (√2,-1,0)`, `u' = (1,√2,0)`, `z' = (√2,-1,1)`, `z = (√2,1,-1)`, `x = u × z = (1,√2,2√2)`, `v = x × u = (2√2,4,-3)`. -/
theorem same_base_occurs : ∃ y : Fin 6 → E, SameBase ⊥ F (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) ∧ ∀ i j, i ≠ j → Differ (y i) (y j) := by
  refine ⟨![w ![1, 0, 0] ![0, 1, 2], w ![0, -1, 0] ![1, 0, 0], w ![0, 4, -3] ![2, 0, 0], w ![0, 1, -1] ![1, 0, 0], w ![1, 0, 0] ![0, 1, 0],
    w ![0, -1, 1] ![1, 0, 0]], ?_, ?_⟩
  · refine ⟨w_unknown 0 1 (by norm_num), w_mark 0 1 (by norm_num), w_mark 0 1 (by norm_num), w_mark 0 1 (by norm_num),
      ⟨w_orth ?_ ?_, w_orth ?_ ?_, w_orth ?_ ?_⟩, w_orth ?_ ?_,
      ⟨(w_unknown 0 1 (by norm_num)).1, w_orth ?_ ?_, w ![0, 0, 1] 0, rat_ray _ (fun h => by simpa using congrFun h 2), w_orth ?_ ?_, w_orth ?_ ?_⟩,
      ⟨(w_unknown 0 1 (by norm_num)).1, w_orth ?_ ?_, w ![0, 1, 1] 0, rat_ray _ (fun h => by simpa using congrFun h 2), w_orth ?_ ?_, w_orth ?_ ?_⟩,
      w_orth ?_ ?_⟩ <;> simp <;> norm_num
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | (refine w_differ 0 1 ?_; norm_num; done)
      | (refine w_differ 0 2 ?_; norm_num; done)
      | (refine w_differ 1 2 ?_; norm_num; done)

/-- `u = (√2,-1,0)`, `u' = (1,√2,0)`, `x = (1,√2,1)`, `v = (1,√2,-3)`, `v' = (-√2,10,3√2)`, `y = (2,-√2,4)`, `p = (0,4,√2)`, `q = (-18,-2√2,8)`. -/
theorem other_base_occurs : ∃ y : Fin 8 → E, OtherBase ⊥ F (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) ∧
    ∀ i j, i ≠ j → Differ (y i) (y j) := by
  refine ⟨![w ![1, 0, 1] ![0, 1, 0], w ![0, -1, 0] ![1, 0, 0], w ![1, 0, -3] ![0, 1, 0], w ![2, 0, 4] ![0, -1, 0], w ![0, 4, 0] ![0, 0, 1],
    w ![-18, 0, 8] ![0, -2, 0], w ![1, 0, 0] ![0, 1, 0], w ![0, 10, 0] ![-1, 0, 3]], ?_, ?_⟩
  · refine ⟨w_unknown 0 1 (by norm_num), w_unknown 0 1 (by norm_num), w_mark 0 1 (by norm_num), w_mark 0 1 (by norm_num), w_mark 1 2 (by norm_num),
      w_mark 0 1 (by norm_num), ⟨w_orth ?_ ?_, w_orth ?_ ?_, w_orth ?_ ?_⟩, ⟨w_orth ?_ ?_, w_orth ?_ ?_, w_orth ?_ ?_⟩,
      ⟨(w_unknown 0 1 (by norm_num)).1, w_orth ?_ ?_, w ![0, 0, 1] 0, rat_ray _ (fun h => by simpa using congrFun h 2), w_orth ?_ ?_, w_orth ?_ ?_⟩,
      ⟨(w_unknown 0 1 (by norm_num)).1, w_orth ?_ ?_, w ![3, 0, 1] 0, rat_ray _ (fun h => by simpa using congrFun h 2), w_orth ?_ ?_, w_orth ?_ ?_⟩,
      w_orth ?_ ?_, w_orth ?_ ?_⟩ <;> simp <;> norm_num
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | (refine w_differ 0 1 ?_; norm_num; done)
      | (refine w_differ 0 2 ?_; norm_num; done)
      | (refine w_differ 1 2 ?_; norm_num; done)

/-- **Without "`x` is outside `K`" there is no bound**: `x = (0,0,1)`, `u = z' = (1,t,0)`, `v = z = u' = (-t,1,0)`; all other hypotheses of `SameBase`
hold. -/
theorem same_base_needs_unknown : ∃ x u v z u' z' : E, x ≠ 0 ∧ Mark ⊥ F u ∧ Mark ⊥ F v ∧ Mark ⊥ F z ∧ Base x u v ∧ ⟪x, z⟫_ℝ = 0 ∧ Mate ⊥ F u u' ∧
    Mate ⊥ F z z' ∧ ⟪u', z'⟫_ℝ = 0 ∧ ∀ n, ¬DegreeAtMost ⊥ F n {x, u, v, z, u', z'} := by
  obtain ⟨t, ht⟩ := exists_transcendental
  set p : E := !₂[1, t, 0] with hp
  set q : E := !₂[-t, 1, 0] with hq
  have pq : ⟪p, q⟫_ℝ = 0 := by rw [dot]; simp [hp, hq]
  have kr : IsKRay ⊥ F (w ![0, 0, 1] 0) := rat_ray _ (fun h => by simpa using congrFun h 2)
  have xp : ⟪w ![0, 0, 1] 0, p⟫_ℝ = 0 := by rw [dot]; simp [w, hp]
  have xq : ⟪w ![0, 0, 1] 0, q⟫_ℝ = 0 := by rw [dot]; simp [w, hq]
  have mp : Mark ⊥ F p := mark_of_normal gram (t_unknown ht 1 0 (by simp [hp]) (Or.inl (by simp [hp]))) kr xp
  have mq : Mark ⊥ F q := mark_of_normal gram (t_unknown ht 0 1 (by simp [hq]) (Or.inr (by simp [hq]))) kr xq
  exact ⟨w ![0, 0, 1] 0, p, q, q, q, p, kr.1, mp, mq, mq, ⟨xp, xq, pq⟩, xq, ⟨mq.1.1, pq, _, kr, xp, xq⟩, ⟨mp.1.1, sw pq, _, kr, xq, xp⟩, sw pq,
    fun n => no_degree ht (p := p) (i := 1) (j := 0) (by simp) (by simp [hp]) n⟩

end MateConic.Examples
