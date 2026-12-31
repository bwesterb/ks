import FiveClasses.Model
import Fields.Rational

/-!
# The metric is always the ordinary one

Section 2 of 081 treats a rational metric that is not equivalent to `x² + y² + z²`.  By `Fields.rational_form` (library `Fields`,
no hypothesis) all rays of `ℚ³` have a colouring for such a metric, so this case does not occur for a Kochen-Specker system.
-/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace FiveClasses

variable {V : Type}

/-- **For a Kochen-Specker system the case of 081, section 2, is empty.** -/
theorem Model.ordinary {x : V → E} (hx : IsKS x) {p q : ℚ} {X : V → Q3} {k : V → ℝ} (M : Model x p q X k) : Rep p q 1 := by
  have hb : ∀ u v, Fields.bil (Fields.diag3 p q (p * q)) u v = B p q u v := fun u v => by
    simp [Fields.bil, Fields.diag3, B, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]; ring
  obtain ⟨c, e, hc, he⟩ := Fields.rational_form (M := Fields.diag3 p q (p * q)) (by
      unfold Fields.diag3; exact Matrix.isSymm_diagonal _)
    (fun v hv => by rw [hb]; exact B_pos M.hp M.hq hv) (by
      rintro ⟨C, hC⟩
      obtain ⟨u, v, w, -, -, -, uv, uw, vw, h1, h2, h3⟩ := hx.uncolourable {v | X v ∈ C} (fun v hv w hw _ o =>
        hC.pair _ _ (M.ne v) (M.ne w) (by rw [hb]; exact (M.orth v w).2 o) ⟨hv, hw⟩)
      rcases hC.base _ _ _ (M.ne u) (M.ne v) (M.ne w) (by rw [hb]; exact (M.orth u v).2 uv)
        (by rw [hb]; exact (M.orth u w).2 uw) (by rw [hb]; exact (M.orth v w).2 vw) with h | h | h
      exacts [h1 h, h2 h, h3 h])
  simp only [hb] at he
  have ne : ∀ i, e i ≠ 0 := fun i h => by
    have := he i i
    rw [h, if_pos rfl] at this; exact hc.ne (by rw [← this]; simp [B])
  have l : ∀ i, lab p q (e i) = cls c := fun i => by rw [lab, he, if_pos rfl]
  have o : ∀ i j, i ≠ j → B p q (e i) (e j) = 0 := fun i j h => by rw [he, if_neg h]
  have m := lab_base M.hp M.hq (ne 0) (ne 1) (ne 2) (o 0 1 (by decide)) (o 0 2 (by decide)) (o 1 2 (by decide))
  rw [l, l, l, self_mul] at m
  exact ⟨e 0, e 1, ne 0, ne 1, o 0 1 (by decide), by rw [l, ← m], by rw [l, ← m]⟩

end FiveClasses
