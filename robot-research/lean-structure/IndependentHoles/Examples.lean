import IndependentHoles.Matching

/-!
# Controls

* the exception is real: a bridge with the rules used for rays has no independent choice of one end from each conflict, so a label must be
  changed (or the bridge be excluded);
* the numbers: with 77 right angles the expected count is below 4, with 78 it is not.
-/

open Finset
namespace IndependentHoles

/-- The bridge `f g x y h j = 0 1 2 3 4 5`. -/
def brg : SimpleGraph (Fin 6) where
  Adj v w := s(v, w) ∈ ({s(0, 1), s(2, 3), s(4, 5), s(2, 0), s(2, 1), s(3, 4), s(3, 5)} : Finset (Sym2 (Fin 6)))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel brg.Adj := fun v w => by unfold brg; infer_instance
instance (l : Fin 6 → Fin 3) (v w : Fin 6) : Decidable (Cf brg l v w) := by unfold Cf; infer_instance
def lab6 : Fin 6 → Fin 3 := ![0, 0, 2, 2, 0, 0]

theorem exception : Nice brg lab6 ∧ Bridge brg lab6 2 3 0 1 4 5 ∧ ¬Pick brg ![0, 2, 4] ![1, 3, 5] := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨c, h1, h2⟩
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
  have b0 := h2 0 1; have b1 := h2 1 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at a0 a1 a2
  rcases a0 with e0 | e0 <;> rcases a1 with e1 | e1 <;> rcases a2 with e2 | e2 <;> rw [e0, e1] at b0 <;> rw [e1, e2] at b1 <;>
    first | exact b0 (by decide) | exact b1 (by decide)

theorem numbers : (77 : ℝ) * (0.05018771 + 0.001753) < 4 ∧ 4 < (78 : ℝ) * (0.05018771 + 0.001753) ∧
    (79 : ℝ) * 0.05018771 < 4 ∧ 4 < (80 : ℝ) * 0.05018771 := by norm_num

end IndependentHoles
