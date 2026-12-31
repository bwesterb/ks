import ManyInOneCap.Main

/-!
# Controls

* `not_many`: `T` copies of one base: `3T` rays, never more than `T` in an open cap.  So 10 entries cannot be replaced by 9 in the
  first row (it is the best possible), 17 not by 15, 34 not by 30.
* `copies_twelve`: for twelve copies of a base no cap hits exactly eleven: "no cap hits all twelve" is needed in `TwelveTwoZeros`.
* `three_zeros`: three prescribed zeros can be too many even for four bases (all three rays of one base).
* `tie`: with closed caps the two rays of a cap may be orthogonal; and the pole there selects nothing, although two rays are at
  exactly 45 degrees.
* `kernel_refuses`, `minorant_refuses`: the checkers refuse slightly better constants.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake OverlapIslands

namespace ManyInOneCap.Examples

/-- The three axes, `T` times. -/
noncomputable def axes (T : ℕ) : Fin T → Fin 3 → E := fun _ i => EuclideanSpace.single i 1

lemma axes_bases (T : ℕ) : IsBases (axes T) :=
  ⟨fun j i => by simp [axes], fun j i i' h => by simp [axes, EuclideanSpace.inner_single_left, h]⟩

lemma axes_hits (T : ℕ) (p : E) : hits (axes T) p = T ∨ hits (axes T) p = 0 := by
  by_cases h : ∃ i : Fin 3, StarBases.Near p (EuclideanSpace.single i 1)
  · left; unfold hits axes
    rw [Finset.filter_true_of_mem fun j _ => h]; simp
  · right; unfold hits axes
    rw [Finset.filter_false_of_mem fun j _ => h]; simp

theorem not_many (T : ℕ) : ¬Many (3 * T) (T + 1) := by
  intro h
  obtain ⟨p, -, hp⟩ := many_hits h (axes_bases T) le_rfl
  have := hits_le (b := axes T) p; omega

theorem first_row_best : Many 10 4 ∧ ¬Many 9 4 := ⟨table.1, not_many 3⟩

theorem copies_twelve : IsBases (axes 12) ∧ ¬∃ p, hits (axes 12) p = 11 :=
  ⟨axes_bases 12, fun ⟨p, hp⟩ => by rcases axes_hits 12 p with h | h <;> omega⟩

/-- With four bases the zeros `b 0 0`, `b 0 1`, `b 0 2` never leave four bases hit. -/
theorem three_zeros (b : Fin 4 → Fin 3 → E) : ¬∃ p, hits b p = 4 ∧ ∀ i, ¬StarBases.Near p (b 0 i) := by
  rintro ⟨p, h, h0⟩
  have : (Finset.univ.filter fun j => ∃ i, StarBases.Near p (b j i)).card = (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact h
  obtain ⟨i, hi⟩ := Finset.card_filter_eq_iff.1 this 0 (Finset.mem_univ _)
  exact h0 i hi

theorem tie : ∃ p : E, p ≠ 0 ∧ OnCircle p (axes 1 0 0) ∧ OnCircle p (axes 1 0 1) ∧ ⟪axes 1 0 0, axes 1 0 1⟫_ℝ = 0 ∧
    hits (axes 1) p = 0 := by
  let p : E := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have n : ‖p‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [p, Fin.sum_univ_three]; norm_num
  have i0 : ∀ i, ⟪p, axes 1 0 i⟫_ℝ = p i := fun i => by simp [axes, EuclideanSpace.inner_single_right]
  have nn : ∀ i, ‖axes 1 0 i‖ = 1 := fun i => by simp [axes]
  have c : p 0 = 1 ∧ p 1 = 1 ∧ p 2 = 0 := by simp [p]
  refine ⟨p, fun h => by rw [h] at n; simp at n, ?_, ?_, (axes_bases 1).orth 0 0 1 (by decide), ?_⟩
  · unfold OnCircle; rw [i0, nn, n, c.1]; try norm_num
  · unfold OnCircle; rw [i0, nn, n, c.2.1]; try norm_num
  · unfold hits
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - ⟨i, hi⟩
    have : j = 0 := Subsingleton.elim _ _
    subst this
    unfold StarBases.Near at hi
    rw [i0, nn, n] at hi
    fin_cases i
    · simp [c.1] at hi
    · simp [c.2.1] at hi
    · simp [c.2.2] at hi; linarith

theorem kernel_refuses : kok 106 113 (-1300) [(1, -19), (2, -163), (3, 49), (4, 36)] = false ∧
    kok 105 112 (-1300) [(1, -19), (2, -163), (3, 49), (4, 36)] = false := by decide +kernel

theorem minorant_refuses : mok1 500000 42300 [(1, 77733), (3, 8968), (5, 2135)] = false := by decide +kernel

end ManyInOneCap.Examples
