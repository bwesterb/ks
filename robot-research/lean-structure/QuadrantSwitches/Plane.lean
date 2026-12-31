import QuadrantSwitches.Statement
import Mathlib.Tactic

/-! Quadrants of plane vectors: the three facts used. -/

namespace QuadrantSwitches

/-- A nonzero vector is a turn by quarter-turns of a vector `(P, R)` in the first quadrant. -/
theorem quad_form {X Y : ℝ} (h : ¬(X = 0 ∧ Y = 0)) : ∃ P R : ℝ, 0 < P ∧ 0 ≤ R ∧ residue X Y = R / P ∧
    (quad X Y = 0 ∧ X = P ∧ Y = R ∨ quad X Y = 1 ∧ X = -R ∧ Y = P ∨ quad X Y = 2 ∧ X = -P ∧ Y = -R ∨
      quad X Y = 3 ∧ X = R ∧ Y = -P) := by
  have d1 : ¬((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by decide
  have d3 : ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by decide
  by_cases h0 : 0 < X ∧ 0 ≤ Y
  · have q : quad X Y = 0 := by simp [quad, h0]
    exact ⟨X, Y, h0.1, h0.2, by simp [residue, q], Or.inl ⟨q, rfl, rfl⟩⟩
  by_cases h1 : X ≤ 0 ∧ 0 < Y
  · have q : quad X Y = 1 := by rw [quad, ite_eq_right h0, ite_eq_left h1]
    exact ⟨Y, -X, h1.2, by linarith [h1.1], by rw [residue, q, ite_eq_right d1], Or.inr (Or.inl ⟨q, by ring, rfl⟩)⟩
  by_cases h2 : X < 0 ∧ Y ≤ 0
  · have q : quad X Y = 2 := by rw [quad, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    exact ⟨-X, -Y, by linarith [h2.1], by linarith [h2.2], by rw [residue, q, ite_eq_left (Or.inr rfl), neg_div_neg_eq],
      Or.inr (Or.inr (Or.inl ⟨q, by ring, by ring⟩))⟩
  · have q : quad X Y = 3 := by rw [quad, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
    have hY : Y < 0 := by
      by_contra! hY
      rcases hY.lt_or_eq with hY | hY
      · exact h1 ⟨by by_contra! hX; exact h0 ⟨hX, hY.le⟩, hY⟩
      · subst hY
        rcases lt_trichotomy X 0 with hX | hX | hX
        · exact h2 ⟨hX, le_rfl⟩
        · exact h ⟨hX, rfl⟩
        · exact h0 ⟨hX, le_rfl⟩
    have hX : 0 ≤ X := by by_contra! hX; exact h2 ⟨hX, hY.le⟩
    exact ⟨-Y, X, by linarith, hX, by rw [residue, q, ite_eq_right d3, neg_div, div_neg],
      Or.inr (Or.inr (Or.inr ⟨q, rfl, by ring⟩))⟩

/-- **More than 90 degrees apart**: different quadrants, and in consecutive quadrants the angle modulo 90 degrees
increases. -/
theorem obtuse {X Y X' Y' : ℝ} (h : X * X' + Y * Y' < 0) :
    quad X Y ≠ quad X' Y' ∧ (quad X' Y' = quad X Y + 1 → residue X Y < residue X' Y') := by
  have n : ¬(X = 0 ∧ Y = 0) := by rintro ⟨rfl, rfl⟩; simp at h
  have n' : ¬(X' = 0 ∧ Y' = 0) := by rintro ⟨rfl, rfl⟩; simp at h
  obtain ⟨P, R, hP, hR, e, c⟩ := quad_form n
  obtain ⟨P', R', hP', hR', e', c'⟩ := quad_form n'
  have k1 : 0 < P * P' := by positivity
  have k2 : 0 ≤ R * R' := by positivity
  rw [e, e', div_lt_div_iff₀ hP hP']
  rcases c with ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ <;>
  rcases c' with ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ <;> rw [q, q'] <;>
  first
  | exact ⟨by decide, fun _ => by linarith⟩
  | exact ⟨by decide, fun h => absurd h (by decide)⟩
  | (exfalso; linarith)

/-- **At a right angle**: neighbouring quadrants, equal angles modulo 90 degrees. -/
theorem right {X Y X' Y' : ℝ} (n : ¬(X = 0 ∧ Y = 0)) (n' : ¬(X' = 0 ∧ Y' = 0)) (h : X * X' + Y * Y' = 0) :
    (quad X' Y' = quad X Y + 1 ∨ quad X' Y' = quad X Y + 3) ∧ residue X Y = residue X' Y' := by
  obtain ⟨P, R, hP, hR, e, c⟩ := quad_form n
  obtain ⟨P', R', hP', hR', e', c'⟩ := quad_form n'
  have k1 : 0 < P * P' := by positivity
  have k2 : 0 ≤ R * R' := by positivity
  rw [e, e', div_eq_div_iff hP.ne' hP'.ne']
  rcases c with ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ <;>
  rcases c' with ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ <;> rw [q, q'] <;>
  first
  | exact ⟨by decide, by linarith⟩
  | (exfalso; linarith)

/-- A quarter-turn: the next quadrant, the same angle modulo 90 degrees. -/
theorem quarter {X Y : ℝ} (n : ¬(X = 0 ∧ Y = 0)) : quad (-Y) X = quad X Y + 1 ∧ residue (-Y) X = residue X Y := by
  have n' : ¬(-Y = 0 ∧ X = 0) := fun h => n ⟨h.2, neg_eq_zero.1 h.1⟩
  refine ⟨?_, (right n n' (by ring)).2.symm⟩
  obtain ⟨P, R, hP, hR, -, c⟩ := quad_form n
  obtain ⟨P', R', hP', hR', -, c'⟩ := quad_form n'
  rcases c with ⟨q, e, f⟩ | ⟨q, e, f⟩ | ⟨q, e, f⟩ | ⟨q, e, f⟩ <;>
  rcases c' with ⟨q', e', f'⟩ | ⟨q', e', f'⟩ | ⟨q', e', f'⟩ | ⟨q', e', f'⟩ <;> rw [q, q'] <;>
  first
  | decide
  | (exfalso; linarith)

/-- Same quadrant, same angle modulo 90 degrees: a positive multiple. -/
theorem same_dir {X Y X' Y' : ℝ} (n : ¬(X = 0 ∧ Y = 0)) (n' : ¬(X' = 0 ∧ Y' = 0)) (h : quad X Y = quad X' Y')
    (r : residue X Y = residue X' Y') : ∃ s : ℝ, 0 < s ∧ X' = s * X ∧ Y' = s * Y := by
  obtain ⟨P, R, hP, hR, e, c⟩ := quad_form n
  obtain ⟨P', R', hP', hR', e', c'⟩ := quad_form n'
  rw [e, e', div_eq_div_iff hP.ne' hP'.ne'] at r
  have k : R' = P' / P * R := by field_simp; linarith
  have k' : P' = P' / P * P := by field_simp
  refine ⟨P' / P, by positivity, ?_⟩
  rcases c with ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ <;>
  rcases c' with ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ <;> rw [q, q'] at h <;>
  first
  | exact absurd h (by decide)
  | exact ⟨by linarith, by linarith⟩

/-- Same angle modulo 90 degrees: on one line or at a right angle, by the parity of the quadrant. -/
theorem same_residue {X Y X' Y' : ℝ} (n : ¬(X = 0 ∧ Y = 0)) (n' : ¬(X' = 0 ∧ Y' = 0))
    (r : residue X Y = residue X' Y') :
    ((quad X' Y' = quad X Y ∨ quad X' Y' = quad X Y + 2) ∧ X * Y' = Y * X') ∨
    ((quad X' Y' = quad X Y + 1 ∨ quad X' Y' = quad X Y + 3) ∧ X * X' + Y * Y' = 0) := by
  obtain ⟨P, R, hP, hR, e, c⟩ := quad_form n
  obtain ⟨P', R', hP', hR', e', c'⟩ := quad_form n'
  rw [e, e', div_eq_div_iff hP.ne' hP'.ne'] at r
  rcases c with ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ <;>
  rcases c' with ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ <;> rw [q, q'] <;>
  first
  | exact Or.inl ⟨by decide, by linarith⟩
  | exact Or.inr ⟨by decide, by linarith⟩

end QuadrantSwitches
