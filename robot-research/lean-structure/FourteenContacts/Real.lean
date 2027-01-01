import Mathlib

/-! Section 5: the slopes. -/

namespace FourteenContacts

/-- `t` is a slope of the pair `(1, g)`, `(g, -1)`. -/
def Slope (t g : ℝ) : Prop := t = g ∨ t * g = -1

theorem Slope.trans {s t g : ℝ} (h1 : Slope s g) (h2 : Slope t g) : s = t ∨ s * t = -1 := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact .inl rfl
  · exact .inr (by linarith)
  · exact .inr h1
  · exact .inl (mul_right_cancel₀ (b := g) (fun k => by rw [k] at h1; norm_num at h1) (h1.trans h2.symm))

theorem Slope.apart {t g g' : ℝ} (h1 : Slope t g) (h2 : Slope t g') (n1 : g ≠ g') (n2 : g * g' ≠ -1) : False := by
  have a : Slope g t := h1.elim (fun k => .inl k.symm) fun k => .inr (by linarith)
  have b : Slope g' t := h2.elim (fun k => .inl k.symm) fun k => .inr (by linarith)
  exact (a.trans b).elim n1 n2

/-- The two slots of `U` meet the two bases once each. -/
theorem matching {p q g g' : ℝ} (n1 : g ≠ g') (n2 : g * g' ≠ -1) (h : Slope p g ∨ Slope q g) (h' : Slope p g' ∨ Slope q g') : (Slope p g ∧ Slope q g') ∨ (Slope q g ∧ Slope p g') := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact (h.apart h' n1 n2).elim
  · exact .inl ⟨h, h'⟩
  · exact .inr ⟨h, h'⟩
  · exact (h.apart h' n1 n2).elim

/-- **The very same members**: products strictly between `-1` and `0` leave no change of a slope. -/
theorem same_two {p q p' q' : ℝ} (h1 : p * q < 0) (h2 : -1 < p * q) (h3 : p' * q' < 0) (h4 : -1 < p' * q') (a : p = p' ∨ p * p' = -1) (b : q = q' ∨ q * q' = -1) : p = p' ∧ q = q' := by
  have half : ∀ {p q p' : ℝ}, p * q < 0 → p' * q < 0 → p * p' = -1 → False := fun {p q p'} h1 h3 a => by
    have := mul_pos_of_neg_of_neg h1 h3
    have e : p * q * (p' * q) = -(q * q) := by linear_combination (q * q) * a
    nlinarith [mul_self_nonneg q]
  rcases a with a | a <;> rcases b with b | b
  · exact ⟨a, b⟩
  · subst a; exact (half (p := q) (q := p) (p' := q') (by linarith) (by linarith) b).elim
  · subst b; exact (half h1 h3 a).elim
  · have : p * q * (p' * q') = 1 := by linear_combination (q * q') * a - b
    nlinarith

theorem two_bases {p q p' q' g g' : ℝ} (n1 : g ≠ g') (n2 : g * g' ≠ -1) (h1 : p * q < 0) (h2 : -1 < p * q) (h3 : p' * q' < 0) (h4 : -1 < p' * q')
    (a : Slope p g ∨ Slope q g) (a' : Slope p g' ∨ Slope q g') (b : Slope p' g ∨ Slope q' g) (b' : Slope p' g' ∨ Slope q' g') : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  rcases matching n1 n2 a a' with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases matching n1 n2 b b' with ⟨b, b'⟩ | ⟨b, b'⟩
  · exact .inl (same_two h1 h2 h3 h4 (a.trans b) (a'.trans b'))
  · exact .inr (same_two h1 h2 (by linarith) (by linarith) (a.trans b) (a'.trans b'))
  · exact .inr ((same_two (p := q) (q := p) (by linarith) (by linarith) h3 h4 (a.trans b) (a'.trans b')).symm)
  · exact .inl ((same_two (p := q) (q := p) (by linarith) (by linarith) (by linarith) (by linarith) (a.trans b) (a'.trans b')).symm)

/-- The coefficients of the two oblique slots `(1, p1, p2)`, `(1, q1, q2)` of a loose base; the third slot is `(0, p2, -p1)`. -/
structure Oblique (p1 p2 q1 q2 : ℝ) : Prop where
  one : p1 * q1 < 0
  two : p2 * q2 < 0
  sum : p1 * q1 + p2 * q2 = -1
  flat : p1 * q2 = q1 * p2

theorem Oblique.neg {p1 p2 q1 q2 : ℝ} (h : Oblique p1 p2 q1 q2) (k : p1 * p2 = q1 * q2) : q1 = -p1 ∧ q2 = -p2 := by
  have p2' : p2 ≠ 0 := fun z => by have := h.two; rw [z] at this; simp at this
  have p1' : p1 ≠ 0 := fun z => by have := h.one; rw [z] at this; simp at this
  have e : p1 * ((q2 - p2) * (q2 + p2)) = 0 := by linear_combination q2 * h.flat - p2 * k
  have e2 : q2 = -p2 := by
    rcases mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left p1') with k | k
    · have : q2 = p2 := by linarith
      have := h.two; subst q2; nlinarith [mul_self_nonneg p2]
    · linarith
  refine ⟨mul_right_cancel₀ p2' ?_, e2⟩
  rw [← h.flat, e2]; ring

/-- **The two loose bases**: `V` is `U` with one sign changed. -/
theorem second_loose {p1 p2 q1 q2 p1' p2' q1' q2' g g' k k' : ℝ} (U : Oblique p1 p2 q1 q2) (V : Oblique p1' p2' q1' q2') (n1 : g ≠ g') (n2 : g * g' ≠ -1) (n3 : k ≠ k') (n4 : k * k' ≠ -1)
    (a : Slope p2 g ∨ Slope q2 g) (a' : Slope p2 g' ∨ Slope q2 g') (b : Slope p2' g ∨ Slope q2' g) (b' : Slope p2' g' ∨ Slope q2' g')
    (c : Slope p1 k ∨ Slope q1 k) (c' : Slope p1 k' ∨ Slope q1 k') (d : Slope p1' k ∨ Slope q1' k) (d' : Slope p1' k' ∨ Slope q1' k')
    (s1 : ¬(p1 = p1' ∧ p2 = p2')) (s2 : ¬(q1 = p1' ∧ q2 = p2')) :
    q1 = -p1 ∧ q2 = -p2 ∧ p1 ^ 2 + p2 ^ 2 = 1 ∧ ((p1' = -p1 ∧ p2' = p2 ∧ q1' = p1 ∧ q2' = -p2) ∨ (p1' = p1 ∧ p2' = -p2 ∧ q1' = -p1 ∧ q2' = p2)) := by
  have u1 := U.one; have u2 := U.two; have u3 := U.sum; have v1 := V.one; have v2 := V.two; have v3 := V.sum
  have A := two_bases n1 n2 u2 (by linarith) v2 (by linarith) a a' b b'
  have B := two_bases n3 n4 u1 (by linarith) v1 (by linarith) c c' d d'
  rcases A with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases B with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact (s1 ⟨b1, a1⟩).elim
  · obtain ⟨e1, e2⟩ := U.neg (by have := V.flat; rw [← a1, ← a2, ← b1, ← b2] at this; linarith)
    rw [e1, e2] at u3
    exact ⟨e1, e2, by linarith, .inl ⟨by rw [← b2, e1], a1.symm, b1.symm, by rw [← a2, e2]⟩⟩
  · obtain ⟨e1, e2⟩ := U.neg (by have := V.flat; rw [← a1, ← a2, ← b1, ← b2] at this; linarith)
    rw [e1, e2] at u3
    exact ⟨e1, e2, by linarith, .inr ⟨b1.symm, by rw [← a2, e2], by rw [← b2, e1], a1.symm⟩⟩
  · exact (s2 ⟨b2, a2⟩).elim

end FourteenContacts
