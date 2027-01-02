import Mathlib

/-!
# Turns with one prime in the denominator (math-model 110f, section 1)

Solutions of `a ^ 2 + d b ^ 2 = p ^ (2 k)` with `p` not dividing `a` are units times a power of one basic solution, up to the sign of `b`.
-/

namespace TwoPrimePentagons

/-- The powers of `a0 + b0 √(-d)`: rational part and coefficient of the root. -/
def pw (d a0 b0 : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => (a0 * (pw d a0 b0 k).1 - d * b0 * (pw d a0 b0 k).2, a0 * (pw d a0 b0 k).2 + b0 * (pw d a0 b0 k).1)

variable {p d a0 b0 : ℤ}

theorem descent (hp : Prime p) (p2 : ¬p ∣ 2) (n0 : a0 ^ 2 + d * b0 ^ 2 = p ^ 2) (ha : ¬p ∣ a0) (hb : ¬p ∣ b0) (hd : ¬p ∣ d) : ∀ (k : ℕ) (a b : ℤ), a ^ 2 + d * b ^ 2 = p ^ (2 * k) → (k ≠ 0 → ¬p ∣ a) →
    ∃ u v s : ℤ, u ^ 2 + d * v ^ 2 = 1 ∧ s ^ 2 = 1 ∧ a = u * (pw d a0 b0 k).1 - d * v * (pw d a0 b0 k).2 ∧ s * b = u * (pw d a0 b0 k).2 + v * (pw d a0 b0 k).1 := by
  have pn := hp.ne_zero
  have p2n : p ^ 2 ≠ 0 := pow_ne_zero 2 pn
  intro k
  induction k with
  | zero => intro a b h _; exact ⟨a, b, 1, by simpa using h, by norm_num, by simp [pw], by simp [pw]⟩
  | succ k ih =>
    -- the case in which the product with the conjugate is divisible
    have main : ∀ a b : ℤ, a ^ 2 + d * b ^ 2 = p ^ (2 * (k + 1)) → ¬p ∣ a → p ^ 2 ∣ b * a0 - a * b0 →
        ∃ u v s : ℤ, u ^ 2 + d * v ^ 2 = 1 ∧ s ^ 2 = 1 ∧ a = u * (pw d a0 b0 (k + 1)).1 - d * v * (pw d a0 b0 (k + 1)).2 ∧ s * b = u * (pw d a0 b0 (k + 1)).2 + v * (pw d a0 b0 (k + 1)).1 := by
      intro a b h na X
      obtain ⟨b', hb'⟩ := X
      have Z : p ^ 2 ∣ a * a0 + d * b * b0 := by
        refine (Int.pow_dvd_pow_iff two_ne_zero).1 ?_
        have e : (a * a0 + d * b * b0) ^ 2 = (p ^ 2) ^ 2 * (p ^ (2 * k) - d * b' ^ 2) := by
          have : (a * a0 + d * b * b0) ^ 2 + d * (b * a0 - a * b0) ^ 2 = (a ^ 2 + d * b ^ 2) * (a0 ^ 2 + d * b0 ^ 2) := by ring
          rw [h, n0, hb', show 2 * (k + 1) = 2 * k + 2 by ring, pow_add] at this
          linear_combination this
        rw [e]; exact dvd_mul_right _ _
      obtain ⟨a', ha'⟩ := Z
      have ea : a = a0 * a' - d * b0 * b' := mul_left_cancel₀ p2n (by linear_combination (-a) * n0 + a0 * ha' - d * b0 * hb')
      have eb : b = a0 * b' + b0 * a' := mul_left_cancel₀ p2n (by linear_combination (-b) * n0 + b0 * ha' + a0 * hb')
      have h' : a' ^ 2 + d * b' ^ 2 = p ^ (2 * k) := mul_left_cancel₀ p2n (by
        have : a ^ 2 + d * b ^ 2 = (a0 ^ 2 + d * b0 ^ 2) * (a' ^ 2 + d * b' ^ 2) := by rw [ea, eb]; ring
        rw [n0, h, show 2 * (k + 1) = 2 + 2 * k by ring, pow_add] at this; exact this.symm)
      have na' : k ≠ 0 → ¬p ∣ a' := fun k0 q => by
        have q1 : p ∣ d * b' ^ 2 := by
          have : p ∣ p ^ (2 * k) := dvd_pow_self p (by omega)
          rw [← h'] at this; exact (dvd_add_right (q.pow two_ne_zero)).1 this
        have q2 : p ∣ b' := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd q1).resolve_left hd)
        exact na (by rw [ea]; exact dvd_sub (q.mul_left _) (q2.mul_left _))
      obtain ⟨u, v, s, un, ss, e1, e2⟩ := ih a' b' h' na'
      rcases (show s = 1 ∨ s = -1 from by have : (s - 1) * (s + 1) = 0 := by linear_combination ss
                                          rcases mul_eq_zero.1 this with h | h
                                          exacts [Or.inl (by linarith), Or.inr (by linarith)]) with rfl | rfl
      · rw [one_mul] at e2
        refine ⟨u, v, 1, un, by norm_num, ?_, ?_⟩
        · rw [ea, e1, e2]; simp only [pw]; ring
        · rw [eb, e1, e2]; simp only [pw]; ring
      · have e2 : b' = -(u * (pw d a0 b0 k).2 + v * (pw d a0 b0 k).1) := by rw [← e2]; ring
        cases k with
        | zero =>
          simp only [pw] at e1 e2
          refine ⟨u, -v, 1, by linear_combination un, by norm_num, ?_, ?_⟩
          · rw [ea, e1, e2]; simp only [pw]; ring
          · rw [eb, e1, e2]; simp only [pw]; ring
        | succ j =>
          refine (na ?_).elim
          refine Dvd.dvd.trans (dvd_pow_self p two_ne_zero) ⟨u * (pw d a0 b0 j).1 - d * v * (pw d a0 b0 j).2, ?_⟩
          rw [ea, e1, e2, ← n0]; simp only [pw]; ring
    intro a b h na
    have na := na (by omega)
    have XY : p ^ 2 ∣ (b * a0 - a * b0) * (b * a0 + a * b0) := by
      refine ⟨b ^ 2 - p ^ (2 * k) * b0 ^ 2, ?_⟩
      have h2 : a ^ 2 = p ^ (2 * k) * p ^ 2 - d * b ^ 2 := by rw [← pow_add, show 2 * k + 2 = 2 * (k + 1) by ring, ← h]; ring
      have n2 : a0 ^ 2 = p ^ 2 - d * b0 ^ 2 := by rw [← n0]; ring
      have : (b * a0 - a * b0) * (b * a0 + a * b0) = b ^ 2 * a0 ^ 2 - a ^ 2 * b0 ^ 2 := by ring
      rw [this, h2, n2]; ring
    have not_both : ¬(p ∣ b * a0 - a * b0 ∧ p ∣ b * a0 + a * b0) := fun ⟨x, y⟩ => by
      have := dvd_sub y x
      rw [show b * a0 + a * b0 - (b * a0 - a * b0) = 2 * (a * b0) by ring] at this
      rcases hp.dvd_or_dvd this with q | q
      exacts [p2 q, (hp.dvd_or_dvd q).elim na hb]
    by_cases y : p ∣ b * a0 + a * b0
    · have x : ¬p ∣ b * a0 - a * b0 := fun x => not_both ⟨x, y⟩
      have y2 : p ^ 2 ∣ b * a0 + a * b0 := (((hp.coprime_iff_not_dvd.2 x).pow_left)).dvd_of_dvd_mul_left XY
      obtain ⟨u, v, s, un, ss, e1, e2⟩ := main a (-b) (by rw [← h]; ring) na (by
        rw [show -b * a0 - a * b0 = -(b * a0 + a * b0) by ring]; exact (dvd_neg).2 y2)
      exact ⟨u, v, -s, un, by rw [← ss]; ring, e1, by rw [← e2]; ring⟩
    · exact main a b h na ((((hp.coprime_iff_not_dvd.2 y).pow_left)).dvd_of_dvd_mul_right XY)
end TwoPrimePentagons
