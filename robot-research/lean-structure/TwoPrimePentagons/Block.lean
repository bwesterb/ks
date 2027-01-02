import Mathlib

/-!
# No exponent exceeds four (math-model 110f, section 3): the integers

`b3 i`, `b5 i` are the orders of `1 - t i` at 3 and 5; positions are in step-two order, so the order of `t i` is the sum of the two neighbouring values.
-/

namespace TwoPrimePentagons

/-- Bounds for the order `v` of `k` at `q`: nought, one, or at least two and then `4 v + 1 ≤ k`. -/
def Ord (q k v : ℤ) : Prop := (v = 0) ∨ (v = 1 ∧ q ≤ k ∧ q ∣ k) ∨ (2 ≤ v ∧ 4 * v + 1 ≤ k ∧ 9 ≤ k ∧ q ∣ k)

/-- One position: an integral trace, or denominator `3 ^ k`, or denominator `5 ^ k`.  `a3`, `a5` are the orders of `t`, `b3`, `b5` those of `1 - t`. -/
def Pos (a3 b3 a5 b5 k : ℤ) : Prop :=
  (k = 0 ∧ 0 ≤ a3 ∧ 0 ≤ a5 ∧ 0 ≤ b3 ∧ b3 ≤ 1 ∧ 0 ≤ b5 ∧ b5 ≤ 1) ∨
  (1 ≤ k ∧ a3 = -k ∧ b3 = -k ∧ 0 ≤ a5 ∧ 0 ≤ b5 ∧ ∃ v, Ord 5 k v ∧ b5 ≤ 2 + 2 * v) ∨
  (1 ≤ k ∧ a5 = -k ∧ b5 = -k ∧ 0 ≤ a3 ∧ 0 ≤ b3 ∧ (∃ v, Ord 3 k v ∧ b3 ≤ 2 + 2 * v) ∧ (k = 3 → b3 = 0 ∨ 3 ≤ b3 ∧ b3 ≤ 4))

set_option maxHeartbeats 4000000 in
theorem bound (b3 b5 k : Fin 5 → ℤ) (h0 : Pos (b3 4 + b3 1) (b3 0) (b5 4 + b5 1) (b5 0) (k 0)) (h1 : Pos (b3 0 + b3 2) (b3 1) (b5 0 + b5 2) (b5 1) (k 1))
    (h2 : Pos (b3 1 + b3 3) (b3 2) (b5 1 + b5 3) (b5 2) (k 2)) (h3 : Pos (b3 2 + b3 4) (b3 3) (b5 2 + b5 4) (b5 3) (k 3)) (h4 : Pos (b3 3 + b3 0) (b3 4) (b5 3 + b5 0) (b5 4) (k 4)) :
    k 0 ≤ 4 := by
  unfold Pos Ord at *
  generalize b3 0 = p0 at *; generalize b3 1 = p1 at *; generalize b3 2 = p2 at *; generalize b3 3 = p3 at *; generalize b3 4 = p4 at *
  generalize b5 0 = q0 at *; generalize b5 1 = q1 at *; generalize b5 2 = q2 at *; generalize b5 3 = q3 at *; generalize b5 4 = q4 at *
  generalize k 0 = k0 at *; generalize k 1 = k1 at *; generalize k 2 = k2 at *; generalize k 3 = k3 at *; generalize k 4 = k4 at *
  rcases h0 with h0 | ⟨a0, c0, d0, e0, f0, v0, o0, w0⟩ | ⟨a0, c0, d0, e0, f0, ⟨v0, o0, w0⟩, x0⟩ <;>
  rcases h1 with h1 | ⟨a1, c1, d1, e1, f1, v1, o1, w1⟩ | ⟨a1, c1, d1, e1, f1, ⟨v1, o1, w1⟩, x1⟩ <;> first | omega | skip
  all_goals
    rcases h2 with h2 | ⟨a2, c2, d2, e2, f2, v2, o2, w2⟩ | ⟨a2, c2, d2, e2, f2, ⟨v2, o2, w2⟩, x2⟩ <;>
    rcases h3 with h3 | ⟨a3, c3, d3, e3, f3, v3, o3, w3⟩ | ⟨a3, c3, d3, e3, f3, ⟨v3, o3, w3⟩, x3⟩ <;>
    rcases h4 with h4 | ⟨a4, c4, d4, e4, f4, v4, o4, w4⟩ | ⟨a4, c4, d4, e4, f4, ⟨v4, o4, w4⟩, x4⟩ <;> omega
end TwoPrimePentagons
