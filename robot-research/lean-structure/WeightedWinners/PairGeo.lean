import WeightedWinners.Local

/-!
# Two bow-ties: the gains at the ends of right angles between them  (math-model 026d)

`F = (1 - 2 c)²`, `c` a squared cosine.  By hand, without a search.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace WeightedWinners

open StarBases PatternRule Polygon Mates SharedWinner

/-- `(1 - 2 t)²`. -/
def phi (t : ℝ) : ℝ := (1 - 2 * t) ^ 2

lemma phi_nonneg (t : ℝ) : 0 ≤ phi t := sq_nonneg _

lemma phi_flip (t : ℝ) : phi (1 - t) = phi t := by unfold phi; ring

/-- Both ends of one right angle, and an arrow. -/
theorem phi_three {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    157 / 1000 ≤ phi a + phi b + phi ((1 - a) * (1 - b)) := by
  unfold phi
  set s := 1 - a - b with hs
  have h1 : (1 - a) * (1 - b) ≤ (1 + s) ^ 2 / 4 := by rw [hs]; nlinarith [sq_nonneg (a - b)]
  have h2 : 2 * s ^ 2 ≤ (1 - 2 * a) ^ 2 + (1 - 2 * b) ^ 2 := by rw [hs]; nlinarith [sq_nonneg (a - b)]
  by_cases h : (1 + s) ^ 2 / 2 ≤ 1
  · have h3 : (1 - (1 + s) ^ 2 / 2) ^ 2 ≤ (1 - 2 * ((1 - a) * (1 - b))) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have s1 : -1 ≤ s := by rw [hs]; linarith
    have : 157 / 1000 ≤ 2 * s ^ 2 + (1 - (1 + s) ^ 2 / 2) ^ 2 := by
      have q1 := sq_nonneg (s ^ 2 + 2 * s - 0.394)
      have q2 := sq_nonneg (s - 0.17855)
      norm_num at q1 q2
      linarith
    linarith
  · push Not at h
    have : 2 / 5 ≤ s := by nlinarith
    nlinarith [sq_nonneg (1 - 2 * ((1 - a) * (1 - b)))]

/-- One end of the middle right angle and the two outer ends, of three. -/
theorem phi_outer {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    1 / 3 ≤ phi b + phi ((1 - a) * b) + phi ((1 - b) * a) := by
  unfold phi
  set S := (1 - a) * b + (1 - b) * a with hS
  have h1 : 2 * (1 - S) ^ 2 ≤ (1 - 2 * ((1 - a) * b)) ^ 2 + (1 - 2 * ((1 - b) * a)) ^ 2 := by
    rw [hS]; nlinarith [sq_nonneg ((1 - a) * b - (1 - b) * a)]
  rcases le_total b (1 - b) with h | h
  · have h2 : b ≤ 1 - S := by rw [hS]; nlinarith
    have := pow_le_pow_left₀ b0 h2 2
    nlinarith [sq_nonneg (b - 1 / 3)]
  · have h2 : 1 - b ≤ 1 - S := by rw [hS]; nlinarith
    have := pow_le_pow_left₀ (by linarith) h2 2
    nlinarith [sq_nonneg (b - 2 / 3)]

/-- Three squared cosines with sum 1. -/
theorem phi_base {a b c : ℝ} (h : a + b + c = 1) : 1 / 3 ≤ phi a + phi b + phi c := by
  unfold phi
  obtain rfl : c = 1 - a - b := by linarith
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 1 / 3), sq_nonneg (b - 1 / 3), sq_nonneg (a + b - 2 / 3)]

/-! ### Vectors -/

lemma cosq_comm (a b : E) : cosq a b = cosq b a := by
  unfold cosq; rw [real_inner_comm, mul_comm (‖a‖ ^ 2)]

lemma cosq_nonneg (a b : E) : 0 ≤ cosq a b := by unfold cosq; positivity

lemma Fd_eq (a b : E) : Fd a b = phi (cosq a b) := rfl

section
variable {V : Type} {G : SimpleGraph V} {x : V → E} (hx : TakeOver.Position G x)
include hx

lemma frame_sum {m n k : V} (h1 : G.Adj m n) (h2 : G.Adj m k) (h3 : G.Adj n k) (w : V) :
    cosq (x w) (x m) + cosq (x w) (x n) + cosq (x w) (x k) = 1 := by
  have fr := frame_of hx h1 h2 h3
  have := norm_sq_frame fr.na fr.nb fr.nc fr.ab fr.ac fr.bc (un (x w)) (un (x w))
  rw [inner_self_one (norm_un (hx.ne_zero w))] at this
  rw [← cosq_un, ← cosq_un, ← cosq_un]; linarith

lemma cosq_le_one {m n k : V} (h1 : G.Adj m n) (h2 : G.Adj m k) (h3 : G.Adj n k) (w : V) :
    cosq (x w) (x m) ≤ 1 := by
  have := frame_sum hx h1 h2 h3 w
  have := cosq_nonneg (x w) (x n)
  have := cosq_nonneg (x w) (x k)
  linarith

/-- **One right angle between two bow-ties**: `a a'` are mates of the centre `X`, `c` is a mate of the centre
`Y`, and `a ⟂ c`. -/
theorem edge_rel {X a a' Y c : V} (h1 : G.Adj X a) (h2 : G.Adj X a') (h3 : G.Adj a a') (hc : G.Adj Y c)
    (h : G.Adj a c) : (1 - cosq (x a) (x Y)) * (1 - cosq (x c) (x X)) = cosq (x X) (x Y) := by
  have fr := frame_of hx h1 h2 h3
  have s1 := frame_sum hx h1 h2 h3 Y
  have s2 := frame_sum hx h1 h2 h3 c
  have e := norm_sq_frame fr.na fr.nb fr.nc fr.ab fr.ac fr.bc (un (x c)) (un (x Y))
  have o1 : ⟪un (x c), un (x Y)⟫_ℝ = 0 := inner_un (hx.orth _ _ hc.symm)
  have o2 : ⟪un (x c), un (x a)⟫_ℝ = 0 := inner_un (hx.orth _ _ h.symm)
  rw [cosq_comm (x a) (x Y), cosq_comm (x X) (x Y)]
  simp only [← cosq_un] at s1 s2 ⊢
  rw [o1, o2] at e
  rw [o2] at s2
  generalize ⟪un (x c), un (x X)⟫_ℝ = p at *
  generalize ⟪un (x c), un (x a')⟫_ℝ = q at *
  generalize ⟪un (x Y), un (x X)⟫_ℝ = r at *
  generalize ⟪un (x Y), un (x a)⟫_ℝ = s at *
  generalize ⟪un (x Y), un (x a')⟫_ℝ = t at *
  have e : p * r = -(q * t) := by nlinarith
  have e2 : p ^ 2 * r ^ 2 = q ^ 2 * t ^ 2 := by
    have := congrArg (· ^ 2) e
    simp only [neg_sq, mul_pow] at this; exact this
  have a1 : q ^ 2 = 1 - p ^ 2 := by linarith
  have a2 : t ^ 2 = 1 - s ^ 2 - r ^ 2 := by linarith
  rw [a1, a2] at e2
  linear_combination -e2

end

end WeightedWinners
