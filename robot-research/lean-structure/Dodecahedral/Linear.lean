import Dodecahedral.Model
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The equations of the pentagons have one solution (057zzal, sections 2 and 3)

READ THIS.  `all_equal`: numbers `C e` strictly between 0 and 1 for the 30 edges, with `C e = (1 - C f)(1 - C g)` at both ends of `e` (`f, g` at distance two in the list of the five edges at that end), are
all equal, and then `C e = (3 - √5)/2`.  Here `C e` is the square of the number `c_e` of the text.
The proof is the covariance argument of the text.  Instead of the count of the dimension: the solutions `X` are `X e = t x + t y` for the two axes `x, y` of the vertices opposite to `e`, and then
`Y e` is the sum of all six `t` without the two at the ends of `e` (`six_numbers`).
-/

namespace Dodecahedral

/-- The four edges at distance two: two at each end. -/
def far : Fin 30 → Fin 4 → Fin 30 := ![![3, 4, 12, 13], ![4, 2, 20, 18], ![1, 3, 23, 21], ![2, 0, 24, 8], ![0, 1, 26, 9], ![8, 9, 16, 17], ![9, 7, 25, 18], ![6, 8, 27, 21], ![7, 5, 3, 19], ![5, 6, 4, 22], ![13, 11, 18, 19], ![10, 12, 21, 22], ![11, 0, 25, 16], ![0, 10, 27, 17], ![17, 15, 18, 24], ![14, 16, 21, 26], ![15, 5, 12, 20], ![5, 14, 13, 23], ![1, 10, 6, 14], ![10, 20, 8, 28], ![19, 1, 16, 29], ![2, 11, 7, 15], ![11, 23, 9, 28], ![22, 2, 17, 29], ![14, 25, 28, 3], ![24, 6, 29, 12], ![15, 27, 28, 4], ![26, 7, 29, 13], ![19, 24, 22, 26], ![20, 25, 23, 27]]
/-- The two axes of the vertices opposite to an edge, and the two axes of its ends (0 to 5). -/
def opp : Fin 30 → Fin 2 → Fin 6 := ![![2, 3], ![1, 4], ![1, 5], ![2, 5], ![3, 4], ![3, 2], ![0, 4], ![0, 5], ![3, 5], ![2, 4], ![0, 5], ![0, 4], ![2, 4], ![3, 5], ![1, 5], ![1, 4], ![3, 4], ![2, 5], ![4, 5], ![0, 3], ![1, 3], ![5, 4], ![0, 2], ![1, 2], ![1, 2], ![0, 2], ![1, 3], ![0, 3], ![0, 1], ![1, 0]]
def ends : Fin 30 → Fin 2 → Fin 6 := ![![0, 1], ![0, 2], ![0, 3], ![0, 4], ![0, 5], ![1, 0], ![1, 3], ![1, 2], ![1, 4], ![1, 5], ![1, 2], ![1, 3], ![1, 5], ![1, 4], ![0, 3], ![0, 2], ![0, 5], ![0, 4], ![2, 3], ![2, 4], ![2, 5], ![3, 2], ![3, 5], ![3, 4], ![3, 4], ![3, 5], ![2, 5], ![2, 4], ![4, 5], ![5, 4]]

/-- **The solutions of the equations** depend on six numbers, one for each axis. -/
theorem six_numbers (X : Fin 30 → ℝ) (h : ∀ e, X (far e 0) + X (far e 1) = X (far e 2) + X (far e 3)) : ∃ t : Fin 6 → ℝ, ∀ e, X e = t (opp e 0) + t (opp e 1) := by
  have h0 : X 3 + X 4 = X 12 + X 13 := h 0
  have h1 : X 4 + X 2 = X 20 + X 18 := h 1
  have h2 : X 1 + X 3 = X 23 + X 21 := h 2
  have h3 : X 2 + X 0 = X 24 + X 8 := h 3
  have h4 : X 0 + X 1 = X 26 + X 9 := h 4
  have h5 : X 8 + X 9 = X 16 + X 17 := h 5
  have h6 : X 9 + X 7 = X 25 + X 18 := h 6
  have h7 : X 6 + X 8 = X 27 + X 21 := h 7
  have h8 : X 7 + X 5 = X 3 + X 19 := h 8
  have h9 : X 5 + X 6 = X 4 + X 22 := h 9
  have h10 : X 13 + X 11 = X 18 + X 19 := h 10
  have h11 : X 10 + X 12 = X 21 + X 22 := h 11
  have h12 : X 11 + X 0 = X 25 + X 16 := h 12
  have h13 : X 0 + X 10 = X 27 + X 17 := h 13
  have h14 : X 17 + X 15 = X 18 + X 24 := h 14
  have h15 : X 14 + X 16 = X 21 + X 26 := h 15
  have h16 : X 15 + X 5 = X 12 + X 20 := h 16
  have h17 : X 5 + X 14 = X 13 + X 23 := h 17
  have h18 : X 1 + X 10 = X 6 + X 14 := h 18
  have h19 : X 10 + X 20 = X 8 + X 28 := h 19
  have h20 : X 19 + X 1 = X 16 + X 29 := h 20
  have h21 : X 2 + X 11 = X 7 + X 15 := h 21
  have h22 : X 11 + X 23 = X 9 + X 28 := h 22
  have h23 : X 22 + X 2 = X 17 + X 29 := h 23
  have h24 : X 14 + X 25 = X 28 + X 3 := h 24
  have h25 : X 24 + X 6 = X 29 + X 12 := h 25
  have h26 : X 15 + X 27 = X 28 + X 4 := h 26
  have h27 : X 26 + X 7 = X 29 + X 13 := h 27
  have h28 : X 19 + X 24 = X 22 + X 26 := h 28
  have h29 : X 20 + X 25 = X 23 + X 27 := h 29
  refine ⟨![(1/2) * X 22 + (-1/2) * X 23 + (1/2) * X 28, (-1/2) * X 22 + (1/2) * X 23 + (1/2) * X 28, (1/2) * X 22 + (1/2) * X 23 + (-1/2) * X 28, (1/2) * X 19 + (1/2) * X 20 + (-1/2) * X 28, (1/2) * X 1 + (1/2) * X 6 + (-1/2) * X 28, (1/2) * X 2 + (1/2) * X 7 + (-1/2) * X 28], fun e => ?_⟩
  fin_cases e
  · change X 0 = ((1/2) * X 22 + (1/2) * X 23 + (-1/2) * X 28) + ((1/2) * X 19 + (1/2) * X 20 + (-1/2) * X 28); linear_combination (1/2) * h0 + (-1/2) * h1 + (-1/4) * h2 + (1/4) * h3 + (1/2) * h4 + (-1/2) * h5 + (1/4) * h6 + (-1/4) * h8 + (1/2) * h10 + (3/4) * h11 + (1/4) * h12 + (-1/4) * h14 + (-1/2) * h15 + (1/4) * h16 + (-3/4) * h19 + (-1/4) * h20 + (-3/4) * h22 + (1/4) * h23 + (1/2) * h24
  · change X 1 = ((-1/2) * X 22 + (1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 1 + (1/2) * X 6 + (-1/2) * X 28); linear_combination (-1/4) * h0 + (1/4) * h1 + (1/2) * h2 + (-1/4) * h3 + (-1/4) * h4 + (-1/4) * h6 + (-1/4) * h7 + (1/4) * h8 + (-1/4) * h10 + (-1/2) * h11 + (1/4) * h12 + (1/4) * h13 + (1/4) * h14 + (1/4) * h15 + (-1/4) * h16 + (1/4) * h18
  · change X 2 = ((-1/2) * X 22 + (1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 2 + (1/2) * X 7 + (-1/2) * X 28); linear_combination (-1/4) * h0 + (1/2) * h1 + (1/4) * h2 + (-1/4) * h3 + (-1/4) * h4 + (-1/2) * h6 + (1/4) * h9 + (-1/4) * h10 + (-1/2) * h11 + (1/2) * h12 + (1/4) * h14 + (1/4) * h15 + (-1/4) * h16 + (1/4) * h18 + (1/4) * h19 + (-1/4) * h20 + (-1/4) * h22 + (1/4) * h23
  · change X 3 = ((1/2) * X 22 + (1/2) * X 23 + (-1/2) * X 28) + ((1/2) * X 2 + (1/2) * X 7 + (-1/2) * X 28); linear_combination (1/4) * h0 + (1/4) * h2 + (-1/4) * h3 + (-1/4) * h4 + (-1/2) * h6 + (-1/2) * h7 + (1/4) * h9 + (1/4) * h10 + (1/2) * h13 + (1/4) * h14 + (1/4) * h15 + (-1/4) * h16 + (-1/4) * h18 + (-1/4) * h19 + (1/4) * h20 + (-1/4) * h22 + (-1/4) * h23 + (-1/2) * h24
  · change X 4 = ((1/2) * X 19 + (1/2) * X 20 + (-1/2) * X 28) + ((1/2) * X 1 + (1/2) * X 6 + (-1/2) * X 28); linear_combination (1/4) * h0 + (1/4) * h1 + (-1/4) * h2 + (-1/4) * h4 + (-1/2) * h6 + (-1/4) * h7 + (1/2) * h8 + (-1/2) * h9 + (1/4) * h10 + (1/4) * h11 + (1/4) * h13 + (1/4) * h15 + (-1/4) * h18 + (-1/4) * h19 + (1/4) * h20 + (-1/4) * h22 + (-1/4) * h23 + (-1/2) * h24
  · change X 5 = ((1/2) * X 19 + (1/2) * X 20 + (-1/2) * X 28) + ((1/2) * X 22 + (1/2) * X 23 + (-1/2) * X 28); linear_combination (1/2) * h1 + (1/4) * h2 + (-1/4) * h3 + (-1/2) * h4 + (-3/4) * h6 + (-1/2) * h7 + (3/4) * h8 + (1/2) * h9 + (-1/4) * h11 + (1/4) * h12 + (1/2) * h13 + (1/4) * h14 + (1/2) * h15 + (-1/4) * h16 + (-1/4) * h19 + (1/4) * h20 + (-1/4) * h22 + (-1/4) * h23 + (-1/2) * h24
  · change X 6 = ((1/2) * X 22 + (-1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 1 + (1/2) * X 6 + (-1/2) * X 28); linear_combination (1/4) * h0 + (-1/4) * h1 + (-1/2) * h2 + (1/4) * h3 + (1/4) * h4 + (1/4) * h6 + (1/4) * h7 + (-1/4) * h8 + (1/4) * h10 + (1/2) * h11 + (-1/4) * h12 + (-1/4) * h13 + (-1/4) * h14 + (-1/4) * h15 + (1/4) * h16 + (-1/4) * h18
  · change X 7 = ((1/2) * X 22 + (-1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 2 + (1/2) * X 7 + (-1/2) * X 28); linear_combination (1/4) * h0 + (-1/2) * h1 + (-1/4) * h2 + (1/4) * h3 + (1/4) * h4 + (1/2) * h6 + (-1/4) * h9 + (1/4) * h10 + (1/2) * h11 + (-1/2) * h12 + (-1/4) * h14 + (-1/4) * h15 + (1/4) * h16 + (-1/4) * h18 + (-1/4) * h19 + (1/4) * h20 + (1/4) * h22 + (-1/4) * h23
  · change X 8 = ((1/2) * X 19 + (1/2) * X 20 + (-1/2) * X 28) + ((1/2) * X 2 + (1/2) * X 7 + (-1/2) * X 28); linear_combination (1/4) * h0 + (-1/2) * h2 + (-1/2) * h3 + (1/4) * h4 + (-1/4) * h6 + (-1/4) * h8 + (1/4) * h9 + (1/4) * h10 + (1/4) * h11 + (1/4) * h12 + (1/4) * h15 + (1/4) * h18 + (-1/2) * h19 + (-1/2) * h22 + (-1/2) * h28
  · change X 9 = ((1/2) * X 22 + (1/2) * X 23 + (-1/2) * X 28) + ((1/2) * X 1 + (1/2) * X 6 + (-1/2) * X 28); linear_combination (1/4) * h0 + (-1/4) * h1 + (1/4) * h3 + (-3/4) * h4 + (-1/4) * h6 + (-1/4) * h7 + (1/4) * h8 + (1/4) * h10 + (1/4) * h12 + (1/4) * h13 + (1/4) * h14 + (1/4) * h15 + (-1/4) * h16 + (1/4) * h18 + (-1/2) * h19 + (-1/2) * h22 + (1/2) * h28
  · change X 10 = ((1/2) * X 22 + (-1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 2 + (1/2) * X 7 + (-1/2) * X 28); linear_combination (1/4) * h0 + (-3/4) * h2 + (-1/4) * h3 + (1/4) * h4 + (-1/2) * h8 + (1/4) * h9 + (1/4) * h10 + (1/2) * h11 + (-1/4) * h14 + (1/4) * h15 + (1/4) * h16 + (1/4) * h18 + (1/4) * h19 + (1/4) * h20 + (-1/4) * h22 + (-1/4) * h23 + (-1/2) * h28
  · change X 11 = ((1/2) * X 22 + (-1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 1 + (1/2) * X 6 + (-1/2) * X 28); linear_combination (1/4) * h0 + (-1/4) * h1 + (1/4) * h3 + (-3/4) * h4 + (-1/4) * h6 + (-1/4) * h7 + (1/4) * h8 + (1/4) * h10 + (1/4) * h12 + (1/4) * h13 + (1/4) * h14 + (1/4) * h15 + (-1/4) * h16 + (1/4) * h18 + (-1/2) * h19 + (1/2) * h22 + (1/2) * h28
  · change X 12 = ((1/2) * X 22 + (1/2) * X 23 + (-1/2) * X 28) + ((1/2) * X 1 + (1/2) * X 6 + (-1/2) * X 28); linear_combination (-1/4) * h0 + (1/4) * h1 + (1/2) * h2 + (-1/4) * h3 + (-3/4) * h4 + (-3/4) * h6 + (-3/4) * h7 + (3/4) * h8 + (-1/4) * h10 + (1/4) * h12 + (3/4) * h13 + (3/4) * h14 + (1/4) * h15 + (-3/4) * h16 + (-1/4) * h18 + (-1/2) * h19 + (-1/2) * h24 + (1/2) * h28
  · change X 13 = ((1/2) * X 19 + (1/2) * X 20 + (-1/2) * X 28) + ((1/2) * X 2 + (1/2) * X 7 + (-1/2) * X 28); linear_combination (-1/4) * h0 + (-1/2) * h2 + (1/4) * h4 + (-1/4) * h6 + (-1/4) * h8 + (-1/4) * h9 + (3/4) * h10 + (1/4) * h11 + (-1/4) * h12 + (-1/2) * h14 + (1/4) * h15 + (1/2) * h16 + (-1/4) * h18 + (1/2) * h20 + (-1/2) * h22 + (-1/2) * h23 + (-1/2) * h24 + (-1/2) * h28
  · change X 14 = ((-1/2) * X 22 + (1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 2 + (1/2) * X 7 + (-1/2) * X 28); linear_combination (-1/4) * h0 + (1/2) * h1 + (1/4) * h2 + (-3/4) * h3 + (-1/4) * h4 + (-1/2) * h6 + (-1/2) * h7 + (1/4) * h9 + (-1/4) * h10 + (-1/2) * h11 + (1/2) * h12 + (1/2) * h13 + (1/4) * h14 + (3/4) * h15 + (-1/4) * h16 + (-1/4) * h18 + (1/4) * h19 + (1/4) * h20 + (-1/4) * h22 + (-1/4) * h23 + (-1/2) * h28
  · change X 15 = ((-1/2) * X 22 + (1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 1 + (1/2) * X 6 + (-1/2) * X 28); linear_combination (-1/4) * h0 + (-1/4) * h1 + (1/2) * h2 + (-1/4) * h3 + (-1/4) * h4 + (-1/4) * h6 + (-1/4) * h7 + (1/4) * h8 + (-1/2) * h9 + (-1/4) * h10 + (1/4) * h12 + (1/4) * h13 + (3/4) * h14 + (-1/4) * h15 + (1/4) * h16 + (-1/4) * h18 + (-1/2) * h20 + (1/2) * h23 + (1/2) * h28
  · change X 16 = ((1/2) * X 19 + (1/2) * X 20 + (-1/2) * X 28) + ((1/2) * X 1 + (1/2) * X 6 + (-1/2) * X 28); linear_combination (1/4) * h0 + (-1/4) * h1 + (-1/4) * h2 + (-1/4) * h4 + (-1/2) * h5 + (-1/4) * h7 + (1/4) * h10 + (1/4) * h11 + (1/4) * h13 + (1/4) * h15 + (1/4) * h18 + (-3/4) * h19 + (-1/4) * h20 + (-1/4) * h22 + (1/4) * h23
  · change X 17 = ((1/2) * X 22 + (1/2) * X 23 + (-1/2) * X 28) + ((1/2) * X 2 + (1/2) * X 7 + (-1/2) * X 28); linear_combination (1/4) * h0 + (-1/4) * h2 + (-1/4) * h3 + (-1/4) * h4 + (-1/2) * h5 + (-1/2) * h6 + (1/4) * h9 + (1/4) * h10 + (1/2) * h12 + (1/4) * h14 + (1/4) * h15 + (-1/4) * h16 + (1/4) * h18 + (-1/4) * h19 + (1/4) * h20 + (-3/4) * h22 + (-1/4) * h23
  · change X 18 = ((1/2) * X 1 + (1/2) * X 6 + (-1/2) * X 28) + ((1/2) * X 2 + (1/2) * X 7 + (-1/2) * X 28); linear_combination (-1/4) * h1 + (-1/4) * h2 + (-1/2) * h4 + (-3/4) * h6 + (-1/4) * h7 + (1/4) * h8 + (-1/4) * h9 + (1/4) * h12 + (1/4) * h13 + (1/2) * h15 + (-1/4) * h19 + (1/4) * h20 + (-1/4) * h22 + (-1/4) * h23 + (-1/2) * h24
  · change X 19 = ((1/2) * X 22 + (-1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 19 + (1/2) * X 20 + (-1/2) * X 28); linear_combination (-1/4) * h2 + (1/4) * h3 + (1/4) * h6 + (-1/4) * h8 + (1/4) * h11 + (-1/4) * h12 + (-1/4) * h14 + (1/4) * h16 + (-1/4) * h19 + (1/4) * h20 + (1/4) * h22 + (-1/4) * h23
  · change X 20 = ((-1/2) * X 22 + (1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 19 + (1/2) * X 20 + (-1/2) * X 28); linear_combination (1/4) * h2 + (-1/4) * h3 + (-1/4) * h6 + (1/4) * h8 + (-1/4) * h11 + (1/4) * h12 + (1/4) * h14 + (-1/4) * h16 + (1/4) * h19 + (-1/4) * h20 + (-1/4) * h22 + (1/4) * h23
  · change X 21 = ((1/2) * X 2 + (1/2) * X 7 + (-1/2) * X 28) + ((1/2) * X 1 + (1/2) * X 6 + (-1/2) * X 28); linear_combination (1/4) * h1 + (-1/4) * h2 + (-1/2) * h3 + (-1/2) * h4 + (-3/4) * h6 + (-3/4) * h7 + (1/4) * h8 + (1/4) * h9 + (-1/2) * h11 + (1/4) * h12 + (3/4) * h13 + (1/2) * h14 + (1/2) * h15 + (-1/2) * h16 + (-1/4) * h19 + (1/4) * h20 + (-1/4) * h22 + (-1/4) * h23 + (-1/2) * h24
  · change X 22 = ((1/2) * X 22 + (-1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 22 + (1/2) * X 23 + (-1/2) * X 28); linear_combination 0
  · change X 23 = ((-1/2) * X 22 + (1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 22 + (1/2) * X 23 + (-1/2) * X 28); linear_combination 0
  · change X 24 = ((-1/2) * X 22 + (1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 22 + (1/2) * X 23 + (-1/2) * X 28); linear_combination (1/2) * h2 + (-1/2) * h3 + (-1/2) * h5 + (1/2) * h12 + (-1/2) * h15 + (-1/2) * h20 + (-1/2) * h22 + (1/2) * h23 + (1/2) * h24 + (1/2) * h28
  · change X 25 = ((1/2) * X 22 + (-1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 22 + (1/2) * X 23 + (-1/2) * X 28); linear_combination (1/2) * h0 + (-1/2) * h1 + (1/2) * h3 + (1/2) * h10 + (1/2) * h11 + (-1/2) * h12 + (-1/2) * h15 + (-1/2) * h19 + (1/2) * h24 + (1/2) * h28
  · change X 26 = ((-1/2) * X 22 + (1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 19 + (1/2) * X 20 + (-1/2) * X 28); linear_combination (1/4) * h2 + (-1/4) * h3 + (-1/2) * h5 + (1/4) * h6 + (-1/4) * h8 + (1/4) * h11 + (1/4) * h12 + (-1/4) * h14 + (-1/2) * h15 + (1/4) * h16 + (-1/4) * h19 + (-1/4) * h20 + (-1/4) * h22 + (1/4) * h23 + (1/2) * h24 + (-1/2) * h28
  · change X 27 = ((1/2) * X 22 + (-1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 19 + (1/2) * X 20 + (-1/2) * X 28); linear_combination (1/2) * h0 + (-1/2) * h1 + (-3/4) * h2 + (1/4) * h3 + (1) * h4 + (3/4) * h6 + (-3/4) * h8 + (1/2) * h10 + (5/4) * h11 + (-1/4) * h12 + (-1) * h13 + (-3/4) * h14 + (-1/2) * h15 + (3/4) * h16 + (-1/4) * h19 + (-1/4) * h20 + (-1/4) * h22 + (1/4) * h23 + (1/2) * h24 + (-1/2) * h28
  · change X 28 = ((1/2) * X 22 + (-1/2) * X 23 + (1/2) * X 28) + ((-1/2) * X 22 + (1/2) * X 23 + (1/2) * X 28); linear_combination 0
  · change X 29 = ((-1/2) * X 22 + (1/2) * X 23 + (1/2) * X 28) + ((1/2) * X 22 + (-1/2) * X 23 + (1/2) * X 28); linear_combination (-1/2) * h0 + (1/2) * h1 + (1/2) * h2 + (1/2) * h5 + (-1/2) * h10 + (-1/2) * h11 + (1/2) * h19 + (-1/2) * h20 + (1/2) * h22 + (-1/2) * h23

/-- **The covariance identity** (3), with one inequality for each edge. -/
theorem six_equal {t0 t1 t2 t3 t4 t5 m k : ℝ} (hm : t0 + t1 + t2 + t3 + t4 + t5 = 3 * m)
    (n0 : (t2 + t3 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t0 - t1 - k) ≤ 0)
    (n1 : (t1 + t4 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t0 - t2 - k) ≤ 0)
    (n2 : (t1 + t5 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t0 - t3 - k) ≤ 0)
    (n3 : (t2 + t5 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t0 - t4 - k) ≤ 0)
    (n4 : (t3 + t4 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t0 - t5 - k) ≤ 0)
    (n6 : (t0 + t4 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t1 - t3 - k) ≤ 0)
    (n7 : (t0 + t5 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t1 - t2 - k) ≤ 0)
    (n8 : (t3 + t5 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t1 - t4 - k) ≤ 0)
    (n9 : (t2 + t4 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t1 - t5 - k) ≤ 0)
    (n18 : (t4 + t5 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t2 - t3 - k) ≤ 0)
    (n19 : (t0 + t3 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t2 - t4 - k) ≤ 0)
    (n20 : (t1 + t3 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t2 - t5 - k) ≤ 0)
    (n22 : (t0 + t2 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t3 - t5 - k) ≤ 0)
    (n23 : (t1 + t2 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t3 - t4 - k) ≤ 0)
    (n28 : (t0 + t1 - m) * (t0 + t1 + t2 + t3 + t4 + t5 - t4 - t5 - k) ≤ 0)
    : t2 + t3 = m ∧ t1 + t4 = m ∧ t1 + t5 = m ∧ t2 + t5 = m ∧ t3 + t4 = m ∧ t0 + t4 = m ∧ t0 + t5 = m ∧ t3 + t5 = m ∧ t2 + t4 = m ∧ t4 + t5 = m ∧ t0 + t3 = m ∧ t1 + t3 = m ∧ t0 + t2 = m ∧ t1 + t2 = m ∧ t0 + t1 = m := by
  have z : (t2 + t3 - m) ^ 2 + (t1 + t4 - m) ^ 2 + (t1 + t5 - m) ^ 2 + (t2 + t5 - m) ^ 2 + (t3 + t4 - m) ^ 2 + (t0 + t4 - m) ^ 2 + (t0 + t5 - m) ^ 2 + (t3 + t5 - m) ^ 2 + (t2 + t4 - m) ^ 2 + (t4 + t5 - m) ^ 2 + (t0 + t3 - m) ^ 2 + (t1 + t3 - m) ^ 2 + (t0 + t2 - m) ^ 2 + (t1 + t2 - m) ^ 2 + (t0 + t1 - m) ^ 2 ≤ 0 := by
    obtain rfl : m = (t0 + t1 + t2 + t3 + t4 + t5) / 3 := by linarith
    linear_combination 2 * (n0 + n1 + n2 + n3 + n4 + n6 + n7 + n8 + n9 + n18 + n19 + n20 + n22 + n23 + n28)
  have q0 := sq_nonneg (t2 + t3 - m)
  have q1 := sq_nonneg (t1 + t4 - m)
  have q2 := sq_nonneg (t1 + t5 - m)
  have q3 := sq_nonneg (t2 + t5 - m)
  have q4 := sq_nonneg (t3 + t4 - m)
  have q6 := sq_nonneg (t0 + t4 - m)
  have q7 := sq_nonneg (t0 + t5 - m)
  have q8 := sq_nonneg (t3 + t5 - m)
  have q9 := sq_nonneg (t2 + t4 - m)
  have q18 := sq_nonneg (t4 + t5 - m)
  have q19 := sq_nonneg (t0 + t3 - m)
  have q20 := sq_nonneg (t1 + t3 - m)
  have q22 := sq_nonneg (t0 + t2 - m)
  have q23 := sq_nonneg (t1 + t2 - m)
  have q28 := sq_nonneg (t0 + t1 - m)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))) <;> linarith

def first : Fin 30 → Fin 30 := ![0, 1, 2, 3, 4, 0, 6, 7, 8, 9, 7, 6, 9, 8, 2, 1, 4, 3, 18, 19, 20, 18, 22, 23, 23, 22, 20, 19, 28, 28]
theorem sum_opp (t : Fin 6 → ℝ) (e : Fin 30) : t (opp (far e 0) 0) + t (opp (far e 0) 1) + (t (opp (far e 1) 0) + t (opp (far e 1) 1)) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t (ends e 0) - t (ends e 1) := by
  fin_cases e
  · change t 2 + t 5 + (t 3 + t 4) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 0 - t 1; ring
  · change t 3 + t 4 + (t 1 + t 5) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 0 - t 2; ring
  · change t 1 + t 4 + (t 2 + t 5) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 0 - t 3; ring
  · change t 1 + t 5 + (t 2 + t 3) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 0 - t 4; ring
  · change t 2 + t 3 + (t 1 + t 4) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 0 - t 5; ring
  · change t 3 + t 5 + (t 2 + t 4) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 1 - t 0; ring
  · change t 2 + t 4 + (t 0 + t 5) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 1 - t 3; ring
  · change t 0 + t 4 + (t 3 + t 5) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 1 - t 2; ring
  · change t 0 + t 5 + (t 3 + t 2) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 1 - t 4; ring
  · change t 3 + t 2 + (t 0 + t 4) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 1 - t 5; ring
  · change t 3 + t 5 + (t 0 + t 4) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 1 - t 2; ring
  · change t 0 + t 5 + (t 2 + t 4) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 1 - t 3; ring
  · change t 0 + t 4 + (t 2 + t 3) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 1 - t 5; ring
  · change t 2 + t 3 + (t 0 + t 5) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 1 - t 4; ring
  · change t 2 + t 5 + (t 1 + t 4) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 0 - t 3; ring
  · change t 1 + t 5 + (t 3 + t 4) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 0 - t 2; ring
  · change t 1 + t 4 + (t 3 + t 2) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 0 - t 5; ring
  · change t 3 + t 2 + (t 1 + t 5) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 0 - t 4; ring
  · change t 1 + t 4 + (t 0 + t 5) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 2 - t 3; ring
  · change t 0 + t 5 + (t 1 + t 3) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 2 - t 4; ring
  · change t 0 + t 3 + (t 1 + t 4) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 2 - t 5; ring
  · change t 1 + t 5 + (t 0 + t 4) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 3 - t 2; ring
  · change t 0 + t 4 + (t 1 + t 2) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 3 - t 5; ring
  · change t 0 + t 2 + (t 1 + t 5) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 3 - t 4; ring
  · change t 1 + t 5 + (t 0 + t 2) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 3 - t 4; ring
  · change t 1 + t 2 + (t 0 + t 4) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 3 - t 5; ring
  · change t 1 + t 4 + (t 0 + t 3) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 2 - t 5; ring
  · change t 1 + t 3 + (t 0 + t 5) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 2 - t 4; ring
  · change t 0 + t 3 + (t 1 + t 2) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 4 - t 5; ring
  · change t 1 + t 3 + (t 0 + t 2) = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t 5 - t 4; ring

theorem all_equal_log {X Y : Fin 30 → ℝ} (h1 : ∀ e, Y e = X (far e 0) + X (far e 1)) (h2 : ∀ e, Y e = X (far e 2) + X (far e 3)) (pos : ∀ e, 0 < X e) (φ : ℝ → ℝ) (hφ : ∀ e, Y e = φ (X e))
    (anti : ∀ a b, 0 < a → 0 < b → (a - b) * (φ a - φ b) ≤ 0) : ∃ m, ∀ e, X e = m := by
  obtain ⟨t, ht⟩ := six_numbers X fun e => (h1 e).symm.trans (h2 e)
  have hY : ∀ e, Y e = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t (ends e 0) - t (ends e 1) := fun e => by rw [h1, ht, ht, sum_opp]
  obtain ⟨m, hm⟩ : ∃ m, t 0 + t 1 + t 2 + t 3 + t 4 + t 5 = 3 * m := ⟨(t 0 + t 1 + t 2 + t 3 + t 4 + t 5) / 3, by ring⟩
  have m0 : 0 < m := by
    have := (show (0 : ℝ) < (t 0 + t 1) + (t 2 + t 3) + (t 4 + t 5) from by have a := pos 28; have b := pos 0; have c := pos 18; rw [ht] at a b c; exact add_pos (add_pos a b) c)
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = φ m := ⟨_, rfl⟩
  refine ⟨m, ?_⟩
  have g : ∀ e, (t (opp e 0) + t (opp e 1) - m) * (t 0 + t 1 + t 2 + t 3 + t 4 + t 5 - t (ends e 0) - t (ends e 1) - k) ≤ 0 := fun e => by rw [← ht, ← hY, hφ, hk]; exact anti _ _ (pos e) m0
  have w := six_equal hm (g 0) (g 1) (g 2) (g 3) (g 4) (g 6) (g 7) (g 8) (g 9) (g 18) (g 19) (g 20) (g 22) (g 23) (g 28)
  obtain ⟨w0, w1, w2, w3, w4, w6, w7, w8, w9, w18, w19, w20, w22, w23, w28⟩ := w
  intro e; rw [ht]; fin_cases e
  · exact w0
  · exact w1
  · exact w2
  · exact w3
  · exact w4
  · exact (add_comm _ _).trans w0
  · exact w6
  · exact w7
  · exact w8
  · exact w9
  · exact w7
  · exact w6
  · exact w9
  · exact w8
  · exact w2
  · exact w1
  · exact w4
  · exact w3
  · exact w18
  · exact w19
  · exact w20
  · exact (add_comm _ _).trans w18
  · exact w22
  · exact w23
  · exact w23
  · exact w22
  · exact w20
  · exact w19
  · exact w28
  · exact (add_comm _ _).trans w28

/-- **One solution.** -/
theorem all_equal {C : Fin 30 → ℝ} (c0 : ∀ e, 0 < C e) (c1 : ∀ e, C e < 1) (h1 : ∀ e, C e = (1 - C (far e 0)) * (1 - C (far e 1))) (h2 : ∀ e, C e = (1 - C (far e 2)) * (1 - C (far e 3))) :
    ∀ e, C e = (3 - √5) / 2 := by
  have pos : ∀ e, 0 < 1 - C e := fun e => sub_pos.2 (c1 e)
  have lg : ∀ e f g, C e = (1 - C f) * (1 - C g) → -Real.log (C e) = -Real.log (1 - C f) + -Real.log (1 - C g) := fun e f g h => by
    rw [h, Real.log_mul (pos f).ne' (pos g).ne']; ring
  obtain ⟨m, hm⟩ := all_equal_log (X := fun e => -Real.log (1 - C e)) (Y := fun e => -Real.log (C e)) (fun e => lg e _ _ (h1 e)) (fun e => lg e _ _ (h2 e))
    (fun e => neg_pos.2 (Real.log_neg (pos e) (by linarith [c0 e]))) (fun x => -Real.log (1 - Real.exp (-x))) (fun e => by simp only [neg_neg]; rw [Real.exp_log (pos e), sub_sub_cancel]) (fun a b a0 b0 => by
      have mono : ∀ a b : ℝ, 0 < a → a ≤ b → -Real.log (1 - Real.exp (-b)) ≤ -Real.log (1 - Real.exp (-a)) := fun a b a0 ab => by
        have l1 : Real.exp (-a) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
        have l2 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
        exact neg_le_neg (Real.log_le_log (by linarith) (by linarith))
      rcases le_total a b with ab | ab
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [mono a b a0 ab])
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [mono b a b0 ab]))
  have eq : ∀ e f, C e = C f := fun e f => by
    have := congrArg Real.exp (neg_injective ((hm e).trans (hm f).symm))
    rw [Real.exp_log (pos e), Real.exp_log (pos f)] at this; linarith
  intro e
  have q := h1 e
  rw [eq (far e 0) e, eq (far e 1) e] at q
  have r : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have r0 := Real.sqrt_nonneg 5
  have z : (C e - (3 - √5) / 2) * (C e - (3 + √5) / 2) = 0 := by linear_combination -q - r / 4
  rcases mul_eq_zero.1 z with z | z
  · linarith
  · linarith [c1 e]

end Dodecahedral
