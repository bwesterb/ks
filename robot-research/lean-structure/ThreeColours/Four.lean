import ThreeColours.Rows

/-! The equations of the five rows; row 72 is impossible; the four others exist. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

macro "seed_tac " p:ident : tactic => `(tactic| (intro x y; funext i; fin_cases i <;> simp [at', $p:ident, Pol.ev]))
macro "dot_tac " p:ident : tactic => `(tactic| (simp [qd, at', $p:ident, Pol.ev] <;> ring))

/-- The equations of the rows. -/
def Param (h : ℕ) (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ if h = 6 then x = y ∧ y ^ 2 + y = 1 else if h = 59 then y = 1 ∧ 2 * x ^ 2 = 1 else if h = 71 then x * y = 1 ∧ 2 * y ^ 3 + 2 * y ^ 2 = 3 * y + 2 else x * y = 1 ∧ y ^ 2 = y + 1

/-- The coordinates of the rows. -/
def pos (h : ℕ) : List (List Pol) := if h = 6 then pos6 else if h = 59 then pos59 else if h = 71 then pos71 else pos73

/-- A family with the graph of the row `h` is known. -/
def Known (h : ℕ) : Prop := ∀ (V : Type) (z : V → E), RealRays z → ∀ e : maskGraph 18 (row h) ≃g orthGraph z, ∃ (x y : ℝ) (U : E ≃ₗᵢ[ℝ] E), Param h x y ∧ ∀ i, On U x y (z (e i)) (at' (pos h) x y i)

set_option maxRecDepth 100000 in
theorem k6 : ((maskGraph 18 (row 6)).Adj 1 2 ∧ (maskGraph 18 (row 6)).Adj 1 7 ∧ (maskGraph 18 (row 6)).Adj 2 9 ∧ ¬(maskGraph 18 (row 6)).Adj 1 9 ∧ ¬(maskGraph 18 (row 6)).Adj 2 7) ∧
    chainOk (row 6) path6 [1, 2, 7, 9] = true ∧ (∀ i, i ∈ [(1 : Fin 18), 2, 7, 9] ∨ i ∈ path6.map Prod.fst) ∧ (maskGraph 18 (row 6)).Adj 3 14 ∧ (maskGraph 18 (row 6)).Adj 4 16 := by decide +kernel

set_option maxRecDepth 100000 in
theorem k59 : ((maskGraph 18 (row 59)).Adj 0 1 ∧ (maskGraph 18 (row 59)).Adj 0 3 ∧ (maskGraph 18 (row 59)).Adj 1 6 ∧ ¬(maskGraph 18 (row 59)).Adj 0 6 ∧ ¬(maskGraph 18 (row 59)).Adj 1 3) ∧
    chainOk (row 59) path59 [0, 1, 3, 6] = true ∧ (∀ i, i ∈ [(0 : Fin 18), 1, 3, 6] ∨ i ∈ path59.map Prod.fst) ∧ (maskGraph 18 (row 59)).Adj 10 15 ∧ (maskGraph 18 (row 59)).Adj 11 13 := by decide +kernel

set_option maxRecDepth 100000 in
theorem k71 : ((maskGraph 18 (row 71)).Adj 0 1 ∧ (maskGraph 18 (row 71)).Adj 0 4 ∧ (maskGraph 18 (row 71)).Adj 1 5 ∧ ¬(maskGraph 18 (row 71)).Adj 0 5 ∧ ¬(maskGraph 18 (row 71)).Adj 1 4) ∧
    chainOk (row 71) path71 [0, 1, 4, 5] = true ∧ (∀ i, i ∈ [(0 : Fin 18), 1, 4, 5] ∨ i ∈ path71.map Prod.fst) ∧ (maskGraph 18 (row 71)).Adj 9 10 ∧ (maskGraph 18 (row 71)).Adj 16 11 := by decide +kernel

set_option maxRecDepth 100000 in
theorem k72 : ((maskGraph 18 (row 72)).Adj 0 2 ∧ (maskGraph 18 (row 72)).Adj 0 3 ∧ (maskGraph 18 (row 72)).Adj 2 12 ∧ ¬(maskGraph 18 (row 72)).Adj 0 12 ∧ ¬(maskGraph 18 (row 72)).Adj 2 3) ∧
    chainOk (row 72) path72 [0, 2, 3, 12] = true ∧ (∀ i, i ∈ [(0 : Fin 18), 2, 3, 12] ∨ i ∈ path72.map Prod.fst) ∧ (maskGraph 18 (row 72)).Adj 10 9 ∧ (maskGraph 18 (row 72)).Adj 16 6 ∧ ¬(maskGraph 18 (row 72)).Adj 9 17 := by decide +kernel

set_option maxRecDepth 100000 in
theorem k73 : ((maskGraph 18 (row 73)).Adj 0 2 ∧ (maskGraph 18 (row 73)).Adj 0 3 ∧ (maskGraph 18 (row 73)).Adj 2 12 ∧ ¬(maskGraph 18 (row 73)).Adj 0 12 ∧ ¬(maskGraph 18 (row 73)).Adj 2 3) ∧
    chainOk (row 73) path73 [0, 2, 3, 12] = true ∧ (∀ i, i ∈ [(0 : Fin 18), 2, 3, 12] ∨ i ∈ path73.map Prod.fst) ∧ (maskGraph 18 (row 73)).Adj 10 9 ∧ (maskGraph 18 (row 73)).Adj 16 6 ∧ (maskGraph 18 (row 73)).Adj 17 16 := by decide +kernel

theorem known6 : Known 6 := by
  intro V z hz e
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, hc, ha, q1, q2⟩ := k6
  obtain ⟨x, y, U, hx, hy, H, hD⟩ := all_rays hz e pos6 path6 1 2 7 9 c1 c2 c3 ⟨by decide, c4⟩ ⟨by decide, c5⟩ (by seed_tac pos6) (by seed_tac pos6) (by seed_tac pos6) (by seed_tac pos6) path6_ok hc ha
  have e1 := (hD _ _ (by decide)).1 q1
  have e2 := (hD _ _ (by decide)).1 q2
  have f1 : qd x y (at' pos6 x y 3) (at' pos6 x y 14) = -(x * y * (x * y + x - 1)) := by dot_tac pos6
  have f2 : qd x y (at' pos6 x y 4) (at' pos6 x y 16) = x - y := by dot_tac pos6
  rw [f1, neg_eq_zero] at e1
  rw [f2] at e2
  have e3 := (mul_eq_zero.1 e1).resolve_left (mul_pos hx hy).ne'
  obtain rfl : x = y := by linarith
  exact ⟨x, x, U, ⟨hx, hy, by rw [if_pos rfl]; exact ⟨rfl, by linarith⟩⟩, H⟩

theorem known59 : Known 59 := by
  intro V z hz e
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, hc, ha, q1, q2⟩ := k59
  obtain ⟨x, y, U, hx, hy, H, hD⟩ := all_rays hz e pos59 path59 0 1 3 6 c1 c2 c3 ⟨by decide, c4⟩ ⟨by decide, c5⟩ (by seed_tac pos59) (by seed_tac pos59) (by seed_tac pos59) (by seed_tac pos59) path59_ok hc ha
  have e1 := (hD _ _ (by decide)).1 q1
  have e2 := (hD _ _ (by decide)).1 q2
  have f1 : qd x y (at' pos59 x y 10) (at' pos59 x y 15) = -(y * (x ^ 2 * y + x ^ 2 + x * y - x - 1)) := by dot_tac pos59
  have f2 : qd x y (at' pos59 x y 11) (at' pos59 x y 13) = x * (y + 1) * (x ^ 2 * y + x ^ 2 - x * y ^ 2 + x * y - y ^ 2) := by dot_tac pos59
  rw [f1, neg_eq_zero] at e1
  rw [f2] at e2
  have e3 := (mul_eq_zero.1 e1).resolve_left hy.ne'
  have e4 := (mul_eq_zero.1 e2).resolve_left (by positivity)
  have e5 : (x + 1) * (y + 1) * (y - 1) = 0 := by linear_combination e3 - e4
  have e6 := (mul_eq_zero.1 e5).resolve_left (by positivity)
  obtain rfl : y = 1 := by linarith
  exact ⟨x, 1, U, ⟨hx, hy, by norm_num; linarith⟩, H⟩

theorem known71 : Known 71 := by
  intro V z hz e
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, hc, ha, q1, q2⟩ := k71
  obtain ⟨x, y, U, hx, hy, H, hD⟩ := all_rays hz e pos71 path71 0 1 4 5 c1 c2 c3 ⟨by decide, c4⟩ ⟨by decide, c5⟩ (by seed_tac pos71) (by seed_tac pos71) (by seed_tac pos71) (by seed_tac pos71) path71_ok hc ha
  have e1 := (hD _ _ (by decide)).1 q1
  have e2 := (hD _ _ (by decide)).1 q2
  have f1 : qd x y (at' pos71 x y 9) (at' pos71 x y 10) = y * (x * y - 1) := by dot_tac pos71
  have f2 : qd x y (at' pos71 x y 16) (at' pos71 x y 11) = x * (2 * x ^ 2 * y + 2 * x ^ 2 - x * y ^ 2 - 2 * x * y + x - y) := by dot_tac pos71
  rw [f1] at e1
  rw [f2] at e2
  have e3 := (mul_eq_zero.1 e1).resolve_left hy.ne'
  have e4 := (mul_eq_zero.1 e2).resolve_left hx.ne'
  exact ⟨x, y, U, ⟨hx, hy, by norm_num; exact ⟨by linarith, by linear_combination (-y ^ 2) * e4 + (2 * x * y ^ 2 + 2 * x * y + 2 * y + 2 - y ^ 3 - 2 * y ^ 2 + y) * e3⟩⟩, H⟩

theorem known73 : Known 73 := by
  intro V z hz e
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, hc, ha, q1, q2, q3⟩ := k73
  obtain ⟨x, y, U, hx, hy, H, hD⟩ := all_rays hz e pos73 path73 0 2 3 12 c1 c2 c3 ⟨by decide, c4⟩ ⟨by decide, c5⟩ (by seed_tac pos73) (by seed_tac pos73) (by seed_tac pos73) (by seed_tac pos73) path73_ok hc ha
  have e2 := (hD _ _ (by decide)).1 q2
  have e3 := (hD _ _ (by decide)).1 q3
  have f2 : qd x y (at' pos73 x y 16) (at' pos73 x y 6) = x * (y ^ 2 - y - 1) := by dot_tac pos73
  have f3 : qd x y (at' pos73 x y 17) (at' pos73 x y 16) = (x * y + x + y) * (x * y + x - y) := by dot_tac pos73
  rw [f2] at e2
  rw [f3] at e3
  have g2 := (mul_eq_zero.1 e2).resolve_left hx.ne'
  have g3 := (mul_eq_zero.1 e3).resolve_left (by positivity)
  have g4 : y * (x * y - 1) = 0 := by linear_combination g3 + x * g2
  have g5 := (mul_eq_zero.1 g4).resolve_left hy.ne'
  exact ⟨x, y, U, ⟨hx, hy, by norm_num; exact ⟨by linarith, by linarith⟩⟩, H⟩

/-- **Row 72 is impossible**: the right angle between 9 and 17 is forced. -/
theorem no_row72 {V : Type} {z : V → E} (hz : RealRays z) (e : maskGraph 18 (row 72) ≃g orthGraph z) : False := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, hc, ha, q1, q2, q3⟩ := k72
  obtain ⟨x, y, U, hx, hy, H, hD⟩ := all_rays hz e pos72 path72 0 2 3 12 c1 c2 c3 ⟨by decide, c4⟩ ⟨by decide, c5⟩ (by seed_tac pos72) (by seed_tac pos72) (by seed_tac pos72) (by seed_tac pos72) path72_ok hc ha
  have e1 := (hD _ _ (by decide)).1 q1
  have e2 := (hD _ _ (by decide)).1 q2
  have f1 : qd x y (at' pos72 x y 10) (at' pos72 x y 9) = x ^ 2 * y + x ^ 2 - 1 := by dot_tac pos72
  have f2 : qd x y (at' pos72 x y 16) (at' pos72 x y 6) = x * (y ^ 2 - y - 1) := by dot_tac pos72
  have f3 : qd x y (at' pos72 x y 9) (at' pos72 x y 17) = y * (x ^ 2 * (y + 1) ^ 2 - y ^ 2) := by dot_tac pos72
  rw [f1] at e1
  rw [f2] at e2
  have g2 := (mul_eq_zero.1 e2).resolve_left hx.ne'
  exact q3 ((hD _ _ (by decide)).2 (by rw [f3]; linear_combination y * (y + 1) * e1 - y * g2))

theorem known : ∀ h ∈ four, Known h := by
  intro h hh
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  exacts [known6, known59, known71, known73]

end ThreeColours
