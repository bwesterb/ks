import LensEstimate.Exact
import LensEstimate.MarkLoss
import LensEstimate.Statement
import ThirtySixContacts.Rays
import ThirtySixContacts.Turn

/-!
# What the program calculates, as a statement about real numbers

`LocalNumbers`: the rows of the table in section 5 of 057z.  No ray, no base and no probability occurs in it: only the function `f = gapF` of the
gaps, the prices `M = mu38`, the bound `missQ` of (6), the losses of the triangles, and the rewards of the turns.
`local_of_numbers` (in `Local.lean`): `LocalNumbers → LocalTable`.
-/

open Real

namespace LensEstimate

open ThirtySixContacts (gapSum Marks XX near loss)
open TwoWinners (gapF)

/-- **One quarter with the marks `xs`**, at a ray with `m` marks in all; `Y t` is `cos² 2β` at the opposite end of the mark at the angle `t`. -/
noncomputable def valQ (m : ℝ) (xs : List ℝ) (Y : ℝ → ℝ) : ℝ :=
  10 ^ 6 * (gapSum gapF 0 xs (π / 2) - 1 / 3) + 85 * 498 * max 0 (6 - m) * missQ (13 / 80) xs + (xs.map fun t => mu38 (XX t) (Y t)).sum

/-- **HYPOTHESIS: the numbers of `lens.cpp`.** -/
structure LocalNumbers : Prop where
  /-- one mark -/
  one : ∀ t y, 0 < t → t < π / 2 → 0 ≤ y → y ≤ 1 → valQ 1 [t] (fun _ => y) + valQ 1 [] 0 ≤ 16835
  /-- two marks in one quarter -/
  same2 : ∀ xs Y, Marks xs → xs.length = 2 → (∀ t, 0 ≤ Y t ∧ Y t ≤ 1) → valQ 2 xs Y + valQ 2 [] 0 ≤ 20448
  /-- three marks in one quarter -/
  same3 : ∀ xs Y, Marks xs → xs.length = 3 → (∀ t, 0 ≤ Y t ∧ Y t ≤ 1) → valQ 3 xs Y + valQ 3 [] 0 ≤ 23705
  /-- four to ten marks -/
  many : ∀ (xs ys : List ℝ) (Y Z : ℝ → ℝ), Marks xs → Marks ys → (∀ t, 0 ≤ Y t ∧ Y t ≤ 1) → (∀ t, 0 ≤ Z t ∧ Z t ≤ 1) →
    4 ≤ xs.length + ys.length → xs.length + ys.length ≤ 10 →
    valQ ((xs.length + ys.length : ℕ) : ℝ) xs Y + valQ ((xs.length + ys.length : ℕ) : ℝ) ys Z ≤
      27735 + 5130 * (((xs.length + ys.length : ℕ) : ℝ) - 2)
  /-- two marks in different quarters: with one turn and the two losses -/
  two : ∀ t₁ t₂ β₁ β₂ : ℝ, 0 < t₁ → t₁ < π / 2 → 0 < t₂ → t₂ < π / 2 → 0 < β₁ → β₁ ≤ π / 4 → 0 < β₂ → β₂ ≤ π / 4 → 0 < |sin (t₁ - t₂)| →
    valQ 2 [t₁] (fun _ => XX β₁) + valQ 2 [t₂] (fun _ => XX β₂) - 10 ^ 6 * (loss (near t₁) β₁ + loss (near t₂) β₂)
      - 498 * rewL |sin (t₁ - t₂)| (tan β₂) (tan β₁) ≤ 27735
  /-- two marks in one quarter, one in the other: with two turns and three losses -/
  three : ∀ t₁ t₂ t₃ β₁ β₂ β₃ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < π / 2 → 0 < t₃ → t₃ < π / 2 → 0 < β₁ → β₁ ≤ π / 4 → 0 < β₂ → β₂ ≤ π / 4 →
    0 < β₃ → β₃ ≤ π / 4 → 0 < |sin (t₁ - t₃)| → 0 < |sin (t₂ - t₃)| →
    valQ 3 [t₁, t₂] (fun t => if t = t₁ then XX β₁ else XX β₂) + valQ 3 [t₃] (fun _ => XX β₃)
      - 10 ^ 6 * (loss2 (π / 2 - t₁) (t₂ - t₁) β₁ + loss2 t₂ (t₂ - t₁) β₂ + loss (near t₃) β₃)
      - 498 * (rewL |sin (t₁ - t₃)| (tan β₃) (tan β₁) + rewL |sin (t₂ - t₃)| (tan β₃) (tan β₂)) ≤ 32865

lemma valQ_nil (m : ℝ) (Y : ℝ → ℝ) : valQ m [] Y = valQ m [] 0 := by simp [valQ]

end LensEstimate
