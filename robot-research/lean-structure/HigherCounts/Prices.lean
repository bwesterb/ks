import ManyMates.Statement

/-!
# The price of a shared ray, with a free choice of the comparisons: definitions

`ManyMates.CentreBound` (040d) fixes the comparisons by `k`: the factor 1.05 against private rays if `k ≤ 3`, and the additional correction if
`k = 4`.  In 066e and 066h both are chosen: at a centre in a base of three shared rays the additional correction is used although `k = 3`, and
one comparison between two shared rays gets the factor 1.05.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace HigherCounts

open TurnsHarmonic (jc js F2 Pairing cnt)
open MarkedComparisons (pen rew Nbr lratio lmult)
open ManyMates (Blk azi Apart ded)

/-- The factors of the blockers: 1 for the centre mates, `ρ i` for the extra neighbour `i`. -/
noncomputable def rat (a b : ℕ) {m : ℕ} (ρ : Fin m → ℝ) : Blk a b m → ℝ := Sum.elim (fun _ => 1) ρ

/-- **The cost of a shared ray before the transfers is at most `cap`**, for all positions.  As `ManyMates.CentreBound` (there everything is
explained), but with a factor `ρ i` for every extra neighbour, and with the additional correction for private neighbours if `sat`. -/
def CentrePrice (a b : ℕ) {m : ℕ} (s : Fin m → Bool) (sat : Bool) (ρ : Fin m → ℝ) (cap : ℝ) : Prop :=
  ∀ u v w : E, Polygon.Frame u v w → ∀ (α : ℝ) (θ : Fin m → ℝ), ∃ M : Finset (Blk a b m × Blk a b m),
    Pairing M ∧ Apart M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss u v w ![0, α] (azi a b α θ) (rat a b ρ))
      + 18000 * (((a : ℝ) + b) * pen α + ∑ i, min (pen (θ i)) (pen (θ i - α)))
      + 3000 * (js (F2 α) + ((a : ℝ) + b) * jc (F2 α)
          + ∑ i, (if s i then 2 else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α))))
      - 18000 * ∑ p ∈ M, rew (azi a b α θ p.1) (azi a b α θ p.2)
      - ∑ i, ded sat (s i) (F2 (θ i)) (F2 (θ i - α)) ≤ cap

/-- What a private ray receives (positive: it pays more) on the comparison with a neighbour of the kind `priv`, `low` (the label b of the text: its
strength has the factor 1.05) or `high` (the label a: ordinary strengths, additional correction). -/
noncomputable def mv : Nbr → ℝ
  | .priv => 0
  | .low => -43400
  | .high => 3100

/-- **The cost of a private ray after the transfers is at most `cap`**, for all positions, without marks and reserves: `MarkedComparisons.PrivateBound`
with no mark at either end, the term `2625 cos² 2β` of 040d for each `high` neighbour, and 3100 for each of them for every number of neighbours. -/
def PrivatePrice {m : ℕ} (k : Fin m → Nbr) (cap : ℝ) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ θ : Fin m → ℝ, ∃ M : Finset (Fin m × Fin m), Pairing M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) false false)
      + 18000 * ∑ i, pen (θ i) + 3000 * ∑ i, lmult (k i) * jc (F2 (θ i)) - 18000 * ∑ p ∈ M, rew (θ p.1) (θ p.2)
      + ∑ i, mv (k i) + ∑ i, (if k i = .high then 2625 * F2 (θ i) else 0) ≤ cap

/-! ### 2. The rows that the lines need beyond the tables of the earlier libraries -/

/-- **A row of the table for the centres**: code `ab`, `m` extra neighbours, `q` of them centres, before the transfers.  `sat`: ordinary strengths against private rays and
the additional correction (label a of the text); otherwise the factor 1.05 (label b). -/
def Row (a b m q : ℕ) (sat : Bool) (cap : ℝ) : Prop :=
  ∀ s : Fin m → Bool, cnt s = q → CentrePrice a b s sat (fun i => if s i then 1 else if sat then 1 else 20 / 21) cap

/-- **066e, section 2**: the rows for a private ray with two shared neighbours of which one is `high`; there they are the labels aa and ab.  Proved: `highRows`. -/
def HighRows : Prop := ∀ k : Fin 2 → Nbr, (∃ i, k i = .high) → (∀ i, k i ≠ .priv) → PrivatePrice k 289060

/-- **The special edge** (066h, section 3), the end with code 00, `m = q = 2`: against its first neighbour, the special one, the factor 1.05. -/
def SpecialZero : Prop := CentrePrice 0 0 (fun _ : Fin 2 => true) true (![20 / 21, 1]) 401500
/-- The end with code 20, `m = q = 1`. -/
def SpecialTwenty : Prop := CentrePrice 2 0 (fun _ : Fin 1 => true) true (fun _ => 21 / 20) 515500

/-- **Hypothesis of line 41**: code 11 with `m = 1`, `q = 0` (040d: `517900 - 43400`).  Not proved here. -/
def Sharp41 : Prop := Row 1 1 1 0 false 474500

/-- **Hypotheses of line 52**: code 20 with `m = 1` (066e, bold: 465000 with ordinary strengths; 040d: 470000), and the two prices of the special edge.  Not proved here. -/
structure Sharp52 : Prop where
  twenty : Row 2 0 1 0 true 465000
  twenty_one : Row 2 0 1 1 true 470000
  special_zero : SpecialZero
  special_twenty : SpecialTwenty

/-- **The systems of the text**: uncolourable, exactly twelve bases (all bases of all right angles), every ray in one of them or in two. -/
structure Flat12 {V : Type} [Fintype V] (x : V → E) : Prop where
  ks : IsKS x
  flat : EndPrices.Flat (orthGraph x)
  twelve : (EndPrices.bases (orthGraph x)).card = 12

end HigherCounts
