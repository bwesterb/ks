import BlockedCandidates.Main
import HighMultiplicity.Main

/-!
# The table of savings as a theorem: statements

Statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 046f, section 3 (`winner-backup/046f-both-mates-and-high-rays.md`), by another model, and 056r, which uses its table.

`BlockedCandidates.SavingsTable` says that the numbers `D`, `D'` of 046f, section 3, are lower bounds of certain sums of functions `L(θ)`, `J(θ)`, `c(θ)`, which are areas on the sphere
(`LL`, `JJ`, `CC` there), for all angles `θ`, `θ'` from 0 to 90 degrees.  It was a hypothesis of the theorems of 056r; here it is a theorem, `savings_table`, with exactly that statement.
The statements below are those of `BlockedCandidates.Main` without this hypothesis.  Still open there are numbers that have nothing to do with the table:
`PairedMarks 131713` (inequality (3) of 056r), `ThreeWinners jText` (its section 3), `MarkTurn` (its section 5).  They are written out as hypotheses.
The theorems of `HighMultiplicity` never had such a hypothesis (they use a better distribution of the savings instead of the table); `HighMain` lists them again.
The rows `hi` of the table of 046f (a base with a ray in three or more bases) are part of neither library and are not proved here.
-/

namespace SavingsProof

open BlockedCandidates

/-- 056r, 29 rays: at least 25 extra pairs, or 24 and five bases in a ring with two more attached. -/
def Rays29 : Prop := PairedMarks 131713 → ThreeWinners jText → TwentyNine

/-- 056r, 30 rays: at least 27 extra pairs, or 26 and one of two code lists. -/
def Rays30 : Prop := PairedMarks 131713 → MarkTurn → ThreeWinners jText → Thirty

/-- 30 rays without section 5 of 056r: the ring of six bases is a third exception. -/
def Rays30Six : Prop := PairedMarks 131713 → ThreeWinners jText → ThirtySix

/-- Inequality (2) of 056r with the rebate `57000`. -/
def Second57 : Prop := PairedMarks 131713 → SecondInequality 57000

/-- The main theorems of `HighMultiplicity` (046f and 046g), all without a hypothesis about numbers. -/
def HighMain : Prop :=
  HighMultiplicity.RawInequality ∧ HighMultiplicity.PaidInequality ∧ HighMultiplicity.SharperInequality ∧ HighMultiplicity.BranchingCharge ∧
    HighMultiplicity.JointRaw ∧ HighMultiplicity.JointPaid ∧ HighMultiplicity.JointSharper ∧ HighMultiplicity.MateCount ∧ HighMultiplicity.PathCount ∧
    HighMultiplicity.SixBases ∧ HighMultiplicity.Universal ∧ HighMultiplicity.HighTable ∧ HighMultiplicity.HighTableCritical ∧ HighMultiplicity.MoreRows

end SavingsProof
