import ExceptionalTurn.General

/-! # 057u: main theorems.  No hypotheses beyond those in the statements (`Statement.lean`). -/

namespace ExceptionalTurn

/-- **Part 1**: a matrix with an entry `Y < 1` has no zero; all these entries lie on one permutation. -/
theorem part_one : PartOne := partOne

/-- **Part 2**: every other entry has `Y ≥ F(y)`. -/
theorem part_two : PartTwo := partTwo

/-- **Part 2**, equality at both other entries for `0 < y ≤ 1/3`. -/
theorem part_two_sharp : PartTwoSharp := partTwoSharp

/-- **Part 3**: at most one entry has `Y < 1/3`. -/
theorem part_three : PartThree := partThree

/-- **(1)** is necessary and sufficient. -/
theorem sharp_weights : SharpWeights := sharpWeights

/-- **The three examples and the family with equality** satisfy (1). -/
theorem examples : (Weight gInd ∧ CondOne gInd) ∧
    (Weight (fun y => max 0 (1 - 2 * y)) ∧ CondOne fun y => max 0 (1 - 2 * y)) ∧
    (Weight (fun y => max 0 (1 - y) / 2) ∧ CondOne fun y => max 0 (1 - y) / 2) ∧
    (∀ θ, 0 ≤ θ → θ < 1 / 3 → Weight (gTheta θ) ∧ CondOne (gTheta θ) ∧ gTheta θ (1 / 3) = 1 / 3 ∧
      ∀ y, 0 < y → y < 1 / 3 → gTheta θ y + 2 * gTheta θ (F y) = 1) ∧
    ∀ y, 0 ≤ y → y ≤ 1 → psi (F y) = y ∧ F (psi y) = y :=
  ⟨weight_ind, weight_two, weight_half, fun _ h0 h1 => ⟨(weight_theta h0 h1).1, (weight_theta h0 h1).2, gTheta_eq h0 h1⟩,
    fun _ h0 h1 => ⟨psi_F h0 h1, F_psi h0 h1⟩⟩

/-- **(2)**, for any supplying bases. -/
theorem turn_count : TurnCount := turnCount

/-- **(2)**, with the largest tangents. -/
theorem turn_count_max : TurnCountMax := turnCountMax

/-- **(3)**, for every nonnegative combination of even Legendre degrees. -/
theorem harmonic_count : HarmonicCount := harmonicCount

/-- **(3) with the summand (4)**. -/
theorem rule_count : RuleCount := ruleCount

end ExceptionalTurn
