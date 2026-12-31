import ExceptionalTurn.Contacts
import TwoWinners.Statement
import TwoAverages.Local

/-!
# The local estimates of 057v: definitions and statements

Source: math-model 057v (`turn-count/057v-thirty-six-contacts.md`), sections 2, 3 and 6, by another model.  Definitions and
statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.

`ExceptionalTurn` proves inequality (1) of 057v and "at least 36 contacts" from one hypothesis `LocalScores`: seven bounds
for the true score of an occurrence of a ray, i.e. for probabilities of events on the sphere.  Here `LocalScores` is proved
from ONE hypothesis about real numbers, `TurnLocal`, which is what the program `turn_local.cpp` checks.

From other libraries: `TwoWinners.gapF t = 2 arcsin(sin(t/2)/√2)/π`: `f` of the text; `TwoAverages.h0 = (2-√3)/3`;
`ExceptionalTurn.price X Y = M(X, Y)`, `ExceptionalTurn.rew s t u`: the reward `B` (4); `PatternRule.dir`: the uniform
probability on directions; `Polygon.Frame a b c`: orthonormal; `Mates.at' b c t = cos t • b + sin t • c`;
`TwoAverages.BeatA a b c Θ`: `a` beats `b` and `c`, and a ray at one of the angles `Θ` beats `a`;
`TwoAverages.BothA a b c Θ`: `a`, one of `b`, `c`, and a ray at one of the angles `Θ` are candidates (`|p·x| > 1/√3`).
-/

open scoped InnerProductSpace
open Real

namespace ThirtySixContacts

open TwoWinners (gapF)
open TwoAverages (h0)
open ExceptionalTurn (price rew)

/-! ### 1. The functions of one angle -/

/-- `h(v) = (1/π) ∫_v^(π/2) (√(1 - a²/cos²(t/2)) - a) dt` with `a = 1/√3`, and 0 for `v ≥ π/2`. -/
noncomputable def hh (v : ℝ) : ℝ :=
  if v < π / 2 then (∫ t in v..(π / 2), (√(1 - 1 / (3 * cos (t / 2) ^ 2)) - 1 / √3)) / π else 0

/-- `d(v) = h(v) - h(2v)/2`. -/
noncomputable def dd (v : ℝ) : ℝ := hh v - hh (2 * v) / 2

/-- `X(t) = cos² 2t`. -/
noncomputable def XX (t : ℝ) : ℝ := cos (2 * t) ^ 2

/-- `E(X(t))`, `E(X) = M(X, 0)`. -/
noncomputable def EE (t : ℝ) : ℝ := price (XX t) 0

/-! ### 2. Gaps, for any number of marks -/

/-- The sum of `g` over the gaps of `l < x₁ < … < x_k < r`. -/
def gapSum (g : ℝ → ℝ) : ℝ → List ℝ → ℝ → ℝ
  | l, [], r => g (r - l)
  | l, x :: xs, r => g (x - l) + gapSum g x xs r

/-- `G(S)`: the sum of `f` over the cyclic gaps of a set `S` of points of the circle of length `π`, given by representatives in an
interval shorter than `π` (0 for the empty set). -/
noncomputable def GG (S : Finset ℝ) : ℝ :=
  match S.sort (· ≤ ·) with
  | [] => 0
  | x :: xs => gapSum gapF x xs (x + π)

/-- `a` beats all rays at the angles `S` in the plane of `b`, `c`. -/
def Wins (a b c : TriangleRules.E) (S : Finset ℝ) : Set TriangleRules.E :=
  {p | ∀ t ∈ S, ⟪p, Mates.at' b c t⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}

/-- **The gap formula**: a ray is stronger than all rays at the angles `S` in the plane orthogonal to it with the probability
`1 - G(S)`.  Any finite non-empty set `S`. -/
def GapFormula : Prop :=
  ∀ a b c : TriangleRules.E, Polygon.Frame a b c → ∀ S : Finset ℝ, S.Nonempty → (∀ s ∈ S, ∀ t ∈ S, s - t < π) →
    PatternRule.dir.real (Wins a b c S) = 1 - GG S

/-! ### 3. A quarter -/

/-- A list of marks in a quarter: increasing, inside `(0, π/2)`. -/
def Marks (xs : List ℝ) : Prop := xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, 0 < x ∧ x < π / 2

/-- **The expression (3)** for a quarter with the marks `xs` (0 without marks), with a factor `κ` (`37000` in 057v, 0 in 057x) for the
second experiment and any price `e t` of a mark at `t`. -/
noncomputable def QQ (κ : ℝ) (e : ℝ → ℝ) (xs : List ℝ) : ℝ :=
  if xs = [] then 0 else
    10 ^ 6 * (gapSum gapF 0 xs (π / 2) - 1 / 3) + κ * (xs.length * h0 - dd (xs.headD 0) - dd (π / 2 - xs.getLastD 0)) +
      (xs.map e).sum

/-- **Restriction to quarters**: the score of an occurrence with the marks `xs` in the first and `ys` in the second quarter,
one contact for each mark, without the condition on the opposite winner. -/
def QuarterBound : Prop :=
  ∀ κ : ℝ, 0 ≤ κ → ∀ (e : ℝ → ℝ) (a b c : TriangleRules.E), Polygon.Frame a b c → ∀ xs ys : List ℝ, Marks xs → Marks ys →
    10 ^ 6 * PatternRule.dir.real (TwoAverages.BeatA a b c (TwoAverages.Ang xs.toFinset ys.toFinset)) +
      κ * ((xs.length + ys.length : ℕ) * h0 -
        PatternRule.dir.real (TwoAverages.BothA a b c (TwoAverages.Ang xs.toFinset ys.toFinset))) +
      ((xs.map e).sum + (ys.map e).sum) ≤ QQ κ e xs + QQ κ e ys

/-- **Deletion of a mark**: from a quarter with at least three marks one mark can be taken away such that putting it back raises (3)
by at most `10⁶ (2 f(π/8) - f(π/4)) + κ h₀ + max e`. -/
def Deletion : Prop :=
  ∀ κ : ℝ, 0 ≤ κ → ∀ (e : ℝ → ℝ) (C : ℝ), (∀ t, e t ≤ C) → ∀ xs : List ℝ, Marks xs → 3 ≤ xs.length →
    ∃ ys : List ℝ, ys.Sublist xs ∧ ys.length + 1 = xs.length ∧
      QQ κ e xs ≤ QQ κ e ys + (10 ^ 6 * (2 * gapF (π / 8) - gapF (π / 4)) + κ * h0 + C)

/-- `Q₁(t)`: (3) for one mark, written out. -/
noncomputable def Q1 (t : ℝ) : ℝ :=
  10 ^ 6 * (gapF t + gapF (π / 2 - t) - 1 / 3) + 37000 * (h0 - dd t - dd (π / 2 - t)) + EE t

/-- (3) for two marks with the boundary gaps `u`, `v`. -/
noncomputable def Q2 (u v : ℝ) : ℝ :=
  10 ^ 6 * (gapF u + gapF (π / 2 - u - v) + gapF v - 1 / 3) + 37000 * (2 * h0 - dd u - dd v) + (EE u + EE v)

/-- **The four rows** of the table in section 2. -/
structure FourRows : Prop where
  one : ∀ t, 0 < t → t < π / 2 → Q1 t ≤ 15990
  dup : ∀ t, 0 < t → t < π / 2 → Q1 t + 37000 * h0 + EE t ≤ 18820
  two : ∀ u v, 0 < u → 0 < v → u + v < π / 2 → Q2 u v ≤ 22610
  perp : ∀ t, 0 < t → t < π / 2 → 2 * Q1 t - 1750 * (1 - XX t) ≤ 30220

/-! ### 4. The triangle of 044 -/

/-- The height `h = min(h₁, h₂)` of the triangle; `h₂` is left out if its denominator is not positive. -/
noncomputable def triH (θ φ : ℝ) : ℝ :=
  let h₁ := (tan (θ / 2) - tan (φ / 2)) * sin θ * sin φ / (sin φ + sin θ * cos φ)
  let h₂ := (1 - sin θ + tan (φ / 2) * cos θ) / (1 - cos θ * cot φ)
  if 0 < 1 - cos θ * cot φ then min h₁ h₂ else h₁

/-- `M₀`: the mean of `1 + (1-t)² + w²` over the triangle with the corners `(w, t) = (F, 0), (A, 0), (F + h cot φ, h)`. -/
noncomputable def triM (θ φ : ℝ) : ℝ :=
  let A := tan (θ / 2)
  let F := tan (φ / 2)
  let h := triH θ φ
  let z := F + h * cot φ
  2 + (h ^ 2 - 4 * h + A ^ 2 + F ^ 2 + z ^ 2 + A * F + A * z + F * z) / 6

/-- One summand of the loss: `Δ h/(4π M₀^(3/2))`, 0 for `θ ≤ φ`. -/
noncomputable def tri (θ φ : ℝ) : ℝ :=
  if φ < θ then (tan (θ / 2) - tan (φ / 2)) * triH θ φ / (4 * π * √(triM θ φ) ^ 3) else 0

/-- `loss(α, β)`: the sum over `θ ∈ {α, π/2 - α}`, `φ ∈ {β, π/2 - β}`. -/
noncomputable def loss (α β : ℝ) : ℝ :=
  tri α β + tri α (π / 2 - β) + tri (π / 2 - α) β + tri (π / 2 - α) (π / 2 - β)

/-- **The subtraction of 044, for one end of a contact**: `a, m, n` and `b, m', n'` two bases, `a ⟂ b`; `α` the angle between `b`
and the nearer of `m`, `n`, `β` between `a` and the nearer of `m'`, `n'`.  With at least the probability `loss(α, β)` the ray `a` wins
its base, `b` is stronger than `a`, and `b` does not win its base. -/
def TriangleLoss : Prop :=
  ∀ a m n b m' n' : TriangleRules.E, Polygon.Frame a m n → Polygon.Frame b m' n' → ⟪a, b⟫_ℝ = 0 →
    ∀ α β : ℝ, 0 < α → α ≤ π / 4 → 0 < β → β ≤ π / 4 → cos (2 * α) ^ 2 = (1 - 2 * ⟪b, m⟫_ℝ ^ 2) ^ 2 →
      cos (2 * β) ^ 2 = (1 - 2 * ⟪a, m'⟫_ℝ ^ 2) ^ 2 →
      loss α β ≤ PatternRule.dir.real
        {p | p ∈ TwoWinners.Win a m n ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, b⟫_ℝ ^ 2 ∧ p ∉ TwoWinners.Win b m' n'}

/-! ### 5. The hypothesis: what the program calculates -/

/-- **The price of a single contact** `P(α, β) = Q₁(α) - E(X) + M(X, Y) - 10⁶ loss(α, β)`, `X = X(α)`, `Y = X(β)`. -/
noncomputable def PP (α β : ℝ) : ℝ := Q1 α - EE α + price (XX α) (XX β) - 10 ^ 6 * loss α β

/-- **The numerical hypothesis**, the check of `turn_local.cpp`: `P(α₁, β₁) + P(α₂, β₂) - 400 B ≤ 29760` for all angles in
`(0, π/4]` and both possible values `s > 0`, with `B` for `s`, `t = tan β₂`, `u = tan β₁`.  Only real numbers. -/
def TurnLocal : Prop :=
  ∀ α₁ α₂ β₁ β₂ s : ℝ, 0 < α₁ → α₁ ≤ π / 4 → 0 < α₂ → α₂ ≤ π / 4 → 0 < β₁ → β₁ ≤ π / 4 → 0 < β₂ → β₂ ≤ π / 4 →
    (s = cos (α₁ + α₂) ∨ s = |sin (α₁ - α₂)|) → 0 < s →
      PP α₁ β₁ + PP α₂ β₂ - 400 * rew s (tan β₂) (tan β₁) ≤ 29760

/-- **The local estimates from the numbers.** -/
def LocalFromNumbers : Prop := TurnLocal → ExceptionalTurn.LocalScores

/-! ### 6. A ray in two bases, counted once: (4) of 057y -/

/-- **(4) of 057y, section 3.**  The mates of `x` are at the angles `0, π/2` and `δ, π/2 + δ`, the blockers at the angles `U`.
The probability that `x` wins at least one of its two bases and some blocker beats it is
`G(U∪A) + G(U∪B) - G(U∪A∪B) + G(A∪B) - 4/3`. -/
def CentreFormula : Prop :=
  ∀ a b c : TriangleRules.E, Polygon.Frame a b c → ∀ δ : ℝ, 0 ≤ δ → δ < π / 2 → ∀ U : Finset ℝ, (∀ t ∈ U, 0 ≤ t ∧ t < π) →
    let A : Finset ℝ := {0, π / 2}
    let B : Finset ℝ := {δ, π / 2 + δ}
    PatternRule.dir.real {p | (p ∈ Wins a b c A ∨ p ∈ Wins a b c B) ∧ ∃ t ∈ U, ⟪p, a⟫_ℝ ^ 2 < ⟪p, Mates.at' b c t⟫_ℝ ^ 2} =
      GG (U ∪ A) + GG (U ∪ B) - GG (U ∪ A ∪ B) + GG (A ∪ B) - 4 / 3

end ThirtySixContacts
