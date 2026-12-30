import TurnsHarmonic.Statement

/-!
# More extra pairs from the tangent of an angle: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 040c (`turn-count/040c-tangent-turns.md`), by another
model.  It sharpens 040b (library `TurnsHarmonic`).  Proofs: `Tangent.lean`, `Turn.lean` (sections 1 and 2),
`Costs.lean`, `Total.lean`, `Count.lean` (sections 2 and 4); `Giant.lean`, `Checker.lean`, `Sound.lean`, `TanTab.lean`,
`TanTables.lean`, `Prog.lean`, `Bridge.lean`, `Local.lean`, `Tasks.lean`, `Run*.lean`, `Runs.lean`, `Table.lean` (sections 3 and
5: the local estimates, checked in the kernel); `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`; `Turns.Orth`, `Turns.rowImb`, `Turns.colImb`:
orthogonal matrices and their imbalances; `TurnsHarmonic.JJ R = (35 ∑ (R i j)⁴ - 63)/8`;
`TurnsHarmonic.Eleven x s`: a Kochen-Specker system with exactly eleven bases, every ray in one of them or in two, a ray in
two bases (a *centre*) with at most one centre among its mates, `s` bases with two centres;
`TurnsHarmonic.jc`, `js`: the harmonic costs `j`, `jₛ`; `TurnsHarmonic.F2 θ = cos² 2θ`; `TurnsHarmonic.Pairing`: a set of
disjoint pairs; `TurnsHarmonic.azi`, `rat`: azimuths and factors of the blockers of a centre; `TurnsHarmonic.cnt`: the
number of centres in a list; `WeightedWinners.WLoss a b c Φ Θ r`: the event of a ray `a`, in a frame `a b c`: with its
bases at the azimuths `Φ i` it wins one of them, and it loses to a blocker at an azimuth `Θ k` with the factor `r k`;
`PatternRule.dir`: the uniform probability measure on directions; `ThreeLoose.numExtra G`: the number `E` of right angles
in no base.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TangentTurns

open TurnsHarmonic

/-! ### 1. The matrix bound -/

/-- The penalty as a function of `d = cos 2β`, `0 ≤ β ≤ 45°`: `D(tan β) = (1 - √2 tan β)₊`, since
`tan² β = (1-d)/(1+d)`. -/
noncomputable def pn (d : ℝ) : ℝ := max 0 (1 - √(2 * (1 - d) / (1 + d)))

/-- The reward `G(a) = (1 - 2a)₊`. -/
noncomputable def gg (a : ℝ) : ℝ := max 0 (1 - 2 * a)

/-- The contribution of one entry of a matrix: `[G(|a|) - D(u) - D(v)]₊`, where `u` is the smaller over the
larger modulus of the two other entries of the row, `v` the same for the column.  With the row imbalance `d`,
`u² = (1-d)/(1+d)` (`pn_ratio`). -/
noncomputable def act (R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  max 0 (gg |R i j| - pn (Turns.rowImb R i j) - pn (Turns.colImb R i j))

/-- `V + l J ≤ κ` for all orthogonal matrices. -/
def MatrixBoundOf (l κ : ℝ) : Prop :=
  ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Turns.Orth R → ∑ i, ∑ j, act R i j + l * JJ R ≤ κ

/-- **(1)**: `V + J/6 ≤ 8/9` for all orthogonal matrices. -/
def MatrixBound : Prop := MatrixBoundOf (1 / 6) (8 / 9)

/-! ### 2. The local costs, in angles -/

/-- The penalty for a blocker at the azimuth `θ` from a mate: `(1 - √2 tan β)₊`, `β` the angle to the nearer mate. -/
noncomputable def pen (θ : ℝ) : ℝ := pn |Real.cos (2 * θ)|

/-- The reward of a turn between two blockers at the azimuths `θ`, `θ'`. -/
noncomputable def rew (θ θ' : ℝ) : ℝ := gg |Real.cos (θ - θ')|

/-- The extra neighbours of a private ray: private; a centre with `k ≤ 3` ("low"); a centre with `k = 4` ("high"). -/
inductive Nbr
  | priv
  | low
  | high
  deriving DecidableEq

/-- The factor of a blocker in its comparison with a private ray. -/
noncomputable def nRatio : Nbr → ℝ
  | .low => 21 / 20
  | _ => 1

/-- The number of bases through a blocker. -/
noncomputable def nMult : Nbr → ℝ
  | .priv => 1
  | _ => 2

/-- What a low centre pays for each of its private extra neighbours. -/
noncomputable def nSur : Nbr → ℝ
  | .low => 43400
  | _ => 0

/-- The number of centres in a list of neighbours. -/
def cntN {m : ℕ} (k : Fin m → Nbr) : ℕ := (Finset.univ.filter fun i => k i ≠ .priv).card

/-- **The cost `C(x)` of a private ray is at most `cap`**, for all positions.  `a` is the ray, `b`, `c` its mates, `θ i` the
azimuths of its `m` extra neighbours, of the kinds `k i`: `10⁷ P + 18000 ∑ D + 3000 L - 18000 M ≤ cap`, `M` the
reward of some pairing of the neighbours. -/
def PrivateBound {m : ℕ} (k : Fin m → Nbr) (cap : ℝ) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ θ : Fin m → ℝ, ∃ M : Finset (Fin m × Fin m), Pairing M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => nRatio (k i))
      + 18000 * ∑ i, pen (θ i) + 3000 * ∑ i, nMult (k i) * jc (F2 (θ i))
      - 18000 * ∑ p ∈ M, rew (θ p.1) (θ p.2) ≤ cap

/-- **The cost `C(x)` of a centre is at most `cap`**, for all positions.  `a` is the ray; its bases have their mates
at the azimuths `0, 90°` and `α, α + 90°`.  `z = 1`: the mate at the azimuth 0 is a centre, and a blocker; `z = 0`: no
centre mate.  `θ i`: the azimuths of the `m` extra neighbours; `s i`: is it a centre?  A private one is compared with the
factor `1/r`. -/
def CentreBound (z : ℕ) {m : ℕ} (s : Fin m → Bool) (r cap : ℝ) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ (α : ℝ) (θ : Fin m → ℝ), ∃ M : Finset ((Fin z ⊕ Fin m) × (Fin z ⊕ Fin m)),
    Pairing M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c ![0, α] (azi z θ) (rat z s r))
      + 18000 * (z * pen α + ∑ i, min (pen (θ i)) (pen (θ i - α)))
      + 3000 * (js (F2 α) + z * jc (F2 α)
          + ∑ i, (if s i then 2 else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α))))
      - 18000 * ∑ p ∈ M, rew (azi z θ p.1) (azi z θ p.2) ≤ cap

/-! ### 3. The tables of section 3 -/

/-- The factor of a centre in its comparisons with private extra neighbours: 1.05 for `k ≤ 3`, otherwise 1. -/
noncomputable def cratio (k : ℕ) : ℝ := if k ≤ 3 then 21 / 20 else 1

/-- The table for the centres: the column `C(x) ≤`. -/
def capC : ℕ → ℕ → ℕ → ℝ
  | 0, 0, 0 => 15750
  | 0, 1, 0 => 190000
  | 0, 1, 1 => 247000
  | 0, 2, 0 => 351000
  | 0, 2, 1 => 406000
  | 0, 2, 2 => 467500
  | 0, 3, 0 => 413600
  | 0, 3, 1 => 581500
  | 0, 4, 0 => 640000
  | 1, 0, 0 => 197149
  | 1, 1, 0 => 331000
  | 1, 1, 1 => 396000
  | 1, 2, 0 => 445200
  | 1, 2, 1 => 565500
  | 1, 3, 0 => 614000
  | _, _, _ => 0

/-- The right side of (3), `289300 + 50400 (m-2) - 86800 (2-m)₊`; for `m = 0` the left side is 0. -/
def capP : ℕ → ℝ
  | 0 => 0
  | 1 => 152100
  | 2 => 289300
  | 3 => 339700
  | 4 => 390100
  | 5 => 440500
  | _ => 0

/-- **The table for the centres**: all rows with `z ≤ 1`, `z + m + q ≤ 4`. -/
def CentreTable : Prop :=
  ∀ (z m : ℕ) (s : Fin m → Bool), z ≤ 1 → z + m + cnt s ≤ 4 →
    CentreBound z s (cratio (z + m + cnt s)) (capC z m (cnt s))

/-- **(3)**, for the private rays: `m + q ≤ 5`, and a centre with `k = 4` only if `m + q ≤ 3`.  The transfers
`43400` from the low centres are on the right side. -/
def PrivateTable : Prop :=
  ∀ (m : ℕ) (k : Fin m → Nbr), m + cntN k ≤ 5 → (∀ i, k i = .high → m + cntN k ≤ 3) →
    PrivateBound k (capP m + ∑ i, nSur (k i))

/-- **The local estimates of section 3**: inequalities about at most five angles. -/
structure LocalEstimates : Prop where
  centre : CentreTable
  priv : PrivateTable

/-! ### 4. The theorem -/

/-- **The theorem of 040c.**  29 rays (four centres): at least 36, 35, 34 extra pairs if 0, 1, 2 bases contain two
centres.  30 rays (three centres): at least 35, 34 if 0, 1 bases do. -/
def ExtraPairs : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (s : ℕ), Eleven x s →
    (Fintype.card V = 29 → (s = 0 → 36 ≤ ThreeLoose.numExtra (orthGraph x)) ∧
      (s = 1 → 35 ≤ ThreeLoose.numExtra (orthGraph x)) ∧ (s = 2 → 34 ≤ ThreeLoose.numExtra (orthGraph x))) ∧
    (Fintype.card V = 30 → (s = 0 → 35 ≤ ThreeLoose.numExtra (orthGraph x)) ∧
      (s = 1 → 34 ≤ ThreeLoose.numExtra (orthGraph x)))

end TangentTurns
