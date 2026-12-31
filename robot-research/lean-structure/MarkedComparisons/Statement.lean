import TurnsHarmonic.Statement

/-!
# Marked comparisons: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 042c
(`three-bowties/042c-marked-comparisons.md`), with the matrix bound and the centre table of 040c
(`turn-count/040c-tangent-turns.md`), by another model.  Proofs: `Tangent.lean`, `Poly.lean`, `Matrix.lean`
(the matrix bound (1)), `Reserve.lean` (the bound (2) with reserves), `Costs.lean`, `Total.lean`, `Count.lean`
(sections 3 and 4), `Local.lean` (the rows with at most one
blocker), `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`; `Turns.Orth`, `Turns.rowImb`, `Turns.colImb`:
orthogonal matrices and their imbalances; `TurnsHarmonic.JJ R = (35 ∑ (R i j)⁴ - 63)/8`;
`TurnsHarmonic.Eleven x s`: a Kochen-Specker system with exactly eleven bases, every ray in one of them or in two, a ray in
two bases (a *centre*) with at most one centre among its mates, `s` bases with two centres;
`TurnsHarmonic.jc`, `js`: the harmonic costs `j`, `jₛ`; `TurnsHarmonic.F2 θ = cos² 2θ`; `TurnsHarmonic.Pairing`: a set of
disjoint pairs; `WeightedWinners.WLoss a b c Φ Θ r`: the event of a ray `a`, in a frame `a b c`: with its bases at the
azimuths `Φ i` it wins one of them, and it loses to a blocker at an azimuth `Θ k` with the factor `r k`;
`PatternRule.dir`: the uniform probability measure on directions; `ThreeLoose.numExtra G`: the number `E` of right angles
in no base.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace MarkedComparisons

open TurnsHarmonic

/-! ### 1. The matrix bound -/

/-- The penalty as a function of `d = cos 2β`, `0 ≤ β ≤ 45°`: `(1 - √2 tan β)₊`, since `tan² β = (1-d)/(1+d)`. -/
noncomputable def pn (d : ℝ) : ℝ := max 0 (1 - √(2 * (1 - d) / (1 + d)))

/-- The reward `G(a) = (1 - 2a)₊`. -/
noncomputable def gg (a : ℝ) : ℝ := max 0 (1 - 2 * a)

/-- The contribution of one entry of a matrix: `[G(|a|) - (1 - √2 u)₊ - (1 - √2 v)₊]₊`, where `u` is the smaller over the
larger modulus of the two other entries of the row, `v` the same for the column.  With the row imbalance `d`,
`u² = (1-d)/(1+d)` (`pn_ratio`). -/
noncomputable def act (R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  max 0 (gg |R i j| - pn (Turns.rowImb R i j) - pn (Turns.colImb R i j))

/-- **(1) of 042c**, divided by 18000: `V + J/6 ≤ 15850/18000` for all orthogonal matrices. -/
def MatrixBound : Prop :=
  ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Turns.Orth R → ∑ i, ∑ j, act R i j + JJ R / 6 ≤ 15850 / 18000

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

/-- The factor of a blocker relative to the private ray `x`.  `s`: `x` has marked the comparison; `r`: the blocker has.
Labels of the text: `n, a: 1`; `b: 1.05`; `t: 40/39`; `r: 39/40`; `d: 1`. -/
noncomputable def lratio : Nbr → Bool → Bool → ℝ
  | .low, _, _ => 21 / 20
  | .priv, true, false => 40 / 39
  | .priv, false, true => 39 / 40
  | _, _, _ => 1

/-- The reserve: 5700 for a comparison marked at both ends. -/
noncomputable def lres : Nbr → Bool → Bool → ℝ
  | .priv, true, true => 5700
  | _, _, _ => 0

/-- The number of bases through a blocker. -/
noncomputable def lmult : Nbr → ℝ
  | .priv => 1
  | _ => 2

/-- The cost moved to the private ray `x`, with `m` extra neighbours, on the comparison with this blocker. -/
noncomputable def lmove (m : ℕ) : Nbr → Bool → Bool → ℝ
  | .low, _, _ => -43400
  | .high, _, _ => if 2 ≤ m then 3100 else 0
  | .priv, true, false => -20644
  | .priv, false, true => 20644
  | .priv, _, _ => 0

/-- The number of centres in a list of neighbours. -/
def cnum {m : ℕ} (k : Fin m → Nbr) : ℕ := (Finset.univ.filter fun i => k i ≠ .priv).card

/-- **The cost `Ĉ(x)` of a private ray is at most `cap`**, for all positions.  `a` is the ray, `b`, `c` its mates, `θ i` the
azimuths of its `m` extra neighbours, of the kinds `k i`.  There is a set `S` of private neighbours to be marked by `x`
(empty if `m + q ≤ 2`) such that, whichever of the comparisons are marked by the neighbours (`R`; none if `m + q ≥ 5`), some
pairing `M` of the neighbours gives
`10⁷ P + ∑ (18000 pen - reserve)₊ + 3000 L - ∑_M (18000 rew - reserves)₊ + (moved costs) ≤ cap`. -/
def PrivateBound {m : ℕ} (k : Fin m → Nbr) (cap : ℝ) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ θ : Fin m → ℝ,
    ∃ S : Fin m → Bool, (∀ i, S i = true → k i = .priv ∧ 3 ≤ m + cnum k) ∧
    ∀ R : Fin m → Bool, (∀ i, R i = true → k i = .priv ∧ m + cnum k ≤ 4) →
    ∃ M : Finset (Fin m × Fin m), Pairing M ∧
      10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) (S i) (R i))
        + ∑ i, max 0 (18000 * pen (θ i) - lres (k i) (S i) (R i))
        + 3000 * ∑ i, lmult (k i) * jc (F2 (θ i))
        - ∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - lres (k p.1) (S p.1) (R p.1) - lres (k p.2) (S p.2) (R p.2))
        + ∑ i, lmove m (k i) (S i) (R i) ≤ cap

/-- **The cost `C(x)` of a centre is at most `cap`**, for all positions (040c).  `a` is the ray; its bases have their mates
at the azimuths `0, 90°` and `α, α + 90°`.  `z = 1`: the mate at the azimuth 0 is a centre, and a blocker.  `θ i`: the
azimuths of the `m` extra neighbours; `s i`: is it a centre?  A private one is compared with the factor `1/r`. -/
def CentreBound (z : ℕ) {m : ℕ} (s : Fin m → Bool) (r cap : ℝ) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ (α : ℝ) (θ : Fin m → ℝ), ∃ M : Finset ((Fin z ⊕ Fin m) × (Fin z ⊕ Fin m)),
    Pairing M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c ![0, α] (azi z θ) (rat z s r))
      + 18000 * (z * pen α + ∑ i, min (pen (θ i)) (pen (θ i - α)))
      + 3000 * (js (F2 α) + z * jc (F2 α)
          + ∑ i, (if s i then 2 else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α))))
      - 18000 * ∑ p ∈ M, rew (azi z θ p.1) (azi z θ p.2) ≤ cap

/-! ### 3. The tables -/

/-- The bounds for `C` at a centre with the numbers `z, m, q` (040c, with 444750 at `(1,2,0)`). -/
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
  | 1, 2, 0 => 444750
  | 1, 2, 1 => 565500
  | 1, 3, 0 => 614000
  | _, _, _ => 0

/-- The factor of a centre in its comparisons with private extra neighbours: 1.05 for `k ≤ 3`, otherwise 1. -/
noncomputable def cratio (k : ℕ) : ℝ := if k ≤ 3 then 21 / 20 else 1

/-- The bounds for `Ĉ` at a private ray with `m` extra neighbours, `q` of them centres. -/
def capP : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 152100
  | 2, _ => 289060
  | 3, 2 => 339700
  | 3, _ => 333980
  | 4, _ => 378900
  | 5, _ => 423820
  | _, _ => 0

/-- **The table for the centres**: all rows with `z ≤ 1`, `z + m + q ≤ 4`. -/
def CentreTable : Prop :=
  ∀ (z m : ℕ) (s : Fin m → Bool), z ≤ 1 → z + m + cnt s ≤ 4 →
    CentreBound z s (cratio (z + m + cnt s)) (capC z m (cnt s))

/-- **The table for the private rays**: `m + q ≤ 5`, and a centre with `k = 4` only if `m + q ≤ 3`. -/
def PrivateTable : Prop :=
  ∀ (m : ℕ) (k : Fin m → Nbr), m + cnum k ≤ 5 → (∀ i, k i = .high → m + cnum k ≤ 3) →
    PrivateBound k (capP m (cnum k))

/-- **The local bounds of section 2**, the only hypothesis: inequalities about at most five angles. -/
structure LocalBounds : Prop where
  centre : CentreTable
  priv : PrivateTable

/-! ### 4. The theorem -/

/-- **The theorem of 042c.**  29 rays (four centres): at least 37, 36, 35 extra pairs if 0, 1, 2 bases contain two
centres.  30 rays (three centres): at least 36, 35 if 0, 1 bases do. -/
def ExtraPairs : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (s : ℕ), Eleven x s →
    (Fintype.card V = 29 → (s = 0 → 37 ≤ ThreeLoose.numExtra (orthGraph x)) ∧
      (s = 1 → 36 ≤ ThreeLoose.numExtra (orthGraph x)) ∧ (s = 2 → 35 ≤ ThreeLoose.numExtra (orthGraph x))) ∧
    (Fintype.card V = 30 → (s = 0 → 36 ≤ ThreeLoose.numExtra (orthGraph x)) ∧
      (s = 1 → 35 ≤ ThreeLoose.numExtra (orthGraph x)))

end MarkedComparisons
