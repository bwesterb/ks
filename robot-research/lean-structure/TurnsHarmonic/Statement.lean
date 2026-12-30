import Turns.Statement
import WeightedWinners.Statement
import EndpointCaps.Statement

/-!
# More extra pairs from turns and the fourth harmonic: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 040b
(`turn-count/040b-turns-and-the-fourth-harmonic.md`), by another model.  Proofs: `Joint.lean` (the matrix bound (1)),
`Energy.lean`, `Harmonic.lean` (inequality (2)), `Select.lean`, `Angles.lean`, `Costs.lean`, `Total.lean` (section 3 and
the inequality (3)), `Rules.lean` (the two lower bounds of `d` from Rule V), `Count.lean`
(section 5), `Round.lean`, `Pack.lean`, `Wide.lean`, `Checker.lean`, `Sound.lean`, `TabData.lean`, `Tables.lean`, `Prog.lean`,
`Bridge.lean`, `Local.lean`, `Tasks.lean`, `Run*.lean`, `Small.lean`, `Estimates.lean` (section 4), `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`; `EndPrices.bases G`: the triangles of `G`;
`EndPrices.Flat G`: every ray in one base or two; `EndPrices.IsShared G v`: `v` in two bases (a *centre*);
`EndPrices.zz G v`, `mm G v`, `qq G v`: the numbers `z`, `m`, `q` of centre mates, of extra neighbours, of centres
among the extra neighbours; `ThreeLoose.numExtra G`: the number `E` of right angles in no base;
`EndpointCaps.numWith G i`: the number of bases with exactly `i` centres;
`WeightedWinners.WLoss a b c Φ Θ r`: the event of a ray `a`, in a frame `a b c`: with its bases at the azimuths `Φ i`
it wins one of them, and it loses to a blocker at an azimuth `Θ k` with the factor `r k`;
`PatternRule.dir`: the uniform probability measure on directions; `Turns.L`, `Turns.Orth`: the matrix inequality of 040.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TurnsHarmonic

/-! ### 1. The matrix bound -/

/-- The sum of the fourth powers of the entries. -/
noncomputable def quart (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, R i j ^ 4

/-- `J = (35 ∑ (R i j)⁴ - 63)/8`, the sum of `P₄` over the entries of an orthogonal matrix. -/
noncomputable def JJ (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (35 * quart R - 63) / 8

/-- **(1)**: `V + J/25 ≤ 1/4` for all orthogonal matrices, `V = ∑ (1/3 - L)₊` with the coefficient `209/400`. -/
def JointBound : Prop :=
  ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Turns.Orth R →
    ∑ i, ∑ j, max 0 (1 / 3 - Turns.L (209 / 400) R i j) + JJ R / 25 ≤ 1 / 4

/-! ### 2. The local costs, in angles -/

/-- `jₛ`: the value of `J` for two bases with a common ray. -/
noncomputable def js (t : ℝ) : ℝ := (7 + 35 * t) / 8

/-- `j`: the share of one end of a contact. -/
noncomputable def jc (t : ℝ) : ℝ := (-77 + 210 * t + 35 * t ^ 2) / 64

/-- `F = cos² (2θ)`: 1 at a mate, 0 at 45 degrees. -/
noncomputable def F2 (θ : ℝ) : ℝ := Real.cos (2 * θ) ^ 2

/-- The gain of a turn between two blockers at the azimuths `θ`, `θ'`: `(1/3 - 2 cos²)₊`. -/
noncomputable def turn (θ θ' : ℝ) : ℝ := max 0 (1 / 3 - 2 * Real.cos (θ - θ') ^ 2)

/-- A set of pairs of different elements, no element in two of them. -/
def Pairing {κ : Type} (M : Finset (κ × κ)) : Prop :=
  (∀ p ∈ M, p.1 ≠ p.2) ∧ ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- The three factors of a centre: 1, 1.037, 1.055. -/
noncomputable def ratio : Fin 3 → ℝ := ![1, 1037 / 1000, 1055 / 1000]

/-- The surcharge of a centre for each of its private extra neighbours. -/
noncomputable def sur : Fin 3 → ℝ := ![0, 34100, 51400]

/-- A blocker of a private ray: private (`none`), or a centre with one of the factors.  Its factor: -/
noncomputable def bRatio : Option (Fin 3) → ℝ
  | none => 1
  | some i => ratio i

/-- the number of bases through it: -/
noncomputable def bMult : Option (Fin 3) → ℝ
  | none => 1
  | some _ => 2

/-- the surcharge paid by it: -/
noncomputable def bSur : Option (Fin 3) → ℝ
  | none => 0
  | some i => sur i

/-- **The cost `C(x)` of a private ray** is at most `cap`, for all positions.  `a` is the ray, `b`, `c` its mates,
`θ i` the azimuths of its `m` extra neighbours, of the kinds `k i`.  `10⁷ P + 15675 ∑ D + 1200 L - 30000 M`, the constant
`1200 j(0) (m + q)` left out; `M` is the gain of a pairing. -/
def PrivateBound {m : ℕ} (k : Fin m → Option (Fin 3)) (cap : ℝ) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ θ : Fin m → ℝ, ∃ M : Finset (Fin m × Fin m), Pairing M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => bRatio (k i))
      + 15675 * ∑ i, F2 (θ i) + 1200 * ∑ i, bMult (k i) * (jc (F2 (θ i)) - jc 0)
      - 30000 * ∑ p ∈ M, turn (θ p.1) (θ p.2) ≤ cap

/-- The azimuths of the blockers of a centre: the centre mate, if there is one, at 0. -/
def azi (z : ℕ) {m : ℕ} (θ : Fin m → ℝ) : Fin z ⊕ Fin m → ℝ := Sum.elim (fun _ => 0) θ

/-- The factors of the blockers of a centre with the factor `r`: 1 for centres, `1/r` for private rays. -/
noncomputable def rat (z : ℕ) {m : ℕ} (s : Fin m → Bool) (r : ℝ) : Fin z ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => 1) fun i => if s i then 1 else 1 / r

/-- **The cost `C(x)` of a centre** is at most `cap`, for all positions.  `a` is the ray; its bases have their mates at
the azimuths `0, 90°` and `α, α + 90°`.  `z = 1`: the mate at the azimuth 0 is a centre, and a blocker; `z = 0`: no centre
mate.  `θ i`: the azimuths of the `m` extra neighbours; `s i`: is it a centre?  A private one is compared with the
factor `1/r`. -/
def CentreBound (z : ℕ) {m : ℕ} (s : Fin m → Bool) (r cap : ℝ) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ (α : ℝ) (θ : Fin m → ℝ), ∃ M : Finset ((Fin z ⊕ Fin m) × (Fin z ⊕ Fin m)),
    Pairing M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c ![0, α] (azi z θ) (rat z s r))
      + 15675 * (z * F2 α + ∑ i, min (F2 (θ i)) (F2 (θ i - α)))
      + 1200 * (js (F2 α) + z * jc (F2 α)
          + ∑ i, (if s i then 2 else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α))))
      - 30000 * ∑ p ∈ M, turn (azi z θ p.1) (azi z θ p.2) ≤ cap

/-! ### 3. The two tables of section 4 -/

/-- The factor used at a centre with the numbers `z, m, q`. -/
def fac (z m q : ℕ) : Fin 3 :=
  if q = 0 ∧ (z = 0 ∧ 1 ≤ m ∧ m ≤ 3 ∨ z = 1 ∧ 1 ≤ m ∧ m ≤ 2) then 1
  else if z = 0 ∧ m = 2 ∧ q = 1 then 2 else 0

/-- The table for the centres, without surcharges. -/
def capC : ℕ → ℕ → ℕ → ℝ
  | 0, 0, 0 => 6300
  | 0, 1, 0 => 267500
  | 0, 1, 1 => 267500
  | 0, 2, 0 => 389000
  | 0, 2, 1 => 410000
  | 0, 2, 2 => 528525
  | 0, 3, 0 => 452500
  | 0, 3, 1 => 578000
  | 0, 4, 0 => 648000
  | 1, 0, 0 => 180124
  | 1, 1, 0 => 371000
  | 1, 1, 1 => 396000
  | 1, 2, 0 => 473000
  | 1, 2, 1 => 562500
  | 1, 3, 0 => 618000
  | _, _, _ => 0

/-- The table for the private rays: `A = 155524`, `B = 26240`; `0`, `A + 10`, `2A - 10000 + 20`, `2A + B + 11300`,
`2A + 2B + 2·11300 + 10000`, `2A + 3B + 3·11300 + 20000`. -/
def capP : ℕ → ℝ
  | 0 => 0
  | 1 => 155534
  | 2 => 301068
  | 3 => 348588
  | 4 => 396128
  | 5 => 443668
  | _ => 0

/-- The number of centres among the extra neighbours of a centre. -/
def cnt {m : ℕ} (s : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => s i = true).card

/-- The number of centres among the blockers of a private ray. -/
def cntP {m : ℕ} (k : Fin m → Option (Fin 3)) : ℕ := (Finset.univ.filter fun i => k i ≠ none).card

/-- **The table for the centres** (section 4), all rows with `z ≤ 1`, `q ≤ m`, `z + m + q ≤ 4`. -/
def CentreTable : Prop :=
  ∀ (z m : ℕ) (s : Fin m → Bool), z ≤ 1 → z + m + cnt s ≤ 4 →
    CentreBound z s (ratio (fac z m (cnt s))) (capC z m (cnt s))

/-- Which blockers a private ray can have.  Three extra neighbours: at most two are centres, with a factor above 1; if
two, both have 1.037.  Four: at most one centre, with the factor 1.037.  Five: no centre. -/
def Kinds {m : ℕ} (k : Fin m → Option (Fin 3)) : Prop :=
  m ≤ 5 ∧ (3 ≤ m → ∀ i, k i ≠ some 0) ∧
  (m = 3 → cntP k ≤ 2 ∧ (cntP k = 2 → ∀ i, k i ≠ some 2)) ∧
  (m = 4 → cntP k ≤ 1 ∧ ∀ i, k i ≠ some 2) ∧
  (m = 5 → ∀ i, k i = none)

/-- **The table for the private rays** (section 4), with the surcharges of its blockers added. -/
def PrivateTable : Prop :=
  ∀ (m : ℕ) (k : Fin m → Option (Fin 3)), Kinds k → PrivateBound k (capP m + ∑ i, bSur (k i))

/-- **The local estimates of section 4**: inequalities about at most five angles.  Proved in `Estimates.lean`. -/
structure LocalEstimates : Prop where
  centre : CentreTable
  priv : PrivateTable

/-! ### 4. The theorem -/

/-- **The assumptions of the theorem**: a Kochen-Specker system with exactly eleven bases, every ray in one of them or in
two, and every ray in two bases (a centre) with at most one centre among its mates.  `s` bases contain two centres. -/
structure Eleven {V : Type} [Fintype V] (x : V → E) (s : ℕ) : Prop where
  ks : IsKS x
  flat : EndPrices.Flat (orthGraph x)
  eleven : (EndPrices.bases (orthGraph x)).card = 11
  mate : ∀ v, EndPrices.IsShared (orthGraph x) v → EndPrices.zz (orthGraph x) v ≤ 1
  two : EndpointCaps.numWith (orthGraph x) 2 = s

/-- **The theorem of 040b.**  29 rays (four centres): at least 34, 34, 33 extra pairs if 0, 1, 2 bases contain two
centres.  30 rays (three centres): at least 34, 33 if 0, 1 bases do. -/
def ExtraPairs : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (s : ℕ), Eleven x s →
    (Fintype.card V = 29 → (s = 0 → 34 ≤ ThreeLoose.numExtra (orthGraph x)) ∧
      (s = 1 → 34 ≤ ThreeLoose.numExtra (orthGraph x)) ∧ (s = 2 → 33 ≤ ThreeLoose.numExtra (orthGraph x))) ∧
    (Fintype.card V = 30 → (s = 0 → 34 ≤ ThreeLoose.numExtra (orthGraph x)) ∧
      (s = 1 → 33 ≤ ThreeLoose.numExtra (orthGraph x)))

end TurnsHarmonic
