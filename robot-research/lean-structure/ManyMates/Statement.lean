import MarkedComparisons.Statement

/-!
# Eleven bases with up to three centre mates: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 040d (`turn-count/040d-multiple-centre-mates.md`), by
another model.  It completes 042c (library `MarkedComparisons`) to all incidence types of eleven bases on 29 or 30 rays.
Proofs: `Harmonic.lean` (section 1, the exact correction), `Reserve.lean`, `Split.lean` (the correction split over single
rays), `Flat.lean`, `Costs.lean`, `Total.lean`, `Count.lean`, `Cases.lean` (section 3), `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`; `EndPrices.bases G`: the triangles of `G`;
`EndPrices.Flat G`: every ray in one base or two; `EndPrices.IsShared G v`: `v` in two bases (a *centre*);
`EndPrices.zz G v`, `mm G v`, `qq G v`: the numbers `z`, `m`, `q` of centre mates, of extra neighbours, of centres
among the extra neighbours; `ThreeLoose.numExtra G`: the number `E` of right angles in no base;
`EndpointCaps.numWith G i`: the number of bases with exactly `i` centres; `TurnsHarmonic.jc`, `js`, `F2`, `Pairing`, `cnt`;
`MarkedComparisons.pen`, `rew`, `Nbr`, `lratio`, `lres`, `lmult`, `lmove`, `cnum`, `cratio`, `capC`, `capP`: the local
costs of 042c; `WeightedWinners.WLoss a b c Φ Θ r`: the event of a ray `a`, in a frame `a b c`: with its bases at
the azimuths `Φ i` it wins one of them, and it loses to a blocker at an azimuth `Θ k` with the factor `r k`;
`PatternRule.dir`: the uniform probability measure on directions.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ManyMates

open TurnsHarmonic (jc js F2 Pairing cnt)
open MarkedComparisons (pen rew Nbr lratio lres lmult lmove cnum cratio)

/-! ### 1. The systems -/

/-- **The assumptions**: a Kochen-Specker system with exactly eleven bases (the bases of ALL its right angles), every ray in
one of them or in two.  Nothing is assumed about the centres. -/
structure Flat11 {V : Type} [Fintype V] (x : V → E) : Prop where
  ks : IsKS x
  flat : EndPrices.Flat (orthGraph x)
  eleven : (EndPrices.bases (orthGraph x)).card = 11

/-! ### 2. The local costs, in angles -/

/-- The blockers of a centre: `a` mates in its first base, `b` in its second, `m` extra neighbours. -/
abbrev Blk (a b m : ℕ) : Type := (Fin a ⊕ Fin b) ⊕ Fin m

/-- Their azimuths.  The mates in the first base are at `0, 90°`, those in the second at `α, α + 90°`. -/
noncomputable def azi (a b : ℕ) {m : ℕ} (α : ℝ) (θ : Fin m → ℝ) : Blk a b m → ℝ :=
  Sum.elim (Sum.elim (fun i => (i : ℝ) * (Real.pi / 2)) fun j => α + (j : ℝ) * (Real.pi / 2)) θ

/-- The factors of the blockers of a centre with the factor `r`: 1 for centres, `1/r` for private rays. -/
noncomputable def rat (a b : ℕ) {m : ℕ} (s : Fin m → Bool) (r : ℝ) : Blk a b m → ℝ :=
  Sum.elim (fun _ => 1) fun i => if s i then 1 else 1 / r

/-- No pair of mates of the same base: such a pair is at a right angle, and its turn is omitted. -/
def Apart {a b m : ℕ} (M : Finset (Blk a b m × Blk a b m)) : Prop :=
  ∀ p ∈ M, (∀ i j, p ≠ (.inl (.inl i), .inl (.inl j))) ∧ ∀ i j, p ≠ (.inl (.inr i), .inl (.inr j))

/-- What a centre may deduct for one extra neighbour, from the harmonic correction (2): `X₁`, `X₂` are `cos² 2β` for its two
bases; `c`: the neighbour is a centre; `sat`: the ray itself has `k = 4`. -/
noncomputable def ded (sat c : Bool) (X₁ X₂ : ℝ) : ℝ :=
  (if c then 1640 else 820) * (X₁ - X₂) ^ 2 + if sat = true ∧ c = false then max 0 (1312 * (X₁ + X₂) - 525) else 0

/-- **The cost `C*(x)` of a centre is at most `cap`**, for all positions.  `u` is the ray (first vector of the frame); its
bases have their mates at the azimuths `0, 90°` and `α, α + 90°`; `a` mates of the first base and `b` of the second are
centres, all of them blockers.  `θ i`: the azimuths of the `m` extra neighbours; `s i`: is it a centre?  A private one is
compared with the factor `1/r`. -/
def CentreBound (a b : ℕ) {m : ℕ} (s : Fin m → Bool) (r cap : ℝ) : Prop :=
  ∀ u v w : E, Polygon.Frame u v w → ∀ (α : ℝ) (θ : Fin m → ℝ), ∃ M : Finset (Blk a b m × Blk a b m),
    Pairing M ∧ Apart M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss u v w ![0, α] (azi a b α θ) (rat a b s r))
      + 18000 * (((a : ℝ) + b) * pen α + ∑ i, min (pen (θ i)) (pen (θ i - α)))
      + 3000 * (js (F2 α) + ((a : ℝ) + b) * jc (F2 α)
          + ∑ i, (if s i then 2 else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α))))
      - 18000 * ∑ p ∈ M, rew (azi a b α θ p.1) (azi a b α θ p.2)
      - ∑ i, ded (decide (a + b + m + cnt s = 4)) (s i) (F2 (θ i)) (F2 (θ i - α)) ≤ cap

/-- **The cost of a private ray is at most `cap`** after the transfers of 042c, for all positions: `MarkedComparisons.PrivateBound`
with the new term `2625 cos² 2β` for each extra neighbour that is a centre with `k = 4`. -/
def PrivateBound {m : ℕ} (k : Fin m → Nbr) (cap : ℝ) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ θ : Fin m → ℝ,
    ∃ S : Fin m → Bool, (∀ i, S i = true → k i = .priv ∧ 3 ≤ m + cnum k) ∧
    ∀ R : Fin m → Bool, (∀ i, R i = true → k i = .priv ∧ m + cnum k ≤ 4) →
    ∃ M : Finset (Fin m × Fin m), Pairing M ∧
      10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) (S i) (R i))
        + ∑ i, max 0 (18000 * pen (θ i) - lres (k i) (S i) (R i))
        + 3000 * ∑ i, lmult (k i) * jc (F2 (θ i))
        - ∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - lres (k p.1) (S p.1) (R p.1) - lres (k p.2) (S p.2) (R p.2))
        + ∑ i, lmove m (k i) (S i) (R i)
        + ∑ i, (if k i = .high then 2625 * F2 (θ i) else 0) ≤ cap

/-! ### 3. The tables of section 2 -/

/-- The bounds for `C*` at a centre with `a ≥ b` centre mates in its two bases and the numbers `m, q`: the table of
section 2, and for the other rows with at most one centre mate the table of 042c.  Ten entries are up to 10500 larger than in
the text, where the counting has room for it; the text's entries give the same theorem. -/
noncomputable def capC : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, 0, 3, 0 => 413600
  | 1, 0, 2, 0 => 445200
  | 1, 0, 3, 0 => 607160
  | 1, 1, 0, 0 => 307000
  | 1, 1, 1, 0 => 485000
  | 1, 1, 1, 1 => 540000
  | 1, 1, 2, 0 => 596900
  | 2, 0, 0, 0 => 307000
  | 2, 0, 1, 0 => 425350
  | 2, 0, 1, 1 => 474000
  | 2, 0, 2, 0 => 608180
  | 2, 1, 0, 0 => 459000
  | 2, 1, 1, 0 => 604000
  | a, 0, m, q => MarkedComparisons.capC a m q
  | _, _, _, _ => 0

/-- **The table for the centres**: all rows of the types 00, 10, 11, 20, 21 with `k ≤ 4`. -/
def CentreTable : Prop :=
  ∀ (a b m : ℕ) (s : Fin m → Bool), b ≤ 1 → b ≤ a → a ≤ 2 → a + b + m + cnt s ≤ 4 →
    CentreBound a b s (cratio (a + b + m + cnt s)) (capC a b m (cnt s))

/-- **The table for the private rays**: that of 042c, `m + q ≤ 5`, a centre with `k = 4` only if `m + q ≤ 3`. -/
def PrivateTable : Prop :=
  ∀ (m : ℕ) (k : Fin m → Nbr), m + cnum k ≤ 5 → (∀ i, k i = .high → m + cnum k ≤ 3) →
    PrivateBound k (MarkedComparisons.capP m (cnum k))

/-- **The local bounds of section 2**: inequalities about at most five angles. -/
structure LocalBounds : Prop where
  centre : CentreTable
  priv : PrivateTable

/-! ### 4. The theorem -/

/-- **The theorem of 040d.**  The incidence types are given by the numbers `n₃`, `n₂` of bases with three and with two
centres: for four centres (29 rays) `(1, 1)` is a triangle with a leaf, `(1, 0)` a triangle and an isolated centre, `(0, 3)` a
path on four centres, `(0, 2)` with a centre that has two centre mates a path on three centres and an isolated one; for
three centres (30 rays) `(1, 0)` is a triangle, `(0, 2)` a path. -/
def ExtraPairs : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Flat11 x →
    (Fintype.card V = 29 →
      (EndpointCaps.numWith (orthGraph x) 3 = 1 → EndpointCaps.numWith (orthGraph x) 2 = 1 →
        31 ≤ ThreeLoose.numExtra (orthGraph x)) ∧
      (EndpointCaps.numWith (orthGraph x) 3 = 1 → EndpointCaps.numWith (orthGraph x) 2 = 0 →
        34 ≤ ThreeLoose.numExtra (orthGraph x)) ∧
      (EndpointCaps.numWith (orthGraph x) 3 = 0 → EndpointCaps.numWith (orthGraph x) 2 = 3 →
        33 ≤ ThreeLoose.numExtra (orthGraph x)) ∧
      (EndpointCaps.numWith (orthGraph x) 3 = 0 → EndpointCaps.numWith (orthGraph x) 2 = 2 →
        (∃ v, EndPrices.IsShared (orthGraph x) v ∧ EndPrices.zz (orthGraph x) v = 2) →
        34 ≤ ThreeLoose.numExtra (orthGraph x))) ∧
    (Fintype.card V = 30 →
      (EndpointCaps.numWith (orthGraph x) 3 = 1 → 32 ≤ ThreeLoose.numExtra (orthGraph x)) ∧
      (EndpointCaps.numWith (orthGraph x) 3 = 0 → EndpointCaps.numWith (orthGraph x) 2 = 2 →
        34 ≤ ThreeLoose.numExtra (orthGraph x)))

/-- **The list of types is complete**: outside the six types above every centre has at most one centre mate, which is the
assumption of 042c. -/
def Complete : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Flat11 x →
    (Fintype.card V = 29 →
      (EndpointCaps.numWith (orthGraph x) 3 = 1 ∧ EndpointCaps.numWith (orthGraph x) 2 ≤ 1) ∨
      (EndpointCaps.numWith (orthGraph x) 3 = 0 ∧ EndpointCaps.numWith (orthGraph x) 2 = 3) ∨
      (EndpointCaps.numWith (orthGraph x) 3 = 0 ∧ EndpointCaps.numWith (orthGraph x) 2 = 2 ∧
        ∃ v, EndPrices.IsShared (orthGraph x) v ∧ EndPrices.zz (orthGraph x) v = 2) ∨
      ∃ s ≤ 2, TurnsHarmonic.Eleven x s) ∧
    (Fintype.card V = 30 →
      (EndpointCaps.numWith (orthGraph x) 3 = 1 ∧ EndpointCaps.numWith (orthGraph x) 2 = 0) ∨
      (EndpointCaps.numWith (orthGraph x) 3 = 0 ∧ EndpointCaps.numWith (orthGraph x) 2 = 2) ∨
      ∃ s ≤ 1, TurnsHarmonic.Eleven x s)

/-- **The corollary**: a flat system with eleven bases has at least 31 extra pairs and 64 right angles on 29 rays, at
least 32 extra pairs and 65 right angles on 30 rays. -/
def Total : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Flat11 x →
    (Fintype.card V = 29 → 31 ≤ ThreeLoose.numExtra (orthGraph x) ∧ 64 ≤ (orthGraph x).edgeFinset.card) ∧
    (Fintype.card V = 30 → 32 ≤ ThreeLoose.numExtra (orthGraph x) ∧ 65 ≤ (orthGraph x).edgeFinset.card)

end ManyMates
