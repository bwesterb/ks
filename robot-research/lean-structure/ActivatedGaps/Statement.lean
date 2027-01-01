import IndividualDescents.Main

/-!
# At least three sides descend with six untouched triples (math-model zero-arcs/101zm)

From `IndividualDescents` (M566): `NoZero x v T` (`v` cannot receive zero with the triples `T` and all right angles), `Flat x v h` (`h` is
horizontal: at a right angle to `v`), `untouched x v T` (the triples of `T` without a horizontal), `anchors` (their rays), `Aligned x v a b`
(the same directed projection), `triggers`, `drop`, `delta` (the largest height differences to a higher anchor), `Descends`, `Strong`, `Flanks`
(the properties of a table of widths), `cosSq (x v) (x a)` (the height of `a`).  Here perpendicular horizontals and triples through `v` are
allowed.
-/

open scoped InnerProductSpace NNReal
open Classical TriangleRules Exchange Cutting ThreeSquares NineRequired IndividualDescents

namespace ActivatedGaps

variable {V : Type}

/-- The family: different rays, a finite list of orthogonal triples, and `v` cannot receive zero. -/
structure Fam (x : V → E) (v : V) (T : Finset (Finset V)) : Prop where
  rays : IsRays x
  bases : ∀ t ∈ T, IsBase x t
  noZero : NoZero x v T

/-- The triples through `v`. -/
noncomputable def wings (v : V) (T : Finset (Finset V)) : Finset (Finset V) := T.filter fun t => v ∈ t

/-- **The sides**: the other triples with a horizontal. -/
noncomputable def sds (x : V → E) (v : V) (T : Finset (Finset V)) : Finset (Finset V) := T.filter fun t => Touched x v t ∧ v ∉ t

/-- `k` has a side. -/
def HasSide (x : V → E) (v : V) (T : Finset (Finset V)) (k : V) : Prop := ∃ s ∈ sds x v T, k ∈ s

/-- The horizontal of `t` is perpendicular to another horizontal with a side. -/
def Crowded (x : V → E) (v : V) (T : Finset (Finset V)) (t : Finset V) : Prop :=
  ∃ h ∈ t, Flat x v h ∧ ∃ k, Flat x v k ∧ ⟪x h, x k⟫_ℝ = 0 ∧ HasSide x v T k

/-- **The counted sides.** -/
noncomputable def counted (x : V → E) (v : V) (T : Finset (Finset V)) : Finset (Finset V) :=
  (sds x v T).filter fun t => Descends x v T t ∨ Crowded x v T t

/-- `s`: the strong ones among them. -/
noncomputable def strongs (x : V → E) (v : V) (T : Finset (Finset V)) : Finset (Finset V) := (counted x v T).filter (Strong x v)

/-- **The table**, literally what `check_activated.py` verifies for `activated.txt`: the properties of `Flanks`, half-widths `w(1)/p ≥ 1/4`, and
`R`, the sum of the positive parts of `p - 2 w(1)`. -/
structure Rows {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (e : ι → ℝ) (L B P H R : ℝ) : Prop extends Flanks p w e L B P H where
  quarter : ∀ i, p i ≤ 4 * w i 1
  rest : ∑ i, max 0 (p i - 2 * w i 1) = R

/-- What one side can cost: `C = P - B - R`, or by its height drops if it is not crowded. -/
noncomputable def charge (C H : ℝ) (x : V → E) (v : V) (T : Finset (Finset V)) (t : Finset V) : ℝ :=
  if Crowded x v T t then C else min C (H * delta x v T t)

/-- The largest height of an anchor at a right angle to `h` (zero if there is none). -/
noncomputable def top (x : V → E) (v : V) (T : Finset (Finset V)) (h : V) : ℝ :=
  (((anchors x v T).filter fun y => ⟪x h, x y⟫_ℝ = 0).sup fun y => (cosSq (x v) (x y)).toNNReal : ℝ≥0)

/-- **`J(h, k)`** of section 4, for the triple `t = {v, h, k}`: zero if one of `h`, `k` has no anchor. -/
noncomputable def joint {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (x : V → E) (v : V) (T : Finset (Finset V)) (t : Finset V) : ℝ :=
  if ∀ h ∈ t, Flat x v h → ∃ y ∈ anchors x v T, ⟪x h, x y⟫_ℝ = 0 then
    ∑ i, max 0 (∑ h ∈ t.filter (Flat x v), min (p i) (2 * w i (top x v T h)) - p i) else 0

/-- **Inequality (3)**, with the terms of section 4 and, for sides that are not repaired, the costs by height drops; for any table. -/
def MainBound : Prop := ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Fam x v T →
  ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (e : ι → ℝ) (L B P H R : ℝ), Rows p w e L B P H R →
    ∀ M ⊆ counted x v T, M.card ≤ 5 → (∀ t ∈ M, ¬Strong x v t) →
      (untouched x v T).card * L - ((untouched x v T).card - 1) * P ≤
        ∑ t ∈ counted x v T \ M, charge (P - B - R) H x v T t + M.card * ((P - B - R) / 2) + ∑ t ∈ wings v T, joint p w x v T t

/-- **Inequality (3) as in the text**: `m L - (m-1) P ≤ (d - j/2) C`, plus the terms of section 4. -/
def CountBound : Prop := ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Fam x v T →
  ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (e : ι → ℝ) (L B P H R : ℝ), Rows p w e L B P H R →
    ∀ j : ℕ, j ≤ 5 → j + (strongs x v T).card ≤ (counted x v T).card →
      (untouched x v T).card * L - ((untouched x v T).card - 1) * P ≤
        ((counted x v T).card - (j : ℝ) / 2) * (P - B - R) + ∑ t ∈ wings v T, joint p w x v T t

/-! ### Label drops (without perpendicular horizontals) -/

/-- The options at the horizontal `h`, each with its side. -/
noncomputable def options (x : V → E) (v : V) (T : Finset (Finset V)) (h : V) : Finset (Finset V × V) :=
  ((sds x v T).filter fun t => h ∈ t).biUnion fun t => (t.filter fun u => ¬Flat x v u).image fun u => (t, u)

/-- **`Δ(h)`** of 101zh: the largest height drops in the two directions, added (the largest sum over two options at `h` that are not aligned). -/
noncomputable def label (x : V → E) (v : V) (T : Finset (Finset V)) (h : V) : ℝ :=
  (((options x v T h ×ˢ options x v T h).filter fun q => ¬Aligned x v q.1.2 q.2.2).sup fun q =>
    (drop x v T q.1.1 q.1.2 + drop x v T q.2.1 q.2.2).toNNReal : ℝ≥0)

/-- The horizontals with a side. -/
noncomputable def labels (x : V → E) (v : V) (T : Finset (Finset V)) : Finset V := (T.biUnion id).filter fun h => Flat x v h ∧ HasSide x v T h

/-- Paying by label: no two horizontals perpendicular. -/
def LabelBound : Prop := ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Fam x v T → NoPerp x v →
  ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (e : ι → ℝ) (L B P H R : ℝ), Rows p w e L B P H R →
    (untouched x v T).card * L - ((untouched x v T).card - 1) * P ≤ ∑ h ∈ labels x v T, H * label x v T h

/-! ### The numbers -/

/-- The numbers of `activated.txt`. -/
def Table : Prop := ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (w : ι → ℝ → ℝ) (e : ι → ℝ),
  Rows p w e 86472835657861 80448382994211 100000000000012 74848515362352 12049375768083

/-- **Inequality (1)**: six untouched triples and no triple through `v`. -/
def SixResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Fam x v T → wings v T = ∅ →
  (untouched x v T).card = 6 → 6 ≤ (counted x v T).card + (strongs x v T).card

/-- Hence at least three sides count; at three all are strong, at four two, at five one. -/
def SixCases : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Fam x v T → wings v T = ∅ →
  (untouched x v T).card = 6 → 3 ≤ (counted x v T).card ∧
    ((counted x v T).card = 3 → ∀ t ∈ counted x v T, Strong x v t) ∧
    ((counted x v T).card = 4 → 2 ≤ (strongs x v T).card) ∧ ((counted x v T).card = 5 → 1 ≤ (strongs x v T).card)

/-- **Options of degree three**: if every counted side has an option with at most three perpendicular rays, six sides count. -/
def DegreeResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Fam x v T → wings v T = ∅ →
  (untouched x v T).card = 6 → (∀ t ∈ counted x v T, ∃ u ∈ t, ¬Flat x v u ∧ {z | ⟪x u, x z⟫_ℝ = 0}.encard ≤ 3) → 6 ≤ (counted x v T).card

/-- **Five untouched triples**: at least five sides count; at five, four are strong. -/
def FiveResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Fam x v T → wings v T = ∅ →
  (untouched x v T).card = 5 → 5 ≤ (counted x v T).card ∧ ((counted x v T).card = 5 → 4 ≤ (strongs x v T).card)

/-- **Seven untouched triples.** -/
def SevenResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Fam x v T → wings v T = ∅ →
  (untouched x v T).card = 7 → 2 ≤ (counted x v T).card + (strongs x v T).card

/-- **No two horizontals perpendicular**, six untouched triples: three sides descend, the label drops exceed 0.2516 in all, and at exactly three
descending sides each has a drop above 0.0512. -/
def PlainResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Fam x v T → NoPerp x v →
  (untouched x v T).card = 6 → 3 ≤ (descending x v T).card ∧ 0.2516 < ∑ h ∈ labels x v T, label x v T h ∧
    ((descending x v T).card = 3 → ∀ t ∈ descending x v T, 0.0512 < delta x v T t)

end ActivatedGaps
