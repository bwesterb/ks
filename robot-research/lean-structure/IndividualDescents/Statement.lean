import TwoSidedRepairs.Repair
import TwoSidedRepairs.Thin

/-!
# Counting the individual sides that descend (math-model zero-arcs/101zl, sections 1 and 2)

`x : V → E` is a family of rays of ℝ³ (`V` may be infinite), `v` one of them, the direction X of the text, and `T` the finite list of
required orthogonal triples.  A direction outside the family is covered by adjoining it, see `External.lean`.

* `NoZero x v T`: no set of rays (the ones) without `v` contains no right angle and meets every triple of `T`;
* `Flat x v h`: `h` is **horizontal**, at a right angle to `v`; `NoPerp`: no two horizontals are perpendicular;
* `NineRequired.Touched x v t`: `t` contains a horizontal; the members of `T` are then sides, the others are untouched;
* `cosSq (x v) (x z)`: the height of `z`, the squared cosine of the angle with `v`.
-/

open scoped InnerProductSpace NNReal
open Classical TriangleRules Exchange Cutting ThreeSquares NineRequired

namespace IndividualDescents

variable {V : Type}

/-- **`v` cannot receive zero** with the triples `T` and all right angles. -/
def NoZero (x : V → E) (v : V) (T : Finset (Finset V)) : Prop :=
  ¬∃ S : Set V, v ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ S

/-- `h` is horizontal. -/
def Flat (x : V → E) (v h : V) : Prop := ⟪x v, x h⟫_ℝ = 0

/-- No two horizontals are perpendicular. -/
def NoPerp (x : V → E) (v : V) : Prop := ∀ h k, Flat x v h → Flat x v k → ⟪x h, x k⟫_ℝ ≠ 0

noncomputable def untouched (x : V → E) (v : V) (T : Finset (Finset V)) : Finset (Finset V) := T.filter fun t => ¬Touched x v t
noncomputable def sides (x : V → E) (v : V) (T : Finset (Finset V)) : Finset (Finset V) := T.filter fun t => Touched x v t

/-- The anchors: the rays of the untouched triples. -/
noncomputable def anchors (x : V → E) (v : V) (T : Finset (Finset V)) : Finset V := (untouched x v T).biUnion id

/-- **The same directed projection** onto the plane at a right angle to `v`: the inner product of the two projections, both rays turned towards
`v`, is positive.  (It is used for two rays at a right angle to one horizontal only; their projections lie on one line.) -/
def Aligned (x : V → E) (v a b : V) : Prop :=
  0 < ⟪x v, x a⟫_ℝ * ⟪x v, x b⟫_ℝ * (⟪x v, x v⟫_ℝ * ⟪x a, x b⟫_ℝ - ⟪x v, x a⟫_ℝ * ⟪x v, x b⟫_ℝ)

/-- **The triggers** of the side `t` in the direction of its option `u`: anchors perpendicular to the horizontal of `t`, with the same directed
projection as `u` and strictly greater height. -/
noncomputable def triggers (x : V → E) (v : V) (T : Finset (Finset V)) (t : Finset V) (u : V) : Finset V :=
  (anchors x v T).filter fun y => (∀ h ∈ t, Flat x v h → ⟪x h, x y⟫_ℝ = 0) ∧ Aligned x v u y ∧ cosSq (x v) (x u) < cosSq (x v) (x y)

/-- The largest height difference in the direction of `u`; zero if there is no trigger. -/
noncomputable def drop (x : V → E) (v : V) (T : Finset (Finset V)) (t : Finset V) (u : V) : ℝ :=
  ((triggers x v T t u).sup fun y => (cosSq (x v) (x y) - cosSq (x v) (x u)).toNNReal : ℝ≥0)

/-- **`δ(S)`**, the sum over the two options. -/
noncomputable def delta (x : V → E) (v : V) (T : Finset (Finset V)) (t : Finset V) : ℝ := ∑ u ∈ t.filter fun u => ¬Flat x v u, drop x v T t u

/-- The side `t` is **descending**. -/
def Descends (x : V → E) (v : V) (T : Finset (Finset V)) (t : Finset V) : Prop := ∃ u ∈ t, ¬Flat x v u ∧ (triggers x v T t u).Nonempty

/-- The descending sides. -/
noncomputable def descending (x : V → E) (v : V) (T : Finset (Finset V)) : Finset (Finset V) := (sides x v T).filter (Descends x v T)

/-- The side `t` is **strong**: at each option `u` there are active blockers on both sides of the plane of `v` and the options (the sign of
`h · z` for the representative `z` turned towards `v`). -/
def Strong (x : V → E) (v : V) (t : Finset V) : Prop := ∀ u ∈ t, ¬Flat x v u → ∀ h ∈ t, Flat x v h → ∀ up,
  ∃ z, z ≠ v ∧ ¬Flat x v z ∧ ⟪x u, x z⟫_ℝ = 0 ∧ TwoSidedRepairs.Side x v h up z

/-- **The table**, literally what `check_flanks.py` verifies for `flanks.txt` (functions linear between the knots `k / 108`, constant outside
`[0, 1]`): positive weights `p`, nondecreasing widths `w` between 0 and `p`, zero up to the threshold `e < 1/2` and positive above it, no
overlap of the arcs of a right angle; the minima `L` and `B` of the sum `U` of the widths over three and two heights with sum one, the total
weight `P` and the greatest slope `H` of `U`. -/
structure Flanks {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (e : ι → ℝ) (L B P H : ℝ) : Prop where
  p_pos : ∀ i, 0 < p i
  w_nonneg : ∀ i c, 0 ≤ w i c
  w_le : ∀ i c, w i c ≤ p i
  mono : ∀ i, Monotone (w i)
  e_nonneg : ∀ i, 0 ≤ e i
  e_half : ∀ i, e i < 1 / 2
  zero : ∀ i c, 0 < c → c ≤ e i → w i c = 0
  pos : ∀ i c, e i < c → 0 < w i c
  apart : ∀ i c d, 0 < c → 0 < d → c + d ≤ 1 → 0 < w i c → 0 < w i d → w i c + w i d ≤ p i * D c d
  triple : ∀ c d f, 0 < c → 0 < d → 0 < f → c + d + f = 1 → L ≤ U w c + U w d + U w f
  pair : ∀ c d, 0 < c → 0 < d → c + d = 1 → B ≤ U w c + U w d
  total : ∑ i, p i = P
  slope : ∀ c d, 0 ≤ c → c ≤ d → d ≤ 1 → U w d - U w c ≤ H * (d - c)

/-- The common hypotheses on the family. -/
structure Family (x : V → E) (v : V) (T : Finset (Finset V)) : Prop where
  rays : IsRays x
  bases : ∀ t ∈ T, IsBase x t
  noPerp : NoPerp x v
  noZero : NoZero x v T

/-- What one side can cost: `C(S)` of the text. -/
noncomputable def cost (B P H : ℝ) (x : V → E) (v : V) (T : Finset (Finset V)) (t : Finset V) : ℝ := min (P - B) (H * delta x v T t)

/-- **Inequality (1)**, for any table. -/
def SumBound : Prop := ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Family x v T →
  ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (e : ι → ℝ) (L B P H : ℝ), Flanks p w e L B P H →
    (untouched x v T).card * L - ((untouched x v T).card - 1) * P ≤ ∑ t ∈ descending x v T, cost B P H x v T t

/-- **Section 2**: up to three descending sides that are not strong cost half as much. -/
def RepairBound : Prop := ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Family x v T →
  ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (e : ι → ℝ) (L B P H : ℝ), Flanks p w e L B P H →
    ∀ M ⊆ descending x v T, M.card ≤ 3 → (∀ t ∈ M, ¬Strong x v t) →
      (untouched x v T).card * L - ((untouched x v T).card - 1) * P ≤ ∑ t ∈ descending x v T \ M, cost B P H x v T t + M.card * ((P - B) / 2)

/-- The numbers of `flanks.txt`. -/
def Table : Prop := ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (w : ι → ℝ → ℝ) (e : ι → ℝ),
  Flanks p w e 86784169238787 86210633706120 100000000000012 85066184569716

/-- **The result at six untouched triples.** -/
def SixResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Family x v T → (untouched x v T).card = 6 →
  2 ≤ (descending x v T).card ∧
  ((descending x v T).card = 2 → ∀ t ∈ descending x v T, Strong x v t ∧ 0.08129 < delta x v T t) ∧
  ((descending x v T).card = 3 → ∃ t ∈ descending x v T, Strong x v t)

/-- **The result at seven untouched triples.** -/
def SevenResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Family x v T → (untouched x v T).card = 7 →
  1 ≤ (descending x v T).card ∧ ((descending x v T).card = 1 → ∀ t ∈ descending x v T, Strong x v t)

/-- **All height drops together** at six untouched triples. -/
def TotalResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Family x v T → (untouched x v T).card = 6 →
  0.24339 < ∑ t ∈ descending x v T, delta x v T t

/-- **The example of the introduction**: just two descending sides, with the same horizontal `h`; the only anchors perpendicular to `h` are an
option `a` of the first side and an option `b` of the second. -/
def ExampleResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Family x v T → (untouched x v T).card = 6 →
  ∀ (s t : Finset V) (h a b : V), descending x v T = {s, t} → s ≠ t → h ∈ s → h ∈ t → Flat x v h → a ∈ s → ¬Flat x v a → b ∈ t → ¬Flat x v b →
    (∀ y ∈ anchors x v T, ⟪x h, x y⟫_ℝ = 0 → y = a ∨ y = b) → ¬Aligned x v a b ∧ 1.12169 < cosSq (x v) (x a) + cosSq (x v) (x b)

/-- **The corollary for options of degree three**: every descending side has an active option with at most three perpendicular rays in the
family.  (The text also asks that the option is in no other triple; this is not needed.) -/
def DegreeResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Family x v T → (untouched x v T).card = 6 →
  (∀ t ∈ descending x v T, ∃ u ∈ t, ¬Flat x v u ∧ {z | ⟪x u, x z⟫_ℝ = 0}.encard ≤ 3) → 4 ≤ (descending x v T).card

end IndividualDescents
