import IndividualDescents.Statement

/-!
# A trigger must allow the four blockers (101zl section 3): statements
-/

open scoped InnerProductSpace NNReal
open TriangleRules Exchange Cutting ThreeSquares

namespace OneTrigger
open IndividualDescents

variable {V : Type}

/-- **The oriented product** of `a` and `b` is positive: the inner product of the two representatives turned towards `v`. -/
def Pos (x : V → E) (v a b : V) : Prop := 0 < ⟪x v, x a⟫_ℝ * ⟪x v, x b⟫_ℝ * ⟪x a, x b⟫_ℝ

/-- **The two conditions on a blocker** `z` for the trigger `y`: the oriented product `y · z` is positive, and `z` is an anchor or is in a side
with a horizontal `k` and an anchor `y'` perpendicular to `k`, where `y · y'` and `z · y'` are positive. -/
def Allowed (x : V → E) (v : V) (T : Finset (Finset V)) (y z : V) : Prop :=
  Pos x v y z ∧ (z ∈ anchors x v T ∨ ∃ s ∈ sides x v T, z ∈ s ∧ ∃ k ∈ s, Flat x v k ∧ ∃ y' ∈ anchors x v T, ⟪x k, x y'⟫_ℝ = 0 ∧ Pos x v y y' ∧ Pos x v z y')

/-- The trigger `y` is **admissible** for the side `t`: `t` is strong even with these blockers only. -/
def Admissible (x : V → E) (v : V) (T : Finset (Finset V)) (t : Finset V) (y : V) : Prop := ∀ u ∈ t, ¬Flat x v u → ∀ h ∈ t, Flat x v h → ∀ up,
  ∃ z, z ≠ v ∧ ¬Flat x v z ∧ ⟪x u, x z⟫_ℝ = 0 ∧ TwoSidedRepairs.Side x v h up z ∧ Allowed x v T y z

open Classical in
/-- The largest height difference in the direction of `u` at an admissible trigger; zero if there is none. -/
noncomputable def dropA (x : V → E) (v : V) (T : Finset (Finset V)) (t : Finset V) (u : V) : ℝ :=
  (((triggers x v T t u).filter (Admissible x v T t)).sup fun y => (cosSq (x v) (x y) - cosSq (x v) (x u)).toNNReal : ℝ≥0)

open Classical in
/-- **`δ₊(S)`**. -/
noncomputable def deltaA (x : V → E) (v : V) (T : Finset (Finset V)) (t : Finset V) : ℝ := ∑ u ∈ t.filter fun u => ¬Flat x v u, dropA x v T t u

open Classical in
/-- **The charge** of one chosen side `S` is `(C(S) + H δ₊(S)) / 2`, for any table. -/
def OneBound : Prop := ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Family x v T →
  ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (e : ι → ℝ) (L B P H : ℝ), Flanks p w e L B P H → ∀ S ∈ descending x v T,
    (untouched x v T).card * L - ((untouched x v T).card - 1) * P ≤
      ∑ t ∈ descending x v T \ {S}, cost B P H x v T t + (cost B P H x v T S + H * deltaA x v T S) / 2

/-- **Inequality (2)**: six untouched triples and exactly two descending sides. -/
def TwoResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Family x v T → (untouched x v T).card = 6 →
  (descending x v T).card = 2 → ∀ t ∈ descending x v T, 0.00049 < deltaA x v T t

/-- **One trigger works for all four blockers.** -/
def TriggerResult : Prop := Table → ∀ {V : Type} (x : V → E) (v : V) (T : Finset (Finset V)), Family x v T → (untouched x v T).card = 6 →
  (descending x v T).card = 2 → ∀ t ∈ descending x v T, ∃ u ∈ t, ¬Flat x v u ∧ ∃ y ∈ triggers x v T t u, Admissible x v T t y

end OneTrigger
