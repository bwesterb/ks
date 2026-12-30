import BowTies.Main

/-!
# A rigid configuration on three bow-ties: definitions and statements

Text: `three-bowties/042b-rigid-corner.md`.  Definitions and statements only.
Theorems: `Main.lean`.  Controls: `Examples.lean`.

From the library `BowTies`: `E` is ℝ³; `IsRays x`: the vectors `x v` stand for different rays;
`Orth x v w`: right angle; `IsBowTie x W`: `W 0` is the centre, `W 1, W 2` and `W 3, W 4` are the
two pairs of wings; `Apart P Q`: no ray in common.  The set `V` of all rays may be infinite.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace RigidCorner

variable {V : Type}

/-- An extra pair: a right angle that lies in no orthogonal triple of the rays `x`. -/
def Extra (x : V → E) (v w : V) : Prop := Orth x v w ∧ ¬∃ u, Orth x u v ∧ Orth x u w

/-- The extra pairs between two bow-ties, as pairs of places. -/
noncomputable def extraPairs (x : V → E) (P Q : Fin 5 → V) : Finset (Fin 5 × Fin 5) :=
  {ij | Extra x (P ij.1) (Q ij.2)}

/-- The other wing of the same base (the centre is its own mate). -/
def mate : Fin 5 → Fin 5 := ![0, 2, 1, 4, 3]

/-- A renumbering of a bow-tie: it fixes the centre and respects the two pairs of wings. -/
def Renumbers (ρ : Equiv.Perm (Fin 5)) : Prop := ρ 0 = 0 ∧ ∀ i, ρ (mate i) = mate (ρ i)

/-- An arrow `Y → X`: an extra pair between the centre of `Y` and a wing of `X`. -/
def Arrow (x : V → E) (Y X : Fin 5 → V) : Prop := ∃ i, i ≠ 0 ∧ Extra x (Y 0) (X i)

/-- The assumptions of the text: three disjoint bow-ties; arrows `Y → X` and `Z → X` that land in
different bases of `X`; three extra pairs between `X` and `Y`, and between `X` and `Z`. -/
structure Corner (x : V → E) (X Y Z : Fin 5 → V) : Prop where
  rays : IsRays x
  bowtieX : IsBowTie x X
  bowtieY : IsBowTie x Y
  bowtieZ : IsBowTie x Z
  apartXY : Apart X Y
  apartXZ : Apart X Z
  apartYZ : Apart Y Z
  arrows : ∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ j ≠ i ∧ j ≠ mate i ∧ Extra x (Y 0) (X i) ∧ Extra x (Z 0) (X j)
  threeXY : (extraPairs x X Y).card = 3
  threeXZ : (extraPairs x X Z).card = 3

/-- The fifteen vectors of the text: rows `x a b c d`, `y U U' V V'`, `z P P' Q Q'`. -/
noncomputable def ray (h g t s : ℝ) : Fin 3 → Fin 5 → E :=
  ![![!₂[0, 0, 1], !₂[1, 0, 0], !₂[0, 1, 0], !₂[h, g, 0], !₂[-g, h, 0]],
    ![!₂[0, 1, t], !₂[g * t, -(h * t), h], !₂[h * (1 + t ^ 2), g * t ^ 2, -(g * t)],
      !₂[h * t, g * t, -g], !₂[-(g * (1 + t ^ 2)), h * t ^ 2, -(h * t)]],
    ![!₂[-g, h, s], !₂[0, -s, h], !₂[h ^ 2 + s ^ 2, g * h, g * s],
      !₂[s, 0, g], !₂[h * g, s ^ 2 + g ^ 2, -(h * s)]]]

/-- After an isometry `φ` of ℝ³ the rays of `X`, `Y`, `Z`, in this order, are the rays `ray h g t s`
(vectors up to nonzero factors). -/
def Shows (x : V → E) (X Y Z : Fin 5 → V) (h g t s : ℝ) : Prop :=
  ∃ φ : E ≃ₗᵢ[ℝ] E, ∀ k i, ∃ r : ℝ, r ≠ 0 ∧ φ (x (![X, Y, Z] k i)) = r • ray h g t s k i

/-- The three one-parameter forms (the parameter is `h`, `g ^ 2 = 1 - h ^ 2`, `r = t * s`) and the
extra pairs between `Y` and `Z` in each: `BC`, `BG` (and its mirror image `CG`), `AG`.
`BC` with `BG` is the case of three pairs. -/
def IsForm (h g t s : ℝ) (S : Finset (Fin 5 × Fin 5)) : Prop :=
  (S = {(2, 3), (3, 2)} ∧ t = s ∧ h * (1 + t ^ 2) = g ^ 2) ∨
  (S = {(2, 3), (4, 4)} ∧ (t * s) ^ 2 + h * (t * s) = g ^ 2 ∧ t ^ 2 = h / (t * s) ∧
    s ^ 2 = (t * s) ^ 3 / h) ∨
  (S = {(3, 2), (4, 4)} ∧ (t * s) ^ 2 + h * (t * s) = g ^ 2 ∧ s ^ 2 = h / (t * s) ∧
    t ^ 2 = (t * s) ^ 3 / h) ∨
  (S = {(2, 2), (4, 4)} ∧ (t * s) ^ 2 + h * (t * s) = g ^ 2 ∧
    t ^ 2 + s ^ 2 = (t * s) ^ 3 / h - h ^ 2) ∨
  (S = {(2, 3), (3, 2), (4, 4)} ∧ t = s ∧ h = (t * s) ^ 2 ∧ (t * s) ^ 3 + t * s = 1)

/-- First statement: an arrow between `Y` and `Z` excludes every right angle between wings. -/
def ArrowExcludes : Prop := ∀ {V : Type} (x : V → E) (X Y Z : Fin 5 → V), Corner x X Y Z →
  Arrow x Y Z ∨ Arrow x Z Y → ∀ i j, i ≠ 0 → j ≠ 0 → ¬Orth x (Y i) (Z j)

/-- Second statement: with at least two extra pairs between `Y` and `Z`, all of them are between
wings, and the fifteen rays have one of the forms above, up to isometry and renumbering. -/
def TwoForms : Prop := ∀ {V : Type} (x : V → E) (X Y Z : Fin 5 → V), Corner x X Y Z →
  2 ≤ (extraPairs x Y Z).card →
  (∀ i j, Extra x (Y i) (Z j) → i ≠ 0 ∧ j ≠ 0) ∧
  ∃ ρ σ τ : Equiv.Perm (Fin 5), Renumbers ρ ∧ Renumbers σ ∧ Renumbers τ ∧
  ∃ h g t s : ℝ, 0 < h ∧ 0 < g ∧ h ^ 2 + g ^ 2 = 1 ∧ 0 < t ∧ 0 < s ∧
    Shows x (X ∘ ρ) (Y ∘ σ) (Z ∘ τ) h g t s ∧ IsForm h g t s (extraPairs x (Y ∘ σ) (Z ∘ τ))

/-- `r` is the positive number with `r ^ 3 + r = 1`. -/
def IsRoot (r : ℝ) : Prop := 0 < r ∧ r ^ 3 + r = 1

/-- The one rigid position. -/
noncomputable def rigid (r : ℝ) : Fin 3 → Fin 5 → E := ray (r ^ 2) √(1 - r ^ 4) √r √r

/-- Third statement: with three extra pairs between `Y` and `Z` the fifteen rays are `rigid r`,
up to isometry and renumbering, and the angle of the two targets in `X` has `|cos| = r ^ 2`. -/
def ThreeRigid : Prop := ∀ {V : Type} (x : V → E) (X Y Z : Fin 5 → V), Corner x X Y Z →
  3 ≤ (extraPairs x Y Z).card →
  ∃ r : ℝ, IsRoot r ∧ (extraPairs x Y Z).card = 3 ∧
    (∀ i j, i ≠ 0 → j ≠ 0 → Extra x (Y 0) (X i) → Extra x (Z 0) (X j) →
      |⟪x (X i), x (X j)⟫_ℝ| = r ^ 2 * (‖x (X i)‖ * ‖x (X j)‖)) ∧
    ∃ ρ σ τ : Equiv.Perm (Fin 5), Renumbers ρ ∧ Renumbers σ ∧ Renumbers τ ∧
    ∃ φ : E ≃ₗᵢ[ℝ] E, ∀ k i, ∃ c : ℝ, c ≠ 0 ∧
      φ (x (![X ∘ ρ, Y ∘ σ, Z ∘ τ] k i)) = c • rigid r k i

/-- The same without coordinates: any two such configurations are related by an isometry and a
renumbering. -/
def ThreeUnique : Prop := ∀ {V V' : Type} (x : V → E) (X Y Z : Fin 5 → V)
  (x' : V' → E) (X' Y' Z' : Fin 5 → V'), Corner x X Y Z → Corner x' X' Y' Z' →
  3 ≤ (extraPairs x Y Z).card → 3 ≤ (extraPairs x' Y' Z').card →
  ∃ ρ σ τ : Equiv.Perm (Fin 5), Renumbers ρ ∧ Renumbers σ ∧ Renumbers τ ∧
  ∃ φ : E ≃ₗᵢ[ℝ] E, ∀ k i, ∃ c : ℝ, c ≠ 0 ∧
    φ (x (![X ∘ ρ, Y ∘ σ, Z ∘ τ] k i)) = c • x' (![X', Y', Z'] k i)

/-- Place `i` of piece `k` in the system on the fifteen rays `Fin 3 × Fin 5`. -/
def place (k : Fin 3) (i : Fin 5) : Fin 3 × Fin 5 := (k, i)

/-- Fourth statement: the position exists.  For the root `r` the fifteen vectors are different
rays that satisfy the assumptions with three extra pairs between each two bow-ties, and there are
no right angles besides the 18 in the six bases and these 9 (27 pairs, 54 ordered pairs). -/
def RigidExists : Prop := ∃ r : ℝ, IsRoot r ∧
  Corner (fun p : Fin 3 × Fin 5 => rigid r p.1 p.2) (place 0) (place 1) (place 2) ∧
  (extraPairs (fun p : Fin 3 × Fin 5 => rigid r p.1 p.2) (place 1) (place 2)).card = 3 ∧
  (Finset.univ.filter fun p : (Fin 3 × Fin 5) × (Fin 3 × Fin 5) =>
    Orth (fun p : Fin 3 × Fin 5 => rigid r p.1 p.2) p.1 p.2).card = 54

/-- Converse of the second statement: every position of the forms occurs, except possibly at
`h ^ 2 = 1 / 3`.  (There `BG` fails: `y ⊥ P`, so that the pair of `y` and `a` lies in the triple
`y, a, P`; see `Examples.lean`.  `S` may be a proper part only in the rigid position.) -/
def FormsOccur : Prop := ∀ (h g t s : ℝ) (S : Finset (Fin 5 × Fin 5)), 0 < h → 0 < g →
  h ^ 2 + g ^ 2 = 1 → 0 < t → 0 < s → IsForm h g t s S → h ^ 2 ≠ 1 / 3 →
  Corner (fun p : Fin 3 × Fin 5 => ray h g t s p.1 p.2) (place 0) (place 1) (place 2) ∧
  S ⊆ extraPairs (fun p : Fin 3 × Fin 5 => ray h g t s p.1 p.2) (place 1) (place 2)

/-- `cos²` of the angle of the rays `v` and `w`. -/
noncomputable def cs (x : V → E) (v w : V) : ℝ :=
  ⟪x v, x w⟫_ℝ ^ 2 / (⟪x v, x v⟫_ℝ * ⟪x w, x w⟫_ℝ)

/-- The term `F(cos²) = (1 - 2 cos²)²` of the end `W i` of the extra pair `W i, w`: the angle is
that of `w` and the base mate of `W i`.  No term at a centre.  (The centre of the bow-tie is the
other base mate and gives the same number: `endCost_centre`.) -/
noncomputable def endCost (x : V → E) (W : Fin 5 → V) (i : Fin 5) (w : V) : ℝ :=
  if i = 0 then 0 else (1 - 2 * cs x w (W (mate i))) ^ 2

/-- The cost of a pair: the terms of its two ends. -/
noncomputable def pairCost (x : V → E) (P Q : Fin 5 → V) (ij : Fin 5 × Fin 5) : ℝ :=
  endCost x P ij.1 (Q ij.2) + endCost x Q ij.2 (P ij.1)

/-- Fifth statement: the extra pairs between `X` and `Y`, those between `X` and `Z`, and any two
between `Y` and `Z` cost at least 2.120 together. -/
def CostBound : Prop := ∀ {V : Type} (x : V → E) (X Y Z : Fin 5 → V), Corner x X Y Z →
  ∀ p ∈ extraPairs x Y Z, ∀ q ∈ extraPairs x Y Z, p ≠ q →
  2.12 ≤ ∑ e ∈ extraPairs x X Y, pairCost x X Y e + ∑ e ∈ extraPairs x X Z, pairCost x X Z e +
    pairCost x Y Z p + pairCost x Y Z q

end RigidCorner
