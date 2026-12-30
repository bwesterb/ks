import Mates.Statement

/-!
# Shared winners: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in `Select.lean`, `Main.lean`.
Source: math-model 011 (`twelve-bases/011-bowtie-bound.md`), "Eleven bases in disjoint bow-ties and
loose bases need 32 extra edges"; the idea of choosing shared winners first is credited there to
Kirchweger, Peitl and Szeider.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`, `GraphUncolourable G T`
(`lean-rules`); `share p v = ⟪p, v⟫² / ‖v‖²`, for a unit vector `p` the squared cosine of the angle
between the lines, and `Position G x`: nonzero vectors, joined vertices orthogonal (`TakeOver`);
`PatternRule.dir`: the uniform probability measure on directions; `numExtra G`: the number of right
angles in no base; `Pieces x L W`: the rays are loose bases `L` and bow-ties `W`, without common
rays, and there are no other bases (`ThreeLoose`).

`T` is a finite list of bases (sets of vertices).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace SharedWinner

open TakeOver (share Position)

section Graph
variable {V : Type}

/-- The bases through the ray `v`. -/
noncomputable def basesAt (T : Finset (Finset V)) (v : V) : Finset (Finset V) := {t ∈ T | v ∈ t}

/-- `v` is shared: it lies in two bases or more. -/
def Shared (T : Finset (Finset V)) (v : V) : Prop := 2 ≤ (basesAt T v).card

/-- **The structure in the text**: every ray lies in at most two bases, and a base has at most one
shared ray.  So the bases form loose bases and bow-ties.  Rays in no base are allowed. -/
structure Flat (T : Finset (Finset V)) : Prop where
  two : ∀ v, (basesAt T v).card ≤ 2
  one : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w

/-- `u` is an extra neighbour of `v`: at a right angle, in no common base. -/
def Extra (G : SimpleGraph V) (T : Finset (Finset V)) (v u : V) : Prop :=
  G.Adj v u ∧ ¬∃ t ∈ T, v ∈ t ∧ u ∈ t

/-- The number of extra neighbours of `v`. -/
noncomputable def extraDeg [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) : ℕ :=
  Fintype.card {u // Extra G T v u}

/-- The graph of the extra right angles. -/
def extraG (G : SimpleGraph V) (T : Finset (Finset V)) : SimpleGraph V where
  Adj := Extra G T
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨t, h0, h1, h2⟩ => h.2 ⟨t, h0, h2, h1⟩⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- The number of extra right angles. -/
noncomputable def extras [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : ℕ :=
  (extraG G T).edgeFinset.card

end Graph

section Space
variable {V : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `v` is the winner of the base `t` at the direction `p`: nearer to `p` than its two mates. -/
def Wins (x : V → H) (p : H) (t : Finset V) (v : V) : Prop :=
  v ∈ t ∧ ∀ w ∈ t, w ≠ v → share p (x w) < share p (x v)

/-- **The event of the ray `v`**: `v` wins some base, and some extra neighbour of `v` is nearer to
`p` than `v`. -/
def Beaten (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → H) (v : V) : Set H :=
  {p | (∃ t ∈ T, Wins x p t v) ∧ ∃ u, Extra G T v u ∧ share p (x v) < share p (x u)}

end Space

/-- What one end of an extra right angle costs. -/
noncomputable def lam : ℝ := 0.0066156

/-- What one place in a base costs. -/
noncomputable def mu : ℝ := 0.01787368

/-! ### Statements -/

/-- **Selection.**  Bases = sets of pairwise joined vertices with at most one shared vertex each, in
an uncolourable graph; vectors in Euclidean 3-space.  Almost every direction lies in the event of
some ray.  (`Select.lean` has it in any dimension.) -/
def SelectionTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E),
    Position G x → GraphUncolourable G T → (∀ t ∈ T, G.IsNClique 3 t) →
    (∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w) →
    ∀ᵐ p ∂PatternRule.dir, ∃ v, p ∈ Beaten G T x v

/-- **The share of a ray**, one line for all numbers of neighbours: a ray in at most two bases and
with `m` extra neighbours is a beaten winner for at most the share
`0.0066156 m + 0.01787368 (number of its bases)` of the directions. -/
def ShareTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E),
    Position G x → (∀ t ∈ T, G.IsNClique 3 t) → ∀ v, (basesAt T v).card ≤ 2 →
    PatternRule.dir.real (Beaten G T x v) ≤ lam * extraDeg G T v + mu * (basesAt T v).card

/-- **The count**, any number of bases. -/
def CountTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Flat ((orthGraph x).cliqueFinset 3) →
    1 ≤ 2 * lam * ThreeLoose.numExtra (orthGraph x) +
      3 * mu * ((orthGraph x).cliqueFinset 3).card

/-- **math-model 011**: a system with eleven bases, each with at most one shared ray, each ray in at
most two bases, has at least 32 extra right angles. -/
def ThirtyTwo : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Flat ((orthGraph x).cliqueFinset 3) →
    ((orthGraph x).cliqueFinset 3).card = 11 → 32 ≤ ThreeLoose.numExtra (orthGraph x)

/-- **Three loose bases and four bow-ties** (29 rays, 11 bases): at least 32 extra right angles. -/
def ThirtyTwoPieces : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), ThreeLoose.Pieces x L W →
      32 ≤ ThreeLoose.numExtra (orthGraph x)

/-- The same for a smallest system with 29 rays, 11 bases and exactly three loose bases: that it has
this shape need not be assumed. -/
def ThirtyTwoSmallest : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsSmallestKS x → Fintype.card V = 29 →
    ((orthGraph x).cliqueFinset 3).card = 11 →
    (Exchange.loose ((orthGraph x).cliqueFinset 3)).card = 3 →
      32 ≤ ThreeLoose.numExtra (orthGraph x)

/-- The bounds of the text, for a ray in `k` bases with `m` extra neighbours and share `s`; `c` is the
number for a shared ray with three neighbours (`0.05556` in the text). -/
structure InTable (c : ℝ) (k m : ℕ) (s : ℝ) : Prop where
  none : k = 0 → s ≤ 0
  priv : k = 1 → s ≤ 0.0155524 * min m 2 + 0.002624 * (m - 2 : ℕ)
  shared : k = 2 → m ≤ 4 ∧ s ≤ ![0, 0.0310450, 0.0469875, c, 0.0622096] (Fin.ofNat 5 m)

/-- **The accounting of the text**, with its bounds as hypotheses: numbers `k v ≤ 2`, `m v`, `s v`
with the sum of `k` equal to 33 (11 bases), the sum of `m` equal to `2 e`, and the sum of the shares
`s` at least 1.  Every `c < 0.055595` is good enough for `e ≥ 32`. -/
def AccountingTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (c : ℝ) (k m : V → ℕ) (s : V → ℝ) (e : ℕ), c < 0.055595 →
    (∀ v, k v ≤ 2) → (∀ v, InTable c (k v) (m v) (s v)) → ∑ v, k v = 33 → ∑ v, m v = 2 * e →
    1 ≤ ∑ v, s v → 32 ≤ e

end SharedWinner
