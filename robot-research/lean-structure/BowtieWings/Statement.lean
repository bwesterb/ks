import TwoStars.Statement

/-!
# The shared ray of a bow-tie suppresses four private winners: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 017 (`flat-eleven/017-bowtie-wings.md`),
which improves 011.  Proofs: `Select.lean`, `Simplex.lean`, `Gap.lean`, `Quarter.lean`, `Centre.lean`,
`Pen.lean`, `Nums.lean`, `Pair.lean`, `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `GraphUncolourable G T` (every set of vertices without two joined
ones misses some `t ∈ T`), `orthGraph x` (different rays, orthogonal), `BowTies.IsRays x` (nonzero vectors on
different lines), `TakeOver.share p v = ⟪p, v⟫² / ‖v‖²`; from `NoFourfold`: `through T v` (the listed bases that
contain `v`), `leaves T v` (their other rays), `Shared`, `Extra` (at a right angle, in no common listed base),
`e G T P Q` (ordered extra pairs between `P` and `Q`); `TwoStars.numExtra x T`: the number of extra pairs of
covered rays.

`T` is a finite list of triples ("the listed bases").  Rays in no listed base are allowed; they do not count.
-/

open scoped InnerProductSpace

namespace BowtieWings

open Classical TriangleRules
open NoFourfold

section
variable {V : Type}

/-- **Disjoint bow-ties and loose bases**: every ray lies in at most two listed bases, and a listed base has at
most one ray that lies in two. -/
structure Flat (T : Finset (Finset V)) : Prop where
  two : ∀ v, (through T v).card ≤ 2
  one : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w

/-- The number of extra neighbours of `v` among the covered rays. -/
noncomputable def deg (x : V → E) (T : Finset (Finset V)) (v : V) : ℕ :=
  e (orthGraph x) T {v} (T.biUnion id)

/-- The shared rays (the centres of the bow-ties). -/
noncomputable def sharedRays (T : Finset (Finset V)) : Finset V := (T.biUnion id).filter (Shared T)

/-- `v` is the winner of `t` at the direction `p`: nearer to `p` than the other rays of `t`. -/
def WinsIn (x : V → E) (p : E) (t : Finset V) (v : V) : Prop :=
  v ∈ t ∧ ∀ w ∈ t, w ≠ v → TakeOver.share p (x w) < TakeOver.share p (x v)

/-- **The event of `v`** in 017: `v` wins a base in which no other ray wins some listed base, and some extra
neighbour of `v` (a covered ray) is nearer to `p`.  The clause about the other rays is new against 011: a private
winner is not selected if the centre of its bow-tie won the other base. -/
def Kept (x : V → E) (T : Finset (Finset V)) (v : V) : Set E :=
  {p | (∃ t ∈ T, WinsIn x p t v ∧ ∀ w ∈ t, w ≠ v → ∀ s ∈ T, ¬WinsIn x p s w) ∧
    ∃ u ∈ T.biUnion id, Extra (orthGraph x) T v u ∧ TakeOver.share p (x v) < TakeOver.share p (x u)}

/-- The affine bound for a private ray with `d` extra neighbours: `2 · 0.0155524 + (d - 2) · 0.002624`. -/
noncomputable def priv (d : ℕ) : ℝ := 2 * 0.0155524 + ((d : ℝ) - 2) * 0.002624

end

/-- **Selection.**  Without a colouring, almost every direction lies in the event of some covered ray. -/
def SelectionTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x →
    (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Flat T → GraphUncolourable (orthGraph x) T →
    ∀ᵐ p ∂PatternRule.dir, ∃ v ∈ T.biUnion id, p ∈ Kept x T v

/-- **Joint bound** of 017.  `c` lies in exactly two listed bases and has at most two extra neighbours: the
events of `c` and of the four private rays of its two bases have together at most the share
`0.0469875 - 0.00065 + ∑ priv`.  (No colouring is not assumed.) -/
def JointBound : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x →
    (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Flat T → ∀ c, (through T c).card = 2 → deg x T c ≤ 2 →
    PatternRule.dir.real (Kept x T c) + ∑ a ∈ leaves T c, PatternRule.dir.real (Kept x T a) ≤
      0.0469875 - 0.00065 + ∑ a ∈ leaves T c, priv (deg x T a)

/-- **math-model 017.**  Eleven listed bases that form disjoint bow-ties and loose bases, no colouring.  If the
numbers of extra neighbours at the shared rays are, in some order, `2,2` or `2,2,4` or `2,2,4,4`, then there are
at least 33 extra pairs.  (So 31, 30 or 29 covered rays.) -/
def ThirtyThree : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x →
    (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Flat T → T.card = 11 → GraphUncolourable (orthGraph x) T →
    ((sharedRays T).val.map (deg x T) = {2, 2} ∨ (sharedRays T).val.map (deg x T) = {2, 2, 4} ∨
      (sharedRays T).val.map (deg x T) = {2, 2, 4, 4}) →
    33 ≤ TwoStars.numExtra x T

/-- The same for a Kochen-Specker set all of whose bases are listed. -/
def ThirtyThreeKS : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Flat ((orthGraph x).cliqueFinset 3) →
    ((orthGraph x).cliqueFinset 3).card = 11 →
    (((sharedRays ((orthGraph x).cliqueFinset 3)).val.map (deg x ((orthGraph x).cliqueFinset 3)) = {2, 2}) ∨
      ((sharedRays ((orthGraph x).cliqueFinset 3)).val.map (deg x ((orthGraph x).cliqueFinset 3)) = {2, 2, 4}) ∨
      (sharedRays ((orthGraph x).cliqueFinset 3)).val.map (deg x ((orthGraph x).cliqueFinset 3)) = {2, 2, 4, 4}) →
    33 ≤ TwoStars.numExtra x ((orthGraph x).cliqueFinset 3)

end BowtieWings
