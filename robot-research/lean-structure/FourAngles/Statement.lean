import LinearRelations.Statement
import ThreeSquares.Statement

/-!
# Four contacts at two bases: definitions (math-model 057zzq and 057zzr)

Definitions only.  Theorems: `Main.lean` (057zzq) and `FieldMain.lean` (057zzr); controls: `Examples.lean`; axioms: `Ax.lean`.

A ray is given by a nonzero vector of `E` (Euclidean 3-space).  From `lean-rules`: `IsKS x`, `IsSmallestKS x` (a Kochen-Specker system
with the least number of rays), `orthGraph x` (all right angles of `x`).  From `BowTies`: `IsColouring x S c` (`c` is the set of the 1s
among the rays `S`: no two at a right angle, one in every base that consists of rays of `S`).  From `ThreeSquares`: `Fits P Q R` (a base
`a, b, c` with `a ⟂ P`, `b ⟂ Q`, `c ⟂ R`).  From `LinearRelations`, for a subfield `K` of the real numbers and any basis `b` of `E`:
`GramIn K b` (the metric has values in `K`), `IsKRay K b p` (a nonzero multiple of `p ≠ 0` has all coordinates in `K`),
`rootsField K {D} = K(√D)`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourAngles

/-- Two bases `f = (x,u,v)` and `g = (y,w,z)` with `x ⟂ y`, and the four contacts `p ⟂ u`, `q ⟂ v`, `s ⟂ w`, `t ⟂ z`. -/
structure TwoBases (p q s t : E) (f g : Fin 3 → E) : Prop where
  f_ne : ∀ i, f i ≠ 0
  g_ne : ∀ i, g i ≠ 0
  f_orth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0
  g_orth : ∀ i j, i ≠ j → ⟪g i, g j⟫_ℝ = 0
  xy : ⟪f 0, g 0⟫_ℝ = 0
  pu : ⟪p, f 1⟫_ℝ = 0
  qv : ⟪q, f 2⟫_ℝ = 0
  sw : ⟪s, g 1⟫_ℝ = 0
  tz : ⟪t, g 2⟫_ℝ = 0

/-- `p` and `q` do not lie on one line (for nonzero vectors: different rays). -/
def Different (p q : E) : Prop := ∀ r : ℝ, q ≠ r • p

/-- `μ` is the positive root of `27 μ³ + 63 μ² + μ - 27`.  (`exists_mu`: there is exactly one, and `0.5795929846 < μ < 0.5795929847`.) -/
def IsMu (μ : ℝ) : Prop := 0 < μ ∧ 27 * μ ^ 3 + 63 * μ ^ 2 + μ - 27 = 0

variable {V : Type}

/-- `v` is a **forced one** of the rays `S`: it is 1 in every colouring of `S` (only the right angles and bases inside `S` count). -/
def ForcedOneIn (x : V → E) (S : Set V) (v : V) : Prop := v ∈ S ∧ ∀ c, BowTies.IsColouring x S c → v ∈ c

/-- The partition of 072c, as far as it is used.  The rays of `x` are the large group `S` and two bases `f = (x,u,v)`, `g = (y,w,z)`
with `x ⟂ y` and the four contacts of `TwoBases`, where `p, q, s, t` are four different forced ones of `S`.
(Not demanded: that there are no other right angles between the groups, or how many rays there are.) -/
structure ExceptionalPartition (x : V → E) (S : Set V) (f g : Fin 3 → V) (p q s t : V) : Prop where
  cover : ∀ v, v ∈ S ∨ (∃ i, v = f i) ∨ ∃ i, v = g i
  f_out : ∀ i, f i ∉ S
  g_out : ∀ i, g i ∉ S
  f_inj : Function.Injective f
  g_inj : Function.Injective g
  apart : ∀ i j, f i ≠ g j
  forced : ForcedOneIn x S p ∧ ForcedOneIn x S q ∧ ForcedOneIn x S s ∧ ForcedOneIn x S t
  different : p ≠ q ∧ p ≠ s ∧ p ≠ t ∧ q ≠ s ∧ q ≠ t ∧ s ≠ t
  bases : TwoBases (x p) (x q) (x s) (x t) (x ∘ f) (x ∘ g)

/-- The right angles that the partition prescribes: those inside `S`, inside the two bases, `x ⟂ y` and the four contacts. -/
def Prescribed (x : V → E) (S : Set V) (f g : Fin 3 → V) (p q s t : V) (v w : V) : Prop :=
  (v ∈ S ∧ w ∈ S ∧ ⟪x v, x w⟫_ℝ = 0) ∨ (∃ i j, i ≠ j ∧ v = f i ∧ w = f j) ∨ (∃ i j, i ≠ j ∧ v = g i ∧ w = g j) ∨
    (v = f 0 ∧ w = g 0) ∨ (v = p ∧ w = f 1) ∨ (v = q ∧ w = f 2) ∨ (v = s ∧ w = g 1) ∨ (v = t ∧ w = g 2)

/-! ### Placements of the two bases, the rays `p, q, s, t` fixed -/

/-- A **placement**: two bases of unit vectors with the prescribed right angles.  (Every ray has two unit vectors, `v` and `-v`.) -/
structure Placement (p q s t : E) (F G : Fin 3 → E) : Prop where
  bases : TwoBases p q s t F G
  F_unit : ∀ i, ‖F i‖ = 1
  G_unit : ∀ i, ‖G i‖ = 1

/-- All six vectors move by less than `ε`. -/
def Near (ε : ℝ) (F G F' G' : Fin 3 → E) : Prop := (∀ i, ‖F' i - F i‖ < ε) ∧ ∀ i, ‖G' i - G i‖ < ε

/-- An **isolated** placement: no other placement is near it. -/
def Isolated (p q s t : E) (F G : Fin 3 → E) : Prop :=
  Placement p q s t F G ∧ ∃ ε > 0, ∀ F' G', Placement p q s t F' G' → Near ε F G F' G' → F' = F ∧ G' = G

/-- The same six rays: the vectors agree up to sign. -/
def SameRays (F G F' G' : Fin 3 → E) : Prop := (∀ i, F' i = F i ∨ F' i = -F i) ∧ ∀ i, G' i = G i ∨ G' i = -G i

/-- No placement has `x` on the line of `p` or `q`, or `y` on the line of `s` or `t`; and `p, q` are neither parallel nor orthogonal, and
so for `s, t`.  True for the forced ones of an exceptional partition of a smallest system (`clean_of_partition`). -/
structure Clean (p q s t : E) : Prop where
  pq : ⟪p, q⟫_ℝ ≠ 0
  st : ⟪s, t⟫_ℝ ≠ 0
  pq' : Different p q
  st' : Different s t
  no_meet : ∀ F G, Placement p q s t F G →
    Different p (F 0) ∧ Different q (F 0) ∧ Different s (G 0) ∧ Different t (G 0)

end FourAngles
