import SixResidual.Reduction
import Cutting.Statement

/-!
# Paths that stop the repair of a selection: definitions (math-model 075 and 075c)

Definitions only.  From other libraries: `E` (Euclidean 3-space); `Realizes x T` (every member of the list `T` is a base: three members of
`V` with nonzero, pairwise orthogonal vectors); `VectorUncolourable x T` (every set without two orthogonal vectors misses a member of `T`),
from `lean-rules`; `Cutting.IsRays x` (the vectors `x v` are nonzero and on different lines).

`T` is any finite list of bases, not necessarily all bases of the rays; `V` may be infinite.  All right angles count.
-/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace RepairPaths

variable {V : Type}

/-- `S` is independent: no two different members at a right angle. -/
def Indep (x : V → E) (S : Set V) : Prop := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪x u, x v⟫_ℝ ≠ 0

/-- `c` (the rays with value 1) is a colouring for the listed bases. -/
def IsColouring (x : V → E) (T : Finset (Finset V)) (c : Set V) : Prop := Indep x c ∧ ∀ t ∈ T, ∃ v ∈ t, v ∈ c

/-- The blockers of `a`: the members of `S` at a right angle to `a` (`C` in the text). -/
def blockers (x : V → E) (S : Set V) (a : V) : Set V := {y | y ∈ S ∧ ⟪x a, x y⟫_ℝ = 0}

/-- The members of `S` that stay when `a` is inserted (called `T` in the text). -/
def kept (x : V → E) (S : Set V) (a : V) : Set V := {s | s ∈ S ∧ ⟪x a, x s⟫_ℝ ≠ 0}

/-- The repair at `a` succeeds: a colouring contains `a` and all members of `S` that are not at a right angle to `a`. -/
def Repairable (x : V → E) (T : Finset (Finset V)) (S : Set V) (a : V) : Prop :=
  ∃ c, IsColouring x T c ∧ a ∈ c ∧ kept x S a ⊆ c

/-- `b = {y, P, Q}` is a listed base without `a`, and `y` is a dropped blocker.  (Then `b` is missed by `a` and the kept rays, and all
such bases have this form: `IsStep.missed`, `exists_step`.) -/
structure IsStep (x : V → E) (T : Finset (Finset V)) (S : Set V) (a : V) (b : Finset V) (y P Q : V) : Prop where
  listed : b ∈ T
  avoids : a ∉ b
  mem_y : y ∈ b
  mem_P : P ∈ b
  mem_Q : Q ∈ b
  yP : y ≠ P
  yQ : y ≠ Q
  PQ : P ≠ Q
  blocker : y ∈ blockers x S a

/-- **A path** at `a` from the kept ray `s` to the kept ray `t`: steps number `0, …, len - 1`, at least one.  Step `i` uses the base `b i`
with the blocker `y i`, blocks the option `Q i` and so forces the option `P i`.  Values of the functions from `len` on have no meaning. -/
structure Path (x : V → E) (T : Finset (Finset V)) (S : Set V) (a : V) where
  len : ℕ
  s : V
  t : V
  b : ℕ → Finset V
  y : ℕ → V
  P : ℕ → V
  Q : ℕ → V
  pos : 0 < len
  start : s ∈ kept x S a
  finish : t ∈ kept x S a
  step : ∀ i < len, IsStep x T S a (b i) (y i) (P i) (Q i)
  first : ⟪x s, x (Q 0)⟫_ℝ = 0
  link : ∀ i, i + 1 < len → ⟪x (P i), x (Q (i + 1))⟫_ℝ = 0
  last : ⟪x (P (len - 1)), x t⟫_ℝ = 0

/-- No path at `a` has fewer steps. -/
def Path.Shortest {x : V → E} {T : Finset (Finset V)} {S : Set V} {a : V} (p : Path x T S a) : Prop :=
  ∀ q : Path x T S a, p.len ≤ q.len

/-- There is an obstruction of one step at `a`. -/
def OneStep (x : V → E) (T : Finset (Finset V)) (S : Set V) (a : V) : Prop := ∃ p : Path x T S a, p.len = 1

/-- The vectors of `C` can be oriented, by real factors `o v`, so that all their inner products are positive.  (`u = v` is included, so
the factors are not zero.) -/
def Positive (x : V → E) (C : Set V) : Prop := ∃ o : V → ℝ, ∀ u ∈ C, ∀ v ∈ C, 0 < o u * o v * ⟪x u, x v⟫_ℝ

/-- **The setting of 075c.**  Different rays, a list of bases without a colouring, and an independent `S`, positive after a choice of
orientations, that misses exactly one listed base, the one with the rays `F 0, F 1, F 2`. -/
structure OneMissed (x : V → E) (T : Finset (Finset V)) (S : Set V) (F : Fin 3 → V) : Prop where
  rays : IsRays x
  bases : Realizes x T
  uncolourable : VectorUncolourable x T
  indep : Indep x S
  positive : Positive x S
  injective : Function.Injective F
  /-- the rays `F i` are the three members of a listed base -/
  listed : ∃ t ∈ T, ∀ v, v ∈ t ↔ ∃ i, v = F i
  missed : ∀ i, F i ∉ S
  only : ∀ t ∈ T, (∀ v ∈ t, v ∉ S) → ∀ i, F i ∈ t

open Classical in
/-- The listed bases disjoint from `F`; their number is `t` in the text. -/
noncomputable def away (T : Finset (Finset V)) (F : Fin 3 → V) : Finset (Finset V) := {t ∈ T | ∀ i, F i ∉ t}

/-- `v` is in exactly one listed base. -/
def Private (T : Finset (Finset V)) (v : V) : Prop := ∃! t, t ∈ T ∧ v ∈ t

/-- `v` is in at least two listed bases. -/
def Shared (T : Finset (Finset V)) (v : V) : Prop := ∃ t ∈ T, ∃ t' ∈ T, t ≠ t' ∧ v ∈ t ∧ v ∈ t'

/-- `v` is at a right angle to exactly one member of `S`. -/
def OneBlocker (x : V → E) (S : Set V) (v : V) : Prop := ∃! s, s ∈ S ∧ ⟪x v, x s⟫_ℝ = 0

/-- `v` is interior: at a right angle to no axis, and no axis. -/
def Interior (x : V → E) (F : Fin 3 → V) (v : V) : Prop := ∀ i, ⟪x (F i), x v⟫_ℝ ≠ 0 ∧ v ≠ F i

/-- `v₀ v₁ v₂ v₃ v₄` is a pentagon: neighbours in this cyclic order are at a right angle, the other five pairs are not. -/
def Pentagon (x : V → E) (v : Fin 5 → V) : Prop :=
  ∀ i, ⟪x (v i), x (v (i + 1))⟫_ℝ = 0 ∧ ⟪x (v i), x (v (i + 2))⟫_ℝ ≠ 0

/-- Squared cosine of the angle between two rays. -/
noncomputable def cosSq (u v : E) : ℝ := ⟪u, v⟫_ℝ ^ 2 / (⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ)

/-- The rays strictly within 45 degrees of the pole `p`. -/
def cap (x : V → E) (p : E) : Set V := {v | 1 / 2 < cosSq p (x v)}

end RepairPaths
