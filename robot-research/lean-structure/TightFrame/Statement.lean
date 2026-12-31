import TriangleRules.Statement
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Six centres in a tight frame: definitions

Definitions only.  Text: `math-model/tight-frames/057zzak-directed-octahedron.md`.
From `lean-rules`: `E` is Euclidean 3-space; `IsEmbedding G x`: nonzero vectors on different lines, joined vertices at a right angle
(further right angles are allowed).
-/

open scoped InnerProductSpace
open TriangleRules

namespace TightFrame

/-- The orthogonal projection of `w` on the line of `u`, for a vector `u` of any length. -/
noncomputable def proj {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (u w : F) : F :=
  (⟪u, w⟫_ℝ / ⟪u, u⟫_ℝ) • u

/-- An orthogonal base: nonzero, pairwise orthogonal, as many vectors as the dimension.  They need not have length 1. -/
structure IsBase {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {κ : Type*} [Fintype κ] (b : κ → F) : Prop where
  ne_zero : ∀ k, b k ≠ 0
  orth : ∀ k l, k ≠ l → ⟪b k, b l⟫_ℝ = 0
  card : Fintype.card κ = Module.finrank ℝ F

/-- An arc: the source and which of its two outgoing arcs. -/
abbrev Arc := Fin 6 × Fin 2

/-- A simple directed graph on six vertices with two arcs out of each vertex and two into each, no loops, no opposite arcs, and a
partition of its twelve arcs into four triples. -/
structure Shape where
  /-- The target of an arc. -/
  target : Arc → Fin 6
  loopless : ∀ a, target a ≠ a.1
  simple : ∀ x, target (x, 0) ≠ target (x, 1)
  no_opposite : ∀ a i, target (target a, i) ≠ a.1
  indegree : ∀ y, (Finset.univ.filter fun a => target a = y).card = 2
  /-- The four triples: each arc is in exactly one place. -/
  last : Fin 4 × Fin 3 ≃ Arc

/-- The 30 rays: a centre for each vertex, and `n a`, `p a` for each arc `a`. -/
inductive Ray
  | c (x : Fin 6)
  | n (a : Arc)
  | p (a : Arc)
  deriving DecidableEq

/-- A placement of the 22 bases on 30 different rays; further right angles are allowed. -/
structure IsPlacement (S : Shape) (x : Ray → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  /-- For the two arcs out of `v`. -/
  first : ∀ v, IsBase ![x (.c v), x (.n (v, 0)), x (.n (v, 1))]
  /-- For every arc. -/
  second : ∀ a, IsBase ![x (.c (S.target a)), x (.n a), x (.p a)]
  /-- The four other bases. -/
  third : ∀ k, IsBase fun j => x (.p (S.last (k, j)))

end TightFrame
