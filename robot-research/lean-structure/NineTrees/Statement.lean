import NineTrees.Normals
import ExtremeEights.Statement
import CaseTrees.Statement

/-! # Nine bases with 31 contacts and at most four further rays: statements (math-model 056bp39)

Only definitions; theorems in `Main.lean`, one of the 78 cases of the hypothesis in `Rigid.lean`, controls in `Examples.lean`, axioms in `Ax.lean`.
From other libraries: `RealRays x`: nonzero vectors on different lines; `ExtremeEights.IsGraph x m q`: the 27 rays `q i` have the right angles of the graph `m` and no others; `ExtremeEights.NineGraphs` (056bp38,
cited): nine bases with 31 contacts, no eight of them with more than 25, have one of the 78 graphs; `CaseTrees.Colourable x`: one ray in each orthogonal triple, no two at a right angle. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree

namespace NineTrees

/-- The nonzero vectors `N 0, N 1, …` are at right angles to exactly those old rays `q i`, and to exactly those of each other, that the list `L` says (bit `i` of the first, bit `l` of the second number). -/
def Normals {V : Type} (x : V → E) (q : Fin 27 → V) (L : List (ℕ × ℕ)) (N : ℕ → E) : Prop := ∀ k < L.length, N k ≠ 0 ∧ (∀ i, ⟪N k, x (q i)⟫_ℝ = 0 ↔ (L.getD k (0, 0)).1.testBit i = true) ∧
  ∀ l < L.length, ⟪N k, N l⟫_ℝ = 0 ↔ (L.getD k (0, 0)).2.testBit l = true

/-- The table of common normals of the graph `m` is right for all real rays with this graph. -/
def NormalsOf (m : Fin 78) : Prop := ∀ (V : Type) (x : V → E) (q : Fin 27 → V), RealRays x → ExtremeEights.IsGraph x m q → ∃ N, Normals x q (normals.getD m []) N

/-- **The table of common normals (056bp39, `outside` in `thirty_one_additions.py`), a named hypothesis**: for each of the 78 graphs, the exact list of further lines at a right angle to two of the 27 rays, with
all their right angles.  It replaces `ExtremeEights.NineExtensions` (the search over all graphs with one to four further rays) by a calculation about the 27 rays alone.  That no line is missing in a list is not
part of the hypothesis; the kernel checks it (`Lines.lean`, `Listed.cover`).  `Rigid.lean` proves it for two of the 78 graphs. -/
def NineNormals : Prop := ∀ m, NormalsOf m

/-- 27 real rays with the graph `m` and at most four more are colourable, if the table of the graph is right. -/
def Extends (m : Fin 78) : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (q : Fin 27 → V) (N : ℕ → E), RealRays x → ExtremeEights.IsGraph x m q → Normals x q (normals.getD m []) N → Fintype.card V ≤ 31 →
  CaseTrees.Colourable x

end NineTrees
