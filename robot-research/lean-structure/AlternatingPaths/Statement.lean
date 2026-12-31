import TriangleRules.Statement
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.SymmDiff
import Mathlib.Data.Set.Card

/-!
# Six alternating paths at four interior bases: definitions

From `TriangleRules.Statement` (used by all earlier libraries on octants):
* `E` is Euclidean 3-space, `x : V → E` gives the rays, `T` is the finite set of required bases;
* `Realizes x T`: every member of `T` has three rays, not zero and pairwise orthogonal;
* `VectorUncolourable x T`: no set of rays without a right angle (all right angles count) meets every
  required base;
* `IsFrame a b c`: orthonormal; `OnAxis a b c v`; `OffPlanes a b c v`: no coordinate of `v` is zero
  (`v` is an *interior*);
* `InClass a b c i v`: `v` is not on an axis and lies in the closed projective octant `i`; octant 0 has
  three equal signs, in octant `q = 1, 2, 3` the sign of coordinate `q` differs from the other two.

Different indices may carry the same ray here: the theorem does not need that they are distinct.
-/

open scoped InnerProductSpace symmDiff
open TriangleRules

namespace AlternatingPaths

variable {V : Type*}

/-- The `i`-th partial colouring `S_i`: all rays, not axes, in the closed projective octant `i`. -/
def selected (x : V → E) (a b c : E) (i : Fin 4) : Set V := {v | InClass a b c i (x v)}

/-- The graph of all right angles between the rays. -/
def rightAngles (x : V → E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ⟪x u, x v⟫_ℝ = 0
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `A` contains no two joined vertices. -/
def Indep (G : SimpleGraph V) (A : Set V) : Prop := ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v

/-- The graph induced on the symmetric difference of `A` and `B`; the other vertices are kept as
isolated points, which changes no distance. -/
def switchGraph (G : SimpleGraph V) (A B : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ A ∆ B ∧ v ∈ A ∆ B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The graph in which the path between `D_i` and `D_j` runs. -/
def pairGraph (x : V → E) (a b c : E) (i j : Fin 4) : SimpleGraph V :=
  switchGraph (rightAngles x) (selected x a b c i) (selected x a b c j)

/-- A base (set of rays) whose rays are all interiors. -/
def InteriorBase (x : V → E) (a b c : E) (t : Finset V) : Prop := ∀ v ∈ t, OffPlanes a b c (x v)

/-- The required bases whose rays are all interiors. -/
def interiorBases (x : V → E) (T : Finset (Finset V)) (a b c : E) : Set (Finset V) :=
  {t | t ∈ T ∧ InteriorBase x a b c t}

/-- `D 0, ..., D 3` are interior bases and `D i` misses octant `i`; `p i j` is the ray of `D i` in
octant `j`. -/
structure IsQuad (x : V → E) (a b c : E) (p : Fin 4 → Fin 4 → V) : Prop where
  off : ∀ i j, i ≠ j → OffPlanes a b c (x (p i j))
  mem : ∀ i j, i ≠ j → p i j ∈ selected x a b c j
  orth : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ⟪x (p i j), x (p i k)⟫_ℝ = 0

/-- `L_ij`: the distance between the ray of `D i` in octant `j` and the ray of `D j` in octant `i`;
`⊤` if there is no path. -/
noncomputable def len (x : V → E) (a b c : E) (p : Fin 4 → Fin 4 → V) (i j : Fin 4) : ℕ∞ :=
  (pairGraph x a b c i j).edist (p i j) (p j i)

/-- The graph on the four bases that joins the pairs with `L_ij = 1`. -/
def directGraph (L : Fin 4 → Fin 4 → ℕ∞) : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (L i j = 1 ∨ L j i = 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The six pairs `i < j`. -/
def pairs : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}

/-- The conclusions of the theorem on the lengths. -/
structure LengthBounds (L : Fin 4 → Fin 4 → ℕ∞) : Prop where
  /-- the length does not depend on the direction -/
  symm : ∀ i j, L i j = L j i
  /-- a length is odd (or there is no path) -/
  odd : ∀ i j, i ≠ j → L i j = ⊤ ∨ ∃ n : ℕ, L i j = ((2 * n + 1 : ℕ) : ℕ∞)
  /-- at least one length is at least five -/
  exists_long : ∃ i j, i ≠ j ∧ 5 ≤ L i j
  /-- the pairs with length one form a forest -/
  forest : (directGraph L).IsAcyclic
  /-- every other pair within a tree of the forest has length at least five -/
  tree : ∀ i j, i ≠ j → (directGraph L).Reachable i j → L i j ≠ 1 → 5 ≤ L i j
  /-- if only one length is at least five, one of its two bases has no length one at all -/
  single : ∀ i j, i ≠ j → 5 ≤ L i j → (∀ k l, k ≠ l → 5 ≤ L k l → s(k, l) = s(i, j)) →
    (∀ k, k ≠ i → L i k ≠ 1) ∨ (∀ k, k ≠ j → L j k ≠ 1)
  /-- there are at least as many pairs of length five or more as pairs of length one -/
  count : {e ∈ pairs | L e.1 e.2 = 1}.card ≤ {e ∈ pairs | 5 ≤ L e.1 e.2}.card
  /-- the sum of the six lengths is at least eighteen -/
  sum : 18 ≤ ∑ e ∈ pairs, L e.1 e.2

end AlternatingPaths
