import TriangleRules.Statement
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Analysis.Real.Sqrt

/-!
# Which flat systems of bases fit into space?  (math-model 022): definitions only

A system of bases is *flat* if every ray lies in at most two bases.  Its graph of bases has a
vertex for each base and an edge for each ray that two bases share.  Reused from
`TriangleRules.Statement`: `E` (Euclidean 3-space), `IsEmbedding G x` (nonzero vectors, different
vertices on different lines, joined vertices at a right angle), `Realizes x T` (every triple in
`T` is a base: three vertices with nonzero, pairwise orthogonal vectors).
-/

open scoped InnerProductSpace
open TriangleRules SimpleGraph

namespace FlatFits

/-- The graph on `0, …, n-1` with the listed edges. -/
def graphOf (n : ℕ) (L : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val, j.val) ∈ L ∨ (j.val, i.val) ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (L : List (ℕ × ℕ)) : DecidableRel (graphOf n L).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ _))

/-! ### The four obstructions (graphs of bases; the edges are the shared rays) -/

/-- Edges of obstruction A: 8 bases, 10 shared rays. -/
def edgesA : List (ℕ × ℕ) :=
  [(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5), (4, 7), (5, 6)]

/-- Edges of obstruction B: 10 bases, 13 shared rays. -/
def edgesB : List (ℕ × ℕ) :=
  [(0, 8), (0, 9), (1, 7), (1, 9), (2, 6), (2, 8), (3, 4), (3, 5), (4, 7), (4, 8), (5, 6), (5, 9),
   (6, 7)]

/-- Edges of obstruction C: 10 bases, 13 shared rays. -/
def edgesC : List (ℕ × ℕ) :=
  [(0, 8), (0, 9), (1, 7), (1, 9), (2, 6), (2, 8), (3, 5), (3, 7), (4, 5), (4, 6), (4, 9), (5, 8),
   (6, 7)]

/-- Edges of obstruction D: 10 bases, 13 shared rays. -/
def edgesD : List (ℕ × ℕ) :=
  [(0, 8), (0, 9), (1, 7), (1, 9), (2, 6), (2, 8), (3, 6), (3, 7), (4, 5), (4, 7), (4, 8), (5, 6),
   (5, 9)]

/-- Obstruction A of math-model 022. -/
def obsA : SimpleGraph (Fin 8) := graphOf 8 edgesA
/-- Obstruction B of math-model 022. -/
def obsB : SimpleGraph (Fin 10) := graphOf 10 edgesB
/-- Obstruction C of math-model 022. -/
def obsC : SimpleGraph (Fin 10) := graphOf 10 edgesC
/-- Obstruction D of math-model 022. -/
def obsD : SimpleGraph (Fin 10) := graphOf 10 edgesD

/-- `H` contains one of the four obstructions as a subgraph (not necessarily induced). -/
def HasObstruction {B : Type*} (H : SimpleGraph B) : Prop :=
  obsA ⊑ H ∨ obsB ⊑ H ∨ obsC ⊑ H ∨ obsD ⊑ H

/-! ### Systems of bases -/

variable {V : Type*}

/-- Every ray lies in at most two of the triples. -/
def Flat (T : Finset (Finset V)) : Prop :=
  ∀ v, ∀ s ∈ T, ∀ t ∈ T, ∀ u ∈ T, v ∈ s → v ∈ t → v ∈ u → s = t ∨ s = u ∨ t = u

/-- The graph of bases: two different triples are joined if they share a ray. -/
def baseGraph (T : Finset (Finset V)) : SimpleGraph {t // t ∈ T} where
  Adj s t := s ≠ t ∧ ∃ v, v ∈ s.1 ∧ v ∈ t.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ q => q.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `x` places the triples `T` in space: nonzero vectors, different rays on different lines, each
triple a base.  Further right angles are allowed. -/
structure Places (x : V → E) (T : Finset (Finset V)) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  bases : Realizes x T

/-- A *faithful* placement: moreover two different rays are at a right angle only if some triple
of `T` contains both. -/
structure Faithful (x : V → E) (T : Finset (Finset V)) : Prop extends Places x T where
  only : ∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ = 0 → ∃ t ∈ T, v ∈ t ∧ w ∈ t

open Classical in
/-- The loose bases: no ray in another base. -/
noncomputable def loose (T : Finset (Finset V)) : Finset (Finset V) :=
  {t ∈ T | ∀ s ∈ T, s ≠ t → Disjoint s t}

/-- A list of triples of numbers below `n` as a set of triples of rays. -/
def triples (n : ℕ) [NeZero n] (L : List (ℕ × ℕ × ℕ)) : Finset (Finset (Fin n)) :=
  (L.map fun t => {Fin.ofNat n t.1, Fin.ofNat n t.2.1, Fin.ofNat n t.2.2}).toFinset

/-! ### Further notions -/

/-- Nonzero vectors on different lines, orthogonal whenever the listed edges have a common end. -/
structure EdgePlacement (L : List (ℕ × ℕ)) (r : Fin L.length → E) : Prop where
  ne_zero : ∀ i, r i ≠ 0
  not_parallel : ∀ i j, i ≠ j → ∀ t : ℝ, r j ≠ t • r i
  orth : ∀ i j, i ≠ j → (L[i].1 = L[j].1 ∨ L[i].1 = L[j].2 ∨ L[i].2 = L[j].1 ∨ L[i].2 = L[j].2) →
    ⟪r i, r j⟫_ℝ = 0

/-- Triangle-free and two different vertices have at most one common neighbour. -/
structure NoShortRing (G : SimpleGraph V) : Prop where
  three : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj a c
  four : ∀ a b, a ≠ b → ∀ c d, G.Adj a c → G.Adj b c → G.Adj a d → G.Adj b d → c = d

/-- `v` is a ray of one of the triples. -/
def Covered (T : Finset (Finset V)) (v : V) : Prop := ∃ t ∈ T, v ∈ t

/-- `x` is a faithful placement of the rays of `T`: nonzero, on different lines, at a right angle
exactly if some triple contains both.  Nothing is said about vertices in no triple. -/
structure FaithfulOn (x : V → E) (T : Finset (Finset V)) : Prop where
  ne_zero : ∀ v, Covered T v → x v ≠ 0
  not_parallel : ∀ v w, Covered T v → Covered T w → v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  orth_iff : ∀ v w, Covered T v → Covered T w → v ≠ w →
    (⟪x v, x w⟫_ℝ = 0 ↔ ∃ t ∈ T, v ∈ t ∧ w ∈ t)

/-- Triples of three rays, two different ones with at most one common ray. -/
structure Linear (T : Finset (Finset V)) : Prop where
  three : ∀ t ∈ T, t.card = 3
  share : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ∀ u v, u ∈ s → u ∈ t → v ∈ s → v ∈ t → u = v

/-- Every triple shares rays with at least two others. -/
def MinTwo (T : Finset (Finset V)) : Prop :=
  ∀ t ∈ T, ∃ s ∈ T, ∃ s' ∈ T, s ≠ s' ∧ s ≠ t ∧ s' ≠ t ∧ ¬Disjoint s t ∧ ¬Disjoint s' t

/-- The triples do not fall into two nonempty parts without common rays. -/
def Connected (T : Finset (Finset V)) : Prop :=
  ∀ S ⊆ T, S.Nonempty → S ≠ T → ∃ s ∈ S, ∃ t ∈ T, t ∉ S ∧ ¬Disjoint s t

open Classical in
/-- Number of rays that lie in at least two of the triples. -/
noncomputable def sharedCount (T : Finset (Finset V)) : ℕ :=
  {v ∈ T.biUnion id | 1 < {t ∈ T | v ∈ t}.card}.card

/-- `C` is a renamed copy of the listed system `ts` on the rays `0, …, n-1`. -/
def IsCopyOf (C : Finset (Finset V)) (n : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ _ : NeZero n, ∃ e : Fin n ↪ V, C = (triples n ts).map (Finset.mapEmbedding e).toEmbedding

/-- Row "minimum T - L" of the table in math-model 022, for `w = 0, …, 13` shared rays. -/
def minTouched (w : ℕ) : ℕ := [0, 2, 3, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 10].getD w 0

end FlatFits
