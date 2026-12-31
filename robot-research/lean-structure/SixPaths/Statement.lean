import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort

/-!
# Alternating paths that determine rays: definitions (math-model 060h)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

Sections 1 to 3 of the text speak about a graph `G` (the graph of all right angles) and a list `T` of bases.  For most statements the
members of `T` need only be cliques of `G` (points that are pairwise joined), of any size.  The one property of space that is used is
`NoSquare`: two different rays have at most one common neighbour.
-/

namespace SixPaths

variable {V : Type*} (G : SimpleGraph V)

/-- **No ring of four right angles.**  This is the only fact about real rays used in sections 1 to 3. -/
def NoSquare : Prop := ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

/-- The members of `T` are cliques: any two different points of one are joined. -/
def Cliques (T : Set (Finset V)) : Prop := ∀ t ∈ T, G.IsClique t

/-- No two points of `c` are joined. -/
def Independent (c : Set V) : Prop := ∀ u ∈ c, ∀ w ∈ c, ¬G.Adj u w

/-- **No selection**: every independent set misses a member of `T`. -/
def Uncolourable (T : Set (Finset V)) : Prop := ∀ c, Independent G c → ∃ t ∈ T, ∀ u ∈ t, u ∉ c

/-- The same, asked only of the independent sets inside `A ∪ B`. -/
def UncolourableIn (T : Set (Finset V)) (A B : Set V) : Prop :=
  ∀ c, c ⊆ A ∪ B → Independent G c → ∃ t ∈ T, ∀ u ∈ t, u ∉ c

/-- **An alternating walk** with `k ≥ 1` contacts,

  `a 0 → b 0 → a 1 → b 1 → ... → a (k - 1) → b (k - 1)`,   with the bases `F 0, F 1, ..., F k`.

`a i` is in `A`, `b i` in `B`; `a i` and `b i` are joined (a **contact**); `F (i + 1)` contains `b i` and, for `i + 1 < k`, also
`a (i + 1)`; `F 0` contains `a 0` and nothing of `B`; `F k` contains `b (k - 1)` and nothing of `A`.  (The text writes `b_(i+1)` for `b i`.) -/
structure IsWalk (T : Set (Finset V)) (A B : Set V) (k : ℕ) (a b : ℕ → V) (F : ℕ → Finset V) : Prop where
  pos : 0 < k
  base : ∀ i ≤ k, F i ∈ T
  inA : ∀ i < k, a i ∈ A ∧ a i ∈ F i
  inB : ∀ i < k, b i ∈ B ∧ b i ∈ F (i + 1)
  first : ∀ u ∈ F 0, u ∉ B
  last : ∀ u ∈ F k, u ∉ A
  contact : ∀ i < k, G.Adj (a i) (b i)

/-- **An alternating path**: no point is repeated. -/
structure IsPath (T : Set (Finset V)) (A B : Set V) (k : ℕ) (a b : ℕ → V) (F : ℕ → Finset V) : Prop
    extends IsWalk G T A B k a b F where
  a_inj : ∀ i < k, ∀ j < k, a i = a j → i = j
  b_inj : ∀ i < k, ∀ j < k, b i = b j → i = j

/-- A path with the least number of contacts. -/
def IsShortest (T : Set (Finset V)) (A B : Set V) (k : ℕ) (a b : ℕ → V) (F : ℕ → Finset V) : Prop :=
  IsPath G T A B k a b F ∧ ∀ k' a' b' F', IsWalk G T A B k' a' b' F' → k ≤ k'

variable {G}

/-- The edges of the path: the contacts `a i, b i` and the pairs `b i, a (i + 1)` inside the bases `F (i + 1)`. -/
def pathEdges (k : ℕ) (a b : ℕ → V) : Set (Sym2 V) :=
  {e | (∃ i < k, e = s(a i, b i)) ∨ ∃ i, i + 1 < k ∧ e = s(b i, a (i + 1))}

/-- The points of the path. -/
def pathPoints (k : ℕ) (a b : ℕ → V) : Set V := {u | ∃ i < k, u = a i ∨ u = b i}

/-- The contacts of the path, as pairs of bases `F i, F (i + 1)`. -/
def pathJumps (k : ℕ) (F : ℕ → Finset V) : Set (Sym2 (Finset V)) := {e | ∃ i < k, e = s(F i, F (i + 1))}

/-- The class of the label `i`. -/
def cls {n : ℕ} (l : V → Fin n) (i : Fin n) : Set V := {u | l u = i}

/-! ### Section 2 -/

/-- The number of members of `T` met by the set `c`. -/
noncomputable def met (T : Finset (Finset V)) (c : Set V) : ℕ := by
  classical exact {t ∈ T | ∃ u ∈ t, u ∈ c}.card

/-! ### Section 3 -/

variable (G)

/-- All bases: all triangles of the graph. -/
def allBases : Set (Finset V) := {t | G.IsNClique 3 t}

/-- `l` is a proper labelling of the graph without the point `v` (its value at `v` has no meaning). -/
def ProperOff {n : ℕ} (v : V) (l : V → Fin n) : Prop := ∀ u w, u ≠ v → w ≠ v → G.Adj u w → l u ≠ l w

/-- The class of `i` without `v`. -/
def clsOff {n : ℕ} (v : V) (l : V → Fin n) (i : Fin n) : Set V := {u | u ≠ v ∧ l u = i}

/-- The nonhorizontal members of the class of `i`: not `v`, not joined to `v`. -/
def clsFar {n : ℕ} (v : V) (l : V → Fin n) (i : Fin n) : Set V := {u | u ≠ v ∧ ¬G.Adj v u ∧ l u = i}

/-- The bases that do not contain `v`. -/
def basesOff (v : V) : Set (Finset V) := {t | G.IsNClique 3 t ∧ v ∉ t}

/-- A point is **shared** if it is in two different bases. -/
def Shared (u : V) : Prop := ∃ t ∈ allBases G, ∃ t' ∈ allBases G, t ≠ t' ∧ u ∈ t ∧ u ∈ t'

/-- **A cycle** of length `n` in the graph: `c 0, ..., c (n - 1)` are different, `c n = c 0`, and next points are joined. -/
structure IsCycle (n : ℕ) (c : ℕ → V) : Prop where
  three : 3 ≤ n
  closed : c n = c 0
  inj : ∀ i < n, ∀ j < n, c i = c j → i = j
  adj : ∀ i < n, G.Adj (c i) (c (i + 1))

/-- **A simple incidence ring**: a cycle no two different edges of which lie in one base, so that its `n` edges belong to `n` different
frames (a base, or a pair in no base). -/
def IsSimpleRing (n : ℕ) (c : ℕ → V) : Prop :=
  IsCycle G n c ∧ ∀ i < n, ∀ j < n, ∀ t ∈ allBases G, c i ∈ t → c (i + 1) ∈ t → c j ∈ t → c (j + 1) ∈ t → i = j

variable {G}

/-- The edges of a cycle. -/
def cycleEdges (n : ℕ) (c : ℕ → V) : Set (Sym2 V) := {e | ∃ i < n, e = s(c i, c (i + 1))}

/-- The cycle `P` of the text: `v`, then the path `a 0, b 0, a 1, ..., b (k - 1)`, then `v` again; length `2 k + 1`. -/
def cycP (v : V) (k : ℕ) (a b : ℕ → V) (m : ℕ) : V :=
  if m = 0 ∨ 2 * k < m then v else if m % 2 = 1 then a (m / 2) else b (m / 2 - 1)

/-- The cycle `Q` of the text: `v`, the horizontal `h`, the path `a 0, b 0, ..., b (k - 1)`, the horizontal `h'`, `v` again; length `2 k + 3`. -/
def cycQ (v h h' : V) (k : ℕ) (a b : ℕ → V) (m : ℕ) : V :=
  if m = 0 ∨ 2 * k + 2 < m then v else if m = 1 then h else if m = 2 * k + 2 then h' else
    if m % 2 = 0 then a (m / 2 - 1) else b (m / 2 - 1)

variable (G)

/-- **The path problem P** (testing `v = 0`) for the labels `i`, `j`: a path from a base without `j` to a base without `i`, all bases. -/
def PathP (v : V) (l : V → Fin 3) (i j : Fin 3) (k : ℕ) (a b : ℕ → V) (F : ℕ → Finset V) : Prop :=
  IsPath G (allBases G) (clsOff v l i) (clsOff v l j) k a b F

/-- **The path problem Q** (testing `v = 1`): a path of nonhorizontal points through the bases without `v`, from the class `j` to the
class `i`, with a horizontal `h` of label `i` in the first base and a horizontal `h'` of label `j` in the last one. -/
structure PathQ (v : V) (l : V → Fin 3) (i j : Fin 3) (k : ℕ) (a b : ℕ → V) (F : ℕ → Finset V) (h h' : V) : Prop where
  path : IsPath G (basesOff G v) (clsFar G v l j) (clsFar G v l i) k a b F
  start : G.Adj v h ∧ l h = i ∧ h ∈ F 0
  stop : G.Adj v h' ∧ l h' = j ∧ h' ∈ F k

/-- The edge sets of the odd cycles through `v`. -/
def oddCycles (v : V) : Set (Set (Sym2 V)) := {S | ∃ n c, IsCycle G n c ∧ Odd n ∧ c 0 = v ∧ S = cycleEdges n c}

/-- The mates of `v` that are shared. -/
def sharedMates (v : V) : Set V := {u | (∃ t ∈ allBases G, v ∈ t ∧ u ∈ t) ∧ u ≠ v ∧ Shared G u}

end SixPaths
