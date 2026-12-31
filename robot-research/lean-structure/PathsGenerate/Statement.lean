import SixPaths.Main
import SevenStarts.Statement

/-!
# When do the six paths generate the whole system?  Definitions (math-model 060i)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `IsPath G T A B k a b F` (an alternating path with `k` contacts `a i, b i` and the supporting bases `F 0, ..., F k`), `cls l i` (the
rays with label `i`), `Pairs n` (the pairs of labels), `PathP`, `PathQ` (the two path problems after deleting `v`), all from `SixPaths` (060h);
`Built G S v` (`v` is obtained from `S` by repeatedly adding a point joined to two different points that we have), from `SevenStarts` (034).
-/

namespace PathsGenerate

open SixPaths SevenStarts

variable {V : Type*} (G : SimpleGraph V)

/-- **Closed**: every point joined to two different points of `C` is in `C`. -/
def Closed (C : Set V) : Prop := ∀ v a b, a ∈ C → b ∈ C → a ≠ b → G.Adj v a → G.Adj v b → v ∈ C

/-- The set `S` **generates** the whole system. -/
def Generates (S : Set V) : Prop := ∀ v, Built G S v

/-- **A fort**: not empty, and every member is joined to at most one point outside. -/
structure IsFort (R : Set V) : Prop where
  nonempty : R.Nonempty
  one : ∀ v ∈ R, ∀ a b, a ∉ R → b ∉ R → G.Adj v a → G.Adj v b → a = b

/-- The bases of the list `T` that lie completely in `C`. -/
def inside (T : Set (Finset V)) (C : Set V) : Set (Finset V) := {t | t ∈ T ∧ ∀ u ∈ t, u ∈ C}

/-- **`C` has a colouring using at most two labels**: an independent selection in `C`, all of whose members have the label `i` or `j`, that meets
every base of `T` inside `C`. -/
def TwoLabels {n : ℕ} (T : Set (Finset V)) (l : V → Fin n) (C : Set V) : Prop :=
  ∃ i j, ∃ c ⊆ C, (∀ u ∈ c, l u = i ∨ l u = j) ∧ Independent G c ∧ ∀ t ∈ inside T C, ∃ u ∈ t, u ∈ c

/-- **A choice of paths**: one alternating path for each pair of labels, with its supporting bases. -/
def Choice {n : ℕ} (T : Set (Finset V)) (l : V → Fin n) (k : Pairs n → ℕ) (a b : Pairs n → ℕ → V) (F : Pairs n → ℕ → Finset V) : Prop :=
  ∀ p, IsPath G T (cls l p.1.1) (cls l p.1.2) (k p) (a p) (b p) (F p)

variable {G}

/-- The rays in the supporting bases of one path. -/
def support (k : ℕ) (F : ℕ → Finset V) : Set V := {u | ∃ i ≤ k, u ∈ F i}

/-- The rays in the supporting bases of all paths of a choice: the **starting rays**. -/
def supports {n : ℕ} (k : Pairs n → ℕ) (F : Pairs n → ℕ → Finset V) : Set V := {u | ∃ p, u ∈ support (k p) (F p)}

/-- The pairs of joined points that lie in two disjoint members of `T`: the pairs **supplying contacts**. -/
def contactPairs (G : SimpleGraph V) (T : Set (Finset V)) : Set (Sym2 V) :=
  {e | ∃ t ∈ T, ∃ t' ∈ T, Disjoint t t' ∧ ∃ u ∈ t, ∃ w ∈ t', G.Adj u w ∧ e = s(u, w)}

/-! ### The deletion setting -/

variable (G)

/-- **`C` has a colouring using at most two labels away from `v`** (all bases of the graph inside `C`; `v` itself may be selected). -/
def TwoLabelsOff (v : V) (l : V → Fin 3) (C : Set V) : Prop :=
  ∃ i j, ∃ c ⊆ C, (∀ u ∈ c, u ≠ v → l u = i ∨ l u = j) ∧ Independent G c ∧ ∀ t ∈ inside (allBases G) C, ∃ u ∈ t, u ∈ c

/-- **A choice of the six cycles**: for each pair of labels a solution of P (`v = 0`) and one of Q (`v = 1`), with its two horizontals `h`, `h'`. -/
structure Cycles (v : V) (l : V → Fin 3) (k : Pairs 3 → ℕ) (a b : Pairs 3 → ℕ → V) (F : Pairs 3 → ℕ → Finset V) (k' : Pairs 3 → ℕ)
    (a' b' : Pairs 3 → ℕ → V) (F' : Pairs 3 → ℕ → Finset V) (h h' : Pairs 3 → V) : Prop where
  P : ∀ p, PathP G v l p.1.1 p.1.2 (k p) (a p) (b p) (F p)
  Q : ∀ p, PathQ G v l p.1.1 p.1.2 (k' p) (a' p) (b' p) (F' p) (h p) (h' p)

variable {G}

/-- The points of the six cycles: `v`, the points of the paths, the horizontals of the Q cycles.  No further rays of the bases. -/
def pivots (v : V) (k : Pairs 3 → ℕ) (a b : Pairs 3 → ℕ → V) (k' : Pairs 3 → ℕ) (a' b' : Pairs 3 → ℕ → V) (h h' : Pairs 3 → V) : Set V :=
  {u | u = v ∨ ∃ p, u ∈ pathPoints (k p) (a p) (b p) ∨ u ∈ pathPoints (k' p) (a' p) (b' p) ∨ u = h p ∨ u = h' p}

end PathsGenerate
