import TwoTerminals.Statement
import EightMargin.Statement
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Deleting the vertices of a pentagon: definitions (math-model 055, 055b, 055c)

Definitions and named hypotheses (`Prop`s) only.  Main theorems: `Main.lean`; controls: `Examples.lean`.
From the earlier libraries: `E` is Euclidean 3-space; `IsRays x`: the vectors `x a` are nonzero and on different lines; `orthGraph x`: two
different rays are joined iff they are at a right angle; `IsBase x t`: `t` consists of three rays, pairwise at a right angle; `bases x`:
all bases; `NoRightAngle x s`: no two different members of `s` are at a right angle; `Critical G`: no set without joined points meets all
triangles of `G`, but one does after deleting any one point; `SevenApart.NoSquare G`: no cycle of length four;
`TwoTerminals.Extends x a b F`: some set of rays without a right angle contains `a`, `b` and a ray of every base of `F`;
`TwoTerminals.absCos`: `|cos|` of the angle; `cosSq`: its square.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace PentagonCut

variable {V : Type}

/-- A **ray-critical** family: distinct rays that have no colouring, but have one after deleting any one ray.  All right angles and all bases
count. -/
structure RayCritical [Fintype V] (x : V → E) : Prop where
  rays : IsRays x
  crit : Critical (orthGraph x)

/-- **A pentagon**: five different rays, each at a right angle to the next one, cyclically (`i + 1` is taken modulo 5). -/
structure IsPentagon (x : V → E) (c : Fin 5 → V) : Prop where
  inj : Function.Injective c
  orth : ∀ i, ⟪x (c i), x (c (i + 1))⟫_ℝ = 0

/-- The graph of right angles without the five vertices of `c`. -/
def rest (x : V → E) (c : Fin 5 → V) : SimpleGraph {v // ∀ i, v ≠ c i} := (orthGraph x).comap Subtype.val

/-- **A row**: the selection `S` on the pentagon extends to the list `F`: some set of rays without a right angle has a ray in every base of
`F`, and its members on the pentagon are exactly the `c i` with `i ∈ S`. -/
def Row (x : V → E) (c : Fin 5 → V) (F : Finset (Finset V)) (S : Finset (Fin 5)) : Prop :=
  ∃ s : Set V, NoRightAngle x s ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ s) ∧ ∀ i, c i ∈ s ↔ i ∈ S

/-- The row that selects only `c i` ("singleton row"). -/
def Single (x : V → E) (c : Fin 5 → V) (F : Finset (Finset V)) (i : Fin 5) : Prop := Row x c F {i}

/-- The row that selects `c i` and `c (i + 2)` ("pair row").  Every pair of nonconsecutive vertices is of this form for exactly one `i`. -/
def Pair (x : V → E) (c : Fin 5 → V) (F : Finset (Finset V)) (i : Fin 5) : Prop := Row x c F {i, i + 2}

/-- **A cut** at the pentagon: the other rays fall into two nonempty groups without a right angle between them. -/
structure IsCut (x : V → E) (c : Fin 5 → V) (A B : Set V) : Prop where
  left : A.Nonempty
  right : B.Nonempty
  cover : ∀ v, v ∈ A ∨ v ∈ B ∨ ∃ i, v = c i
  off_left : ∀ v ∈ A, v ∉ B ∧ ∀ i, v ≠ c i
  off_right : ∀ v ∈ B, ∀ i, v ≠ c i
  cross : ∀ a ∈ A, ∀ b ∈ B, ⟪x a, x b⟫_ℝ ≠ 0

open Classical in
/-- The bases of the side `A`: they consist of rays of `A` and of the pentagon. -/
noncomputable def side [Fintype V] (x : V → E) (c : Fin 5 → V) (A : Set V) : Finset (Finset V) :=
  {t ∈ bases x | ∀ a ∈ t, a ∈ A ∨ ∃ i, a = c i}

open Classical in
/-- `r(v)`: the number of bases of `F` that contain `v`. -/
noncomputable def mult (F : Finset (Finset V)) (v : V) : ℕ := {t ∈ F | v ∈ t}.card

/-- Edge `i` of the pentagon, from `c i` to `c (i + 1)`, belongs to a base of `F`. -/
def EdgeIn (c : Fin 5 → V) (F : Finset (Finset V)) (i : Fin 5) : Prop := ∃ t ∈ F, c i ∈ t ∧ c (i + 1) ∈ t

/-- The squared `|cos|` of the pair `c i`, `c (i + 2)`.  (`t (i + 1)` in the text.) -/
noncomputable def lap (x : V → E) (c : Fin 5 → V) (i : Fin 5) : ℝ := cosSq (x (c i)) (x (c (i + 2)))

/-- The caps `f(m)` of 055, section 1: a bound for the squared `|cos|` of two directions that cannot both be 1 over `m` bases. -/
noncomputable def cap : ℕ → ℝ
  | 0 | 1 => 0
  | 2 => 1 / 9
  | 3 => 1 / 5
  | 4 => (558 / 1000) ^ 2
  | 5 => (69 / 100) ^ 2
  | 6 => 49 / 64
  | 7 => (31 / 33) ^ 2
  | 8 => (1599 / 1600) ^ 2
  | _ => 1

/-! ### Named hypotheses -/

/-- **027h, section 1**: two rays with `|cos| ≥ 7/8` can both be 1 over at most six bases. -/
def SixBases : Prop := ∀ (V : Type) (x : V → E) (F : Finset (Finset V)) (a b : V), IsRays x → (∀ t ∈ F, IsBase x t) → F.card ≤ 6 →
  7 / 8 ≤ TwoTerminals.absCos (x a) (x b) → TwoTerminals.Extends x a b F

/-- What section 1 of 055 says about one side of a pentagon cut: `b` bases, `r i` of them at the vertex `i`, `e i`: the edge `i, i + 1`
is in one of them, `S i` and `P i`: the singleton row `i` and the pair row `i, i + 2` extend; `t i`: the squared `|cos|` of the pair. -/
structure SideRules (t : Fin 5 → ℝ) (b : ℕ) (r : Fin 5 → ℕ) (e S P : Fin 5 → Prop) : Prop where
  /-- inequality (2) for a pair row -/
  no_pair : ∀ i, ¬P i → t i ≤ cap (b - r i - r (i + 2))
  /-- inequality (2) for a singleton row; `e (i + 2)` is the edge opposite `i` -/
  no_single : ∀ i, ¬S i → 1 - t i - t (i + 3) ≤ cap (b - r i)
  no_single' : ∀ i, ¬S i → e (i + 2) → 1 - t i - t (i + 3) ≤ cap (b - r i - 1)
  /-- inequality (3): only the pair row `i, i + 2` can be available at `i` -/
  only_right : ∀ i, ¬S i → ¬P (i + 3) → 1 - t i ≤ cap (b - r i)
  /-- inequality (3): only the pair row `i + 3, i` can be available at `i` -/
  only_left : ∀ i, ¬S i → ¬P i → 1 - t (i + 3) ≤ cap (b - r i)
  /-- inequality (3): only the singleton row can be available at `i` -/
  only_single : ∀ i, ¬P i → ¬P (i + 3) → t i + t (i + 3) ≤ cap (b - r i + 1)
  only_single' : ∀ i, ¬P i → ¬P (i + 3) → e (i + 2) → t i + t (i + 3) ≤ cap (b - r i)
  /-- every vertex can be 1 if at most eight bases avoid it -/
  some_row : ∀ i, b - r i ≤ 8 → S i ∨ P i ∨ P (i + 3)
  /-- a vertex in no base can be deselected -/
  drop_right : ∀ i, P i → r (i + 2) = 0 → S i
  drop_left : ∀ i, P i → r i = 0 → S (i + 2)

/-- The incidences of a pentagon with the `b` bases of one side: an edge in a base counts at both ends, two edges at a vertex count twice there,
and `∑ r - #e` is the number of bases that meet the pentagon. -/
structure SideCounts (b : ℕ) (r : Fin 5 → ℕ) (e : Fin 5 → Prop) : Prop where
  first : ∀ i, e i → 1 ≤ r i
  second : ∀ i, e i → 1 ≤ r (i + 1)
  both : ∀ i, e i → e (i + 1) → 2 ≤ r (i + 1)
  total : ∑ i, r i ≤ b + {i | e i}.ncard

/-- **The table of 055, section 4** (`angles.py`), a statement about numbers.  Two sides with `b` and `b'` bases, `b = 3, 4, 5` and `b + b' = 11`,
the angles of a pentagon with relation (1), the rules of section 1 for both sides and no common row: then one side has all five pair rows, no
singleton row, at most six bases, and one of its bases at each vertex. -/
def TypeTable : Prop := ∀ (t : Fin 5 → ℝ) (b b' : ℕ) (r r' : Fin 5 → ℕ) (e e' S P S' P' : Fin 5 → Prop),
  (∀ i, 0 < t i) → (∀ i, t i < 1) → (∀ i, t i = (1 - t (i + 3)) * (1 - t (i + 2))) → 3 ≤ b → b ≤ 5 → b + b' = 11 →
  SideRules t b r e S P → SideRules t b' r' e' S' P' → SideCounts b r e → SideCounts b' r' e' → (∀ i, ¬(e i ∧ e' i)) →
  (∀ i, 1 ≤ r i + r' i ∧ r i + r' i ≤ 2) → (∀ i, ¬(S i ∧ S' i)) → (∀ i, ¬(P i ∧ P' i)) →
  (b ≤ 6 ∧ ∀ i, P i ∧ ¬S i ∧ 1 ≤ r i) ∨ (b' ≤ 6 ∧ ∀ i, P' i ∧ ¬S' i ∧ 1 ≤ r' i)

/-- **The search of 055, section 5** (`bases.py`, `singletons.cpp`), a statement about graphs.  In a finite graph without a cycle of length four, with
at most six triangles and every vertex in a triangle, every pentagon has a colouring that selects exactly one of its vertices. -/
def SixSingleton : Prop := ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (c : Fin 5 → W), SevenApart.NoSquare G → Function.Injective c →
  (∀ i, G.Adj (c i) (c (i + 1))) → (∀ v, ∃ t, G.IsNClique 3 t ∧ v ∈ t) → {t | G.IsNClique 3 t}.ncard ≤ 6 →
  ∃ i, ∃ s : Set W, (∀ a ∈ s, ∀ b ∈ s, ¬G.Adj a b) ∧ (∀ t, G.IsNClique 3 t → ∃ a ∈ t, a ∈ s) ∧ ∀ j, c j ∈ s ↔ j = i

end PentagonCut
