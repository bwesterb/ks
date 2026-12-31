import SevenAndThree.Statement
import ThreeSquares.Statement

/-!
# Mixtures of colourings with squared projections as probabilities: definitions and statements (math-model 084, 084b)

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles
between the rays `x v`); `RealRays x`: nonzero vectors on different lines; `NoSquare G`: no four-cycle, also none with a chord; `cosSq u v = (u·v)² / (|u|²|v|²)`, which is `(u·v)²` for unit vectors.
A base of `x` is a triangle of `orthGraph x`.
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace SphericalMixtures

/-! ### Colourings and their mixtures -/

section
variable {V : Type}

/-- **A colouring**: `c` is the set of ones; no two are joined, and every triangle has one. -/
structure IsColouring (G : SimpleGraph V) (c : Finset V) : Prop where
  apart : ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w
  meets : ∀ t, G.IsNClique 3 t → ∃ v ∈ t, v ∈ c

/-- Every vertex is in a triangle. -/
def Covered (G : SimpleGraph V) : Prop := ∀ v, ∃ t, G.IsNClique 3 t ∧ v ∈ t

open Classical in
/-- The colouring as a vector of zeros and ones. -/
noncomputable def ind (c : Finset V) (v : V) : ℝ := if v ∈ c then 1 else 0

variable [Fintype V]

/-- `μ` is **a probability distribution on the colourings** of `G`, and `p v` is the probability that `v` is selected, for all `v` together. -/
structure Mix (G : SimpleGraph V) (μ : Finset V → ℝ) (p : V → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ μ c
  support : ∀ c, μ c ≠ 0 → IsColouring G c
  total : ∑ c, μ c = 1
  marginal : ∀ v, p v = ∑ c, μ c * ind c v

/-- `p` is in the convex hull of the colourings. -/
def Mixture (G : SimpleGraph V) (p : V → ℝ) : Prop := ∃ μ, Mix G μ p

/-! ### 084, section 1: the inequalities -/

/-- **Clifton's gadget** with terminals `x`, `y`: two bases `a b c`, `a' b' c'` without a common vertex; `x` is joined to `a` and `a'`, `y` to `b` and `b'`, and the outputs `c`, `c'` are joined. -/
structure IsClifton (G : SimpleGraph V) (x y a b c a' b' c' : V) : Prop where
  base : G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  base' : G.Adj a' b' ∧ G.Adj a' c' ∧ G.Adj b' c'
  disjoint : ∀ v, (v = a ∨ v = b ∨ v = c) → ¬(v = a' ∨ v = b' ∨ v = c')
  left : G.Adj x a ∧ G.Adj x a'
  right : G.Adj y b ∧ G.Adj y b'
  outputs : G.Adj c c'

/-- **The system of inequalities** of 084, section 1. -/
structure Rules (G : SimpleGraph V) (p : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  base : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → p u + p v + p w = 1
  edge : ∀ v w, G.Adj v w → p v + p w ≤ 1
  pentagon : ∀ r : Fin 5 → V, Function.Injective r → (∀ i, G.Adj (r i) (r (i + 1))) → ∑ i, p (r i) ≤ 2
  clifton : ∀ x y a b c a' b' c', IsClifton G x y a b c a' b' c' → p x + p y ≤ 1
  plane : ∀ (x : V) (y a : Fin 3 → V), Function.Injective y → (∀ i j, i ≠ j → G.Adj (a i) (a j)) → (∀ i, a i ≠ x) → (∀ i, G.Adj x (y i) ∧ G.Adj (y i) (a i)) →
    2 * p x + ∑ i, p (y i) ≤ 2

end

/-- The graph on `0, …, n - 1` with the given edges. -/
def graphOf (n : ℕ) (e : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.1, j.1) ∈ e ∨ (j.1, i.1) ∈ e)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **The 47 square-free graphs on at most ten vertices covered by triangles**: number of vertices and edges.  (Made with nauty's `geng -f`.) -/
def listed : List (ℕ × List (ℕ × ℕ)) :=
  [(3, [(0, 1), (0, 2), (1, 2)]),
   (5, [(0, 2), (0, 4), (1, 3), (1, 4), (2, 4), (3, 4)]),
   (6, [(0, 2), (0, 4), (1, 3), (1, 5), (2, 4), (3, 5)]),
   (6, [(0, 2), (0, 4), (0, 5), (1, 3), (1, 5), (2, 4), (3, 5)]),
   (7, [(0, 3), (0, 6), (1, 4), (1, 6), (2, 5), (2, 6), (3, 6), (4, 6), (5, 6)]),
   (7, [(0, 3), (0, 5), (1, 4), (1, 6), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6)]),
   (8, [(0, 3), (0, 6), (1, 4), (1, 7), (2, 5), (2, 7), (3, 6), (4, 7), (5, 7)]),
   (8, [(0, 3), (0, 6), (0, 7), (1, 4), (1, 7), (2, 5), (2, 7), (3, 6), (4, 7), (5, 7)]),
   (8, [(0, 3), (0, 6), (1, 4), (1, 6), (1, 7), (2, 5), (2, 7), (3, 6), (4, 7), (5, 7)]),
   (8, [(0, 3), (0, 5), (0, 6), (1, 4), (1, 6), (1, 7), (2, 5), (2, 7), (3, 6), (4, 7), (5, 7)]),
   (9, [(0, 4), (0, 8), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]),
   (9, [(0, 4), (0, 7), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (5, 8), (6, 8), (7, 8)]),
   (9, [(0, 4), (0, 6), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 6), (5, 7), (6, 8), (7, 8)]),
   (9, [(0, 4), (0, 6), (0, 7), (1, 5), (1, 6), (2, 5), (2, 8), (3, 7), (3, 8), (4, 7), (5, 6), (5, 8), (7, 8)]),
   (9, [(0, 3), (0, 6), (1, 4), (1, 7), (2, 5), (2, 8), (3, 6), (4, 7), (5, 8)]),
   (9, [(0, 3), (0, 6), (0, 8), (1, 4), (1, 7), (2, 5), (2, 8), (3, 6), (4, 7), (5, 8)]),
   (9, [(0, 3), (0, 6), (0, 8), (1, 4), (1, 7), (1, 8), (2, 5), (2, 8), (3, 6), (4, 7), (5, 8)]),
   (9, [(0, 3), (0, 6), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 8), (3, 6), (3, 8), (4, 7), (5, 8)]),
   (9, [(0, 3), (0, 6), (0, 7), (0, 8), (1, 4), (1, 7), (2, 5), (2, 8), (3, 6), (4, 7), (5, 8), (7, 8)]),
   (9, [(0, 3), (0, 6), (0, 8), (1, 4), (1, 7), (2, 5), (2, 7), (2, 8), (3, 6), (4, 7), (5, 8)]),
   (9, [(0, 3), (0, 6), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (4, 8), (5, 7)]),
   (10, [(0, 5), (0, 7), (1, 5), (1, 8), (2, 6), (2, 8), (3, 6), (3, 9), (4, 7), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 8), (1, 5), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 8), (0, 9), (1, 5), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 8), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 8), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 9), (7, 9), (8, 9)]),
   (10, [(0, 4), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 7), (0, 8), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 7), (1, 5), (1, 8), (2, 6), (2, 9), (3, 8), (3, 9), (4, 7), (5, 8), (6, 9), (8, 9)]),
   (10, [(0, 4), (0, 7), (0, 9), (1, 5), (1, 8), (2, 6), (2, 9), (3, 8), (3, 9), (4, 7), (5, 8), (6, 9), (8, 9)]),
   (10, [(0, 4), (0, 7), (0, 8), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 7), (5, 8), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 7), (5, 8), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 7), (0, 8), (1, 5), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (5, 8), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 7), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 9), (7, 9)]),
   (10, [(0, 4), (0, 6), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 9), (5, 9), (6, 8), (7, 9)]),
   (10, [(0, 4), (0, 6), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 9), (5, 8), (6, 8), (7, 9)]),
   (10, [(0, 4), (0, 6), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 9), (5, 8), (6, 8), (7, 9)]),
   (10, [(0, 4), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (5, 9), (6, 8), (7, 9)]),
   (10, [(0, 4), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (3, 6), (3, 9), (4, 8), (5, 9), (6, 7), (6, 9)]),
   (10, [(0, 4), (0, 7), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 9), (5, 8), (6, 7), (8, 9)]),
   (10, [(0, 4), (0, 5), (0, 8), (1, 5), (1, 6), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9), (6, 8), (7, 9)]),
   (10, [(0, 4), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (2, 5), (2, 8), (2, 9), (3, 6), (3, 9), (4, 8), (5, 7), (6, 9), (8, 9)]),
   (10, [(0, 4), (0, 5), (0, 9), (1, 4), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 9), (5, 8), (6, 8), (7, 9)])]

/-- **The list is complete.**  A hypothesis (an enumeration of graphs by a program). -/
def ListComplete : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), NoSquare G → Covered G → 0 < Fintype.card V → Fintype.card V ≤ 10 →
  ∃ g ∈ listed, Nonempty (G ≃g graphOf g.1 g.2)

/-- **084, section 1**: for every square-free graph on at most ten vertices covered by triangles, the system describes exactly the convex hull of the colourings. -/
def ExactHull : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), NoSquare G → Covered G → Fintype.card V ≤ 10 → ∀ p, Mixture G p ↔ Rules G p

/-! ### 084, the theorem -/

section
variable {V : Type} [Fintype V]

/-- The marginals (1) of 084 for the direction `u`: `(1-s)/3 + s (u·x)²` with unit representatives. -/
noncomputable def noisy (x : V → E) (s : ℝ) (u : E) (v : V) : ℝ := (1 - s) / 3 + s * cosSq u (x v)

/-- **The constant `s` works for the family `x`**: for every direction `u` some distribution on the colourings has all the marginals (1). -/
def Works (x : V → E) (s : ℝ) : Prop := 0 ≤ s ∧ s ≤ 1 ∧ ∀ u : E, u ≠ 0 → Mixture (orthGraph x) (noisy x s u)

end

/-- `s` works for every family of at most `n` different rays covered by bases. -/
def Guaranteed (n : ℕ) (s : ℝ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RealRays x → Covered (orthGraph x) → Fintype.card V ≤ n → Works x s

/-- `s` is **the largest guaranteed constant** through order `n`. -/
def Largest (n : ℕ) (s : ℝ) : Prop := Guaranteed n s ∧ ∀ s', Guaranteed n s' → s' ≤ s

/-- **073**: every covered family of at most 16 rays has a proper three-colouring.  A hypothesis (a computer search). -/
def ThreeColours16 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RealRays x → Covered (orthGraph x) → Fintype.card V ≤ 16 → (orthGraph x).Colorable 3

/-- **The table of 084.** -/
def Table : Prop := Largest 7 1 ∧ (∀ n, n = 8 ∨ n = 9 → Largest n (1 / (3 * √5 - 5))) ∧ Largest 10 (1 / 2) ∧ ∀ n, 11 ≤ n → n ≤ 16 → Largest n 0

/-! ### 084b: pieces -/

section
variable {V ι : Type} [Fintype V]

/-- The rays of the piece `i`. -/
def part (x : V → E) (piece : V → ι) (i : ι) : {v // piece v = i} → E := fun v => x v

/-- Every base lies inside one piece. -/
def BasesInside (x : V → E) (piece : V → ι) : Prop := ∀ t, (orthGraph x).IsNClique 3 t → ∃ i, ∀ v ∈ t, piece v = i

/-- The family has no colouring. -/
def Uncolourable (x : V → E) : Prop := ¬∃ c, IsColouring (orthGraph x) c

open Classical in
/-- **The crossings**: the unordered pairs of rays at a right angle in different pieces. -/
noncomputable def crossings (x : V → E) (piece : V → ι) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => e ∈ (orthGraph x).edgeSet ∧ ¬(e.map piece).IsDiag

open Classical in
/-- The constant `r` works for the piece `i` taken alone. -/
def PieceWorks (x : V → E) (piece : V → ι) (i : ι) (r : ℝ) : Prop := Works (part x piece i) r

open Classical in
/-- The number of rays of the piece `i`. -/
noncomputable def size (piece : V → ι) (i : ι) : ℕ := Fintype.card {v // piece v = i}

/-- `s_i s_j` for a pair with ends in the pieces `i` and `j`. -/
def pairProduct (piece : V → ι) (s : ι → ℝ) (e : Sym2 V) : ℝ := Sym2.lift ⟨fun v w => s (piece v) * s (piece w), fun _ _ => mul_comm _ _⟩ e

end

/-- **084b, section 1**: the inequality (1), and it is strict if some crossing has `s_i s_j > 0`.  Any number of pieces; rays in no base are allowed. -/
def Coupling : Prop := ∀ (V ι : Type) [Fintype V] [Fintype ι] (x : V → E) (piece : V → ι) (s : ι → ℝ), RealRays x → BasesInside x piece → Uncolourable x →
  (∀ i, PieceWorks x piece i (s i)) → 45 ≤ ∑ e ∈ crossings x piece, (5 - 2 * pairProduct piece s e) ∧
  ((∃ e ∈ crossings x piece, 0 < pairProduct piece s e) → 45 < ∑ e ∈ crossings x piece, (5 - 2 * pairProduct piece s e))

/-- An uncolourable covered family in pieces of at most `n` rays, all bases inside the pieces, has at least `q` crossings. -/
def Needs (n q : ℕ) : Prop := ∀ (V ι : Type) [Fintype V] [Fintype ι] (x : V → E) (piece : V → ι), RealRays x → Covered (orthGraph x) → BasesInside x piece → Uncolourable x →
  (∀ i, size piece i ≤ n) → q ≤ (crossings x piece).card

/-- **The table of 084b.** -/
def PieceTable : Prop := Needs 7 16 ∧ Needs 9 11 ∧ Needs 10 11 ∧ Needs 16 9

/-! ### 084b, section 2: nine crossings -/

section
variable {V ι : Type} [Fintype V]

/-- The colourings that can have positive weight in a distribution with marginals `p`: the vertices of **the smallest face containing `p`**. -/
def usable (G : SimpleGraph V) (p : V → ℝ) : Set (Finset V) := {c | ∃ μ, Mix G μ p ∧ 0 < μ c}

/-- **`V_D`**: the linear space parallel to the smallest face containing the uniform point. -/
noncomputable def face (G : SimpleGraph V) : Submodule ℝ (V → ℝ) := vectorSpan ℝ (ind '' usable G fun _ => 1 / 3)

/-- `tr(H P_x)` for all rays `x`: the number `xᵀHx / |x|²`. -/
noncomputable def readings (x : V → E) : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] V → ℝ where
  toFun H v := (∑ i, ∑ j, H i j * (x v i * x v j)) / ‖x v‖ ^ 2
  map_add' H K := by ext v; simp only [Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]
  map_smul' r H := by ext v; simp only [Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

/-- The traceless symmetric matrices. -/
def sym0 : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {H | H.transpose = H ∧ H.trace = 0}
  add_mem' h k := ⟨by rw [Matrix.transpose_add, h.1, k.1], by rw [Matrix.trace_add, h.2, k.2, add_zero]⟩
  zero_mem' := ⟨Matrix.transpose_zero, Matrix.trace_zero _ _⟩
  smul_mem' r _ h := ⟨by rw [Matrix.transpose_smul, h.1], by rw [Matrix.trace_smul, h.2, smul_zero]⟩

/-- **`W_D`**: the traceless symmetric matrices whose readings lie in `V_D`. -/
noncomputable def variations (x : V → E) : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) := sym0 ⊓ (face (orthGraph x)).comap (readings x)

/-- **`d_D = 5 - dim W_D`** (`dim W_D ≤ 5`: `finrank_variations`). -/
noncomputable def defect (x : V → E) : ℕ := 5 - Module.finrank ℝ (variations x)

open Classical in
/-- The uniform point is attainable on the piece `i`. -/
def PieceUniform (x : V → E) (piece : V → ι) (i : ι) : Prop := Mixture (orthGraph (part x piece i)) fun _ => 1 / 3

open Classical in
/-- `d` for the piece `i`. -/
noncomputable def pieceDefect (x : V → E) (piece : V → ι) (i : ι) : ℕ := defect (part x piece i)

end

/-- **084b, section 2**: an uncolourable family in two pieces with nine crossings has `d_A + d_B ≥ 2`. -/
def NineCrossings : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (side : V → Fin 2), RealRays x → BasesInside x side → Uncolourable x → (∀ i, PieceUniform x side i) →
  (crossings x side).card = 9 → 2 ≤ pieceDefect x side 0 + pieceDefect x side 1

/-- **`d_D = 0` exactly when some positive `s` works on `D`**, if the uniform point is attainable. -/
def DefectZero : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RealRays x → Mixture (orthGraph x) (fun _ => 1 / 3) → (defect x = 0 ↔ ∃ s, 0 < s ∧ Works x s)

/-- Opposite a covered side of at most ten rays, at least two independent restrictions are needed. -/
def OppositeTen : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (side : V → Fin 2), RealRays x → Covered (orthGraph x) → BasesInside x side → Uncolourable x → PieceUniform x side 1 →
  size side 0 ≤ 10 → (crossings x side).card = 9 → 2 ≤ pieceDefect x side 1

end SphericalMixtures
