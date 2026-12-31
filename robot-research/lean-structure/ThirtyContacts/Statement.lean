import SignField.FrameSigns
import TwoMoreLines.Statement

/-!
# At most thirty contacts between nine bases: definitions and statements (math-model 056bp21)

Definitions and statements (as `Prop`s) only.  Theorems: `Signs.lean` (section 2), `Count.lean` (section 1), `Exact.lean` (section 4, the two contradictions), `Main.lean`; controls:
`Examples.lean`; axioms: `Ax.lean`.
From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles between the rays `x v`); `SignField.rows f` (the matrix with rows `f 0, f 1, f 2`);
`TwoMoreLines.ContactBound k N` (`k` disjoint bases without an external triangle have at most `N` contacts).
-/

open scoped InnerProductSpace
open TriangleRules

namespace ThirtyContacts

/-! ### Section 2: signs as bits -/

/-- The **sign bit**: negative means one. -/
noncomputable def bit (r : ℝ) : ZMod 2 := if r < 0 then 1 else 0

/-- **Unit vectors on real rays**, one for each label: different labels are on different lines; `G` contains only right angles (perhaps not all of them); each `t b` is an ordered base. -/
structure Rays {V B : Type*} (G : SimpleGraph V) (t : B → Fin 3 → V) (x : V → E) : Prop where
  unit : ∀ v, ‖x v‖ = 1
  lines : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  right : ∀ v w, G.Adj v w → ⟪x v, x w⟫_ℝ = 0
  base : ∀ b k l, k ≠ l → G.Adj (t b k) (t b l)

/-- **All sign equations of section 2** for a graph `G` with ordered bases `t`: `σ v w` is the bit of the dot product of `v` and `w`, `ω b` the bit of the orientation of the base `b`.
In the four equations of a contact, the bases are `(i, a, u) = (t b p, t b (p+1), t b (p+2))` and `(j, c, d) = (t b' q, t b' (q+1), t b' (q+2))`, cyclically ordered, without a common ray, and
`i`, `j` are joined.  (If `G` has no four-cycle and each of its triangles is a base, no `σ v w` with `v`, `w` joined occurs.) -/
structure SignEquations {V B : Type*} (G : SimpleGraph V) (t : B → Fin 3 → V) (σ : V → V → ZMod 2) (ω : B → ZMod 2) : Prop where
  symm : ∀ v w, σ v w = σ w v
  self : ∀ v, σ v v = 0
  /-- Rows `i`, `a` of the transition matrix. -/
  row : ∀ b b', (∀ k l, t b k ≠ t b' l) → ∀ p q, G.Adj (t b p) (t b' q) →
    σ (t b (p + 1)) (t b' (q + 1)) + σ (t b (p + 1)) (t b' (q + 2)) + σ (t b p) (t b' (q + 1)) + σ (t b p) (t b' (q + 2)) = 1
  /-- Rows `i`, `u`. -/
  row' : ∀ b b', (∀ k l, t b k ≠ t b' l) → ∀ p q, G.Adj (t b p) (t b' q) →
    σ (t b (p + 2)) (t b' (q + 1)) + σ (t b (p + 2)) (t b' (q + 2)) + σ (t b p) (t b' (q + 1)) + σ (t b p) (t b' (q + 2)) = 1
  /-- Columns `j`, `c`. -/
  column : ∀ b b', (∀ k l, t b k ≠ t b' l) → ∀ p q, G.Adj (t b p) (t b' q) →
    σ (t b (p + 1)) (t b' (q + 1)) + σ (t b (p + 2)) (t b' (q + 1)) + σ (t b (p + 1)) (t b' q) + σ (t b (p + 2)) (t b' q) = 1
  /-- The determinant (cofactor at `u`, `d`). -/
  cofactor : ∀ b b', (∀ k l, t b k ≠ t b' l) → ∀ p q, G.Adj (t b p) (t b' q) →
    ω b + ω b' + σ (t b p) (t b' (q + 1)) + σ (t b (p + 1)) (t b' q) + σ (t b (p + 2)) (t b' (q + 2)) = 1
  /-- Paths `w - i - j - v` with a known common normal `n` of `i`, `j`. -/
  normal : ∀ i j n w v, G.Adj i j → G.Adj i n → G.Adj j n → G.Adj w i → G.Adj v j → w ≠ j → v ≠ i → σ w v + σ w n + σ v n = 0
  /-- Paths `w - i - j - v` and `a - i - j - d`: no normal is needed. -/
  path : ∀ i j w v a d, G.Adj i j → G.Adj w i → G.Adj v j → G.Adj a i → G.Adj d j → w ≠ j → a ≠ j → v ≠ i → d ≠ i → σ w v + σ w d + σ a v + σ a d = 0

/-! ### Section 1: exactly nine bases -/

section nine
variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Exactly nine bases** `b k` in the graph `G` of all right angles: they are different triangles, cover all rays, every triangle is one of them, and two different rays have at most one common
neighbour. -/
structure Nine (G : SimpleGraph V) (b : Fin 9 → Finset V) : Prop where
  card : ∀ k, (b k).card = 3
  base : ∀ k, ∀ v ∈ b k, ∀ w ∈ b k, v ≠ w → G.Adj v w
  inj : Function.Injective b
  cover : ∀ v, ∃ k, v ∈ b k
  all : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → ∃ k, b k = {u, v, w}
  square : ∀ u v w z, u ≠ v → G.Adj u w → G.Adj v w → G.Adj u z → G.Adj v z → w = z

open Classical in
/-- `a(v)`: the number of bases through `v`. -/
noncomputable def mult (b : Fin 9 → Finset V) (v : V) : ℕ := (Finset.univ.filter fun k => v ∈ b k).card

open Classical in
/-- The **witnesses** of the pair `u`, `v`: the pairs of disjoint bases `(k, l)`, `u` in the first and `v` in the second. -/
noncomputable def witnesses (b : Fin 9 → Finset V) (u v : V) : Finset (Fin 9 × Fin 9) := Finset.univ.filter fun p => u ∈ b p.1 ∧ v ∈ b p.2 ∧ Disjoint (b p.1) (b p.2)

/-- A **contact**: a right angle witnessed across disjoint bases. -/
def IsContact (G : SimpleGraph V) (b : Fin 9 → Finset V) (u v : V) : Prop := G.Adj u v ∧ ∃ k l, u ∈ b k ∧ v ∈ b l ∧ Disjoint (b k) (b l)

/-- The contacts as a graph; each pair is one edge. -/
def contactGraph (G : SimpleGraph V) (b : Fin 9 → Finset V) : SimpleGraph V where
  Adj := IsContact G b
  symm := ⟨fun _ _ ⟨h, k, l, h1, h2, h3⟩ => ⟨h.symm, l, k, h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

open Classical in
/-- **`E`**: the number of contacts, each pair of rays counted once. -/
noncomputable def numContacts (G : SimpleGraph V) (b : Fin 9 → Finset V) : ℕ := (contactGraph G b).edgeFinset.card

/-- The bases `k` and `l` have a contact. -/
def Touching (G : SimpleGraph V) (b : Fin 9 → Finset V) (k l : Fin 9) : Prop := Disjoint (b k) (b l) ∧ ∃ u ∈ b k, ∃ v ∈ b l, G.Adj u v

open Classical in
/-- **`I`**: pairs of bases with a common ray. -/
noncomputable def numMeeting (b : Fin 9 → Finset V) : ℕ := (Finset.univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ ¬Disjoint (b p.1) (b p.2)).card

open Classical in
/-- **`J`**: pairs of disjoint bases without a contact. -/
noncomputable def numMisses (G : SimpleGraph V) (b : Fin 9 → Finset V) : ℕ := (Finset.univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ Disjoint (b p.1) (b p.2) ∧ ¬Touching G b p.1 p.2).card

open Classical in
/-- **`2D`**: twice the number of witnesses beyond one for each contact (the sum is over both orders of the two rays). -/
noncomputable def twiceExcess (G : SimpleGraph V) (b : Fin 9 → Finset V) : ℕ := ∑ p ∈ Finset.univ.filter fun p : V × V => IsContact G b p.1 p.2, ((witnesses b p.1 p.2).card - 1)

/-- A base all of whose rays are in a second base. -/
def ThreeRepeats (b : Fin 9 → Finset V) : Prop := ∃ k, ∀ v ∈ b k, 2 ≤ mult b v

open Classical in
/-- **The bounds for seven and eight disjoint bases** (056bp16, section 1) for one system: seven disjoint bases miss at least one contact, eight at least three, and with equality every further base has
a contact with at most five of the old bases. -/
def OldBounds (G : SimpleGraph V) (b : Fin 9 → Finset V) : Prop :=
  ∀ S : Finset (Fin 9), (∀ k ∈ S, ∀ l ∈ S, k ≠ l → Disjoint (b k) (b l)) → ∀ m, (S.card = 7 ∧ m = 1 ∨ S.card = 8 ∧ m = 3) →
    m ≤ ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ ¬Touching G b p.1 p.2).card ∧
    (((S ×ˢ S).filter fun p => p.1 < p.2 ∧ ¬Touching G b p.1 p.2).card = m → ∀ k ∉ S, (S.filter fun l => Touching G b k l).card ≤ 5)

end nine

/-! ### The two graphs of section 4 -/

/-- The rays 0, 1, 2 and 8, 9, 10 are bases, 1 is at a right angle to 8, and `L` lists further right angles.  `r` numbers rays from 0 to 25. -/
def HasGraph {V : Type} (G : SimpleGraph V) (r : Fin 26 → V) (L : List (Fin 26 × Fin 26)) : Prop :=
  Function.Injective r ∧ ∀ p ∈ [(1, 0), (1, 2), (0, 2), (8, 9), (8, 10), (9, 10), (1, 8)] ++ L, G.Adj (r p.1) (r p.2)

/-- The right angles used in the first graph (`dense_exact.py`). -/
def first : List (Fin 26 × Fin 26) :=
  [(3, 0), (3, 9), (4, 0), (4, 3), (24, 10), (24, 4), (23, 2), (23, 24), (25, 24), (25, 23), (7, 0), (7, 25), (22, 9), (22, 25), (5, 10), (5, 7), (20, 2), (20, 22), (21, 4), (21, 20), (6, 7),
    (6, 20), (21, 22), (6, 5)]

/-- The right angles used in the second graph. -/
def second : List (Fin 26 × Fin 26) :=
  [(3, 0), (3, 9), (4, 0), (4, 3), (21, 10), (21, 4), (20, 2), (20, 21), (5, 8), (5, 20), (7, 0), (7, 5), (25, 9), (25, 7), (23, 2), (23, 25), (24, 4), (24, 25), (24, 23)]

/-! ### The computer results that are hypotheses -/

/-- **The bounds for seven and eight disjoint bases** hold for real rays (057f, 057h, 057k as recalled in 056bp16, section 1).  They are stated for bases without an external triangle, so a base
of three repeats is excluded here. -/
def SevenEight : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (b : Fin 9 → Finset V), (∀ v, x v ≠ 0) → (∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) → Nine (orthGraph x) b →
  ¬ThreeRepeats b → OldBounds (orthGraph x) b

/-- **The search of section 3** (`dense_layouts.py`, `dense_many.cpp`), about graphs only: nine bases on at most 25 vertices, at least 30 contacts, no base of three repeats, the bounds for seven and
eight disjoint bases: for some order of the rays in each base (the program: increasing numbers) the sign equations of section 2 have no solution. -/
def ManyRepeats : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (b : Fin 9 → Finset V), Nine G b →
  Fintype.card V ≤ 25 → 30 ≤ numContacts G b → ¬ThreeRepeats b → OldBounds G b →
  ∃ t : Fin 9 → Fin 3 → V, (∀ k, Finset.univ.image (t k) = b k) ∧ ∀ σ ω, ¬SignEquations G t σ ω

/-- **The search of section 4** (`open_repeat.py`, `dense_one.cpp`), about real rays: nine bases on 26 rays with at least 30 contacts contain one of the two graphs. -/
def OneRepeat : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (b : Fin 9 → Finset V), (∀ v, x v ≠ 0) → (∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) → Nine (orthGraph x) b →
  Fintype.card V = 26 → 30 ≤ numContacts (orthGraph x) b → ∃ r, HasGraph (orthGraph x) r first ∨ HasGraph (orthGraph x) r second

/-- **056bp21, the bound**: nine bases of real rays have at most 30 contacts, and 30 only if they are disjoint, that is, on 27 rays. -/
def AtMostThirty : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (b : Fin 9 → Finset V), (∀ v, x v ≠ 0) → (∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) → Nine (orthGraph x) b →
  numContacts (orthGraph x) b ≤ 30 ∧ (numContacts (orthGraph x) b = 30 → Fintype.card V = 27 ∧ ∀ k l, k ≠ l → Disjoint (b k) (b l))

end ThirtyContacts
