import EndPrices.Statement

/-!
# Four bow-ties and three loose bases: at most 37 extra right angles.  Definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 026b (`flat-winners/026b-no-38.md`), by
another model.  Proofs: `Linear.lean` (linear inequalities for numbers of rays), `Blocks.lean` (right angles
between pieces), `Local.lean` (the local count), `Rows.lean` (the two remaining rows), `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`; `ThreeLoose.Pieces x L W`: the rays are
the loose bases `L j` and the bow-ties `W i`, without common rays, and there are no other bases;
`ThreeLoose.numExtra G`: the number of extra right angles (`Partner G v u`: joined, without a common
neighbour); from `EndPrices`: `NoSquare G` (no ring of four), and for a vertex `v`
`kk G v = z + m + q`: shared mates + extra neighbours + shared extra neighbours.
-/

namespace AtMost37

open Classical TriangleRules
open EndPrices (NoSquare kk)
open ThreeLoose (numExtra)

/-- The 29 places: centre `c i` of bow-tie `i`, wing `w i h a` (`h`: which of its two bases), ray `l j a` of the
loose base `j`. -/
inductive P
  | c (i : Fin 4)
  | w (i : Fin 4) (h a : Fin 2)
  | l (j a : Fin 3)
  deriving DecidableEq, Fintype

/-- Two different places in a common base. -/
def Same : P → P → Prop
  | .c i, .w k _ _ => i = k
  | .w i _ _, .c k => i = k
  | .w i h a, .w k g b => i = k ∧ h = g ∧ a ≠ b
  | .l j a, .l k b => j = k ∧ a ≠ b
  | _, _ => False

/-- The five places of bow-tie `i`. -/
def inTie (i : Fin 4) : P → Prop
  | .c k => k = i
  | .w k _ _ => k = i
  | _ => False

/-- **All that is used of the system.**  `G` a graph on 29 vertices, `e` its places.  Joined = at a right
angle.  No ring of four; the triangles are the listed bases; at most three joined pairs between two different
bow-ties; and `k(v) + k(u) ≤ 7` for every extra pair. -/
structure Layout {V : Type} [Fintype V] (G : SimpleGraph V) (e : P ≃ V) : Prop where
  square : NoSquare G
  same : ∀ a b, Same a b → G.Adj (e a) (e b)
  only : ∀ a b d, G.Adj (e a) (e b) → G.Adj (e a) (e d) → G.Adj (e b) (e d) → Same a b
  ties : ∀ i k, i ≠ k → ({p | inTie i p.1 ∧ inTie k p.2 ∧ G.Adj (e p.1) (e p.2)} : Finset (P × P)).card ≤ 3
  pair : ∀ v u, Partner G v u → kk G v + kk G u ≤ 7

/-! ### Statements -/

/-- **Counting form**: no space, no colouring; only `Layout`. -/
def LayoutTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (e : P ≃ V), Layout G e → numExtra G ≤ 37

/-- **math-model 026b.**  A system without a colouring that consists of three loose bases and four
bow-ties (29 rays, 11 bases, all right angles and all bases counted) has at most 37 extra right angles. -/
def AtMost37Theorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), ThreeLoose.Pieces x L W →
      numExtra (orthGraph x) ≤ 37

/-- The same for a smallest system with 29 rays, 11 bases and exactly three loose bases; with the lower bound
32 of `SharedWinner`. -/
def AtMost37Smallest : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsSmallestKS x → Fintype.card V = 29 →
    ((orthGraph x).cliqueFinset 3).card = 11 →
    (Exchange.loose ((orthGraph x).cliqueFinset 3)).card = 3 →
      32 ≤ numExtra (orthGraph x) ∧ numExtra (orthGraph x) ≤ 37

/-- **Without "no colouring"**: it is enough that every extra pair leaves at least four of the eleven bases
untouched (no ray of the base at a right angle to one of the two). -/
def UntouchedTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), BowTies.IsRays x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), ThreeLoose.Pieces x L W →
      (∀ v u, Partner (orthGraph x) v u →
        4 ≤ ({t ∈ (orthGraph x).cliqueFinset 3 | ∀ w ∈ t, ¬(orthGraph x).Adj v w ∧ ¬(orthGraph x).Adj u w} :
          Finset (Finset V)).card) →
      numExtra (orthGraph x) ≤ 37

end AtMost37
