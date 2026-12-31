import StrongLinks.Main

/-!
# No complete seven through 31 rays: definitions and statements (math-model 056bp37)

Definitions and statements (as `Prop`s) only.  Theorems: `Fixed.lean` (section 1), `Outside.lean` (section 2), `Colour.lean` (sections 4 and 5), `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.
From other libraries: `E` (Euclidean 3-space); `orthGraph x`: all right angles between the rays `x v`; `IsKS x`: nonzero vectors on different lines without a colouring (every orthogonal triple counts as a
base); `RealRays x`: nonzero, on different lines; `SevenContacts x e`: seven disjoint bases `e i` with all 21 contacts; `StrongLinks.Exactly x e full`: they have exactly the right angles of the table of
056bp23; `rayOf e : Fin 21 → V`: the 21 old rays, number `3 i + a` is `e i a`; `NoSquare G`: two vertices have at most one common neighbour; `fullPal`: the 24 colourings of the old rays,
`picked e (fullPal c)`: the old rays that the colouring `c` selects; `OnePattern` (056bp23) and `SphereSeven` (056bp26): earlier computer results, hypotheses here.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace CompleteSeven

/-! ### 1. Outside rays and their supports -/

section
variable {V : Type} (G : SimpleGraph V) (old : Fin 21 → V)

/-- `v` is an **outside** ray: none of the 21 old ones. -/
def Outside (v : V) : Prop := ∀ i, v ≠ old i

/-- **The support**: the (numbers of the) old rays at a right angle to `v`. -/
noncomputable def sup (v : V) : Finset (Fin 21) := univ.filter fun i => G.Adj v (old i)

/-- An **anchor**: an outside ray that completes two old rays to a base. -/
def Anchor (v : V) : Prop := Outside old v ∧ ∃ i j, i ∈ sup G old v ∧ j ∈ sup G old v ∧ G.Adj (old i) (old j)

/-- A **mixed edge**: two outside rays in a base with one old ray. -/
def Mixed (u v : V) : Prop := Outside old u ∧ Outside old v ∧ G.Adj u v ∧ ∃ i, i ∈ sup G old u ∧ i ∈ sup G old v

/-- **Fixed**: at least two old rays in the support, so the ray is one of finitely many (the set `D` of the text). -/
def Fixed (v : V) : Prop := Outside old v ∧ 2 ≤ (sup G old v).card

/-- `v` lies in a base of three outside rays. -/
def InTriangle (v : V) : Prop := Outside old v ∧ ∃ u w, Outside old u ∧ Outside old w ∧ G.Adj v u ∧ G.Adj v w ∧ G.Adj u w

variable [Fintype V]

/-- The number of outside rays at a right angle to `v`: its degree in the outside graph `H`. -/
noncomputable def outDeg (v : V) : ℕ := (univ.filter fun u => Outside old u ∧ G.Adj v u).card

/-- The number of mixed edges at `v`. -/
noncomputable def mixedDeg (v : V) : ℕ := (univ.filter fun u => Mixed G old v u).card

/-- The anchors, `S` in the text. -/
noncomputable def anchors : Finset V := univ.filter (Anchor G old)
/-- The mixed edges, `M` in the text. -/
noncomputable def mixedEdges : Finset (Finset V) := univ.filter fun D => ∃ u v, D = {u, v} ∧ Mixed G old u v
/-- The bases of three outside rays. -/
noncomputable def triangles : Finset (Finset V) := univ.filter fun D => G.IsNClique 3 D ∧ ∀ v ∈ D, Outside old v
/-- The bases that use an outside ray. -/
noncomputable def newBases : Finset (Finset V) := univ.filter fun D => G.IsNClique 3 D ∧ ∃ v ∈ D, Outside old v

/-- **The outside graphs that are generated** (section 2): the properties used by `seven_outside.cpp` and `outside_graphs.hpp`.  All of them are proved for a smallest system (`marked` in `Main.lean`). -/
structure MarkedGraph : Prop where
  square : NoSquare G
  /-- every outside ray is in a base -/
  cover : ∀ v, Outside old v → Anchor G old v ∨ (∃ u, Mixed G old v u) ∨ InTriangle G old v
  /-- and has at least three right angles -/
  degree : ∀ v, Outside old v → 3 ≤ (sup G old v).card + outDeg G old v
  /-- at least six bases use outside rays -/
  six : 6 ≤ (anchors G old).card + (mixedEdges G old).card + (triangles G old).card
  sup_le : ∀ v, Outside old v → (sup G old v).card ≤ 3
  anchor_two : ∀ v, Anchor G old v → (sup G old v).card = 2
  anchor_mixed : ∀ v, Anchor G old v → ∀ u, ¬Mixed G old v u
  mixed_triangle : ∀ u v, Mixed G old u v → ∀ w, Outside old w → G.Adj u w → ¬G.Adj v w
  mixed_le : ∀ v, mixedDeg G old v ≤ (sup G old v).card
  /-- vertices of degree one or with two mixed edges are fixed -/
  forced : ∀ v, Outside old v → outDeg G old v ≤ 1 ∨ 2 ≤ mixedDeg G old v → Fixed G old v
  threes : (univ.filter fun v => Outside old v ∧ (sup G old v).card = 3).card ≤ 3
  fixed_two : ∀ v, Fixed G old v → (univ.filter fun u => Fixed G old u ∧ G.Adj v u).card ≤ 2
  fixed_mixed : ∀ v, Fixed G old v → (univ.filter fun u => Fixed G old u ∧ Mixed G old v u).card ≤ 1
  isolated : ∀ v, Anchor G old v ∨ Outside old v ∧ (sup G old v).card = 3 → ∀ u, Fixed G old u → ¬G.Adj v u
  two_anchors : ∀ v u w, Outside old v → Anchor G old u → Anchor G old w → u ≠ w → G.Adj v u → G.Adj v w →
    sup G old v = ∅ ∧ ∀ z, Anchor G old z → G.Adj v z → z = u ∨ z = w

end

/-! ### 2. The colour test -/

/-- **A successful test** (sections 4 and 5) for the selection `c` of old rays.  `D`: the outside rays with an assigned support; `H ⊆ D`: those among them that hide it, a single unknown old ray; `I`: the outside
rays selected.  Nothing is asked about the support of a ray outside `D` or in `H`. -/
structure Test {V : Type} (G : SimpleGraph V) (old : Fin 21 → V) (c : Set V) (D H I : Set V) : Prop where
  assigned : ∀ v ∈ D, Outside old v
  anchor_mem : ∀ v, Anchor G old v → v ∈ D
  ready : ∀ u v, Mixed G old u v → u ∈ D ∨ v ∈ D
  hidden : ∀ v ∈ H, v ∈ D ∧ (sup G old v).card = 1 ∧ ¬InTriangle G old v
  sub : I ⊆ D
  independent : Independent G I
  /-- every base of three outside rays is hit -/
  triangle : ∀ u v w, Outside old u → Outside old v → Outside old w → G.Adj u v → G.Adj u w → G.Adj v w → u ∈ I ∨ v ∈ I ∨ w ∈ I
  /-- 1. the known support of a selected ray has colour zero -/
  zero : ∀ v ∈ I, v ∉ H → ∀ i ∈ sup G old v, old i ∉ c
  /-- 2. at an omitted anchor the old pair has a selected member -/
  anchor : ∀ v, Anchor G old v → v ∉ I → ∀ i ∈ sup G old v, ∀ j ∈ sup G old v, G.Adj (old i) (old j) → old i ∈ c ∨ old j ∈ c
  /-- a mixed edge with a hidden end is hit outside -/
  hit : ∀ u v, Mixed G old u v → u ∈ H → u ∈ I ∨ v ∈ I
  /-- 3. at a missed mixed edge the common old ray is selected; if only one end is assigned, all old rays of its support -/
  missed : ∀ u v, Mixed G old u v → u ∉ I → v ∉ I → u ∈ D → ∀ i ∈ sup G old u, (v ∈ D → i ∈ sup G old v) → old i ∈ c

/-! ### 3. The computer result and the theorem -/

/-- **What `outside_supports.cpp` shows**, with its input from `seven_outside.py` and `seven_outside.cpp` (349,434 marked graphs, no case unresolved), and the only new hypothesis: for real rays with at most ten
outside ones and the properties of the marked graphs, one of the 24 old colourings passes the test for some partial assignment.  (The program works with necessary conditions for real rays: coordinates modulo a
prime, intervals for squared cosines.) -/
def Enumeration : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (e : Fin 7 → Fin 3 → V), RealRays x → Exactly x e full → Fintype.card V ≤ 31 → MarkedGraph (orthGraph x) (rayOf e) →
  ∃ c D H I, Test (orthGraph x) (rayOf e) (picked e (fullPal c)) D H I

/-- **056bp37**: no system without a colouring on at most 31 rays contains seven disjoint bases with all 21 contacts. -/
def NoCompleteSeven : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 31 → ¬∃ e, SevenContacts x e

/-- **Its consequence**: any seven different bases have at most 20 pairs that are disjoint and in contact. -/
def AtMostTwenty : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 31 → ∀ e : Fin 7 → Fin 3 → V, Bases x e → (touching x e).card ≤ 20

end CompleteSeven
