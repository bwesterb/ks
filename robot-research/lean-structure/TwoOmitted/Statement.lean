import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Perm
import TriangleRules.Statement

/-!
# Two rays left out of a proper three-labelling: definitions (math-model 049zzp)

Source: `fields/049zzp-two-omitted-rays.md`.  Definitions only; theorems in `Main.lean`, controls in `Examples.lean`.

The vertices of `G` are the rays, its edges ALL the right angles between them; `B` is the list of required bases.  The only fact about
space that is used is `Family.thin`: two rays at a right angle have at most one common perpendicular.  It holds for every graph of
different rays in space (`family_of_rays`, Geometry.lean), so all theorems hold for rays.

`TriangleRules.GraphUncolourable G B`: every set of rays without a right angle misses some base of `B`.
-/

open Classical
open TriangleRules (GraphUncolourable)

namespace TwoOmitted

variable {V : Type} [Fintype V]

/-- The required bases are triples of pairwise joined vertices, and no edge of `G` lies in two triangles. -/
structure Family (G : SimpleGraph V) (B : Finset (Finset V)) : Prop where
  clique : ∀ t ∈ B, G.IsNClique 3 t
  thin : ∀ u v w w', G.Adj u v → G.Adj u w → G.Adj v w → G.Adj u w' → G.Adj v w' → w = w'

/-- `r`: the number of required bases through `u`.  A private ray has `r = 1`, an ordinary one `r = 2`. -/
noncomputable def mult (B : Finset (Finset V)) (u : V) : ℕ := {t ∈ B | u ∈ t}.card

/-- `u` and `v` have a common required basis. -/
def Common (B : Finset (Finset V)) (u v : V) : Prop := ∃ t ∈ B, u ∈ t ∧ v ∈ t

/-- **A KS colouring**: no two members at a right angle, and exactly one member in every required basis. -/
def IsKSColouring (G : SimpleGraph V) (B : Finset (Finset V)) (S : Set V) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v) ∧ ∀ t ∈ B, ∃! v, v ∈ t ∧ v ∈ S

/-! ### 1. Labels off two holes -/

/-- `c` gives different labels to joined rays other than the holes `x`, `y`.  (The values of `c` at the holes mean nothing.) -/
def Proper (G : SimpleGraph V) (c : V → Fin 3) (x y : V) : Prop :=
  ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v → c u ≠ c v

/-- The rays with the label `i`. -/
def cls (c : V → Fin 3) (x y : V) (i : Fin 3) : Set V := {v | v ≠ x ∧ v ≠ y ∧ c v = i}

/-- The label `i` fails at `t`: it is absent there. -/
def Fails (c : V → Fin 3) (x y : V) (t : Finset V) (i : Fin 3) : Prop := ∀ v ∈ t, v ∉ cls c x y i

/-- **Some class extends**: a class together with none, one or two of the holes is a KS colouring. -/
def Extends (G : SimpleGraph V) (B : Finset (Finset V)) (c : V → Fin 3) (x y : V) : Prop :=
  ∃ i, ∃ A : Set V, A ⊆ {x, y} ∧ IsKSColouring G B (cls c x y i ∪ A)

/-- The labels of the neighbours of `u`. -/
noncomputable def seen (G : SimpleGraph V) (c : V → Fin 3) (x y u : V) : Finset (Fin 3) := {i | ∃ v ∈ cls c x y i, G.Adj u v}

/-- The missing labels at the bases through `x` and not `y` (the wings of `x`), with multiplicity. -/
noncomputable def wings (B : Finset (Finset V)) (c : V → Fin 3) (x y : V) : Multiset (Fin 3) :=
  {t ∈ B | x ∈ t ∧ y ∉ t}.val.bind fun t => (Finset.univ.filter fun i => Fails c x y t i).val

/-- The labels that are present at the bases through both holes, with multiplicity. -/
noncomputable def third (B : Finset (Finset V)) (c : V → Fin 3) (x y : V) : Multiset (Fin 3) :=
  {t ∈ B | x ∈ t ∧ y ∈ t}.val.bind fun t => (Finset.univ.filter fun i => ¬Fails c x y t i).val

/-- A row of the table: the label of the third ray of a common basis (empty list: no common basis), the missing labels at the wings of `x`
and of `y`, the lower bounds for `m(x)`, `m(y)`.  The labels `a, b, c` are `0, 1, 2`. -/
structure Row where
  common : List (Fin 3)
  wingsX : List (Fin 3)
  wingsY : List (Fin 3)
  mx : ℕ
  my : ℕ

/-- **The six rows.**  `r(x)` is the number of entries of `common` and `wingsX`. -/
def rows : List Row :=
  [⟨[], [0], [1, 2], 1, 2⟩,
   ⟨[], [0, 0], [1, 2], 1, 2⟩,
   ⟨[], [0, 1], [0, 2], 1, 1⟩,
   ⟨[0], [], [0], 2, 3⟩,
   ⟨[0], [0], [0], 2, 2⟩,
   ⟨[0], [0], [1], 2, 2⟩]

/-- The labelling `c` off `x`, `y` is the row `R`, with the labels renamed by `π`. -/
def Fits (B : Finset (Finset V)) (c : V → Fin 3) (x y : V) (R : Row) (π : Equiv.Perm (Fin 3)) : Prop :=
  third B c x y = ↑(R.common.map π) ∧ wings B c x y = ↑(R.wingsX.map π) ∧ wings B c y x = ↑(R.wingsY.map π)

/-- What survives the test: every label fails somewhere and both holes see all three labels. -/
def Survives (G : SimpleGraph V) (B : Finset (Finset V)) (c : V → Fin 3) (x y : V) : Prop :=
  (∀ i, ∃ t ∈ B, Fails c x y t i) ∧ seen G c x y x = Finset.univ ∧ seen G c x y y = Finset.univ

/-! ### 2. Supporting bases -/

/-- The labelled neighbours of `u` that lie in a required basis avoiding `u`. -/
noncomputable def supported (G : SimpleGraph V) (B : Finset (Finset V)) (x y u : V) : Finset V :=
  {w | w ≠ x ∧ w ≠ y ∧ G.Adj u w ∧ ∃ t ∈ B, w ∈ t ∧ u ∉ t}

/-- **`m(u)`**, for the holes `x`, `y`. -/
noncomputable def mm (G : SimpleGraph V) (B : Finset (Finset V)) (x y u : V) : ℕ := (supported G B x y u).card

/-- Before labelling: the extra neighbours of `u` and its mates of multiplicity at least two. -/
noncomputable def early (G : SimpleGraph V) (B : Finset (Finset V)) (u : V) : Finset V :=
  {w | G.Adj u w ∧ (¬Common B u w ∨ 2 ≤ mult B w)}

/-! ### 3. Moving an ordinary hole -/

/-- **`C_p`**: the ordinary rays `h` such that a proper three-labelling exists when `p` and `h` are left out. -/
noncomputable def CC (G : SimpleGraph V) (B : Finset (Finset V)) (p : V) : Finset V := {h | mult B h = 2 ∧ ∃ c, Proper G c p h}

/-- The other rays in the required bases of `h`. -/
noncomputable def mates (B : Finset (Finset V)) (h : V) : Finset V := {v | v ≠ h ∧ Common B h v}

/-- **`μ_p(h)`**: the number of extra neighbours of `h` other than `p`. -/
noncomputable def extra (G : SimpleGraph V) (B : Finset (Finset V)) (p h : V) : ℕ := ({v | G.Adj h v ∧ v ≠ p ∧ ¬Common B h v} : Finset V).card

/-- Rays in at least three required bases (none in the flat case). -/
noncomputable def big (B : Finset (Finset V)) : Finset V := {v | 3 ≤ mult B v}

/-- `2`, and `3` if `p` and `h` have a common basis. -/
noncomputable def need (B : Finset (Finset V)) (p h : V) : ℕ := 2 + if Common B p h then 1 else 0

/-- `h` can be discarded from `S`: too few extra neighbours and mates in `S`; or, without a common basis and with no extra neighbour,
one of its bases has no mate in `S`. -/
def Discard (G : SimpleGraph V) (B : Finset (Finset V)) (p : V) (S : Finset V) (h : V) : Prop :=
  extra G B p h + (mates B h ∩ (S ∪ big B)).card < need B p h ∨
    (¬Common B p h ∧ extra G B p h = 0 ∧ ∃ t ∈ B, h ∈ t ∧ ∀ u ∈ t, u ≠ h → u ∉ S ∪ big B)

/-- The sets that can be reached: start with all ordinary rays, discard one ray at a time, in any order. -/
inductive Reached (G : SimpleGraph V) (B : Finset (Finset V)) (p : V) : Finset V → Prop
  | start : Reached G B p {h | mult B h = 2}
  | step (S : Finset V) (h : V) : Reached G B p S → h ∈ S → Discard G B p S h → Reached G B p (S.erase h)

/-! ### 4. A path or an odd cycle through the hole -/

/-- **The basis graph**: the vertices that matter are the required bases, two of them joined if they have a common ray. -/
def basisGraph (B : Finset (Finset V)) : SimpleGraph (Finset V) where
  Adj s t := s ≠ t ∧ s ∈ B ∧ t ∈ B ∧ ∃ u, u ∈ s ∧ u ∈ t
  symm := ⟨fun _ _ ⟨h, a, b, u, c, d⟩ => ⟨h.symm, b, a, u, d, c⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `e` is the edge of the ordinary ray `u`: its ends are the bases through `u`. -/
def EdgeOf (B : Finset (Finset V)) (u : V) (e : Sym2 (Finset V)) : Prop := ∀ t, t ∈ e ↔ t ∈ B ∧ u ∈ t

/-- An odd cycle of length at least five in the basis graph; `es` its edges. -/
def OddCycleRoute (B : Finset (Finset V)) (es : List (Sym2 (Finset V))) : Prop :=
  ∃ (t : Finset V) (w : (basisGraph B).Walk t t), w.IsCycle ∧ Odd w.length ∧ 5 ≤ w.length ∧ w.edges = es

/-- A simple path in the basis graph whose first and last edges belong to different rays `u`, `v` of `C_p` with an extra neighbour
other than `p`; `es` all its edges, `inner` those strictly between these two. -/
def PathRoute (G : SimpleGraph V) (B : Finset (Finset V)) (p : V) (es inner : List (Sym2 (Finset V))) : Prop :=
  ∃ (s t : Finset V) (w : (basisGraph B).Walk s t) (u v : V) (eu ev : Sym2 (Finset V)), w.IsPath ∧ u ≠ v ∧
    u ∈ CC G B p ∧ v ∈ CC G B p ∧ 0 < extra G B p u ∧ 0 < extra G B p v ∧ EdgeOf B u eu ∧ EdgeOf B v ev ∧
    w.edges = es ∧ es = eu :: inner ++ [ev]

/-- **The ray `h` lies on a route that also uses the ray `g`**: both on an odd cycle of length at least five; or both on a simple path
between two such terminal edges, with `h` strictly between them. -/
def RouteWith (G : SimpleGraph V) (B : Finset (Finset V)) (p h g : V) : Prop :=
  ∃ eh eg, EdgeOf B h eh ∧ EdgeOf B g eg ∧
    ((∃ es, OddCycleRoute B es ∧ eh ∈ es ∧ eg ∈ es) ∨ ∃ es inner, PathRoute G B p es inner ∧ eh ∈ inner ∧ eg ∈ es)

end TwoOmitted
