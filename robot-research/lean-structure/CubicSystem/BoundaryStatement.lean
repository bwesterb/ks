import Smallest.Reduction

/-!
# Deleting a base: the four states of a removed ray (math-model 056b, sections 1 and 2), definitions

`G` is a graph (right angles), `T` a set of listed bases (sets of vertices), `b : ι → V` the rays of one of them, `B = range b`.
In the text `ι` has three elements.  Nothing is assumed finite.  A colouring is the set `c` of vertices with value 1.
-/

namespace Boundary

variable {V ι : Type}

/-- `c` is a colouring for the bases `T`: no two joined members, a member in every base of `T`. -/
structure Col (G : SimpleGraph V) (T : Set (Set V)) (c : Set V) : Prop where
  indep : ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w
  hit : ∀ t ∈ T, ∃ v ∈ t, v ∈ c

/-- `c` is a colouring after deleting the vertices `S` together with every base that contains one of them. -/
structure ColOff (G : SimpleGraph V) (T : Set (Set V)) (S : Set V) (c : Set V) : Prop where
  off : ∀ v ∈ c, v ∉ S
  indep : ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w
  hit : ∀ t ∈ T, (∀ v ∈ t, v ∉ S) → ∃ v ∈ t, v ∈ c

/-- What is used of the base `b`: it is listed, its rays are different; the members of a listed base are pairwise joined; a
listed base with two of the rays of `b` is `b` (true for bases of 3-space, `frame_of_rays`). -/
structure Frame (G : SimpleGraph V) (T : Set (Set V)) (b : ι → V) : Prop where
  inj : Function.Injective b
  mem : Set.range b ∈ T
  clique : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → G.Adj v w
  single : ∀ t ∈ T, ∀ i j, i ≠ j → b i ∈ t → b j ∈ t → t = Set.range b

/-- A neighbour of `b i` has value 1 ("`N_i` has a selection"). -/
def Sel (G : SimpleGraph V) (b : ι → V) (c : Set V) (i : ι) : Prop := ∃ v ∈ c, G.Adj (b i) v

/-- Every other listed base through `b i` has a member with value 1 ("every listed pair at `i` is hit"). -/
def Hit (T : Set (Set V)) (b : ι → V) (c : Set V) (i : ι) : Prop := ∀ t ∈ T, b i ∈ t → t ≠ Set.range b → ∃ v ∈ t, v ∈ c

/-- `b i` lies in another listed base (`k_i > 0`).  Otherwise it is private. -/
def Shared (T : Set (Set V)) (b : ι → V) (i : ι) : Prop := ∃ t ∈ T, b i ∈ t ∧ t ≠ Set.range b

/-- The four states. -/
inductive St | F | O | Z | D
  deriving DecidableEq

instance : Fintype St := ⟨{.F, .O, .Z, .D}, by intro x; cases x <;> simp⟩

open Classical in
/-- The state of the removed ray `b i` for the colouring `c` of the other rays. -/
noncomputable def state (G : SimpleGraph V) (T : Set (Set V)) (b : ι → V) (c : Set V) (i : ι) : St :=
  if Sel G b c i then (if Hit T b c i then .Z else .D) else if Shared T b i then .O else .F

/-- A row of states that does not extend: some `D`, or two `O`, or only `Z`. -/
def Blocked (r : ι → St) : Prop := (∃ i, r i = .D) ∨ (∃ i j, i ≠ j ∧ r i = .O ∧ r j = .O) ∨ ∀ i, r i = .Z

/-- No colouring. -/
def Uncol (G : SimpleGraph V) (T : Set (Set V)) : Prop := ∀ c, ¬Col G T c

/-- The type: the rows of all colourings of the rays outside `b`. -/
def rows (G : SimpleGraph V) (T : Set (Set V)) (b : ι → V) : Set (ι → St) :=
  {r | ∃ c, ColOff G T (Set.range b) c ∧ r = state G T b c}

/-- The requirement to hit `b` is essential: a colouring exists when it is dropped; all right angles stay. -/
def Essential (G : SimpleGraph V) (T : Set (Set V)) (b : ι → V) : Prop := ∃ c, Col G (T \ {Set.range b}) c

/-- Every single vertex is needed: deleting it (and its bases) gives a colouring. -/
def VertexNeeded (G : SimpleGraph V) (T : Set (Set V)) : Prop := ∀ v, ∃ c, ColOff G T {v} c

/-- Clean: exactly one other listed base goes through `b i`, and all neighbours of `b i` outside `b` lie in it. -/
def Clean (G : SimpleGraph V) (T : Set (Set V)) (b : ι → V) (i : ι) : Prop :=
  ∃ t, (∀ t' ∈ T, b i ∈ t' ∧ t' ≠ Set.range b ↔ t' = t) ∧ t ∈ T ∧ ∀ v, v ∉ Set.range b → G.Adj (b i) v → v ∈ t

end Boundary
