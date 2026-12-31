import AtMost36.Statement

/-!
# Two incidence types of eleven bases on 29 rays: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 056i (`base-types/056i-two-pairs-of-centres.md`) and 056h,
section 1 (`base-types/056h-four-centre-path.md`), by another model.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: a Kochen-Specker system: nonzero vectors on different lines
without a colouring; `orthGraph x`: the graph of ALL right angles between the rays; `bases G`: the triangles of `G`, so
`bases (orthGraph x)` are ALL bases of the system; `IsShared G v`: `v` lies in at least two bases (a *centre*);
`numExtra G` (`E` in the text): the number of right angles in no base; `mm G v` (`m`), `zz G v` (`z`): the numbers of right
angles at `v` in no base, and of centres among the mates of `v`; `EndpointCaps.lines`: the seven lines of `flat11.txt`,
counted from 0; `FlatFits.IsCopyOf C 29 L`: the family `C` is a renamed copy of the listed triples of `0, …, 28`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoMoreLines

open EndPrices

/-! ### 1. The bound on contacts of disjoint bases (057f, 057i) -/

/-- **`k` disjoint bases without an external triangle.**  `e i 0, e i 1, e i 2` are the rays of the base `i`. -/
structure DisjointBases {k : ℕ} (e : Fin k → Fin 3 → E) : Prop where
  ne_zero : ∀ i a, e i a ≠ 0
  /-- Each base consists of three rays at right angles. -/
  base : ∀ i a b, a ≠ b → ⟪e i a, e i b⟫_ℝ = 0
  /-- No ray of one base is on the same line as a ray of another one. -/
  disjoint : ∀ i j, i ≠ j → ∀ a b, ∀ r : ℝ, e j b ≠ r • e i a
  /-- **No external triangle**: three rays from three different bases are not pairwise at right angles. -/
  noTriangle : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ a b c,
    ¬(⟪e i a, e j b⟫_ℝ = 0 ∧ ⟪e i a, e l c⟫_ℝ = 0 ∧ ⟪e j b, e l c⟫_ℝ = 0)

/-- The number of *contacts*: pairs of bases with a right angle between them. -/
noncomputable def contacts {k : ℕ} (e : Fin k → Fin 3 → E) : ℕ :=
  ({p | p.1 < p.2 ∧ ∃ a b, ⟪e p.1 a, e p.2 b⟫_ℝ = 0} : Finset (Fin k × Fin k)).card

/-- **At most `N` contacts between `k` disjoint bases without an external triangle.**  The two statements used, each as an
explicit hypothesis, are `ContactBound 9 32` (057f, section 4) and `ContactBound 9 30` (057i); both rest on computations. -/
def ContactBound (k N : ℕ) : Prop := ∀ e : Fin k → Fin 3 → E, DisjointBases e → contacts e ≤ N

/-! ### 2. The systems and the two structures -/

section
variable {V : Type} [Fintype V]

/-- **An uncolourable system covered by exactly eleven bases**: every ray lies in a base; all bases count. -/
structure Covered11 (x : V → E) : Prop where
  ks : IsKS x
  covered : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t
  eleven : (bases (orthGraph x)).card = 11

/-- **The graph of the centres**: two centres are joined if they lie in a common base. -/
noncomputable def centreGraph (x : V → E) : SimpleGraph {v : V // IsShared (orthGraph x) v} where
  Adj u v := u ≠ v ∧ ∃ t ∈ bases (orthGraph x), u.1 ∈ t ∧ v.1 ∈ t
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ k => ⟨k.1, k.2.2, k.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two disjoint edges: `0 - 1` and `2 - 3`. -/
def twoEdges : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3)}

/-- A path of length three: `0 - 1 - 2 - 3`. -/
def path4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)}

end

/-! ### 3. The statements -/

/-- **056i**: the graph of the centres is not two disjoint edges.  (The number of rays, 29, follows.) -/
def NoTwoPairs : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Covered11 x → IsEmpty (centreGraph x ≃g twoEdges)

/-- **056h**: the graph of the centres is not a path of length three.  (The number of rays, 29, follows.) -/
def NoPath : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Covered11 x → IsEmpty (centreGraph x ≃g path4)

/-- **The same for the incidence lists**: no Kochen-Specker system on 29 rays has as its bases exactly the triples of line 3
or of line 5 of `flat11.txt` (up to names). -/
def NoLines : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V = 29 →
    ¬FlatFits.IsCopyOf (bases (orthGraph x)) 29 (EndpointCaps.lines.getD 2 []) ∧
    ¬FlatFits.IsCopyOf (bases (orthGraph x)) 29 (EndpointCaps.lines.getD 4 [])

end TwoMoreLines
