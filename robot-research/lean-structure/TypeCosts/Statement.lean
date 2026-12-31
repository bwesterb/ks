import Cutting.Statement
import ThreeSquares.Statement

/-!
# Costs of two-terminal types: definitions (math-model 057, 057b, 057c)

Definitions only.  From the earlier libraries: `E` is Euclidean 3-space; `IsRays x`: the vectors `x a` are nonzero and on different
lines; `orthGraph x`: two different rays are joined iff their vectors are orthogonal; `IsBase x t`: `t` consists of three rays,
pairwise at a right angle (a triangle of `orthGraph x`).

A *list* `F` is a finite set of bases, the required triples.  Only these must contain a 1; all right angles count.
The set `V` of rays may be infinite and may contain rays that lie in no base of `F`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace TypeCosts

section Graph
variable {W : Type*}

/-- A colouring of the list `F` of triples (`c` is the set of the 1s): no two joined points are 1, every triple of `F` has a 1. -/
structure Colours (G : SimpleGraph W) (F : Finset (Finset W)) (c : Set W) : Prop where
  indep : ∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b
  meets : ∀ t ∈ F, ∃ a ∈ t, a ∈ c

/-- Some colouring gives the values `p` and `q` to `u` and `v` (`true` = 1). -/
def Occurs (G : SimpleGraph W) (F : Finset (Finset W)) (u v : W) (p q : Bool) : Prop :=
  ∃ c, Colours G F c ∧ (u ∈ c ↔ p = true) ∧ (v ∈ c ↔ q = true)

/-- **The type** of `u, v` is exactly `T`: the pairs of values that extend to a colouring. -/
def HasType (G : SimpleGraph W) (F : Finset (Finset W)) (u v : W) (T : Finset (Bool × Bool)) : Prop :=
  ∀ p q, Occurs G F u v p q ↔ (p, q) ∈ T

/-- The type of the single point `u` is `{0}`: there are colourings, and `u` is 0 in all of them. -/
def ForcesZero (G : SimpleGraph W) (F : Finset (Finset W)) (u : W) : Prop := (∃ c, Colours G F c) ∧ ∀ c, Colours G F c → u ∉ c

/-- The type of the single point `u` is `{1}`: there are colourings, and `u` is 1 in all of them. -/
def ForcesOne (G : SimpleGraph W) (F : Finset (Finset W)) (u : W) : Prop := (∃ c, Colours G F c) ∧ ∀ c, Colours G F c → u ∈ c

/-- The type is empty: no colouring. -/
def NoColours (G : SimpleGraph W) (F : Finset (Finset W)) : Prop := ∀ c, ¬Colours G F c

open Classical in
/-- The rays that count: the terminals and the members of the triples. -/
noncomputable def rays (F : Finset (Finset W)) (u v : W) : Finset W := insert u (insert v (F.biUnion id))

open Classical in
/-- The **other pairs**: joined pairs of rays that count, in no triple of `F`. -/
noncomputable def extra (G : SimpleGraph W) (F : Finset (Finset W)) (u v : W) : Finset (Sym2 W) :=
  {e ∈ (rays F u v).sym2 | e ∈ G.edgeSet ∧ ∀ t ∈ F, e ∉ t.sym2}

/-- **`t` is forced by `r, s`** with output `z`: `t = {p, q, z}` contains neither `r` nor `s`; `r` is joined to `p`, `s` to `q`, and
neither to `z`. -/
structure Forced (G : SimpleGraph W) (r s : W) (t : Finset W) (p q z : W) : Prop where
  eq : ∀ w, w ∈ t ↔ w = p ∨ w = q ∨ w = z
  pq : p ≠ q
  pz : p ≠ z
  qz : q ≠ z
  r_out : r ∉ t
  s_out : s ∉ t
  rp : G.Adj r p
  sq : G.Adj s q
  rz : ¬G.Adj r z
  sz : ¬G.Adj s z

/-- **Clifton's gadget**: two triples without a common point, both forced by `r, s`, with joined outputs. -/
def Gadget (G : SimpleGraph W) (r s : W) (t₁ t₂ : Finset W) : Prop :=
  Disjoint t₁ t₂ ∧ ∃ p₁ q₁ z₁ p₂ q₂ z₂, Forced G r s t₁ p₁ q₁ z₁ ∧ Forced G r s t₂ p₂ q₂ z₂ ∧ G.Adj z₁ z₂

end Graph

/-- `|cos|` of the angle between two vectors: `|u·v|` for unit representatives. -/
noncomputable def overlap (u v : E) : ℝ := |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖)

/-- `F` is a **full** list for its rays: it contains every base that consists of rays that count. -/
def IsFull {V : Type} (x : V → E) (F : Finset (Finset V)) (u v : V) : Prop :=
  ∀ t, IsBase x t → t ⊆ rays F u v → t ∈ F

/-- An example: `m` bases on `n` rays that give exactly the type `T` at two rays `u, v`, not at a right angle; the list is full, and
there are `e` other pairs at a right angle. -/
structure IsExample {V : Type} (x : V → E) (F : Finset (Finset V)) (u v : V) (T : Finset (Bool × Bool)) (m n e : ℕ) : Prop where
  isRays : IsRays x
  base : ∀ t ∈ F, IsBase x t
  full : IsFull x F u v
  ne : u ≠ v
  notOrth : ⟪x u, x v⟫_ℝ ≠ 0
  type : HasType (orthGraph x) F u v T
  bases : F.card = m
  count : (rays F u v).card = n
  other : (extra (orthGraph x) F u v).card = e

/-- `m` is the least number of bases for the type `T` at two different rays that are not at a right angle.  (Any index type of rays;
the list need not be full.) -/
def LeastBases (T : Finset (Bool × Bool)) (m : ℕ) : Prop :=
  IsLeast {m | ∃ (V : Type) (x : V → E) (F : Finset (Finset V)) (u v : V), IsRays x ∧ (∀ t ∈ F, IsBase x t) ∧ u ≠ v ∧
    ⟪x u, x v⟫_ℝ ≠ 0 ∧ HasType (orthGraph x) F u v T ∧ F.card = m} m

/-! ### Costs (057c, section 2)

Each of the following is the set of the numbers of bases for which something is possible, over all finite lists of bases on all sets of
rays.  Listed costs: only the bases of the list must contain a 1. -/

/-- Numbers of bases that force a ray to 0.  The least one is `Z` of the text. -/
def ZeroCosts : Set ℕ := {m | ∃ (V : Type) (x : V → E) (F : Finset (Finset V)) (u : V), IsRays x ∧ (∀ t ∈ F, IsBase x t) ∧
  ForcesZero (orthGraph x) F u ∧ F.card = m}

/-- Numbers of bases that force a ray to 1 (`F` in the text) or have no colouring at all (`K` in the text): the least one is `min(F, K)`. -/
def OneOrNoneCosts : Set ℕ := {m | ∃ (V : Type) (x : V → E) (F : Finset (Finset V)), IsRays x ∧ (∀ t ∈ F, IsBase x t) ∧
  ((∃ u, ForcesOne (orthGraph x) F u) ∨ NoColours (orthGraph x) F) ∧ F.card = m}

/-- Numbers of bases with the type `T` at two rays of a base of the list. -/
def BasePairCosts (T : Finset (Bool × Bool)) : Set ℕ := {m | ∃ (V : Type) (x : V → E) (F : Finset (Finset V)) (u v : V), IsRays x ∧
  (∀ t ∈ F, IsBase x t) ∧ u ≠ v ∧ (∃ t ∈ F, u ∈ t ∧ v ∈ t) ∧ HasType (orthGraph x) F u v T ∧ F.card = m}

/-- Numbers of bases with the type `T` at two rays at a right angle. -/
def PerpCosts (T : Finset (Bool × Bool)) : Set ℕ := {m | ∃ (V : Type) (x : V → E) (F : Finset (Finset V)) (u v : V), IsRays x ∧
  (∀ t ∈ F, IsBase x t) ∧ (orthGraph x).Adj u v ∧ HasType (orthGraph x) F u v T ∧ F.card = m}

/-- A row of the last column of the table of 057c: a list of `m` bases on `n` rays with exactly the type `T` at `u, v` (one ray if
`u = v`) and `e` other pairs at a right angle.  `perp`: the two are at a right angle; `full`: the list is full. -/
structure IsRow {V : Type} (x : V → E) (F : Finset (Finset V)) (u v : V) (T : Finset (Bool × Bool)) (perp full : Prop) (m n e : ℕ) : Prop where
  isRays : IsRays x
  base : ∀ t ∈ F, IsBase x t
  type : HasType (orthGraph x) F u v T
  perp : (orthGraph x).Adj u v ↔ perp
  full : full → IsFull x F u v
  bases : F.card = m
  count : (rays F u v).card = n
  other : (extra (orthGraph x) F u v).card = e

/-- "A forced one needs `N` rays" (037b with `N = 23`): on fewer than `N` rays every ray is 0 in some colouring of all bases.  Only
ever a hypothesis here. -/
def ForcedOneNeeds (N : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (F : Finset (Finset V)) (u : V), IsRays x → (∀ t, t ∈ F ↔ IsBase x t) →
  (∀ c, Colours (orthGraph x) F c → u ∈ c) → N ≤ Fintype.card V

end TypeCosts
