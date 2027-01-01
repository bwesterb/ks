import BalancedCuts.Statement
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Acyclic colouring of the contact graph: definitions and statements (math-model 056bp46)

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  No statement needs a hypothesis from a computer.
From `BowTies`: `E` is Euclidean 3-space, `IsRays x`: the vectors `x v` are nonzero and on different lines (`V` may be infinite), `Orth x u v`: the rays `u`, `v` are at a right angle.
A **base** is a set of three rays; a **list** is a finite set `F` of bases.  Perpendicular pairs are counted in both orders where a set of ordered pairs is used; this is said there.
-/

open scoped Classical
open TriangleRules BowTies

namespace AcyclicContacts

variable {V : Type}

/-- Three rays, pairwise at right angles. -/
def IsBasis (x : V → E) (P : Finset V) : Prop := P.card = 3 ∧ ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Orth x u v

/-- **A contact**: two disjoint bases with a right angle across them. -/
def Contact (x : V → E) (P Q : Finset V) : Prop := Disjoint P Q ∧ ∃ u ∈ P, ∃ v ∈ Q, Orth x u v

/-! ### Section 1 -/

/-- **Representatives**: the edges of `G` are contacts in the list, and no right angle is the witness of two of them (so for each right angle at most one of its contacts is chosen, in any way). -/
structure Represents (x : V → E) (F : Finset (Finset V)) (G : SimpleGraph (Finset V)) : Prop where
  contact : ∀ P Q, G.Adj P Q → P ∈ F ∧ Q ∈ F ∧ Contact x P Q
  once : ∀ P Q P' Q', G.Adj P Q → G.Adj P' Q' → ∀ u v, u ∈ P → v ∈ Q → u ∈ P' → v ∈ Q' → Orth x u v → P = P' ∧ Q = Q'

/-- **The graph theorem**: any one ray `m P` of each base is an acyclic colouring: different at the ends of an edge, and no cycle on the bases with two given marks. -/
def AcyclicColouring : Prop := ∀ (V : Type) (x : V → E) (F : Finset (Finset V)) (G : SimpleGraph (Finset V)) (m : Finset V → V), IsRays x → (∀ P ∈ F, IsBasis x P) → Represents x F G → (∀ P ∈ F, m P ∈ P) →
  (∀ P Q, G.Adj P Q → m P ≠ m Q) ∧ ∀ a b, (G.induce {P | P ∈ F ∧ (m P = a ∨ m P = b)}).IsAcyclic

/-- The right angles that witness contacts between `X` and `Y`, first ray in a base of `X`, second in a base of `Y`. -/
noncomputable def across (x : V → E) (X Y : Finset (Finset V)) : Finset (V × V) :=
  (X.biUnion id ×ˢ Y.biUnion id).filter fun e => ∃ P ∈ X, ∃ Q ∈ Y, Disjoint P Q ∧ e.1 ∈ P ∧ e.2 ∈ Q ∧ Orth x e.1 e.2

/-- **`E`**: the right angles, as unordered pairs, that witness a contact in the list. -/
noncomputable def witnesses (x : V → E) (F : Finset (Finset V)) : Finset (Sym2 V) := (across x F F).image fun e => s(e.1, e.2)

/-- `C` meets every base of the list. -/
def Hits (F : Finset (Finset V)) (C : Finset V) : Prop := ∀ P ∈ F, ∃ a ∈ C, a ∈ P

/-- **(1)**: `E ≤ (τ - 1) T - τ (τ - 1) / 2`, for a smallest hitting set `C`, `τ = |C|`. -/
def HittingBound : Prop := ∀ (V : Type) (x : V → E) (F : Finset (Finset V)) (C : Finset V), IsRays x → (∀ P ∈ F, IsBasis x P) → Hits F C → (∀ C', Hits F C' → C.card ≤ C'.card) →
  (witnesses x F).card + C.card.choose 2 ≤ (C.card - 1) * F.card

/-! ### Section 2 -/

/-- The bases of `X` with a ray at a right angle to `b`.  For bases on `a`, with `a`, `b` not at a right angle, this is the base through the common normal of `a` and `b`, if it is listed. -/
noncomputable def exceptional (x : V → E) (b : V) (X : Finset (Finset V)) : Finset (Finset V) := X.filter fun P => ∃ h ∈ P, Orth x h b

/-- The contacts between `X` and `Y`. -/
noncomputable def contacts (x : V → E) (X Y : Finset (Finset V)) : Finset (Finset V × Finset V) := (X ×ˢ Y).filter fun e => Contact x e.1 e.2

/-- `P(a, b) = min (2a, 2b, a + b - 1)`. -/
def cap (a b : ℕ) : ℕ := min (2 * a) (min (2 * b) (a + b - 1))

/-- `X` are bases on `a`, `Y` bases on `b`, and `a`, `b` are different and not at a right angle. -/
structure TwoStars (x : V → E) (a b : V) (X Y : Finset (Finset V)) : Prop where
  rays : IsRays x
  ne : a ≠ b
  oblique : ¬Orth x a b
  left : ∀ P ∈ X, IsBasis x P ∧ a ∈ P
  right : ∀ Q ∈ Y, IsBasis x Q ∧ b ∈ Q

/-- **The capacities**: `J ≤ P(A, B) + ε B + ε' A` and `E ≤ P(A, B) + ε [B > 0] + ε' [A > 0]`, with `ε, ε' ≤ 1` the numbers of exceptional bases and `A`, `B` the numbers of the others. -/
def Capacities : Prop := ∀ (V : Type) (x : V → E) (a b : V) (X Y : Finset (Finset V)), TwoStars x a b X Y → ∀ A B e e', e = (exceptional x b X).card → e' = (exceptional x a Y).card → A + e = X.card → B + e' = Y.card →
  e ≤ 1 ∧ e' ≤ 1 ∧ (contacts x X Y).card ≤ cap A B + e * B + e' * A ∧ (across x X Y).card ≤ cap A B + e * min 1 B + e' * min 1 A

/-- **They are sharp** for all sizes `A ≥ B ≥ 1` and all `ε, ε' ≤ 1`, both at once (for `A < B` exchange the stars). -/
def Sharp : Prop := ∀ A B e e' : ℕ, 1 ≤ B → B ≤ A → e ≤ 1 → e' ≤ 1 → ∃ (V : Type) (x : V → E) (a b : V) (X Y : Finset (Finset V)), TwoStars x a b X Y ∧ (exceptional x b X).card = e ∧ (exceptional x a Y).card = e' ∧
  X.card = A + e ∧ Y.card = B + e' ∧ (contacts x X Y).card = cap A B + e * B + e' * A ∧ (across x X Y).card = cap A B + e + e'

/-! ### Section 3 -/

/-- `r u`: the number of listed bases with `u`. -/
noncomputable def mult (F : Finset (Finset V)) (u : V) : ℤ := (F.filter fun P => u ∈ P).card
/-- `c u`: 1 for a selected ray. -/
noncomputable def sel (C : Finset V) (u : V) : ℤ := if u ∈ C then 1 else 0
/-- `q P`: the number of selected rays in `P`. -/
noncomputable def inside (C P : Finset V) : ℤ := (P ∩ C).card
/-- `z u`: the sum of `q P - c u` over the listed bases `P` with `u`. -/
noncomputable def shared (F : Finset (Finset V)) (C : Finset V) (u : V) : ℤ := ∑ P ∈ F.filter fun P => u ∈ P, (inside C P - sel C u)
/-- `w u = z u + c u`. -/
noncomputable def weight (F : Finset (Finset V)) (C : Finset V) (u : V) : ℤ := shared F C u + sel C u
/-- The rays of the list. -/
noncomputable def allRays (F : Finset (Finset V)) : Finset V := F.biUnion id
/-- The listed perpendicular pairs, in both orders. -/
noncomputable def listed (F : Finset (Finset V)) : Finset (V × V) := (allRays F ×ˢ allRays F).filter fun e => e.1 ≠ e.2 ∧ ∃ P ∈ F, e.1 ∈ P ∧ e.2 ∈ P
/-- The extra perpendicular pairs, in both orders: two rays of the list at a right angle and in no common listed base. -/
noncomputable def extra (x : V → E) (F : Finset (Finset V)) : Finset (V × V) := (allRays F ×ˢ allRays F).filter fun e => Orth x e.1 e.2 ∧ ¬∃ P ∈ F, e.1 ∈ P ∧ e.2 ∈ P

/-- **(2), the weighted bound**, multiplied by two, so that all sums over pairs are over ordered pairs: `C` is a set of rays that are each in at least two listed bases. -/
def WeightedBound : Prop := ∀ (V : Type) (x : V → E) (F : Finset (Finset V)) (C : Finset V), IsRays x → (∀ P ∈ F, IsBasis x P) → (∀ a ∈ C, 2 ≤ mult F a) →
  ∑ e ∈ extra x F, (weight F C e.1 * weight F C e.2 + (mult F e.1 + mult F e.2 - 2) * (sel C e.1 * sel C e.2))
    ≤ 2 * ((C.card - 1) * ∑ a ∈ C, mult F a) - C.card * (C.card - 1)
      - ∑ e ∈ (listed F).filter fun e => e.1 ∈ C ∧ e.2 ∈ C, (mult F e.1 + mult F e.2 - 3)
      - 2 * ∑ h ∈ allRays F, shared F C h * (shared F C h - 1)
      - ∑ P ∈ F, ∑ e ∈ (P ×ˢ P).filter fun e => e.1 ≠ e.2, (weight F C e.1 - inside C P) * (weight F C e.2 - inside C P)

end AcyclicContacts
