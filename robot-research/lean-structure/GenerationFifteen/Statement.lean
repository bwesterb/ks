import GeneratingClasses.Main
import ManyMisses.Generating

/-!
# Generation from one missed base through fifteen bases (math-model 107zzf): statements

Names as in M610 (107i): `reached x S`: the closure of `S`; `outside x S`: the rays not reached, `O`; `JustF`: the exception of the text in full; `Unsigned`: what 107i, sections 1 and 2, gives for the graph with the two sides
`R`, `O`, the pairs in `O` and the blockers `β`; `SignsFree`: the sign equations can be solved.
-/

open TriangleRules OneCut OneFailure UnreachedComponent TwoExceptions GeneratingClasses
open SevenPairs (reached)

namespace GenerationFifteen

/-- The bases inside `R`. -/
def within {V : Type} (G : SimpleGraph V) (O : Set V) : Set (Finset V) := {t | G.IsNClique 3 t ∧ ∀ v ∈ t, v ∉ O}

/-- **Section 1**: every ray of `S` that lies in a base of `R` can be selected in a colouring of `R ∪ F`. -/
def SelectableIn {V : Type} (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (β : V → V) : Prop :=
  ∀ s ∈ S, (∃ t ∈ within G O, s ∈ t) → ∃ c, ColoursOn G Oᶜ c ∧ s ∈ c ∧ ∃ i, β (F i) ∉ c

/-- **What the searches may use at fifteen bases**, a statement about a graph alone. -/
structure Outside15 {V : Type} (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V) : Prop extends Unsigned G S O F μ β where
  order : Nat.card V ≤ 30
  fifteen : (triangles G).ncard = 15
  signs : SignsFree G
  six : 6 ≤ S.ncard
  multFour : ∀ v, OneFailure.mult G v ≤ 4
  base_sum : ∀ a b c, Base G a b c → OneFailure.mult G a + OneFailure.mult G b + OneFailure.mult G c ≤ 8
  pair : ∀ a b, G.Adj a b → (∀ c, ¬Base G a b c) → OneFailure.mult G a + OneFailure.mult G b ≤ 6

/-- **The searches of 107zzf**: no graph on at most thirty vertices with fifteen triangles has the two sides and the stated number of vertices in `O`. -/
structure Runs15 : Prop where
  /-- sections 2 and 3, orders 10 and 11: at `q = 4` (ten bases in `R`) only the rays of `S` in a base of `R` are known to be selectable, otherwise all -/
  eleven : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Outside15 G S O F μ β → SelectableIn G S O F β →
    ((within G O).ncard ≤ 9 → Selectable G S O F β) → O.ncard ≠ 10 ∧ O.ncard ≠ 11
  /-- section 4 -/
  twelve : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Outside15 G S O F μ β → Selectable G S O F β → O.ncard ≠ 12
  /-- section 3 -/
  fourteen : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Outside15 G S O F μ β → Selectable G S O F β → O.ncard ≠ 13 ∧ O.ncard ≠ 14
  /-- section 4, fifteen and more -/
  large : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Outside15 G S O F μ β → Selectable G S O F β → ¬15 ≤ O.ncard

/-- **The earlier theorems used at fifteen bases**: 091m (multiplicity at most four) and 092 (nine bases avoid a frame), in the forms needed. -/
structure Cited15 : Prop where
  four : ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V ≤ 30 → (Cutting.bases x).card = 15 → ∀ v, mult (orthGraph x) v ≤ 4
  present : ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V ≤ 30 → (Cutting.bases x).card = 15 → ∀ a b c, Base (orthGraph x) a b c →
    mult (orthGraph x) a + mult (orthGraph x) b + mult (orthGraph x) c ≤ 8
  absent : ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V ≤ 30 → (Cutting.bases x).card = 15 → ∀ a b, (orthGraph x).Adj a b → (∀ c, ¬Base (orthGraph x) a b c) →
    mult (orthGraph x) a + mult (orthGraph x) b ≤ 6

/-- **The theorem of 107zzf.** -/
def Theorem107zzf : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V), RayCritical x → Fintype.card V ≤ 30 → (Cutting.bases x).card ≤ 15 → IsOneFailure (orthGraph x) S F →
  reached x S = Set.univ ∨ JustF x S F

end GenerationFifteen
