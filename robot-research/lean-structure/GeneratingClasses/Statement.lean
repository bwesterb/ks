import TwoExceptions.Main

/-!
# One missed base: the selection generates everything, or all but that base (math-model 107i)

Definitions only.  From earlier libraries: `OneCut.RayCritical x`, `orthGraph x`, `Cutting.bases x` (all bases), `OneFailure.IsOneFailure G S F` (`S` is independent and meets every base
except `F`), `OneFailure.mult` (number of bases through a ray), `SevenPairs.reached x S` (the closure of `S`), `UnreachedComponent.outside x S` (the rays not reached, `O`),
`TwoExceptions.JustF` (the exception of the text, in full), `TwoExceptions.Unsigned` (what sections 1 and 2 give for the graph with the two sides `R`, `O`, the pairs in `O` and the blockers).
-/

open TriangleRules OneCut OneFailure UnreachedComponent TwoExceptions

namespace GeneratingClasses

/-- **The sign equations can be solved**, with any signs between the rays of `S` (057zzaj). -/
def SignsFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (σ : V → V → ℤˣ) (D : V → V → V → ℤˣ), (∀ p q, σ p q = σ q p) ∧ (∀ p, σ p p = 1) ∧
    (∀ x y p, G.Adj x y → G.Adj x p → y ≠ p → D x p y = -D x y p) ∧
    (∀ x y p, G.Adj x y → G.Adj x p → G.Adj y p → D y p x = D x y p) ∧
    ∀ p x y q, G.Adj p x → G.Adj x y → G.Adj y q → p ≠ y → q ≠ x → σ p q = -(D x y p * D y x q)

/-- **Everything the searches of sections 4 to 6 may use**, a statement about a graph alone. -/
structure Outside {V : Type} (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V) : Prop extends Unsigned G S O F μ β where
  signs : SignsFree G
  six : 6 ≤ S.ncard
  multFour : ∀ v, OneFailure.mult G v ≤ 4
  seven : ∀ a b c, Base G a b c → OneFailure.mult G a + OneFailure.mult G b + OneFailure.mult G c ≤ 7
  five : ∀ a b, G.Adj a b → (∀ c, ¬Base G a b c) → OneFailure.mult G a + OneFailure.mult G b ≤ 5

/-- **The searches of 107i**: no graph on at most thirty vertices with at most fourteen triangles has the two sides, every member of `S` selectable, and the stated number of vertices in `O`. -/
structure Runs : Prop where
  /-- section 3, rows 10 and 11: only the tests of section 3 are used -/
  eleven : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Fintype.card V ≤ 30 → (triangles G).ncard ≤ 14 →
    Unsigned G S O F μ β → SignsFree G → Selectable G S O F β → O.ncard ≠ 10 ∧ O.ncard ≠ 11
  /-- section 4 -/
  twelve : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Fintype.card V ≤ 30 → (triangles G).ncard ≤ 14 →
    Outside G S O F μ β → Selectable G S O F β → O.ncard ≠ 12
  /-- section 5 -/
  fourteen : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Fintype.card V ≤ 30 → (triangles G).ncard ≤ 14 →
    Outside G S O F μ β → Selectable G S O F β → O.ncard ≠ 13 ∧ O.ncard ≠ 14
  /-- section 6 -/
  large : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Fintype.card V ≤ 30 → (triangles G).ncard ≤ 14 →
    Outside G S O F μ β → Selectable G S O F β → ¬15 ≤ O.ncard

/-- The 45 right angles of the system of 091; the forced zero is 22. -/
def edges091 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 8), (0, 18), (1, 4), (1, 9), (1, 10), (1, 18), (2, 3), (2, 6), (2, 8), (2, 19), (3, 11), (3, 12), (3, 15), (3, 16), (3, 19), (4, 5), (4, 6), (4, 20), (5, 11), (5, 14),
   (5, 20), (6, 7), (6, 21), (7, 9), (7, 12), (7, 21), (8, 13), (8, 14), (9, 10), (9, 13), (9, 15), (10, 17), (11, 12), (13, 14), (13, 15), (14, 16), (14, 17), (16, 17), (16, 21), (18, 22),
   (19, 22), (20, 22), (21, 22)]

def adj091 (i j : Fin 23) : Bool := edges091.contains (i.1, j.1) || edges091.contains (j.1, i.1)

/-- **091m, part 1**: on at most 23 rays, at most ten bases missing `v`: if `v` is zero in every colouring, the right angles are exactly those of 091. -/
def NinetyOne : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (v : Y), Cutting.IsRays y → Fintype.card Y ≤ 23 → (∀ F : Finset (Finset Y), (∀ t ∈ F, Exchange.IsBase y t ∧ v ∉ t) → F.card ≤ 10) →
    (∀ c, ColoursOn (orthGraph y) Set.univ c → v ∉ c) → ∃ e : Fin 23 ≃ Y, e 22 = v ∧ ∀ i j, (orthGraph y).Adj (e i) (e j) ↔ adj091 i j = true

/-- What `S` with one ray of `F` generates (064) rests on these (037b, 059c and its parts). -/
structure Generation : Prop where
  zeroRule : LinearRelations.ForcedZeroRule
  placement : SevenPairs.NoPlacement
  eight : EightPairs.NoSigns 14
  nine : TenDetermine.NineSearch

/-- **The earlier theorems that are used**, each as its own text states it (for the sizes needed). -/
structure Cited : Prop extends Generation where
  /-- 093: a forced one needs 25 rays -/
  wings : ForcedOne.OneNeeds 25
  /-- 091m, part 1 -/
  ninetyOne : NinetyOne
  /-- 064zzh: an independent set that misses just one base has six members -/
  sixForOne : ∀ (V : Type) [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V), IsKS x → IsOneFailure (orthGraph x) S F → 6 ≤ S.ncard
  /-- 056ay -/
  tenOff : ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ v, mult (orthGraph x) v + 10 ≤ (Cutting.bases x).card
  /-- 057zj: at least eight bases are disjoint from a base; that is this bound, since two bases share at most one ray -/
  eightOff : ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V ≤ 30 → ∀ a b c, Base (orthGraph x) a b c →
    mult (orthGraph x) a + mult (orthGraph x) b + mult (orthGraph x) c + 6 ≤ (Cutting.bases x).card
  /-- 092e: nine from fourteen bases on -/
  nineOff : ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V ≤ 30 → 14 ≤ (Cutting.bases x).card → ∀ a b c, Base (orthGraph x) a b c →
    mult (orthGraph x) a + mult (orthGraph x) b + mult (orthGraph x) c + 7 ≤ (Cutting.bases x).card
  /-- 092f: a right angle in no base -/
  extraPair : ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ a b, (orthGraph x).Adj a b → (∀ c, ¬Base (orthGraph x) a b c) →
    mult (orthGraph x) a + mult (orthGraph x) b + 9 ≤ (Cutting.bases x).card

end GeneratingClasses
