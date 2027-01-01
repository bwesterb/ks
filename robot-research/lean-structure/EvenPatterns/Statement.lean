import ListedSigns.Statement
import IntegralRank.Statement
import TwoPartitions.Statement

/-!
# The even patterns through 31 rays from complete lists of graphs: definitions and statements

Definitions and statements (as `Prop`s) only.  Texts: math-model 057zzam sections 2 to 4, 057zzas section 1, 057zzau sections 1 to 4.
Those searches say two things: *every even family contains one of these graphs*, and *these graphs do not fit in space, except the patterns*.  The second half is proved here by the kernel.
What stays a hypothesis, `Lists`, is about finite sets only: no vectors, no signs.

From other libraries.  `EvenBases`: `mult`, `used`, `EvenFamily x T` (`T` is a nonempty list of bases of the rays `x`, every ray in an even number of them), `IsPattern T` (copy of the 18 bases on 27 rays),
`OnePattern`, `NoFourfold` (hypotheses there).  `ListedSigns`: `frameGraph T` (the right angles that the triples of `T` ask for), `Found n m L G` (one of the graphs of the list `L`, with `n` vertices, is
in `G`), `Complete 30 3`, `Complete 31 2` (the two lists of 057zzap).  `IntegralRank`: `IsDodecahedral T`, `TwoPartitions T`, `Twenties` (hypothesis there), `RealRelations`, `BinaryRank`.
`TwoPartitions`: `all k` (six candidates), `pattern : Fin 3 → Fin 6` (which of them are I, II, III), `SixCandidates` (hypothesis there).  `ModularRank`: `EqualAbs` (hypothesis there).
-/

open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used EvenFamily)
open ListedSigns (frameGraph Found)

namespace EvenPatterns

section
variable {V : Type} [DecidableEq V]

/-- **What the generator `even_duals.cpp` lists**, in terms of points: `t` triples, every point in exactly two of them or in none, and no two different points with two common neighbours in `frameGraph T`.
(The graph with the triples as vertices is cubic; the last condition says that it has no circle of length two, three or four.) -/
structure TwiceFamily (t : ℕ) (T : Finset (Finset V)) : Prop where
  three : ∀ s ∈ T, s.card = 3
  card : T.card = t
  mult : ∀ v ∈ used T, mult T v = 2
  square : ∀ a b c d, a ≠ b → c ≠ d → ¬((frameGraph T).Adj a c ∧ (frameGraph T).Adj b c ∧ (frameGraph T).Adj a d ∧ (frameGraph T).Adj b d)

/-- `T` is a copy of the candidate `k` of 057zzas (there may be further rays, but no further base in `T`). -/
def IsCandidate (T : Finset (Finset V)) (k : Fin 6) : Prop := ∃ f : Fin 30 → V, Function.Injective f ∧ T = (TwoPartitions.all k).image (Finset.image f)

end

/-- The six lists: graph6 strings given by their digits, for 15, 18, 21, 24, 27 and 30 rays (1, 2, 9, 49, 455 and 5,783 graphs). -/
structure Six where
  l15 : List (List ℕ)
  l18 : List (List ℕ)
  l21 : List (List ℕ)
  l24 : List (List ℕ)
  l27 : List (List ℕ)
  l30 : List (List ℕ)

/-- **The hypothesis that is left**: the lists are complete.  A statement about finite sets only: *the connected cubic graphs of girth at least five with 10, 12, 14, 16, 18, 20 vertices are those of the lists*.
Every list of `2n/3` triples on `n` points as in `TwiceFamily` contains a graph of the list; for 20 triples it may be one of the list for 10 triples, because the family may have two parts of 10. -/
structure Lists (L : Six) : Prop where
  ten : ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), TwiceFamily 10 T → Found 15 18 L.l15 (frameGraph T)
  twelve : ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), TwiceFamily 12 T → Found 18 26 L.l18 (frameGraph T)
  fourteen : ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), TwiceFamily 14 T → Found 21 35 L.l21 (frameGraph T)
  sixteen : ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), TwiceFamily 16 T → Found 24 46 L.l24 (frameGraph T)
  eighteen : ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), TwiceFamily 18 T → Found 27 59 L.l27 (frameGraph T)
  twenty : ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), TwiceFamily 20 T → Found 30 73 L.l30 (frameGraph T) ∨ Found 15 18 L.l15 (frameGraph T)

/-! ### The statements -/

/-- **057zzau, sections 2 to 4**: twenty bases, every ray in two: pattern I, II or III, or the dodecahedron. -/
def FourAtThirty : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → EvenFamily x T → T.card = 20 → (∀ v ∈ used T, mult T v = 2) →
  (∃ n, IsCandidate T (TwoPartitions.pattern n)) ∨ IntegralRank.IsDodecahedral T

/-- **057zzau, the theorem**: an even family on at most 31 real rays is one of five patterns. -/
def FivePatterns : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → EvenFamily x T → (used T).card ≤ 31 →
  EvenBases.IsPattern T ∨ (∃ n, IsCandidate T (TwoPartitions.pattern n)) ∨ IntegralRank.IsDodecahedral T

end EvenPatterns
