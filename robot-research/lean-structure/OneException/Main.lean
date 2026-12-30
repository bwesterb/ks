import OneException.Lists
import OneException.Omit

/-!
# One exceptional shared ray: main theorems

Math-model 041b.  No hypothesis is left open.  The statements are the `Prop`s of `Statement.lean`:

* `basesMatter : BasesMatter` (section 1), `Repair.lean`
* `thirtyRays : ThirtyRays` (section 2), `Count.lean`
* `oddCycle : OddCycle`, `twoExtraOrCycle : TwoExtraOrCycle`, `twoExtraBipartite : TwoExtraBipartite`, `twoExtra_29`, `Lists.lean`
* `equalityCase : EqualityCase` (section 3), `Equality.lean`
* `omission : Omission`, `equalitySizes : EqualitySizes` (section 4), `Omit.lean`

Here: four consequences.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree

namespace OneException
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V}

/-- The main theorem without an upper bound on the number of rays: at least 30. -/
theorem at_least_thirty (S : Setup x T h) (i : ExposedIndependent (ordGraph h) T)
    (i' : ExposedIndependent (ordGraph h) (unmarked T h)) : 30 ≤ (Partial.raysOf T).card := by
  by_contra hlt
  have := (thirtyRays x T h S i i' (by omega)).1
  omega

/-- **The main theorem for a bipartite graph `G`** (in particular for a forest): `f` gives the side of a base. -/
theorem thirty_of_bipartite (S : Setup x T h) (f : Finset V → Bool)
    (hf : ∀ A ∈ T, ∀ B ∈ T, (ordGraph h).Adj A B → f A ≠ f B) (hn : (Partial.raysOf T).card ≤ 30) :
    (Partial.raysOf T).card = 30 ∧ 3 ≤ (marked T h).card := by
  have key : ∀ U ⊆ T, ExposedIndependent (ordGraph h) U := fun U hU => by
    by_contra e
    obtain ⟨_, p, _, ho, _, hs⟩ := S.odd_cycle_of hU e
    exact Nat.not_even_iff_odd.2 ho ((parity (H := ordGraph h) (U := T) hf p fun z hz => hU (hs z hz).1).1 rfl)
  exact thirtyRays x T h S (key T subset_rfl) (key _ unmarked_sub) hn

/-- On at most 31 rays the exceptional ray `h` is there: it lies in two bases and has a further neighbour (math-model 041). -/
theorem exception_extra (S : Setup x T h) (hn : (Partial.raysOf T).card ≤ 31) : IsExtra x T h := by
  obtain ⟨A, hA, B, hB, n, v, vA, vB, C, hC, w, hw, -, e, wA, wB⟩ :=
    shared_five TenRequired.colourPrice x T S.rays S.base hn S.minimal.1
  have : v = h := by
    by_contra hv
    exact (S.only A hA B hB n v hv vA vB C hC w hw e).elim wA wB
  subst this
  exact ⟨A, hA, B, hB, n, vA, vB, C, hC, w, hw, e, wA, wB⟩

/-- **Bipartite lists, in degrees**: at most 30 rays, every ray in at most two bases, the graph of bases bipartite, no colouring:
two different rays lie in two bases each and have degree at least five. -/
theorem two_degree_five [Fintype V] (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (hu : SevenCaps.Uncolourable x T)
    (hn : (Partial.raysOf T).card ≤ 30) (h2 : ∀ v, (marked T v).card ≤ 2) (hf : Bipartite T) :
    ∃ v w, v ≠ w ∧ (marked T v).card = 2 ∧ (marked T w).card = 2 ∧ 5 ≤ degree x v ∧ 5 ≤ degree x w := by
  obtain ⟨v, w, n, h3, h4⟩ := twoExtraBipartite x T hx hT hu hn h2 hf
  have h5 := five_le_degree hx hT h3
  have h6 := five_le_degree hx hT h4
  exact ⟨v, w, n, le_antisymm (h2 v) h5.1, le_antisymm (h2 w) h6.1, h5.2, h6.2⟩

end OneException
