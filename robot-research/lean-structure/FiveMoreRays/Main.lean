import FiveMoreRays.Consequences
import FiveMoreRays.Systems
import FiveMoreRays.RunA
import FiveMoreRays.RunB
import FiveMoreRays.RunC
import FiveMoreRays.RunD

/-!
# Five more rays still cannot force a one: main theorems (math-model 051h and 051i)

`five_A`, `five_B`, `five_C`, `five_D`: no hypothesis; the finite search runs in the kernel.  The consequences use the
enumerations at 15, 16 and 17 active rays (`Searches`, done outside Lean), and those of 051i also the uniqueness claim of 051f.
-/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive ThreeOnAPlane

namespace FiveMoreRays

open Machine

/-- **Theorem of 051h, first system.**  The twenty rays with a forced 0 (051e) and at most five more real rays: every ray, old or
new, is 0 in some colouring of all rays. -/
theorem five_A : StaysFree 5 20 ex :=
  stays_of_checks dataOKA syOKA startOKA nonsq2 (posA _) (Machine.sameA _)
    (fun _ _ _ _ hl ha => twoPairs_of syOKA pairsOKA hl.1 ha) searchA

/-- **Theorem of 051h, second system**: the same for the twenty rays that forbid 00 on two of them (051c). -/
theorem five_B : StaysFree 5 20 TwoZeros.vec20 :=
  stays_of_checks dataOKB syOKB startOKB nonsq2 (posB _) (Machine.sameB _)
    (fun _ _ _ _ hl ha => twoPairs_of syOKB pairsOKB hl.1 ha) searchB

/-- **Theorem of 051i, three marked rays**: the same for the twenty rays over `ℚ(√5)` with three rays of a plane that cannot all be 0. -/
theorem five_C : StaysFree 5 20 exB :=
  stays_of_checks dataOKC syOKC startOKC nonsq5 (posC _) (Machine.sameC _)
    (fun _ _ _ _ hl ha => twoPairs_of syOKC pairsOKC hl.1 ha) searchC

/-- **Theorem of 051i, five marked rays**: the same for the 21 rays over `ℚ(√13)`, up to order 26. -/
theorem five_D : StaysFree 5 21 FiveOnAPlane.ex13 :=
  stays_of_checks dataOKD syOKD startOKD nonsq13 (posD _) (Machine.sameD _)
    (fun _ _ _ _ hl ha => twoPairs_of syOKD pairsOKD hl.1 ha) searchD

section
variable {Y : Type} [Fintype Y] {y : Y → E} (hy : IsRays y)
include hy

/-- **051h as stated, first system**: a set `T` of twenty rays that forces a 0, and at most five more rays: every ray can be 0. -/
theorem forced_zero_extends (hs : Searches) (hc : Fintype.card Y ≤ 25) {T : Set Y} (hT : T.ncard ≤ 20) {v : Y} (hv : v ∈ T)
    (hf : ForcedIn y T v) (u : Y) : ∃ c, IsColouring y Set.univ c ∧ u ∉ c := by
  by_contra hno
  push Not at hno
  exact not_forced_twenty hy hno five_A hs hc hT hv hf

variable {u : Y} (hu : ForcedOne.AlwaysOne y u)
include hu

/-- **051h, consequence**: at most 25 rays with a forced one do not force a 0 on any twenty (or fewer) of them. -/
theorem no_zero_on_twenty (hs : Searches) (hc : Fintype.card Y ≤ 25) {T : Set Y} (hT : T.ncard ≤ 20) {v : Y} (hv : v ∈ T) :
    ¬ForcedIn y T v := not_forced_twenty hy hu five_A hs hc hT hv

/-- **051i, consequence** (if 051f holds): nor on any 21 of them. -/
theorem no_zero_on_twentyone (hs : Searches) (h2 : OnlyOneTwoZeros) (hc : Fintype.card Y ≤ 25) {T : Set Y} (hT : T.ncard ≤ 21) {v : Y}
    (hv : v ∈ T) : ¬ForcedIn y T v := not_forced_twentyone hy hu five_A five_B five_C hs h2 hc hT hv

/-- **051i, consequence** (if 051f holds): a neighbour of a forced one is forced to 0 by all rays, but only by at least 22. -/
theorem neighbours_need_22 (hs : Searches) (h2 : OnlyOneTwoZeros) (hc : Fintype.card Y ≤ 25) {v : Y} (ho : Orth y v u) :
    ForcedIn y Set.univ v ∧ ∀ T : Set Y, v ∈ T → ForcedIn y T v → 22 ≤ T.ncard :=
  neighbour_needs hy hu five_A five_B five_C hs h2 hc ho

/-- **051i, an arbitrary plane** (if 051f holds): at most 24 rays with a forced one; on any twenty of them all rays in a plane can be 0
together, whether or not the normal `n` is a ray. -/
theorem planes_stay_free (hs : Searches) (h2 : OnlyOneTwoZeros) (hc : Fintype.card Y ≤ 24) {n : E} (hn : n ≠ 0) {T : Set Y}
    (hT : T.ncard ≤ 20) : ∃ c, IsColouring y T c ∧ ∀ w ∈ T, ⟪n, y w⟫_ℝ = 0 → w ∉ c :=
  plane_free hy hu five_A five_B five_C hs h2 hc hn hT

end

end FiveMoreRays
