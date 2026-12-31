import ForcedOne24.Wings
import ForcedCosts.Main

/-! # Every ray can be 0 on 23 real rays (math-model 057zzg) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide LowMates ClosedNeighbourhood
open FifteenActive (Enumeration)
open SeventeenActive (OnlyOne16)

namespace ForcedOne24

/-- The two forms of the bound: `IsColouring` for all rays, and `Colours` for the list of all bases. -/
theorem forcedOneNeeds_iff {N : ℕ} : TypeCosts.ForcedOneNeeds N ↔ ForcedOne.OneNeeds N := by
  classical
  constructor
  · intro h Y _ y u hy hu
    refine h Y y (Finset.univ.filter fun t => Exchange.IsBase y t) u ⟨hy.ne_zero, hy.not_parallel⟩ (fun t => by simp) fun c hc => ?_
    refine hu c (col_fin hy (fun _ _ => trivial) (fun a ha b hb o => hc.1 a ha b hb ⟨hy.ne_of_orth o, o⟩) fun t ht _ => ?_)
    obtain ⟨a, ha, k⟩ := hc.2 t (by simpa using ht)
    exact ⟨a, ha, k⟩
  · intro h V _ x F u hx' hF hu
    have hx : IsRays x := ⟨hx'.ne_zero, hx'.not_parallel⟩
    refine h V x u hx fun c hc => hu c ⟨fun a ha b hb k => col_indep hx hc ha hb k.2, fun t ht => ?_⟩
    obtain ⟨a, ha, k⟩ := hit_fin hc ((hF t).1 ht) fun _ _ => trivial
    exact ⟨a, ha, k⟩

/-- **057zzg, the theorem**, from 037b (`h23`), 037 (`h19`), 056bi (`hU`), the enumerations at 15 and 16 active rays and the four programs. -/
theorem oneNeeds_24_of (h15 : Enumeration) (h16 : OnlyOne16) (h23 : ForcedOne.OneNeeds 23) (h19 : OneDegree 19) (hU : ForcedCosts.UniqueTwenty)
    (hS : FewPairsSearch) (hC : CrossedSearch) (hT : TwoWingSearch) (hM : ManyWingSearch) : ForcedOne.OneNeeds 24 := by
  classical
  intro V _ x u hx hu
  by_contra hlt
  have hn : Fintype.card V = 23 := le_antisymm (by omega) (h23 V x u hx hu)
  have L := least_one h23 hx hn.le hu
  have hd : MatesAtMost x u 4 := fun a b m => by have := h19 V x u a hx hu m.left; omega
  have r2 : 2 ≤ (Cutting.through x u).card := by
    have := two_bases h15 h16 h23 h19 hU hS hC hx hn.le (F := {t | Exchange.IsBase x t}) (u := u) (fun t ht => ht)
      fun c hc => hu c (col_fin hx (fun _ _ => trivial) hc.1 fun t ht _ => hc.2 t ht)
    rw [← Set.ncard_coe_finset]
    convert this using 2
    ext t; exact ClosedNeighbourhood.mem_through
  have k1 := L.counts hx hd
  have k2 := doublyCount_le (x := x) (u := u)
  rcases Nat.lt_or_ge (Cutting.through x u).card 3 with r3 | r3
  · have r : (Cutting.through x u).card = 2 := by omega
    obtain ⟨G, hG⟩ := exists_wing_cover hx hd L
    exact hT V x u G hx hn hd r (high_contacts h15 h16 h23 hU hS hx hn hu hd r) (full_wing hU hx hn L hd r) hG
  · obtain ⟨G, hG⟩ := exists_cover hx hd L
    refine hM V x u G hx hn hd hG ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    omega

/-- **From the searches alone.** -/
theorem Searches.oneNeeds_24 (S : Searches) : ForcedOne.OneNeeds 24 :=
  oneNeeds_24_of S.fifteen S.sixteen (ForcedCosts.inputs_037 S.fifteen S.sixteen S.seventeen).2 (ForcedCosts.inputs_037 S.fifteen S.sixteen S.seventeen).1
    S.unique S.fewPairs S.crossed S.twoWings S.manyWings

/-- **A forced one needs 24 rays**, in the form of `TypeCosts`. -/
theorem Searches.forcedOneNeeds_24 (S : Searches) : TypeCosts.ForcedOneNeeds 24 := forcedOneNeeds_iff.2 S.oneNeeds_24

/-- **The goal of the entry**: `ForcedOneNeeds 24` from `ForcedOneNeeds 23`, the other cited theorems and the four programs. -/
theorem forcedOneNeeds_24_of (h23 : TypeCosts.ForcedOneNeeds 23) (h15 : Enumeration) (h16 : OnlyOne16) (h19 : OneDegree 19)
    (hU : ForcedCosts.UniqueTwenty) (hS : FewPairsSearch) (hC : CrossedSearch) (hT : TwoWingSearch) (hM : ManyWingSearch) :
    TypeCosts.ForcedOneNeeds 24 :=
  forcedOneNeeds_iff.2 (oneNeeds_24_of h15 h16 (forcedOneNeeds_iff.1 h23) h19 hU hS hC hT hM)

/-- **The first sentence of 057zzg**: on at most 23 rays every ray `u` is 0 in some colouring, whatever part `F` of the bases is required. -/
theorem zero_possible (h : ForcedOne.OneNeeds 24) {V : Type} [Fintype V] {x : V → E} (hx : IsRays x) (hn : Fintype.card V ≤ 23) (u : V)
    {F : Set (Finset V)} (hF : ∀ t ∈ F, Exchange.IsBase x t) : ∃ c, Colours x F c ∧ u ∉ c := by
  by_contra hno
  push Not at hno
  have := h V x u hx (always_of_colours hx hF hno)
  omega

/-- **057zzf from the searches**: two rays at a right angle that are 0 in every colouring need 23 rays. -/
theorem Searches.perpendicular_zeros (S : Searches) {V : Type} [Fintype V] {x : V → E} {v w : V} (hx : IsRays x) (vw : Orth x v w)
    (h : BothZero x v w) : 23 ≤ Fintype.card V :=
  ForcedOne24.perpendicular_zeros S.fifteen S.sixteen (ForcedCosts.inputs_037 S.fifteen S.sixteen S.seventeen).2
    (ForcedCosts.inputs_037 S.fifteen S.sixteen S.seventeen).1 S.unique S.fewPairs S.crossed hx vw h

end ForcedOne24
