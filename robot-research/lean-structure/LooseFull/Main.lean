import LooseFull.Cycles

/-!
# At most two loose bases; full bases are disjoint (094, 094b)
-/

open Classical Finset TriangleRules
open TwoThreefold (bases mul Together)
open OneCut (RayCritical)
namespace LooseFull

/-- **094, part 1**, for a flat family whose ray-criticality comes from 087g. -/
theorem atMostTwoLoose (H : ThirteenBases) (C : Cost046f) (R : Runs094) : AtMostTwoLoose := by
  intro V _ x h
  have hc := h.critical H
  rw [← h.numLoose]
  by_contra hl
  have hl : 3 ≤ numLoose (bg (orthGraph x)) := by omega
  rcases three_loose h.le_three h.card_bas h.sum_degree hl with ⟨F, hF, hp⟩ | ⟨h02, h3⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with e | e | e | e | e | e | e
    · exact R.r011 x hc h F hF e hl
    · exact R.r012 x hc h F hF e hl
    · exact R.r111 x hc h F hF e hl
    · exact R.r112 x hc h F hF e hl
    · exact R.r022 x hc h F hF e trivial
    · exact R.r122 x hc h F hF e trivial
    · exact R.r222 x hc h F hF e trivial
  · obtain ⟨F0, hF0, h5⟩ := five_sides h hc C h02 h3
    obtain ⟨F, hF, hmax⟩ := exists_max_image (univ.filter fun B => (bg (orthGraph x)).degree B = 2)
      (fun B => (sides (orthGraph x) B.1).card) ⟨F0, mem_filter.2 ⟨mem_univ _, hF0⟩⟩
    have hF2 := (mem_filter.1 hF).2
    have hm : ∀ B, (bg (orthGraph x)).degree B = 2 → (sides (orthGraph x) B.1).card ≤ (sides (orthGraph x) F.1).card :=
      fun B hB => hmax B (mem_filter.2 ⟨mem_univ _, hB⟩)
    refine R.cycles x hc h h02 h3 F hF2 (h5.trans (hm F0 hF0)) hm fun B hB => ?_
    rw [sum_kk h.thin h.once_or_twice B.2 ((h.degree B).symm.trans hB)]
    have := hm B hB; omega

/-- **The shape of the second case** (094 §1): if no full base has a profile of sum two or more with two
positive digits, the bases that are not loose form a ten-cycle or two five-cycles. -/
theorem cycle_shape {V : Type} [Fintype V] {x : V → TriangleRules.E} (h : Flat x)
    (h02 : ∀ B, (bg (orthGraph x)).degree B = 0 ∨ (bg (orthGraph x)).degree B = 2)
    (h3 : numLoose (bg (orthGraph x)) = 3) (B) (hB : (bg (orthGraph x)).degree B = 2) :
    (comp (bg (orthGraph x)) B).card = 5 ∨ (comp (bg (orthGraph x)) B).card = 10 :=
  five_or_ten h.card_bas h02 h3 (bg_triangle h.thin h.once_or_twice) (bg_square h.thin h.once_or_twice) hB

theorem bg_of_not_disjoint {V : Type} [Fintype V] {G : SimpleGraph V} {s t : Bas G} (h : s ≠ t)
    (hd : ¬Disjoint s.1 t.1) : (bg G).Adj s t := by
  obtain ⟨v, h1, h2⟩ := not_disjoint_iff.1 hd
  exact ⟨h, v, h1, h2⟩

/-- **094, part 2.**  It uses part 1: the run `second` was made for at most two loose bases. -/
theorem noFullMeetsTwo (H : ThirteenBases) (C : Cost046f) (R : Runs094) : NoFullMeetsTwo := by
  intro V _ x h F A B hF hA hB FA FB AB fF fA fB dA dB
  have hc := h.critical H
  have hl := atMostTwoLoose H C R V x h
  rw [← h.numLoose] at hl
  have d3 : ∀ t : Bas (orthGraph x), Full (orthGraph x) t.1 → (bg (orthGraph x)).degree t = 3 := fun t ht =>
    (h.full_iff t).2 ht
  rcases two_full h.le_three (v := ⟨F, hF⟩) (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) (d3 _ fF)
    (fun e => AB (congrArg Subtype.val e)) (bg_of_not_disjoint (fun e => FA (congrArg Subtype.val e)) dA)
    (bg_of_not_disjoint (fun e => FB (congrArg Subtype.val e)) dB) (d3 _ fA) (d3 _ fB) with
    ⟨F', hF', hp⟩ | ⟨hp, F', hF', hq⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with e | e | e
    · exact R.r022 x hc h F' hF' e trivial
    · exact R.r122 x hc h F' hF' e trivial
    · exact R.r222 x hc h F' hF' e trivial
  · exact R.second x hc h _ F' (d3 _ fF) hp hF' hq (by omega)

/-- **094b**: two different full bases have no common ray. -/
theorem fullDisjoint (H : ThirteenBases) (C : Cost046f) (R : Runs094) (R' : Runs094b) : FullDisjoint := by
  intro V _ x h A B hA hB AB fA fB
  by_contra hd
  have hc := h.critical H
  have hl := atMostTwoLoose H C R V x h
  rw [← h.numLoose] at hl
  have h2 := noFullMeetsTwo H C R V x h
  have d3 : ∀ t : Bas (orthGraph x), (bg (orthGraph x)).degree t = 3 → Full (orthGraph x) t.1 := fun t ht =>
    (h.full_iff t).1 ht
  rcases full_edge h.le_three (v := ⟨A, hA⟩) (a := ⟨B, hB⟩) ((h.full_iff _).2 fA)
    (bg_of_not_disjoint (fun e => AB (congrArg Subtype.val e)) hd) ((h.full_iff _).2 fB)
    (fun v a b hv hab va vb ha hb => h2 v.1 a.1 b.1 v.2 a.2 b.2 (fun e => va.1 (Subtype.ext e))
      (fun e => vb.1 (Subtype.ext e)) (fun e => hab (Subtype.ext e)) (d3 v hv) (d3 a ha) (d3 b hb)
      (not_disjoint_iff.2 va.2) (not_disjoint_iff.2 vb.2)) with ⟨F, hF, hp⟩ | ⟨hp, F, hF, hq⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with e | e | e
    · exact R'.r002 x hc h F hF e trivial
    · exact R'.r012 x hc h F hF e trivial
    · exact R'.r112 x hc h F hF e trivial
  · exact R'.below _ hp _ hq x hc h _ F ((h.full_iff _).2 fA) rfl hF rfl (by omega)

end LooseFull
