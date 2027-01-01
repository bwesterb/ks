import NineOff.Spread

/-! # Thirteen bases: at most two rays in three bases (092b section 3, 098) -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle third close base_eq NoSquare)
open CommonMate (extraDeg Extra)
open TwoHighStars (sharedMates Interiors)
open OneCut (RayCritical)

namespace NineOff

variable {V : Type} [Fintype V] {x : V → E}

/-- The family as a system in the sense of `SharedRays`. -/
theorem system (h : IsKS x) : SharedRays.System x (bases (orthGraph x)) where
  rays := ⟨h.ne_zero, h.not_parallel⟩
  base t ht := by
    refine ⟨fun v hv w hw n => (mem_bases.1 ht).1 v hv w hw n, (mem_bases.1 ht).2⟩
  uncol c hc := by
    obtain ⟨a, b, d, ab, ad, bd, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable c fun u hu w hw k o => hc u hu w hw k o
    refine ⟨_, triangle ((orthGraph_adj).2 ⟨ab, o1⟩) (orthGraph_adj.2 ⟨ad, o2⟩) (orthGraph_adj.2 ⟨bd, o3⟩), ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption

theorem mult_eq (v : V) : SharedRays.mult (bases (orthGraph x)) v = mul (orthGraph x) v := (mul_eq v).symm

theorem sum_mul : ∑ v, mul (orthGraph x) v = 3 * numB x := CommonMate.sum_mul

/-- **092b, section 3, thirteen bases**: no ray in four bases; rays in three bases are not at a right angle, and there are at most three of them;
with `h` of them `39 - N - 2h` rays are in two bases and `2N - 39 + h` in one. -/
theorem thirteen (C : Cited) (R : Runs092) (R' : Runs092b) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 13) :
    (∀ v, mul (orthGraph x) v ≤ 3) ∧ (∀ v ∈ high x, ∀ w ∈ high x, ¬(orthGraph x).Adj v w) ∧ (high x).card ≤ 3 ∧
    (ordinary x).card + Fintype.card V + 2 * (high x).card = 39 ∧
    (Finset.univ.filter fun v => mul (orthGraph x) v = 1).card + 39 = 2 * Fintype.card V + (high x).card := by
  have h := hc.ks
  have le3 : ∀ v, mul (orthGraph x) v ≤ 3 := fun v => by have := ten C h h30 v; omega
  have apart : ∀ v ∈ high x, ∀ w ∈ high x, ¬(orthGraph x).Adj v w := by
    intro v hv w hw a
    have h1 := (Finset.mem_filter.1 hv).2; have h2 := (Finset.mem_filter.1 hw).2
    have := perpendicular C R R' hc h30 a; omega
  have o1 := one_le hc
  have c1 : Fintype.card V = (Finset.univ.filter fun v => mul (orthGraph x) v = 1).card + (ordinary x).card + (high x).card := by
    rw [ordinary, high, Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v _ => ?_
    have a := o1 v; have b := le3 v
    have : mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2 ∨ mul (orthGraph x) v = 3 := by omega
    rcases this with e | e | e <;> simp [e]
  have c2 : 39 = (Finset.univ.filter fun v => mul (orthGraph x) v = 1).card + 2 * (ordinary x).card + 3 * (high x).card := by
    have e : 39 = ∑ v, mul (orthGraph x) v := by rw [sum_mul, hT]
    rw [e, ordinary, high, Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have a := o1 v; have b := le3 v
    have : mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2 ∨ mul (orthGraph x) v = 3 := by omega
    rcases this with e | e | e <;> simp [e]
  refine ⟨le3, apart, ?_, by omega, by omega⟩
  -- four of them would hit twelve of the thirteen bases (064m)
  by_contra hn
  push Not at hn
  obtain ⟨S, hS, c4⟩ := Finset.exists_subset_card_eq (show 4 ≤ (high x).card by omega)
  have sel : SharedRays.Sel x S := fun v hv w hw n o => apart v (hS hv) w (hS hw) (orthGraph_adj.2 ⟨n, o⟩)
  have m := (StarFilling.multiplicities (system h) sel).1 c4.le
  rw [Finset.sum_congr rfl fun v hv => by rw [mult_eq, (Finset.mem_filter.1 (hS hv)).2], Finset.sum_const, smul_eq_mul, c4] at m
  unfold numB at hT; omega

/-- **098, section 1, the first part**: what three rays in three bases force. -/
theorem three_of (C : Cited) (Z : PrescribedZero) (R : Runs092) (R' : Runs092b) (h5 : SharedRays.FiveMissTwo) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 13)
    (h3 : (high x).card = 3) : Three x := by
  have h := hc.ks
  obtain ⟨le3, apart, -, c, -⟩ := thirteen C R R' hc h30 hT
  have f : ∀ w ∈ high x, (orthGraph x).degree w + 21 ≤ Fintype.card V ∧ 24 + 2 * mul (orthGraph x) w ≤ Fintype.card V + sharedMates (orthGraph x) w :=
    fun w hw => full C h h30 (by rw [(Finset.mem_filter.1 hw).2, hT])
  have ne : (high x).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨w, hw⟩ := ne
  have m3 : ∀ w ∈ high x, mul (orthGraph x) w = 3 := fun w hw => (Finset.mem_filter.1 hw).2
  refine ⟨hc, h30, hT, le3, h3, apart, ?_, by omega, ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => spread Z h h30 (by rw [m3 w hw, hT]) (m3 w hw).ge⟩
  · -- the three attain the weight `T - 7`
    intro v hv
    by_contra hn
    push Not at hn
    have v2 := (Finset.mem_filter.1 hv).2
    have vh : v ∉ high x := fun hv' => by have := m3 v hv'; omega
    have sel : SharedRays.Sel x (insert v (high x)) := by
      intro p hp q hq n o
      rw [Finset.mem_coe, Finset.mem_insert] at hp hq
      have a : (orthGraph x).Adj p q := orthGraph_adj.2 ⟨n, o⟩
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      exacts [n rfl, hn q hq a.symm, hn p hp a, apart p hp q hq a]
    have b := MissThree.shared_bound h5 (system h) sel
    rw [Finset.sum_insert vh, Finset.sum_congr rfl fun w hw => by rw [mult_eq, m3 w hw], Finset.sum_const, smul_eq_mul, h3, mult_eq, v2] at b
    unfold numB at hT; omega
  · have := (f w hw).1; have := degree_ge h w; have := m3 w hw; omega
  · have := (f w hw).1; have := degree_ge h w; have := m3 w hw; omega
  · have := (f w hw).2; have := m3 w hw; omega

/-- **098, section 1**: no extra pair of a high and an ordinary ray (092c and the run 32030). -/
theorem linked (C : Cited) (J : NoOrdinaryExtra) (Rc : Runs092c) (r : Run320) (T : Three x) : Linked x := by
  have hc := T.crit
  have no : ∀ h ∈ high x, ∀ v ∈ ordinary x, ¬Extra (orthGraph x) h v := by
    intro h hh v hv e
    have h3 := (Finset.mem_filter.1 hh).2
    have v2 := (Finset.mem_filter.1 hv).2
    rcases Nat.lt_or_ge (Fintype.card V) 30 with k | k
    · have := extra_nine C J Rc hc T.order (Or.inl (by omega)) e
      have := T.thirteen; omega
    · have := count_extra e
      exact r x T (le_antisymm T.order k) h v e h3 v2 (by have := T.thirteen; omega)
  refine ⟨fun v hv => ?_, no⟩
  obtain ⟨h, hh, a⟩ := T.dominated v hv
  refine Finset.card_pos.2 ⟨h, Finset.mem_filter.2 ⟨hh, a, ?_⟩⟩
  by_contra t
  exact no h hh v hv ⟨a, t⟩

/-- **The four bases left after selecting the three high rays are pairwise disjoint** (098, section 1). -/
theorem left_disjoint (T : Three x) (L : Linked x) {s t : Finset V} (hs : s ∈ bases (orthGraph x)) (ht : t ∈ bases (orthGraph x)) (n : s ≠ t)
    (ns : ∀ h ∈ high x, h ∉ s) (nt : ∀ h ∈ high x, h ∉ t) : Disjoint s t := by
  rw [Finset.disjoint_left]
  intro v vs vt
  have nh : v ∉ high x := fun h => ns v h vs
  have le := T.le_three v
  have n3 : mul (orthGraph x) v ≠ 3 := fun e => nh (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
  have sub : ({s, t} : Finset (Finset V)) ⊆ (bases (orthGraph x)).filter fun t => v ∈ t := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_filter.2 ⟨hs, vs⟩
    · rw [Finset.mem_singleton.1 hz]; exact Finset.mem_filter.2 ⟨ht, vt⟩
  have c := Finset.card_le_card sub
  rw [Finset.card_pair n, ← mul_eq] at c
  obtain ⟨h, hh⟩ := Finset.card_pos.1 (L.1 v (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩))
  obtain ⟨h1, h2, r, hr, hr1, hr2⟩ := Finset.mem_filter.1 hh
  have rs : r ≠ s := by rintro rfl; exact ns h h1 hr1
  have rt : r ≠ t := by rintro rfl; exact nt h h1 hr1
  have sub' : ({r, s, t} : Finset (Finset V)) ⊆ (bases (orthGraph x)).filter fun t => v ∈ t := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_filter.2 ⟨hr, hr2⟩
    · exact sub hz
  have c' := Finset.card_le_card sub'
  rw [Finset.card_insert_of_notMem (by simp [rs, rt]), Finset.card_pair n, ← mul_eq] at c'
  omega

/-- The mates in two or more bases of a high ray are ordinary. -/
theorem shared_mates (T : Three x) {h : V} (hh : h ∈ high x) :
    sharedMates (orthGraph x) h = ((ordinary x).filter fun v => h ∈ highMates x v).card := by
  unfold sharedMates
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, highMates, ordinary]
  constructor
  · rintro ⟨a, b, c⟩
    have := T.le_three v
    have : mul (orthGraph x) v ≠ 3 := fun e => T.apart h hh v (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩) a
    exact ⟨by omega, hh, a, b⟩
  · rintro ⟨a, -, b, c⟩
    exact ⟨b, c, by omega⟩

/-- **Theorem of 098**: through thirty rays, thirteen bases, at most two rays are in three bases. -/
theorem at_most_two (C : Cited) (Z : PrescribedZero) (J : NoOrdinaryExtra) (R : Runs092) (R' : Runs092b) (Rc : Runs092c) (S : Runs098) (h5 : SharedRays.FiveMissTwo)
    (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 13) : (high x).card ≤ 2 := by
  have h3 := (thirteen C R R' hc h30 hT).2.2.1
  by_contra hn
  have T := three_of C Z R R' h5 hc h30 hT (by omega)
  have L := linked C J Rc S.r320 T
  have m3 : ∀ w ∈ high x, mul (orthGraph x) w = 3 := fun w hw => (Finset.mem_filter.1 hw).2
  have m2 : ∀ w ∈ ordinary x, mul (orthGraph x) w = 2 := fun w hw => (Finset.mem_filter.1 hw).2
  have mh : ∀ {w}, mul (orthGraph x) w = 3 → w ∈ high x := fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩
  have mo : ∀ {w}, mul (orthGraph x) w = 2 → w ∈ ordinary x := fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩
  by_cases h322 : ∃ u v w, {u, v, w} ∈ bases (orthGraph x) ∧ mul (orthGraph x) u = 3 ∧ mul (orthGraph x) v = 2 ∧ mul (orthGraph x) w = 2
  · -- a base 3, 2, 2 with the largest `z(x)`
    obtain ⟨u, hu, best⟩ := Finset.exists_max_image (Finset.univ.filter fun u => ∃ v w, {u, v, w} ∈ bases (orthGraph x) ∧ mul (orthGraph x) u = 3 ∧
      mul (orthGraph x) v = 2 ∧ mul (orthGraph x) w = 2) (fun u => sharedMates (orthGraph x) u) (by
        obtain ⟨u, v, w, h⟩ := h322; exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, v, w, h⟩⟩)
    obtain ⟨-, v, w, hb, a, b, c⟩ := Finset.mem_filter.1 hu
    exact S.r322 _ T.least h30 x T rfl L u v w hb a b c fun u' v' w' hb' a' b' c' => best u' (Finset.mem_filter.2 ⟨Finset.mem_univ _, v', w', hb', a', b', c'⟩)
  push Not at h322
  -- an ordinary ray with a high mate `u` gives a base 3, 2, 1
  have root : ∀ v ∈ ordinary x, ∀ u ∈ highMates x v, ∃ w, {u, v, w} ∈ bases (orthGraph x) ∧ mul (orthGraph x) w = 1 := by
    intro v hv u hu
    obtain ⟨uh, a, t, ht, ut, vt⟩ := Finset.mem_filter.1 hu
    obtain ⟨w, hw, wu, wv⟩ := third ht u v
    have adj := (mem_bases.1 ht).1
    have hb := triangle a (adj u ut w hw wu.symm) (adj v vt w hw wv.symm)
    refine ⟨w, hb, ?_⟩
    have l1 := one_le hc w; have l3 := T.le_three w
    have n3 : mul (orthGraph x) w ≠ 3 := fun e => T.apart u uh w (mh e) (adj u ut w hw wu.symm)
    have n2 : mul (orthGraph x) w ≠ 2 := h322 u v w hb (m3 u uh) (m2 v hv)
    omega
  have some_ordinary : (ordinary x).Nonempty := Finset.card_pos.1 (by have := T.count; omega)
  by_cases link : ∃ v ∈ ordinary x, 2 ≤ (highMates x v).card
  · obtain ⟨u, hu, best⟩ := Finset.exists_max_image (Finset.univ.filter fun u => ∃ v ∈ ordinary x, 2 ≤ (highMates x v).card ∧ u ∈ highMates x v)
      (fun u => sharedMates (orthGraph x) u) (by
        obtain ⟨v, hv, h2⟩ := link
        obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < (highMates x v).card)
        exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, h2, hu⟩⟩)
    obtain ⟨-, v, hv, h2, huv⟩ := Finset.mem_filter.1 hu
    obtain ⟨w, hb, w1⟩ := root v hv u huv
    refine S.r321 _ T.least h30 x T rfl L h322 u v w hb (m3 u (Finset.mem_filter.1 huv).1) (m2 v hv) w1 (fun _ => h2) ?_ ?_
    · intro u' v' w' hb' a' b' c' hh
      refine best u' (Finset.mem_filter.2 ⟨Finset.mem_univ _, v', mo b', hh h2, Finset.mem_filter.2 ⟨mh a', ?_, _, hb', by simp, by simp⟩⟩)
      refine (mem_bases.1 hb').1 u' (by simp) v' (by simp) ?_
      rintro rfl; omega
    · intro hall; have := hall v hv; omega
  · push Not at link
    obtain ⟨u, hu, best⟩ := Finset.exists_max_image (Finset.univ.filter fun u => ∃ v ∈ ordinary x, u ∈ highMates x v)
      (fun u => sharedMates (orthGraph x) u) (by
        obtain ⟨v, hv⟩ := some_ordinary
        obtain ⟨u, hu⟩ := Finset.card_pos.1 (L.1 v hv)
        exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, hu⟩⟩)
    obtain ⟨-, v, hv, huv⟩ := Finset.mem_filter.1 hu
    obtain ⟨w, hb, w1⟩ := root v hv u huv
    have uh := (Finset.mem_filter.1 huv).1
    refine S.r321 _ T.least h30 x T rfl L h322 u v w hb (m3 u uh) (m2 v hv) w1 (fun ⟨v', hv', h'⟩ => absurd (link v' hv') (by omega)) ?_ ?_
    · intro u' v' w' hb' a' b' c' _
      refine best u' (Finset.mem_filter.2 ⟨Finset.mem_univ _, v', mo b', Finset.mem_filter.2 ⟨mh a', ?_, _, hb', by simp, by simp⟩⟩)
      refine (mem_bases.1 hb').1 u' (by simp) v' (by simp) ?_
      rintro rfl; omega
    · -- every ordinary ray is counted at one of the three high rays
      intro _
      have le : ∀ h ∈ high x, sharedMates (orthGraph x) h ≤ sharedMates (orthGraph x) u := by
        intro h hh
        by_cases z : ∃ v ∈ ordinary x, h ∈ highMates x v
        · exact best h (Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩)
        · rw [shared_mates T hh, Finset.filter_eq_empty_iff.2 fun v hv hv' => z ⟨v, hv, hv'⟩]; simp
      have s1 : (ordinary x).card ≤ ∑ h ∈ high x, sharedMates (orthGraph x) h := by
        rw [Finset.sum_congr rfl fun h hh => shared_mates T hh]
        refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
        intro v hv
        obtain ⟨h, hh⟩ := Finset.card_pos.1 (L.1 v hv)
        exact Finset.mem_biUnion.2 ⟨h, (Finset.mem_filter.1 hh).1, Finset.mem_filter.2 ⟨hv, hh⟩⟩
      have s2 := Finset.sum_le_sum le
      rw [Finset.sum_const, smul_eq_mul, T.three] at s2
      have := T.count
      omega

/-- **The profiles of 098**: with `h ≤ 2` rays in three bases, `39 - N - 2h` are in two and `2N - 39 + h` in one; at least `37 - N` rays are shared.  At 29 rays:
(0, 10, 19), (1, 8, 20), (2, 6, 21). -/
theorem profiles (C : Cited) (Z : PrescribedZero) (J : NoOrdinaryExtra) (R : Runs092) (R' : Runs092b) (Rc : Runs092c) (S : Runs098) (h5 : SharedRays.FiveMissTwo)
    (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 13) :
    37 ≤ (Finset.univ.filter fun v => 2 ≤ mul (orthGraph x) v).card + Fintype.card V ∧
    (Fintype.card V = 29 → ((high x).card, (ordinary x).card, (Finset.univ.filter fun v => mul (orthGraph x) v = 1).card) ∈ [(0, 10, 19), (1, 8, 20), (2, 6, 21)]) ∧
    (Fintype.card V = 30 → ((high x).card, (ordinary x).card, (Finset.univ.filter fun v => mul (orthGraph x) v = 1).card) ∈ [(0, 9, 21), (1, 7, 22), (2, 5, 23)]) := by
  have h2 := at_most_two C Z J R R' Rc S h5 hc h30 hT
  obtain ⟨le3, -, -, c, c'⟩ := thirteen C R R' hc h30 hT
  have sh : (Finset.univ.filter fun v => 2 ≤ mul (orthGraph x) v).card = (ordinary x).card + (high x).card := by
    rw [ordinary, high, Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have a := one_le hc v; have b := le3 v
    have : mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2 ∨ mul (orthGraph x) v = 3 := by omega
    rcases this with e | e | e <;> simp [e]
  generalize (Finset.univ.filter fun v => mul (orthGraph x) v = 1).card = p at *
  generalize (ordinary x).card = o at *
  generalize (high x).card = h at *
  refine ⟨by omega, fun e => ?_, fun e => ?_⟩
  all_goals
    rw [e] at c c'
    have : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp <;> omega

end NineOff
