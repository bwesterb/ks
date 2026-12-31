import FifthNeighbour.Extra

/-!
# Two repeated rays need a fifth horizontal: main theorems (math-model 051p)

`x` is a finite set of different rays of ℝ³ (`IsRays x`), `v` one of them that cannot be zero (`CannotBeZero x v`: all right angles
and all bases count).  No bound on the number of rays, no other hypothesis.

The same for any vector `p ≠ 0` in place of `x v` and any list of bases: `five_horizontals`, `busy_horizontal`.
Section 3: `completion` (any roots, any number of horizontals), `products` (formula (6)).
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

namespace FifthNeighbour

variable {V : Type} [Fintype V] {x : V → E} {v : V}

theorem mem_neighbours (hx : IsRays x) {h : V} : h ∈ neighbours x v ↔ Horizontal x (x v) h := by
  unfold neighbours
  rw [Finset.mem_filter]
  exact ⟨fun q => q.2.2, fun q => ⟨Finset.mem_univ _, orth_ne hx (u := v) q, q⟩⟩

/-- **The theorem.**  If `v` cannot be zero and exactly five bases contain neither `v` nor a neighbour of `v`, and these five
bases consist of exactly thirteen different rays, then `v` has at least five neighbours. -/
theorem fifth_neighbour (hx : IsRays x) (hv : CannotBeZero x v) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (h13 : (usedRays x (allBases x) (x v)).card = 13) : 5 ≤ (neighbours x v).card := by
  have := five_horizontals hx (allBases_bases x) (hx.ne_zero v) hv.blocks h5 h13
  refine this.trans (Finset.card_le_card fun h hh => (mem_neighbours hx).2 (Finset.mem_filter.1 hh).2)

/-- The same for every ray of a Kochen-Specker system. -/
theorem ks_fifth_neighbour (h : IsKS x) (v : V) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (h13 : (usedRays x (allBases x) (x v)).card = 13) : 5 ≤ (neighbours x v).card :=
  fifth_neighbour (ks_cannotBeZero h v).1 (ks_cannotBeZero h v).2 h5 h13

/-- **At most four neighbours**: five bases without neighbour of `v` consist of at least fourteen different rays. -/
theorem fourteen_rays (hx : IsRays x) (hv : CannotBeZero x v) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (h4 : (neighbours x v).card ≤ 4) : 14 ≤ (usedRays x (allBases x) (x v)).card := by
  have h1 := (five_untouched hx hv h5).1
  by_contra! c
  have := fifth_neighbour hx hv h5 (by omega)
  omega

/-- **Section 7**: beyond any four neighbours of `v` there is one that is not of the three kinds that can be ignored (`Idle`). -/
theorem busy_neighbour (hx : IsRays x) (hv : CannotBeZero x v) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (h13 : (usedRays x (allBases x) (x v)).card = 13) {H : Finset V} (hH : H.card ≤ 4) :
    ∃ s ∈ neighbours x v, s ∉ H ∧ ¬Idle x (allBases x) (x v) H s := by
  obtain ⟨s, h1, h2, h3⟩ := busy_horizontal hx (allBases_bases x) (hx.ne_zero v) hv.blocks h5 h13 hH
  exact ⟨s, (mem_neighbours hx).2 h1, h2, h3⟩

/-- **Section 7, exactly five neighbours**: one neighbour `h` of `v` is perpendicular to no other one, it is perpendicular to exactly one of the
thirteen rays, `y`, which lies in one of the five bases only, and it lies in a base `h, u, w` without `y`, where `u`, `w` are not
among the thirteen rays.  So there are at least 21 rays. -/
theorem exactly_five (hx : IsRays x) (hv : CannotBeZero x v) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (h13 : (usedRays x (allBases x) (x v)).card = 13) (hn : (neighbours x v).card = 5) :
    (∃ h ∈ neighbours x v, (∀ h' ∈ neighbours x v, ¬Orth x h h') ∧
      (∃ y ∈ usedRays x (allBases x) (x v), Orth x h y ∧ mult x (allBases x) (x v) y = 1 ∧
        (∀ z ∈ usedRays x (allBases x) (x v), Orth x h z → z = y) ∧
        ∃ u w, {h, u, w} ∈ allBases x ∧ u ≠ w ∧ u ≠ y ∧ w ≠ y ∧ Active x (x v) u ∧ Active x (x v) w ∧
          u ∉ usedRays x (allBases x) (x v) ∧ w ∉ usedRays x (allBases x) (x v))) ∧ 21 ≤ Fintype.card V := by
  have hT := allBases_bases x
  have hp := hx.ne_zero v
  have hB := hv.blocks
  -- the two pairs
  have h1 := sum_used (x := x) (p := x v) hT
  have h2 : ∀ u, mult x (allBases x) (x v) u ≤ 2 := fun u => by have := mult_le hx hT hp hB u; omega
  have h3 : ∑ u ∈ usedRays x (allBases x) (x v), mult x (allBases x) (x v) u ≤
      ∑ u ∈ usedRays x (allBases x) (x v), (1 + if mult x (allBases x) (x v) u = 2 then 1 else 0) := by
    refine Finset.sum_le_sum fun u _ => ?_
    have := h2 u
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter] at h3
  obtain ⟨u, hu, w, hw, n⟩ := Finset.one_lt_card.1
    (by omega : 1 < ((usedRays x (allBases x) (x v)).filter fun u => mult x (allBases x) (x v) u = 2).card)
  have eu := (Finset.mem_filter.1 hu).2
  have ew := (Finset.mem_filter.1 hw).2
  obtain ⟨op, op'⟩ := own_pair hx hv
  obtain ⟨g, g', hg, hg', og, o1, -, -⟩ := op u (by omega)
  obtain ⟨k, k', hk, hk', ok, o2, -, -⟩ := op w (by omega)
  have nm := op' (by omega) u w n (by omega) (by omega) g k o1 o2
  have ggm : Mates x (x v) g g' := ⟨hg, hg', Or.inr og⟩
  have kkm : Mates x (x v) k k' := ⟨hk, hk', Or.inr ok⟩
  have hH : ({g, g', k, k'} : Finset V).card = 4 := by
    have n1 : g ≠ g' := orth_ne hx og
    have n2 : k ≠ k' := orth_ne hx ok
    have n3 : g ≠ k := by rintro rfl; exact nm (Mates.refl hg)
    have n4 : g ≠ k' := by rintro rfl; exact nm kkm.symm
    have n5 : g' ≠ k := by rintro rfl; exact nm ggm
    have n6 : g' ≠ k' := by rintro rfl; exact nm (ggm.trans hx hp kkm.symm)
    rw [Finset.card_insert_of_notMem (by simp [n1, n3, n4]), Finset.card_insert_of_notMem (by simp [n5, n6]), Finset.card_pair n2]
  obtain ⟨s, sN, sH, busy⟩ := busy_neighbour hx hv h5 h13 hH.le
  have hs := (mem_neighbours hx).1 sN
  -- the fifth one is unpaired
  have all : ∀ z ∈ neighbours x v, z = s ∨ z = g ∨ z = g' ∨ z = k ∨ z = k' := by
    have sub : insert s ({g, g', k, k'} : Finset V) ⊆ neighbours x v := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact sN
      all_goals exact (mem_neighbours hx).2 ‹_›
    have e := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_insert_of_notMem sH, hH, hn])
    intro z hz
    rw [← e] at hz
    simpa using hz
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at sH
  obtain ⟨m1, m2, m3, m4⟩ := sH
  have lone : ∀ z ∈ neighbours x v, ¬Orth x s z := by
    intro z hz o
    rcases all z hz with rfl | rfl | rfl | rfl | rfl
    · exact orth_ne hx o rfl
    · exact m2 (mate_unique hx hp hg hs hg' (osymm o) og)
    · exact m1 (mate_unique hx hp hg' hs hg (osymm o) (osymm og))
    · exact m4 (mate_unique hx hp hk hs hk' (osymm o) ok)
    · exact m3 (mate_unique hx hp hk' hs hk (osymm o) (osymm ok))
  have lone' : ∀ s', Horizontal x (x v) s' → ¬Orth x s s' := fun s' h => lone s' ((mem_neighbours hx).2 h)
  have b := not_or.1 (fun q => busy (Or.inl ⟨lone', q⟩))
  obtain ⟨b1, b2⟩ := b
  unfold NoContact at b1
  push Not at b1 b2
  obtain ⟨y, hy, oy⟩ := b1
  -- one contact only
  have le : meeting x (allBases x) (x v) s ≤ 1 := by have := unpaired_bound hx hv hs lone'; omega
  rw [← sum_neighbours hx hT hp hs] at le
  have y1 : mult x (allBases x) (x v) y ≤ 1 := le_trans (Finset.single_le_sum (f := mult x (allBases x) (x v)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ y, oy⟩)) le
  have only : ∀ z ∈ usedRays x (allBases x) (x v), Orth x s z → z = y := by
    intro z hz oz
    by_contra q
    have s2 : ∑ w ∈ ({z, y} : Finset V), mult x (allBases x) (x v) w ≤ 1 := by
      refine le_trans (Finset.sum_le_sum_of_subset fun w hw => ?_) le
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, oz⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, oy⟩]
    rw [Finset.sum_pair q] at s2
    have := mem_used.1 hz
    have := mem_used.1 hy
    omega
  obtain ⟨t, ht, hst, hyt⟩ := b2 y only
  obtain ⟨c, d, q1, q2, q3, rfl⟩ := tri_mem (hT t ht) hst
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyt
  obtain ⟨-, yc, yd⟩ := hyt
  have Hc : ¬Horizontal x (x v) c := fun q => lone' c q q1.2
  have Hd : ¬Horizontal x (x v) d := fun q => lone' d q q2.2
  have Ac : Active x (x v) c := ⟨Hc, fun r e => Hd (on_axis hx e q3.2)⟩
  have Ad : Active x (x v) d := ⟨Hd, fun r e => Hc (on_axis hx e (osymm q3.2))⟩
  have Uc : c ∉ usedRays x (allBases x) (x v) := fun q => yc (only c q q1.2).symm
  have Ud : d ∉ usedRays x (allBases x) (x v) := fun q => yd (only d q q2.2).symm
  refine ⟨⟨s, sN, lone, y, hy, oy, by have := mem_used.1 hy; omega, only, c, d, ht, q3.1, Ne.symm yc, Ne.symm yd, Ac, Ad, Uc, Ud⟩, ?_⟩
  -- counting
  have usedA : ∀ z ∈ usedRays x (allBases x) (x v), Active x (x v) z := fun z hz => mult_active hx hT (mem_used.1 hz)
  have d1 : Disjoint (neighbours x v) (usedRays x (allBases x) (x v)) :=
    Finset.disjoint_left.2 fun z h1 h2 => (usedA z h2).1 ((mem_neighbours hx).1 h1)
  have d2 : Disjoint (neighbours x v ∪ usedRays x (allBases x) (x v)) {c, d} := by
    refine Finset.disjoint_left.2 fun z h1 h2 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases Finset.mem_union.1 h1 with h1 | h1 <;> rcases h2 with rfl | rfl
    exacts [Hc ((mem_neighbours hx).1 h1), Hd ((mem_neighbours hx).1 h1), Uc h1, Ud h1]
  have nv : v ∉ (neighbours x v ∪ usedRays x (allBases x) (x v)) ∪ {c, d} := by
    have na : ¬Active x (x v) v := fun q => q.2 1 (one_smul ℝ _).symm
    intro q
    rcases Finset.mem_union.1 q with q | q
    · rcases Finset.mem_union.1 q with q | q
      · exact orth_ne hx (u := v) ((mem_neighbours hx).1 q) rfl
      · exact na (usedA v q)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at q
      rcases q with rfl | rfl
      exacts [na Ac, na Ad]
  have card := Finset.card_le_univ (insert v ((neighbours x v ∪ usedRays x (allBases x) (x v)) ∪ {c, d}))
  rw [Finset.card_insert_of_notMem nv, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, hn, h13,
    Finset.card_pair q3.1] at card
  exact card

end FifthNeighbour
