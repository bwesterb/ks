import ParityBlocks.Statement
import EvenBases.Star
import EvenBases.Once

/-!
# The boundary of a list of bases

READ THIS.  `boundary_erase`: taking a basis away changes the boundary exactly at its three rays.  `parity`: with one 1 in each basis the number of 1s in the boundary has the parity of the number of bases.
`three_mul`: the count of incidences.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare third same noSquare)
open EvenBases (mult used mem_used mult_pos)
open ListedSigns (frameGraph)

namespace ParityBlocks

variable {V : Type} [DecidableEq V] {T : Finset (Finset V)}

theorem mem_boundary {v : V} : v ∈ boundary T ↔ Odd (mult T v) := by
  rw [boundary, mem_filter, mult_pos]
  exact ⟨fun h => h.2, fun h => ⟨fun e => by rw [e] at h; exact absurd h (by decide), h⟩⟩

theorem mult_erase {t : Finset V} (ht : t ∈ T) (v : V) : mult T v = mult (T.erase t) v + if v ∈ t then 1 else 0 := by
  unfold mult
  split_ifs with h
  · rw [filter_erase, card_erase_add_one (mem_filter.2 ⟨ht, h⟩)]
  · have : t ∉ T.filter fun s => v ∈ s := fun k => h (mem_filter.1 k).2
    rw [filter_erase, erase_eq_of_notMem this, add_zero]

/-- **Taking a basis away** changes the boundary exactly at its rays. -/
theorem boundary_erase {t : Finset V} (ht : t ∈ T) : boundary (T.erase t) = symmDiff (boundary T) t := by
  ext v; rw [mem_symmDiff, mem_boundary, mem_boundary, mult_erase ht v]
  split_ifs with h
  · simp only [h, not_true_eq_false, and_false, true_and, false_or, Nat.odd_add_one, not_not]
  · simp [h]

theorem used_erase (t : Finset V) : used (T.erase t) ⊆ used T := fun v hv => by
  obtain ⟨s, hs, h⟩ := mem_used.1 hv; exact mem_used.2 ⟨s, mem_of_mem_erase hs, h⟩

theorem boundary_used : boundary T ⊆ used T := filter_subset _ _

theorem symm_card (A B : Finset V) : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h := card_union_add_card_inter A B
  have : (symmDiff A B).card + (A ∩ B).card = (A ∪ B).card := by
    rw [symmDiff_eq_sup_sdiff_inf]; exact card_sdiff_add_card_eq_card inter_subset_union
  omega

/-- **Parity**: one 1 in each member of `T`: the number of 1s in the boundary has the parity of the number of members. -/
theorem parity {S : Finset V} (h : ∀ t ∈ T, (S ∩ t).card = 1) : (Even (S ∩ boundary T).card ↔ Even T.card) := by
  have e : ∑ v ∈ S, mult T v = T.card := by
    simp only [mult, card_filter]
    rw [sum_comm, card_eq_sum_ones]
    exact sum_congr rfl fun t ht => by rw [← card_filter, ← h t ht, filter_mem_eq_inter]
  rw [← e, Finset.even_sum_iff_even_card_odd]
  rw [show S ∩ boundary T = S.filter fun v => Odd (mult T v) by ext v; rw [mem_inter, mem_filter, mem_boundary]]

theorem sum_mult (three : ∀ t ∈ T, t.card = 3) : ∑ v ∈ used T, mult T v = 3 * T.card := by
  simp only [mult, card_filter]
  rw [sum_comm, sum_congr rfl fun t ht => (?_ : _ = 3), sum_const, smul_eq_mul, mul_comm]
  rw [← card_filter, ← three t ht]
  congr 1; ext v; rw [mem_filter, mem_used]; exact ⟨fun k => k.2, fun k => ⟨⟨t, ht, k⟩, k⟩⟩

theorem frame_adj {v w : V} {t : Finset V} (ht : t ∈ T) (hv : v ∈ t) (hw : w ∈ t) (vw : v ≠ w) : (frameGraph T).Adj v w := ⟨vw, t, ht, hv, hw⟩

/-- The other two rays of a triple. -/
theorem split3 {t : Finset V} (h : t.card = 3) {v : V} (hv : v ∈ t) : ∃ a b, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ t = {v, a, b} := by
  have : (t.erase v).card = 2 := by rw [card_erase_of_mem hv, h]
  obtain ⟨a, b, ab, e⟩ := card_eq_two.1 this
  have ha : a ∈ t.erase v := by rw [e]; simp
  have hb : b ∈ t.erase v := by rw [e]; simp
  exact ⟨a, b, ab, (mem_erase.1 ha).1, (mem_erase.1 hb).1, by rw [← insert_erase hv, e]⟩

section
variable {x : V → E}

theorem frame_le (h : Bases x T) : frameGraph T ≤ orthGraph x := fun v w a => by
  obtain ⟨ne, t, ht, hv, hw⟩ := a
  exact (h t ht).isClique hv hw ne

theorem Bases.sub (h : Bases x T) {T' : Finset (Finset V)} (s : T' ⊆ T) : Bases x T' := fun t ht => h t (s ht)
theorem Bases.three (h : Bases x T) : ∀ t ∈ T, t.card = 3 := fun t ht => (h t ht).card_eq

theorem unit_of (hx : RealRays x) (h : Bases x T) : ∃ y : V → E, EvenBases.Unit y T ∧ orthGraph y = orthGraph x := by
  obtain ⟨y, y1, y2, e⟩ := EvenBases.exists_unit hx
  exact ⟨y, ⟨y1, y2.2, fun t ht => e ▸ h t ht⟩, e⟩

/-- **Two rays of the boundary with a common mate**: taking the two bases away replaces them by the other two rays. -/
theorem swap (sq : NoSquare (orthGraph x)) (h : Bases x T) {v w u : V} (vb : v ∈ boundary T) (wb : w ∈ boundary T) (vw : v ≠ w)
    (apart : ∀ v ∈ boundary T, ∀ w ∈ boundary T, ¬(frameGraph T).Adj v w) (h1 : (frameGraph T).Adj v u) (h2 : (frameGraph T).Adj w u) :
    ∃ s ∈ T, ∃ t ∈ T.erase s, ∃ a b, s = {v, u, a} ∧ t = {w, u, b} ∧ a ≠ b ∧ a ∉ boundary T ∧ b ∉ boundary T ∧ u ∉ boundary T ∧ a ≠ u ∧ b ≠ u ∧ a ≠ v ∧ b ≠ w ∧
      boundary ((T.erase s).erase t) = insert a (insert b (((boundary T).erase v).erase w)) := by
  obtain ⟨vu, s, hs, vs, us⟩ := h1; obtain ⟨wu, t, ht, wt, ut⟩ := h2
  have ub : u ∉ boundary T := fun k => apart v vb u k (frame_adj hs vs us vu)
  have ws : w ∉ s := fun k => apart v vb w wb (frame_adj hs vs k vw)
  have vt : v ∉ t := fun k => apart v vb w wb (frame_adj ht k wt vw)
  have ts : t ≠ s := fun e => ws (e ▸ wt)
  have other : ∀ {r : Finset V} {p : V}, r ∈ T → p ∈ r → u ∈ r → p ≠ u → ∃ a, r = {p, u, a} ∧ a ≠ u ∧ a ≠ p := fun {r p} hr hp hu pu => by
    obtain ⟨a, b, ab, ap, bp, e⟩ := split3 (h r hr).card_eq hp
    rw [e] at hu; simp only [mem_insert, mem_singleton] at hu
    rcases hu with k | k | k
    · exact absurd k.symm pu
    · subst k; exact ⟨b, e, ab.symm, bp⟩
    · subst k; exact ⟨a, by rw [e, pair_comm], ab, ap⟩
  obtain ⟨a, es, au, av⟩ := other hs vs us vu
  obtain ⟨b, et, bu, bw⟩ := other ht wt ut wu
  have as : a ∈ s := by rw [es]; simp
  have bt : b ∈ t := by rw [et]; simp
  have ab : a ≠ b := fun e => ts (same sq (h t ht) (h s hs) bu bt ut (e ▸ as) us)
  have ha : a ∉ boundary T := fun k => apart v vb a k (frame_adj hs vs as av.symm)
  have hb : b ∉ boundary T := fun k => apart w wb b k (frame_adj ht wt bt bw.symm)
  refine ⟨s, hs, t, mem_erase.2 ⟨ts, ht⟩, a, b, es, et, ab, ha, hb, ub, au, bu, av, bw, ?_⟩
  rw [boundary_erase (mem_erase.2 ⟨ts, ht⟩), boundary_erase hs, es, et]
  have aw : a ≠ w := fun e => ha (e ▸ wb)
  have bv : b ≠ v := fun e => hb (e ▸ vb)
  ext z
  simp only [mem_symmDiff, mem_insert, mem_singleton, mem_erase]
  by_cases z1 : z = v
  · subst z1; simp [vb, vw, vu, av.symm, bv.symm]
  by_cases z2 : z = w
  · subst z2; simp [wb, vw.symm, wu, aw.symm, bw.symm]
  by_cases z3 : z = u
  · subst z3; simp [ub, au.symm, bu.symm]
  by_cases z4 : z = a
  · subst z4; simp [ha, ab, z1, z2, z3]
  by_cases z5 : z = b
  · subst z5; simp [hb, z1, z2, z3, z4]
  simp [z1, z2, z3, z4, z5]

end
end ParityBlocks
