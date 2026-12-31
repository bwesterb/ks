import CompleteSeven.Statement
import CompleteSeven.Data

/-!
# 056bp37, section 1: the outside rays with at least two old supporters

READ THIS.  Nothing is assumed: the 21 old rays have the exact coordinates of 056bp23 (`Config`), and all facts of the "geometry calculation" that the text uses are checked by the kernel.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree ThirtyContacts Finset

namespace CompleteSeven

abbrev Row := ℕ × ℕ × ℕ × Vec
/-- The mask as a set. -/
def bitsF (m : ℕ) : Finset (Fin 21) := univ.filter fun k => m.testBit k = true

/-! ### Kernel checks -/

theorem rows_mem : ∀ i j : Fin 21, i < j → common i j = false → ∃ r ∈ rows, r.1 = i ∧ r.2.1 = j := by decide +kernel
theorem rows_cross : ∀ r ∈ rows, cross (coord r.1) (coord r.2.1) = r.2.2.2 := by decide +kernel
theorem rows_mask : ∀ r ∈ rows, ∀ k : Fin 21, r.2.2.1.testBit k = true ↔ dot r.2.2.2 (coord k) = (0, 0, 0) := by decide +kernel
theorem rows_le : ∀ r ∈ rows, (bitsF r.2.2.1).card ≤ 3 := by decide +kernel
theorem rows_anchor : ∀ r ∈ rows, ∀ i j : Fin 21, r.2.2.1.testBit i = true → r.2.2.1.testBit j = true → edge i j = true → (bitsF r.2.2.1).card = 2 := by decide +kernel
theorem rows_three : ∀ r ∈ rows, (bitsF r.2.2.1).card = 3 → r.2.2.1 ∈ threes := by decide +kernel
/-- A right angle between two fixed rays: both supports have two members, which are not at a right angle. -/
theorem rows_dot : ∀ r ∈ rows, ∀ s ∈ rows, dot r.2.2.2 s.2.2.2 = (0, 0, 0) → (bitsF r.2.2.1).card = 2 ∧ edge r.1 r.2.1 = false := by decide +kernel
theorem rows_two : ∀ r ∈ rows, ((rows.filter fun s => dot r.2.2.2 s.2.2.2 = (0, 0, 0)).map fun s => s.2.2.1).toFinset.card ≤ 2 := by decide +kernel
theorem rows_one : ∀ r ∈ rows, ((rows.filter fun s => dot r.2.2.2 s.2.2.2 = (0, 0, 0) ∧ r.2.2.1 &&& s.2.2.1 ≠ 0).map fun s => s.2.2.1).toFinset.card ≤ 1 := by decide +kernel
/-- The nine anchors. -/
def nine : List Row := rows.filter fun r => edge r.1 r.2.1 = true
/-- The common perpendicular of two anchors: an old ray, or without old supporters and without a third anchor. -/
theorem nine_pair : ∀ r ∈ nine, ∀ s ∈ nine, r.2.2.1 = s.2.2.1 ∨ (∃ k : Fin 21, dot (coord k) r.2.2.2 = (0, 0, 0) ∧ dot (coord k) s.2.2.2 = (0, 0, 0)) ∨
    (∀ k : Fin 21, dot (cross r.2.2.2 s.2.2.2) (coord k) ≠ (0, 0, 0)) ∧ ∀ q ∈ nine, dot (cross r.2.2.2 s.2.2.2) q.2.2.2 = (0, 0, 0) → q.2.2.1 = r.2.2.1 ∨ q.2.2.1 = s.2.2.1 := by decide +kernel

/-! ### Fixed rays -/

section
variable {V : Type} {x : V → E} {old : Fin 21 → V} {X Y Z : E} {t C : ℝ} (h : Config x old X Y Z t C)

theorem mem_sup {G' : SimpleGraph V} {v : V} {i : Fin 21} : i ∈ sup G' old v ↔ G'.Adj v (old i) := by simp [sup]

/-- `r` is the row of the outside ray `v`. -/
structure Shows (X Y Z : E) (t : ℝ) (x : V → E) (old : Fin 21 → V) (v : V) (r : Row) : Prop where
  mem : r ∈ rows
  has : Has X Y Z t (x v) r.2.2.2
  sup_eq : sup (orthGraph x) old v = bitsF r.2.2.1

include h

/-- Two old supporters of an outside ray have no common old neighbour, and give a row. -/
theorem row_of {v : V} (o : Outside old v) {i j : Fin 21} (ij : i < j) (hi : i ∈ sup (orthGraph x) old v) (hj : j ∈ sup (orthGraph x) old v) : ∃ r, Shows X Y Z t x old v r ∧ r.1 = i ∧ r.2.1 = j := by
  rw [mem_sup] at hi hj
  have ne : old i ≠ old j := h.injective.ne ij.ne
  have com : common i j = false := by
    by_contra k
    obtain ⟨k, k1, k2⟩ := h.common_iff (i := i) (j := j) (by simpa using k)
    exact o k (h.sq (old i) (old j) v (old k) ne hi.symm hj.symm ((h.adj k i).2 k1).symm ((h.adj k j).2 k2).symm)
  obtain ⟨r, hr, e1, e2⟩ := rows_mem i j ij com
  have hv : Has X Y Z t (x v) r.2.2.2 := by
    rw [← rows_cross r hr, e1, e2]
    exact Has.cross h.cubic (h.has i) (h.has j) (h.ne_zero v) (indep h.ne_zero h.lines ne) hi.2 hj.2
  refine ⟨r, ⟨hr, hv, ?_⟩, e1, e2⟩
  ext k
  rw [mem_sup, bitsF, mem_filter, and_iff_right (mem_univ k), rows_mask r hr k, ← Has.dot h.cubic hv (h.has k)]
  exact ⟨fun a => a.2, h.adj_of⟩

theorem row_of_fixed {v : V} (f : Fixed (orthGraph x) old v) : ∃ r, Shows X Y Z t x old v r := by
  obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.1 f.2
  rcases lt_or_gt_of_ne ij with k | k
  · obtain ⟨r, hr, -⟩ := row_of h f.1 k hi hj; exact ⟨r, hr⟩
  · obtain ⟨r, hr, -⟩ := row_of h f.1 k hj hi; exact ⟨r, hr⟩

/-- An anchor has one of the nine rows. -/
theorem row_of_anchor {v : V} (a : Anchor (orthGraph x) old v) : ∃ r ∈ nine, Shows X Y Z t x old v r := by
  obtain ⟨o, i, j, hi, hj, ij⟩ := a
  have e := (h.adj i j).1 ij
  rcases lt_or_gt_of_ne (fun k : i = j => ij.ne (by rw [k])) with k | k
  · obtain ⟨r, hr, e1, e2⟩ := row_of h o k hi hj
    exact ⟨r, List.mem_filter.2 ⟨hr.mem, by rw [e1, e2, e]; rfl⟩, hr⟩
  · obtain ⟨r, hr, e1, e2⟩ := row_of h o k hj hi
    exact ⟨r, List.mem_filter.2 ⟨hr.mem, by rw [e1, e2, edge_symm, e]; rfl⟩, hr⟩

omit h in
theorem Anchor.fixed {v : V} (a : Anchor (orthGraph x) old v) : Fixed (orthGraph x) old v := by
  obtain ⟨o, i, j, hi, hj, ij⟩ := a
  exact ⟨o, one_lt_card.2 ⟨i, hi, j, hj, fun k => ij.ne (by rw [k])⟩⟩

/-- A fixed ray is determined by its support. -/
theorem sup_injective {v w : V} (f : Fixed (orthGraph x) old v) (e : sup (orthGraph x) old v = sup (orthGraph x) old w) : v = w := by
  obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.1 f.2
  have hi' := e ▸ hi; have hj' := e ▸ hj
  rw [mem_sup] at hi hj hi' hj'
  exact h.sq (old i) (old j) v w (h.injective.ne ij) hi.symm hj.symm hi'.symm hj'.symm

/-- **At most three old supporters.** -/
theorem sup_le {v : V} (o : Outside old v) : (sup (orthGraph x) old v).card ≤ 3 := by
  by_cases k : 2 ≤ (sup (orthGraph x) old v).card
  · obtain ⟨r, hr⟩ := row_of_fixed h ⟨o, k⟩
    rw [hr.sup_eq]; exact rows_le r hr.mem
  · omega

/-- **An anchor has exactly two**: it completes exactly one old pair. -/
theorem anchor_two {v : V} (a : Anchor (orthGraph x) old v) : (sup (orthGraph x) old v).card = 2 := by
  obtain ⟨r, hr⟩ := row_of_fixed h a.fixed
  obtain ⟨-, i, j, hi, hj, ij⟩ := a
  rw [hr.sup_eq] at hi hj ⊢
  exact rows_anchor r hr.mem i j (mem_filter.1 hi).2 (mem_filter.1 hj).2 ((h.adj i j).1 ij)

theorem dot_of {v w : V} {p q : Vec} (hv : Has X Y Z t (x v) p) (hw : Has X Y Z t (x w) q) (a : (orthGraph x).Adj v w) : dot p q = (0, 0, 0) := (Has.dot h.cubic hv hw).1 a.2

/-- **Anchors and rays with three old supporters have no fixed neighbour.** -/
theorem isolated {v : V} (k : Anchor (orthGraph x) old v ∨ Outside old v ∧ (sup (orthGraph x) old v).card = 3) {u : V} (f : Fixed (orthGraph x) old u) : ¬(orthGraph x).Adj v u := fun a => by
  obtain ⟨s, hs⟩ := row_of_fixed h f
  rcases k with k | k
  · obtain ⟨r, hr, sr⟩ := row_of_anchor h k
    have := (rows_dot r sr.mem s hs.mem (dot_of h sr.has hs.has a)).2
    have e := (List.mem_filter.1 hr).2
    rw [this] at e; exact absurd e (by decide)
  · obtain ⟨r, hr⟩ := row_of_fixed h (v := v) ⟨k.1, by omega⟩
    have := (rows_dot r hr.mem s hs.mem (dot_of h hr.has hs.has a)).1
    rw [← hr.sup_eq, k.2] at this; omega

/-- Different fixed rays with rows in a list are at most as many as the masks in the list. -/
theorem card_le_masks {S : Finset V} (hS : ∀ v ∈ S, Fixed (orthGraph x) old v) {L : List Row} (hL : ∀ v ∈ S, ∃ r ∈ L, sup (orthGraph x) old v = bitsF r.2.2.1) : S.card ≤ (L.map fun s => s.2.2.1).toFinset.card := by
  classical
  refine le_trans ?_ (card_image_le (f := bitsF))
  refine card_le_card_of_injOn (sup (orthGraph x) old) (fun v hv => ?_) fun v hv w _ e => sup_injective h (hS v hv) e
  obtain ⟨r, hr, e⟩ := hL v hv
  exact mem_coe.2 (mem_image.2 ⟨r.2.2.1, List.mem_toFinset.2 (List.mem_map.2 ⟨r, hr, rfl⟩), e.symm⟩)

open Classical in
/-- **At most three rays with three old supporters.** -/
theorem three_threes [Fintype V] : (univ.filter fun v => Outside old v ∧ (sup (orthGraph x) old v).card = 3).card ≤ 3 := by
  refine (card_le_card_of_injOn (t := (threes.toFinset.image bitsF)) (sup (orthGraph x) old) (fun v hv => ?_) fun v hv w _ e => ?_).trans (by decide +kernel)
  · obtain ⟨o, c⟩ := (mem_filter.1 (mem_coe.1 hv)).2
    obtain ⟨r, hr⟩ := row_of_fixed h (v := v) ⟨o, by omega⟩
    rw [hr.sup_eq] at c ⊢
    exact mem_coe.2 (mem_image.2 ⟨_, List.mem_toFinset.2 (rows_three r hr.mem c), rfl⟩)
  · obtain ⟨o, c⟩ := (mem_filter.1 (mem_coe.1 hv)).2
    exact sup_injective h ⟨o, by omega⟩ e

open Classical in
/-- **A fixed ray has at most two fixed neighbours.** -/
theorem fixed_two [Fintype V] {v : V} (f : Fixed (orthGraph x) old v) : (univ.filter fun u => Fixed (orthGraph x) old u ∧ (orthGraph x).Adj v u).card ≤ 2 := by
  obtain ⟨r, hr⟩ := row_of_fixed h f
  refine (card_le_masks h (fun u hu => (mem_filter.1 hu).2.1) fun u hu => ?_).trans (rows_two r hr.mem)
  obtain ⟨fu, a⟩ := (mem_filter.1 hu).2
  obtain ⟨s, hs⟩ := row_of_fixed h fu
  exact ⟨s, List.mem_filter.2 ⟨hs.mem, decide_eq_true (dot_of h hr.has hs.has a)⟩, hs.sup_eq⟩

open Classical in
/-- **At most one of them by a mixed edge.** -/
theorem fixed_mixed [Fintype V] {v : V} (f : Fixed (orthGraph x) old v) : (univ.filter fun u => Fixed (orthGraph x) old u ∧ Mixed (orthGraph x) old v u).card ≤ 1 := by
  obtain ⟨r, hr⟩ := row_of_fixed h f
  refine (card_le_masks h (fun u hu => (mem_filter.1 hu).2.1) fun u hu => ?_).trans (rows_one r hr.mem)
  obtain ⟨fu, -, -, a, i, h1, h2⟩ := (mem_filter.1 hu).2
  obtain ⟨s, hs⟩ := row_of_fixed h fu
  refine ⟨s, List.mem_filter.2 ⟨hs.mem, decide_eq_true ⟨dot_of h hr.has hs.has a, fun z => ?_⟩⟩, hs.sup_eq⟩
  rw [hr.sup_eq] at h1; rw [hs.sup_eq] at h2
  have := Nat.testBit_and r.2.2.1 s.2.2.1 i
  rw [z, (mem_filter.1 h1).2, (mem_filter.1 h2).2, Nat.zero_testBit] at this
  exact absurd this (by decide)

/-- **An outside ray at a right angle to two anchors** has no old supporter and no third anchor. -/
theorem two_anchors {v u w : V} (o : Outside old v) (hu : Anchor (orthGraph x) old u) (hw : Anchor (orthGraph x) old w) (uw : u ≠ w) (vu : (orthGraph x).Adj v u) (vw : (orthGraph x).Adj v w) :
    sup (orthGraph x) old v = ∅ ∧ ∀ z, Anchor (orthGraph x) old z → (orthGraph x).Adj v z → z = u ∨ z = w := by
  obtain ⟨r, r9, hr⟩ := row_of_anchor h hu
  obtain ⟨s, s9, hs⟩ := row_of_anchor h hw
  have hv := Has.cross h.cubic hr.has hs.has (h.ne_zero v) (indep h.ne_zero h.lines uw) vu.2 vw.2
  rcases nine_pair r r9 s s9 with e | ⟨k, k1, k2⟩ | ⟨k1, k2⟩
  · exact absurd (sup_injective h hu.fixed (by rw [hr.sup_eq, hs.sup_eq, e])) uw
  · have a1 := h.adj_of ((Has.dot h.cubic (h.has k) hr.has).2 k1)
    have a2 := h.adj_of ((Has.dot h.cubic (h.has k) hs.has).2 k2)
    exact absurd (h.sq u w v (old k) uw vu.symm vw.symm a1.symm a2.symm) (o k)
  · refine ⟨eq_empty_of_forall_notMem fun i hi => k1 i (dot_of h hv (h.has i) (mem_sup.1 hi)), fun z hz a => ?_⟩
    obtain ⟨q, q9, hq⟩ := row_of_anchor h hz
    rcases k2 q q9 (dot_of h hv hq.has a) with e | e
    · exact Or.inl (sup_injective h hz.fixed (by rw [hq.sup_eq, hr.sup_eq, e]))
    · exact Or.inr (sup_injective h hz.fixed (by rw [hq.sup_eq, hs.sup_eq, e]))

end
end CompleteSeven
