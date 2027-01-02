import Mathlib

/-! # Nine vertices, five edges, degrees at most two (math-model 107y, section 1)

Two different pairs of vertices of degree two, each not joined and without a common neighbour, leave one graph: two isolated vertices, a path of three and a path of four vertices. -/

open Classical Finset

namespace FewMarksThirty

variable {W : Type} [Fintype W] {H : SimpleGraph W}

theorem deg_two {v a : W} (h : H.degree v = 2) (va : H.Adj v a) : ∃ b, b ≠ a ∧ H.Adj v b ∧ ∀ c, H.Adj v c → c = a ∨ c = b := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  have : #((H.neighborFinset v).erase a) = 1 := by rw [card_erase_of_mem ((H.mem_neighborFinset v a).2 va), h]
  obtain ⟨b, hb⟩ := card_eq_one.1 this
  have m : ∀ c, c ∈ (H.neighborFinset v).erase a ↔ c = b := fun c => by rw [hb, mem_singleton]
  simp only [mem_erase, SimpleGraph.mem_neighborFinset] at m
  exact ⟨b, ((m b).2 rfl).1, ((m b).2 rfl).2, fun c hc => by by_cases e : c = a <;> [exact Or.inl e; exact Or.inr ((m c).1 ⟨e, hc⟩)]⟩

theorem deg_pos {v a : W} (va : H.Adj v a) : 1 ≤ H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact card_pos.2 ⟨a, (H.mem_neighborFinset v a).2 va⟩

theorem deg_ge_two {v a b : W} (n : a ≠ b) (va : H.Adj v a) (vb : H.Adj v b) : 2 ≤ H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_pair n]
  refine card_le_card fun w hw => ?_
  simp only [mem_insert, mem_singleton] at hw; rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl <;> assumption

/-- Both of degree two, not joined, no common neighbour: `ζ = 4`. -/
structure Four (H : SimpleGraph W) (x y : W) : Prop where
  ne : x ≠ y
  two : H.degree x = 2
  two' : H.degree y = 2
  apart : ¬H.Adj x y
  free : ∀ z, H.Adj x z → ¬H.Adj y z

theorem Four.symm {x y : W} (h : Four H x y) : Four H y x := ⟨h.ne.symm, h.two', h.two, fun k => h.apart k.symm, fun z a b => h.free z b a⟩

/-- **The fourth row of the table**: `p - x - q`, `r - y - z - s`, and `a`, `b` isolated. -/
structure Shape (H : SimpleGraph W) (x p q y z r s a b : W) : Prop where
  all : (univ : Finset W) = {x, p, q, y, z, r, s, a, b}
  nodup : [x, p, q, y, z, r, s, a, b].Nodup
  xp : H.Adj x p
  xq : H.Adj x q
  yz : H.Adj y z
  yr : H.Adj y r
  zs : H.Adj z s
  a0 : H.degree a = 0
  b0 : H.degree b = 0

set_option maxHeartbeats 1000000 in
theorem core (c9 : Fintype.card W = 9) (s10 : ∑ v, H.degree v = 10) (nt : ∀ a b c, H.Adj a b → H.Adj a c → ¬H.Adj b c)
    {x y u v z : W} (P : Four H x y) (Q : Four H u v) (ne : ¬(u = x ∧ v = y ∨ u = y ∧ v = x)) (yz : H.Adj y z) (z2 : H.degree z = 2) : ∃ p q r s a b, Shape H x p q y z r s a b := by
  have le10 : ∀ T : Finset W, ∑ v ∈ T, H.degree v ≤ 10 := fun T => s10 ▸ sum_le_sum_of_subset (subset_univ T)
  obtain ⟨r, rz, yr, yo⟩ := deg_two P.two' yz
  obtain ⟨w, wy, zw, zo⟩ := deg_two z2 yz.symm
  have zx : z ≠ x := fun e => P.apart (e ▸ yz).symm
  have rx : r ≠ x := fun e => P.apart (e ▸ yr).symm
  have wx : w ≠ x := fun e => P.free z (e ▸ zw).symm yz
  have wr : w ≠ r := fun e => nt y z r yz yr (e ▸ zw)
  by_cases xw : H.Adj x w
  · exfalso
    obtain ⟨q, qw, xq, xo⟩ := deg_two P.two xw
    have qy : q ≠ y := fun e => P.apart (e ▸ xq)
    have qz : q ≠ z := fun e => P.free q xq (e ▸ yz)
    have qr : q ≠ r := fun e => P.free q xq (e ▸ yr)
    have w2 := deg_ge_two zx zw.symm xw.symm
    have q1 := deg_pos xq.symm; have r1 := deg_pos yr.symm
    have mem : ∀ t, H.degree t = 2 → t = x ∨ t = y ∨ t = z ∨ t = w := fun t ht => by
      by_contra k; push Not at k
      by_cases tq : t = q
      · subst tq
        have := le10 {x, y, z, w, t, r}
        rw [sum_insert (by simp [P.ne, zx.symm, wx.symm, xq.ne, rx.symm]), sum_insert (by simp [yz.ne, wy.symm, qy.symm, yr.ne]), sum_insert (by simp [zw.ne, qz.symm, rz.symm]),
          sum_insert (by simp [qw.symm, wr]), sum_insert (by simp [qr]), sum_singleton, P.two, P.two', z2] at this; omega
      by_cases tr : t = r
      · subst tr
        have := le10 {x, y, z, w, q, t}
        rw [sum_insert (by simp [P.ne, zx.symm, wx.symm, xq.ne, rx.symm]), sum_insert (by simp [yz.ne, wy.symm, qy.symm, yr.ne]), sum_insert (by simp [zw.ne, qz.symm, rz.symm]),
          sum_insert (by simp [qw.symm, wr]), sum_insert (by simp [qr]), sum_singleton, P.two, P.two', z2] at this; omega
      have := le10 {t, x, y, z, w, q, r}
      rw [sum_insert (by simp [k, tq, tr]), sum_insert (by simp [P.ne, zx.symm, wx.symm, xq.ne, rx.symm]), sum_insert (by simp [yz.ne, wy.symm, qy.symm, yr.ne]), sum_insert (by simp [zw.ne, qz.symm, rz.symm]),
        sum_insert (by simp [qw.symm, wr]), sum_insert (by simp [qr]), sum_singleton, P.two, P.two', z2] at this; omega
    have n := Q.ne; have ap := Q.apart; have fr := Q.free
    rcases mem u Q.two with rfl | rfl | rfl | rfl <;> rcases mem v Q.two' with rfl | rfl | rfl | rfl <;>
      first
      | exact n rfl
      | exact ne (Or.inl ⟨rfl, rfl⟩)
      | exact ne (Or.inr ⟨rfl, rfl⟩)
      | exact ap (by assumption)
      | exact ap (SimpleGraph.Adj.symm (by assumption))
      | exact fr w xw zw
      | exact fr w zw xw
      | exact fr z yz zw.symm
      | exact fr z zw.symm yz
  · obtain ⟨p, hp⟩ : ∃ p, H.Adj x p := by
      by_contra k; push Not at k
      have := P.two; rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
      have : 0 < #(H.neighborFinset x) := by omega
      obtain ⟨p, hp⟩ := card_pos.1 this; exact k p ((H.mem_neighborFinset x p).1 hp)
    obtain ⟨q, qp, xq, xo⟩ := deg_two P.two hp
    have out : ∀ q, H.Adj x q → q ≠ y ∧ q ≠ z ∧ q ≠ r ∧ q ≠ w := fun q xq =>
      ⟨fun e => P.apart (e ▸ xq), fun e => P.free q xq (e ▸ yz), fun e => P.free q xq (e ▸ yr), fun e => xw (e ▸ xq)⟩
    obtain ⟨p1, p2, p3, p4⟩ := out p hp; obtain ⟨q1, q2, q3, q4⟩ := out q xq
    have dp := deg_pos hp.symm; have dq := deg_pos xq.symm; have dr := deg_pos yr.symm; have dw := deg_pos zw.symm
    set T : Finset W := {x, p, q, y, z, r, w} with hT
    have n1 : x ∉ ({p, q, y, z, r, w} : Finset W) := by simp [hp.ne, xq.ne, P.ne, zx.symm, rx.symm, wx.symm]
    have n2 : p ∉ ({q, y, z, r, w} : Finset W) := by simp [qp.symm, p1, p2, p3, p4]
    have n3 : q ∉ ({y, z, r, w} : Finset W) := by simp [q1, q2, q3, q4]
    have n4 : y ∉ ({z, r, w} : Finset W) := by simp [yz.ne, yr.ne, wy.symm]
    have n5 : z ∉ ({r, w} : Finset W) := by simp [rz.symm, zw.ne]
    have n6 : r ∉ ({w} : Finset W) := by simp [wr.symm]
    have cT : #T = 7 := by rw [hT, card_insert_of_notMem n1, card_insert_of_notMem n2, card_insert_of_notMem n3, card_insert_of_notMem n4, card_insert_of_notMem n5, card_insert_of_notMem n6, card_singleton]
    have zero : ∀ t ∉ T, H.degree t = 0 := fun t ht => by
      have := le10 (insert t T)
      rw [sum_insert ht, hT, sum_insert n1, sum_insert n2, sum_insert n3, sum_insert n4, sum_insert n5, sum_insert n6, sum_singleton, P.two, P.two', z2] at this; omega
    have c2 : #(Tᶜ) = 2 := by have := card_compl T; omega
    obtain ⟨a, b, ab, e⟩ := card_eq_two.1 c2
    have aT : a ∉ T := mem_compl.1 (by rw [e]; simp)
    have bT : b ∉ T := mem_compl.1 (by rw [e]; simp)
    refine ⟨p, q, r, w, a, b, ?_, ?_, hp, xq, yz, yr, zw, zero a aT, zero b bT⟩
    · rw [← union_compl T, e, hT]; ext t; simp only [mem_union, mem_insert, mem_singleton]; simp only [or_assoc]
    · simp only [hT, mem_insert, mem_singleton, not_or] at n1 n2 n3 n4 n5 n6 aT bT
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := aT; obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bT
      refine ⟨⟨n1.1, n1.2.1, n1.2.2.1, n1.2.2.2.1, n1.2.2.2.2.1, n1.2.2.2.2.2, Ne.symm a1, Ne.symm b1⟩, ⟨n2.1, n2.2.1, n2.2.2.1, n2.2.2.2.1, n2.2.2.2.2, Ne.symm a2, Ne.symm b2⟩,
        ⟨n3.1, n3.2.1, n3.2.2.1, n3.2.2.2, Ne.symm a3, Ne.symm b3⟩, ⟨n4.1, n4.2.1, n4.2.2, Ne.symm a4, Ne.symm b4⟩, ⟨n5.1, n5.2, Ne.symm a5, Ne.symm b5⟩, ⟨n6, Ne.symm a6, Ne.symm b6⟩, ⟨Ne.symm a7, Ne.symm b7⟩, ab⟩

set_option maxHeartbeats 1000000 in
/-- **The table**: two different pairs with `ζ = 4` occur only in the fourth row. -/
theorem shape (c9 : Fintype.card W = 9) (s10 : ∑ v, H.degree v = 10) (nt : ∀ a b c, H.Adj a b → H.Adj a c → ¬H.Adj b c)
    {x y u v : W} (P : Four H x y) (Q : Four H u v) (ne : ¬(u = x ∧ v = y ∨ u = y ∧ v = x)) : ∃ x p q y z r s a b, Shape H x p q y z r s a b := by
  have le10 : ∀ T : Finset W, ∑ v ∈ T, H.degree v ≤ 10 := fun T => s10 ▸ sum_le_sum_of_subset (subset_univ T)
  -- a third vertex of degree two
  obtain ⟨z, z2, nx, ny⟩ : ∃ z, H.degree z = 2 ∧ z ≠ x ∧ z ≠ y := by
    by_contra k; push Not at k
    have a := k u Q.two; have b := k v Q.two'; have n := Q.ne
    by_cases ux : u = x
    · exact ne (Or.inl ⟨ux, b fun e => n (ux.trans e.symm)⟩)
    · exact ne (Or.inr ⟨a ux, by by_contra vx; exact n ((a ux).trans (b vx).symm)⟩)
  by_cases yz : H.Adj y z
  · obtain ⟨p, q, r, s, a, b, h⟩ := core c9 s10 nt P Q ne yz z2; exact ⟨_, _, _, _, _, _, _, _, _, h⟩
  by_cases xz : H.Adj x z
  · obtain ⟨p, q, r, s, a, b, h⟩ := core c9 s10 nt P.symm Q (fun h => ne h.symm) xz z2; exact ⟨_, _, _, _, _, _, _, _, _, h⟩
  exfalso
  have nb : ∀ v, H.degree v = 2 → ∃ p, H.Adj v p := fun v hv => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv
    obtain ⟨p, hp⟩ := card_pos.1 (show 0 < #(H.neighborFinset v) by omega); exact ⟨p, (H.mem_neighborFinset v p).1 hp⟩
  obtain ⟨p, xp⟩ := nb x P.two; obtain ⟨q, qp, xq, -⟩ := deg_two P.two xp
  obtain ⟨r, yr⟩ := nb y P.two'; obtain ⟨s, sr, ys, -⟩ := deg_two P.two' yr
  obtain ⟨t, zt⟩ := nb z z2
  have out : ∀ q, H.Adj x q → q ≠ y ∧ q ≠ z ∧ q ≠ r ∧ q ≠ s := fun q xq =>
    ⟨fun e => P.apart (e ▸ xq), fun e => xz (e ▸ xq), fun e => P.free q xq (e ▸ yr), fun e => P.free q xq (e ▸ ys)⟩
  have out' : ∀ q, H.Adj y q → q ≠ x ∧ q ≠ z := fun q yq => ⟨fun e => P.apart (e ▸ yq).symm, fun e => yz (e ▸ yq)⟩
  obtain ⟨p1, p2, p3, p4⟩ := out p xp; obtain ⟨q1, q2, q3, q4⟩ := out q xq
  obtain ⟨r1, r2⟩ := out' r yr; obtain ⟨s1, s2⟩ := out' s ys
  have dp := deg_pos xp.symm; have dq := deg_pos xq.symm; have dr := deg_pos yr.symm; have ds := deg_pos ys.symm; have dt := deg_pos zt.symm
  have n1 : z ∉ ({x, y, p, q, r, s} : Finset W) := by simp [nx, ny, p2.symm, q2.symm, r2.symm, s2.symm]
  have n2 : x ∉ ({y, p, q, r, s} : Finset W) := by simp [P.ne, xp.ne, xq.ne, r1.symm, s1.symm]
  have n3 : y ∉ ({p, q, r, s} : Finset W) := by simp [p1.symm, q1.symm, yr.ne, ys.ne]
  have n4 : p ∉ ({q, r, s} : Finset W) := by simp [qp.symm, p3, p4]
  have n5 : q ∉ ({r, s} : Finset W) := by simp [q3, q4]
  have n6 : r ∉ ({s} : Finset W) := by simp [sr.symm]
  by_cases h : t ∈ ({z, x, y, p, q, r, s} : Finset W)
  · have := le10 {z, x, y, p, q, r, s}
    rw [sum_insert n1, sum_insert n2, sum_insert n3, sum_insert n4, sum_insert n5, sum_insert n6, sum_singleton, P.two, P.two', z2] at this
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zt.ne rfl
    · exact xz zt.symm
    · exact yz zt.symm
    · have := deg_ge_two nx zt.symm xp.symm; omega
    · have := deg_ge_two nx zt.symm xq.symm; omega
    · have := deg_ge_two ny zt.symm yr.symm; omega
    · have := deg_ge_two ny zt.symm ys.symm; omega
  · have := le10 (insert t {z, x, y, p, q, r, s})
    rw [sum_insert h, sum_insert n1, sum_insert n2, sum_insert n3, sum_insert n4, sum_insert n5, sum_insert n6, sum_singleton, P.two, P.two', z2] at this
    omega

end FewMarksThirty
