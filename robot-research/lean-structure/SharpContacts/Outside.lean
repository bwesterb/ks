import StrongLinks.Count
import SharpContacts.Statement

/-!
# 056bp40, section 3: the properties of the marked graphs

READ THIS.  Nothing is assumed: `marked_of` holds for any graph in which two vertices have at most one common neighbour, any old set `Q`, and any outside set `O` in which each vertex is in a triangle and has at
least three neighbours.
-/

open TriangleRules SevenAndThree Finset

namespace SharpContacts

variable {V : Type} {G : SimpleGraph V} {Q O : Finset V}

theorem mem_sup {v p : V} : p ∈ sup G Q v ↔ p ∈ Q ∧ G.Adj v p := by simp [sup]

theorem Mixed.symm {u v : V} (h : Mixed G Q O u v) : Mixed G Q O v u := ⟨h.2.1, h.1, h.2.2.1.symm, by obtain ⟨p, a, b, c⟩ := h.2.2.2; exact ⟨p, a, c, b⟩⟩

/-- **A mixed edge is in no outside triangle.** -/
theorem mixed_off (sq : NoSquare G) (dis : Disjoint Q O) {u v : V} (m : Mixed G Q O u v) {w : V} (hw : w ∈ O) (uw : G.Adj u w) : ¬G.Adj v w := fun vw => by
  obtain ⟨-, -, uv, p, pQ, up, vp⟩ := m
  have := sq u v w p uv.ne uw vw up vp
  exact disjoint_left.1 dis pQ (this ▸ hw)

open Classical in
/-- The old supporters used by the mixed edges at `v`: one for each. -/
theorem mixed_used (sq : NoSquare G) (v : V) : ∃ S ⊆ sup G Q v, S.card = mixedDeg G Q O v ∧ ∀ p ∈ S, ∃ u, Mixed G Q O v u ∧ G.Adj u p := by
  have ch : ∀ u, ∃ p, Mixed G Q O v u → p ∈ Q ∧ G.Adj v p ∧ G.Adj u p := fun u => by
    by_cases m : Mixed G Q O v u
    · obtain ⟨p, hp⟩ := m.2.2.2; exact ⟨p, fun _ => hp⟩
    · exact ⟨v, fun k => absurd k m⟩
  choose f hf using ch
  refine ⟨(O.filter fun u => Mixed G Q O v u).image f, fun p hp => ?_, card_image_of_injOn fun u hu w hw eq => ?_, fun p hp => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
    have := hf u (mem_filter.1 hu).2; exact mem_sup.2 ⟨this.1, this.2.1⟩
  · have mu := (mem_filter.1 (mem_coe.1 hu)).2; have mw := (mem_filter.1 (mem_coe.1 hw)).2
    obtain ⟨-, a, b⟩ := hf u mu
    obtain ⟨-, -, b'⟩ := hf w mw
    have eq : f u = f w := eq
    rw [← eq] at b'
    exact sq v (f u) u w a.ne mu.2.2.1 b.symm mw.2.2.1 b'.symm
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
    have m := (mem_filter.1 hu).2; exact ⟨u, m, (hf u m).2.2⟩

/-- **`r` mixed edges need `r` old supporters.** -/
theorem mixed_le (sq : NoSquare G) (v : V) : mixedDeg G Q O v ≤ (sup G Q v).card := by
  obtain ⟨S, h1, h2, -⟩ := mixed_used (Q := Q) (O := O) sq v
  rw [← h2]; exact card_le_card h1

/-- **An anchor needs two more**: the two old mates are used by no mixed edge. -/
theorem anchor_le (sq : NoSquare G) (dis : Disjoint Q O) {v : V} (a : Anchor G Q v) : mixedDeg G Q O v + 2 ≤ (sup G Q v).card := by
  classical
  obtain ⟨S, h1, h2, h3⟩ := mixed_used (Q := Q) (O := O) sq v
  obtain ⟨p, pQ, q, qQ, vp, vq, pq⟩ := a
  have no : ∀ {p q}, q ∈ Q → G.Adj v p → G.Adj v q → G.Adj p q → p ∉ S := fun {p q} qQ vp vq pq hp => by
    obtain ⟨u, m, up⟩ := h3 p hp
    -- `v` and `p` have the common neighbours `u` and `q`
    have := sq v p u q vp.ne m.2.2.1 up.symm vq pq
    exact disjoint_left.1 dis qQ (this ▸ m.2.1)
  have d : Disjoint S {p, q} := by
    rw [disjoint_insert_right, disjoint_singleton_right]; exact ⟨no qQ vp vq pq, no pQ vq vp pq.symm⟩
  rw [← h2, ← card_pair pq.ne, ← card_union_of_disjoint d]
  exact card_le_card (union_subset h1 (by simp [insert_subset_iff, mem_sup, *]))

theorem Covered.degree (h : ExtremeEights.Covered G Q O) {v : V} (hv : v ∈ O) : 3 ≤ (sup G Q v).card + outDeg G O v := by
  classical
  refine (h v hv).2.trans ?_
  have := card_union_le (sup G Q v) (O.filter fun u => G.Adj v u)
  unfold sup outDeg at *
  rw [← filter_union] at this
  convert this

theorem Covered.cover (h : ExtremeEights.Covered G Q O) {v : V} (hv : v ∈ O) : Anchor G Q v ∨ (∃ u, Mixed G Q O v u) ∨ InTriangle G O v := by
  classical
  obtain ⟨T, hT, vT, cl⟩ := (h v hv).1
  obtain ⟨p, q, t⟩ := three_of cl vT
  have side : ∀ {w}, w ∈ T → w ∈ Q ∨ w ∈ O := fun hw => mem_union.1 (by convert hT hw)
  rcases side ((t.mem p).2 (by simp)) with hp | hp <;> rcases side ((t.mem q).2 (by simp)) with hq | hq
  · exact Or.inl ⟨p, hp, q, hq, t.pq, t.pr, t.qr⟩
  · exact Or.inr (Or.inl ⟨q, hv, hq, t.pr, p, hp, t.pq, t.qr.symm⟩)
  · exact Or.inr (Or.inl ⟨p, hv, hp, t.pq, q, hq, t.pr, t.qr⟩)
  · exact Or.inr (Or.inr ⟨p, hp, q, hq, t.pq, t.pr, t.qr⟩)

/-- **All filters hold.** -/
theorem marked_of (sq : NoSquare G) (dis : Disjoint Q O) (h : ExtremeEights.Covered G Q O) : MarkedGraph G Q O where
  square := sq
  cover _ hv := Covered.cover h hv
  degree _ hv := Covered.degree h hv
  off _ _ m _ hw uw := mixed_off sq dis m hw uw
  mixed_le v _ := mixed_le sq v
  anchor_le _ _ a := anchor_le sq dis a
  isolated v hv z := by have := Covered.degree h hv; omega
  forced v hv k := by
    have a := Covered.degree h hv; have b := mixed_le (Q := Q) (O := O) sq v
    rcases k with k | k | k
    · have := anchor_le sq dis k; omega
    · omega
    · omega
  apart u _ v _ uv two eq := by
    obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.1 two
    have hp' := mem_sup.1 (eq ▸ hp); have hq' := mem_sup.1 (eq ▸ hq)
    exact pq (sq u v p q uv (mem_sup.1 hp).2 hp'.2 (mem_sup.1 hq).2 hq'.2)

/-- **With supports of at most four rays**: at most two mixed edges at an anchor; at most three at any vertex, if a support of four belongs to an anchor. -/
theorem mixed_small {v : V} (h : MarkedGraph G Q O) (hv : v ∈ O) (four : (sup G Q v).card ≤ 4) (big : (sup G Q v).card = 4 → Anchor G Q v) : (Anchor G Q v → mixedDeg G Q O v ≤ 2) ∧ mixedDeg G Q O v ≤ 3 := by
  have a : Anchor G Q v → mixedDeg G Q O v ≤ 2 := fun k => by have := h.anchor_le v hv k; omega
  refine ⟨a, ?_⟩
  have := h.mixed_le v hv
  by_cases k : (sup G Q v).card = 4
  · have := a (big k); omega
  · omega

end SharpContacts
