import ThreeNeighbours.Span

/-!
# The accounting identity (1) of 090

READ THIS.  For any graph without a ring of four and any list of its triangles: `identity` is (1) as in the text, in whole numbers; `term_nonneg`: every term after `|H|` is nonnegative; so
`part_le`: any part of the sum gives a lower bound for the sum of the `k(x)`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules
open SixResidual (times)

namespace ThreeNeighbours

variable {V : Type} {G : SimpleGraph V} {F : Finset (Finset V)} {S : Finset V}

/-- The right angles of real rays and any list of their bases. -/
theorem listed {x : V → E} (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, Exchange.IsBase x t) : Listed (orthGraph x) F := ⟨SevenApart.noSquare hx, hF⟩

theorem independent {x : V → E} (hS : Cutting.NoRightAngle x (S : Set V)) : ∀ s ∈ S, ∀ s' ∈ S, ¬(orthGraph x).Adj s s' := fun s hs s' hs' a => hS s hs s' hs' a.1 a.2

namespace Listed
variable (L : Listed G F)
include L

theorem adj {t : Finset V} (ht : t ∈ F) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) : G.Adj a b := (L.clique t ht).1 ha hb h

/-- A ray joined to two rays of a base belongs to it. -/
theorem close {t : Finset V} (ht : t ∈ F) {v y z : V} (hy : y ∈ t) (hz : z ∈ t) (hyz : y ≠ z) (h1 : G.Adj v y) (h2 : G.Adj v z) : v ∈ t := by
  obtain ⟨w, hw, h⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {y, z}) (t := t) (by rw [(L.clique t ht).2]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  by_cases e : v = w
  · rwa [e]
  · exact absurd h2.symm (L.sq v y w z e hyz h1 (L.adj ht hy hw (Ne.symm h.1)) (L.adj ht hw hz h.2))

/-- Two bases with two common rays are equal. -/
theorem base_eq {s t : Finset V} (hs : s ∈ F) (ht : t ∈ F) {a b : V} (hab : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (a't : a ∈ t) (bt : b ∈ t) : s = t := by
  refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) (by rw [(L.clique t ht).2, (L.clique s hs).2])
  by_cases h1 : d = a
  · rwa [h1]
  by_cases h2 : d = b
  · rwa [h2]
  exact L.close ht a't bt hab (L.adj hs hd as h1) (L.adj hs hd bs h2)

end Listed

theorem mem_nbrs {y : V} : y ∈ nbrs G F S ↔ (∃ t ∈ F, y ∈ t) ∧ ∃ s ∈ S, G.Adj s y := by simp [nbrs, raysOf]

theorem split_times (y : V) : cc F S y + ((unhit F S).filter fun t => y ∈ t).card = times F y := by
  unfold cc hit unhit times
  rw [Finset.filter_filter, Finset.filter_filter, ← Finset.card_filter_add_card_filter_not (s := F.filter fun t => y ∈ t) (fun t => ∃ s ∈ S, s ∈ t), Finset.filter_filter, Finset.filter_filter]
  congr 2 <;> ext t <;> simp only [Finset.mem_filter, not_exists, not_and] <;> tauto

theorem hit_add_unhit : (hit F S).card + (unhit F S).card = F.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := F) (fun t => ∃ s ∈ S, s ∈ t)]
  unfold hit unhit; congr 2; ext t; simp only [Finset.mem_filter]; push Not; rfl

theorem cc_le (y : V) : cc F S y ≤ times F y := by have := split_times (F := F) (S := S) y; omega

/-- `H` consists of the neighbours of `S` that are on an unhit base: `c(y) < r(y)`. -/
theorem survivors_eq : survivors G F S = (nbrs G F S).filter fun y => cc F S y < times F y := by
  ext y
  have h := split_times (F := F) (S := S) y
  rw [Finset.mem_filter, mem_nbrs, mem_survivors]
  have e : cc F S y < times F y ↔ ∃ t ∈ F, (∀ s ∈ S, s ∉ t) ∧ y ∈ t := by
    rw [show (cc F S y < times F y ↔ 0 < ((unhit F S).filter fun t => y ∈ t).card) by omega, Finset.card_pos]
    constructor
    · rintro ⟨t, ht⟩
      simp only [unhit, Finset.mem_filter] at ht
      exact ⟨t, ht.1.1, ht.1.2, ht.2⟩
    · rintro ⟨t, h1, h2, h3⟩
      exact ⟨t, by simp only [unhit, Finset.mem_filter]; exact ⟨⟨h1, h2⟩, h3⟩⟩
  rw [e]
  constructor
  · rintro ⟨⟨t, h1, h2, h3⟩, h4⟩; exact ⟨⟨⟨t, h1, h3⟩, h4⟩, t, h1, h2, h3⟩
  · rintro ⟨⟨-, h4⟩, h5⟩; exact ⟨h5, h4⟩

theorem dd_pos {y : V} (hy : y ∈ nbrs G F S) : 1 ≤ dd G S y := by
  obtain ⟨-, s, hs, a⟩ := mem_nbrs.1 hy
  exact Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, a⟩⟩

section
variable (L : Listed G F) (hS : ∀ s ∈ S, ∀ s' ∈ S, ¬G.Adj s s')
include L hS

/-- The pairs (selected neighbour of `y`, base of `y` with this neighbour) are the hit bases of `y`. -/
theorem removed {y : V} (hy : y ∈ nbrs G F S) : ((S ×ˢ F).filter fun p => G.Adj p.1 y ∧ y ∈ p.2 ∧ p.1 ∈ p.2).card = cc F S y := by
  obtain ⟨-, s₀, hs₀, a₀⟩ := mem_nbrs.1 hy
  unfold cc
  refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp p' hp' e => ?_) fun t ht => ?_
  · obtain ⟨h1, -, h3, h4⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(Finset.mem_product.1 h1).2, p.1, (Finset.mem_product.1 h1).1, h4⟩, h3⟩
  · obtain ⟨h1, -, h3, h4⟩ := Finset.mem_filter.1 hp; obtain ⟨h1', -, -, h4'⟩ := Finset.mem_filter.1 hp'
    have h1 := Finset.mem_product.1 h1; have h1' := Finset.mem_product.1 h1'
    have e : p.2 = p'.2 := e
    refine Prod.ext (by_contra fun n => ?_) e
    exact hS _ h1.1 _ h1'.1 (L.adj h1.2 h4 (by rw [e]; exact h4') n)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨h3, s, hs, h4⟩ := Finset.mem_filter.1 h1
    refine ⟨(s, t), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, h3⟩, L.adj h3 h4 h2 ?_, h2, h4⟩, rfl⟩
    rintro rfl; exact hS _ hs₀ _ hs a₀

/-- What `y` contributes: `r(y) d(y) - c(y)`. -/
theorem contribution {y : V} (hy : y ∈ nbrs G F S) :
    ((S ×ˢ F).filter fun p => G.Adj p.1 y ∧ y ∈ p.2 ∧ p.1 ∉ p.2).card + cc F S y = times F y * dd G S y := by
  rw [← removed L hS hy]
  have h : ((S ×ˢ F).filter fun p => G.Adj p.1 y ∧ y ∈ p.2).card = times F y * dd G S y := by
    unfold dd times
    rw [mul_comm, ← Finset.card_product]
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_product]; tauto
  rw [← h, ← Finset.card_filter_add_card_filter_not (s := (S ×ˢ F).filter fun p => G.Adj p.1 y ∧ y ∈ p.2) (fun p => p.1 ∉ p.2), Finset.filter_filter, Finset.filter_filter]
  congr 2 <;> ext p <;> simp only [Finset.mem_filter] <;> tauto

omit hS in
/-- A base missing `s` contains at most one neighbour of `s`, so the sum of the `k` counts pairs (base, neighbour). -/
theorem sum_reach : ∑ s ∈ S, reach G F s = ∑ y ∈ nbrs G F S, ((S ×ˢ F).filter fun p => G.Adj p.1 y ∧ y ∈ p.2 ∧ p.1 ∉ p.2).card := by
  have e : ∑ s ∈ S, reach G F s = ((S ×ˢ F).filter fun p => p.1 ∉ p.2 ∧ ∃ y ∈ p.2, G.Adj p.1 y).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun s _ => by unfold reach; rw [Finset.card_filter]
  simp_rw [e, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
  rw [← Finset.card_filter]
  split_ifs with h
  · obtain ⟨h3, y, h4, h5⟩ := h
    symm; rw [Finset.card_eq_one]
    refine ⟨y, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨mem_nbrs.2 ⟨⟨_, h2, h4⟩, _, h1, h5⟩, h5, h4, h3⟩, fun z hz => ?_⟩⟩
    obtain ⟨-, h6, h7, -⟩ := Finset.mem_filter.1 hz
    exact by_contra fun n => h3 (L.close h2 h7 h4 n h6 h5)
  · symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun y _ h' => h ⟨h'.2.2, y, h'.2.1, h'.1⟩

/-- **(1)**: the sum of `k(x)` over the selection is `|H|` and the sum of `r(y) d(y) - c(y) - [c(y) < r(y)]` over its neighbours `y`. -/
theorem identity : ((∑ s ∈ S, reach G F s : ℕ) : ℤ) =
    (survivors G F S).card + ∑ y ∈ nbrs G F S, ((times F y : ℤ) * dd G S y - cc F S y - if cc F S y < times F y then 1 else 0) := by
  have h : ((survivors G F S).card : ℤ) = ∑ y ∈ nbrs G F S, if cc F S y < times F y then 1 else 0 := by rw [survivors_eq, Finset.card_filter]; push_cast; rfl
  rw [h, ← Finset.sum_add_distrib, sum_reach L, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have := contribution L hS hy
  zify at this
  rw [← this]; ring

omit L hS in
/-- **Every term of the sum is nonnegative.** -/
theorem term_nonneg {y : V} (hy : y ∈ nbrs G F S) : 0 ≤ (times F y : ℤ) * dd G S y - cc F S y - if cc F S y < times F y then 1 else 0 := by
  have h1 := cc_le (F := F) (S := S) y
  have h2 : times F y * 1 ≤ times F y * dd G S y := Nat.mul_le_mul_left _ (dd_pos hy)
  zify at h1 h2
  split_ifs with h
  · zify at h; linarith
  · linarith

/-- **Any set `A` of neighbours gives a lower bound.** -/
theorem part_le {A : Finset V} (hA : A ⊆ nbrs G F S) :
    ((survivors G F S).card : ℤ) + ∑ y ∈ A, ((times F y : ℤ) * dd G S y - cc F S y - if cc F S y < times F y then 1 else 0) ≤ ((∑ s ∈ S, reach G F s : ℕ) : ℤ) := by
  rw [identity L hS]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hA fun y hy _ => term_nonneg hy)

end

end ThreeNeighbours
