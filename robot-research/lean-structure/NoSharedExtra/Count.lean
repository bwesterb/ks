import NoSharedExtra.Statement
import SmallCuts.Basics
import OrdinaryExtra.Main

/-! # The counts of section 1 -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together triangle)
open CommonMate (Extra extraDeg)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open LooseFull (Bas bg Full Flat kk)
open EightOffFrame (off side)
open InternalRays (NoFull)

namespace NoSharedExtra

variable {V : Type} [Fintype V] {x : V → E} {u v : V}

/-- The two bases of an ordinary ray. -/
theorem two_bases (u2 : mul (orthGraph x) u = 2) : ∃ A ∈ bases (orthGraph x), ∃ B ∈ bases (orthGraph x), A ≠ B ∧ u ∈ A ∧ u ∈ B ∧ ∀ t ∈ bases (orthGraph x), u ∈ t → t = A ∨ t = B := by
  rw [LooseFull.mul_eq] at u2
  obtain ⟨A, B, AB, e⟩ := Finset.card_eq_two.1 u2
  have mA := Finset.mem_filter.1 (e ▸ Finset.mem_insert_self A {B})
  have mB := Finset.mem_filter.1 (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  refine ⟨A, mA.1, B, mB.1, AB, mA.2, mB.2, fun t ht ut => ?_⟩
  have : t ∈ (bases (orthGraph x)).filter fun t => u ∈ t := Finset.mem_filter.2 ⟨ht, ut⟩
  rw [e] at this; simpa using this

/-- **`k(u) = 2 + s₁`**. -/
theorem kk_eq (a : Extra (orthGraph x) u v) (v2 : mul (orthGraph x) v = 2) : kk (orthGraph x) u = 2 + (side x {u, v} u).card := by
  rw [← v2, LooseFull.mul_eq, ← Finset.card_union_of_disjoint]
  · unfold kk; congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_union, EightOffFrame.side, EightOffFrame.off, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨ht, ut, h⟩
      by_cases vt : v ∈ t
      exacts [Or.inl ⟨ht, vt⟩, Or.inr ⟨⟨ht, ut, vt⟩, h⟩]
    · rintro (⟨ht, vt⟩ | ⟨⟨ht, ut, vt⟩, h⟩)
      exacts [⟨ht, fun ut => a.2 ⟨t, ht, ut, vt⟩, v, vt, a.1⟩, ⟨ht, ut, h⟩]
  · rw [Finset.disjoint_left]; intro t h1 h2
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2 v (by simp) (Finset.mem_filter.1 h1).2

/-- A further extra neighbour gives a side. -/
theorem side_of_extra (h : Flat x) (a : Extra (orthGraph x) u v) {w : V} (b : Extra (orthGraph x) u w) (n : w ≠ v) : 1 ≤ (side x {u, v} u).card := by
  have : 0 < mul (orthGraph x) w := by have := h.once_or_twice w; omega
  rw [LooseFull.mul_eq] at this
  obtain ⟨t, ht⟩ := Finset.card_pos.1 this
  obtain ⟨ht, wt⟩ := Finset.mem_filter.1 ht
  refine Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ht, fun z hz zt => ?_⟩, w, wt, b.1⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact b.2 ⟨t, ht, zt, wt⟩
  · exact a.2 ⟨_, triangle a.1 b.1 (LooseFull.base_adj ht zt wt n.symm), by simp, by simp⟩

/-- **The deletion of section 1**: an ordinary ray without ordinary mates has at least two extra neighbours. -/
theorem two_extras (Z : ForcedOne.OneNeeds 25) (h : Flat x) (u2 : mul (orthGraph x) u = 2) (z : sharedMates (orthGraph x) u = 0) : 2 ≤ extraDeg (orthGraph x) u := by
  by_contra k
  obtain ⟨A, hA, B, hB, AB, uA, uB, only⟩ := two_bases u2
  have cA := LooseFull.base_card hA; have cB := LooseFull.base_card hB
  have hD : (A ∪ B).card = 5 := by
    have i : A ∩ B = {u} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun ⟨a, b⟩ => ?_, fun e => e ▸ ⟨uA, uB⟩⟩
      by_contra n
      exact AB (LooseFull.base_eq h.thin hA hB n a uA b uB)
    have := Finset.card_union_add_card_inter A B
    rw [i, Finset.card_singleton] at this; omega
  -- all neighbours outside the two bases are one ray
  have sole : ∃ y, y ∉ A ∪ B ∧ ∀ w, w ∉ A ∪ B → (orthGraph x).Adj u w → w = y := by
    have ex : ∀ w, w ∉ A ∪ B → (orthGraph x).Adj u w → Extra (orthGraph x) u w := fun w hw a => ⟨a, fun ⟨t, ht, ut, wt⟩ => by
      rcases only t ht ut with rfl | rfl
      exacts [hw (Finset.mem_union_left _ wt), hw (Finset.mem_union_right _ wt)]⟩
    by_cases e : ∃ y, y ∉ A ∪ B ∧ (orthGraph x).Adj u y
    · obtain ⟨y, hy, a⟩ := e
      refine ⟨y, hy, fun w hw b => ?_⟩
      by_contra n
      have : 1 < extraDeg (orthGraph x) u := Finset.one_lt_card.2 ⟨w, by simpa using ex w hw b, y, by simpa using ex y hy a, n⟩
      omega
    · push Not at e
      obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := A ∪ B) (t := Finset.univ) (by rw [hD, Finset.card_univ, h.order]; norm_num)
      exact ⟨y, hy, fun w hw b => absurd b (e w hw)⟩
  obtain ⟨y, hy, sole⟩ := sole
  obtain ⟨c, hc, yc⟩ := SmallCuts.one_zero (A := {w | w ∉ A ∪ B}) h.ks.isRays Z (by
    have e : {w | w ∉ A ∪ B} = (((A ∪ B)ᶜ : Finset V) : Set V) := by ext w; simp
    rw [e, Set.ncard_coe_finset, Finset.card_compl, hD, h.order]; norm_num) (a := y) hy
  have far : ∀ w ∈ c, ¬(orthGraph x).Adj u w := fun w hw a => yc (sole w (hc.subset hw) a ▸ hw)
  have adj : ∀ {a b : V}, (orthGraph x).Adj a b → BowTies.Orth x a b := fun h => h.2
  obtain ⟨p, q, r, pq, pr, qr, o1, o2, o3, hp, hq, hr⟩ := h.ks.uncolourable (insert u c) fun a ha b hb n o => by
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact n rfl
    · exact far b hb ⟨n, o⟩
    · exact far a ha ⟨n.symm, by rw [real_inner_comm]; exact o⟩
    · exact hc.not_orth a ha b hb n o
  have t : ({p, q, r} : Finset V) ∈ bases (orthGraph x) := SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨pq, o1⟩, ⟨pr, o2⟩, ⟨qr, o3⟩⟩)
  have key : ∀ w ∈ ({p, q, r} : Finset V), w ∉ insert u c := fun w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have ut : u ∉ ({p, q, r} : Finset V) := fun k => key u k (Set.mem_insert _ _)
  -- a base without `u` contains no deleted ray
  have out : ∀ w ∈ ({p, q, r} : Finset V), w ∉ A ∪ B := fun w hw k => by
    have wu : w ≠ u := fun e => ut (e ▸ hw)
    have C : ∃ C ∈ bases (orthGraph x), u ∈ C ∧ w ∈ C := by
      rcases Finset.mem_union.1 k with k | k
      exacts [⟨A, hA, uA, k⟩, ⟨B, hB, uB, k⟩]
    obtain ⟨C, hC, uC, wC⟩ := C
    have : 2 ≤ mul (orthGraph x) w := by
      rw [LooseFull.mul_eq]
      exact Finset.one_lt_card.2 ⟨C, Finset.mem_filter.2 ⟨hC, wC⟩, _, Finset.mem_filter.2 ⟨t, hw⟩, fun e => ut (e ▸ uC)⟩
    unfold sharedMates at z
    exact Finset.notMem_empty w (Finset.card_eq_zero.1 z ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, LooseFull.base_adj hC uC wC wu.symm, ⟨C, hC, uC, wC⟩, this⟩)
  obtain ⟨i, hi⟩ := hc.meets ![p, q, r] (by
    intro i j hij
    have s1 := real_inner_comm (x p) (x q); have s2 := real_inner_comm (x p) (x r); have s3 := real_inner_comm (x q) (x r)
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | exact (by assumption : _ = _).trans (by assumption)) (by
    intro i; fin_cases i
    exacts [out p (by simp), out q (by simp), out r (by simp)])
  fin_cases i
  exacts [hp (Or.inr hi), hq (Or.inr hi), hr (Or.inr hi)]

/-- **Both side counts are positive.** -/
theorem side_pos (Z : ForcedOne.OneNeeds 25) (h : Flat x) (a : Extra (orthGraph x) u v) (u2 : mul (orthGraph x) u = 2) : 1 ≤ (side x {u, v} u).card := by
  by_cases z : sharedMates (orthGraph x) u = 0
  · obtain ⟨w, hw, n⟩ := Finset.exists_mem_ne (two_extras Z h u2 z) v
    exact side_of_extra h a (by simpa using hw) n
  · have := OrdinaryExtra.mates_le_sides h a; omega

/-- Without a full base every base at `u` has at most one ordinary mate, so `z ≤ 2`, and `z = 2` makes `u` internal. -/
theorem le_two_mates (h : Flat x) (nf : NoFull x) (u2 : mul (orthGraph x) u = 2) :
    sharedMates (orthGraph x) u ≤ 2 ∧ (sharedMates (orthGraph x) u = 2 → InternalRays.Internal x u) := by
  have one : ∀ B ∈ bases (orthGraph x), u ∈ B → (OrdinaryExtra.matesIn x B u).card ≤ 1 := fun B hB uB => by
    by_contra k
    have sub : OrdinaryExtra.matesIn x B u ⊆ B.erase u := fun p hp => by
      obtain ⟨p1, p2, -⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_erase.2 ⟨p2, p1⟩
    have e := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_erase_of_mem uB, LooseFull.base_card hB]; omega)
    exact nf B hB fun w hw => by
      by_cases n : w = u
      · rw [n]; exact u2
      · exact (Finset.mem_filter.1 (e ▸ Finset.mem_erase.2 ⟨n, hw⟩ : w ∈ OrdinaryExtra.matesIn x B u)).2.2
  obtain ⟨a, b, ⟨A, hA, B, hB, AB, uA, uB, ea, eb⟩, -, -, e⟩ := OrdinaryExtra.exists_pairs h u2
  have h1 := one A hA uA; have h2 := one B hB uB
  refine ⟨by omega, fun z => ⟨u2, fun t ut => ?_⟩⟩
  have deg : (bg (orthGraph x)).degree t = (OrdinaryExtra.matesIn x t.1 u).card + 1 := by
    rw [h.degree, ← Finset.card_insert_of_notMem (s := OrdinaryExtra.matesIn x t.1 u) (a := u) fun k => (Finset.mem_filter.1 k).2.1 rfl]
    congr 1; ext w
    simp only [OrdinaryExtra.matesIn, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨w1, w2⟩
      by_cases n : w = u
      exacts [Or.inl n, Or.inr ⟨w1, n, w2⟩]
    · rintro (rfl | ⟨w1, -, w2⟩)
      exacts [⟨ut, u2⟩, ⟨w1, w2⟩]
  obtain ⟨A', hA', B', hB', -, uA', uB', only⟩ := two_bases u2
  have two : ∀ C ∈ bases (orthGraph x), u ∈ C → C = A ∨ C = B := by
    intro C hC uC
    rcases only C hC uC with rfl | rfl <;> rcases only A hA uA with rfl | rfl <;> rcases only B hB uB with rfl | rfl <;> simp_all
  rw [deg]
  rcases two t.1 t.2 ut with k | k <;> rw [k] <;> omega

end NoSharedExtra
