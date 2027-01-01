import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.IntervalCases

/-!
# Choosing the root (094 §1, 094b §1): any graph with degrees at most three

`Γ` will be the graph of the bases, two of them joined if they share a ray.
-/

open Classical Finset
namespace LooseFull

variable {W : Type} [Fintype W] (Γ : SimpleGraph W)

/-- **The profile of a full vertex**: the degrees of its neighbours minus one, in increasing order. -/
noncomputable def prof (v : W) : List ℕ :=
  ((Γ.neighborFinset v).val.map fun w => Γ.degree w - 1).sort (· ≤ ·)

/-- The order of the profiles as a number: first the sum of the digits, then the digits. -/
def rank : List ℕ → ℕ
  | [a, b, c] => 1000 * (a + b + c) + (100 * a + 10 * b + c)
  | _ => 0

/-- `v` is a full vertex whose profile is a greatest one. -/
def IsMax (v : W) : Prop := Γ.degree v = 3 ∧ ∀ w, Γ.degree w = 3 → rank (prof Γ w) ≤ rank (prof Γ v)

/-- The number of loose (isolated) vertices. -/
noncomputable def numLoose : ℕ := (univ.filter fun v => Γ.degree v = 0).card

/-- The ten profiles. -/
def profiles : List (List ℕ) := [[0,0,0],[0,0,1],[0,0,2],[0,1,1],[0,1,2],[1,1,1],[0,2,2],[1,1,2],[1,2,2],[2,2,2]]

/-- `rank` is the order of the text, and the score of `flat.cpp` (16 times the sum plus 4 times the
least digit plus the number of ones) gives the same order. -/
theorem rank_order : ∀ p ∈ profiles, ∀ q ∈ profiles,
    (rank p < rank q ↔ p.sum < q.sum ∨ p.sum = q.sum ∧ p < q) ∧
    (rank p < rank q ↔ 16 * p.sum + 4 * p.headD 0 + p.count 1 < 16 * q.sum + 4 * q.headD 0 + q.count 1) := by
  decide

variable {Γ}

theorem prof_coe (v : W) : ((prof Γ v : List ℕ) : Multiset ℕ) =
    (Γ.neighborFinset v).val.map fun w => Γ.degree w - 1 := Multiset.sort_eq _ _

theorem prof_mem (h3 : ∀ v, Γ.degree v ≤ 3) {v : W} (hv : Γ.degree v = 3) : prof Γ v ∈ profiles := by
  have hl : (prof Γ v).length = 3 := by
    rw [prof, Multiset.length_sort, Multiset.card_map, card_val, SimpleGraph.card_neighborFinset_eq_degree, hv]
  have hs : (prof Γ v).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hm : ∀ n ∈ prof Γ v, n ≤ 2 := by
    intro n hn
    rw [← Multiset.mem_coe, prof_coe, Multiset.mem_map] at hn
    obtain ⟨w, -, rfl⟩ := hn
    have := h3 w; omega
  obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 hl
  rw [e] at hs hm ⊢
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hs hm
  obtain ⟨⟨h1, h2⟩, h4, -⟩ := hs
  obtain ⟨m1, m2, m4⟩ := hm
  interval_cases c <;> interval_cases b <;> interval_cases a <;> first | decide | omega

/-- How many digits are at least `k`. -/
theorem prof_count (v : W) (k : ℕ) : (prof Γ v).countP (fun n => k ≤ n) =
    ((Γ.neighborFinset v).filter fun w => k ≤ Γ.degree w - 1).card := by
  rw [← Multiset.coe_countP, prof_coe, Multiset.countP_map]; rfl

theorem exists_max {v : W} (hv : Γ.degree v = 3) : ∃ F, IsMax Γ F := by
  obtain ⟨F, h1, h2⟩ := exists_max_image (univ.filter fun v => Γ.degree v = 3) (fun v => rank (prof Γ v))
    ⟨v, by simp [hv]⟩
  simp only [mem_filter, mem_univ, true_and] at h1 h2
  exact ⟨F, h1, h2⟩

/-! ### 094 §1: three loose vertices -/

/-- **094 §1**: with at least three loose vertices there is a full vertex with a greatest profile, one
of seven, or every other vertex has degree two (and there are exactly ten of them). -/
theorem three_loose (h3 : ∀ v, Γ.degree v ≤ 3) (h13 : Fintype.card W = 13) (hs : ∑ v, Γ.degree v = 20)
    (hl : 3 ≤ numLoose Γ) :
    (∃ F, IsMax Γ F ∧ prof Γ F ∈ [[0,1,1],[0,1,2],[1,1,1],[1,1,2],[0,2,2],[1,2,2],[2,2,2]]) ∨
      ((∀ v, Γ.degree v = 0 ∨ Γ.degree v = 2) ∧ numLoose Γ = 3) := by
  by_cases hex : ∃ v, Γ.degree v = 3 ∧ 2 ≤ ((Γ.neighborFinset v).filter fun w => 1 ≤ Γ.degree w - 1).card
  · left
    obtain ⟨v, hv, h2⟩ := hex
    obtain ⟨F, hF⟩ := exists_max hv
    refine ⟨F, hF, ?_⟩
    have a := prof_mem h3 hv
    have b := prof_mem h3 hF.1
    have c := hF.2 v hv
    rw [← prof_count] at h2
    generalize prof Γ v = p at *
    generalize prof Γ F = q at *
    have : ∀ p ∈ profiles, ∀ q ∈ profiles, 2 ≤ p.countP (fun n => 1 ≤ n) → rank p ≤ rank q →
        q ∈ [[0,1,1],[0,1,2],[1,1,1],[1,1,2],[0,2,2],[1,2,2],[2,2,2]] := by decide
    exact this p a q b h2 c
  · right
    push Not at hex
    let n : ℕ → ℕ := fun k => (univ.filter fun v => Γ.degree v = k).card
    have e1 : n 0 + n 1 + n 2 + n 3 = 13 := by
      rw [← h13, ← card_univ]
      simp only [n, card_filter, ← sum_add_distrib]
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun v _ => ?_
      have := h3 v
      interval_cases Γ.degree v <;> simp
    have e2 : n 1 + 2 * n 2 + 3 * n 3 = 20 := by
      rw [← hs]
      simp only [n, card_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := h3 v
      interval_cases Γ.degree v <;> simp
    have e3 : n 3 * 2 ≤ n 1 * 1 := by
      refine card_mul_le_card_mul (fun v w => Γ.Adj v w) ?_ ?_
      · intro v hv
        rw [mem_filter] at hv
        have h1 := hex v hv.2
        have h2 := card_filter_add_card_filter_not (s := Γ.neighborFinset v) fun w => 1 ≤ Γ.degree w - 1
        rw [SimpleGraph.card_neighborFinset_eq_degree, hv.2] at h2
        refine le_trans (by omega : 2 ≤ ((Γ.neighborFinset v).filter fun w => ¬1 ≤ Γ.degree w - 1).card) ?_
        refine card_le_card fun w hw => ?_
        rw [mem_filter, SimpleGraph.mem_neighborFinset] at hw
        rw [mem_bipartiteAbove, mem_filter]
        have : 0 < Γ.degree w := (Γ.degree_pos_iff_exists_adj w).2 ⟨v, hw.1.symm⟩
        exact ⟨⟨mem_univ _, by omega⟩, hw.1⟩
      · intro w hw
        rw [mem_filter] at hw
        rw [← hw.2, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine card_le_card fun v hv => ?_
        rw [mem_bipartiteBelow] at hv
        rw [SimpleGraph.mem_neighborFinset]; exact hv.2.symm
    have e0 : numLoose Γ = n 0 := rfl
    have z1 : n 1 = 0 := by omega
    have z3 : n 3 = 0 := by omega
    refine ⟨fun v => ?_, by omega⟩
    have a1 : Γ.degree v ≠ 1 := fun h => by
      have := filter_eq_empty_iff.1 (card_eq_zero.1 z1) (mem_univ v); exact this h
    have a3 : Γ.degree v ≠ 3 := fun h => by
      have := filter_eq_empty_iff.1 (card_eq_zero.1 z3) (mem_univ v); exact this h
    have := h3 v; omega

/-- The vertices that can be reached from `v`. -/
noncomputable def comp (Γ : SimpleGraph W) (v : W) : Finset W := univ.filter fun w => Γ.Reachable v w

/-- **A ten-cycle or two five-cycles** (094 §1): in the second case of `three_loose`, without triangles
and squares, every component of a vertex of degree two has five or ten vertices. -/
theorem five_or_ten (h13 : Fintype.card W = 13) (h02 : ∀ v, Γ.degree v = 0 ∨ Γ.degree v = 2)
    (hl : numLoose Γ = 3) (hT : ∀ a b c, Γ.Adj a b → Γ.Adj b c → Γ.Adj a c → False)
    (hC : ∀ u v a b, u ≠ v → a ≠ b → Γ.Adj u a → Γ.Adj u b → Γ.Adj v a → Γ.Adj v b → False)
    {v : W} (hv : Γ.degree v = 2) : (comp Γ v).card = 5 ∨ (comp Γ v).card = 10 := by
  have two : ∀ u a, Γ.Adj u a → ∃ b, b ≠ a ∧ Γ.Adj u b := by
    intro u a ha
    have h0 : 0 < Γ.degree u := (Γ.degree_pos_iff_exists_adj u).2 ⟨a, ha⟩
    have h2 : (Γ.neighborFinset u).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := h02 u; omega
    obtain ⟨b, hb, hne⟩ := exists_mem_ne (by omega : 1 < (Γ.neighborFinset u).card) a
    exact ⟨b, hne, (SimpleGraph.mem_neighborFinset _ _ _).1 hb⟩
  have five : ∀ u, Γ.degree u = 2 → 5 ≤ (comp Γ u).card := by
    intro u hu
    obtain ⟨a, ua⟩ := (Γ.degree_pos_iff_exists_adj u).1 (by omega : 0 < Γ.degree u)
    obtain ⟨b, ba, ub⟩ := two u a ua
    obtain ⟨c, cu, ac⟩ := two a u ua.symm
    obtain ⟨d, du, bd⟩ := two b u ub.symm
    have cb : c ≠ b := by rintro rfl; exact hT u a c ua ac ub
    have da : d ≠ a := by rintro rfl; exact hT u b d ub bd ua
    have cd : c ≠ d := by rintro rfl; exact hC a b u c ba.symm cu.symm ua.symm ac ub.symm bd
    have : ({u, a, b, c, d} : Finset W).card = 5 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair cd]
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨cb.symm, bd.ne⟩
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨ba.symm, ac.ne, da.symm⟩
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨ua.ne, ub.ne, cu.symm, du.symm⟩
    rw [← this]
    refine card_le_card fun w hw => ?_
    simp only [mem_insert, mem_singleton] at hw
    rw [comp, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact ua.reachable
    · exact ub.reachable
    · exact ua.reachable.trans ac.reachable
    · exact ub.reachable.trans bd.reachable
  set N := univ.filter fun w => ¬Γ.degree w = 0 with hN
  have hNc : N.card = 10 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset W)) fun w => Γ.degree w = 0
    have h3 : (univ.filter fun v => Γ.degree v = 0).card = 3 := hl
    rw [card_univ, h13, h3] at this
    have h4 : (univ.filter fun w => ¬Γ.degree w = 0).card = 10 := by omega
    exact h4
  have sub : ∀ u, Γ.degree u = 2 → comp Γ u ⊆ N := by
    intro u hu w hw
    rw [comp, mem_filter] at hw
    rw [hN, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    by_cases e : u = w
    · rw [← e]; omega
    · obtain ⟨p⟩ := hw.2.symm
      cases p with
      | nil => exact absurd rfl e
      | cons h _ => exact ((Γ.degree_pos_iff_exists_adj w).2 ⟨_, h⟩).ne'
  have h5 := five v hv
  have h10 := card_le_card (sub v hv)
  by_cases hall : N ⊆ comp Γ v
  · right; exact le_antisymm (h10.trans hNc.le) (hNc ▸ card_le_card hall)
  · left
    obtain ⟨w, hw, hnw⟩ := not_subset.1 hall
    have hw2 : Γ.degree w = 2 := (h02 w).resolve_left (mem_filter.1 hw).2
    have hd : Disjoint (comp Γ v) (comp Γ w) := by
      rw [disjoint_left]; intro y h1 h2
      rw [comp, mem_filter] at h1 h2
      exact hnw (by rw [comp, mem_filter]; exact ⟨mem_univ _, h1.2.trans h2.2.symm⟩)
    have := card_le_card (union_subset (sub v hv) (sub w hw2))
    rw [card_union_of_disjoint hd] at this
    have := five w hw2
    omega

/-! ### 094 §1, part 2: a full vertex with two full neighbours -/

/-- **094 §1, part 2**: the greatest profile is 022, 122 or 222, or it is 112 and another vertex has the
profile 022. -/
theorem two_full (h3 : ∀ v, Γ.degree v ≤ 3) {v a b : W} (hv : Γ.degree v = 3) (hab : a ≠ b)
    (va : Γ.Adj v a) (vb : Γ.Adj v b) (ha : Γ.degree a = 3) (hb : Γ.degree b = 3) :
    (∃ F, IsMax Γ F ∧ prof Γ F ∈ [[0,2,2],[1,2,2],[2,2,2]]) ∨
      (prof Γ v = [0,2,2] ∧ ∃ F, IsMax Γ F ∧ prof Γ F = [1,1,2]) := by
  obtain ⟨F, hF⟩ := exists_max hv
  have h2 : 2 ≤ ((Γ.neighborFinset v).filter fun w => 2 ≤ Γ.degree w - 1).card := by
    refine (card_pair hab).ge.trans (card_le_card fun w hw => ?_)
    simp only [mem_insert, mem_singleton] at hw
    rw [mem_filter, SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact ⟨va, by omega⟩
    · exact ⟨vb, by omega⟩
  rw [← prof_count] at h2
  have p := prof_mem h3 hv
  have q := prof_mem h3 hF.1
  have c := hF.2 v hv
  have : ∀ p ∈ profiles, ∀ q ∈ profiles, 2 ≤ p.countP (fun n => 2 ≤ n) → rank p ≤ rank q →
      q ∈ [[0,2,2],[1,2,2],[2,2,2]] ∨ p = [0,2,2] ∧ q = [1,1,2] := by decide
  rcases this _ p _ q h2 c with h | h
  · exact Or.inl ⟨F, hF, h⟩
  · exact Or.inr ⟨h.1, F, hF, h.2⟩

/-! ### 094b §1: two full vertices that are joined -/

/-- **094b §1**: if two full vertices are joined and no full vertex has two full neighbours, the
greatest profile is 002, 012 or 112, or some full vertex has the profile 002 or 012 while the greatest
profile is 011 or 111. -/
theorem full_edge (h3 : ∀ v, Γ.degree v ≤ 3) {v a : W} (hv : Γ.degree v = 3)
    (va : Γ.Adj v a) (ha : Γ.degree a = 3)
    (hno : ∀ v a b, Γ.degree v = 3 → a ≠ b → Γ.Adj v a → Γ.Adj v b → Γ.degree a = 3 → Γ.degree b = 3 → False) :
    (∃ F, IsMax Γ F ∧ prof Γ F ∈ [[0,0,2],[0,1,2],[1,1,2]]) ∨
      (prof Γ v ∈ [[0,0,2],[0,1,2]] ∧ ∃ F, IsMax Γ F ∧ prof Γ F ∈ [[0,1,1],[1,1,1]]) := by
  obtain ⟨F, hF⟩ := exists_max hv
  have h1 : 1 ≤ ((Γ.neighborFinset v).filter fun w => 2 ≤ Γ.degree w - 1).card :=
    card_pos.2 ⟨a, by rw [mem_filter, SimpleGraph.mem_neighborFinset]; exact ⟨va, by omega⟩⟩
  have h2 : ∀ u, Γ.degree u = 3 → ((Γ.neighborFinset u).filter fun w => 2 ≤ Γ.degree w - 1).card ≤ 1 := by
    intro u hu
    rw [card_le_one]
    intro c hc d hd
    rw [mem_filter, SimpleGraph.mem_neighborFinset] at hc hd
    by_contra hne
    have := h3 c; have := h3 d
    exact hno u c d hu hne hc.1 hd.1 (by omega) (by omega)
  have a1 := h2 v hv
  have a2 := h2 F hF.1
  rw [← prof_count] at h1 a1 a2
  have p := prof_mem h3 hv
  have q := prof_mem h3 hF.1
  have c := hF.2 v hv
  have : ∀ p ∈ profiles, ∀ q ∈ profiles, 1 ≤ p.countP (fun n => 2 ≤ n) → p.countP (fun n => 2 ≤ n) ≤ 1 →
      q.countP (fun n => 2 ≤ n) ≤ 1 → rank p ≤ rank q →
      q ∈ [[0,0,2],[0,1,2],[1,1,2]] ∨ p ∈ [[0,0,2],[0,1,2]] ∧ q ∈ [[0,1,1],[1,1,1]] := by decide
  rcases this _ p _ q h1 a1 a2 c with h | h
  · exact Or.inl ⟨F, hF, h⟩
  · exact Or.inr ⟨h.1, F, hF, h.2⟩

end LooseFull
