import FrameForest.Main
import SevenStarts.Main

/-! # Graphs without a ring of four on at most nine vertices

The numbers `f(7) = 9`, `f(8) = 11`, `f(9) = 13` of math-model 034b as upper bounds, by hand; up to six
vertices the table is in `SevenStarts.Table`. -/

namespace EighteenActive

open Classical SevenStarts
open NoFourfold (NoSquare)

variable {V : Type} {G : SimpleGraph V}

/-- The number of neighbours of `v` in `U`. -/
noncomputable def dg (G : SimpleGraph V) (U : Finset V) (v : V) : ℕ := {u ∈ U | G.Adj v u}.card

lemma pairs_dg (P Q : Finset V) : pairs G P Q = ∑ v ∈ P, dg G Q v :=
  Finset.sum_congr rfl fun v _ => by rw [dg, Finset.card_filter]

lemma dg_split {U : Finset V} (P : V → Prop) (v : V) :
    dg G U v = dg G {u ∈ U | P u} v + dg G {u ∈ U | ¬P u} v := by
  simp only [dg, Finset.filter_filter]
  rw [← Finset.card_filter_add_card_filter_not (s := {u ∈ U | G.Adj v u}) P]
  simp only [Finset.filter_filter, and_comm]

lemma dg_single (v w : V) : dg G {w} v = if G.Adj v w then 1 else 0 := by
  unfold dg; rw [Finset.filter_singleton]; split_ifs <;> simp

lemma dg_erase {U : Finset V} {w : V} (hw : w ∈ U) (v : V) :
    dg G U v = dg G (U.erase w) v + if G.Adj v w then 1 else 0 := by
  rw [dg_split (fun u => u ≠ w), ← dg_single (G := G)]
  congr 2
  · ext u; simp [and_comm]
  · ext u; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩

lemma pairs_erase {U : Finset V} {v : V} (hv : v ∈ U) :
    pairs G U U = pairs G (U.erase v) (U.erase v) + 2 * dg G U v := by
  rw [pairs_dg, pairs_dg, ← Finset.add_sum_erase _ _ hv, Finset.sum_congr rfl fun u _ => dg_erase hv u,
    Finset.sum_add_distrib]
  have : ∑ u ∈ U.erase v, (if G.Adj u v then 1 else 0) = dg G U v := by
    rw [← Finset.card_filter, dg]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, G.adj_comm v u]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
  omega

lemma pairs_even (U : Finset V) : ∃ m, pairs G U U = 2 * m := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0, by simp [pairs]⟩
  | insert v U hv ih =>
    obtain ⟨m, hm⟩ := ih
    rw [pairs_erase (Finset.mem_insert_self v U), Finset.erase_insert hv, hm]
    exact ⟨m + dg G (insert v U) v, by ring⟩

lemma low_vertex {U : Finset V} (h : U.Nonempty) : ∃ v ∈ U, dg G U v * U.card ≤ pairs G U U := by
  by_contra hc
  push Not at hc
  obtain ⟨v, hv, hm⟩ := U.exists_min_image (dg G U) h
  have h1 := U.card_nsmul_le_sum (dg G U) _ hm
  rw [← pairs_dg, smul_eq_mul, mul_comm] at h1
  exact absurd (hc v hv) (by omega)

set_option maxRecDepth 100000 in
lemma four_bool : ∀ a b c d e f : Bool, (a && d && f && c) = false → (a && e && f && b) = false →
    (b && d && e && c) = false → 2 ≤ a.toNat + b.toNat + c.toNat → 2 ≤ a.toNat + d.toNat + e.toNat →
    2 ≤ b.toNat + d.toNat + f.toNat → 2 ≤ c.toNat + e.toNat + f.toNat → False := by decide

/-- Four vertices with two neighbours each among them have a ring of four. -/
lemma no_four (hN : NoSquare G) {R : Finset V} (h4 : R.card = 4) (h2 : ∀ v ∈ R, 2 ≤ dg G R v) : False := by
  obtain ⟨p, q, r, s, pq, pr, ps, qr, qs, rs, rfl⟩ := Finset.card_eq_four.1 h4
  have D : ∀ v, dg G {p, q, r, s} v = (decide (G.Adj v p)).toNat + (decide (G.Adj v q)).toNat +
      (decide (G.Adj v r)).toNat + (decide (G.Adj v s)).toNat := by
    intro v
    rw [dg, Finset.card_filter, Finset.sum_insert (by simp [pq, pr, ps]), Finset.sum_insert (by simp [qr, qs]),
      Finset.sum_insert (by simp [rs]), Finset.sum_singleton]
    have tn : ∀ p : Prop, (decide p).toNat = if p then 1 else 0 := fun p => by split_ifs with h <;> simp [h]
    simp only [tn]; ring
  have hp := h2 p (by simp); have hq := h2 q (by simp)
  have hr := h2 r (by simp); have hs := h2 s (by simp)
  rw [D] at hp hq hr hs
  have irr : ∀ v, decide (G.Adj v v) = false := fun v => by simp
  have sy : ∀ u v, decide (G.Adj u v) = decide (G.Adj v u) := fun u v => by simp [G.adj_comm]
  have ring : ∀ a b c d, a ≠ c → b ≠ d → (decide (G.Adj a b) && decide (G.Adj b c) && decide (G.Adj c d) &&
      decide (G.Adj a d)) = false := by
    intro a b c d ac bd
    by_contra h
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases hN _ _ _ _ h.1.1.1 h.1.1.2 h.1.2 h.2.symm with h | h
    exacts [ac h, bd h]
  simp only [irr, sy q p, sy r p, sy s p, sy r q, sy s q, sy s r, Bool.toNat_false] at hp hq hr hs
  have r1 := ring p q r s pr qs
  have r2 := ring p q s r ps qr
  have r3 := ring p r q s pq rs
  rw [sy s r] at r2; rw [sy r q] at r3
  exact four_bool (decide (G.Adj p q)) (decide (G.Adj p r)) (decide (G.Adj p s)) (decide (G.Adj q r))
    (decide (G.Adj q s)) (decide (G.Adj r s)) r1 r2 r3 (by omega) (by omega) (by omega) (by omega)

/-- `v` has all but five members of `U` as neighbours, all others have three or more: a ring of four. -/
lemma no_core {U : Finset V} (hN : NoSquare G) {v : V} (hv : v ∈ U) (h1 : dg G U v + 5 = U.card)
    (h2 : ∀ u ∈ U, 3 ≤ dg G U u) : False := by
  set N := {u ∈ U | G.Adj v u} with hNdef
  set R := {u ∈ U | ¬G.Adj v u}.erase v with hR
  have hvR : v ∈ {u ∈ U | ¬G.Adj v u} := Finset.mem_filter.2 ⟨hv, G.loopless.irrefl v⟩
  have c1 : N.card + {u ∈ U | ¬G.Adj v u}.card = U.card := Finset.card_filter_add_card_filter_not _
  have c2 := Finset.card_erase_add_one hvR
  have c3 : N.card = dg G U v := rfl
  rw [← hR] at c2
  refine no_four hN (R := R) (by omega) fun r hr => ?_
  obtain ⟨hrv, hr⟩ := Finset.mem_erase.1 hr
  obtain ⟨hrU, hnr⟩ := Finset.mem_filter.1 hr
  have h3 := h2 r hrU
  rw [dg_split (G.Adj v), dg_erase hvR, ite_eq_right fun h => hnr h.symm, ← hR, ← hNdef] at h3
  have h4 : dg G N r ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [hNdef, Finset.mem_filter] at ha hb
    rcases hN v a r b ha.1.2 ha.2.symm hb.2 hb.1.2.symm with h | h
    · exact absurd h.symm hrv
    · exact h
  omega

/-- The table `f(d)`, `d ≤ 9`. -/
def ff : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 7 | 7 => 9 | 8 => 11 | _ => 13

/-- **At most `f(d)` pairs** in a set of `d ≤ 9` vertices without a ring of four. -/
theorem pairs_ff (hN : NoSquare G) {U : Finset V} (h9 : U.card ≤ 9) : pairs G U U ≤ 2 * ff U.card := by
  have small : ∀ W : Finset V, W.card ≤ 6 → pairs G W W ≤ 2 * ff W.card := fun W hW => by
    refine (pairs_le hN hW).trans (Nat.mul_le_mul_left 2 ?_)
    generalize W.card = c at *
    interval_cases c <;> simp [tbl, ff]
  have step : ∀ W : Finset V, W.Nonempty → ∃ v ∈ W, dg G W v * W.card ≤ pairs G W W ∧
      pairs G W W = pairs G (W.erase v) (W.erase v) + 2 * dg G W v ∧ (W.erase v).card + 1 = W.card :=
    fun W hW => by
      obtain ⟨v, hv, h⟩ := low_vertex (G := G) hW
      exact ⟨v, hv, h, pairs_erase hv, Finset.card_erase_add_one hv⟩
  have h7 : ∀ W : Finset V, W.card = 7 → pairs G W W ≤ 18 := fun W hW => by
    obtain ⟨v, hv, a, b, c⟩ := step W (Finset.card_pos.1 (by omega))
    have s := small (W.erase v) (by omega)
    rw [show (W.erase v).card = 6 by omega, ff] at s
    rw [hW] at a; omega
  have h8 : ∀ W : Finset V, W.card = 8 → pairs G W W ≤ 22 := fun W hW => by
    by_contra hc
    obtain ⟨m, hm⟩ := pairs_even (G := G) W
    have all : ∀ u ∈ W, 3 ≤ dg G W u := fun u hu => by
      have := h7 (W.erase u) (by have := Finset.card_erase_add_one hu; omega)
      have := pairs_erase (G := G) hu; omega
    obtain ⟨v, hv, a, b, c⟩ := step W (Finset.card_pos.1 (by omega))
    have s := h7 (W.erase v) (by omega)
    have := all v hv
    rw [hW] at a
    exact no_core hN hv (by omega) all
  have h9' : ∀ W : Finset V, W.card = 9 → pairs G W W ≤ 26 := fun W hW => by
    by_contra hc
    obtain ⟨m, hm⟩ := pairs_even (G := G) W
    have all : ∀ u ∈ W, 3 ≤ dg G W u := fun u hu => by
      have := h8 (W.erase u) (by have := Finset.card_erase_add_one hu; omega)
      have := pairs_erase (G := G) hu; omega
    obtain ⟨v, hv, a, b, c⟩ := step W (Finset.card_pos.1 (by omega))
    have s := h8 (W.erase v) (by omega)
    rw [hW] at a
    -- the sum is 28, so some vertex has four
    obtain ⟨u, hu, h4⟩ : ∃ u ∈ W, 4 ≤ dg G W u := by
      by_contra hn
      push Not at hn
      have := Finset.sum_le_card_nsmul W (dg G W) 3 fun u hu => by have := hn u hu; omega
      rw [← pairs_dg, hW, smul_eq_mul] at this; omega
    have e : dg G W u + 24 ≤ 28 := by
      have h1 : (W.erase u).card • 3 ≤ ∑ x ∈ W.erase u, dg G W x := Finset.card_nsmul_le_sum _ _ 3 fun w hw => all w (Finset.mem_of_mem_erase hw)
      have h2 := Finset.add_sum_erase W (dg G W) hu
      have := Finset.card_erase_add_one hu
      rw [← pairs_dg W W] at h2
      rw [smul_eq_mul] at h1; omega
    exact no_core hN hu (by omega) all
  rcases le_or_gt U.card 6 with h | h
  · exact small U h
  · obtain h | h | h : U.card = 7 ∨ U.card = 8 ∨ U.card = 9 := by omega
    · rw [h]; exact h7 U h
    · rw [h]; exact h8 U h
    · rw [h]; exact h9' U h

/-- **A graph in which every nonempty set has a member with at most one neighbour in it** (a forest) has
fewer edges than vertices. -/
lemma forest_pairs {F : SimpleGraph V} (hF : ∀ R : Finset V, R.Nonempty → ∃ v ∈ R, dg F R v ≤ 1)
    (R : Finset V) (hR : R.Nonempty) : pairs F R R + 2 ≤ 2 * R.card := by
  induction hc : R.card using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    obtain ⟨v, hv, h1⟩ := hF R hR
    have h2 := Finset.card_erase_add_one hv
    rw [pairs_erase hv]
    rcases (R.erase v).eq_empty_or_nonempty with h | h
    · have h3 : dg F R v = 0 := by
        rw [dg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu hvu
        exact absurd (Finset.mem_erase.2 ⟨hvu.ne', hu⟩) (by rw [h]; simp)
      rw [h, h3]; simp [pairs]; rw [h] at h2; simp at h2; omega
    · have := ih _ (by omega) _ h rfl
      omega

end EighteenActive
