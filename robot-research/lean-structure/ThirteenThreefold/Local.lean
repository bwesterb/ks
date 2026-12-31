import ThirteenThreefold.Flat
import OneLowPair.Core
import DirectedContacts.Pairs

/-!
# Section 4 of 057zi: the local tests at `X`

General, for any system in which exactly nine bases miss `X` (any number of bases, no bound for the number of rays, no criticality): `outside_general`, `equality_general`,
`active_extra_general`.  `pairs_count`: the count `c + U + M ≤ 36 - J` for any multiplicities.  `Four.one_low`: at most one cut is low.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold hiding sides triples
open CommonMate
open TwoHighStars (cost_mate cost_extra cost_sum_le)
open ThreeCuts (cuts mem_cuts adj_mem bow Thirteen activeLoad activeExtra)

namespace ThirteenThreefold

variable {V : Type} [Fintype V] {x : V → E} {a h u v w : V}

local notation "𝔾" => orthGraph x

/-- A mate of `v` on the common perpendicular of `v` and `X` gives a cut through `v`. -/
lemma cut_of_mate (av : Act 𝔾 a v) (m : Mate 𝔾 v h) (o : (𝔾).Adj a h) : ∃ t ∈ cuts 𝔾 a, v ∈ t ∧ h ∈ t := by
  obtain ⟨-, t, ht, h1, h2⟩ := m
  exact ⟨t, mem_cuts.2 ⟨ht, fun q => av.2 (adj_mem ht q h1 av.1.symm), h, h2, o⟩, h1, h2⟩

/-- **"If `ε(v) = 0` then `r(v) + k(v) ≤ 5` unless `v` has an extra edge to a mate of `X`, in which case the bound becomes six"**, for any number `T` of bases:
`r(v) + k(v) + r(X) + 4 ≤ T`, plus one in that case.  (056y) -/
theorem outside_general (hK : IsKS x) (av : Act 𝔾 a v) (hn : ∀ t ∈ cuts 𝔾 a, v ∉ t) :
    mul 𝔾 v + load 𝔾 v + mul 𝔾 a + 4 ≤ (bases 𝔾).card + if MateContact 𝔾 a v then 1 else 0 := by
  have s := second_inequality hK (act_symm av)
  have m := le_max_left (load 𝔾 v) (load 𝔾 a)
  have s0 : share 𝔾 v a = 0 := by
    unfold share
    rw [if_neg]
    rintro ⟨y, m, o⟩
    obtain ⟨t, ht, h1, -⟩ := cut_of_mate av m o
    exact hn t ht h1
  have s1 : share 𝔾 a v ≤ if MateContact 𝔾 a v then 1 else 0 := by
    unfold share
    split_ifs with h1 h2 <;> try omega
    obtain ⟨y, m, o⟩ := h1
    refine absurd ⟨y, m, o, fun t => ?_⟩ h2
    obtain ⟨s, hs, k, -⟩ := cut_of_mate av ⟨o, t⟩ m.1
    exact hn s hs k
  unfold both at s; omega

/-- The number of bases of a neighbour `h` of `X`: those that miss `X`, and one more if it is a mate. -/
lemma mul_nbr (hK : IsKS x) (o : (𝔾).Adj a h) : mul 𝔾 h = HeightSupports.mulAway 𝔾 a h + if Together 𝔾 h a then 1 else 0 := by
  have split := Finset.card_filter_add_card_filter_not (s := (bases 𝔾).filter fun t => h ∈ t) fun t => a ∈ t
  have c2 : (((bases 𝔾).filter fun t => h ∈ t).filter fun t => a ∉ t).card = HeightSupports.mulAway 𝔾 a h := by
    unfold HeightSupports.mulAway HeightSupports.away
    congr 1; ext t; simp only [Finset.mem_filter]; tauto
  have c1 : (((bases 𝔾).filter fun t => h ∈ t).filter fun t => a ∈ t).card = if Together 𝔾 h a then 1 else 0 := by
    split_ifs with k
    · obtain ⟨t, ht, h1, h2⟩ := k
      refine Finset.card_eq_one.2 ⟨t, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [ht, h1, h2], fun s hs => ?_⟩⟩
      simp only [Finset.mem_filter] at hs
      exact base_eq (noSquare hK) hs.1.1 ht o.ne hs.2 hs.1.2 h2 h1
    · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun s hs => ?_)
      simp only [Finset.mem_filter] at hs
      exact k ⟨s, hs.1.1, hs.1.2, hs.2⟩
  have : mul 𝔾 h = ((bases 𝔾).filter fun t => h ∈ t).card := rfl
  omega

lemma retained : NineTransfer.Retained 𝔾 a (activeExtra 𝔾 a) := fun _ _ h => h

/-- **Equality in a cut** `{h, v, w}`, any number `T` of bases: if `r(v) + kₐ(v) = T - 3 - r(X)` then `kₐ(w) ≤ r(v) + 1`, `r(h) = 1 + [h mates X]`, the pair `v, X` is tight in 056y, and
`r(h) + k(h) = r(X) + r(v) + r(w)`. -/
theorem equality_general (hK : IsKS x) (hB : {h, v, w} ∈ cuts 𝔾 a) (o : (𝔾).Adj a h) (e : mul 𝔾 v + activeLoad 𝔾 a v + mul 𝔾 a + 3 = (bases 𝔾).card) :
    activeLoad 𝔾 a w ≤ mul 𝔾 v + 1 ∧ mul 𝔾 h = 1 + (if Together 𝔾 h a then 1 else 0) ∧
      mul 𝔾 v + load 𝔾 v = mul 𝔾 v + activeLoad 𝔾 a v + (if Together 𝔾 h a then 1 else 0) ∧
      mul 𝔾 h + load 𝔾 h = mul 𝔾 a + mul 𝔾 v + mul 𝔾 w := by
  obtain ⟨hb, na, -⟩ := mem_cuts.1 hB
  obtain ⟨hv, hw, vw⟩ := triad hb
  have hb' : {v, h, w} ∈ bases 𝔾 := by rw [Finset.insert_comm]; exact hb
  have av : Act 𝔾 a v := ⟨fun q => na (by simp [q]), fun q => hv.ne (ThreeCuts.one_horizontal hK hB (by simp) (by simp) o q)⟩
  have hx := bow hK
  obtain ⟨m1, k1⟩ := NineTransfer.slot_general hK (retained (a := a)) hb' o av (by unfold activeLoad at e; omega)
  have m2 := mul_nbr hK o
  rw [m1] at m2
  have mt : Mate 𝔾 v h := ⟨hv.symm, tog hb' (by simp) (by simp)⟩
  -- `k(v) ≥ kₐ(v) + [h mates X]`
  have low : activeLoad 𝔾 a v + (mul 𝔾 h - 1) ≤ load 𝔾 v := by
    have q : activeLoad 𝔾 a v = ∑ y with (Mate 𝔾 v y ∧ Act 𝔾 a y) ∨ (activeExtra 𝔾 a).Adj v y, cost 𝔾 v y := NineTransfer.kF_cost (retained (a := a)) v
    have n : h ∉ Finset.univ.filter fun y => (Mate 𝔾 v y ∧ Act 𝔾 a y) ∨ (activeExtra 𝔾 a).Adj v y := fun q => by
      rcases (Finset.mem_filter.1 q).2 with q | q
      exacts [q.2.2 o, q.2.2.2 o]
    have c := cost_sum_le (G := 𝔾) (v := v) (S := insert h (Finset.univ.filter fun y => (Mate 𝔾 v y ∧ Act 𝔾 a y) ∨ (activeExtra 𝔾 a).Adj v y)) (by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hv.symm
      · exact (Finset.mem_filter.1 hy).2.elim (fun q => q.1.1) fun q => q.1.1)
    rw [Finset.sum_insert n, cost_mate mt.2, ← q] at c
    omega
  have s := second_inequality hK (act_symm av)
  have m := le_max_left (load 𝔾 v) (load 𝔾 a)
  have bo := (both_eq hx (act_symm av)).2 h hv.symm o
  rw [if_pos mt.2] at bo
  have bo' : both 𝔾 v a = 1 + if Together 𝔾 h a then 1 else 0 := by
    rw [bo]; congr 1
    by_cases k : Together 𝔾 h a
    · rw [if_pos k, if_pos (together_symm k)]
    · rw [if_neg k, if_neg fun q => k (together_symm q)]
  have T : Tight 𝔾 v a := (tight_iff hx).2 (by omega)
  have c := (equality_loads hx (QuadrantSwitches.ks_cannotBeZero hK v).2 (act_symm av) hb' o T).1
  have p1 : 1 ≤ mul 𝔾 v := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hb, by simp⟩⟩
  have p2 : 1 ≤ mul 𝔾 w := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hb, by simp⟩⟩
  refine ⟨k1, m2, by omega, ?_⟩
  by_cases k : Together 𝔾 h a
  · rw [cost_mate k] at c; rw [if_pos k] at m2
    have p3 : 1 ≤ mul 𝔾 a := by obtain ⟨t, ht, -, q⟩ := k; exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨ht, q⟩⟩
    omega
  · rw [cost_extra k] at c; rw [if_neg k] at m2; omega

/-- **"If `v` has no shared active mate outside `B` then `v` needs an active extra neighbour"** (056ac), any number of bases with nine that miss `X`. -/
theorem active_extra_general (hK : IsKS x) (h9 : (bases 𝔾).card = mul 𝔾 a + 9) {t : Finset V} (ht : t ∈ bases 𝔾) (hv : v ∈ t) (av : Act 𝔾 a v)
    (no : ∀ w, Mate 𝔾 v w → Act 𝔾 a w → 2 ≤ mul 𝔾 w → w ∈ t) : ∃ w, Extra 𝔾 v w ∧ Act 𝔾 a w := by
  obtain ⟨u, au, o, s, hs, d, us⟩ := ThreeCuts.blocker hK h9 ht hv av
  by_cases k : Together 𝔾 v u
  · exfalso
    obtain ⟨p, hp, p1, p2⟩ := id k
    have : 1 < mul 𝔾 u := Finset.one_lt_card.2 ⟨p, Finset.mem_filter.2 ⟨hp, p2⟩, s, Finset.mem_filter.2 ⟨hs, us⟩, fun e => Finset.disjoint_left.1 d hv (e ▸ p1)⟩
    exact Finset.disjoint_left.1 d (no u ⟨o, k⟩ au this) us
  · exact ⟨u, ⟨o, k⟩, au⟩

/-! ### The count of the pairs of bases -/

/-- The active extra neighbours of `v`. -/
noncomputable def extras (x : V → E) (a v : V) : Finset V := Finset.univ.filter fun u => Extra (orthGraph x) v u ∧ Act (orthGraph x) a u

/-- **`J`**, over the active rays. -/
noncomputable def J (x : V → E) (a : V) : ℕ := ∑ v with Act (orthGraph x) a v, (mul (orthGraph x) v).choose 2
/-- **`M`**. -/
noncomputable def M (x : V → E) (a : V) : ℕ := ∑ v with Act (orthGraph x) a v, (mul (orthGraph x) v - 1) * (extras x a v).card

theorem J_le (hK : IsKS x) (a : V) : J x a ≤ (ActivePairs.crossing x a).card := by
  have e : ∀ v, (mul 𝔾 v).choose 2 = (((bases 𝔾).filter fun t => v ∈ t).powersetCard 2).card := fun v => by rw [Finset.card_powersetCard]; rfl
  unfold J
  rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.card_biUnion]
  · refine Finset.card_le_card fun P hP => ?_
    obtain ⟨v, hv, hP⟩ := Finset.mem_biUnion.1 hP
    have av := (Finset.mem_filter.1 hv).2
    obtain ⟨sub, c⟩ := Finset.mem_powersetCard.1 hP
    have mem : ∀ t ∈ P, t ∈ bases 𝔾 ∧ v ∈ t := fun t ht => Finset.mem_filter.1 (sub ht)
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨fun t ht => OneLowPair.act_off av (mem t ht).1 (mem t ht).2, c⟩, fun k => ?_⟩
    obtain ⟨A, hA, B, hB, n⟩ := Finset.one_lt_card.1 (by omega : 1 < P.card)
    exact Finset.disjoint_left.1 (k A hA B hB n) (mem A hA).2 (mem B hB).2
  · intro u _ v _ n
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨s1, c⟩ := Finset.mem_powersetCard.1 h1
    obtain ⟨s2, -⟩ := Finset.mem_powersetCard.1 h2
    obtain ⟨A, hA, B, hB, k⟩ := Finset.one_lt_card.1 (by omega : 1 < P.card)
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 (s1 hA); obtain ⟨b1, b2⟩ := Finset.mem_filter.1 (s1 hB)
    exact k (base_eq (noSquare hK) a1 b1 n a2 (Finset.mem_filter.1 (s2 hA)).2 b2 (Finset.mem_filter.1 (s2 hB)).2)

theorem M_le (hK : IsKS x) (hc : ∀ v, 1 ≤ mul 𝔾 v) (a : V) : M x a ≤ ActivePairs.surplus x a := by
  have hx := bow hK
  have e : M x a = ∑ p ∈ Finset.univ.filter (fun p : V × V => Act 𝔾 a p.2 ∧ p.1 ∈ extras x a p.2), (mul 𝔾 p.2 - 1) := by
    unfold M
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases k : Act 𝔾 a v
    · simp only [k, true_and, if_true]
      rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, smul_eq_mul, mul_comm]
    · simp [k]
  rw [e]
  unfold ActivePairs.surplus
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset (f := fun p : V × V => cost 𝔾 p.1 p.2 - 1) fun p hp => ?_)
  · obtain ⟨-, -, k⟩ := Finset.mem_filter.1 hp
    have k := (Finset.mem_filter.1 k).2.1
    rw [cost_extra fun q => k.2 (together_symm q)]
  · obtain ⟨-, a2, k⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, ⟨o, n⟩, a1⟩ := Finset.mem_filter.1 k
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (ActivePairs.linked_iff hx).2 ?_⟩
    obtain ⟨A, hA⟩ := Finset.card_pos.1 (hc p.1); obtain ⟨B, hB⟩ := Finset.card_pos.1 (hc p.2)
    obtain ⟨hA, uA⟩ := Finset.mem_filter.1 hA; obtain ⟨hB, uB⟩ := Finset.mem_filter.1 hB
    have oA := (ActivePairs.mem_off.1 (OneLowPair.act_off a1 hA uA)).2
    have oB := (ActivePairs.mem_off.1 (OneLowPair.act_off a2 hB uB)).2
    exact ⟨o.symm, a1, a2, A, hA, B, hB, oA, oB, uA, uB, OneLowPair.extra_disjoint hx hA hB uA uB ⟨o.symm, fun q => n (together_symm q)⟩⟩

/-- **`c + U + M ≤ 36 - J`**, in the form `c + U + M + J ≤ (n choose 2)` for the `n` bases that miss `X`; any multiplicities, any number of bases. -/
theorem pairs_count (hK : IsKS x) (hc : ∀ v, 1 ≤ mul 𝔾 v) (a : V) :
    (ActivePairs.contacts x a (ActivePairs.off x a)).card + (ActivePairs.gaps x a).card + M x a + J x a ≤ (ActivePairs.off x a).card.choose 2 := by
  have := ActivePairs.count (bow hK) a; have := J_le hK a; have := M_le hK hc a; omega

/-- **The repeated active occurrences**: `∑ (r - 1)` over the active rays is at least `3 T + 1 - N - r(X) - k(X)`. -/
theorem excess_general (hc : ∀ v, 1 ≤ mul 𝔾 v) (a : V) :
    3 * (bases 𝔾).card + 1 ≤ Fintype.card V + mul 𝔾 a + load 𝔾 a + ∑ v with Act 𝔾 a v, (mul 𝔾 v - 1) := by
  have tot : ∑ v, mul 𝔾 v = 3 * (bases 𝔾).card := by
    unfold mul SixResidual.times
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.card_eq_sum_ones, (mem_bases.1 ht).2, mul_one]
  have p1 : ∀ v, mul 𝔾 v ≤ 1 + (if v = a then mul 𝔾 a - 1 else 0) + (if (𝔾).Adj a v then cost 𝔾 a v else 0) + if Act 𝔾 a v then mul 𝔾 v - 1 else 0 := fun v => by
    have := hc v
    by_cases e : v = a
    · subst e; rw [if_pos rfl]; omega
    · by_cases o : (𝔾).Adj a v
      · rw [if_pos o]; unfold cost; split_ifs <;> omega
      · rw [if_pos (show Act 𝔾 a v from ⟨e, o⟩)]; omega
  have s := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => p1 v
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_filter] at s
  rw [tot, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at s
  have l : load 𝔾 a = ∑ v with (𝔾).Adj a v, cost 𝔾 a v := rfl
  have := hc a
  omega

/-! ### At most one low cut -/

lemma mem_directed {t : Finset V} : u ∈ directed 𝔾 a t v ↔ Act 𝔾 a u ∧ (𝔾).Adj v u ∧ ∃ s ∈ bases 𝔾, Disjoint t s ∧ u ∈ s := by simp [directed]

/-- The side rays at an active ray of a cut are directed contacts. -/
lemma outer_le (hK : IsKS x) (hc : ∀ v, 1 ≤ mul 𝔾 v) {t : Finset V} (ht : t ∈ cuts 𝔾 a) (hv : v ∈ t) (av : Act 𝔾 a v) :
    (OneLowPair.outer x t v).card ≤ (directed 𝔾 a t v).card := by
  obtain ⟨h1, h2, h3⟩ := mem_cuts.1 ht
  refine Finset.card_le_card fun s hs => ?_
  obtain ⟨l, C, hC, d, sC⟩ := OneLowPair.outer_contact (bow hK) hc ((OneLowPair.mem_pairs (bow hK)).2 ⟨ActivePairs.mem_off.2 ⟨h1, h2⟩, h3⟩) hv av hs
  obtain ⟨o, -, as, -⟩ := (ActivePairs.linked_iff (bow hK)).1 l
  exact mem_directed.2 ⟨as, o, C, (ActivePairs.mem_off.1 hC).1, d, sC⟩

/-- **Two low cuts give three pairs of disjoint bases without active contact** (Rule B). -/
theorem gaps_of_two (hK : IsKS x) (hc : ∀ v, 1 ≤ mul 𝔾 v) (h2 : 2 ≤ (lowCuts 𝔾 a).card) : 3 ≤ (ActivePairs.gaps x a).card := by
  have hx := bow hK
  obtain ⟨F₁, h1, F₂, h2, ne⟩ := Finset.one_lt_card.1 h2
  have key : ∀ F ∈ lowCuts 𝔾 a, 2 ≤ ((ActivePairs.gaps x a).filter fun P => F ∈ P).card := fun F hF => by
    obtain ⟨hF, v, vF, av, k⟩ := Finset.mem_filter.1 hF
    obtain ⟨b1, b2, b3⟩ := mem_cuts.1 hF
    have hp := (OneLowPair.mem_pairs hx).2 ⟨ActivePairs.mem_off.2 ⟨b1, b2⟩, b3⟩
    refine (OneLowPair.rule_B hK b1 vF ((outer_le hK hc hF vF av).trans k)).1.trans (Finset.card_le_card_of_injOn (fun t => {F, t}) (fun t ht => ?_) fun s hs t ht e => ?_)
    · exact Finset.mem_filter.2 ⟨(OneLowPair.gap_away hx hp ht).2.2, by simp⟩
    · have n := (OneLowPair.gap_away hx hp hs).2.1
      have m : s ∈ ({F, t} : Finset (Finset V)) := by
        have : ({F, s} : Finset (Finset V)) = {F, t} := e
        rw [← this]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at m
      exact m.resolve_left n.symm
  have k2 := Finset.card_union_add_card_inter ((ActivePairs.gaps x a).filter fun P => F₁ ∈ P) ((ActivePairs.gaps x a).filter fun P => F₂ ∈ P)
  have k3 : (((ActivePairs.gaps x a).filter fun P => F₁ ∈ P) ∩ (ActivePairs.gaps x a).filter fun P => F₂ ∈ P).card ≤ 1 := by
    have : ∀ P ∈ ((ActivePairs.gaps x a).filter fun P => F₁ ∈ P) ∩ (ActivePairs.gaps x a).filter fun P => F₂ ∈ P, P = {F₁, F₂} := fun P hP => by
      obtain ⟨p1, p2⟩ := Finset.mem_inter.1 hP
      obtain ⟨p3, p4⟩ := Finset.mem_filter.1 p1
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨p4, (Finset.mem_filter.1 p2).2⟩
      · rw [(Finset.mem_powersetCard.1 (Finset.mem_filter.1 p3).1).2, Finset.card_pair ne]
    exact Finset.card_le_one.2 fun P hP Q hQ => (this P hP).trans (this Q hQ).symm
  have k4 := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (fun P => F₁ ∈ P) (ActivePairs.gaps x a)) (Finset.filter_subset (fun P => F₂ ∈ P) _))
  have := key _ h1; have := key _ h2
  omega

namespace Four
variable (S : Four x a)
include S

/-- **`J + M ≥ 5`.**  The profile of 056ar is used only if no active ray is in three bases. -/
theorem five_le (prof : (∀ v, Act 𝔾 a v → mul 𝔾 v ≤ 2) → (Finset.univ.filter fun v => Act 𝔾 a v ∧ mul 𝔾 v = 2).card = 3) : 5 ≤ J x a + M x a := by
  have o1 := S.sys.one_le
  have ex := excess_general o1 a
  rw [S.sys.thirteen, S.four, S.load_a] at ex
  have n30 := S.sys.order
  have ch : ∀ m : ℕ, m - 1 ≤ m.choose 2 := fun m => by
    rcases m with _ | _ | m
    · simp
    · simp
    · rw [Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right]; omega
  have ae : ∀ {v t}, Act 𝔾 a v → t ∈ bases 𝔾 → v ∈ t → (∀ w, Mate 𝔾 v w → Act 𝔾 a w → 2 ≤ mul 𝔾 w → w ∈ t) → 1 ≤ (extras x a v).card := fun av ht vt no => by
    obtain ⟨w, h1, h2⟩ := active_extra_general S.ks S.nine ht vt av no
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
  by_cases hi : ∃ W, Act 𝔾 a W ∧ 3 ≤ mul 𝔾 W
  · obtain ⟨W, aW, h3⟩ := hi
    have mW : W ∈ Finset.univ.filter fun v => Act 𝔾 a v := Finset.mem_filter.2 ⟨Finset.mem_univ _, aW⟩
    have c3 : 3 ≤ (mul 𝔾 W).choose 2 := (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 h3)
    have jW : J x a = (mul 𝔾 W).choose 2 + ∑ v ∈ (Finset.univ.filter fun v => Act 𝔾 a v).erase W, (mul 𝔾 v).choose 2 := (Finset.add_sum_erase _ _ mW).symm
    have le : ∑ v ∈ (Finset.univ.filter fun v => Act 𝔾 a v).erase W, (mul 𝔾 v - 1) ≤ ∑ v ∈ (Finset.univ.filter fun v => Act 𝔾 a v).erase W, (mul 𝔾 v).choose 2 :=
      Finset.sum_le_sum fun v _ => ch _
    by_cases two : 2 ≤ ∑ v ∈ (Finset.univ.filter fun v => Act 𝔾 a v).erase W, (mul 𝔾 v - 1)
    · omega
    -- at most one other active ray is shared, so `W` has an active extra neighbour
    have one : ∀ y z, Act 𝔾 a y → Act 𝔾 a z → y ≠ W → z ≠ W → 2 ≤ mul 𝔾 y → 2 ≤ mul 𝔾 z → y = z := fun y z ay az yW zW hy hz => by
      by_contra n
      have : ({y, z} : Finset V) ⊆ (Finset.univ.filter fun v => Act 𝔾 a v).erase W := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [ay, az, yW, zW]
      have := Finset.sum_le_sum_of_subset (f := fun v => mul 𝔾 v - 1) this
      rw [Finset.sum_pair n] at this
      omega
    have e1 : 1 ≤ (extras x a W).card := by
      by_cases k : ∃ w, Mate 𝔾 W w ∧ Act 𝔾 a w ∧ 2 ≤ mul 𝔾 w
      · obtain ⟨w, ⟨o, t, ht, h1, h2⟩, aw, hw⟩ := k
        exact ae aW ht h1 fun w' m' a' h' => one w' w a' aw m'.1.ne' o.ne' h' hw ▸ h2
      · push Not at k
        obtain ⟨t, ht, h1⟩ := S.sys.base_of W
        exact ae aW ht h1 fun w' m' a' h' => absurd h' (by have := k w' m' a'; omega)
    have mM : (mul 𝔾 W - 1) * (extras x a W).card ≤ M x a := Finset.single_le_sum (f := fun v => (mul 𝔾 v - 1) * (extras x a v).card) (fun _ _ => Nat.zero_le _) mW
    have : (3 - 1) * 1 ≤ (mul 𝔾 W - 1) * (extras x a W).card := Nat.mul_le_mul (by omega) e1
    omega
  · push Not at hi
    have low : ∀ v, Act 𝔾 a v → mul 𝔾 v ≤ 2 := fun v hv => by have := hi v hv; omega
    obtain ⟨p, q, r, pq, pr, qr, hA⟩ := Finset.card_eq_three.1 (prof low)
    have mA : ∀ v, Act 𝔾 a v ∧ mul 𝔾 v = 2 ↔ v = p ∨ v = q ∨ v = r := fun v => by
      have : v ∈ (Finset.univ.filter fun v => Act 𝔾 a v ∧ mul 𝔾 v = 2) ↔ v ∈ ({p, q, r} : Finset V) := by rw [hA]
      simpa using this
    have hp := (mA p).2 (by simp); have hq := (mA q).2 (by simp); have hr := (mA r).2 (by simp)
    have sub : ({p, q, r} : Finset V) ⊆ Finset.univ.filter fun v => Act 𝔾 a v := fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ((mA v).2 hv).1⟩
    have sum3 : ∀ f : V → ℕ, ∑ v ∈ ({p, q, r} : Finset V), f v = f p + f q + f r := fun f => by
      rw [Finset.sum_insert (by simp [pq, pr]), Finset.sum_pair qr]; ring
    have j3 : 3 ≤ J x a := by
      have := Finset.sum_le_sum_of_subset (f := fun v => (mul 𝔾 v).choose 2) sub
      rw [sum3, hp.2, hq.2, hr.2] at this
      exact this
    have m3 : (extras x a p).card + (extras x a q).card + (extras x a r).card ≤ M x a := by
      have := Finset.sum_le_sum_of_subset (f := fun v => (mul 𝔾 v - 1) * (extras x a v).card) sub
      rw [sum3, hp.2, hq.2, hr.2] at this
      simpa [M] using this
    -- a ray without active extra neighbour is a mate of both others
    have bad : ∀ {u v w : V}, u ≠ v → u ≠ w → (∀ y, Act 𝔾 a y ∧ mul 𝔾 y = 2 ↔ y = u ∨ y = v ∨ y = w) → (extras x a u).card = 0 → Mate 𝔾 u v := by
      intro u v w uv uw m e0
      by_contra n
      have au := (m u).2 (by simp)
      by_cases k : Mate 𝔾 u w
      · obtain ⟨o, t, ht, h1, h2⟩ := k
        have := ae au.1 ht h1 fun y my ay hy => by
          rcases (m y).1 ⟨ay, le_antisymm (low y ay) hy⟩ with rfl | rfl | rfl
          exacts [h1, absurd my n, h2]
        omega
      · obtain ⟨t, ht, h1⟩ := S.sys.base_of u
        have := ae au.1 ht h1 fun y my ay hy => by
          rcases (m y).1 ⟨ay, le_antisymm (low y ay) hy⟩ with rfl | rfl | rfl
          exacts [h1, absurd my n, absurd my k]
        omega
    -- two such rays would give a base with all three
    have two : ∀ {u v w : V}, u ≠ v → u ≠ w → v ≠ w → (∀ y, Act 𝔾 a y ∧ mul 𝔾 y = 2 ↔ y = u ∨ y = v ∨ y = w) → (extras x a u).card = 0 → (extras x a v).card = 0 → False := by
      intro u v w uv uw vw m e0 e1
      have o1 := (bad uv uw m e0).1
      have o2 := (bad (w := v) uw uv (fun y => by rw [m]; tauto) e0).1
      have o3 := (bad (w := u) vw uv.symm (fun y => by rw [m]; tauto) e1).1
      have := ae ((m u).2 (by simp)).1 (triangle o1 o2 o3) (by simp) fun y my ay hy => by
        have := (m y).1 ⟨ay, le_antisymm (low y ay) hy⟩
        simpa using this
      omega
    have t1 := @two p q r pq pr qr mA
    have t2 := @two p r q pr pq qr.symm fun y => by rw [mA]; tauto
    have t3 := @two q r p qr pq.symm pr.symm fun y => by rw [mA]; tauto
    by_contra hlt
    by_cases c1 : (extras x a p).card = 0
    · by_cases c2 : (extras x a q).card = 0
      · exact t1 c1 c2
      · by_cases c3 : (extras x a r).card = 0
        · exact t2 c1 c3
        · omega
    · by_cases c2 : (extras x a q).card = 0
      · by_cases c3 : (extras x a r).card = 0
        · exact t3 c2 c3
        · omega
      · omega

/-- **"At most one cut is low."** -/
theorem one_low (prof : (∀ v, Act 𝔾 a v → mul 𝔾 v ≤ 2) → (Finset.univ.filter fun v => Act 𝔾 a v ∧ mul 𝔾 v = 2).card = 3) : (lowCuts 𝔾 a).card ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ (lowCuts 𝔾 a).card := by omega
  have hx := bow S.ks
  have o1 := S.sys.one_le
  have g3 := gaps_of_two S.ks o1 h2
  have j5 := S.five_le prof
  have n9 : (ActivePairs.off x a).card = 9 := by have := ActivePairs.off_card (x := x) a; have := S.nine; omega
  have pc := pairs_count S.ks o1 a
  rw [n9, show Nat.choose 9 2 = 36 by decide] at pc
  obtain ⟨F₁, h1, F₂, h2, ne⟩ := Finset.one_lt_card.1 h2
  have dl : ∀ F ∈ lowCuts 𝔾 a, F ∈ DirectedContacts.dirLow x a (ActivePairs.off x a) := fun F hF => by
    obtain ⟨hF, v, vF, av, k⟩ := Finset.mem_filter.1 hF
    obtain ⟨b1, b2, b3⟩ := mem_cuts.1 hF
    refine Finset.mem_filter.2 ⟨(OneLowPair.mem_pairs hx).2 ⟨ActivePairs.mem_off.2 ⟨b1, b2⟩, b3⟩, v, vF, (ActivePairs.act_inner hx av.1).2 av, le_antisymm ?_ ?_⟩
    · refine le_trans (Finset.card_le_card fun u hu => ?_) k
      obtain ⟨-, i1, i2, C, hC, d, uC⟩ := Finset.mem_filter.1 hu
      obtain ⟨C1, C2⟩ := ActivePairs.mem_off.1 hC
      exact mem_directed.2 ⟨(ActivePairs.act_inner hx (u := u) (o := a) (by rintro rfl; exact C2 uC)).1 i1, ⟨fun e => Finset.disjoint_left.1 d vF (e ▸ uC), i2⟩, C, C1, d, uC⟩
    · obtain ⟨u, au, o, s, hs, d, us⟩ := ThreeCuts.blocker S.ks S.nine b1 vF av
      have so := OneLowPair.act_off au hs us
      exact Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨s, so, us⟩, (ActivePairs.act_inner hx au.1).2 au, o.2, s, so, d, us⟩⟩
  have t := DirectedContacts.table_directed (ActivePairs.cut hx) ActivePairs.off_base (ActivePairs.off_forces S.ks a) n9 (M := {F₁, F₂})
    (by simp [Finset.insert_subset_iff, dl _ h1, dl _ h2]) (by rw [Finset.card_pair ne]; norm_num)
  rw [Finset.card_pair ne, ActivePairs.pairs_card hx, S.load_a] at t
  have t : 29 ≤ (ActivePairs.contacts x a (ActivePairs.off x a)).card := t
  omega

/-- **All local tests of section 4 hold.** -/
theorem localTests (prof : (∀ v, Act 𝔾 a v → mul 𝔾 v ≤ 2) → (Finset.univ.filter fun v => Act 𝔾 a v ∧ mul 𝔾 v = 2).card = 3) : LocalTests 𝔾 a := by
  have T := S.sys.thirteen
  have f := S.four
  refine ⟨fun u v h hu hv => ?_, fun v hv => ?_, fun v hv hn => ?_, fun h v w hB o e => ?_, fun t ht v hv av => ?_, fun t ht v hv av no => active_extra_general S.ks S.nine ht hv av no,
    fun v w h1 h2 h3 => ThreeCuts.no_target S.ks S.nine (by rintro rfl; omega) h1 h2 h3, S.one_low prof⟩
  · have k := NineTransfer.pair_general S.ks (retained (a := a)) (u := u) (v := v) ⟨h, hu, hv⟩
    unfold activeLoad; omega
  · have k := NineTransfer.one_general S.ks (retained (a := a)) hv
    have ee : HeightSupports.eps 𝔾 a v ≤ if ∃ t ∈ cuts 𝔾 a, v ∈ t then 1 else 0 := by
      unfold HeightSupports.eps
      split_ifs with q1 q2 <;> try omega
      obtain ⟨y, m, o⟩ := q1
      obtain ⟨t, ht, k, -⟩ := cut_of_mate hv m o
      exact absurd ⟨t, ht, k⟩ q2
    unfold activeLoad; omega
  · have := outside_general S.ks hv hn; omega
  · obtain ⟨h1, h2, -, h3⟩ := equality_general S.ks hB o (by omega)
    have := S.load_one h
    exact ⟨h1, h2, by omega⟩
  · obtain ⟨u, au, o, s, hs, d, us⟩ := ThreeCuts.blocker S.ks S.nine ht hv av
    exact Finset.card_pos.2 ⟨u, mem_directed.2 ⟨au, o, s, hs, d, us⟩⟩

end Four
end ThirteenThreefold
