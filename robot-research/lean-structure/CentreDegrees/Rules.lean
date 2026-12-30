import CentreDegrees.Second
import EndPrices.Main

/-!
# The combinatorial conditions of the programs hold  (math-model 021, 026b, 026f, 026g)
-/

namespace CentreDegrees
lemma prices_ok : ∀ k < 7, ∀ j < 7, 1 ≤ k → 1 ≤ j → k + j ≤ 7 → PP k + PP j ≤ 0 ∧ PC k - PC (7 - j) ≤ 0 := by
  intro k hk j hj
  interval_cases k <;> interval_cases j <;> decide
end CentreDegrees

open Classical TriangleRules

namespace CentreDegrees

open EndPrices WeightedWinners
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- The number of private extra neighbours. -/
lemma mq (v : V) : mm G v - qq G v = {u ∈ partners G v | ¬IsShared G u}.card := by
  have h := card_not (partners G v) (IsShared G)
  have e1 : (partners G v).card = mm G v := rfl
  have e2 : {u ∈ partners G v | IsShared G u}.card = qq G v := rfl
  omega

lemma lo_eq (v : V) : nb G (Lo G) v = {u ∈ partners G v | ¬IsShared G u ∧ zz G u = 0}.card := by
  unfold nb; exact congrArg Finset.card (by ext u; rw [Finset.mem_filter, Finset.mem_filter]; rfl)

lemma sum_union_le (T : Finset (Finset V)) (f : V → ℕ) : ∑ v ∈ T.biUnion id, f v ≤ ∑ t ∈ T, ∑ v ∈ t, f v := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    refine le_trans ?_ (Nat.add_le_add_left ih _)
    have := Finset.sum_union_inter (s₁ := id a) (s₂ := T.biUnion id) (f := f)
    simp only [id] at this ⊢
    omega

section
variable (S : Sys G x)
include S

/-- **Matching**: from `k + k' ≤ 7` for each extra pair. -/
lemma matching {P Q : V → Prop} {f g : V → ℕ} (hf : ∀ v, P v → f v = {u ∈ partners G v | Q u}.card)
    (hg : ∀ u, Q u → g u = {v ∈ partners G u | P v}.card) : Matching G P Q f g := by
  refine ⟨?_, fun i _ => ?_⟩
  · rw [Finset.sum_congr rfl fun v hv => hf v (Finset.mem_filter.1 hv).2,
      Finset.sum_congr rfl fun v hv => hg v (Finset.mem_filter.1 hv).2]
    convert sum_ends (G := G) P Q
  · rw [Finset.sum_congr rfl fun v hv => hf v (Finset.mem_filter.1 hv).2.1]
    have e : ∑ v with P v ∧ i ≤ kk G v, {u ∈ partners G v | Q u}.card =
        ∑ u with Q u, {v ∈ partners G u | P v ∧ i ≤ kk G v}.card := by
      convert sum_ends (G := G) (fun v => P v ∧ i ≤ kk G v) Q
    rw [e, ← Finset.filter_filter, Finset.sum_filter (fun u => kk G u ≤ 7 - i)]
    refine Finset.sum_le_sum fun u hu => ?_
    split_ifs with h
    · rw [hg u (Finset.mem_filter.1 hu).2]
      exact Finset.card_le_card fun v hv => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2.1⟩
    · refine le_of_eq (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv => ?_))
      obtain ⟨h1, -, h2⟩ := Finset.mem_filter.1 hv
      have := WeightedWinners.Bows.pair S (mem_partners.1 h1)
      omega

lemma centre_zz {v : V} (hv : IsShared G v) : zz G v = 0 := by
  refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun u hu => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  exact WeightedWinners.Sys.mate_private S hv h1 h2

/-- Rule 1' for a private ray. -/
lemma kk_private {v : V} (h : ¬IsShared G v) : kk G v ≤ 5 := by
  have h4 : numBases G v = 1 := WeightedWinners.Bows.num_private S h
  have h1 := touched_flat S.flat (WeightedWinners.Bows.sq S) v
  have h2 := rule1' G x S.emb S.unc v (by have := h4; unfold numBases at this; exact this.le.trans one_le_two)
  have h3 : (touched G v).card + {t ∈ G.cliqueFinset 3 | ∀ u ∈ t, ¬G.Adj v u}.card = (bases G).card := by
    rw [← card_not (bases G) (fun t => ∃ u ∈ t, G.Adj v u)]
    congr 2
    · ext t; simp [bases, touched]
    · ext t; simp [bases]
  rw [S.eleven] at h3
  omega

/-- **The budget.** -/
lemma budget : ∑ v, price G v ≤ 0 := by
  let f : V → V → ℤ := fun v u => if IsShared G v then (if IsShared G u then 0 else -PC (7 - kk G v)) else
    if IsShared G u then PC (kk G v) else PP (kk G v)
  have e : ∀ v, price G v = ∑ u, if Partner G v u then f v u else 0 := fun v => by
    have a : ∑ u, (if Partner G v u then f v u else 0) = ∑ u ∈ partners G v, f v u := by
      rw [partners, Finset.sum_filter]
    have c1 : ((mm G v : ℤ) - qq G v) = {u ∈ partners G v | ¬IsShared G u}.card := by
      rw [← mq]; have := WeightedWinners.Bows.qq_le' S v; omega
    have c2 : (qq G v : ℤ) = {u ∈ partners G v | IsShared G u}.card := rfl
    rw [a, ← Finset.sum_filter_add_sum_filter_not _ (IsShared G)]
    unfold price
    by_cases h : IsShared G v
    · rw [if_pos h, Finset.sum_congr rfl fun u hu => show f v u = 0 by simp [f, h, (Finset.mem_filter.1 hu).2],
        Finset.sum_congr rfl fun u hu => show f v u = -PC (7 - kk G v) by simp [f, h, (Finset.mem_filter.1 hu).2]]
      rw [Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, c1]; ring
    · rw [if_neg h, Finset.sum_congr rfl fun u hu => show f v u = PC (kk G v) by simp [f, h, (Finset.mem_filter.1 hu).2],
        Finset.sum_congr rfl fun u hu => show f v u = PP (kk G v) by simp [f, h, (Finset.mem_filter.1 hu).2]]
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, c1, c2]; ring
  have two : 2 * ∑ v, price G v = ∑ v, ∑ u, if Partner G v u then f v u + f u v else 0 := by
    have s : ∑ v, price G v = ∑ v, ∑ u, if Partner G v u then f u v else 0 := by
      rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have : Partner G v u ↔ Partner G u v := ⟨partner_symm, partner_symm⟩
      simp only [this]
    rw [two_mul]
    nth_rw 1 [Finset.sum_congr rfl fun v _ => e v]
    rw [s, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  have : ∑ v, ∑ u, (if Partner G v u then f v u + f u v else 0) ≤ 0 := by
    refine Finset.sum_nonpos fun v _ => Finset.sum_nonpos fun u _ => ?_
    split_ifs with h
    swap; · exact le_rfl
    have k := WeightedWinners.Bows.pair S h
    have p1 : 0 < mm G v := Finset.card_pos.2 ⟨u, mem_partners.2 h⟩
    have p2 : 0 < mm G u := Finset.card_pos.2 ⟨v, mem_partners.2 (partner_symm h)⟩
    have k1 : 1 ≤ kk G v := by unfold kk; omega
    have k2 : 1 ≤ kk G u := by unfold kk; omega
    have o1 := prices_ok (kk G v) (by omega) (kk G u) (by omega) k1 k2 k
    have o2 := prices_ok (kk G u) (by omega) (kk G v) (by omega) k2 k1 (by omega)
    by_cases a : IsShared G v <;> by_cases b : IsShared G u <;> simp only [f, a, b, if_true, if_false]
    · norm_num
    · linarith [o2.2]
    · linarith [o1.2]
    · exact o1.1
  omega

/-- At most three pairs between loose bases. -/
lemma ll_le : ∑ v ∈ Ln G, nb G (Lo G) v ≤ 6 := by
  have sq := WeightedWinners.Bows.sq S
  have c3 := WeightedWinners.Sys.card_loose_bases S
  set T := (bases G).filter fun t => dd G t = 0 with hT
  have hb : ∀ t ∈ T, t ∈ bases G := fun t ht => (Finset.mem_filter.1 ht).1
  have h1 := Finset.sum_le_sum fun v (_ : v ∈ Ln G) => WeightedWinners.Sys.nb_loose S v
  rw [Finset.sum_comm] at h1
  refine h1.trans ?_
  have key : ∀ t' ∈ T, ∑ v ∈ Ln G, {u ∈ t' | Partner G v u}.card ≤ 2 := fun t' ht' => by
    have sub : Ln G ⊆ T.biUnion id := fun v hv => by
      obtain ⟨t, ht, hvt⟩ := WeightedWinners.Bows.loose_base S (mem_Ln.1 hv).1 (mem_Ln.1 hv).2
      exact Finset.mem_biUnion.2 ⟨t, ht, hvt⟩
    have own : ∀ v ∈ t', {u ∈ t' | Partner G v u}.card = 0 := fun v hv =>
      Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun u hu =>
        (partner_iff.1 (Finset.mem_filter.1 hu).2).2 ⟨t', hb t' ht', hv, (Finset.mem_filter.1 hu).1⟩)
    have sub : (Ln G).filter (fun v => v ∉ t') ⊆ (T.erase t').biUnion id := fun v hv => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
      obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.1 (sub h1)
      exact Finset.mem_biUnion.2 ⟨t, Finset.mem_erase.2 ⟨fun e => h2 (e ▸ hvt), ht⟩, hvt⟩
    have a : ∑ v ∈ Ln G, {u ∈ t' | Partner G v u}.card = ∑ v ∈ (Ln G).filter (fun v => v ∉ t'), {u ∈ t' | Partner G v u}.card := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : v ∈ t'
      · rw [if_neg (not_not.2 h)]; exact own v h
      · rw [if_pos h]
    have b : ∀ t ∈ T.erase t', ∑ v ∈ t, {u ∈ t' | Partner G v u}.card ≤ 1 := fun t ht => by
      have ht := hb t (Finset.mem_erase.1 ht).2
      by_contra hn
      push Not at hn
      obtain ⟨a, ha, a0⟩ : ∃ a ∈ t, 0 < {u ∈ t' | Partner G a u}.card := by
        by_contra hh
        push Not at hh
        have := Finset.sum_eq_zero fun a ha => Nat.le_zero.1 (hh a ha)
        omega
      obtain ⟨b, hb', b0⟩ : ∃ b ∈ t.erase a, 0 < {u ∈ t' | Partner G b u}.card := by
        by_contra hh
        push Not at hh
        have := Finset.sum_eq_zero fun a ha => Nat.le_zero.1 (hh a ha)
        rw [← Finset.add_sum_erase _ _ ha, this] at hn
        have := at_most (hb t' ht') a
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.1 a0
      obtain ⟨u', hu'⟩ := Finset.card_pos.1 b0
      obtain ⟨n1, n2⟩ := Finset.mem_erase.1 hb'
      exact no_two sq (hb t' ht') (tri_adj ht ha n2 n1.symm) (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hu').1
        (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hu').2
    rw [a]
    have d := sum_union_le (T.erase t') (fun v => {u ∈ t' | Partner G v u}.card)
    refine (Finset.sum_le_sum_of_subset sub).trans (d.trans ((Finset.sum_le_sum b).trans ?_))
    rw [Finset.sum_const, Finset.card_erase_of_mem ht', c3]; norm_num
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_const, c3]; norm_num

/-- Contacts and arrows between bow-ties. -/
lemma tie_counts : ∑ v ∈ Wn G, nb G (Wing G) v + 2 * ∑ v ∈ Wn G, qq G v + 3 * twoCC G ≤ 36 ∧
    2 * ∑ v ∈ Wn G, qq G v + twoCC G ≤ 12 := by
  have key : ∀ p ∈ (Cn G).offDiag, (RR G p.1 p.2).card + ((Arr G p.1 p.2).card + (Arr G p.2 p.1).card) +
      3 * (if G.Adj p.1 p.2 then 1 else 0) ≤ 3 ∧
      ((Arr G p.1 p.2).card + (Arr G p.2 p.1).card) + (if G.Adj p.1 p.2 then 1 else 0) ≤ 1 := by
    rintro ⟨X, Y⟩ hp
    obtain ⟨hX, hY, hne⟩ := Finset.mem_offDiag.1 hp
    obtain ⟨w, u, H⟩ := WeightedWinners.Sys.two S (X := X) (Y := Y) (mem_Cn.1 hX) (mem_Cn.1 hY) hne
    simp only
    split_ifs with h
    · have r0 : (RR G X Y).card = 0 := by
        refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
        obtain ⟨h1, h2, h3⟩ := mem_RR.1 (show (z.1, z.2) ∈ RR G X Y from hz)
        obtain ⟨i, j, e1⟩ := (H.bX.mem _).1 h1
        obtain ⟨k, l, e2⟩ := (H.bY.mem _).1 h2
        rw [e1, e2] at h3
        exact H.joined' h h3.1
      have r1 : (Arr G X Y).card = 0 := by
        refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
        obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hz
        obtain ⟨i, j, rfl⟩ := (H.bX.mem _).1 h1
        exact H.swap.joined h.symm h3.1.symm
      have r2 : (Arr G Y X).card = 0 := by
        refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
        obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hz
        obtain ⟨i, j, rfl⟩ := (H.bY.mem _).1 h1
        exact H.joined h h3.1.symm
      omega
    · have s := (side (Om := fun _ _ => False) S.emb H).1
      rcases (Arr G Y X).eq_empty_or_nonempty with e | ⟨v, hv⟩
      · rw [e, Finset.card_empty]
        rcases (Arr G X Y).eq_empty_or_nonempty with e' | ⟨v', hv'⟩
        · rw [e', Finset.card_empty] at s ⊢; omega
        · have := (in_cells S.emb H hv').2.1; omega
      · have o := out_card S.emb H hv
        have := (in_cells S.emb H.swap hv).2.1
        omega
  have sw : ∑ p ∈ (Cn G).offDiag, (Arr G p.2 p.1).card = ∑ p ∈ (Cn G).offDiag, (Arr G p.1 p.2).card := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun p hp => ?_) fun _ _ => rfl
    · obtain ⟨p1, p2, hne⟩ := Finset.mem_offDiag.1 hp
      exact Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1
    · obtain ⟨p1, p2, hne⟩ := Finset.mem_offDiag.1 hp
      exact ⟨(p.2, p.1), Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, rfl⟩
  have c12 : (Cn G).offDiag.card = 12 := by rw [Finset.offDiag_card, WeightedWinners.Sys.card_C S]
  have cc : ∑ p ∈ (Cn G).offDiag, (if G.Adj p.1 p.2 then 1 else 0) = twoCC G := WeightedWinners.Sys.cc_eq S
  have a := Finset.sum_le_sum fun p hp => (key p hp).1
  have b := Finset.sum_le_sum fun p hp => (key p hp).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, c12, smul_eq_mul, sw, cc] at a b
  have w1 := WeightedWinners.Sys.ww_le S
  have w2 := WeightedWinners.Sys.wc_le S
  omega

/-- The private extra neighbours of a ray with `k = 5` have `k ≤ 2`. -/
lemma five_low {v u : V} (h5 : kk G v = 5) (hu : u ∈ {u ∈ partners G v | ¬IsShared G u}) : Low G u := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  have := WeightedWinners.Bows.pair S (mem_partners.1 h1)
  exact ⟨h2, by omega⟩

lemma low_pairs : ∑ v with ¬IsShared G v ∧ kk G v = 5, (mm G v - qq G v).choose 2 ≤
    (({v | Low G v} : Finset V).card).choose 2 := by
  have e : ∀ v, (mm G v - qq G v).choose 2 = (Finset.powersetCard 2 {u ∈ partners G v | ¬IsShared G u}).card := fun v => by
    rw [Finset.card_powersetCard, mq]
  rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.card_biUnion, ← Finset.card_powersetCard]
  · refine Finset.card_le_card fun s hs => ?_
    obtain ⟨v, hv, hs⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hs
    exact Finset.mem_powersetCard.2 ⟨fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      five_low S (Finset.mem_filter.1 hv).2.2 (h1 hu)⟩, h2⟩
  · intro v _ w _ hne
    refine Finset.disjoint_left.2 fun s h1 h2 => ?_
    obtain ⟨a1, a2⟩ := Finset.mem_powersetCard.1 h1
    obtain ⟨b1, -⟩ := Finset.mem_powersetCard.1 h2
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 a2
    have P : ∀ {v z}, z ∈ {u ∈ partners G v | ¬IsShared G u} → G.Adj v z := fun h =>
      (mem_partners.1 (Finset.mem_filter.1 h).1).1
    exact WeightedWinners.Bows.sq S v w p q hne hpq (P (a1 (by simp))) (P (a1 (by simp))) (P (b1 (by simp)))
      (P (b1 (by simp)))

lemma low_split {v : V} (h5 : kk G v = 5) {n : ℕ} (hn : {u ∈ partners G v | ¬IsShared G u ∧ zz G u = 0}.card ≤ n) :
    mm G v - qq G v ≤ ({u | IsWing G u ∧ Low G u} : Finset V).card + min ({u | IsLoose G u ∧ Low G u} : Finset V).card n := by
  have t := WeightedWinners.Sys.mm_three S v
  have a : nb G (Wing G) v ≤ ({u | IsWing G u ∧ Low G u} : Finset V).card := Finset.card_le_card fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, five_low S h5 (Finset.mem_filter.2 ⟨h1, h2.1⟩)⟩
  have b : nb G (Lo G) v ≤ ({u | IsLoose G u ∧ Low G u} : Finset V).card := Finset.card_le_card fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, five_low S h5 (Finset.mem_filter.2 ⟨h1, h2.1⟩)⟩
  have c : nb G (Lo G) v ≤ n := by rw [lo_eq]; exact hn
  have := le_min b c
  omega

/-- **The numbers of WW, WL, LL.** -/
lemma row_counts : ∃ a b c : ℕ, c ≤ 3 ∧ ∑ v with IsLoose G v, (mm G v - qq G v) = b + 2 * c ∧
    ∑ v with IsWing G v, (mm G v - qq G v) = b + 2 * a ∧ b + 2 * ∑ v with IsLoose G v, qq G v ≤ 24 ∧
    2 * a + 2 * ∑ v with IsWing G v, qq G v + 3 * twoCC G ≤ 36 ∧
    a + ∑ v with IsLoose G v ∧ 4 ≤ kk G v, (mm G v - qq G v - 2) ≤
      ∑ v with IsWing G v ∧ kk G v ≤ 3, (mm G v - qq G v) := by
  obtain ⟨a, ha⟩ := even_ends (G := G) (Wing G)
  obtain ⟨c, hc⟩ := even_ends (G := G) (Lo G)
  have three : ∀ v, mm G v - qq G v = nb G (Wing G) v + nb G (Lo G) v := fun v => by
    have := WeightedWinners.Sys.mm_three S v; omega
  have ll := ll_le S
  have hc' : ∑ v ∈ Ln G, nb G (Lo G) v = 2 * c := hc
  have y1 : ∑ v ∈ Ln G, qq G v = ∑ v ∈ Cn G, nb G (Lo G) v := sum_ends (G := G) (Lo G) (IsShared G)
  have y3 : ∑ v ∈ Ln G, nb G (Wing G) v = ∑ v ∈ Wn G, nb G (Lo G) v := sum_ends (G := G) (Lo G) (Wing G)
  have lt := WeightedWinners.Sys.loose_total S
  have tc := (tie_counts S).1
  have ha' : ∑ v ∈ Wn G, nb G (Wing G) v = 2 * a := ha
  refine ⟨a, ∑ v ∈ Wn G, nb G (Lo G) v, c, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ v ∈ Ln G, _ = _
    rw [Finset.sum_congr rfl fun v _ => three v, Finset.sum_add_distrib, y3, hc']
  · change ∑ v ∈ Wn G, _ = _
    rw [Finset.sum_congr rfl fun v _ => three v, Finset.sum_add_distrib, ha']; ring
  · change _ + 2 * ∑ v ∈ Ln G, _ ≤ _
    rw [y1]; exact lt
  · change _ + 2 * ∑ v ∈ Wn G, _ + _ ≤ _
    rw [ha'] at tc; exact tc
  · rw [Finset.sum_congr rfl fun v _ => three v, Finset.sum_add_distrib]
    -- ends of WW at wings with `k ≤ 3`: at least half
    have m := (matching S (P := Wing G) (Q := Wing G) (f := nb G (Wing G)) (g := nb G (Wing G)) (fun _ _ => rfl)
      fun _ _ => rfl).2 4 (by norm_num)
    have sp : ∑ v ∈ Wn G, nb G (Wing G) v = ∑ v with Wing G v ∧ kk G v ≤ 3, nb G (Wing G) v +
        ∑ v with Wing G v ∧ 4 ≤ kk G v, nb G (Wing G) v := by
      rw [← Finset.sum_filter_add_sum_filter_not (Wn G) (fun v => kk G v ≤ 3)]
      unfold Wn
      rw [Finset.filter_filter, Finset.filter_filter]
      congr 1
      exact Finset.sum_congr (Finset.filter_congr fun v _ => by rw [not_le]; rfl) fun _ _ => rfl
    have h1 : a ≤ ∑ v with IsWing G v ∧ kk G v ≤ 3, nb G (Wing G) v := by
      change _ ≤ ∑ v with Wing G v ∧ kk G v ≤ 3, nb G (Wing G) v
      have m : ∑ v with Wing G v ∧ 4 ≤ kk G v, nb G (Wing G) v ≤ ∑ v with Wing G v ∧ kk G v ≤ 3, nb G (Wing G) v := m
      omega
    -- ends of WL
    have m2 := (matching S (P := Lo G) (Q := Wing G) (f := nb G (Wing G)) (g := nb G (Lo G)) (fun _ _ => rfl)
      fun _ _ => rfl).2 4 (by norm_num)
    have h2 : ∑ v with IsLoose G v ∧ 4 ≤ kk G v, (nb G (Wing G) v + nb G (Lo G) v - 2) ≤
        ∑ v with IsWing G v ∧ kk G v ≤ 3, nb G (Lo G) v := by
      refine le_trans (Finset.sum_le_sum fun v hv => ?_) m2
      have hv := (Finset.mem_filter.1 hv).2.1
      have : nb G (Lo G) v ≤ 2 := by rw [lo_eq]; exact Bows.loose_two S rfl hv.1 hv.2
      omega
    rw [Finset.sum_congr rfl fun v _ => show mm G v - qq G v - 2 = nb G (Wing G) v + nb G (Lo G) v - 2 by rw [three v]]
    exact add_le_add h1 h2

/-- The wing at the arrow of a centre of degree four. -/
lemma wing_eleven (v : V) (h : IsShared G v ∧ mm G v = 4) :
    ∃ u, IsWing G u ∧ Partner G v u ∧ mm G u = 1 ∧ qq G u = 1 := by
  have k := WeightedWinners.Bows.kk_shared S h.1
  have q0 : qq G v = 0 := by have := h.2; unfold kk at k; omega
  have t := WeightedWinners.Sys.mm_three S v
  have l : nb G (Lo G) v ≤ 3 := by rw [lo_eq]; exact WeightedWinners.Bows.loose_le S v
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < nb G (Wing G) v by have := h.2; omega)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  have h1 := mem_partners.1 h1
  have q1 : 0 < qq G u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm h1), h.1⟩⟩
  have p := WeightedWinners.Bows.pair S h1
  have q2 := WeightedWinners.Bows.qq_le' S u
  have z := h2.2
  have := h.2
  exact ⟨u, h2, h1, by unfold kk at p; omega, by unfold kk at p; omega⟩

/-- **All combinatorial conditions of the programs hold.** -/
theorem rowRules : RowRules G where
  centre v hv := ⟨centre_zz S hv, WeightedWinners.Bows.kk_shared S hv⟩
  private_ v hv := kk_private S hv
  le v := WeightedWinners.Bows.qq_le' S v
  total := sum_mm
  paid := by
    have h := (pathsTheorem G x S.emb S.flat).2.2.1
    have n4 : numShared G = 4 := WeightedWinners.Bows.card_shared S
    have e := (pathsTheorem G x S.emb S.flat).1
    rw [n4] at h
    simp only [e] at h
    norm_num at h ⊢
    exact h
  budget := budget S
  even := by obtain ⟨b, hb⟩ := Bows.twoCC_even (G := G); exact ⟨b, by omega⟩
  cc := matching S (fun _ _ => rfl) fun _ _ => rfl
  pc := matching S (fun _ _ => rfl) fun v _ => by convert mq v
  pp := matching S (fun v _ => by convert mq v) fun v _ => by convert mq v
  eligible v _ := Finset.card_le_card fun y hy => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    have := WeightedWinners.Bows.pair S (mem_partners.1 h1)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, by omega⟩
  counts := row_counts S
  lowPairs := low_pairs S
  lowWing v _ h5 := low_split S h5 (WeightedWinners.Bows.loose_le S v)
  lowLoose v hv h5 := low_split S h5 (Bows.loose_two S rfl hv.1 hv.2)
  arrows := (tie_counts S).2
  eleven := by
    choose! f f1 f2 f3 f4 using fun v (h : IsShared G v ∧ mm G v = 4) =>
      wing_eleven S v h
    refine Finset.card_le_card_of_injOn f (fun v hv => ?_) fun v hv w hw e => ?_
    · have hv := (Finset.mem_filter.1 hv).2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, f1 v hv, f3 v hv, f4 v hv⟩)
    · have hv := (Finset.mem_filter.1 hv).2
      have hw := (Finset.mem_filter.1 hw).2
      exact Bows.uniq_partner S (f3 v hv) (partner_symm (f2 v hv)) (by rw [e]; exact partner_symm (f2 w hw))

end

end CentreDegrees
