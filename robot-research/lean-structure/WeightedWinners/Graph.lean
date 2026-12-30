import WeightedWinners.Statement
import EndPrices.Main
import Bridge.Rules

/-!
# The graph: eleven bases on 29 rays, bow-ties and loose bases

`Sys G x`: what is used of the graph.  `G` may be the graph of all right angles, but further right angles of
the vectors are allowed.
-/

open Classical TriangleRules

namespace WeightedWinners

open EndPrices
open SharedWinner (basesAt Shared Extra extraDeg)
open ThreeLoose (numExtra)

/-- The number of protected extra neighbours. -/
noncomputable def jj {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := {u ∈ partners G v | Prot G u}.card

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}
set_option linter.unusedSectionVars false
set_option linter.deprecated false

lemma mem_partners {v u : V} : u ∈ partners G v ↔ Partner G v u := by simp [partners]

lemma extra_iff {v u : V} : Extra G (bases G) v u ↔ Partner G v u := partner_iff.symm

lemma extraDeg_eq (v : V) : extraDeg G (bases G) v = mm G v := by
  unfold extraDeg mm partners
  rw [Fintype.card_subtype]
  congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact extra_iff

/-- Double count of extra pairs between two sets. -/
lemma sum_ends (P Q : V → Prop) :
    ∑ v with P v, {u ∈ partners G v | Q u}.card = ∑ u with Q u, {v ∈ partners G u | P v}.card := by
  have e : ∀ P Q : V → Prop, ∑ v with P v, {u ∈ partners G v | Q u}.card =
      ∑ v, ∑ u, if P v ∧ Q u ∧ Partner G v u then 1 else 0 := fun P Q => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hP
    · rw [← Finset.card_filter]
      congr 1; ext u
      simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and, hP]; tauto
    · simp [hP]
  rw [e, e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have : Partner G u v ↔ Partner G v u := ⟨partner_symm, partner_symm⟩
  congr 1; rw [this]; exact propext (by tauto)

namespace Bows
variable {s : ℕ} (S : Bows s G x)
include S

lemma sq : NoSquare G := noSquare_of S.emb

lemma pair {v u : V} (h : Partner G v u) : kk G v + kk G u ≤ 7 := by
  have := pairTheorem G x S.emb S.unc S.flat v u h
  rw [S.eleven] at this; omega

lemma card_shared : (Finset.univ.filter (IsShared G)).card = s := by
  obtain ⟨c1, c2⟩ := counts S.flat
  have r := S.rays; rw [S.eleven] at c2
  have : numShared G = s := by omega
  exact this

lemma card_private : (Finset.univ.filter fun v => ¬IsShared G v).card + 2 * s = 33 := by
  obtain ⟨c1, c2⟩ := counts S.flat
  have r := S.rays; rw [S.eleven] at c2
  have : numPrivate G + 2 * s = 33 := by omega
  exact this

lemma num_shared {v : V} (h : IsShared G v) : (basesAt (bases G) v).card = 2 := by
  have := numBases_eq S.flat v
  rwa [if_pos h] at this

lemma num_private {v : V} (h : ¬IsShared G v) : (basesAt (bases G) v).card = 1 := by
  have := numBases_eq S.flat v
  rwa [if_neg h] at this

lemma cov (v : V) : ∃ t ∈ bases G, v ∈ t := by
  have h : 0 < (basesAt (bases G) v).card := by
    by_cases h : IsShared G v
    · rw [S.num_shared h]; norm_num
    · rw [S.num_private h]; norm_num
  obtain ⟨t, ht⟩ := Finset.card_pos.1 h
  exact ⟨t, EndPrices.mem_basesAt.1 ht⟩

/-- Two shared rays are in no common base. -/
lemma shared_eq {t : Finset V} (ht : t ∈ bases G) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (sa : IsShared G a)
    (sb : IsShared G b) : a = b :=
  Finset.card_le_one.1 (S.one t ht) a (Finset.mem_filter.2 ⟨ha, sa⟩) b (Finset.mem_filter.2 ⟨hb, sb⟩)

lemma zz_shared {v : V} (h : IsShared G v) : zz G v = 0 := by
  have h1 := zz_sum S.sq v
  rw [if_pos h] at h1
  have h2 : ∑ t ∈ basesAt (bases G) v, dd G t ≤ ∑ _t ∈ basesAt (bases G) v, 1 :=
    Finset.sum_le_sum fun t ht => S.one t (EndPrices.mem_basesAt.1 ht).1
  rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
  unfold numBases at h1
  omega

lemma zz_private {v : V} (h : ¬IsShared G v) : zz G v ≤ 1 := by
  have h1 := zz_sum S.sq v
  rw [if_neg h] at h1
  have h2 : ∑ t ∈ basesAt (bases G) v, dd G t ≤ ∑ _t ∈ basesAt (bases G) v, 1 :=
    Finset.sum_le_sum fun t ht => S.one t (EndPrices.mem_basesAt.1 ht).1
  rw [Finset.sum_const, smul_eq_mul, mul_one, S.num_private h] at h2
  omega

/-- Rule 1': five bases without a neighbour of the ray.  So `z + m + q ≤ 4` for a shared ray. -/
lemma kk_shared {v : V} (h : IsShared G v) : kk G v ≤ 4 := by
  have h1 := touched_flat S.flat S.sq v
  have h2 := rule1' G x S.emb S.unc v (by have := S.num_shared h; exact this.le)
  have h3 : (touched G v).card + {t ∈ G.cliqueFinset 3 | ∀ u ∈ t, ¬G.Adj v u}.card = (bases G).card := by
    rw [← card_not (bases G) (fun t => ∃ u ∈ t, G.Adj v u)]
    congr 2
    · ext t; simp [bases, touched]
    · ext t; simp [bases]
  rw [S.eleven] at h3
  have h4 : numBases G v = 2 := S.num_shared h
  omega

lemma qq_le' (v : V) : qq G v ≤ mm G v := qq_le v

lemma jj_le (v : V) : jj G v ≤ qq G v :=
  Finset.card_le_card fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨h1, h2.1⟩

/-- A private ray with a protected extra neighbour. -/
lemma kk_of_prot {v u : V} (h : Partner G v u) (hu : Prot G u) : kk G v ≤ 4 := by
  have := S.pair h
  have h2 : 3 ≤ kk G u := by unfold kk; have := hu.2.1; omega
  omega

lemma jj_pos {v : V} (h : 0 < jj G v) : mm G v + jj G v ≤ 4 - zz G v ∧ zz G v ≤ 4 := by
  obtain ⟨u, hu⟩ := Finset.card_pos.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  have := S.kk_of_prot (mem_partners.1 h1) h2
  have := S.jj_le v
  unfold kk at *
  omega

lemma sum_jj : ∑ v with ¬IsShared G v, jj G v = 3 * (Finset.univ.filter (Prot G)).card := by
  unfold jj
  have h : ∑ v with ¬IsShared G v, {u ∈ partners G v | Prot G u}.card =
      ∑ u with Prot G u, {v ∈ partners G u | ¬IsShared G v}.card := by
    convert sum_ends (G := G) (fun v => ¬IsShared G v) (Prot G)
  rw [h]
  have : ∀ u ∈ Finset.univ.filter (Prot G), {v ∈ partners G u | ¬IsShared G v}.card = 3 := by
    intro u hu
    have hu := (Finset.mem_filter.1 hu).2
    have h := card_not (partners G u) (IsShared G)
    have e1 : {v ∈ partners G u | IsShared G v}.card = 0 := hu.2.2
    have e2 : (partners G u).card = 3 := hu.2.1
    omega
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_mm_split : ∑ v with IsShared G v, mm G v + ∑ v with ¬IsShared G v, mm G v = 2 * numExtra G := by
  rw [Finset.sum_filter_add_sum_filter_not]; exact sum_mm

/-- A shared ray with three extra neighbours, not all private, has a shared partner, unique, with at most two
extra neighbours. -/
lemma three_unprotected {v : V} (h : IsShared G v) (h3 : mm G v = 3) (hp : ¬Prot G v) :
    ∃ u, IsShared G u ∧ Partner G v u ∧ mm G u ≤ 2 ∧ qq G u = 1 := by
  have q0 : 0 < qq G v := Nat.pos_of_ne_zero fun e => hp ⟨h, h3, e⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.1 q0
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  have h1 := mem_partners.1 h1
  have := S.pair h1
  have q1 : 0 < qq G u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm h1), h⟩⟩
  have := S.qq_le' u
  refine ⟨u, h2, h1, ?_, ?_⟩ <;> unfold kk at * <;> omega

/-- Two shared partners of `u` are equal if `qq u = 1`. -/
lemma uniq_shared {u v w : V} (hq : qq G u = 1) (h1 : Partner G u v) (h2 : Partner G u w) (sv : IsShared G v)
    (sw : IsShared G w) : v = w :=
  Finset.card_le_one.1 hq.le v (Finset.mem_filter.2 ⟨mem_partners.2 h1, sv⟩) w
    (Finset.mem_filter.2 ⟨mem_partners.2 h2, sw⟩)

/-- At most as many unprotected shared rays with three extra neighbours as shared rays with at most two. -/
lemma card_three : (Finset.univ.filter fun v => IsShared G v ∧ mm G v = 3 ∧ ¬Prot G v).card ≤
    (Finset.univ.filter fun v => IsShared G v ∧ mm G v ≤ 2).card := by
  choose! f f1 f2 f3 f4 using fun v (h : IsShared G v ∧ mm G v = 3 ∧ ¬Prot G v) =>
    S.three_unprotected h.1 h.2.1 h.2.2
  refine Finset.card_le_card_of_injOn f (fun v hv => ?_) fun v hv w hw hvw => ?_
  · have hv := (Finset.mem_filter.1 hv).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, f1 v hv, f3 v hv⟩)
  · have hv := (Finset.mem_filter.1 hv).2
    have hw := (Finset.mem_filter.1 hw).2
    exact S.uniq_shared (f4 v hv) (partner_symm (f2 v hv)) (by rw [hvw]; exact partner_symm (f2 w hw)) hv.1 hw.1

/-! ### Loose bases -/

/-- A private ray without shared mate lies in a base without shared ray. -/
lemma loose_base {u : V} (hu : ¬IsShared G u) (hz : zz G u = 0) :
    ∃ t ∈ (bases G).filter (fun t => dd G t = 0), u ∈ t := by
  obtain ⟨t, ht, hut⟩ := S.cov u
  refine ⟨t, Finset.mem_filter.2 ⟨ht, ?_⟩, hut⟩
  have h1 := zz_sum S.sq u
  rw [if_neg hu, hz] at h1
  have := Finset.single_le_sum (f := dd G) (fun _ _ => Nat.zero_le _) (EndPrices.mem_basesAt.2 ⟨ht, hut⟩)
  omega

lemma card_loose_bases : ((bases G).filter fun t => dd G t = 0).card + 2 * s = 11 := by
  have h1 : ∑ t ∈ bases G, dd G t = 2 * s := by
    have h := sum_numBases (G := G) (Finset.univ.filter (IsShared G))
    have h2 : ∑ u with IsShared G u, numBases G u = 2 * s := by
      refine (Finset.sum_congr rfl fun u hu => S.num_shared (Finset.mem_filter.1 hu).2).trans ?_
      rw [Finset.sum_const, S.card_shared, smul_eq_mul, mul_comm]
    rw [h2] at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold dd; congr 1; ext u; simp
  have h2 : ∀ t ∈ bases G, dd G t = if ¬dd G t = 0 then 1 else 0 := fun t ht => by
    have : dd G t ≤ 1 := S.one t ht
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h2, ← Finset.card_filter] at h1
  have h1 : ((bases G).filter fun t => ¬dd G t = 0).card = 2 * s := by convert h1
  have : ((bases G).filter fun t => dd G t = 0).card + ((bases G).filter fun t => ¬dd G t = 0).card = (bases G).card := by
    convert card_not (bases G) (fun t => dd G t = 0)
  rw [S.eleven] at this
  omega

/-- At most three extra neighbours in loose bases. -/
lemma loose_le (v : V) : {u ∈ partners G v | ¬IsShared G u ∧ zz G u = 0}.card ≤ 3 := by
  have c := S.card_loose_bases
  have c4 := S.four
  refine le_trans ?_ (show ((bases G).filter fun t => dd G t = 0).card ≤ 3 by omega)
  choose! f f1 f2 using fun u (h : ¬IsShared G u ∧ zz G u = 0) => S.loose_base h.1 h.2
  refine Finset.card_le_card_of_injOn f (fun u hu => f1 u (Finset.mem_filter.1 hu).2) fun u hu w hw huw => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hw
  have h1 := mem_partners.1 h1
  have h3 := mem_partners.1 h3
  by_contra hne
  have b := (Finset.mem_filter.1 (f1 u h2)).1
  have := mem_of_two S.sq b (f2 u h2) (by rw [huw]; exact f2 w h4) hne h1.1 h3.1
  exact (partner_iff.1 h1).2 ⟨_, b, this, f2 u h2⟩

/-- A shared ray with four extra neighbours has a partner with one extra neighbour. -/
lemma four_partner {v : V} (h : IsShared G v) (h4 : mm G v = 4) :
    ∃ u, ¬IsShared G u ∧ Partner G v u ∧ mm G u = 1 ∧ qq G u = 1 := by
  have k := S.kk_shared h
  have q0 : qq G v = 0 := by unfold kk at k; omega
  have : ∃ u ∈ partners G v, ¬(¬IsShared G u ∧ zz G u = 0) := by
    by_contra hn
    push Not at hn
    have := S.loose_le v
    rw [Finset.filter_true_of_mem fun u hu => hn u hu] at this
    unfold mm at h4; omega
  obtain ⟨u, hu, hz⟩ := this
  have hs : ¬IsShared G u := fun hs => by
    have := Finset.card_eq_zero.1 q0
    exact absurd (Finset.mem_filter.2 ⟨hu, hs⟩) (by rw [this]; simp)
  have hu := mem_partners.1 hu
  have := S.pair hu
  have q1 : 0 < qq G u := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨mem_partners.2 (partner_symm hu), h⟩⟩
  have := S.qq_le' u
  have : zz G u ≠ 0 := fun e => hz ⟨hs, e⟩
  refine ⟨u, hs, hu, ?_, ?_⟩ <;> unfold kk at * <;> omega

lemma card_four : (Finset.univ.filter fun v => IsShared G v ∧ mm G v = 4).card ≤
    ∑ v with ¬IsShared G v, (2 - mm G v) := by
  choose! f f1 f2 f3 f4 using fun v (h : IsShared G v ∧ mm G v = 4) => S.four_partner h.1 h.2
  have h1 : (Finset.univ.filter fun v => IsShared G v ∧ mm G v = 4).card ≤
      (Finset.univ.filter fun v => ¬IsShared G v ∧ mm G v = 1).card := by
    refine Finset.card_le_card_of_injOn f (fun v hv => ?_) fun v hv w hw hvw => ?_
    · have hv := (Finset.mem_filter.1 hv).2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, f1 v hv, f3 v hv⟩)
    · have hv := (Finset.mem_filter.1 hv).2
      have hw := (Finset.mem_filter.1 hw).2
      exact S.uniq_shared (f4 v hv) (partner_symm (f2 v hv)) (by rw [hvw]; exact partner_symm (f2 w hw)) hv.1 hw.1
  refine h1.trans ?_
  rw [← Finset.filter_filter, Finset.card_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs <;> omega

end Bows

end

end WeightedWinners
