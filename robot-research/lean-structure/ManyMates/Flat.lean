import ManyMates.Statement
import TurnsHarmonic.Rules
import Bridge.Rules

/-!
# Flat systems with eleven bases, any centre mates

The bounds for `k`, the count of the contacts and Rule V at equality.  The proofs are those of `TurnsHarmonic` (`Total.lean`,
`Rules.lean`), where the structure `Eleven` also contains "at most one centre mate"; that part is not used here.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ManyMates

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq
open TurnsHarmonic.Eleven (Target qq_pos qq_lt)
open Turns hiding mates
open SharedWinner (basesAt Shared)
open WeightedWinners EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- The systems of 040b, 040c, 042c: at most one centre mate. -/
theorem Flat11.of_eleven {s : ℕ} (S : Eleven x s) : Flat11 x := ⟨S.ks, S.flat, S.eleven⟩

theorem Flat11.to_eleven (S : Flat11 x) (h : ∀ v, IsShared 𝔾 v → zz 𝔾 v ≤ 1) : Eleven x (numWith 𝔾 2) :=
  ⟨S.ks, S.flat, S.eleven, h, rfl⟩

namespace Flat11
variable (S : Flat11 x)
include S

theorem rays : BowTies.IsRays x := ⟨S.ks.ne_zero, S.ks.not_parallel⟩

theorem sq : NoSquare 𝔾 := noSq S.rays

/-- At most `11 - 5` bases contain `v` or a neighbour. -/
theorem kk_le (v : V) : kk 𝔾 v + numBases 𝔾 v ≤ 6 := by
  have h1 := touched_flat S.flat S.sq v
  have h2 := rule1' 𝔾 x S.ks.embedding S.ks.uncol v (by
    have : numBases 𝔾 v ≤ 2 := by rcases S.flat v with h | h <;> omega
    exact this)
  have h3 : (touched 𝔾 v).card + {t ∈ (𝔾).cliqueFinset 3 | ∀ u ∈ t, ¬(𝔾).Adj v u}.card = (bases 𝔾).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := bases 𝔾) (fun t => ∃ u ∈ t, (𝔾).Adj v u)]
    congr 2
    ext t; simp [bases]
  rw [S.eleven] at h3
  omega

theorem kk_centre {v : V} (h : IsShared 𝔾 v) : kk 𝔾 v ≤ 4 := by
  have h1 := S.kk_le v
  have h2 := numBases_eq S.flat v
  rw [ite_eq_left h] at h2; omega

theorem kk_private {v : V} (h : ¬IsShared 𝔾 v) : kk 𝔾 v ≤ 5 := by
  have h1 := S.kk_le v
  have h2 := numBases_eq S.flat v
  rw [ite_eq_right h] at h2; omega

theorem pair {v u : V} (h : Partner 𝔾 v u) : kk 𝔾 v + kk 𝔾 u ≤ 7 := by
  have := pair_flat S.flat S.sq h (four_left S.ks.embedding S.ks.uncol h)
  rw [S.eleven] at this; omega

theorem touched_card (v : V) : (touched 𝔾 v).card = numBases 𝔾 v + kk 𝔾 v := touched_flat S.flat S.sq v

/-- **Rule V at equality.** `v`, `w` centres in no common base, not orthogonal, `k(v) = 4`: one of them has an extra pair
with a mate of the other. -/
theorem rule_core {v w : V} (hv : IsShared 𝔾 v) (hw : IsShared 𝔾 w) (hvw : v ≠ w) (_hn : ¬Com 𝔾 v w)
    (ha : ¬(𝔾).Adj v w) (hc0 : ∀ c, Com 𝔾 v c → Com 𝔾 w c → False) (hk : kk 𝔾 v = 4) :
    (∃ u, Partner 𝔾 v u ∧ Com 𝔾 w u ∧ u ≠ w) ∨ ∃ u, Partner 𝔾 w u ∧ Com 𝔾 v u ∧ u ≠ v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  have hnv := numBases_eq S.flat v
  have hnw := numBases_eq S.flat w
  rw [ite_eq_left hv] at hnv
  rw [ite_eq_left hw] at hnw
  have h1 := S.touched_card v
  have h3 := Finset.card_filter_add_card_filter_not (s := bases 𝔾) (fun t => ∃ u ∈ t, (𝔾).Adj v u)
  rw [S.eleven] at h3
  have h1' : {t ∈ bases 𝔾 | ∃ u ∈ t, (𝔾).Adj v u}.card = 6 := by
    rw [← show (touched 𝔾 v).card = 6 by omega]; rfl
  rcases ruleVFull 𝔾 x S.ks.embedding (fun a b hab h => ⟨hab, h⟩) S.ks.uncol v w hvw with h | ⟨z, q, h4, h5, h6, h7⟩
  · have h8 : ({t ∈ (𝔾).cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ w ∧ ¬(𝔾).Adj v u} ∪ basesAt (bases 𝔾) w).card ≤
        {t ∈ bases 𝔾 | ¬∃ u ∈ t, (𝔾).Adj v u}.card := by
      refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · intro t ht
        obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
        exact Finset.mem_filter.2 ⟨t1, fun ⟨u, hu, hvu⟩ => (t2 u hu).2.2 hvu⟩
      · intro t ht
        obtain ⟨t1, t2⟩ := mem_basesAt.1 ht
        refine Finset.mem_filter.2 ⟨t1, fun ⟨u, hu, hvu⟩ => ?_⟩
        have huw : u ≠ w := by rintro rfl; exact ha hvu
        rcases adj_split hvu with hp | hc
        · exact huw (c1 u hp ⟨t, t1, t2, hu⟩)
        · exact hc0 _ hc ⟨t, t1, t2, hu⟩
    rw [Finset.card_union_of_disjoint] at h8
    · have h9 : (basesAt (bases 𝔾) w).card = 2 := hnw
      omega
    · rw [Finset.disjoint_left]
      intro t ht ht'
      exact ((Finset.mem_filter.1 ht).2 w (mem_basesAt.1 ht').2).2.1 rfl
  · have hc : Com 𝔾 v z := ⟨{v, z, q}, base_of h4 h5 h6, by simp, by simp⟩
    rcases adj_split h7 with hp | hc'
    · exact h4.ne' (c2 z hp hc)
    · exact hc0 _ hc hc'

theorem target_of {v w u : V} (hv : IsShared 𝔾 v) (hw : IsShared 𝔾 w) (hk : kk 𝔾 v = 4) (h1 : Partner 𝔾 v u)
    (h2 : Com 𝔾 w u) (huw : u ≠ w) (hu : ¬IsShared 𝔾 u) : Target x v w u := by
  obtain ⟨t, ht, wt, ut⟩ := h2
  have hm := mem_mates_of ht ut wt huw.symm
  have h3 := S.pair h1
  have h4 := zz_pos hw hm
  have h5 := qq_pos (partner_symm h1) hv
  have h6 := qq_le (G := 𝔾) u
  unfold kk at h3 hk
  refine ⟨hu, by omega, h1.1.symm, adj_of ht ut wt huw, fun c hc huc => ?_⟩
  rcases adj_split huc with hp | ⟨A, hA, uA, cA⟩
  · exact Or.inl (qq_unique (by omega) hc hv hp (partner_symm h1))
  · exact Or.inr (zz_unique (by omega) hc hw (mem_mates_of hA uA cA huc.ne') hm)

/-- **Part 1.** -/
theorem part_one {v w : V} (hv : IsShared 𝔾 v) (hw : IsShared 𝔾 w) (hvw : v ≠ w) (hn : ¬Com 𝔾 v w)
    (hc0 : ∀ c, Com 𝔾 v c → Com 𝔾 w c → False)
    (kv : kk 𝔾 v = 4) (kw : kk 𝔾 w = 4)
    (e1 : ∀ u, IsShared 𝔾 u → u ≠ w → Com 𝔾 w u → ¬Partner 𝔾 v u)
    (e2 : ∀ u, IsShared 𝔾 u → u ≠ v → Com 𝔾 v u → ¬Partner 𝔾 w u) : ∃ u, Target x v w u := by
  have ha : ¬(𝔾).Adj v w := by
    intro h
    rcases adj_split h with h | h
    · have := S.pair h; omega
    · exact hn h
  rcases S.rule_core hv hw hvw hn ha hc0 kv with ⟨u, h1, h2, h3⟩ | ⟨u, h1, h2, h3⟩
  · exact ⟨u, S.target_of hv hw kv h1 h2 h3 fun hu => e1 u hu h3 h2 h1⟩
  · exact ⟨u, (S.target_of hw hv kw h1 h2 h3 fun hu => e2 u hu h3 h2 h1).symm⟩

end Flat11

/-! ### Counting the pairs of bases -/

/-- The number of contacts at `v`. -/
theorem contacts_at (S : Flat11 x) (v : V) : conG x (bases 𝔾) (fun _ _ _ => 1) v =
    if IsShared 𝔾 v then 2 * mq x v + zz 𝔾 v else mq x v := by
  have hx := S.rays
  have hr : ((basesAt (bases 𝔾) v).card : ℝ) = if IsShared 𝔾 v then 2 else 1 := numBases_ite S.flat v
  have h1 : conG x (bases 𝔾) (fun _ _ _ => 1) v = (basesAt (bases 𝔾) v).card * mq x v +
      ∑ u ∈ mates 𝔾 v, ∑ B ∈ basesAt (bases 𝔾) v, (free x B u : ℝ) := by
    rw [conG_eq hx.ne_zero]
    simp only [mul_one, sum_adj]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := basesAt (bases 𝔾) v) (t := mates 𝔾 v)]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => mq x v), Finset.sum_const, nsmul_eq_mul]
    intro B hB
    obtain ⟨b1, b2⟩ := mem_basesAt.1 hB
    exact Finset.sum_congr rfl fun u hu => by rw [free_partner hx (mem_par.1 hu) b1 b2]
  have h2 : ∀ u ∈ mates 𝔾 v, ∑ B ∈ basesAt (bases 𝔾) v, (free x B u : ℝ) =
      if IsShared 𝔾 v ∧ IsShared 𝔾 u then 1 else 0 := by
    intro u hu
    obtain ⟨huv, A, hA, hvA, huA⟩ := mate_base hu
    have hAm : A ∈ basesAt (bases 𝔾) v := mem_basesAt.2 ⟨hA, hvA⟩
    have h3 : ∀ B ∈ (basesAt (bases 𝔾) v).erase A, (free x B u : ℝ) = if IsShared 𝔾 u then 1 else 0 := by
      intro B hB
      obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hB
      obtain ⟨b3, b4⟩ := mem_basesAt.1 b2
      have := free_mate hx hA b3 hvA b4 b1.symm huA huv
      rw [numBases_eq S.flat] at this
      split_ifs at this ⊢ with h
      · have : free x B u = 1 := by omega
        rw [this]; norm_num
      · have : free x B u = 0 := by omega
        rw [this]; norm_num
    rw [← Finset.add_sum_erase _ _ hAm, free_self huA, Finset.sum_congr rfl h3, Finset.sum_const,
      Finset.card_erase_of_mem hAm, nsmul_eq_mul, Nat.cast_zero, zero_add,
      Nat.cast_sub (Finset.card_pos.2 ⟨A, hAm⟩), hr]
    by_cases hv : IsShared 𝔾 v <;> by_cases hs : IsShared 𝔾 u <;> simp [hv, hs]; norm_num
  rw [h1, Finset.sum_congr rfl h2, hr]
  by_cases hv : IsShared 𝔾 v
  · simp only [hv, true_and, ite_true]
    congr 1
    rw [zz, Finset.card_filter]; push_cast; rfl
  · simp [hv]

/-- The pairs of bases: 55 in all; `w` with a common ray; those with a contact. -/
theorem untouched_eq (S : Flat11 x) : (untouched x (bases 𝔾) : ℝ) =
    55 - (Sh 𝔾).card - (∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v) / 2 := by
  have hx := S.rays
  have hT : Bases x (bases 𝔾) := bases_ok
  have h55 : ∑ P ∈ (bases 𝔾).powersetCard 2, (1 : ℝ) = 55 := by
    rw [Finset.sum_const, Finset.card_powersetCard, S.eleven]; norm_num [Nat.choose]
  -- pairs with a common ray
  have hsh : ∑ P ∈ (bases 𝔾).powersetCard 2, (if ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C then (0 : ℝ) else 1) =
      (Sh 𝔾).card := by
    have h1 : ((Sh 𝔾).card : ℝ) = ∑ v, ∑ P ∈ (bases 𝔾).powersetCard 2, if ∀ B ∈ P, v ∈ B then (1 : ℝ) else 0 := by
      rw [Sh, Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      have h2 : ∑ P ∈ (bases 𝔾).powersetCard 2, (if ∀ B ∈ P, v ∈ B then (1 : ℝ) else 0) =
          (((basesAt (bases 𝔾) v).powersetCard 2).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext P
        simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff, mem_basesAt]
        constructor
        · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨fun B hB => ⟨h2 hB, h4 B hB⟩, h3⟩
        · rintro ⟨h2, h3⟩; exact ⟨⟨fun B hB => (h2 hB).1, h3⟩, fun B hB => (h2 hB).2⟩
      have hn : (basesAt (bases 𝔾) v).card = if IsShared 𝔾 v then 2 else 1 := numBases_eq S.flat v
      rw [h2, Finset.card_powersetCard, hn]
      split_ifs <;> simp
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨hPT, hP2⟩ := Finset.mem_powersetCard.1 hP
    obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 hP2
    have hB := hT B (hPT (by simp))
    have hC := hT C (hPT (by simp))
    have e : ∀ v, (∀ D ∈ ({B, C} : Finset (Finset V)), v ∈ D) ↔ v ∈ B ∩ C := by intro v; simp
    simp only [e]
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hi := inter_le hx hB hC hBC
    split_ifs with h
    · have : B ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.1 (h B (by simp) C (by simp) hBC)
      rw [this]; simp
    · have : (B ∩ C).card ≠ 0 := by
        intro h0
        refine h fun D hD F hF hDF => ?_
        have hd := Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 h0)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD hF
        rcases hD with rfl | rfl <;> rcases hF with rfl | rfl
        exacts [absurd rfl hDF, hd, hd.symm, absurd rfl hDF]
      rw [show (B ∩ C).card = 1 by omega]; simp
  -- pairs with a contact
  have hco : ∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v = ∑ P ∈ (bases 𝔾).powersetCard 2,
      (if ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C then (if P ∈ pairsU x (bases 𝔾) then (0 : ℝ) else 2) else 0) := by
    rw [sum_conG, Finset.sum_filter, sum_offDiag]
    refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨hPT, hP2⟩ := Finset.mem_powersetCard.1 hP
    obtain ⟨B, C, hBC, rfl⟩ := Finset.card_eq_two.1 hP2
    have hB := hT B (hPT (by simp))
    have hC := hT C (hPT (by simp))
    rw [offDiag_pair hBC]
    have hiff : (∀ D ∈ ({B, C} : Finset (Finset V)), ∀ F ∈ ({B, C} : Finset (Finset V)), D ≠ F → Disjoint D F) ↔
        Disjoint B C := by
      constructor
      · exact fun h => h B (by simp) C (by simp) hBC
      · intro h D hD F hF hDF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD hF
        rcases hD with rfl | rfl <;> rcases hF with rfl | rfl
        exacts [absurd rfl hDF, h, h.symm, absurd rfl hDF]
    simp only [hiff, disjoint_comm (a := C)]
    by_cases hd : Disjoint B C
    · simp only [hd, ite_true]
      by_cases hc : ∃ b ∈ B, ∃ c ∈ C, ⟪x b, x c⟫_ℝ = 0
      · obtain ⟨b, hb, c, hc, h0⟩ := hc
        have : ({B, C} : Finset (Finset V)) ∉ pairsU x (bases 𝔾) := by
          intro hm
          rw [mem_pairsU] at hm
          exact (hm.2 B (by simp) C (by simp) hBC).2 b hb c hc h0
        simp only [this, ite_false]
        rw [KKG_eq hx hB hC hd hb hc h0, KKG_eq hx hC hB hd.symm hc hb (by rw [real_inner_comm]; exact h0)]
        norm_num
      · push Not at hc
        have : ({B, C} : Finset (Finset V)) ∈ pairsU x (bases 𝔾) := by
          rw [mem_pairsU]
          refine ⟨hP, fun D hD F hF hDF => ⟨hiff.2 hd D hD F hF hDF, ?_⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hD hF
          rcases hD with rfl | rfl <;> rcases hF with rfl | rfl
          · exact absurd rfl hDF
          · exact hc
          · intro b hb c hc'; rw [real_inner_comm]; exact hc c hc' b hb
          · exact absurd rfl hDF
        simp only [this, ite_true]
        rw [KKG_zero hc, KKG_zero (fun b hb c hc' => by rw [real_inner_comm]; exact hc c hc' b hb)]
        norm_num
    · simp [hd]
  have hU : (untouched x (bases 𝔾) : ℝ) = ∑ P ∈ (bases 𝔾).powersetCard 2,
      if P ∈ pairsU x (bases 𝔾) then (1 : ℝ) else 0 := by
    have h1 : untouched x (bases 𝔾) = (pairsU x (bases 𝔾)).card := rfl
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext P
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨(mem_pairsU.1 h).1, h⟩, fun h => h.2⟩
  rw [hU, hco, ← hsh, ← h55, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases h1 : P ∈ pairsU x (bases 𝔾)
  · have : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C := fun B hB C hC h => ((mem_pairsU.1 h1).2 B hB C hC h).1
    rw [ite_eq_left h1, ite_eq_left this, ite_eq_left this, ite_eq_left h1]; norm_num
  · by_cases h2 : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, ite_eq_right h1]; norm_num
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]; norm_num

end ManyMates
