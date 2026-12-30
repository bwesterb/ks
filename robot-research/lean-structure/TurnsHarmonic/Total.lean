import TurnsHarmonic.Costs
import EndpointCaps.Centres
import Bridge.Rules

/-!
# The sum of all costs: the inequality (3) with the tables, in the numbers `z, m, q` of the rays
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace TurnsHarmonic

open Turns hiding mates
open SharedWinner (basesAt Shared)
open WeightedWinners EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E} {s : ℕ}

local notation "𝔾" => orthGraph x

namespace Eleven
variable (S : Eleven x s)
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

omit S in
theorem qq_pos {v u : V} (h : Partner 𝔾 v u) (hu : IsShared 𝔾 u) : 0 < qq 𝔾 v :=
  Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨mem_par.2 h, hu⟩⟩

omit S in
theorem qq_lt {v u : V} (h : Partner 𝔾 v u) (hu : ¬IsShared 𝔾 u) : qq 𝔾 v < mm 𝔾 v :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨u, mem_par.2 h, hu⟩)

end Eleven

/-! ### The tables, applied -/

theorem cntP_eq {v : V} {m : ℕ} (g : Fin m ≃ {u // u ∈ partners 𝔾 v}) :
    cntP (fun i => if IsShared 𝔾 (g i).1 then some (fc x (g i).1) else none) = qq 𝔾 v := by
  unfold cntP qq
  refine Finset.card_bij (fun i _ => (g i).1) ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_filter.2 ⟨(g i).2, ?_⟩
    by_contra hn
    simp [hn] at hi
  · intro i _ j _ h; exact g.injective (Subtype.ext h)
  · intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact ⟨g.symm ⟨u, h1⟩, by simp [h2], by simp⟩

theorem cnt_eq {v : V} {m : ℕ} (g : Fin m ≃ {u // u ∈ partners 𝔾 v}) :
    cnt (fun i => decide (IsShared 𝔾 (g i).1)) = qq 𝔾 v := by
  unfold cnt qq
  refine Finset.card_bij (fun i _ => (g i).1) ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_filter.2 ⟨(g i).2, by simpa using hi⟩
  · intro i _ j _ h; exact g.injective (Subtype.ext h)
  · intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact ⟨g.symm ⟨u, h1⟩, by simp [h2], by simp⟩

theorem fac_facts : ∀ z m q : ℕ, z ≤ 1 → q < m → z + m + q ≤ 3 →
    fac z m q ≠ 0 ∧ (z + m + q ≤ 2 → fac z m q ≠ 2) := by
  intro z m q hz hq h
  have : m ≤ 3 := by omega
  have : q ≤ 3 := by omega
  interval_cases z <;> interval_cases m <;> interval_cases q <;> first | omega | (unfold fac; decide)

/-- The blockers of a private ray are of the kinds in the table. -/
theorem kinds_ok (S : Eleven x s) {v : V} (hv : ¬IsShared 𝔾 v) (g : Fin (mm 𝔾 v) ≃ {u // u ∈ partners 𝔾 v}) :
    Kinds fun i => if IsShared 𝔾 (g i).1 then some (fc x (g i).1) else none := by
  have hk := S.kk_private hv
  have hq := qq_le (G := 𝔾) v
  have hp : ∀ i, Partner 𝔾 v (g i).1 := fun i => mem_par.1 (g i).2
  -- a centre among the blockers
  have key : ∀ i, IsShared 𝔾 (g i).1 → 0 < qq 𝔾 v ∧ (4 ≤ kk 𝔾 v → fc x (g i).1 ≠ 0) ∧
      (5 ≤ kk 𝔾 v → fc x (g i).1 ≠ 2) := by
    intro i hs
    have h1 := S.pair (hp i)
    have h2 := Eleven.qq_lt (partner_symm (hp i)) hv
    have h3 := S.mate _ hs
    refine ⟨Eleven.qq_pos (hp i) hs, fun h => ?_, fun h => ?_⟩
    · exact (fac_facts _ _ _ h3 h2 (by unfold kk at h1; unfold kk at h; omega)).1
    · exact (fac_facts _ _ _ h3 h2 (by unfold kk at h1; unfold kk at h; omega)).2
        (by unfold kk at h1; unfold kk at h; omega)
  unfold kk at hk key
  refine ⟨by omega, fun h i => ?_, fun h => ⟨?_, fun h2 i => ?_⟩, fun h => ⟨?_, fun i => ?_⟩, fun h i => ?_⟩
  · dsimp only
    split_ifs with hs
    · obtain ⟨h1, h2, -⟩ := key i hs
      intro e; exact h2 (by omega) (Option.some.inj e)
    · simp
  · rw [cntP_eq]; omega
  · rw [cntP_eq] at h2
    dsimp only
    split_ifs with hs
    · obtain ⟨h1, -, h3⟩ := key i hs
      intro e; exact h3 (by omega) (Option.some.inj e)
    · simp
  · rw [cntP_eq]; omega
  · dsimp only
    split_ifs with hs
    · obtain ⟨h1, -, h3⟩ := key i hs
      intro e; exact h3 (by omega) (Option.some.inj e)
    · simp
  · dsimp only
    split_ifs with hs
    · obtain ⟨h1, -⟩ := key i hs
      omega
    · rfl

theorem listing (v : V) : Nonempty (Fin (mm 𝔾 v) ≃ {u // u ∈ partners 𝔾 v}) :=
  ⟨(Finset.equivFin _).symm⟩

variable (x) in
/-- The bound for the cost of any ray. -/
noncomputable def bound (v : V) : ℝ :=
  if IsShared 𝔾 v then capC (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v)
  else capP (mm 𝔾 v) + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then sur (fc x u) else 0)
    + 1200 * jc 0 * ∑ u ∈ partners 𝔾 v, (numBases 𝔾 u : ℝ)

theorem cost_le (S : Eleven x s) (H : LocalEstimates) (v : V) : ∃ M, GoodM x v M ∧ cost x v M ≤ bound x v := by
  obtain ⟨g⟩ := listing (x := x) v
  unfold bound
  split_ifs with hv
  · have h := H.centre (zz 𝔾 v) (mm 𝔾 v) (fun i => decide (IsShared 𝔾 (g i).1)) (S.mate v hv)
      (by rw [cnt_eq]; exact S.kk_centre hv)
    rw [cnt_eq] at h
    exact cost_centre S.rays S.flat hv (S.mate v hv) g h
  · have h := H.priv (mm 𝔾 v) _ (kinds_ok S hv g)
    obtain ⟨M, h1, h2⟩ := cost_private S.rays S.flat hv g h
    refine ⟨M, h1, h2.trans (le_of_eq ?_)⟩
    congr 2
    rw [← Finset.sum_coe_sort (partners 𝔾 v) (fun u => if IsShared 𝔾 u then sur (fc x u) else 0), ← Equiv.sum_comp g]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl

/-- **(3) with the tables.** -/
theorem total_raw (S : Eleven x s) (H : LocalEstimates) :
    10 ^ 7 ≤ ∑ v, bound x v + 7500 * (untouched x (bases 𝔾) : ℝ) + 34650 := by
  choose M hM hle using cost_le S H
  have h1 := shares_ge_one_b (G := 𝔾) (T := bases 𝔾) (om_pos (x := x))
    ⟨S.ks.ne_zero, fun _ _ h => h.2⟩ S.ks.uncol fun t ht => mem_bases.1 ht
  have h2 := inequality_two S.rays bases_ok (Nb x) (fun v y => by
    rw [mem_Nb, mem_Nb]; exact ⟨Blocks.symm, Blocks.symm⟩) M (fun v => (hM v).1) (fun v => (hM v).2)
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
  rw [S.eleven] at h2
  have e : ∑ v, cost x v (M v) = 10 ^ 7 * ∑ v, PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x (om x) v)
      - 30000 * ∑ v, (∑ p ∈ M v, max 0 (1 / 3 - 2 * cosSq x p.1 p.2) - 209 / 400 * ∑ y ∈ Nb x v, D x (bases 𝔾) v y
        - (con x (bases 𝔾) v + sh x (bases 𝔾) v) / 25) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold cost; ring
  rw [e] at h3
  push_cast at h2
  linarith

/-! ### Counting the pairs of bases -/

variable (x) in
/-- The number of extra neighbours, with centres counted twice. -/
noncomputable def mq (v : V) : ℝ := ∑ u ∈ partners 𝔾 v, (numBases 𝔾 u : ℝ)

theorem mq_eq (hf : Flat 𝔾) (v : V) : mq x v = mm 𝔾 v + qq 𝔾 v := by
  unfold mq mm qq
  rw [Finset.sum_congr rfl fun u _ => numBases_ite hf u, Finset.card_filter, Nat.cast_sum, Finset.card_eq_sum_ones,
    Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> norm_num

/-- The number of contacts at `v`. -/
theorem contacts_at (S : Eleven x s) (v : V) : conG x (bases 𝔾) (fun _ _ _ => 1) v =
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
theorem untouched_eq (S : Eleven x s) : (untouched x (bases 𝔾) : ℝ) =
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

end TurnsHarmonic
