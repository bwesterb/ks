import VirtualContact.Unmarked
import VirtualContact.Reduce
import ThreeForced.Three
import ThreeForced.Centres

/-!
# The costs of the rays of a system, without marks

`cost0` is `ManyMates.cost_private` (040d) for a table without marks; `contacts_at`, `untouched_eq`, `contacts_private` are those of `ThreeForced`
(055c, 055d), whose structure `Bounded` contains the inequality `k(v) + k(u) ≤ 7` for a pair, which is not used in them and not available here.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace VirtualContact

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs
open ManyMates hiding cost_centre CentreTable centreTable total_raw total_raw_of exists_marks capV capV_eq contacts_at untouched_eq total_count mid_le
  count_main cost_private
open Turns hiding mates
open TakeOver (share Position)
open SharedWinner (basesAt Shared Wins)
open EndpointCaps (Sh mem_Sh)
open WeightedWinners EndPrices Polygon Mates
open ThreeForced (load sum_qq)

variable {V : Type} [Fintype V] {x : V → E} {N : ℕ}

local notation "𝔾" => orthGraph x

/-- **The setting**: `N` bases, every ray in one or two; `k ≤ 4` at a centre and `k ≤ 5` at a private ray; no pair of centres, and no private ray
with two centres, among the right angles in no base. -/
structure Ten (x : V → E) (N : ℕ) : Prop where
  rays : BowTies.IsRays x
  flat : Flat (orthGraph x)
  card : (bases (orthGraph x)).card = N
  kk_centre : ∀ {v : V}, IsShared (orthGraph x) v → kk (orthGraph x) v ≤ 4
  kk_private : ∀ {v : V}, ¬IsShared (orthGraph x) v → kk (orthGraph x) v ≤ 5
  q_centre : ∀ {v : V}, IsShared (orthGraph x) v → qq (orthGraph x) v = 0
  q_private : ∀ {v : V}, ¬IsShared (orthGraph x) v → qq (orthGraph x) v ≤ 1

/-- **A private ray, without marks.** -/
theorem cost0 (hx : BowTies.IsRays x) (hf : Flat (orthGraph x)) (hk4 : ∀ u, IsShared (orthGraph x) u → kk (orthGraph x) u ≤ 4) {v : V}
    (hv : ¬IsShared (orthGraph x) v) {m : ℕ} (g : Fin m ≃ {u // u ∈ partners (orthGraph x) v}) {Φ : ℝ → ℝ → Prop}
    (h : Core (fun i => kd x (g i).1) Φ) {ω r : V → V → ℝ} (hω : ∀ a b, 0 < ω a b)
    (hrat : ∀ u, Partner (orthGraph x) v u → ω u v / ω v u = lratio (kd x u) false false)
    (hres : ∀ u, Partner (orthGraph x) v u → r v u = lres (kd x u) false false) :
    ∃ M, GoodM x v M ∧ ∃ L X, 10 ^ 7 * PatternRule.dir.real (BeatB (orthGraph x) (bases (orthGraph x)) x ω v) ≤ L ∧
      costS x ω r v M + ∑ u ∈ partners (orthGraph x) v, lmove m (kd x u) false false ≤
        10 ^ 7 * PatternRule.dir.real (BeatB (orthGraph x) (bases (orthGraph x)) x ω v) + X ∧ Φ L X := by
  have h0 := hx.ne_zero
  obtain ⟨t, ht, hvt⟩ := covered hf v
  have hc := mem_bases.1 ht
  obtain ⟨e, he, hev⟩ := Finset.exists_mem_ne (by rw [hc.card_eq]; norm_num) v
  obtain ⟨a, b, c, ang, A, ang0⟩ := exists_azi h0 hc hvt he hev
  have one : basesAt (bases (orthGraph x)) v = {t} := by
    have : numBases (orthGraph x) v = 1 := by rw [numBases_eq hf, ite_eq_right hv]
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 this
    have hm : t ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨ht, hvt⟩
    rw [hs, Finset.mem_singleton] at hm
    rw [hs, hm]
  have oe : ⟪x v, x e⟫_ℝ = 0 := (hc.1 hvt he hev.symm).2
  have hp : ∀ i, Partner (orthGraph x) v (g i).1 := fun i => mem_par.1 (g i).2
  have hNb : Nb x v = partners (orthGraph x) v := by
    ext u; rw [mem_Nb, blocks_iff]
    simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and, hv, false_and, and_false, or_false]
  obtain ⟨M, hM, hle⟩ := h a b c A.frame fun i => ang (g i).1
  obtain ⟨M', hM', hgain⟩ := matching_img hx hf (fun h => absurd h hv) (fun i => (g i).1)
    (Subtype.val_injective.comp g.injective) (fun i => by rw [hNb]; exact (g i).2) hM
  have sumg : ∀ f : V → ℝ, ∑ u ∈ partners (orthGraph x) v, f u = ∑ i, f (g i).1 := by
    intro f
    rw [← Finset.sum_coe_sort]
    exact (Equiv.sum_comp g fun u => f u.1).symm
  have h1 : PatternRule.dir.real (BeatB (orthGraph x) (bases (orthGraph x)) x ω v) ≤
      PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) (fun i => ang (g i).1)
        fun i => lratio (kd x (g i).1) false false) := by
    refine measureReal_mono ?_
    convert A.beat_sub h0 bases_ok hω (fun _ : Fin 1 => 0) ?_ (fun i => (g i).1) ?_ using 1
    · congr 1
      funext i
      rw [hrat _ (hp i)]
    · intro s hs hvs
      have : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [one, Finset.mem_singleton] at this
      subst this
      exact ⟨0, e, he, hev, ang0.symm⟩
    · intro u hu
      have : u ∈ partners (orthGraph x) v := by rw [← hNb, mem_Nb]; exact hu
      exact ⟨g.symm ⟨u, this⟩, by simp⟩
  -- the penalties
  have h2 : ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases (orthGraph x)) v y - r v y) ≤
      ∑ i, max 0 (18000 * pen (ang (g i).1) - lres (kd x (g i).1) false false) := by
    rw [hNb, sumg]
    refine Finset.sum_le_sum fun i _ => ?_
    have := D_le (x := x) ht hvt (fun h => (partner_iff.1 (hp i)).2 ⟨t, ht, hvt, h⟩) he hev
    rw [A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero] at this
    have := pD_le_pen this
    rw [hres _ (hp i)]
    exact max_le_max le_rfl (by linarith)
  -- the contacts
  have h3 : con x (bases (orthGraph x)) v = ∑ i, (numBases (orthGraph x) (g i).1 : ℝ) * jc (F2 (ang (g i).1)) := by
    rw [con, conG_eq h0, one, Finset.sum_singleton, sum_adj, sumg]
    rw [Finset.sum_eq_zero (s := mates (orthGraph x) v), add_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [free_partner hx (hp i) ht hvt, Fend_eq h0 hc hvt he hev (hp i).1.2,
        A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0, sub_zero]
    · intro u hu
      obtain ⟨huv, s, hs, hvs, hus⟩ := mate_base hu
      have : s ∈ basesAt (bases (orthGraph x)) v := mem_basesAt.2 ⟨hs, hvs⟩
      rw [one, Finset.mem_singleton] at this
      subst this
      rw [free_self hus]; simp
  have h4 : sh x (bases (orthGraph x)) v = 0 := by
    have : {B ∈ bases (orthGraph x) | v ∈ B} = {t} := by rw [← one]; rfl
    rw [sh, this, Finset.powersetCard_eq_empty.2 (by simp)]; simp
  have h5 : ∀ i, lmult (kd x (g i).1) = (numBases (orthGraph x) (g i).1 : ℝ) := by
    intro i; rw [numBases_ite hf]; unfold kd; split_ifs <;> rfl
  have h6 : ∑ p ∈ M', max 0 (18000 * rw' x p.1 p.2 - r v p.1 - r v p.2) =
      ∑ p ∈ M, max 0 (18000 * rew (ang (g p.1).1) (ang (g p.2).1) - lres (kd x (g p.1).1) false false
        - lres (kd x (g p.2).1) false false) := by
    rw [hgain]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [rw_eq hx A (hp _).1.2 (hp _).1.2, hres _ (hp _), hres _ (hp _)]
  have h7 : ∑ u ∈ partners (orthGraph x) v, dv x v u =
      -∑ i, (if kd x (g i).1 = .high then 2625 * F2 (ang (g i).1) else 0) := by
    rw [sumg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : sm x v (g i).1 = F2 (ang (g i).1) := by
      rw [sm, one, Finset.sum_singleton, Fend_eq h0 hc hvt he hev (hp i).1.2, A.cosTwoSq_eq h0 (hp i).1.2 oe, ang0,
        sub_zero]
    rw [dv, ite_eq_right hv, e1]
    unfold kd
    by_cases hs : IsShared (orthGraph x) (g i).1
    · have := hk4 _ hs
      by_cases hk : kk (orthGraph x) (g i).1 ≤ 3
      · have : kk (orthGraph x) (g i).1 ≠ 4 := by omega
        simp [hs, hk, this]
      · have : kk (orthGraph x) (g i).1 = 4 := by omega
        simp [hs, this]
    · simp [hs]
  refine ⟨M', hM', _, _, ?_, ?_, hle⟩
  · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  unfold costS cost rest
  simp only [h5]
  rw [h7]
  rw [h6, h3, h4, sumg fun u => lmove m (kd x u) false false]
  linarith [h2]

/-! ### Counting the pairs of bases -/

/-- The number of contacts at `v`. -/
theorem contacts_at (S : Ten x N) (v : V) : conG x (bases 𝔾) (fun _ _ _ => 1) v =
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

/-- The pairs of bases: `N.choose 2` in all; `w` with a common ray; those with a contact. -/
theorem untouched_eq (S : Ten x N) : (untouched x (bases 𝔾) : ℝ) =
    (N.choose 2 : ℝ) - (Sh 𝔾).card - (∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v) / 2 := by
  have hx := S.rays
  have hT : Bases x (bases 𝔾) := bases_ok
  have h55 : ∑ P ∈ (bases 𝔾).powersetCard 2, (1 : ℝ) = N.choose 2 := by
    rw [Finset.sum_const, Finset.card_powersetCard, S.card]; simp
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

/-- **The contact identity** (055c, section 5): `∑ m` over the private rays, from the pairs of bases.  `N (N - 1) = 90` for ten bases. -/
theorem contacts_private (S : Ten x N) : ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) =
    2 * (N.choose 2 : ℝ) - 2 * (Sh 𝔾).card - ∑ v ∈ Sh 𝔾, (load x v : ℝ) - 2 * (untouched x (bases 𝔾) : ℝ) := by
  have hQ := sum_qq (x := x)
  have hmq : ∀ v, mq x v = mm 𝔾 v + qq 𝔾 v := mq_eq S.flat
  have hU := untouched_eq S
  have hcon : ∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v =
      2 * ∑ v ∈ Sh 𝔾, mq x v + ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) + ∑ v with ¬IsShared 𝔾 v, mq x v := by
    rw [split_sh (x := x), Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun v hv => by rw [contacts_at S, ite_eq_left (mem_Sh.1 hv)]
    · exact Finset.sum_congr rfl fun v hv => by rw [contacts_at S, ite_eq_right (Finset.mem_filter.1 hv).2]
  have m1 : ∑ v ∈ Sh 𝔾, mq x v = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) + ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hmq v
  have m2 : ∑ v with ¬IsShared 𝔾 v, mq x v =
      ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) + ∑ v with ¬IsShared 𝔾 v, (qq 𝔾 v : ℝ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hmq v
  have hl : ∑ v ∈ Sh 𝔾, (load x v : ℝ) = ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) + 3 * ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) + ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by unfold load; push_cast; ring
  rw [split_sh (x := x)] at hQ
  rw [hcon, m1, m2] at hU
  rw [hl]
  linarith

end VirtualContact
