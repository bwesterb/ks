import HigherCounts.Costs

/-!
# The averaging inequality at twelve bases: every ray in one base or in two

`contacts_at`, `untouched_eq` are those of `ManyMates.Flat` with twelve bases (66 pairs of bases).  `averaged` is the inequality of 066c, section 2, with
free choices: `sat` (the shared rays with ordinary strengths and the additional correction) and `σ v u`, the strength of the shared ray `v` in its comparison
with the shared ray `u`.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace HigherCounts

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq capP_le total_count gain gainN gainN_le
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs total_raw exists_marks kd kd_priv kd_ne kd_eq_priv
open ManyMates hiding dv dv_mixed dv_pair sum_dv_le contacts_at untouched_eq Flat11 costS cost_private cost_centre rat
open Turns hiding mates
open SharedWinner (basesAt Shared)
open WeightedWinners EndPrices
open EndpointCaps (numWith Sh mem_Sh)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem Flat12.rays (S : Flat12 x) : BowTies.IsRays x := ⟨S.ks.ne_zero, S.ks.not_parallel⟩
theorem Flat12.sq (S : Flat12 x) : NoSquare 𝔾 := noSq S.rays

/-! ### Counting the pairs of bases -/

/-- The number of contacts at `v`. -/
theorem contacts_at (S : Flat12 x) (v : V) : conG x (bases 𝔾) (fun _ _ _ => 1) v =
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

/-- The pairs of bases: 66 in all; `w` with a common ray; those with a contact. -/
theorem untouched_eq (S : Flat12 x) : (untouched x (bases 𝔾) : ℝ) =
    66 - (Sh 𝔾).card - (∑ v, conG x (bases 𝔾) (fun _ _ _ => 1) v) / 2 := by
  have hx := S.rays
  have hT : Bases x (bases 𝔾) := bases_ok
  have h66 : ∑ P ∈ (bases 𝔾).powersetCard 2, (1 : ℝ) = 66 := by
    rw [Finset.sum_const, Finset.card_powersetCard, S.twelve]; norm_num [Nat.choose]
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
  rw [hU, hco, ← hsh, ← h66, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases h1 : P ∈ pairsU x (bases 𝔾)
  · have : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C := fun B hB C hC h => ((mem_pairsU.1 h1).2 B hB C hC h).1
    rw [ite_eq_left h1, ite_eq_left this, ite_eq_left this, ite_eq_left h1]; norm_num
  · by_cases h2 : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2, ite_eq_right h1]; norm_num
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]; norm_num


/-! ### The averaging -/

/-- The strengths. -/
noncomputable def str (x : V → E) (sat : V → Prop) (σ : V → V → ℝ) (v u : V) : ℝ :=
  if IsShared (orthGraph x) v then (if IsShared (orthGraph x) u then σ v u else if sat v then 1 else 21 / 20) else 1

omit [Fintype V] in
theorem str_pos [Fintype V] {sat : V → Prop} {σ : V → V → ℝ} (h : ∀ a b, 0 < σ a b) (v u : V) : 0 < str x sat σ v u := by
  unfold str; split_ifs <;> first | exact h _ _ | norm_num

/-- What a shared ray receives from each private extra neighbour. -/
noncomputable def gets (sat : V → Prop) (v : V) : ℝ := if sat v then -3100 else 43400

/-- **066c, section 2**, with free choices. -/
theorem averaged (S : Flat12 x) {sat : V → Prop} {σ : V → V → ℝ} (hσ : ∀ a b, 0 < σ a b)
    (hmate : ∀ v u, IsShared 𝔾 v → IsShared 𝔾 u → ¬Partner 𝔾 v u → σ u v / σ v u = 1)
    {cS cp : V → ℝ} (hz : ∀ v, IsShared 𝔾 v → zz 𝔾 v ≤ 3)
    (hS : ∀ v, IsShared 𝔾 v → ∀ a b : ℕ, b ≤ 1 → b ≤ a → a ≤ 2 → a + b = zz 𝔾 v → (a = 2 ↔ Tri x v) →
      ∃ g : Fin (mm 𝔾 v) ≃ {u // u ∈ partners 𝔾 v},
      CentrePrice a b (fun i => decide (IsShared 𝔾 (g i).1)) (decide (sat v))
        (fun i => if IsShared 𝔾 (g i).1 then σ (g i).1 v / σ v (g i).1 else if sat v then 1 else 20 / 21) (cS v))
    (hP : ∀ v, ¬IsShared 𝔾 v → ∃ g : Fin (mm 𝔾 v) ≃ {u // u ∈ partners 𝔾 v}, PrivatePrice (fun i => kd x sat (g i).1) (cp v)) :
    10 ^ 7 ≤ ∑ v ∈ Sh 𝔾, (cS v + ((mm 𝔾 v : ℝ) - qq 𝔾 v) * gets sat v) + ∑ v with ¬IsShared 𝔾 v, cp v
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 94500 := by
  have key : ∀ v, ∃ M, GoodM x v M ∧ costS x sat (str x sat σ) (fun _ _ => 0) v M ≤
      if IsShared 𝔾 v then cS v else cp v - ∑ u ∈ partners 𝔾 v, mv (kd x sat u) := by
    intro v
    split_ifs with hv
    · obtain ⟨g0⟩ := listing (x := x) v
      obtain ⟨a, b, hb1, hba, ha2, hab, htri, -⟩ := cost_centre (sat := sat) S.rays S.flat hv (hz v hv) g0
      obtain ⟨a, b, hb1, hba, ha2, hab, htri, hcost⟩ : ∃ a b : ℕ, b ≤ 1 ∧ b ≤ a ∧ a ≤ 2 ∧ a + b = zz 𝔾 v ∧ (a = 2 ↔ Tri x v) ∧ True :=
        ⟨a, b, hb1, hba, ha2, hab, htri, trivial⟩
      obtain ⟨g, h⟩ := hS v hv a b hb1 hba ha2 hab htri
      obtain ⟨a', b', hb1', hba', ha2', hab', htri', hcost⟩ := cost_centre (sat := sat) S.rays S.flat hv (hz v hv) g
      obtain rfl : a' = a := by
        by_cases h2 : a = 2
        · rw [h2]; exact htri'.2 (htri.1 h2)
        · have : a' ≠ 2 := fun h' => h2 (htri.2 (htri'.1 h'))
          omega
      obtain rfl : b' = b := by omega
      refine hcost h (str_pos hσ) (fun u hp hu => ?_) (fun i => ?_) fun u => rfl
      · simp only [str, hu, hv, ite_true]; exact hmate v u hv hu hp
      · by_cases hu : IsShared 𝔾 (g i).1
        · simp [str, hu, hv]
        · by_cases hk : sat v <;> simp [str, hu, hv, hk]
    · obtain ⟨g, h⟩ := hP v hv
      obtain ⟨M, h1, h2⟩ := cost_plain S.rays S.flat hv g h (ω := str x sat σ) (r := fun _ _ => 0) (str_pos hσ) (fun u hu => by
        by_cases hs : IsShared 𝔾 u
        · by_cases hk : sat u <;> simp [str, hs, hv, kd, hk, lratio]
        · rw [kd_priv hs]; simp [str, hs, hv, lratio]) fun _ => rfl
      exact ⟨M, h1, by linarith⟩
  choose M hM hle using key
  have h1 := shares_ge_one_b (G := 𝔾) (T := bases 𝔾) (str_pos (x := x) (sat := sat) hσ)
    ⟨S.ks.ne_zero, fun _ _ h => h.2⟩ S.ks.uncol fun t ht => mem_bases.1 ht
  have h2 := reserve_scaled_L (K := 18000) (by norm_num) bound_042c (by norm_num)
    (harmonic_corr S.rays bases_ok) S.rays bases_ok (Nb x) (fun v y => by
    rw [mem_Nb, mem_Nb]; exact ⟨Blocks.symm, Blocks.symm⟩) (fun _ _ => 0)
    (fun v y => rfl) M (fun v => (hM v).1) (fun v => (hM v).2)
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
  rw [S.twelve] at h2
  have h2' := sum_dv_le sat S.rays S.flat
  have e : ∑ v, costS x sat (str x sat σ) (fun _ _ => 0) v (M v) =
      10 ^ 7 * ∑ v, PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x (str x sat σ) v)
      - ∑ v, (∑ p ∈ M v, max 0 (18000 * rw' x p.1 p.2 - 0 - 0)
        - ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases 𝔾) v y - 0)
        - 18000 * (1 / 6) * (con x (bases 𝔾) v + sh x (bases 𝔾) v - corr x (bases 𝔾) v))
      + (3000 * ∑ v, corr x (bases 𝔾) v - ∑ v, ∑ u ∈ partners 𝔾 v, dv x sat v u) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold costS cost; ring
  rw [e, split_sh (x := x) fun v => if IsShared 𝔾 v then _ else _] at h3
  -- the moves
  have h4 : ∑ v with ¬IsShared 𝔾 v, (if IsShared 𝔾 v then cS v else cp v - ∑ u ∈ partners 𝔾 v, mv (kd x sat u)) =
      ∑ v with ¬IsShared 𝔾 v, cp v + ∑ v ∈ Sh 𝔾, ((mm 𝔾 v : ℝ) - qq 𝔾 v) * gets sat v := by
    have a : ∀ v ∈ Finset.univ.filter (fun v => ¬IsShared 𝔾 v), (if IsShared 𝔾 v then cS v else cp v - ∑ u ∈ partners 𝔾 v, mv (kd x sat u)) =
        cp v + ∑ u ∈ Sh 𝔾, if Partner 𝔾 v u then gets sat u else 0 := by
      intro v hv
      rw [ite_eq_right (Finset.mem_filter.1 hv).2, sub_eq_add_neg, ← Finset.sum_neg_distrib, partners, Finset.sum_filter, Sh, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hs : IsShared 𝔾 u
      · by_cases hk : sat u <;> simp [kd, hs, hk, mv, gets]
      · simp [kd, hs, mv]
    rw [Finset.sum_congr rfl a, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
    congr 1
    have c : (mm 𝔾 u : ℝ) = qq 𝔾 u + ((Finset.univ.filter fun v => ¬IsShared 𝔾 v ∧ Partner 𝔾 v u).card : ℝ) := by
      have := Finset.card_filter_add_card_filter_not (s := partners 𝔾 u) (IsShared 𝔾)
      have e2 : (partners 𝔾 u).filter (fun v => ¬IsShared 𝔾 v) = Finset.univ.filter fun v => ¬IsShared 𝔾 v ∧ Partner 𝔾 v u := by
        ext v; simp only [Finset.mem_filter, mem_par, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h.2, partner_symm h.1⟩, fun h => ⟨partner_symm h.2, h.1⟩⟩
      rw [e2] at this
      unfold mm qq; exact_mod_cast this.symm
    rw [c]; ring
  have h6 : ∑ v ∈ Sh 𝔾, (if IsShared 𝔾 v then cS v else cp v - ∑ u ∈ partners 𝔾 v, mv (kd x sat u)) = ∑ v ∈ Sh 𝔾, cS v :=
    Finset.sum_congr rfl fun v hv => by rw [ite_eq_left (mem_Sh.1 hv)]
  rw [h6, h4] at h3
  rw [Finset.sum_add_distrib]
  push_cast at h2
  linarith

end HigherCounts
