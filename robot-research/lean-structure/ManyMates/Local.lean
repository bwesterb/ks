import ManyMates.Statement
import MarkedComparisons.Local

/-!
# The rows of the tables with at most one angle, and the rows taken from 042c

* `centre_none`: the centres without extra neighbours, with one to three centre mates;
* `private_one'`: private rays with one extra neighbour;
* `centre_of_marked`: a bound of 042c for `C` is one for `C*`.
-/

open MeasureTheory
open scoped InnerProductSpace
open Polygon (Frame)

namespace ManyMates

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates
open MarkedComparisons hiding CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds private_one localBounds RestBounds
open WeightedWinners hiding One
open Mates (at')

theorem ded_nonneg (sat c : Bool) (X₁ X₂ : ℝ) : 0 ≤ ded sat c X₁ X₂ := by
  have h := sq_nonneg (X₁ - X₂)
  unfold ded
  refine add_nonneg (mul_nonneg (by split_ifs <;> norm_num) h) ?_
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-! ### The rows of 042c -/

/-- The blockers of 042c among those here. -/
def inj0 (a m : ℕ) : Fin a ⊕ Fin m → Blk a 0 m := Sum.map Sum.inl id

/-- A bound of 042c for the cost `C` of a centre with at most one centre mate is a bound for `C*`. -/
theorem centre_of_marked {a m : ℕ} (ha : a ≤ 1) {s : Fin m → Bool} {r cap : ℝ}
    (h : MarkedComparisons.CentreBound a s r cap) : CentreBound a 0 s r cap := by
  intro u v w hf α θ
  obtain ⟨M, hM, hle⟩ := h u v w hf α θ
  have hinj : Function.Injective (inj0 a m) := Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have hazi : ∀ k, azi a 0 α θ (inj0 a m k) = TurnsHarmonic.azi a θ k := by
    rintro (i | i)
    · have : (i : ℕ) = 0 := by omega
      simp [inj0, azi, TurnsHarmonic.azi, this]
    · rfl
  have hrat : ∀ k, rat a 0 s r (inj0 a m k) = TurnsHarmonic.rat a s r k := by rintro (i | i) <;> rfl
  refine ⟨M.map ⟨Prod.map (inj0 a m) (inj0 a m), hinj.prodMap hinj⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    exact hinj.ne (hM.1 q hq)
  · intro p hp p' hp' hne
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.1 hp'
    obtain ⟨h1, h2, h3, h4⟩ := hM.2 q hq q' hq' fun e => hne (by rw [e])
    exact ⟨hinj.ne h1, hinj.ne h2, hinj.ne h3, hinj.ne h4⟩
  · intro p hp
    obtain ⟨⟨k, k'⟩, hq, rfl⟩ := Finset.mem_map.1 hp
    have hne := hM.1 _ hq
    constructor
    · intro i j he
      rcases k with k | k <;> rcases k' with k' | k' <;> simp [inj0] at he
      exact hne (congrArg Sum.inl (Fin.ext (by omega)))
    · intro i j he
      exact i.elim0
  · have h1 : PatternRule.dir.real (WLoss u v w ![0, α] (azi a 0 α θ) (rat a 0 s r)) ≤
        PatternRule.dir.real (WLoss u v w ![0, α] (TurnsHarmonic.azi a θ) (TurnsHarmonic.rat a s r)) := by
      refine measureReal_mono ?_
      rintro p ⟨h1, k, h2⟩
      refine ⟨h1, ?_⟩
      obtain ⟨k', rfl⟩ : ∃ k', inj0 a m k' = k := by
        rcases k with (i | i) | i
        exacts [⟨.inl i, rfl⟩, i.elim0, ⟨.inr i, rfl⟩]
      rw [hazi, hrat] at h2
      exact ⟨k', h2⟩
    have h2 : 0 ≤ ∑ i, ded (decide (a + 0 + m + cnt s = 4)) (s i) (F2 (θ i)) (F2 (θ i - α)) :=
      Finset.sum_nonneg fun i _ => ded_nonneg _ _ _ _
    generalize ∑ i : Fin m, ded (decide (a + 0 + m + cnt s = 4)) (s i) (F2 (θ i)) (F2 (θ i - α)) = D at h2 ⊢
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Prod.map_fst, Prod.map_snd, hazi]
    push_cast
    simp only [add_zero]
    linarith

/-! ### Centres without extra neighbours -/

/-- With only centre mates as blockers each of them costs at most `S - 3609` on its own. -/
theorem centre_none {a b : ℕ} (ha0 : 1 ≤ a) (ha : a ≤ 2) (hba : b ≤ a) (s : Fin 0 → Bool) (r : ℝ) {S : ℝ} (ok : SingleOK 1 S 58800) (_ : S ≤ 156000) :
    CentreBound a b s r (2625 + (a + b) * (S - 3609)) := by
  intro u v w h α θ
  refine ⟨∅, pairing_empty, by simp [Apart], ?_⟩
  have F0 := F2_nonneg α
  have F1 := F2_le_one α
  have hp := pen_le α
  have hj := jc_le F0 F1
  have e1 : ∀ i : ℕ, F2 (i * (Real.pi / 2) - α) = F2 α := fun i => by
    rw [F2, F2, show 2 * ((i : ℝ) * (Real.pi / 2) - α) = -(2 * α) + i * Real.pi by ring, Real.cos_add_nat_mul_pi,
      Real.cos_neg, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
    norm_num
  have e2 : ∀ i : ℕ, F2 (α + i * (Real.pi / 2) - 0) = F2 α := fun i => by
    rw [F2, F2, show 2 * (α + (i : ℝ) * (Real.pi / 2) - 0) = 2 * α + i * Real.pi by ring, Real.cos_add_nat_mul_pi,
      mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
    norm_num
  let A : Fin a ⊕ Fin b → Set TriangleRules.E := Sum.elim
    (fun i => WeightedWinners.One u (at' v w α) (at' v w (α + Real.pi / 2)) (at' v w ((i : ℕ) * (Real.pi / 2))) 1)
    (fun i => WeightedWinners.One u (at' v w 0) (at' v w (0 + Real.pi / 2)) (at' v w (α + (i : ℕ) * (Real.pi / 2))) 1)
  have hA : ∀ k, 10 ^ 7 * PatternRule.dir.real (A k) ≤ S - 58800 * F2 α := by
    rintro (i | i)
    · have : PatternRule.dir.real (A (.inl i)) ≤ _ := one_loss h ok α ((i : ℕ) * (Real.pi / 2)); rw [e1] at this; linarith
    · have : PatternRule.dir.real (A (.inr i)) ≤ _ := one_loss h ok 0 (α + (i : ℕ) * (Real.pi / 2)); rw [e2] at this; linarith
  have hsub : WLoss u v w ![0, α] (azi a b α θ) (rat a b s r) ⊆ ⋃ k, A k := by
    rintro p ⟨⟨i, h3, h4⟩, k, h5⟩
    have triv : ∀ {y : TriangleRules.E}, ⟪p, y⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2 → ¬⟪p, u⟫_ℝ ^ 2 < 1 ^ 2 * ⟪p, y⟫_ℝ ^ 2 := fun h h' => by
      rw [one_pow, one_mul] at h'; exact absurd h (not_lt.2 h'.le)
    rcases k with (k | k) | k
    · have h6 : ⟪p, u⟫_ℝ ^ 2 < 1 ^ 2 * ⟪p, at' v w ((k : ℕ) * (Real.pi / 2))⟫_ℝ ^ 2 := h5
      fin_cases i
      · obtain h0 | h0 : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by omega
        · rw [h0] at h6; exact absurd h6 (triv (by simpa using h3))
        · rw [h0] at h6; exact absurd h6 (triv (by simpa using h4))
      · exact Set.mem_iUnion.2 ⟨.inl k, h3, h4, h6⟩
    · have h6 : ⟪p, u⟫_ℝ ^ 2 < 1 ^ 2 * ⟪p, at' v w (α + (k : ℕ) * (Real.pi / 2))⟫_ℝ ^ 2 := h5
      fin_cases i
      · exact Set.mem_iUnion.2 ⟨.inr k, h3, h4, h6⟩
      · obtain h0 | h0 : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by omega
        · rw [h0] at h6; exact absurd h6 (triv (by simpa using h3))
        · rw [h0] at h6; exact absurd h6 (triv (by simpa using h4))
    · exact k.elim0
  have h1 : 10 ^ 7 * PatternRule.dir.real (WLoss u v w ![0, α] (azi a b α θ) (rat a b s r)) ≤
      ((a : ℝ) + b) * (S - 58800 * F2 α) := by
    have h2 := (measureReal_mono (μ := PatternRule.dir) hsub).trans (measureReal_iUnion_fintype_le A)
    have h3 := Finset.sum_le_card_nsmul Finset.univ (fun k => 10 ^ 7 * PatternRule.dir.real (A k)) _ fun k _ => hA k
    rw [← Finset.mul_sum] at h3
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  have n0 : (1 : ℝ) ≤ (a : ℝ) + b := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha0
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    linarith
  have h2 : ((a : ℝ) + b) * (S - 58800 * F2 α + 18000 * pen α + 3000 * jc (F2 α)) ≤
      ((a : ℝ) + b) * (S - 3609 - 13125 * F2 α) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : 1 * (13125 * F2 α) ≤ ((a : ℝ) + b) * (13125 * F2 α) := mul_le_mul_of_nonneg_right n0 (by linarith)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_zero, sub_zero, js]
  linarith

/-! ### The private rays with at most one extra neighbour -/

theorem private_one' (k : Fin 1 → Nbr) : PrivateBound k 152100 := by
  intro a b c h θ
  refine ⟨fun _ => false, by simp, fun R hR => ⟨∅, pairing_empty, ?_⟩⟩
  have F0 := F2_nonneg (θ 0)
  have F1 := F2_le_one (θ 0)
  have hp := pen_le (θ 0)
  have hp0 : 0 ≤ pen (θ 0) := pn_nonneg _
  have hj := jc_le F0 F1
  have key : ∀ {r S : ℝ}, SingleOK r S 58800 → lratio (k 0) false (R 0) = r →
      10 ^ 7 * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) false (R i)) ≤
        S - 58800 * F2 (θ 0) := by
    intro r S ok hr
    have h1 := one_loss h ok 0 (θ 0)
    rw [sub_zero] at h1
    have h2 : PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) false (R i)) ≤
        PatternRule.dir.real (WeightedWinners.One a (at' b c 0) (at' b c (0 + Real.pi / 2)) (at' b c (θ 0)) r) := by
      refine measureReal_mono ?_
      rintro p ⟨⟨_, h3, h4⟩, i, h5⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have h5 : ⟪p, a⟫_ℝ ^ 2 < lratio (k 0) false (R 0) ^ 2 * ⟪p, at' b c (θ 0)⟫_ℝ ^ 2 := h5
      rw [hr] at h5
      exact ⟨h3, h4, h5⟩
    linarith
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_empty, sub_zero]
  rcases hk : k 0 with _ | _ | _
  · rcases hr : R 0
    · have := key single_one (by rw [hk, hr]; rfl)
      simp only [lres, lmult, lmove, sub_zero]
      rw [max_eq_right (by positivity)]; simp; linarith
    · have := key single_low (by rw [hk, hr]; rfl)
      simp only [lres, lmult, lmove, sub_zero]
      rw [max_eq_right (by positivity)]; simp; linarith
  · have := key single_mark (by rw [hk]; rfl)
    simp only [lres, lmult, lmove, sub_zero]
    rw [max_eq_right (by positivity)]; simp; linarith
  · have := key single_one (by rw [hk]; rfl)
    simp only [lres, lmult, lmove, sub_zero]
    rw [max_eq_right (by positivity)]; norm_num; linarith

/-! ### What remains -/

/-- **The rest of the local bounds**: centres with at least one extra neighbour, private rays with at least two. -/
structure RestBounds : Prop where
  centre : ∀ (a b m : ℕ) (s : Fin m → Bool), 1 ≤ m → b ≤ 1 → b ≤ a → a ≤ 2 → a + b + m + cnt s ≤ 4 →
    CentreBound a b s (cratio (a + b + m + cnt s)) (capC a b m (cnt s))
  priv : ∀ (m : ℕ) (k : Fin m → Nbr), 2 ≤ m → m + cnum k ≤ 5 → (∀ i, k i = .high → m + cnum k ≤ 3) →
    PrivateBound k (MarkedComparisons.capP m (cnum k))

theorem CentreBound.mono {a b m : ℕ} {s : Fin m → Bool} {r c c' : ℝ} (h : CentreBound a b s r c) (hc : c ≤ c') :
    CentreBound a b s r c' := fun u v w hf α θ => by
  obtain ⟨M, h1, h2, h3⟩ := h u v w hf α θ
  exact ⟨M, h1, h2, h3.trans hc⟩

theorem localBounds (H : RestBounds) : LocalBounds where
  centre := by
    intro a b m s hb hba ha h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hc : cnt s = 0 := by simp [cnt]
      rw [hc]
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · obtain rfl : b = 0 := by omega
        exact centre_of_marked (by norm_num) (centre_zero s _)
      have key := fun r => centre_none ha0 ha hba s r single_one (by norm_num)
      interval_cases a <;> interval_cases b <;> first | omega | exact (key _).mono (by norm_num [capC, MarkedComparisons.capC])
    · exact H.centre a b m s hm hb hba ha h
  priv := by
    intro m k h h'
    match m, k, h, h' with
    | 0, k, _, _ =>
      intro a b c hf θ
      refine ⟨fun _ => false, by simp, fun R _ => ⟨∅, pairing_empty, ?_⟩⟩
      rw [wloss_empty]; simp [MarkedComparisons.capP]
    | 1, k, _, _ => exact private_one' k
    | m + 2, k, h, h' => exact H.priv _ k (by omega) h h'

end ManyMates
