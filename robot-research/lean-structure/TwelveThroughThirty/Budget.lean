import ElevenThrough28.Budget
import AngleTables.Main
import TwelveThroughThirty.Row

/-!
# The budget (2), with the smallest proved entries of the table for the centres

`total_raw_of` and `total_count` are the texts of `ElevenThrough28/Budget.lean` (themselves from `ManyMates`) with another table: `capT` has
444750 (042c) for one centre mate and two private extra neighbours, and 394000 (`Row`) for one centre mate and one extra neighbour that is a centre.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace TwelveThroughThirty

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq capP_le total_count gain gainN gainN_le
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs total_raw exists_marks total_count mid_le
open Turns hiding mates
open TakeOver (share Position)
open SharedWinner (basesAt Shared Wins)
open WeightedWinners EndPrices Polygon Mates
open EndpointCaps (Sh mem_Sh)
open ThreeLoose (numExtra)
open ManyMates hiding cost_centre total_raw_of total_raw total_count
open ElevenThrough28 (capW two_two cost_centre)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- The bound for the cost of the centre `v`. -/
noncomputable def capT (x : V → E) (v : V) : ℝ :=
  if zz (orthGraph x) v = 1 ∧ mm (orthGraph x) v = 2 ∧ qq (orthGraph x) v = 0 then 444750 else
    if zz (orthGraph x) v = 1 ∧ mm (orthGraph x) v = 1 ∧ qq (orthGraph x) v = 1 then 394000 else capW x v

/-- The two rows. -/
theorem to_capT {v : V} {m : ℕ} (g : Fin m ≃ {u // u ∈ partners (orthGraph x) v}) {a b : ℕ} (hba : b ≤ a) (hab : a + b = zz (orthGraph x) v)
    (h : CentreBound a b (fun i => decide (IsShared (orthGraph x) (g i).1)) (cratio (kk (orthGraph x) v)) (capW x v)) :
    CentreBound a b (fun i => decide (IsShared (orthGraph x) (g i).1)) (cratio (kk (orthGraph x) v)) (capT x v) := by
  have hm : mm (orthGraph x) v = m := by
    have := Fintype.card_congr g
    rw [Fintype.card_fin, Fintype.card_coe] at this; exact this.symm
  unfold capT
  split_ifs with h1 h2
  · obtain ⟨z1, m2, q0⟩ := h1
    obtain rfl : m = 2 := by omega
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 := by omega
    have k : kk (orthGraph x) v = 3 := by unfold kk; omega
    have cn : cnt (fun i => decide (IsShared (orthGraph x) (g i).1)) = 0 := by rw [cnt_eq, q0]
    have := centre_of_marked le_rfl (AngleTables.localBounds.centre 1 2 (fun i => decide (IsShared (orthGraph x) (g i).1)) le_rfl (by rw [cn]; norm_num))
    rw [cn] at this
    rw [k]
    simpa [MarkedComparisons.capC] using this
  · obtain ⟨z1, m1, q1⟩ := h2
    obtain rfl : m = 1 := by omega
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 := by omega
    have k : kk (orthGraph x) v = 3 := by unfold kk; omega
    have cn : cnt (fun i => decide (IsShared (orthGraph x) (g i).1)) = 1 := by rw [cnt_eq, q1]
    have := row_1011 _ cn
    rw [k]
    simpa [cratio] using this
  · exact h

/-- **(2) with the tables and the transfers**, for any marks `Q` and any bounds `cp` for the private rays that go with them. -/
theorem total_raw_of (S : Flat11 x) (hC : CentreTable) {cp : ℕ → ℕ → ℝ} {Q : V → V → Bool}
    (hQ : ∀ v u, Q v u = true → ¬IsShared 𝔾 v ∧ ¬IsShared 𝔾 u ∧ Partner 𝔾 v u ∧ 3 ≤ mm 𝔾 v + qq 𝔾 v)
    (hpriv : ∀ v, ¬IsShared 𝔾 v → (∀ u, Partner 𝔾 v u → Q u v = true → ¬IsShared 𝔾 u ∧ mm 𝔾 v + qq 𝔾 v ≤ 4) →
      ∀ ω r : V → V → ℝ, (∀ a b, 0 < ω a b) → (∀ u, Partner 𝔾 v u → ω u v / ω v u = lratio (kd x u) (Q v u) (Q u v)) →
      (∀ u, Partner 𝔾 v u → r v u = lres (kd x u) (Q v u) (Q u v)) →
      ∃ M, GoodM x v M ∧ costS x ω r v M + ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v) ≤ cp (mm 𝔾 v) (qq 𝔾 v)) :
    10 ^ 7 ≤ ∑ v ∈ Sh 𝔾, capT x v
      + ∑ v with ¬IsShared 𝔾 v, (cp (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ))
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 86625 := by
  have qf : ∀ v u, IsShared 𝔾 v ∨ IsShared 𝔾 u → Q v u = false := by
    intro v u h
    by_contra hn
    obtain ⟨h1, h2, -⟩ := hQ v u (by simpa using hn)
    exact h.elim h1 h2
  -- every ray
  have key : ∀ v, ∃ M, GoodM x v M ∧ costS x (wt x Q) (rs Q) v M ≤
      if IsShared 𝔾 v then capT x v
      else cp (mm 𝔾 v) (qq 𝔾 v) - ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v) := by
    intro v
    split_ifs with hv
    · obtain ⟨g⟩ := listing (x := x) v
      obtain ⟨a, b, hba, ha2, hab, htri, hcost⟩ := cost_centre S.rays S.flat hv g
      have h : CentreBound a b (fun i => decide (IsShared 𝔾 (g i).1)) (cratio (kk 𝔾 v)) (capW x v) := by
        by_cases hb1 : b ≤ 1
        · have h := hC a b (mm 𝔾 v) (fun i => decide (IsShared 𝔾 (g i).1)) hb1 hba ha2
            (by rw [cnt_eq, hab]; exact S.kk_centre hv)
          rw [cnt_eq, hab, ← capV_eq hba hb1 ha2 hab htri] at h
          rw [capW, ite_eq_right (by omega)]
          exact h
        · obtain rfl : a = 2 := by omega
          obtain rfl : b = 2 := by omega
          rw [capW, ite_eq_left hab.symm]
          have hk := S.kk_centre hv
          have h0 : mm 𝔾 v = 0 := by unfold kk at hk; omega
          revert g
          rw [h0]
          intro g _
          exact two_two hC _ _
      refine hcost (to_capT g hba hab h) (wt_pos Q) (fun u => ?_) fun u => ?_
      · by_cases hu : IsShared 𝔾 u
        · simp [wt, hu, hv]
        · simp [wt, hu, hv, qf u v (Or.inr hv), kk]
      · simp [rs, qf v u (Or.inl hv)]
    · have h0 : ∀ u, Partner 𝔾 v u → Q u v = true → ¬IsShared 𝔾 u ∧ mm 𝔾 v + qq 𝔾 v ≤ 4 := by
        intro u hu hq
        have h := hQ u v hq
        have h5 : kk 𝔾 v = zz 𝔾 v + mm 𝔾 v + qq 𝔾 v := rfl
        have h6 : kk 𝔾 u = zz 𝔾 u + mm 𝔾 u + qq 𝔾 u := rfl
        have := S.pair hu
        exact ⟨h.1, by have := h.2.2.2; omega⟩
      have hr : ∀ u, Partner 𝔾 v u → wt x Q u v / wt x Q v u = lratio (kd x u) (Q v u) (Q u v) := by
        intro u hu
        by_cases hs : IsShared 𝔾 u
        · by_cases hk : kk 𝔾 u ≤ 3 <;> simp [wt, hs, hv, kd, hk, lratio, cratio, qf v u (Or.inr hs)]
        · rw [kd_priv hs]
          rcases h1 : Q v u <;> rcases h2 : Q u v <;> norm_num [wt, hs, hv, h1, h2, lratio]
      have hs : ∀ u, Partner 𝔾 v u → rs Q v u = lres (kd x u) (Q v u) (Q u v) := by
        intro u hu
        by_cases hs : IsShared 𝔾 u
        · by_cases hk : kk 𝔾 u ≤ 3 <;> simp [rs, hs, kd, hk, lres, qf v u (Or.inr hs)]
        · rw [kd_priv hs]
          rcases h1 : Q v u <;> rcases h2 : Q u v <;> simp [rs, h1, h2, lres]
      obtain ⟨M, h1, h2⟩ := hpriv v hv h0 (wt x Q) (rs Q) (wt_pos Q) hr hs
      exact ⟨M, h1, by linarith⟩
  choose M hM hle using key
  have h1 := shares_ge_one_b (G := 𝔾) (T := bases 𝔾) (wt_pos (x := x) Q)
    ⟨S.ks.ne_zero, fun _ _ h => h.2⟩ S.ks.uncol fun t ht => mem_bases.1 ht
  have h2 := reserve_scaled_L (K := 18000) (by norm_num) bound_042c (by norm_num)
    (harmonic_corr S.rays bases_ok) S.rays bases_ok (Nb x) (fun v y => by
    rw [mem_Nb, mem_Nb]; exact ⟨Blocks.symm, Blocks.symm⟩) (rs Q)
    (fun v y => by unfold rs; exact if_congr and_comm rfl rfl) M (fun v => (hM v).1) (fun v => (hM v).2)
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
  rw [S.eleven] at h2
  have h2' := sum_dv_le S.rays S.flat
  have e : ∑ v, costS x (wt x Q) (rs Q) v (M v) =
      10 ^ 7 * ∑ v, PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x (wt x Q) v)
      - ∑ v, (∑ p ∈ M v, max 0 (18000 * rw' x p.1 p.2 - rs Q v p.1 - rs Q v p.2)
        - ∑ y ∈ Nb x v, max 0 (18000 * pD x (bases 𝔾) v y - rs Q v y)
        - 18000 * (1 / 6) * (con x (bases 𝔾) v + sh x (bases 𝔾) v - corr x (bases 𝔾) v))
      + (3000 * ∑ v, corr x (bases 𝔾) v - ∑ v, ∑ u ∈ partners 𝔾 v, dv x v u) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold costS cost; ring
  rw [e, split_sh (x := x) fun v => if IsShared 𝔾 v then _ else _] at h3
  -- the moves
  let f : V → V → ℝ := fun v u =>
    if Q v u = true ∧ Q u v = false then 20644 else if Q v u = false ∧ Q u v = true then -20644 else 0
  have hc := moves_cancel (x := x) f (by
    intro v u; rcases h1 : Q v u <;> rcases h2 : Q u v <;> simp [f, h1, h2])
  have h4 : ∀ v ∈ Finset.univ.filter (fun v => ¬IsShared 𝔾 v),
      (if IsShared 𝔾 v then capT x v
        else cp (mm 𝔾 v) (qq 𝔾 v) - ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v)) ≤
      (cp (mm 𝔾 v) (qq 𝔾 v) + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0)
        + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then 0 else f v u) := by
    intro v hv
    have hv := (Finset.mem_filter.1 hv).2
    rw [ite_eq_right hv]
    have h5 : ∀ u ∈ partners 𝔾 v, -lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v) =
        (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + (if IsShared 𝔾 u then 0 else f v u)
          + (if IsShared 𝔾 u then (if ¬kk 𝔾 u ≤ 3 ∧ ¬2 ≤ mm 𝔾 v then 3100 else 0) else 0) := by
      intro u _
      by_cases hs : IsShared 𝔾 u
      · by_cases hk : kk 𝔾 u ≤ 3
        · simp [kd, hs, hk, lmove, pay]
        · by_cases h2 : 2 ≤ mm 𝔾 v <;> simp [kd, hs, hk, lmove, pay, h2]
      · rw [kd_priv hs]
        rcases h1 : Q v u <;> rcases h2 : Q u v <;> simp [f, h1, h2, hs, lmove]
    have h6 : ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then (if ¬kk 𝔾 u ≤ 3 ∧ ¬2 ≤ mm 𝔾 v then (3100 : ℝ) else 0) else 0) ≤
        3100 * ((2 - mm 𝔾 v : ℕ) : ℝ) := by
      by_cases h2 : 2 ≤ mm 𝔾 v
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun u _ => by simp [h2])) (by positivity)
      · have a : ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then (if ¬kk 𝔾 u ≤ 3 ∧ ¬2 ≤ mm 𝔾 v then (3100 : ℝ) else 0) else 0) ≤
            ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then (3100 : ℝ) else 0) :=
          Finset.sum_le_sum fun u _ => by split_ifs <;> norm_num
        rw [← Finset.sum_filter (s := partners 𝔾 v) (p := IsShared 𝔾) (f := fun _ => (3100 : ℝ)), Finset.sum_const,
          nsmul_eq_mul] at a
        have b := qq_le (G := 𝔾) v
        have c : (qq 𝔾 v : ℝ) ≤ ((2 - mm 𝔾 v : ℕ) : ℝ) := by exact_mod_cast (by omega : qq 𝔾 v ≤ 2 - mm 𝔾 v)
        unfold qq at c
        linarith
    have h7 := Finset.sum_congr rfl h5
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h7
    linarith
  have h5 := Finset.sum_le_sum h4
  rw [Finset.sum_add_distrib, hc] at h5
  have h6 : ∑ v ∈ Sh 𝔾, (if IsShared 𝔾 v then capT x v
        else cp (mm 𝔾 v) (qq 𝔾 v) - ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v)) =
      ∑ v ∈ Sh 𝔾, capT x v :=
    Finset.sum_congr rfl fun v hv => by rw [ite_eq_left (mem_Sh.1 hv)]
  rw [h6] at h3
  push_cast at h2
  linarith

/-- **(2) with the tables and the transfers.** -/
theorem total_raw (S : Flat11 x) (H : LocalBounds) :
    10 ^ 7 ≤ ∑ v ∈ Sh 𝔾, capT x v
      + ∑ v with ¬IsShared 𝔾 v, (MarkedComparisons.capP (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ))
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 86625 := by
  obtain ⟨Q, hQ, hpriv⟩ := exists_marks S H.priv
  exact total_raw_of S H.centre hQ (fun v hv h0 ω r => hpriv v hv (fun u => Q u v) ω r h0)

/-- `R = T - 60770 m - 7925 q` with the table `capT`. -/
noncomputable def rT (x : V → E) (v : V) : ℝ :=
  capT x v + ((mm (orthGraph x) v : ℝ) - qq (orthGraph x) v) * pay (kk (orthGraph x) v)
    - 60770 * mm (orthGraph x) v - 7925 * qq (orthGraph x) v

/-- **(3), counted**: `r` private rays, `w` centres, `E` extra pairs. -/
theorem total_count (S : Flat11 x) (H : LocalBounds) {r w : ℕ} (hr : numPrivate 𝔾 = r) (hw : (Sh 𝔾).card = w) :
    (10 : ℝ) ^ 7 ≤ r * 289060 + 44920 * (2 * (numExtra 𝔾 : ℝ) - 2 * r) + 15850 * (55 - w - numExtra 𝔾) + 86625
      + ∑ v ∈ Sh 𝔾, rT x v - 7925 * ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) + 5720 * ((mid 𝔾).card : ℝ)
      - 88940 * lack 𝔾 := by
  have h := total_raw S H
  have hE : ∑ v, (mm 𝔾 v : ℝ) = 2 * numExtra 𝔾 := by exact_mod_cast sum_mm (G := 𝔾)
  have hQ : ∑ v, (qq 𝔾 v : ℝ) = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) := by
    have e1 : ∀ v, (qq 𝔾 v : ℝ) = ∑ u ∈ Sh 𝔾, if Partner 𝔾 v u then 1 else 0 := by
      intro v
      rw [Finset.sum_boole]
      congr 1; unfold qq; congr 1; ext u; simp only [Finset.mem_filter, mem_par, mem_Sh]; tauto
    have e2 : ∀ u, (mm 𝔾 u : ℝ) = ∑ v, if Partner 𝔾 v u then 1 else 0 := by
      intro u
      rw [Finset.sum_boole]
      congr 1; unfold mm; congr 1; ext v; simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨partner_symm, partner_symm⟩
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm, Finset.sum_congr rfl fun u _ => (e2 u).symm]
  have hmq : ∀ v, mq x v = mm 𝔾 v + qq 𝔾 v := mq_eq S.flat
  -- the private rays
  have hp : ∑ v with ¬IsShared 𝔾 v, (MarkedComparisons.capP (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) ≤
      r * 289060 + 44920 * (∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) - 2 * r) - 88940 * lack 𝔾 + 5720 * (mid 𝔾).card
      + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay (kk 𝔾 u) := by
    have h1 : ∀ v ∈ Finset.univ.filter (fun v => ¬IsShared 𝔾 v), (MarkedComparisons.capP (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) ≤
        289060 + 44920 * ((mm 𝔾 v : ℝ) - 2) - 88940 * ((2 - mm 𝔾 v : ℕ) : ℝ)
          + (if mm 𝔾 v = 3 ∧ qq 𝔾 v = 2 then 5720 else 0)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      have hk := S.kk_private hv
      have := capP_le (qq_le (G := 𝔾) v) (by unfold kk at hk; omega)
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    have hc : ((Finset.univ.filter fun v => ¬IsShared 𝔾 v).card : ℝ) = r := by rw [← hr]; rfl
    have hm : ∑ v with ¬IsShared 𝔾 v, (if mm 𝔾 v = 3 ∧ qq 𝔾 v = 2 then (5720 : ℝ) else 0) = 5720 * (mid 𝔾).card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]; rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hm,
      swap_sum fun u => pay (kk 𝔾 u),
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hc, lack]
    push_cast; ring
  -- the centres
  have hg : ∑ v ∈ Sh 𝔾, rT x v = ∑ v ∈ Sh 𝔾, capT x v
      + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay (kk 𝔾 u) - 60770 * ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ)
      - 7925 * ∑ v ∈ Sh 𝔾, (qq 𝔾 v : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rfl
  -- the pairs of bases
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
  rw [split_sh (x := x)] at hE hQ
  rw [hcon, m1, m2] at hU
  rw [hw] at hU
  rw [hg]
  linarith

end TwelveThroughThirty
