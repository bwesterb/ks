import ThreeForced.Centres
import FourBlockers.Final

/-!
# Inequality (5) of 057m: the count with the exact binomial term

`count_kappa`: `ThreeForced.count_main_of` with `2860 (w - 1)` in place of `17160` for a centre with `k ≤ 2`.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace FourBlockers

open ThreeForced hiding mid_le
open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq capP_le total_count gain gainN gainN_le
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs total_raw exists_marks total_count mid_le
open Turns (untouched)
open SharedWinner (basesAt Shared)
open EndPrices
open EndpointCaps (Sh mem_Sh)
open ManyMates hiding cost_centre CentreTable centreTable total_raw total_raw_of exists_marks capV capV_eq contacts_at untouched_eq total_count mid_le
  count_main

variable {V : Type} [Fintype V] {x : V → E} {N : ℕ}

local notation "𝔾" => orthGraph x

/-- The cost `S` of 057m, section 4. -/
noncomputable def sk (x : V → E) (w : ℕ) (v : V) : ℝ :=
  tv x v - 44920 * load x v + if kk (orthGraph x) v ≤ 2 then 2860 * ((w : ℝ) - 1) else 0

theorem mid_weak (S : Bounded x N) {w : ℕ} (hw : (Sh 𝔾).card = w) : 2 * ((mid 𝔾).card : ℝ) ≤ (w - 1) * (weak 𝔾).card := by
  have h1 := ThreeForced.mid_le S
  have h2 : (weak 𝔾).card ≤ w := (Finset.card_filter_le _ _).trans hw.le
  generalize (weak 𝔾).card = n at *
  have h3 : (mid 𝔾).card * 2 ≤ n * (n - 1) := (Nat.mul_le_mul_right 2 h1).trans (by rw [Nat.choose_two_right]; exact Nat.div_mul_le_self _ _)
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · have : (mid 𝔾).card = 0 := by omega
    simp [this]
  have h4 : (((mid 𝔾).card * 2 : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h3
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h0] at h4
  have h5 : (n : ℝ) ≤ w := by exact_mod_cast h2
  push_cast at h4
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **(5) of 057m**, for any number `N` of bases, `r` private rays, `w` centres and any upward closed property `F` that all colourings have. -/
theorem count_kappa (S : Bounded x N) {F : Set (Set V)} (hF : IsUpperSet F) (hG : Must 𝔾 (bases 𝔾) F) (H : PrivateTable) {r w : ℕ} (hr : numPrivate 𝔾 = r)
    (hw : (Sh 𝔾).card = w) :
    (10 : ℝ) ^ 7 ≤ 10 ^ 7 * PatternRule.dir.real (WinIn (bases 𝔾) x F) + 7875 * N + 289060 * r
      + 44920 * (2 * (N.choose 2 : ℝ) - 2 * w - 2 * r) - (2 * 44920 - 15850) * (untouched x (bases 𝔾) : ℝ) + ∑ v ∈ Sh 𝔾, sk x w v := by
  have h := total_raw S hF hG H
  have hc := contacts_private S
  rw [hw] at hc
  -- the private rays
  have hp : ∑ v with ¬IsShared 𝔾 v, (MarkedComparisons.capP (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) ≤
      289060 * r + 44920 * (∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) - 2 * r) + 5720 * (mid 𝔾).card
      + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay (kk 𝔾 u) := by
    have h1 : ∀ v ∈ Finset.univ.filter (fun v => ¬IsShared 𝔾 v), (MarkedComparisons.capP (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ)) ≤
        289060 + 44920 * ((mm 𝔾 v : ℝ) - 2)
          + (if mm 𝔾 v = 3 ∧ qq 𝔾 v = 2 then 5720 else 0)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      have hk := S.kk_private hv
      have := capP_le (qq_le (G := 𝔾) v) (by unfold kk at hk; omega)
      have h0 : (0 : ℝ) ≤ ((2 - mm 𝔾 v : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    have hc : ((Finset.univ.filter fun v => ¬IsShared 𝔾 v).card : ℝ) = r := by rw [← hr]; rfl
    have hm : ∑ v with ¬IsShared 𝔾 v, (if mm 𝔾 v = 3 ∧ qq 𝔾 v = 2 then (5720 : ℝ) else 0) = 5720 * (mid 𝔾).card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]; rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hm,
      swap_sum fun u => pay (kk 𝔾 u), ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hc]
    ring
  -- the binomial term
  have h4 := mid_weak S hw
  have h5 : ∑ v ∈ Sh 𝔾, sk x w v = ∑ v ∈ Sh 𝔾, capV x v + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay (kk 𝔾 u)
      - 44920 * ∑ v ∈ Sh 𝔾, (load x v : ℝ) + 2860 * ((w : ℝ) - 1) * (weak 𝔾).card := by
    have : ∑ v ∈ Sh 𝔾, (if kk 𝔾 v ≤ 2 then 2860 * ((w : ℝ) - 1) else 0) = 2860 * ((w : ℝ) - 1) * (weak 𝔾).card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    unfold sk tv
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, this, ← Finset.mul_sum]
  rw [h5]
  linarith

/-! ### The table of the maxima, in terms of the degrees `d, d'` of the two bases in the graph of the centres -/

section
variable (S : Bounded x N) {v : V} (hv : IsShared (orthGraph x) v) {w : ℕ} (h1 : 1 ≤ w) (h7 : w ≤ 7)
include S hv h1 h7

theorem sk_le_sv : sk x w v ≤ sv x v := by
  unfold sk sv
  have : (w : ℝ) ≤ 7 := by exact_mod_cast h7
  split_ifs <;> linarith

theorem sk_zero (h : zz 𝔾 v = 0) : sk x w v ≤ 168280 + 2860 * ((w : ℝ) - 1) := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  have ht : ¬Tri x v := fun h' => by have := h'.two_le; omega
  have w0 : (0 : ℝ) ≤ 2860 * ((w : ℝ) - 1) := by have : (1 : ℝ) ≤ w := by exact_mod_cast h1
                                                 linarith
  unfold sk tv capV ManyMates.capV load
  rw [ite_eq_right (by omega), ite_eq_right ht, ite_eq_right (by omega), h]
  unfold kk at *
  rw [h] at *
  generalize 2860 * ((w : ℝ) - 1) = r at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [capC, MarkedComparisons.capC, pay]; try linarith)

/-- **The row `S`** of section 4 for a centre in bases with `d`, `d'` centres. -/
theorem sk_le_cst {d d' : ℕ} (hd : 1 ≤ d) (hd' : 1 ≤ d') (d3 : d ≤ 3) (d3' : d' ≤ 3) (hz : zz 𝔾 v + 2 = d + d') (ht : Tri x v ↔ d = 3 ∨ d' = 3) :
    sk x w v ≤ (cst w d d' : ℕ) := by
  have h0 := sk_le_sv S hv h1 h7
  have hz4 : zz 𝔾 v = 0 ∨ zz 𝔾 v = 1 ∨ zz 𝔾 v = 2 ∨ zz 𝔾 v = 3 ∨ zz 𝔾 v = 4 := by omega
  rcases hz4 with h | h | h | h | h
  · have := sk_zero S hv h1 h7 h
    unfold cst; rw [ite_eq_left (by omega)]; push_cast [Nat.cast_sub h1]; exact this
  · have := sv_one S hv h
    unfold cst; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; linarith
  · obtain ⟨a, b⟩ := sv_two S hv h
    unfold cst; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    split_ifs with h2
    · push_cast; linarith
    · have := b (ht.2 (by omega)); push_cast; linarith
  · have := sv_three S hv h
    unfold cst; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; push_cast; linarith
  · have := sv_four S hv h
    unfold cst; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast; linarith

end

end FourBlockers
