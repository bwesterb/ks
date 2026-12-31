import ThreeForced.System
import ThreeForced.Centre
import ThreeForced.Winners

/-!
# The sum of all costs for a family with forced ones: inequality (3) of 055d before the counting

The proof is that of `ManyMates.Total`, with the probability that all forced ones win on the right side, and the row 22.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeForced

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq capP_le total_count gain gainN gainN_le
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs total_raw exists_marks total_count mid_le
open Turns hiding mates
open SharedWinner (basesAt Shared)
open WeightedWinners EndPrices
open EndpointCaps (Sh mem_Sh)
open ThreeLoose (numExtra)
open ManyMates hiding cost_centre CentreTable centreTable total_raw total_raw_of exists_marks capV capV_eq contacts_at untouched_eq total_count mid_le

variable {V : Type} [Fintype V] {x : V → E} {N : ℕ} {Z : Set V}

local notation "𝔾" => orthGraph x

/-- The entry of the table for the centre `v`. -/
noncomputable def capV (x : V → E) (v : V) : ℝ := if zz (orthGraph x) v = 4 then 614000 else ManyMates.capV x v

theorem capV_eq {v : V} {a b : ℕ} (hba : b ≤ a) (ha : a ≤ 2) (hab : a + b = zz 𝔾 v) (ht : a = 2 ↔ Tri x v) :
    capV x v = capD a b (mm 𝔾 v) (qq 𝔾 v) := by
  unfold capV capD
  by_cases hb : b = 2
  · rw [ite_eq_left hb, ite_eq_left (by omega)]
  · rw [ite_eq_right hb, ite_eq_right (by omega)]
    exact ManyMates.capV_eq hba (by omega) ha hab ht

/-! ### The marks -/

/-- The marks: `Q v u`, the private ray `v` marks the comparison with the private ray `u`.  They are chosen from the
table for the private rays; the choice at `v` depends only on the position of its own neighbours. -/
theorem exists_marks (S : Bounded x N) (H : PrivateTable) : ∃ Q : V → V → Bool,
    (∀ v u, Q v u = true → ¬IsShared 𝔾 v ∧ ¬IsShared 𝔾 u ∧ Partner 𝔾 v u ∧ 3 ≤ mm 𝔾 v + qq 𝔾 v) ∧
    ∀ v, ¬IsShared 𝔾 v → ∀ (R : V → Bool) (ω r : V → V → ℝ),
      (∀ u, Partner 𝔾 v u → R u = true → ¬IsShared 𝔾 u ∧ mm 𝔾 v + qq 𝔾 v ≤ 4) →
      (∀ a b, 0 < ω a b) → (∀ u, Partner 𝔾 v u → ω u v / ω v u = lratio (kd x u) (Q v u) (R u)) →
      (∀ u, Partner 𝔾 v u → r v u = lres (kd x u) (Q v u) (R u)) →
      ∃ M, GoodM x v M ∧ costS x ω r v M + ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (R u) ≤
        MarkedComparisons.capP (mm 𝔾 v) (qq 𝔾 v) := by
  have one : ∀ v, ∃ Q : V → Bool, (∀ u, Q u = true → ¬IsShared 𝔾 v ∧ ¬IsShared 𝔾 u ∧ Partner 𝔾 v u ∧
      3 ≤ mm 𝔾 v + qq 𝔾 v) ∧ (¬IsShared 𝔾 v → ∀ (R : V → Bool) (ω r : V → V → ℝ),
      (∀ u, Partner 𝔾 v u → R u = true → ¬IsShared 𝔾 u ∧ mm 𝔾 v + qq 𝔾 v ≤ 4) →
      (∀ a b, 0 < ω a b) → (∀ u, Partner 𝔾 v u → ω u v / ω v u = lratio (kd x u) (Q u) (R u)) →
      (∀ u, Partner 𝔾 v u → r v u = lres (kd x u) (Q u) (R u)) →
      ∃ M, GoodM x v M ∧ costS x ω r v M + ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q u) (R u) ≤
        MarkedComparisons.capP (mm 𝔾 v) (qq 𝔾 v)) := by
    intro v
    by_cases hv : IsShared 𝔾 v
    · exact ⟨fun _ => false, by simp, fun h => absurd hv h⟩
    obtain ⟨g⟩ := listing (x := x) v
    have hk := S.kk_private hv
    have h := H (mm 𝔾 v) (fun i => kd x (g i).1) (by rw [cnum_eq]; unfold kk at hk; omega) (fun i hi => by
      have hp : Partner 𝔾 v (g i).1 := mem_par.1 (g i).2
      have h3 := S.pair hp
      have h4 : ¬kk 𝔾 (g i).1 ≤ 3 := fun h => by
        simp only [kd, h, ite_true] at hi; split_ifs at hi
      have h5 : kk 𝔾 v = zz 𝔾 v + mm 𝔾 v + qq 𝔾 v := rfl
      rw [cnum_eq]; omega)
    obtain ⟨Q, h1, h2⟩ := cost_private S.rays S.flat (fun u hu => S.kk_centre hu) hv g h
    rw [cnum_eq] at h1 h2
    refine ⟨Q, fun u hu => ?_, fun _ R ω r hR hω hr hs => h2 R ω r (fun u hu hRu => ?_) hω hr hs⟩
    · obtain ⟨a, b, c⟩ := h1 u hu; exact ⟨hv, kd_eq_priv.1 b, a, c⟩
    · obtain ⟨a, b⟩ := hR u hu hRu; exact ⟨kd_priv a, b⟩
  choose Q h1 h2 using one
  exact ⟨Q, h1, h2⟩

/-- **(2) with the tables and the transfers**, for any marks `Q` and any bounds `cp` for the private rays that go with them. -/
theorem total_raw_of (S : Bounded x N) {F : Set (Set V)} (hF : IsUpperSet F) (hG : Must 𝔾 (bases 𝔾) F) {cp : ℕ → ℕ → ℝ} {Q : V → V → Bool}
    (hQ : ∀ v u, Q v u = true → ¬IsShared 𝔾 v ∧ ¬IsShared 𝔾 u ∧ Partner 𝔾 v u ∧ 3 ≤ mm 𝔾 v + qq 𝔾 v)
    (hpriv : ∀ v, ¬IsShared 𝔾 v → (∀ u, Partner 𝔾 v u → Q u v = true → ¬IsShared 𝔾 u ∧ mm 𝔾 v + qq 𝔾 v ≤ 4) →
      ∀ ω r : V → V → ℝ, (∀ a b, 0 < ω a b) → (∀ u, Partner 𝔾 v u → ω u v / ω v u = lratio (kd x u) (Q v u) (Q u v)) →
      (∀ u, Partner 𝔾 v u → r v u = lres (kd x u) (Q v u) (Q u v)) →
      ∃ M, GoodM x v M ∧ costS x ω r v M + ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v) ≤ cp (mm 𝔾 v) (qq 𝔾 v)) :
    10 ^ 7 ≤ 10 ^ 7 * PatternRule.dir.real (WinIn (bases 𝔾) x F) + ∑ v ∈ Sh 𝔾, capV x v
      + ∑ v with ¬IsShared 𝔾 v, (cp (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ))
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 7875 * N := by
  have qf : ∀ v u, IsShared 𝔾 v ∨ IsShared 𝔾 u → Q v u = false := by
    intro v u h
    by_contra hn
    obtain ⟨h1, h2, -⟩ := hQ v u (by simpa using hn)
    exact h.elim h1 h2
  -- every ray
  have key : ∀ v, ∃ M, GoodM x v M ∧ costS x (wt x Q) (rs Q) v M ≤
      if IsShared 𝔾 v then capV x v
      else cp (mm 𝔾 v) (qq 𝔾 v) - ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v) := by
    intro v
    split_ifs with hv
    · obtain ⟨g⟩ := listing (x := x) v
      obtain ⟨a, b, hba, ha2, hab, htri, hcost⟩ := cost_centre S.rays S.flat hv g
      have h := centreTable a b (mm 𝔾 v) (fun i => decide (IsShared 𝔾 (g i).1)) hba ha2
        (by rw [cnt_eq, hab]; exact S.kk_centre hv)
      rw [cnt_eq, hab, ← capV_eq hba ha2 hab htri] at h
      refine hcost h (wt_pos Q) (fun u => ?_) fun u => ?_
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
  have h1 := shares_ge_one_z (G := 𝔾) (T := bases 𝔾) (Q := F) hF (wt_pos (x := x) Q)
    ⟨S.rays.ne_zero, fun _ _ h => h.2⟩ hG fun t ht => mem_bases.1 ht
  have h2 := reserve_scaled_L (K := 18000) (by norm_num) bound_042c (by norm_num)
    (harmonic_corr S.rays bases_ok) S.rays bases_ok (Nb x) (fun v y => by
    rw [mem_Nb, mem_Nb]; exact ⟨Blocks.symm, Blocks.symm⟩) (rs Q)
    (fun v y => by unfold rs; exact if_congr and_comm rfl rfl) M (fun v => (hM v).1) (fun v => (hM v).2)
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
  rw [S.card] at h2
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
      (if IsShared 𝔾 v then capV x v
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
  have h6 : ∑ v ∈ Sh 𝔾, (if IsShared 𝔾 v then capV x v
        else cp (mm 𝔾 v) (qq 𝔾 v) - ∑ u ∈ partners 𝔾 v, lmove (mm 𝔾 v) (kd x u) (Q v u) (Q u v)) =
      ∑ v ∈ Sh 𝔾, capV x v :=
    Finset.sum_congr rfl fun v hv => by rw [ite_eq_left (mem_Sh.1 hv)]
  rw [h6] at h3
  push_cast at h2
  linarith


/-- **(3) of 055d before the counting**: the first term is the probability that all forced ones win. -/
theorem total_raw (S : Bounded x N) {F : Set (Set V)} (hF : IsUpperSet F) (hG : Must 𝔾 (bases 𝔾) F) (H : PrivateTable) :
    10 ^ 7 ≤ 10 ^ 7 * PatternRule.dir.real (WinIn (bases 𝔾) x F) + ∑ v ∈ Sh 𝔾, capV x v
      + ∑ v with ¬IsShared 𝔾 v, (MarkedComparisons.capP (mm 𝔾 v) (qq 𝔾 v)
          + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay (kk 𝔾 u) else 0) + 3100 * ((2 - mm 𝔾 v : ℕ) : ℝ))
      + 15850 * (untouched x (bases 𝔾) : ℝ) + 7875 * N := by
  obtain ⟨Q, hQ, hpriv⟩ := exists_marks S H
  exact total_raw_of S hF hG hQ (fun v hv h0 ω r => hpriv v hv (fun u => Q u v) ω r h0)

end ThreeForced
