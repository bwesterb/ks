import ManyMates.Total
import MarkedComparisons.Count

/-!
# Counting: section 3 up to the table of patterns
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ManyMates

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq capP_le total_count gain gainN gainN_le
open MarkedComparisons hiding cost_private cost_centre CentreBound PrivateBound capC CentreTable PrivateTable LocalBounds
  ExtraPairs total_raw exists_marks total_count mid_le
open SharedWinner (basesAt Shared)
open EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- `R = T - 60770 m - 7925 q`, with the bound `T` after the transfers. -/
noncomputable def rv (x : V → E) (v : V) : ℝ :=
  capV x v + ((mm (orthGraph x) v : ℝ) - qq (orthGraph x) v) * pay (kk (orthGraph x) v)
    - 60770 * mm (orthGraph x) v - 7925 * qq (orthGraph x) v

/-- `R` with the addition 8580 for `k ≤ 2`, which covers the binomial term. -/
noncomputable def rr (x : V → E) (v : V) : ℝ := rv x v + if kk (orthGraph x) v ≤ 2 then 8580 else 0

/-- **(3), counted**: `r` private rays, `w` centres, `E` extra pairs. -/
theorem total_count (S : Flat11 x) (H : LocalBounds) (hz : ∀ v, IsShared 𝔾 v → zz 𝔾 v ≤ 3) {r w : ℕ} (hr : numPrivate 𝔾 = r) (hw : (Sh 𝔾).card = w) :
    (10 : ℝ) ^ 7 ≤ r * 289060 + 44920 * (2 * (numExtra 𝔾 : ℝ) - 2 * r) + 15850 * (55 - w - numExtra 𝔾) + 86625
      + ∑ v ∈ Sh 𝔾, rv x v - 7925 * ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) + 5720 * ((mid 𝔾).card : ℝ)
      - 88940 * lack 𝔾 := by
  have h := total_raw S H hz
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
  have hg : ∑ v ∈ Sh 𝔾, rv x v = ∑ v ∈ Sh 𝔾, capV x v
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

/-- Each ray of `mid` belongs to a pair of centres with `k ≤ 2`, and to no other pair: a common perpendicular is unique. -/
theorem mid_le (S : Flat11 x) : (mid 𝔾).card ≤ (weak 𝔾).card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun v => {u ∈ partners 𝔾 v | IsShared 𝔾 u}) ?_ ?_
  · intro v hv
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun u hu => ?_, h3⟩)
    obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
    have := S.pair (mem_par.1 u1)
    refine Finset.mem_filter.2 ⟨mem_Sh.2 u2, ?_⟩
    have h5 : kk 𝔾 v = zz 𝔾 v + mm 𝔾 v + qq 𝔾 v := rfl
    omega
  · intro v hv w hw h
    by_contra hne
    obtain ⟨-, -, -, h3⟩ := Finset.mem_filter.1 hv
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h3
    have h' : ({u ∈ partners 𝔾 w | IsShared 𝔾 u} : Finset V) = {a, b} := by rw [← he]; exact h.symm
    have m1 : ∀ c, c = a ∨ c = b → (𝔾).Adj v c ∧ (𝔾).Adj w c := by
      intro c hc
      have hc' : c ∈ ({a, b} : Finset V) := by simpa using hc
      exact ⟨(mem_par.1 (Finset.mem_filter.1 (he ▸ hc')).1).1, (mem_par.1 (Finset.mem_filter.1 (h' ▸ hc')).1).1⟩
    exact (S.sq v w a b hne hab (m1 a (Or.inl rfl)).1 (m1 b (Or.inr rfl)).1 (m1 a (Or.inl rfl)).2
      (m1 b (Or.inr rfl)).2).elim

/-- The inequality of section 3: `F` with the exact number of pairs of centres in common bases, and the additions 8580. -/
theorem count_main (S : Flat11 x) (H : LocalBounds) (hz : ∀ v, IsShared 𝔾 v → zz 𝔾 v ≤ 3) {r w : ℕ}
    (hr : numPrivate 𝔾 = r) (hw : (Sh 𝔾).card = w) (hw4 : w ≤ 4) :
    (10 : ℝ) ^ 7 ≤ r * 289060 + 44920 * (2 * (numExtra 𝔾 : ℝ) - 2 * r) + 15850 * (55 - w - numExtra 𝔾) + 86625
      - 7925 * ∑ v ∈ Sh 𝔾, (zz 𝔾 v : ℝ) + ∑ v ∈ Sh 𝔾, rr x v - 88940 * lack 𝔾 := by
  have h := total_count S H hz hr hw
  have h1 := mid_le S
  have h2 : (weak 𝔾).card ≤ 4 := ((Finset.card_filter_le _ _).trans hw.le).trans hw4
  have h3 : 2 * (mid 𝔾).card ≤ 3 * (weak 𝔾).card := by
    generalize (weak 𝔾).card = n at *
    have : 2 * n.choose 2 ≤ 3 * n := by interval_cases n <;> decide
    omega
  have h4 : (2 : ℝ) * (mid 𝔾).card ≤ 3 * (weak 𝔾).card := by exact_mod_cast h3
  have h5 : ∑ v ∈ Sh 𝔾, rr x v = ∑ v ∈ Sh 𝔾, rv x v + 8580 * (weak 𝔾).card := by
    unfold rr
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, weak, mul_comm (8580 : ℝ)]
  rw [h5]
  linarith

/-! ### The table of the maxima -/

/-- A centre in a base of three centres has at least two centre mates. -/
theorem Tri.two_le {v : V} (h : Tri x v) : 2 ≤ zz 𝔾 v := by
  obtain ⟨t, ht, hv, hall⟩ := h
  have : t.erase v ⊆ {u ∈ mates 𝔾 v | IsShared 𝔾 u} := fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hu
    exact Finset.mem_filter.2 ⟨mem_mates_of ht hv h2 h1, hall u h2⟩
  have := Finset.card_le_card this
  rwa [Finset.card_erase_of_mem hv, (mem_bases.1 ht).card_eq] at this

/-- Three centre mates: two of them in one base. -/
theorem tri_of_three (S : Flat11 x) {v : V} (hv : IsShared 𝔾 v) (h : zz 𝔾 v = 3) : Tri x v := by
  obtain ⟨g⟩ := listing (x := x) v
  obtain ⟨a, b, hb1, hba, ha2, hab, htri, -⟩ := cost_centre S.rays S.flat hv (by omega) g
  exact htri.1 (by omega)

section
variable (S : Flat11 x) {v : V} (hv : IsShared (orthGraph x) v)
include S hv

theorem rr_zero (h : zz 𝔾 v = 0) :
    rr x v ≤ 385065 ∧ (qq 𝔾 v = 0 → rr x v ≤ 384520) ∧ (kk 𝔾 v ≤ 3 → rr x v ≤ 361490) := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  have ht : ¬Tri x v := fun h' => by have := h'.two_le; omega
  unfold rr rv capV
  rw [ite_eq_right ht, ite_eq_right (by omega), h]
  unfold kk at *
  rw [h] at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [capC, MarkedComparisons.capC, pay])

theorem rr_one (h : zz 𝔾 v = 1) : rr x v ≤ 432935 ∧ (qq 𝔾 v = 0 → rr x v ≤ 415550) := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  have ht : ¬Tri x v := fun h' => by have := h'.two_le; omega
  unfold rr rv capV
  rw [ite_eq_right ht, ite_eq_right (by omega), h]
  unfold kk at *
  rw [h] at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [capC, MarkedComparisons.capC, pay])

theorem rr_two (h : zz 𝔾 v = 2) (ht : ¬Tri x v) : rr x v ≤ 471305 ∧ (qq 𝔾 v = 0 → rr x v ≤ 469160) := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  unfold rr rv capV
  rw [ite_eq_right ht, ite_eq_left h]
  unfold kk at *
  rw [h] at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [capC, MarkedComparisons.capC, pay])

theorem rr_tri (h : zz 𝔾 v = 2) (ht : Tri x v) :
    rr x v ≤ 480440 ∧ (¬(mm 𝔾 v = 2 ∧ qq 𝔾 v = 0) → rr x v ≤ 407980) := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  unfold rr rv capV
  rw [ite_eq_left ht, h]
  unfold kk at *
  rw [h] at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [capC, MarkedComparisons.capC, pay])

theorem rr_three (h : zz 𝔾 v = 3) : rr x v ≤ 540130 := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  unfold rr rv capV
  rw [ite_eq_left (tri_of_three S hv h), h]
  unfold kk at *
  rw [h] at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [capC, MarkedComparisons.capC, pay])

end

end ManyMates
