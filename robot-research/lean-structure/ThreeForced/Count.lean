import ThreeForced.Total

/-!
# Counting: 055d, section 4, up to the graph of the centres

`contacts_private`: the contact identity;  `count_main`: the inequality (4) of 055d, for any number `N` of bases and with the term in `U`.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeForced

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

variable {V : Type} [Fintype V] {x : V → E} {N : ℕ} {Z : Set V}

local notation "𝔾" => orthGraph x

/-- `z + 3 m + q` at a centre. -/
noncomputable def load (x : V → E) (v : V) : ℕ := zz (orthGraph x) v + 3 * mm (orthGraph x) v + qq (orthGraph x) v

theorem sum_qq : ∑ v, (qq 𝔾 v : ℝ) = ∑ v ∈ Sh 𝔾, (mm 𝔾 v : ℝ) := by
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

/-- **The contact identity** (055c, section 5): `∑ m` over the private rays, from the pairs of bases.  `N (N - 1) = 90` for ten bases. -/
theorem contacts_private (S : Bounded x N) : ∑ v with ¬IsShared 𝔾 v, (mm 𝔾 v : ℝ) =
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

/-- Each ray of `mid` belongs to a pair of centres with `k ≤ 2`, and to no other pair: a common perpendicular is unique. -/
theorem mid_le (S : Bounded x N) : (mid 𝔾).card ≤ (weak 𝔾).card.choose 2 := by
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

/-- The cost `T` of a centre after the transfers. -/
noncomputable def tv (x : V → E) (v : V) : ℝ :=
  capV x v + ((mm (orthGraph x) v : ℝ) - qq (orthGraph x) v) * pay (kk (orthGraph x) v)

/-- The cost `S` of 055d, section 4, without the 80000 for the type 00. -/
noncomputable def sv (x : V → E) (v : V) : ℝ :=
  tv x v - 44920 * load x v + if kk (orthGraph x) v ≤ 2 then 17160 else 0

/-- **(4) of 055d** with the term in `U`, for any number `N` of bases, `r` private rays, `w ≤ 7` centres and any upward closed property `F`
that all colourings have (057o, section 2, needs "both `x` and at least one `y`"). -/
theorem count_main_of (S : Bounded x N) {F : Set (Set V)} (hF : IsUpperSet F) (hG : Must 𝔾 (bases 𝔾) F) (H : PrivateTable) {r w : ℕ} (hr : numPrivate 𝔾 = r)
    (hw : (Sh 𝔾).card = w) (hw7 : w ≤ 7) :
    (10 : ℝ) ^ 7 ≤ 10 ^ 7 * PatternRule.dir.real (WinIn (bases 𝔾) x F) + 7875 * N + 289060 * r
      + 44920 * (2 * (N.choose 2 : ℝ) - 2 * w - 2 * r) - (2 * 44920 - 15850) * (untouched x (bases 𝔾) : ℝ) + ∑ v ∈ Sh 𝔾, sv x v := by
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
  have h1 := mid_le S
  have h2 : (weak 𝔾).card ≤ 7 := ((Finset.card_filter_le _ _).trans hw.le).trans hw7
  have h3 : (mid 𝔾).card ≤ 3 * (weak 𝔾).card := by
    generalize (weak 𝔾).card = n at *
    have : n.choose 2 ≤ 3 * n := by interval_cases n <;> decide
    omega
  have h4 : ((mid 𝔾).card : ℝ) ≤ 3 * (weak 𝔾).card := by exact_mod_cast h3
  have h5 : ∑ v ∈ Sh 𝔾, sv x v = ∑ v ∈ Sh 𝔾, capV x v + ∑ u ∈ Sh 𝔾, ((mm 𝔾 u : ℝ) - qq 𝔾 u) * pay (kk 𝔾 u)
      - 44920 * ∑ v ∈ Sh 𝔾, (load x v : ℝ) + 17160 * (weak 𝔾).card := by
    have : ∑ v ∈ Sh 𝔾, (if kk 𝔾 v ≤ 2 then (17160 : ℝ) else 0) = 17160 * (weak 𝔾).card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    unfold sv tv
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, this, ← Finset.mul_sum]
  rw [h5]
  linarith

theorem count_main (S : Bounded x N) (hG : ForcedSet 𝔾 (bases 𝔾) Z) (H : PrivateTable) {r w : ℕ} (hr : numPrivate 𝔾 = r)
    (hw : (Sh 𝔾).card = w) (hw7 : w ≤ 7) :
    (10 : ℝ) ^ 7 ≤ 10 ^ 7 * PatternRule.dir.real (AllWin (bases 𝔾) x Z) + 7875 * N + 289060 * r
      + 44920 * (2 * (N.choose 2 : ℝ) - 2 * w - 2 * r) - (2 * 44920 - 15850) * (untouched x (bases 𝔾) : ℝ) + ∑ v ∈ Sh 𝔾, sv x v :=
  count_main_of S isUpper_sub (must_iff.2 hG) H hr hw hw7

/-! ### The table of the maxima -/

section
variable (S : Bounded x N) {v : V} (hv : IsShared (orthGraph x) v)
include S hv

/-- Three centre mates: two of them in one base. -/
theorem tri_of_three (h : zz 𝔾 v = 3) : Tri x v := by
  obtain ⟨g⟩ := listing (x := x) v
  obtain ⟨a, b, hba, ha2, hab, htri, -⟩ := cost_centre S.rays S.flat hv g
  exact htri.1 (by omega)

theorem zz_le : zz 𝔾 v ≤ 4 := by have := S.kk_centre hv; unfold kk at this; omega

theorem sv_zero (h : zz 𝔾 v = 0) :
    sv x v ≤ 185440 ∧ (3 ≤ mm 𝔾 v → sv x v ≤ 139520) := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  have ht : ¬Tri x v := fun h' => by have := h'.two_le; omega
  unfold sv tv capV ManyMates.capV load
  rw [ite_eq_right (by omega), ite_eq_right ht, ite_eq_right (by omega), h]
  unfold kk at *
  rw [h] at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [capC, MarkedComparisons.capC, pay])

theorem sv_one (h : zz 𝔾 v = 1) : sv x v ≤ 217560 := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  have ht : ¬Tri x v := fun h' => by have := h'.two_le; omega
  unfold sv tv capV ManyMates.capV load
  rw [ite_eq_right (by omega), ite_eq_right ht, ite_eq_right (by omega), h]
  unfold kk at *
  rw [h] at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [capC, MarkedComparisons.capC, pay])

theorem sv_two (h : zz 𝔾 v = 2) : sv x v ≤ 303800 ∧ (Tri x v → sv x v ≤ 244150) := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  by_cases ht : Tri x v
  · refine (fun h => ⟨h.trans (by norm_num), fun _ => h⟩) ?_
    unfold sv tv capV ManyMates.capV load
    rw [ite_eq_right (by omega), ite_eq_left ht, h]
    unfold kk at *
    rw [h] at *
    generalize mm 𝔾 v = m at *
    generalize qq 𝔾 v = q at *
    have : m ≤ 4 := by omega
    have : q ≤ 4 := by omega
    interval_cases m <;> interval_cases q <;> first
      | omega
      | (norm_num [capC, MarkedComparisons.capC, pay])
  · refine ⟨?_, fun h => absurd h ht⟩
    unfold sv tv capV ManyMates.capV load
    rw [ite_eq_right (by omega), ite_eq_right ht, ite_eq_left h, h]
    unfold kk at *
    rw [h] at *
    generalize mm 𝔾 v = m at *
    generalize qq 𝔾 v = q at *
    have : m ≤ 4 := by omega
    have : q ≤ 4 := by omega
    interval_cases m <;> interval_cases q <;> first
      | omega
      | (norm_num [capC, MarkedComparisons.capC, pay])

theorem sv_three (h : zz 𝔾 v = 3) : sv x v ≤ 331380 := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  unfold sv tv capV ManyMates.capV load
  rw [ite_eq_right (by omega), ite_eq_left (tri_of_three S hv h), h]
  unfold kk at *
  rw [h] at *
  generalize mm 𝔾 v = m at *
  generalize qq 𝔾 v = q at *
  have : m ≤ 4 := by omega
  have : q ≤ 4 := by omega
  interval_cases m <;> interval_cases q <;> first
    | omega
    | (norm_num [capC, MarkedComparisons.capC, pay])

theorem sv_four (h : zz 𝔾 v = 4) : sv x v ≤ 434320 := by
  have hk := S.kk_centre hv
  have hq := qq_le (G := 𝔾) v
  unfold sv tv capV load
  rw [ite_eq_left h, h]
  unfold kk at *
  rw [h] at *
  have h1 : mm 𝔾 v = 0 := by omega
  have h2 : qq 𝔾 v = 0 := by omega
  rw [h1, h2]
  norm_num [pay]

end

end ThreeForced
