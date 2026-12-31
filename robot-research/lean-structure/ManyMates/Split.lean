import ManyMates.Flat
import ManyMates.Harmonic

/-!
# The correction, split over the extra pairs and their two ends: section 1

`dv x v u`: what the ray `v` deducts for its extra neighbour `u`; it can be negative (a private ray next to a centre with
`k = 4` pays `2625 Y`).  `sum_dv_le`: all deductions together are at most `3000` times the correction.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ManyMates

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq
open SharedWinner (basesAt)
open EndPrices

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem conH_eq (h0 : ∀ v, x v ≠ 0) (g : Finset V → Finset V → V → V → ℝ) (v : V) :
    conH x (bases 𝔾) g v = ∑ B ∈ basesAt (bases 𝔾) v, ∑ u with (𝔾).Adj v u,
      ∑ C ∈ bases 𝔾 with Disjoint B C ∧ u ∈ C, g B C v u := by
  unfold conH
  refine Finset.sum_congr (by ext; simp [basesAt]) fun B _ => ?_
  have e : ∀ C ∈ bases 𝔾, (∑ u ∈ C with ⟪x v, x u⟫_ℝ = 0, g B C v u) =
      ∑ u with (𝔾).Adj v u, if u ∈ C then g B C v u else 0 := by
    intro C _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by rintro rfl; exact h0 _ (inner_self_eq_zero.1 h2), h2⟩, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.2⟩
  rw [Finset.sum_congr rfl fun C hC => e C (Finset.mem_filter.1 hC).1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_filter, Finset.filter_filter]

/-- `∑ (X_B - Y_C)²` over the bases `B` through `v` and `C` through `u`. -/
noncomputable def psi (x : V → E) (v u : V) : ℝ :=
  ∑ B ∈ basesAt (bases (orthGraph x)) v, ∑ C ∈ basesAt (bases (orthGraph x)) u, (Fend x B v u - Fend x C u v) ^ 2

omit [Fintype V] in
theorem psi_comm [Fintype V] (v u : V) : psi x v u = psi x u v := by
  unfold psi; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The part of the correction at `v` that belongs to extra pairs; the contacts of centres in a common base are dropped. -/
theorem corr_ge (hx : BowTies.IsRays x) (v : V) :
    35 / 128 * ∑ u ∈ partners 𝔾 v, psi x v u ≤ corr x (bases 𝔾) v := by
  rw [corr, conH_eq hx.ne_zero, Finset.mul_sum]
  have : ∀ u ∈ partners 𝔾 v, 35 / 128 * psi x v u = ∑ B ∈ basesAt (bases 𝔾) v,
      ∑ C ∈ bases 𝔾 with Disjoint B C ∧ u ∈ C, sqd x B C v u := by
    intro u hu
    have h := mem_par.1 hu
    have h2 := (partner_iff.1 h).2
    unfold psi; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨b1, b2⟩ := mem_basesAt.1 hB
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    rw [mem_basesAt, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h3⟩
      exact ⟨h1, disj hx h.1 b1 h1 b2 h3 (fun hu => h2 ⟨B, b1, b2, hu⟩) fun hv' => h2 ⟨C, h1, hv', h3⟩, h3⟩
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_le_sum fun B _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ =>
    Finset.sum_nonneg fun C _ => by unfold sqd; positivity
  intro u hu
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_par.1 hu).1⟩

/-- `X₁ + X₂`. -/
noncomputable def sm (x : V → E) (v u : V) : ℝ := ∑ B ∈ basesAt (bases (orthGraph x)) v, Fend x B v u

/-- `(X₁ - X₂)²`. -/
noncomputable def sd (x : V → E) (v u : V) : ℝ :=
  2 * ∑ B ∈ basesAt (bases (orthGraph x)) v, Fend x B v u ^ 2 - sm x v u ^ 2

/-- What `v` deducts for its extra neighbour `u`. -/
noncomputable def dv (x : V → E) (v u : V) : ℝ :=
  if IsShared (orthGraph x) v then
    (if IsShared (orthGraph x) u then 1640 else 820) * sd x v u
      + if kk (orthGraph x) v = 4 ∧ ¬IsShared (orthGraph x) u then max 0 (1312 * sm x v u - 525) else 0
  else if IsShared (orthGraph x) u ∧ kk (orthGraph x) u = 4 then -(2625 * sm x v u) else 0

omit [Fintype V] in
theorem Fend_nonneg (B : Finset V) (v u : V) : 0 ≤ Fend x B v u := by
  unfold Fend; exact div_nonneg (Finset.sum_nonneg fun _ _ => Turns.cosTwoSq_nonneg _ _) (by norm_num)

theorem sm_nonneg (v u : V) : 0 ≤ sm x v u := Finset.sum_nonneg fun _ _ => Fend_nonneg _ _ _

theorem two_bases (hf : Flat 𝔾) {v : V} (hv : IsShared 𝔾 v) : ∃ A B, A ≠ B ∧ basesAt (bases 𝔾) v = {A, B} := by
  have h2 : numBases 𝔾 v = 2 := by rw [numBases_eq hf, ite_eq_left hv]
  exact Finset.card_eq_two.1 h2

theorem one_base (hf : Flat 𝔾) {v : V} (hv : ¬IsShared 𝔾 v) : ∃ A, basesAt (bases 𝔾) v = {A} := by
  have h2 : numBases 𝔾 v = 1 := by rw [numBases_eq hf, ite_eq_right hv]
  exact Finset.card_eq_one.1 h2

/-- A centre and a private ray. -/
theorem dv_mixed (hf : Flat 𝔾) {v u : V} (hv : IsShared 𝔾 v) (hu : ¬IsShared 𝔾 u) :
    dv x v u + dv x u v ≤ 13125 / 8 * psi x v u := by
  obtain ⟨A, B, hAB, hE⟩ := two_bases hf hv
  obtain ⟨C, hC⟩ := one_base hf hu
  have sX : 0 ≤ sm x v u := sm_nonneg v u
  have sY : 0 ≤ sm x u v := sm_nonneg u v
  simp only [dv, hv, hu, ite_true, ite_false, true_and, and_true, not_false_eq_true]
  unfold sd psi
  simp only [sm, hE, hC, Finset.sum_pair hAB, Finset.sum_singleton] at *
  generalize Fend x A v u = p at *
  generalize Fend x B v u = q at *
  generalize Fend x C u v = y at *
  split_ifs with hk
  · rcases le_total 0 (1312 * (p + q) - 525) with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (p + q - 2 * y - 4 / 5), sq_nonneg (p - q)]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (p + q - 2 * y), sq_nonneg (p - q)]
  · nlinarith [sq_nonneg (p + q - 2 * y), sq_nonneg (p - q)]

/-- **The two ends of an extra pair together.** -/
theorem dv_pair (hf : Flat 𝔾) (v u : V) : dv x v u + dv x u v ≤ 13125 / 8 * psi x v u := by
  have p0 : 0 ≤ psi x v u := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hv : IsShared 𝔾 v <;> by_cases hu : IsShared 𝔾 u
  · obtain ⟨A, B, hAB, hE⟩ := two_bases hf hv
    obtain ⟨C, D, hCD, hF⟩ := two_bases hf hu
    simp only [dv, hv, hu, ite_true, not_true, and_false, ite_false, add_zero]
    unfold sd psi
    simp only [sm, hE, hF, Finset.sum_pair hAB, Finset.sum_pair hCD]
    nlinarith [sq_nonneg (Fend x A v u + Fend x B v u - Fend x C u v - Fend x D u v),
      sq_nonneg (Fend x A v u - Fend x B v u), sq_nonneg (Fend x C u v - Fend x D u v)]
  · exact dv_mixed hf hv hu
  · rw [add_comm, psi_comm]; exact dv_mixed hf hu hv
  · simp only [dv, hv, hu, ite_false, false_and, add_zero]; linarith

theorem pair_sum {F : V → V → ℝ} (hF : ∀ v u, F v u + F u v ≤ 0) : ∑ v, ∑ u ∈ partners 𝔾 v, F v u ≤ 0 := by
  have e : ∑ v, ∑ u ∈ partners 𝔾 v, F v u = ∑ v, ∑ u, if Partner 𝔾 v u then F v u else 0 :=
    Finset.sum_congr rfl fun v _ => by rw [partners, Finset.sum_filter]
  have h2 : ∑ v, ∑ u, (if Partner 𝔾 v u then F v u else 0) = ∑ v, ∑ u, if Partner 𝔾 v u then F u v else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
      if_congr ⟨partner_symm, partner_symm⟩ rfl rfl
  have h3 : ∑ v, ∑ u, (if Partner 𝔾 v u then F v u else 0) + ∑ v, ∑ u, (if Partner 𝔾 v u then F u v else 0) ≤ 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun v _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun u _ => ?_
    split_ifs
    · exact hF v u
    · simp
  rw [e]; linarith

/-- **All deductions together** are covered by the correction. -/
theorem sum_dv_le (hx : BowTies.IsRays x) (hf : Flat 𝔾) :
    ∑ v, ∑ u ∈ partners 𝔾 v, dv x v u ≤ 3000 * ∑ v, corr x (bases 𝔾) v := by
  have h1 := pair_sum (x := x) (F := fun v u => dv x v u - 13125 / 16 * psi x v u) (fun v u => by
    have := dv_pair hf v u
    have := psi_comm (x := x) v u
    linarith)
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => corr_ge hx v
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1 h2
  linarith

end ManyMates
