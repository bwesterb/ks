import ManyMates.Main
import HigherCounts.Prices

/-!
# The correction, split over the ends of the extra pairs, for any set `sat` of centres with the additional correction

From `ManyMates.Split`, where `sat` is `k = 4`; the proofs are the same.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace HigherCounts

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates total_raw bound ExtraPairs contacts_at untouched_eq
open SharedWinner (basesAt)
open EndPrices
open ManyMates hiding dv dv_mixed dv_pair sum_dv_le contacts_at untouched_eq Flat11

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- With the choices of 040d it is the bound of that text. -/
theorem price_iff {a b m : ℕ} {s : Fin m → Bool} {r cap : ℝ} :
    ManyMates.CentreBound a b s r cap ↔ CentrePrice a b s (decide (a + b + m + cnt s = 4)) (fun i => if s i then 1 else 1 / r) cap := Iff.rfl

/-- What `v` deducts for its extra neighbour `u`. -/
noncomputable def dv (x : V → E) (sat : V → Prop) (v u : V) : ℝ :=
  if IsShared (orthGraph x) v then
    (if IsShared (orthGraph x) u then 1640 else 820) * sd x v u
      + if sat v ∧ ¬IsShared (orthGraph x) u then max 0 (1312 * sm x v u - 525) else 0
  else if IsShared (orthGraph x) u ∧ sat u then -(2625 * sm x v u) else 0

/-- A centre and a private ray. -/
theorem dv_mixed {sat : V → Prop} (hf : Flat 𝔾) {v u : V} (hv : IsShared 𝔾 v) (hu : ¬IsShared 𝔾 u) :
    dv x sat v u + dv x sat u v ≤ 13125 / 8 * psi x v u := by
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
theorem dv_pair {sat : V → Prop} (hf : Flat 𝔾) (v u : V) : dv x sat v u + dv x sat u v ≤ 13125 / 8 * psi x v u := by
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

/-- **All deductions together** are covered by the correction. -/
theorem sum_dv_le (sat : V → Prop) (hx : BowTies.IsRays x) (hf : Flat 𝔾) :
    ∑ v, ∑ u ∈ partners 𝔾 v, dv x sat v u ≤ 3000 * ∑ v, corr x (bases 𝔾) v := by
  have h1 := pair_sum (x := x) (F := fun v u => dv x sat v u - 13125 / 16 * psi x v u) (fun v u => by
    have := dv_pair (sat := sat) hf v u
    have := psi_comm (x := x) v u
    linarith)
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => corr_ge hx v
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1 h2
  linarith

end HigherCounts
