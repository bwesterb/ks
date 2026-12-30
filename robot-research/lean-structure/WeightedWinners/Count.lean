import WeightedWinners.Price

/-!
# At least 33, and what 33 looks like  (math-model 026)

The whole count for any set of treated rays: `total`.  Without treated rays it gives 026.
-/

open Classical TriangleRules

namespace WeightedWinners

open EndPrices
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- Number of shared rays with a property. -/
noncomputable def nS (G : SimpleGraph V) (P : V → Prop) : ℕ := (Finset.univ.filter fun v => IsShared G v ∧ P v).card

lemma nS_card (P : V → Prop) [DecidablePred fun v => IsShared G v ∧ P v] :
    nS G P = (Finset.univ.filter fun v => IsShared G v ∧ P v).card := by
  unfold nS; congr!

lemma nS_eq (P : V → Prop) [DecidablePred P] : nS G P = ∑ v with IsShared G v, if P v then 1 else 0 := by
  rw [← Finset.card_filter, Finset.filter_filter]; unfold nS; congr!

lemma sum_ind (P : V → Prop) [DecidablePred P] :
    ∑ v with IsShared G v, (if P v then (1:ℝ) else 0) = nS G P := by
  rw [nS_eq]; push_cast; rfl

namespace Bows
variable {s : ℕ} (S : Bows s G x)
include S

/-- The costs of the shared rays, by number of extra neighbours. -/
lemma shared_total {Tr : V → V → Prop} (hT : IsTreat G x Tr) :
    ∑ v with IsShared G v, cost G x Tr v ≤ 234944 * nS G (fun v => mm G v = 1) + 469888 * nS G (fun v => mm G v = 2) +
      437737 * nS G (Prot G) + 555942 * nS G (fun v => mm G v = 3 ∧ ¬Prot G v) + 622096 * nS G (fun v => mm G v = 4) := by
  refine (Finset.sum_le_sum fun v hv => S.cost_shared hT (Finset.mem_filter.1 hv).2).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ind]

/-- Numbers of shared rays. -/
lemma shared_counts :
    nS G (fun v => mm G v = 0) + nS G (fun v => mm G v = 1) + nS G (fun v => mm G v = 2) + nS G (Prot G) +
      nS G (fun v => mm G v = 3 ∧ ¬Prot G v) + nS G (fun v => mm G v = 4) = s ∧
    ∑ v with IsShared G v, mm G v = nS G (fun v => mm G v = 1) + 2 * nS G (fun v => mm G v = 2) + 3 * nS G (Prot G) +
      3 * nS G (fun v => mm G v = 3 ∧ ¬Prot G v) + 4 * nS G (fun v => mm G v = 4) ∧
    nS G (fun v => mm G v = 3 ∧ ¬Prot G v) ≤
      nS G (fun v => mm G v = 0) + nS G (fun v => mm G v = 1) + nS G (fun v => mm G v = 2) ∧
    nS G (fun v => mm G v = 4) ≤ ∑ v with ¬IsShared G v, (2 - mm G v) := by
  have k4 : ∀ v ∈ Finset.univ.filter (IsShared G), mm G v ≤ 4 := fun v hv => by
    have := S.kk_shared (Finset.mem_filter.1 hv).2
    unfold kk at this; omega
  refine ⟨?_, ?_, ?_, by rw [nS_card]; exact S.card_four⟩
  · refine Eq.trans ?_ S.card_shared
    rw [Finset.card_eq_sum_ones]
    simp only [nS_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := k4 v hv
    by_cases hp : Prot G v
    · simp [hp, hp.2.1]
    · simp only [hp, if_false, not_false_eq_true, and_true]
      interval_cases mm G v <;> rfl
  · simp only [nS_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := k4 v hv
    by_cases hp : Prot G v
    · simp [hp, hp.2.1]
    · simp only [hp, if_false, not_false_eq_true, and_true]
      interval_cases mm G v <;> rfl
  · have h : nS G (fun v => mm G v = 3 ∧ ¬Prot G v) ≤ nS G (fun v => mm G v ≤ 2) := by
      rw [nS_card, nS_card]; exact S.card_three
    refine h.trans (le_of_eq ?_)
    simp only [nS_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases Nat.lt_or_ge 2 (mm G v) with h | h
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · interval_cases mm G v <;> rfl

/-- The numbers of 026: `1 ≤ …` for the sum of the bounds, for any `E`, in `10⁻⁷`. -/
lemma total_plain : (10:ℝ) ^ 7 ≤ (33 - 2 * s) * 311050 +
      26507 * ((2 * numExtra G : ℕ) - (∑ v with IsShared G v, mm G v : ℕ) - 2 * (33 - 2 * s))
      + 34075 * (3 * nS G (Prot G)) - 129018 * (∑ v with ¬IsShared G v, (2 - mm G v) : ℕ) +
      (234944 * nS G (fun v => mm G v = 1) + 469888 * nS G (fun v => mm G v = 2) +
      437737 * nS G (Prot G) + 555942 * nS G (fun v => mm G v = 3 ∧ ¬Prot G v) + 622096 * nS G (fun v => mm G v = 4)) := by
  have hT : IsTreat G x (fun _ _ => False) := fun _ _ h => h.elim
  have h0 := S.cost_total fun _ _ => False
  have h1 := S.shared_total hT
  have h2 := Finset.sum_le_sum (s := Finset.univ.filter fun v => ¬IsShared G v) fun v hv => S.cost_private hT (Finset.mem_filter.1 hv).2
  have c0 : ∀ v, chosenBy G (fun _ _ => False) v = 0 := fun v => by simp [chosenBy]
  have t0 : ∀ v : V, ¬Treated (fun _ _ => False) v := fun v h => h.elim fun _ h => h
  simp only [c0, t0, if_false, Nat.cast_zero, mul_zero, sub_zero, add_zero] at h2
  have c25 : ((Finset.univ.filter fun v => ¬IsShared G v).card : ℝ) = 33 - 2 * s := by
    have : (Finset.univ.filter fun v => ¬IsShared G v).card + 2 * s = 33 := by convert S.card_private
    rw [eq_sub_iff_add_eq]; exact_mod_cast this
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const] at h2
  have e1 : (∑ v with ¬IsShared G v, (jj G v : ℝ)) = 3 * nS G (Prot G) := by
    have h := S.sum_jj
    have e : (Finset.univ.filter (Prot G)).card = nS G (Prot G) := by
      unfold nS; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
    rw [e] at h
    exact_mod_cast h
  have e2 : (∑ v with ¬IsShared G v, (mm G v : ℝ)) =
      ((2 * numExtra G : ℕ) : ℝ) - ((∑ v with IsShared G v, mm G v : ℕ) : ℝ) := by
    have h := S.sum_mm_split
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast h
  rw [e1, e2] at h2
  push_cast at *
  simp only [nsmul_eq_mul, c25] at h2
  push_cast at h2
  linarith

/-- **Five bow-ties**: at least 34. -/
theorem five (h5 : s = 5) : 34 ≤ numExtra G := by
  subst h5
  have h := S.total_plain
  obtain ⟨a1, a2, a3, a4⟩ := S.shared_counts
  rw [a2] at h
  have h : (10 ^ 7 : ℤ) ≤ (33 - 2 * 5) * 311050 + 26507 * ((2 * numExtra G : ℕ) - (nS G (fun v => mm G v = 1) +
      2 * nS G (fun v => mm G v = 2) + 3 * nS G (Prot G) +
      3 * nS G (fun v => mm G v = 3 ∧ ¬Prot G v) + 4 * nS G (fun v => mm G v = 4) : ℕ) - 2 * (33 - 2 * 5))
      + 34075 * (3 * nS G (Prot G)) - 129018 * (∑ v with ¬IsShared G v, (2 - mm G v) : ℕ) +
      (234944 * nS G (fun v => mm G v = 1) + 469888 * nS G (fun v => mm G v = 2) +
      437737 * nS G (Prot G) + 555942 * nS G (fun v => mm G v = 3 ∧ ¬Prot G v) + 622096 * nS G (fun v => mm G v = 4)) := by
    exact_mod_cast h
  omega

end Bows

namespace Sys
variable (S : Sys G x)
include S

lemma card_shared : (Finset.univ.filter (IsShared G)).card = 4 := Bows.card_shared S

lemma card_private : (Finset.univ.filter fun v => ¬IsShared G v).card = 25 := by
  have := Bows.card_private S; omega

lemma card_loose_bases : ((bases G).filter fun t => dd G t = 0).card = 3 := by
  have := Bows.card_loose_bases S; omega

/-- **026 for graphs**: at least 33, and at 33 the shared rays have 3, 3, 3, 3 or 3, 3, 3, 2 extra neighbours,
and every private ray at least two. -/
theorem thirtyThree : 33 ≤ numExtra G ∧ (numExtra G = 33 →
    (∀ v, ¬IsShared G v → 2 ≤ mm G v) ∧
    ((nS G (Prot G) = 4) ∨
      (nS G (Prot G) = 2 ∧ nS G (fun v => mm G v = 3 ∧ ¬Prot G v) = 1 ∧ nS G (fun v => mm G v = 2) = 1))) := by
  have h := Bows.total_plain S
  obtain ⟨a1, a2, a3, a4⟩ := S.shared_counts
  rw [a2] at h
  have h : (10 ^ 7 : ℤ) ≤ (33 - 2 * 4) * 311050 + 26507 * ((2 * numExtra G : ℕ) - (nS G (fun v => mm G v = 1) +
      2 * nS G (fun v => mm G v = 2) + 3 * nS G (Prot G) +
      3 * nS G (fun v => mm G v = 3 ∧ ¬Prot G v) + 4 * nS G (fun v => mm G v = 4) : ℕ) - 2 * (33 - 2 * 4))
      + 34075 * (3 * nS G (Prot G)) - 129018 * (∑ v with ¬IsShared G v, (2 - mm G v) : ℕ) +
      (234944 * nS G (fun v => mm G v = 1) + 469888 * nS G (fun v => mm G v = 2) +
      437737 * nS G (Prot G) + 555942 * nS G (fun v => mm G v = 3 ∧ ¬Prot G v) + 622096 * nS G (fun v => mm G v = 4)) := by
    exact_mod_cast h
  generalize hΔ : ∑ v with ¬IsShared G v, (2 - mm G v) = Δ at *
  generalize nS G (fun v => mm G v = 0) = n0 at *
  generalize nS G (fun v => mm G v = 1) = n1 at *
  generalize nS G (fun v => mm G v = 2) = n2 at *
  generalize nS G (Prot G) = np at *
  generalize nS G (fun v => mm G v = 3 ∧ ¬Prot G v) = nu at *
  generalize nS G (fun v => mm G v = 4) = n4 at *
  refine ⟨by omega, fun h33 => ⟨fun v hv => ?_, ?_⟩⟩
  · have : Δ = 0 := by omega
    rw [this] at hΔ
    have := (Finset.sum_eq_zero_iff.1 hΔ) v (by simpa using hv)
    omega
  · have b1 : np ≤ 4 := by omega
    have b2 : nu ≤ 2 := by omega
    have b3 : n4 ≤ 4 := by omega
    interval_cases np <;> interval_cases nu <;> interval_cases n4 <;> omega

end Sys

end WeightedWinners
