import SixCycles.Local
import SinksCandidates.Sums

/-!
# The two inequalities with the new costs (046c, section 1)

`local_savings`: `U′` at any of the centres where it is allowed.  `saving_bounds`: (1), `Δ ≤ X` and `17 Δ ≤ Y`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace SixCycles

open Classical TriangleRules ReflectedRepairs SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule
open SharedOnce (numEnds room prF shF)

theorem turn_well_defined : TurnWellDefined := fun x G T hx hT hF v y z h => by
  have c2 : (through T v).card = 2 := by
    obtain ⟨s, hs, t, ht, st, -⟩ := h
    refine le_antisymm (hF v) ?_
    rw [← Finset.card_pair st]
    exact Finset.card_le_card fun r hr => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption
  exact turn_eq (pos_of hx) hT c2 h

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) {a b : V → ℕ}
  (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) {u : V → ℝ} (hu : CentreCosts G T x a b u)
include hx hT hab hu

/-- The centres pay for themselves and for the requests. -/
lemma centres_pay : ∑ v with Shared T v, mass (StarS G T x v) + ∑ t ∈ T, need G T x t ≤ ∑ v with Shared T v, u v := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have p3 : ∑ t ∈ T, need G T x t ≤ ∑ v with Shared T v, ∑ s ∈ through T v, need G T x s / 2 := by
    rw [sum_swap (T := T) (Shared T) fun _ s => need G T x s / 2]
    exact Finset.sum_le_sum fun t ht => need_two hT ht
  refine (add_le_add le_rfl p3).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  have sv := (Finset.mem_filter.1 hv).2
  obtain ⟨ty, hle⟩ := hab v sv
  obtain ⟨s, t, hst, e, e1, e2⟩ := of_type ty
  rw [e, Finset.sum_pair hst]
  have e0 : ex G T v = (ext G T v).card := rfl
  rcases hu v sv with h | ⟨el, h⟩
  · have := centre_pay reflection_estimates hP hT hL hst e (table two_centre_bounds hP hT hL hst e)
    rw [e1, e2] at this
    unfold ups at this
    rw [max_eq_left hle, min_eq_right hle] at this
    have sb : mass (StarS G T x v) ≤ mass (Star G T x v) := mass_mono (star_sub hT hL v)
    rw [h, e0]; linarith
  · have := centre_new hP hT hL hst e (by rw [e1, e2, max_eq_left hle, min_eq_right hle]; exact el)
    rw [e1, e2, max_eq_left hle, min_eq_right hle] at this
    rw [h, e0]; linarith

include unc in
theorem first_real : (10:ℝ) ^ 7 ≤ ∑ v ∈ priv T, pay (ex G T v) + ∑ v with Shared T v, u v := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have h := cover_sink hP hT unc
  have h1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (StarS G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [sum_split] at h1
  have p1 : ∑ v ∈ priv T, mass (StarS G T x v) ≤ ∑ v ∈ priv T, pay (ex G T v) + ∑ t ∈ T, need G T x t := by
    rw [sum_priv, sum_priv, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => (Finset.sum_le_sum fun v _ => ?_).trans (base_pay reflection_estimates hP hT hL ht)
    exact mass_mono (star_sub hT hL v)
  have := centres_pay hx hT hab hu
  linarith

include hF unc in
theorem second_real : 25 * 10 ^ 7 ≤ ∑ v ∈ priv T, payJ (ex G T v) +
      ∑ v with Shared T v, (17 * u v + 8 * (446582 * ex G T v + 122963 * (a v + b v))) + 25 * 46429 * (OddCycles.oddRings T).card := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have h := cover_sink hP hT unc
  have h1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (StarS G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [sum_split] at h1
  have d := SharedOnce.second hx hT hF unc
  have ep : (Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) = priv T := by ext v; simp [priv]
  rw [ep] at d
  have ec : ∑ v ∈ priv T, cc G T x v = 10 ^ 7 / 2 * ∑ v ∈ priv T, ∫ p, prF G T x v p ∂dir := by
    unfold cc; rw [Finset.mul_sum]
  have p1 : ∑ v ∈ priv T, (17 * mass (StarS G T x v) + 8 * cc G T x v) ≤ ∑ v ∈ priv T, payJ (ex G T v) + 17 * ∑ t ∈ T, need G T x t := by
    rw [sum_priv, sum_priv, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht => baseJ hx hT ht
  have p2 := centres_pay hx hT hab hu
  have p4 : 10 ^ 7 / 2 * ∑ v with Shared T v, ∫ p, shF G T x v p ∂dir ≤
      ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hs := (Finset.mem_filter.1 hv).2
    have m := (SharedOnce.mean_shared hx hT hL hs).2
    rw [← SharedOnce.card_ext, Z_eq (hab v hs).1] at m
    have e : ex G T v = (ext G T v).card := rfl
    rw [e]
    have hh := mul_le_mul_of_nonneg_left (abs_le.1 TwoAverages.h0_num).2 (Nat.cast_nonneg (ext G T v).card : (0:ℝ) ≤ _)
    have p : (0:ℝ) ≤ (ext G T v).card := Nat.cast_nonneg _
    push_cast at m
    norm_num at hh m ⊢
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at p1 p4 ⊢
  have o0 : (0:ℝ) ≤ (OddCycles.oddRings T).card := Nat.cast_nonneg _
  linarith

/-- **(1)**. -/
theorem bounds (hF : Flat T) (unc : GraphUncolourable G T) (hp : ∀ v ∈ priv T, 1 ≤ ex G T v) :
    ∑ v with Shared T v, slack G T a b u v ≤ capX G T ∧ 17 * ∑ v with Shared T v, slack G T a b u v ≤ capY G T := by
  have h1 := first_real hx hT unc hab hu
  have h2 := second_real hx hT hF unc hab hu
  have z := sum_types hab
  have r := sum_room hT hab
  have s1 := Finset.sum_le_sum fun v (hv : v ∈ priv T) => payF (t := 71000) (by norm_num) le_rfl (hp v hv)
  have s2 := Finset.sum_le_sum fun v (hv : v ∈ priv T) => payJF (t := 48280) (by norm_num) le_rfl (hp v hv)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, private_sum] at s1
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, private_sum] at s2
  have e : ∑ v with Shared T v, slack G T a b u v = 155524 * numEnds G T + 311048 * numPairs T + 79420 * room T - ∑ v with Shared T v, u v := by
    unfold slack
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, r,
      Finset.sum_congr rfl fun v _ => add_assoc (ex G T v : ℝ) (a v) (b v), Finset.sum_add_distrib, z, ← ends_sum]
    ring
  have e2 : ∑ v with Shared T v, (17 * u v + 8 * (446582 * (ex G T v : ℝ) + 122963 * (a v + b v))) =
      17 * ∑ v with Shared T v, u v + 8 * (446582 * numEnds G T + 122963 * (2 * numPairs T)) := by
    rw [← z, ends_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [e2] at h2
  rw [e]
  unfold capX capY
  constructor <;> linarith

end

theorem local_savings : LocalSavings := by
  intro V _ x G T hx hT hF unc a b hab u hu
  have h1 := first_real hx hT unc hab hu
  have h2 := second_real hx hT hF unc hab hu
  rw [sum_pay] at h1
  rw [sum_payJ] at h2
  constructor <;> linarith

theorem saving_bounds : SavingBounds := fun _ _ _ hx hT hF unc hp _ _ hab _ hu => bounds hx hT hab hu hF unc hp

end SixCycles
