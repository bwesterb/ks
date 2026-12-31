import TwentyFiveExtra.Ring
import TwentyFiveExtra.Statement
import BlockedCandidates.Rebate

/-!
# The new cost of a ring of five rays in inequality (2)

`five_in_cap`: section 4 for vectors of any length.  `keep_five`: for a ring of five rays in a list of bases.  The two theorems after it repeat `second_drop` and `second_of` of
`BlockedCandidates.Rebate` with this cost.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace TwentyFiveExtra

open TriangleRules PatternRule

theorem five_in_cap : FiveInCap := by
  intro x h0 ho
  have n : ∀ i, 0 < ‖x i‖ := fun i => norm_pos_iff.2 (h0 i)
  have := five_unit (x := fun i => ‖x i‖⁻¹ • x i) (fun i => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (n i).ne'])
    (fun i => by rw [real_inner_smul_left, real_inner_smul_right, ho i, mul_zero, mul_zero])
  refine (measureReal_mono (fun p hp i => ?_)).trans this
  have h := hp i
  have q : (0:ℝ) < ‖x i‖ ^ 2 := by have := n i; positivity
  unfold TwoAverages.Cand
  rw [real_inner_smul_right, mul_pow, inv_pow]
  rw [← lt_div_iff₀ q] at h
  calc ‖p‖ ^ 2 < _ := h
    _ = _ := by ring

end TwentyFiveExtra

namespace BlockedCandidates

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget SharedOnce
open TwoAverages (Cand measurable_cand)
open Turns (nx nx_norm nx_zero)
open ReflectedRepairs (ex cm)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

omit [Fintype V] in
/-- A ring of five rays of the list. -/
lemma keep_five (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {R : Finset V} (hR : R ∈ OddCycles.oddRings T) (h5 : R.card = 5) : dir.real (OddCycles.keep x R) ≤ 0.00805 := by
  obtain ⟨-, k, B, v, hB, e⟩ := Finset.mem_filter.1 hR
  have : NeZero k := ⟨by have := hB.one_lt; omega⟩
  have k5 : k = 5 := by
    have : R = Finset.univ.image v := by ext u; rw [e]; simp [eq_comm]
    rw [this, Finset.card_image_of_injective _ hB.rays_inj, Finset.card_univ, ZMod.card] at h5; exact h5
  subst k5
  have := TwentyFiveExtra.five_unit (x := fun i : Fin 5 => nx x (v i)) (fun i => nx_norm hx.ne_zero _) (fun i => nx_zero (by
    refine ((hT _ (hB.mem i)).isClique (hB.left i) (hB.right i) (hB.rays_inj.ne fun h => ?_)).2
    have h1 : (1 : ZMod 5) = 0 := add_left_cancel (a := (i : ZMod 5)) (h.symm.trans (add_zero (M := ZMod 5) i).symm)
    exact absurd h1 (by decide)))
  refine (measureReal_mono fun p hp i => ?_).trans this
  exact hp _ ((e _).2 ⟨i, rfl⟩)

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T)
include hx hT hF

/-- The mean of the second experiment. -/
theorem second_drop_rings (unc : GraphUncolourable G T) : 2 - (2 * 0.00805 * {R ∈ OddCycles.oddRings T | R.card = 5}.card + 2 * 0.014509 * {R ∈ OddCycles.oddRings T | R.card ≠ 5}.card) ≤
    ∑ v with Shared T v, ∫ p, dF G T x v p ∂dir + ∑ v with Covered T v ∧ ¬Shared T v, ∫ p, prF G T x v p ∂dir := by
  have hr := rays_of hx
  have hB := basesOf hx hT
  have hL := linear_of_embedding hx hT
  have i1 := fun v (hv : v ∈ Finset.univ.filter (Shared T)) => (dF_mean (G := G) hx hT (Finset.mem_filter.1 hv).2).1
  have i2 := fun v (hv : v ∈ Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) =>
    (mean_private (G := G) hx hT (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hv).2.2).1
  rw [← integral_finsetSum _ i1, ← integral_finsetSum _ i2, ← integral_add (integrable_finsetSum _ i1) (integrable_finsetSum _ i2)]
  have c : ∫ p, (2 - ∑ R ∈ OddCycles.oddRings T, 2 * (OddCycles.keep x R).indicator (1 : E → ℝ) p) ∂dir =
      2 - ∑ R ∈ OddCycles.oddRings T, 2 * dir.real (OddCycles.keep x R) := by
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2),
      integral_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun R _ => ?_
      rw [integral_const_mul, integral_indicator_one (OddCycles.measurable_keep R)]
  have low : 2 - (2 * 0.00805 * ({R ∈ OddCycles.oddRings T | R.card = 5}.card : ℝ) + 2 * 0.014509 * ({R ∈ OddCycles.oddRings T | R.card ≠ 5}.card : ℝ)) ≤
      2 - ∑ R ∈ OddCycles.oddRings T, 2 * dir.real (OddCycles.keep x R) := by
    have h1 := Finset.sum_le_card_nsmul {R ∈ OddCycles.oddRings T | R.card = 5} (fun R => 2 * dir.real (OddCycles.keep x R)) (2 * 0.00805) fun R hR => by
      have := keep_five hr hB (Finset.mem_filter.1 hR).1 (Finset.mem_filter.1 hR).2; linarith
    have h2 := Finset.sum_le_card_nsmul {R ∈ OddCycles.oddRings T | R.card ≠ 5} (fun R => 2 * dir.real (OddCycles.keep x R)) (2 * 0.014509) fun R hR => by
      have := OddCycles.keep_le hr hB (Finset.mem_filter.1 hR).1; have := OddCycles.share_num.1; linarith
    rw [nsmul_eq_mul] at h1 h2
    rw [← Finset.sum_filter_add_sum_filter_not (OddCycles.oddRings T) fun R => R.card = 5]
    linarith
  refine low.trans ?_
  rw [← c]
  refine integral_mono_ae ((integrable_const _).sub (integrable_finsetSum _ fun R _ => (ind (OddCycles.measurable_keep R)).const_mul 2))
    ((integrable_finsetSum _ i1).add (integrable_finsetSum _ i2)) ?_
  filter_upwards [TwoAverages.no_ties hr] with p hp
  obtain ⟨h1, h2⟩ := drop_point hx hT hF unc hp
  have pos : ∀ R ∈ OddCycles.oddRings T, 0 ≤ 2 * (OddCycles.keep x R).indicator (1 : E → ℝ) p := fun R _ =>
    mul_nonneg zero_le_two (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases h : ∀ R ∈ OddCycles.oddRings T, p ∉ OddCycles.keep x R
  · exact (sub_le_self _ (Finset.sum_nonneg pos)).trans (h2 h)
  · push Not at h
    obtain ⟨R, hR, hp⟩ := h
    have := Finset.single_le_sum pos hR
    rw [Set.indicator_of_mem hp] at this
    simp only [Pi.one_apply] at this
    refine le_trans ?_ h1
    linarith

end

/-- **Inequality (2)** with the new cost of the rings of five rays. -/
theorem second_rings (hS : SavingsTable) {B : ℝ} (hB : PairedMarks B) {r : ℕ} (hr : B + 2 * r ≤ 2 * 122963) : TwentyFiveExtra.SecondWithRings r := by
  intro V _ x G T hx hT hF unc a b hab hm hm'
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have h := all_costs hS hx hT hF a b hab hm hm' true
  have c := SinksCandidates.cover_sink (pos_of hx) hT unc
  have c1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, ReflectedRepairs.mass (SinksCandidates.StarS G T x v) := by
    unfold ReflectedRepairs.mass; rw [← Finset.mul_sum]; linarith
  rw [ReflectedRepairs.sum_split] at c1
  have d := second_drop_rings hx hT hF unc
  have m := centres_mean (G := G) hx hT hF hB (by rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
  have ep : (Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) = ReflectedRepairs.priv T := by ext v; simp [ReflectedRepairs.priv]
  rw [ep] at d
  have ec : ∑ v ∈ ReflectedRepairs.priv T, SinksCandidates.cc G T x v = 10 ^ 7 / 2 * ∑ v ∈ ReflectedRepairs.priv T, ∫ p, prF G T x v p ∂dir := by
    unfold SinksCandidates.cc; rw [Finset.mul_sum]
  have p4 : ∑ v with Shared T v, (ex G T v * TwoAverages.h0 + FlatBudget.Z T v * 0.0245926) ≤
      2 / 10 ^ 7 * ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [ReflectedRepairs.Z_eq (hab v (Finset.mem_filter.1 hv).2).1]
    have hh := mul_le_mul_of_nonneg_left (abs_le.1 TwoAverages.h0_num).2 (Nat.cast_nonneg (ex G T v) : (0:ℝ) ≤ _)
    push_cast
    norm_num at hh ⊢
    linarith
  have hc : (0:ℝ) ≤ capped G T := Nat.cast_nonneg _
  have q : (capped G T : ℝ) * (2 * r / 10 ^ 7) ≤ capped G T * (0.0245926 - B / 10 ^ 7) := by
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [div_le_iff₀ (by norm_num), sub_mul, div_mul_cancel₀ _ (by norm_num)]; norm_num; linarith
  have s1 : 17 * ∑ v ∈ ReflectedRepairs.priv T, pr true (ex G T v) =
      25 * 145450 * ∑ v ∈ ReflectedRepairs.priv T, (ex G T v : ℝ) - 63500 * ReflectedRepairs.surplus G T := by
    unfold ReflectedRepairs.surplus pr; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [if_true]; ring
  have s2 : 17 * ∑ v ∈ ReflectedRepairs.priv T, cost true G T x v = 17 * ∑ v ∈ ReflectedRepairs.priv T, ReflectedRepairs.mass (SinksCandidates.StarS G T x v) +
      8 * ∑ v ∈ ReflectedRepairs.priv T, SinksCandidates.cc G T x v := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [cost, if_true]; ring
  have o0 : (0:ℝ) ≤ ({R ∈ OddCycles.oddRings T | R.card = 5}.card : ℝ) := Nat.cast_nonneg _
  have o1 : (0:ℝ) ≤ ({R ∈ OddCycles.oddRings T | R.card ≠ 5}.card : ℝ) := Nat.cast_nonneg _
  have : (25 * 10 ^ 7 + 63500 * ReflectedRepairs.surplus G T + 17 * ∑ t ∈ T, (saving true G T t : ℝ) + 8 * r * capped G T) ≤
      25 * 145450 * ∑ v ∈ ReflectedRepairs.priv T, (ex G T v : ℝ) + 17 * ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) +
        8 * ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) + 
        8 * 80500 * ({R ∈ OddCycles.oddRings T | R.card = 5}.card : ℝ) + 25 * 46429 * ({R ∈ OddCycles.oddRings T | R.card ≠ 5}.card : ℝ) := by
    generalize (capped G T : ℝ) * (0.0245926 - B / 10 ^ 7) = X at *
    have q' : (r : ℝ) * capped G T ≤ 10 ^ 7 / 2 * X := by
      have e : (capped G T : ℝ) * (2 * r / 10 ^ 7) = 2 / 10 ^ 7 * (r * capped G T) := by ring
      rw [e] at q; norm_num at q ⊢; linarith
    norm_num at d m p4 q' ⊢
    nlinarith [h, c1, s1, s2, ec]
  exact_mod_cast this

end BlockedCandidates
