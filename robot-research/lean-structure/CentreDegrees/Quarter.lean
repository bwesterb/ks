import Mates.Quadrant
import NoFourfold.Circle
import TwoStars.Numbers
import WeightedWinners.Local

/-!
# Ordinary blockers in one quarter between the mates (math-model 011)

`j ≥ 1` blockers without weights in a common quarter: at most `A + (j - 1) B` with `A = 155524`, `B = 26240`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace CentreDegrees

open TriangleRules (E)
open StarBases TakeOver PatternRule Polygon Mates
open WeightedWinners

/-- **Lemma 4 of math-model 011 for one position**: `Mates.mates_le` without the last step.  `s a + s b` with `a` of
the lines in one pair of quarters between the mates and `b` in the other. -/
theorem stay_split {ι : Type} [Fintype ι] [DecidableEq ι] {a b c : E} (h : Frame a b c) {u : ι → E}
    (nu : ∀ j, ‖u j‖ = 1) (au : ∀ j, ⟪a, u j⟫_ℝ = 0) (J : Finset ι)
    (hJ : J = Finset.univ.filter fun j => 0 ≤ ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) :
    s J.card + s Jᶜ.card ≤ sh {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
      ∀ j, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
  -- the lines of the quadrants `b c > 0`, and the others
  let K : Bool → Finset ι := fun t => if t then J else Jᶜ
  have hK : ∀ t j, j ∈ K t → 0 ≤ sg t * (⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) := by
    intro t j hj
    cases t
    · have : j ∉ J := by simpa [K] using hj
      have : ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ < 0 := by simpa [hJ] using this
      simp only [sg]; norm_num; linarith
    · have : j ∈ J := by simpa [K] using hj
      have : 0 ≤ ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ := by simpa [hJ] using this
      simpa [sg] using this
  -- signs of `a`, of `b`, and of `b c`
  have sg0 : ∀ t, sg t ≠ 0 := fun t => by cases t <;> norm_num [sg]
  have nm : ∀ (t : Bool) (v : E), ‖v‖ = 1 → ‖sg t • v‖ = 1 := by
    intro t v hv; rw [norm_smul, hv]; cases t <;> norm_num [sg]
  let T : Bool × Bool × Bool → Set E :=
    fun e => Quad (sg e.1 • a) (sg e.2.1 • b) ((sg e.2.2 * sg e.2.1) • c) u (K e.2.2)
  have fr : ∀ e : Bool × Bool × Bool,
      Frame (sg e.1 • a) (sg e.2.1 • b) ((sg e.2.2 * sg e.2.1) • c) := by
    intro e
    refine ⟨nm _ _ h.na, nm _ _ h.nb, by rw [mul_smul]; exact nm _ _ (nm _ _ h.nc), ?_, ?_, ?_⟩ <;>
      simp [inner_smul_left, inner_smul_right, h.ab, h.ac, h.bc]
  have sqs : ∀ (t : Bool) (x : ℝ), (sg t * x) ^ 2 = x ^ 2 := fun t x => by
    linear_combination x ^ 2 * sg_sq t
  have low : ∀ e, s (K e.2.2).card / 4 ≤ sh (T e) := by
    intro e
    refine quad_ge (fr e) (fun j _ => nu j) (fun j _ => by simp [inner_smul_left, au j]) ?_
    intro j hj
    simp only [inner_smul_right]
    have := hK _ j hj
    linear_combination this + sg e.2.2 * (⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) * (- sg_sq e.2.1)
  have mT : ∀ e, MeasurableSet (T e) := by
    intro e
    have : MeasurableSet {p : E | ∀ j ∈ K e.2.2, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, sg e.1 • a⟫_ℝ ^ 2} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (by fun_prop) (by fun_prop)
    simp only [T, Quad]
    simp only [ofPred_and]
    exact ((measurable_side _).inter ((measurable_side _).inter (measurable_side _))).inter
      (((measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))).inter this)
  have sgn : ∀ (s t : Bool) (x : ℝ), 0 < sg s * x → 0 < sg t * x → s = t := by
    intro s t x h1 h2
    cases s <;> cases t <;> simp only [sg] at h1 h2 ⊢ <;> norm_num at h1 h2 <;> linarith
  have dT : Pairwise (Function.onFun Disjoint T) := by
    intro e e' hne
    refine disjoint_left.2 fun p h1 h2 => hne ?_
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := h1
    obtain ⟨⟨b1, b2, b3⟩, -⟩ := h2
    simp only [inner_smul_right] at a1 a2 a3 b1 b2 b3
    have e1 := sgn _ _ _ a1 b1
    have e2 := sgn _ _ _ a2 b2
    rw [e2, mul_assoc] at a3
    rw [mul_assoc] at b3
    exact Prod.ext e1 (Prod.ext e2 (sgn _ _ _ a3 b3))
  have sub : (⋃ e, T e) ⊆ {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
      ∀ j, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
    intro p hp
    obtain ⟨e, ⟨-, a2, a3⟩, ⟨b1, b2⟩, hj⟩ := mem_iUnion.1 hp
    simp only [inner_smul_right, mul_assoc, sqs] at a2 a3 b1 b2 hj
    refine ⟨⟨b1, b2⟩, fun j => ?_⟩
    by_cases hm : j ∈ K e.2.2
    · exact hj j hm
    -- a line of the other quadrants
    · have neg : sg e.2.2 * (⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) ≤ 0 := by
        by_cases hj0 : 0 ≤ ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ
        · have : e.2.2 = false := by
            cases h' : e.2.2
            · rfl
            · rw [h'] at hm; simp [K, hJ, hj0] at hm
          rw [this]; simp only [sg]; norm_num; exact hj0
        · have : e.2.2 = true := by
            cases h' : e.2.2
            · rw [h'] at hm; simp [K, hJ, not_le.1 hj0] at hm
            · rfl
          rw [this]; simp only [sg]; norm_num; linarith
      have pos : 0 < sg e.2.2 * (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) := by
        have := mul_pos a2 a3
        linear_combination this + sg e.2.2 * (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) * sg_sq e.2.1
      have n1 : ⟪u j, b⟫_ℝ ^ 2 + ⟪u j, c⟫_ℝ ^ 2 = 1 := by
        have := h.norm_sq (u j)
        rw [nu j, show ⟪u j, a⟫_ℝ = 0 by rw [real_inner_comm]; exact au j] at this
        linarith
      rw [norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p (u j),
        show ⟪u j, a⟫_ℝ = 0 by rw [real_inner_comm]; exact au j]
      have x : (⟪p, b⟫_ℝ * ⟪u j, b⟫_ℝ) * (⟪p, c⟫_ℝ * ⟪u j, c⟫_ℝ) ≤ 0 := by
        have h3 := mul_nonpos_of_nonneg_of_nonpos pos.le neg
        have h4 := sg_sq e.2.2
        have : (⟪p, b⟫_ℝ * ⟪u j, b⟫_ℝ) * (⟪p, c⟫_ℝ * ⟪u j, c⟫_ℝ) =
          sg e.2.2 * (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) * (sg e.2.2 * (⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ)) := by
          linear_combination (-(⟪p, b⟫_ℝ * ⟪u j, b⟫_ℝ) * (⟪p, c⟫_ℝ * ⟪u j, c⟫_ℝ)) * h4
        rw [this]; exact h3
      generalize ⟪p, a⟫_ℝ = X at *
      generalize ⟪p, b⟫_ℝ = Y at *
      generalize ⟪p, c⟫_ℝ = Z at *
      generalize ⟪u j, b⟫_ℝ = β at *
      generalize ⟪u j, c⟫_ℝ = γ at *
      have k1 : (X * 0 + Y * β + Z * γ) ^ 2 ≤ Y ^ 2 * β ^ 2 + Z ^ 2 * γ ^ 2 := by nlinarith
      by_cases hβ : β = 0
      · subst hβ; have : γ ^ 2 = 1 := by linarith
        rw [this] at k1; linarith
      · have : 0 < β ^ 2 := by positivity
        nlinarith [mul_pos this (sub_pos.2 b1), mul_nonneg (sq_nonneg γ) (sub_pos.2 b2).le]
  refine le_trans ?_ (sh_mono sub)
  have hsum : sh (⋃ e, T e) = ∑ e, sh (T e) := by
    unfold sh
    rw [measureReal_iUnion_fintype dT mT, Finset.sum_div]
  rw [hsum]
  refine le_trans ?_ (Finset.sum_le_sum fun e _ => low e)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, K, ite_true, Bool.false_eq_true, ite_false]
  linarith


/-- **`j ≥ 1` ordinary blockers in a closed quarter.** -/
theorem share_ordinary {n : ℕ} {a b c : E} (h : Frame a b c) (φ : ℝ) (Θ : Fin (n + 1) → ℝ) (hl : ∀ k, 0 ≤ Θ k - φ)
    (hu : ∀ k, Θ k - φ ≤ Real.pi / 2) :
    dir.real (WLoss a b c (fun _ : Fin 1 => φ) Θ fun _ => 1) ≤ (155524 + 26240 * n) / 10 ^ 7 := by
  have bb := inner_self_one h.nb
  have cc := inner_self_one h.nc
  have bc := h.bc
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  have ip : ∀ t t', ⟪at' b c t, at' b c t'⟫_ℝ = Real.cos (t - t') := fun t t' => by
    rw [inner_at, at', inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, bb, cc, bc, cb, Real.cos_sub]; ring
  have nm : ∀ t, ‖at' b c t‖ = 1 := fun t => norm_one (by rw [ip, sub_self, Real.cos_zero])
  have ao : ∀ t, ⟪a, at' b c t⟫_ℝ = 0 := fun t => by rw [inner_at, h.ab, h.ac]; ring
  have fr : Frame a (at' b c φ) (at' b c (φ + Real.pi / 2)) := ⟨h.na, nm _, nm _, ao _, ao _, by
    rw [ip, show φ - (φ + Real.pi / 2) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]⟩
  have m := stay_split fr (u := fun k => at' b c (Θ k)) (fun k => nm _) (fun k => ao _) Finset.univ (by
    symm; rw [Finset.filter_eq_self]
    intro k _
    rw [ip, ip, show Θ k - (φ + Real.pi / 2) = (Θ k - φ) - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    exact mul_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hl k, Real.pi_pos]) (hu k))
      (Real.sin_nonneg_of_nonneg_of_le_pi (hl k) (by linarith [hu k, Real.pi_pos])))
  rw [Finset.compl_univ, Finset.card_empty, Finset.card_univ, Fintype.card_fin, Mates.s_zero] at m
  set S := {p : E | (⟪p, at' b c φ⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, at' b c (φ + Real.pi / 2)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
      ∀ j : Fin (n + 1), ⟪p, at' b c (Θ j)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} with hS
  have mS : MeasurableSet S := by
    rw [hS, ofPred_and]
    refine (NoFourfold.measurable_Win a (at' b c φ) (at' b c (φ + Real.pi / 2))).inter ?_
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
  have w := sh_mono (A := WLoss a b c (fun _ : Fin 1 => φ) Θ (fun _ => 1) ∪ S)
    (B := NoFourfold.Win a (at' b c φ) (at' b c (φ + Real.pi / 2))) (by
      rintro p (⟨⟨_, hp⟩, -⟩ | hp)
      · exact hp
      · exact hp.1)
  rw [sh_union (disjoint_left.2 fun p h1 h2 => by
      obtain ⟨-, k, hk⟩ := h1
      rw [one_pow, one_mul] at hk
      exact lt_asymm hk (h2.2 k)) mS, NoFourfold.sh_Win fr] at w
  rw [dir_real]
  have := (TwoStars.s_steps (n + 1)).2
  push_cast at this
  linarith

end CentreDegrees
