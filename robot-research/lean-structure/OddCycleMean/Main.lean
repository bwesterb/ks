import OddCycleMean.Check

/-!
# Main theorems (math-model 052c)

No named hypothesis and no external computation: the finite check is `check1`, `check2` in `Eval.lean`, done by the kernel.
For the number of odd holes, `HolesDecide` (from the strong perfect graph theorem) is needed for large systems only; small systems (`OddHoles.Small`) need nothing.
-/

open MeasureTheory Set TriangleRules Classical
open Polygon StarBases PatternRule OddHoles
open scoped InnerProductSpace

namespace OddCycleMean
variable {V : Type} {x : V → E}

/-- **Theorem (1).**  Every finite set of rays with an odd cycle of right angles has mean least squared cosine at most `F₀`. -/
theorem odd_cycle_mean {C : Finset V} (h0 : ∀ v ∈ C, x v ≠ 0) (hC : HasOddCycle x C) : ∫ p, leastOn x C p ∂dir ≤ basisMean :=
  of_positions (fun _ _ _ _ _ _ p => all_positions p) h0 hC

/-- For odd holes. -/
theorem holeMean_basis : HoleMean basisMean := fun _ _ hx hC => odd_cycle_mean (fun v _ => hx.ne_zero v) (hole_cycle hC)

/-! ### Sharpness -/

/-- The least squared cosine with three unit vectors. -/
noncomputable def low3 (a b c p : E) : ℝ := min (⟪p, a⟫_ℝ ^ 2) (min (⟪p, b⟫_ℝ ^ 2) (⟪p, c⟫_ℝ ^ 2)) / ‖p‖ ^ 2

lemma int_low3 (a b c : E) : Integrable (low3 a b c) dir := ((quad_sq a).min ((quad_sq b).min (quad_sq c))).bound

/-- **Equality for an orthonormal basis.** -/
theorem basis_mean {a b c : E} (h : Frame a b c) : ∫ p, low3 a b c p ∂dir = basisMean := by
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
  have hb : Frame b a c := ⟨h.nb, h.na, h.nc, ba, h.bc, h.ac⟩
  have hc : Frame c a b := ⟨h.nc, h.na, h.nb, ca, cb, h.ab⟩
  let i1 : E → ℝ := (D a b c).indicator fun _ => 1
  let i2 : E → ℝ := (D b a c).indicator fun _ => 1
  let i3 : E → ℝ := (D c a b).indicator fun _ => 1
  have I1 : Integrable i1 dir := (integrable_const _).indicator measurableSet_D
  have I2 : Integrable i2 dir := (integrable_const _).indicator measurableSet_D
  have I3 : Integrable i3 dir := (integrable_const _).indicator measurableSet_D
  have I23 : Integrable (fun p => i2 p + i3 p) dir := I2.add I3
  have I123 : Integrable (fun p => i1 p + (i2 p + i3 p)) dir := I1.add I23
  have cov : ∀ p, p ∈ D a b c ∨ p ∈ D b a c ∨ p ∈ D c a b := by
    intro p
    simp only [D, mem_ofPred_eq]
    rcases le_total (⟪p, a⟫_ℝ ^ 2) (⟪p, b⟫_ℝ ^ 2) with h1 | h1 <;> rcases le_total (⟪p, a⟫_ℝ ^ 2) (⟪p, c⟫_ℝ ^ 2) with h2 | h2 <;>
      rcases le_total (⟪p, b⟫_ℝ ^ 2) (⟪p, c⟫_ℝ ^ 2) with h3 | h3 <;> simp only [*, true_and, and_true, true_or, or_true]
    · right; right; linarith
    · left; linarith
  have n1 : ∀ p, 0 ≤ i1 p := fun p => indicator_nonneg (fun _ _ => zero_le_one) p
  have n2 : ∀ p, 0 ≤ i2 p := fun p => indicator_nonneg (fun _ _ => zero_le_one) p
  have n3 : ∀ p, 0 ≤ i3 p := fun p => indicator_nonneg (fun _ _ => zero_le_one) p
  have ge : ∀ p, 0 ≤ i1 p + (i2 p + i3 p) - 1 := by
    intro p
    have := n1 p; have := n2 p; have := n3 p
    rcases cov p with k | k | k
    · have : i1 p = 1 := indicator_of_mem k _
      linarith
    · have : i2 p = 1 := indicator_of_mem k _
      linarith
    · have : i3 p = 1 := indicator_of_mem k _
      linarith
  have zero : ∫ p, (i1 p + (i2 p + i3 p) - 1) ∂dir = 0 := by
    rw [integral_sub I123 (integrable_const _), integral_add I1 I23, integral_add I2 I3, mean_one h, mean_one hb, mean_one hc]
    simp; norm_num
  have ae := (integral_eq_zero_iff_of_nonneg ge (I123.sub (integrable_const _))).1 zero
  have eq : low3 a b c =ᵐ[dir] fun p => (D a b c).indicator (fun p => ⟪p, a⟫_ℝ ^ 2 / ‖p‖ ^ 2) p +
      ((D b a c).indicator (fun p => ⟪p, b⟫_ℝ ^ 2 / ‖p‖ ^ 2) p + (D c a b).indicator (fun p => ⟪p, c⟫_ℝ ^ 2 / ‖p‖ ^ 2) p) := by
    filter_upwards [ae] with p hp
    have hp : i1 p + (i2 p + i3 p) - 1 = 0 := hp
    have e : ∀ (S : Set E) (q : E → ℝ), S.indicator q p = S.indicator (fun _ => (1:ℝ)) p * q p := fun S q => by
      by_cases k : p ∈ S <;> simp [k]
    rw [e _ (fun p => ⟪p, a⟫_ℝ ^ 2 / ‖p‖ ^ 2), e _ (fun p => ⟪p, b⟫_ℝ ^ 2 / ‖p‖ ^ 2), e _ (fun p => ⟪p, c⟫_ℝ ^ 2 / ‖p‖ ^ 2)]
    show _ = i1 p * _ + (i2 p * _ + i3 p * _)
    -- on each piece the coefficient belongs to the minimum
    have w : ∀ {S : Set E} {q : ℝ}, (p ∈ S → q = low3 a b c p) → S.indicator (fun _ => (1:ℝ)) p * q = S.indicator (fun _ => (1:ℝ)) p * low3 a b c p := by
      intro S q hq
      by_cases k : p ∈ S
      · rw [hq k]
      · simp [k]
    have w1 : i1 p * (⟪p, a⟫_ℝ ^ 2 / ‖p‖ ^ 2) = i1 p * low3 a b c p := w fun k => by rw [low3, min_eq_left (le_min k.1 k.2)]
    have w2 : i2 p * (⟪p, b⟫_ℝ ^ 2 / ‖p‖ ^ 2) = i2 p * low3 a b c p := w fun k => by rw [low3, min_eq_left k.2, min_eq_right k.1]
    have w3 : i3 p * (⟪p, c⟫_ℝ ^ 2 / ‖p‖ ^ 2) = i3 p * low3 a b c p := w fun k => by rw [low3, min_eq_right k.2, min_eq_right k.1]
    rw [w1, w2, w3]
    linear_combination -low3 a b c p * hp
  have J : ∀ {a b c : E}, Integrable (fun p => (D a b c).indicator (fun p => ⟪p, a⟫_ℝ ^ 2 / ‖p‖ ^ 2) p) dir := (quad_sq _).int
  have J23 : Integrable (fun p => (D b a c).indicator (fun p => ⟪p, b⟫_ℝ ^ 2 / ‖p‖ ^ 2) p + (D c a b).indicator (fun p => ⟪p, c⟫_ℝ ^ 2 / ‖p‖ ^ 2) p) dir := J.add J
  rw [integral_congr_ae eq, integral_add J J23, integral_add J J, mean_sq h, mean_sq hb, mean_sq hc]; ring

/-! ### The number of odd holes -/

lemma basisMean_lt : basisMean < 1 / 15 ∧ 15.56 < 1 / basisMean := by
  have h1 := Real.pi_lt_d4
  have h2 := Real.pi_gt_d4
  have hπ := Real.pi_pos
  have r3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r1 : 1.7320508 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have r2 : √3 < 1.7320509 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have i3 : 1 / √3 = √3 / 3 := by field_simp; linarith
  have up : 0.2690664 < 2 * (1 - 1 / √3) / Real.pi := by rw [i3, lt_div_iff₀ hπ]; linarith
  have lo : 2 * (1 - 1 / √3) / Real.pi < 0.2691 := by rw [i3, div_lt_iff₀ hπ]; linarith
  have p : 0 < basisMean := by unfold basisMean; linarith
  refine ⟨by unfold basisMean; linarith, ?_⟩
  rw [lt_div_iff₀ p]; unfold basisMean; linarith

variable [Fintype V] {T : Finset (Finset V)}

/-- **Bound (2).**  The largest multiplicities on the odd holes sum to at least `1/F₀ > 15.56`, so to at least 16; at least 16, 8, 6, 4, 4 odd holes
if no ray is in more than 1, 2, 3, 4, 5 bases. -/
theorem sixteen (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (unc : GraphUncolourable (orthGraph x) T) :
    1 / basisMean ≤ ((∑ C ∈ oddHoles x, C.sup (mult T) : ℕ) : ℝ) ∧ 16 ≤ ∑ C ∈ oddHoles x, C.sup (mult T) ∧
    ((∀ v, mult T v ≤ 1) → 16 ≤ (oddHoles x).card) ∧ ((∀ v, mult T v ≤ 2) → 8 ≤ (oddHoles x).card) ∧
    ((∀ v, mult T v ≤ 3) → 6 ≤ (oddHoles x).card) ∧ ((∀ v, mult T v ≤ 5) → 4 ≤ (oddHoles x).card) := by
  have h := sum_mean hd holeMean_basis hx hT unc
  obtain ⟨b1, b2⟩ := basisMean_lt
  have p : 0 < basisMean := by
    by_contra k
    have : 1 / basisMean ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.1 k)
    linarith
  have e : 1 / basisMean ≤ ((∑ C ∈ oddHoles x, C.sup (mult T) : ℕ) : ℝ) := by rw [div_le_iff₀ p]; linarith
  have e' : 16 ≤ ∑ C ∈ oddHoles x, C.sup (mult T) := by
    have : (15 : ℝ) < ((∑ C ∈ oddHoles x, C.sup (mult T) : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨e, e', fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have := count_of_sum h e' <;> omega

/-- **Small Kochen-Specker systems, without any hypothesis**: at most 30 rays, or at most 30 orthogonal triples, or no ray in more than two of them.
`r(v)` = number of orthogonal triples through `v`: the largest `r` on the odd holes sum to at least 16. -/
theorem ks_sixteen (h : IsKS x) (sm : Small x) : 16 ≤ ∑ C ∈ oddHoles x, C.sup (mult ((orthGraph x).cliqueFinset 3)) :=
  (sixteen (decide_small (ks_rays h) sm) (ks_rays h) (ks_bases h) (ks_unc h)).2.1

/-- **No ray in more than two orthogonal triples**: at least eight odd holes, without any hypothesis. -/
theorem ks_flat_eight (h : IsKS x) (flat : ∀ v, mult ((orthGraph x).cliqueFinset 3) v ≤ 2) : 8 ≤ (oddHoles x).card :=
  (sixteen (decide_small (ks_rays h) (.inr (.inr flat))) (ks_rays h) (ks_bases h) (ks_unc h)).2.2.2.1 flat

/-- **All finite Kochen-Specker systems**, with the strong perfect graph theorem as a named hypothesis. -/
theorem ks_sixteen_spg (spg : StrongPerfectGraph) (h : IsKS x) : 16 ≤ ∑ C ∈ oddHoles x, C.sup (mult ((orthGraph x).cliqueFinset 3)) :=
  (sixteen (decide_spg spg (ks_rays h)) (ks_rays h) (ks_bases h) (ks_unc h)).2.1

end OddCycleMean
