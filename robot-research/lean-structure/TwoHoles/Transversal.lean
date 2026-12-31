import TwoHoles.Local

/-! # A pentagon that meets every odd hole: no private edge, inequalities (2), (3), (7) of 052d -/

open Classical TriangleRules OddHoles StarBases
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {c : Fin 5 → V} {x : V → E}

lemma sum_blk_le (J J' : Finset V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (a b : ℝ)
    (h1 : ∀ B ⊆ blk (orthGraph x) c (J ∪ J'), ∑ u ∈ B with (∃ j ∈ J, (orthGraph x).Adj u j), w u ≤ a)
    (h2 : ∀ B ⊆ blk (orthGraph x) c (J ∪ J'), ∑ u ∈ B with (∃ j ∈ J', (orthGraph x).Adj u j), w u ≤ b) :
    ∑ u ∈ blk (orthGraph x) c (J ∪ J'), w u ≤ a + b := by
  refine le_trans ?_ (add_le_add (h1 _ (Finset.Subset.refl _)) (h2 _ (Finset.Subset.refl _)))
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu => ?_
  simp only [blk, Finset.mem_filter, Finset.mem_union] at hu
  have := hw u
  obtain ⟨j, hj | hj, a⟩ := hu.2.2.1
  · rw [if_pos ⟨j, hj, a⟩]; split_ifs <;> linarith
  · rw [if_pos (show ∃ j ∈ J', _ from ⟨j, hj, a⟩)]; split_ifs <;> linarith

lemma count_zero {J : Finset V} {v : V} (hv : v ∈ J) : {t ∈ bases (orthGraph x) | v ∈ t ∧ Disjoint t J}.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht; rw [Finset.mem_filter] at ht
  exact Finset.disjoint_left.1 ht.2.2 ht.2.1 hv

/-- **A pentagon that meets every odd hole has no two adjacent rays of multiplicity at most one** (052d, section 1). -/
theorem no_private_edge (hd : HolesDecide (orthGraph x)) (h : IsKS x) (hc : Ring (orthGraph x) c) (tr : Meets (orthGraph x) c) (i : Fin 5) :
    2 ≤ r (orthGraph x) (c i) ∨ 2 ≤ r (orthGraph x) (c (i + 1)) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 5, i = j + 2 := ⟨i + 3, by revert i; decide⟩
  subst hj
  rw [(ix j).2.2.2.2.1]
  by_contra hn
  push Not at hn
  have hx := ks_rays h
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges j
  have hp := hx.ne_zero (c j)
  have := prescribe hd h hc tr hp {c j} (by intro u hu v hv; simp only [Finset.mem_singleton] at hu hv; subst hu hv; exact (orthGraph x).loopless.irrefl _)
  rw [sum5 _ j, count_zero (Finset.mem_singleton_self _), cosSq_zero a1.2, cosSq_zero a5.symm.2, Finset.sum_eq_zero (s := blk _ _ _)] at this
  · have m : ∀ v, {t ∈ bases (orthGraph x) | v ∈ t ∧ Disjoint t {c j}}.card ≤ r (orthGraph x) v := fun v =>
      Finset.card_le_card fun t ht => by simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1⟩
    have m2 : (({t ∈ bases (orthGraph x) | c (j + 2) ∈ t ∧ Disjoint t {c j}}.card : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (m _).trans (by omega)
    have m3 : (({t ∈ bases (orthGraph x) | c (j + 3) ∈ t ∧ Disjoint t {c j}}.card : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (m _).trans (by omega)
    have w2 := cosSq_nonneg (x := x) (x (c j)) (c (j + 2))
    have w3 := cosSq_nonneg (x := x) (x (c j)) (c (j + 3))
    have e2 : cosSq x (x (c j)) (c (j + 2)) = tt x c (j + 1) := by unfold tt; rw [(ix j).2.2.2.1, (ix j).1]; rfl
    have e3 : cosSq x (x (c j)) (c (j + 3)) = tt x c (j + 4) := by
      unfold tt; rw [(ix j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, (ix j).2.2.2.2.2.2.2.2.2.2.2.2.1, sq_comm]; rfl
    have f := four_eq h hc (j + 1)
    rw [(ix j).2.2.1, (ix j).2.1] at f
    have p3 := tt_pos h hc (j + 3)
    have l4 := tt_lt h hc (j + 4)
    have q2 := mul_le_mul_of_nonneg_right m2 w2
    have q3 := mul_le_mul_of_nonneg_right m3 w3
    rw [e2] at q2
    rw [e3] at q3
    rw [e2, e3] at this
    have := mul_pos (sub_pos.2 l4) p3
    norm_num at *
    linarith
  · intro u hu
    simp only [blk, Finset.mem_filter, Finset.mem_singleton, exists_eq_left] at hu
    exact cosSq_zero hu.2.2.1.symm.2

/-- **(2)** For every direction `p ⟂ c i`. -/
theorem two (hd : HolesDecide (orthGraph x)) (h : IsKS x) (hc : Ring (orthGraph x) c) (tr : Meets (orthGraph x) c) (i : Fin 5) {p : E} (hp : p ≠ 0)
    (hpi : ⟪p, x (c i)⟫_ℝ = 0) :
    1 ≤ Kp x c (i + 1) * (1 - cosSq x p (c (i + 1))) + Km x c (i + 4) * (1 - cosSq x p (c (i + 4))) := by
  have hx := ks_rays h
  have h4 := noFourCycle hx
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  have e := ix i
  have n14 : ¬(orthGraph x).Adj (c (i + 1)) (c (i + 4)) := by have := (hc.chord h4 (i + 1)).2; rwa [e.2.2.1] at this
  have := prescribe hd h hc tr hp ({c (i + 1)} ∪ {c (i + 4)}) (by
    intro u hu v hv
    simp only [Finset.mem_union, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [(orthGraph x).loopless.irrefl _, n14, fun h => n14 h.symm, (orthGraph x).loopless.irrefl _])
  have w1 := sub_nonneg.2 (cosSq_le hx hp (c (i + 1)))
  have w4 := sub_nonneg.2 (cosSq_le hx hp (c (i + 4)))
  have cr1 : ∀ u, (orthGraph x).Adj u (c (i + 1)) → cosSq x p u = (1 - cosSq x p (c (i + 1))) * (1 - sq x (c i) u) := fun u hu => cross hx a1 hu hp hpi
  have cr4 : ∀ u, (orthGraph x).Adj u (c (i + 4)) → cosSq x p u = (1 - cosSq x p (c (i + 4))) * (1 - sq x (c i) u) := fun u hu => cross hx a5.symm hu hp hpi
  have away_le : ∀ v j, j ∈ ({c (i + 1)} ∪ {c (i + 4)} : Finset V) →
      {t ∈ bases (orthGraph x) | v ∈ t ∧ Disjoint t ({c (i + 1)} ∪ {c (i + 4)})}.card ≤ away (orthGraph x) v j := fun v j hj =>
    Finset.card_le_card fun t ht => by
      simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1, fun h => Finset.disjoint_left.1 ht.2.2 h hj⟩
  have blk_near : ∀ (l : Fin 5) (B : Finset V), c l ∈ ({c (i + 1)} ∪ {c (i + 4)} : Finset V) → B ⊆ blk (orthGraph x) c ({c (i + 1)} ∪ {c (i + 4)}) →
      (∀ u, (orthGraph x).Adj u (c l) → cosSq x p u = (1 - cosSq x p (c l)) * (1 - sq x (c i) u)) →
      ∑ u ∈ B with (∃ j ∈ ({c l} : Finset V), (orthGraph x).Adj u j), cosSq x p u ≤
        (1 - cosSq x p (c l)) * ∑ u ∈ near (orthGraph x) c l, (1 - sq x (c i) u) := by
    intro l B hl hB hcr
    rw [Finset.mul_sum]
    have hs : (B.filter fun u => ∃ j ∈ ({c l} : Finset V), (orthGraph x).Adj u j) ⊆ near (orthGraph x) c l := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_singleton, exists_eq_left] at hu
      have := hB hu.1
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at this
      obtain ⟨g1, -, t, ht, g2, g3⟩ := this
      simp only [near, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨g1, hu.2, t, ht, g2, fun h => Finset.disjoint_left.1 g3 h hl⟩
    rw [Finset.sum_congr rfl fun u hu => hcr u (mem_near.1 (hs hu)).2.1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs fun u _ _ =>
      mul_nonneg (sub_nonneg.2 (cosSq_le hx hp _)) (sub_nonneg.2 (cosSq_le hx (hx.ne_zero _) _))
  have hb := sum_blk_le (x := x) (c := c) {c (i + 1)} {c (i + 4)} (cosSq_nonneg (x := x) p) _ _
    (fun B hB => blk_near (i + 1) B (by simp) hB cr1) (fun B hB => blk_near (i + 4) B (by simp) hB cr4)
  rw [sum5 _ i, cosSq_zero hpi, count_zero (v := c (i + 1)) (by simp), count_zero (v := c (i + 4)) (by simp), cr1 (c (i + 2)) a2.symm, cr4 (c (i + 3)) a4] at this
  have m2 : (({t ∈ bases (orthGraph x) | c (i + 2) ∈ t ∧ Disjoint t ({c (i + 1)} ∪ {c (i + 4)})}.card : ℕ) : ℝ) ≤ away (orthGraph x) (c (i + 2)) (c (i + 1)) := by
    exact_mod_cast away_le _ _ (by simp)
  have m3 : (({t ∈ bases (orthGraph x) | c (i + 3) ∈ t ∧ Disjoint t ({c (i + 1)} ∪ {c (i + 4)})}.card : ℕ) : ℝ) ≤ away (orthGraph x) (c (i + 3)) (c (i + 4)) := by
    exact_mod_cast away_le _ _ (by simp)
  have q2 := mul_le_mul_of_nonneg_right m2 (mul_nonneg w1 (sub_nonneg.2 (cosSq_le hx (hx.ne_zero (c i)) (c (i + 2)))))
  have q3 := mul_le_mul_of_nonneg_right m3 (mul_nonneg w4 (sub_nonneg.2 (cosSq_le hx (hx.ne_zero (c i)) (c (i + 3)))))
  have k1 : Kp x c (i + 1) = away (orthGraph x) (c (i + 2)) (c (i + 1)) * (1 - sq x (c i) (c (i + 2))) + ∑ u ∈ near (orthGraph x) c (i + 1), (1 - sq x (c i) u) := by
    unfold Kp tt; rw [e.2.2.2.1, e.1]
  have k4 : Km x c (i + 4) = away (orthGraph x) (c (i + 3)) (c (i + 4)) * (1 - sq x (c i) (c (i + 3))) + ∑ u ∈ near (orthGraph x) c (i + 4), (1 - sq x (c i) u) := by
    unfold Km tt; rw [e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, e.2.2.2.2.2.2.2.2.2.2.2.2.1, sq_comm (c (i + 3))]
  unfold sq at q2 q3 k1 k4 hb this
  rw [k1, k4]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, add_zero] at this
  linarith

/-- From a quadratic form in the plane to (3). -/
lemma det_real {τ t K K' : ℝ} (ht : τ ^ 2 = t) (t0 : 0 < t) (t1 : t < 1)
    (H : ∀ s q : ℝ, s ^ 2 + q ^ 2 + 2 * s * q * τ ≤ (K * q ^ 2 + K' * s ^ 2) * (1 - t)) :
    1 < K ∧ 1 < K' ∧ t ≤ (1 - 1 / K) * (1 - 1 / K') := by
  have h1 := H 0 1
  have h2 := H 1 0
  have hA : 0 ≤ K * (1 - t) - 1 := by linarith
  have hB : 0 ≤ K' * (1 - t) - 1 := by linarith
  have k1 : 1 < K := by by_contra hn; push Not at hn; nlinarith
  have k2 : 1 < K' := by by_contra hn; push Not at hn; nlinarith
  refine ⟨k1, k2, ?_⟩
  set A := K * (1 - t) - 1 with eA
  set B := K' * (1 - t) - 1 with eB
  have H' : ∀ s q : ℝ, 2 * s * q * τ ≤ A * q ^ 2 + B * s ^ 2 := fun s q => by have := H s q; rw [eA, eB]; linarith
  have key : t ≤ A * B := by
    rcases hA.eq_or_lt with h0 | h0
    · exfalso
      have g := H' τ B
      have g' := H' τ 1
      rw [← h0] at g g'
      have e1 : 2 * τ * B * τ = 2 * B * t := by rw [← ht]; ring
      have e2 : 2 * τ * 1 * τ = 2 * t := by rw [← ht]; ring
      rw [e1, ht] at g
      rw [e2, ht] at g'
      have : B * t ≤ 0 := by linarith
      linarith
    · have g := H' A τ
      have e1 : 2 * A * τ * τ = 2 * A * t := by rw [← ht]; ring
      rw [e1, ht] at g
      have : 0 ≤ A * (A * B - t) := by linarith
      have := (mul_nonneg_iff_of_pos_left h0).1 this
      linarith
  have e : A * B - t = (1 - t) * (K * K' * (1 - t) - K - K' + 1) := by rw [eA, eB]; ring
  have : 0 ≤ K * K' * (1 - t) - K - K' + 1 := (mul_nonneg_iff_of_pos_left (sub_pos.2 t1)).1 (by rw [← e]; linarith)
  have e' : (1 - 1 / K) * (1 - 1 / K') - t = (K * K' * (1 - t) - K - K' + 1) / (K * K') := by
    field_simp; ring
  have := div_nonneg this (by positivity : 0 ≤ K * K')
  linarith

/-- **(3)** Both values exceed one, and `tᵢ ≤ (1 - 1/K) (1 - 1/K')`. -/
theorem three (hd : HolesDecide (orthGraph x)) (h : IsKS x) (hc : Ring (orthGraph x) c) (tr : Meets (orthGraph x) c) (i : Fin 5) :
    1 < Kp x c (i + 1) ∧ 1 < Km x c (i + 4) ∧ tt x c i ≤ (1 - 1 / Kp x c (i + 1)) * (1 - 1 / Km x c (i + 4)) := by
  have hx := ks_rays h
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  set a := un (x (c (i + 1))) with ea
  set b := un (x (c (i + 4))) with eb
  have na : ‖a‖ = 1 := norm_un (hx.ne_zero _)
  have nb : ‖b‖ = 1 := norm_un (hx.ne_zero _)
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, na, one_pow]
  have bb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nb, one_pow]
  set τ := ⟪a, b⟫_ℝ with eτ
  have ba : ⟪b, a⟫_ℝ = τ := real_inner_comm _ _
  have et : τ ^ 2 = tt x c i := by unfold tt sq; rw [cosSq_un hx (hx.ne_zero _), real_inner_comm]
  have t0 := tt_pos h hc i
  have t1 := tt_lt h hc i
  refine det_real et t0 t1 fun s q => ?_
  set p := s • a + q • b with ep
  have pa : ⟪p, a⟫_ℝ = s + q * τ := by rw [ep, inner_add_left, real_inner_smul_left, real_inner_smul_left, aa, ba, mul_one]
  have pb : ⟪p, b⟫_ℝ = s * τ + q := by rw [ep, inner_add_left, real_inner_smul_left, real_inner_smul_left, bb, mul_one]
  have pp : ‖p‖ ^ 2 = s ^ 2 + q ^ 2 + 2 * s * q * τ := by
    rw [← real_inner_self_eq_norm_sq]; nth_rewrite 2 [ep]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, pa, pb]; ring
  by_cases hp : p = 0
  · have z : s ^ 2 + q ^ 2 + 2 * s * q * τ = 0 := by rw [← pp, hp]; simp
    have e : s ^ 2 + q ^ 2 + 2 * s * q * τ = (s + q * τ) ^ 2 + q ^ 2 * (1 - tt x c i) := by rw [← et]; ring
    have e' : s ^ 2 + q ^ 2 + 2 * s * q * τ = (q + s * τ) ^ 2 + s ^ 2 * (1 - tt x c i) := by rw [← et]; ring
    have p1 := sub_pos.2 t1
    have q0 : q ^ 2 * (1 - tt x c i) = 0 := le_antisymm (by nlinarith [sq_nonneg (s + q * τ)]) (by positivity)
    have s0 : s ^ 2 * (1 - tt x c i) = 0 := le_antisymm (by nlinarith [sq_nonneg (q + s * τ)]) (by positivity)
    have q0 : q ^ 2 = 0 := (mul_eq_zero.1 q0).resolve_right p1.ne'
    have s0 : s ^ 2 = 0 := (mul_eq_zero.1 s0).resolve_right p1.ne'
    rw [z, q0, s0]; simp
  · have orth : ⟪p, x (c i)⟫_ℝ = 0 := by
      have o1 : ⟪a, x (c i)⟫_ℝ = 0 := by rw [ea, un, real_inner_smul_left, a1.symm.2, mul_zero]
      have o2 : ⟪b, x (c i)⟫_ℝ = 0 := by rw [eb, un, real_inner_smul_left, a5.2, mul_zero]
      rw [ep, inner_add_left, real_inner_smul_left, real_inner_smul_left, o1, o2]; ring
    have H := two hd h hc tr i hp orth
    have np : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
    have c1 : ‖p‖ ^ 2 * (1 - cosSq x p (c (i + 1))) = q ^ 2 * (1 - tt x c i) := by
      have : cosSq x p (c (i + 1)) = ⟪p, a⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
        rw [cosSq_un hx hp, ← ea]; simp only [un, real_inner_smul_left, mul_pow, inv_pow]; ring
      rw [this, mul_sub, mul_div_cancel₀ _ np.ne', pp, pa, ← et]; ring
    have c4 : ‖p‖ ^ 2 * (1 - cosSq x p (c (i + 4))) = s ^ 2 * (1 - tt x c i) := by
      have : cosSq x p (c (i + 4)) = ⟪p, b⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
        rw [cosSq_un hx hp, ← eb]; simp only [un, real_inner_smul_left, mul_pow, inv_pow]; ring
      rw [this, mul_sub, mul_div_cancel₀ _ np.ne', pp, pb, ← et]; ring
    have := mul_le_mul_of_nonneg_left H np.le
    rw [mul_one, mul_add, mul_left_comm, mul_left_comm (‖p‖ ^ 2) (Km x c (i + 4)), c1, c4, pp] at this
    linarith

/-! ### (7) -/

/-- `K (K - 1)/(2 K - 1)`, bounded by its tangent at `K₀ = (3 + √5)/2`, where it is 1. -/
lemma tangent {K : ℝ} (hK : 1 < K) : K * (K - 1) / (2 * K - 1) - 1 ≤ √5 / (2 + √5) * (K - (3 + √5) / 2) := by
  have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  have h2 : 2 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  set s := √5
  have e : s / (2 + s) * (K - (3 + s) / 2) - (K * (K - 1) / (2 * K - 1) - 1) = (s - 2) * (K - (3 + s) / 2) ^ 2 / ((2 + s) * (2 * K - 1)) := by
    have : 2 * K - 1 ≠ 0 := by linarith
    have : 2 + s ≠ 0 := by linarith
    field_simp
    ring_nf
    have s3 : s ^ 3 = 5 * s := by rw [pow_succ, h5]
    simp only [h5, s3]; ring
  have : 0 ≤ (s - 2) * (K - (3 + s) / 2) ^ 2 / ((2 + s) * (2 * K - 1)) :=
    div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg (by linarith) (by linarith))
  linarith

/-- One factor of the product. -/
lemma factor {t K K' : ℝ} (t0 : 0 < t) (t1 : t < 1) (hK : 1 < K) (hK' : 1 < K') (ht : t ≤ (1 - 1 / K) * (1 - 1 / K')) :
    t / (1 - t) ^ 2 ≤ (K * (K - 1) / (2 * K - 1)) * (K' * (K' - 1) / (2 * K' - 1)) := by
  set u := 1 - 1 / K with eu
  set v := 1 - 1 / K' with ev
  have u0 : 0 < u := by rw [eu, sub_pos, div_lt_one (by linarith)]; exact hK
  have v0 : 0 < v := by rw [ev, sub_pos, div_lt_one (by linarith)]; exact hK'
  have u1 : u < 1 := by rw [eu]; have : 0 < 1 / K := by positivity
                        linarith
  have v1 : v < 1 := by rw [ev]; have : 0 < 1 / K' := by positivity
                        linarith
  have f1 : K * (K - 1) / (2 * K - 1) = u / (1 - u ^ 2) := by
    have : 2 * K - 1 ≠ 0 := by linarith
    have e2 : 1 - u ^ 2 = (2 * K - 1) / K ^ 2 := by rw [eu]; field_simp; ring
    rw [e2, eu]; field_simp
  have f2 : K' * (K' - 1) / (2 * K' - 1) = v / (1 - v ^ 2) := by
    have : 2 * K' - 1 ≠ 0 := by linarith
    have e2 : 1 - v ^ 2 = (2 * K' - 1) / K' ^ 2 := by rw [ev]; field_simp; ring
    rw [e2, ev]; field_simp
  rw [f1, f2, div_mul_div_comm]
  have uv1 : u * v < 1 := by nlinarith
  have pu : 0 < 1 - u ^ 2 := by nlinarith
  have pv : 0 < 1 - v ^ 2 := by nlinarith
  have step1 : t / (1 - t) ^ 2 ≤ (u * v) / (1 - u * v) ^ 2 :=
    div_le_div₀ (by positivity) ht (by nlinarith) (by nlinarith)
  refine step1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  nlinarith [sq_nonneg (u - v)]

/-- **(7)** The ten values sum to at least `10 (3 + √5)/2 = 26.18…`. -/
theorem seven (hd : HolesDecide (orthGraph x)) (h : IsKS x) (hc : Ring (orthGraph x) c) (tr : Meets (orthGraph x) c) :
    10 * ((3 + √5) / 2) ≤ ∑ i, (Kp x c i + Km x c i) := by
  let g : ℝ → ℝ := fun K => K * (K - 1) / (2 * K - 1)
  have H := fun i => three hd h hc tr i
  have p0 := fun i => tt_pos h hc i
  have p1 := fun i => tt_lt h hc i
  have reP : ∀ f : Fin 5 → ℝ, ∑ i, f (i + 1) = ∑ i, f i := fun f => Equiv.sum_comp (Equiv.addRight 1) f
  have reM : ∀ f : Fin 5 → ℝ, ∑ i, f (i + 4) = ∑ i, f i := fun f => Equiv.sum_comp (Equiv.addRight 4) f
  have one : ∏ i, tt x c i / (1 - tt x c i) ^ 2 = 1 := by
    rw [Finset.prod_div_distrib, div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero 2 (sub_pos.2 (p1 i)).ne')]
    have r3 : ∏ i, (1 - tt x c (i + 3)) = ∏ i, (1 - tt x c i) := Equiv.prod_comp (Equiv.addRight 3) fun i => 1 - tt x c i
    have r2 : ∏ i, (1 - tt x c (i + 2)) = ∏ i, (1 - tt x c i) := Equiv.prod_comp (Equiv.addRight 2) fun i => 1 - tt x c i
    rw [Finset.prod_congr rfl fun i _ => four_eq h hc i, Finset.prod_mul_distrib, r3, r2, ← pow_two, Finset.prod_pow]
  have le : (1 : ℝ) ≤ ∏ i, g (Kp x c (i + 1)) * g (Km x c (i + 4)) := by
    rw [← one]
    exact Finset.prod_le_prod₀ (fun i _ => div_nonneg (p0 i).le (sq_nonneg _)) fun i _ => factor (p0 i) (p1 i) (H i).1 (H i).2.1 (H i).2.2
  have g0 : ∀ K, 1 < K → 0 ≤ g K := fun K hK => div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have ex : ∀ K, 1 < K → g K ≤ Real.exp (g K - 1) := fun K _ => by have := Real.add_one_le_exp (g K - 1); linarith
  have le2 : (1 : ℝ) ≤ Real.exp (∑ i, ((g (Kp x c (i + 1)) - 1) + (g (Km x c (i + 4)) - 1))) := by
    rw [Real.exp_sum]
    refine le.trans (Finset.prod_le_prod₀ (fun i _ => mul_nonneg (g0 _ (H i).1) (g0 _ (H i).2.1)) fun i _ => ?_)
    rw [Real.exp_add]
    exact mul_le_mul (ex _ (H i).1) (ex _ (H i).2.1) (g0 _ (H i).2.1) (Real.exp_pos _).le
  have s0 : 0 ≤ ∑ i, ((g (Kp x c (i + 1)) - 1) + (g (Km x c (i + 4)) - 1)) := by
    by_contra hn; push Not at hn
    exact absurd le2 (not_le.2 ((Real.exp_lt_exp.2 hn).trans_eq Real.exp_zero))
  have s1 : ∑ i, ((g (Kp x c (i + 1)) - 1) + (g (Km x c (i + 4)) - 1)) ≤
      ∑ i, (√5 / (2 + √5) * (Kp x c (i + 1) - (3 + √5) / 2) + √5 / (2 + √5) * (Km x c (i + 4) - (3 + √5) / 2)) :=
    Finset.sum_le_sum fun i _ => add_le_add (tangent (H i).1) (tangent (H i).2.1)
  have h2 : 2 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have e : ∑ i, (√5 / (2 + √5) * (Kp x c (i + 1) - (3 + √5) / 2) + √5 / (2 + √5) * (Km x c (i + 4) - (3 + √5) / 2)) =
      √5 / (2 + √5) * (∑ i, (Kp x c i + Km x c i) - 10 * ((3 + √5) / 2)) := by
    rw [Finset.sum_add_distrib, reP fun i => √5 / (2 + √5) * (Kp x c i - (3 + √5) / 2), reM fun i => √5 / (2 + √5) * (Km x c i - (3 + √5) / 2)]
    simp only [Fin.sum_univ_five]; ring
  rw [e] at s1
  have := (mul_nonneg_iff_of_pos_left (by positivity : 0 < √5 / (2 + √5))).1 (s0.trans s1)
  linarith

end TwoHoles
