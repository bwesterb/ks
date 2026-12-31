import ThirteenHoles.Statement

/-! # 052f, sections 1 and 2: the inequalities (1), (2), (3) -/

open Classical TriangleRules OddHoles StarBases TwoHoles
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ThirteenHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 5 → V} {x : V → E}

/-! ### (1) -/

/-- The determinant in section 1.  `s = t_y`, `t = t_j`, `ξ = x·z`, `η = y·z`, `z` the multiplicity, `M` the rest. -/
lemma det_one {s t z ξ η M : ℝ} (s1 : s < 1) (t0 : 0 < t) (t1 : t < 1) (z0 : 0 ≤ z) (hξ : ξ ^ 2 = (1 - s) * (1 - t)) (hη : η ^ 2 = t)
    (H : ∀ α β : ℝ, α ^ 2 + β ^ 2 ≤ α ^ 2 * s + z * (α * ξ + β * η) ^ 2 + β ^ 2 * M) : z * t < z - 1 ∧ (z - 1) / (z - 1 - z * t) ≤ M := by
  have ps := sub_pos.2 s1
  have pt := sub_pos.2 t1
  set d := z - 1 - z * t with hd
  set B := z * ξ * η with hB
  set C := z * t + M - 1 with hC
  have H' : ∀ α β : ℝ, 0 ≤ (1 - s) * d * α ^ 2 + 2 * B * α * β + C * β ^ 2 := fun α β => by
    have := H α β
    have e : (1 - s) * d * α ^ 2 + 2 * B * α * β + C * β ^ 2 = α ^ 2 * s + z * (α * ξ + β * η) ^ 2 + β ^ 2 * M - (α ^ 2 + β ^ 2) := by
      rw [hd, hB, hC]; linear_combination -(z * α ^ 2) * hξ - (z * β ^ 2) * hη
    rw [e]; linarith
  have B2 : B ^ 2 = z ^ 2 * ((1 - s) * (1 - t) * t) := by rw [hB, mul_pow, mul_pow, hξ, hη]; ring
  have zpos : 0 < z := by
    rcases z0.eq_or_lt with h | h
    · have := H' 1 0
      rw [hd, ← h] at this
      linarith
    · exact h
  have B0 : B ≠ 0 := by
    intro h
    rw [h] at B2
    have : 0 < z ^ 2 * ((1 - s) * (1 - t) * t) := by positivity
    linarith
  have dpos : 0 < d := by
    by_contra hn; push Not at hn
    have := H' (-(C + 1) / (2 * B)) 1
    have e : 2 * B * (-(C + 1) / (2 * B)) * 1 = -(C + 1) := by field_simp
    rw [e] at this
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ps.le hn) (sq_nonneg (-(C + 1) / (2 * B)))
    linarith
  refine ⟨by linarith, ?_⟩
  have h1 := H' (-B) ((1 - s) * d)
  have e : (1 - s) * d * (-B) ^ 2 + 2 * B * -B * ((1 - s) * d) + C * ((1 - s) * d) ^ 2 = (1 - s) * d * (C * ((1 - s) * d) - B ^ 2) := by ring
  rw [e] at h1
  have h2 := (mul_nonneg_iff_of_pos_left (mul_pos ps dpos)).1 h1
  rw [B2, show C * ((1 - s) * d) - z ^ 2 * ((1 - s) * (1 - t) * t) = (1 - s) * (C * d - z ^ 2 * ((1 - t) * t)) by ring] at h2
  have h3 := (mul_nonneg_iff_of_pos_left ps).1 h2
  rw [div_le_iff₀ dpos]
  have e2 : M * d - (z - 1) = C * d - z ^ 2 * ((1 - t) * t) := by rw [hC, hd]; ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **(1)** for the direction towards `c (i + 1)`: the ray `c (i + 2)` is private. -/
theorem one_dir (hd : HolesDecide (orthGraph x)) (h : IsKS x) (hc : Ring (orthGraph x) c) (tr : Meets (orthGraph x) c) (i : Fin 5)
    (hj : r (orthGraph x) (c (i + 2)) ≤ 1) :
    r (orthGraph x) (c (i + 3)) * tt x c (i + 2) < r (orthGraph x) (c (i + 3)) - 1 ∧
      Km x c i ≤ TwoHoles.away (orthGraph x) (c (i + 1)) (c i) + TwoHoles.away (orthGraph x) (c (i + 4)) (c i) + (near (orthGraph x) c i).card -
        (r (orthGraph x) (c (i + 3)) - 1) / (r (orthGraph x) (c (i + 3)) - 1 - r (orthGraph x) (c (i + 3)) * tt x c (i + 2)) := by
  have hx := ks_rays h
  have e := ix i
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  set a := un (x (c i)) with ea
  set b := un (x (c (i + 1))) with eb
  have na : ‖a‖ = 1 := norm_un (hx.ne_zero _)
  have nb : ‖b‖ = 1 := norm_un (hx.ne_zero _)
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, na, one_pow]
  have bb' : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nb, one_pow]
  have ab : ⟪a, b⟫_ℝ = 0 := inner_un a1.2
  have ba : ⟪b, a⟫_ℝ = 0 := inner_un a1.symm.2
  have sqa : ∀ v, sq x (c i) v = ⟪a, un (x v)⟫_ℝ ^ 2 := fun v => cosSq_un hx (hx.ne_zero _) v
  have sqb : ∀ v, sq x (c (i + 1)) v = ⟪b, un (x v)⟫_ℝ ^ 2 := fun v => cosSq_un hx (hx.ne_zero _) v
  have t1 : sq x (c i) (c (i + 2)) = tt x c (i + 1) := by unfold tt; rw [e.2.2.2.1, e.1]
  have t2 : sq x (c (i + 1)) (c (i + 3)) = tt x c (i + 2) := by
    unfold tt; rw [e.2.2.2.2.2.2.2.1, e.2.2.2.2.1]
  have t4 : sq x (c i) (c (i + 3)) = (1 - tt x c (i + 1)) * (1 - tt x c (i + 2)) := by
    have := four_eq h hc (i + 4)
    rw [e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at this
    rw [show sq x (c i) (c (i + 3)) = tt x c (i + 4) by
      unfold tt; rw [e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, e.2.2.2.2.2.2.2.2.2.2.2.2.1, sq_comm], this, mul_comm]
  have t0 : sq x (c (i + 1)) (c (i + 4)) = tt x c i := by unfold tt; rw [sq_comm]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = TwoHoles.away (orthGraph x) (c (i + 1)) (c i) + TwoHoles.away (orthGraph x) (c (i + 4)) (c i) * tt x c i +
    ∑ u ∈ near (orthGraph x) c i, sq x (c (i + 1)) u := ⟨_, rfl⟩
  have main := det_one (s := tt x c (i + 1)) (t := tt x c (i + 2)) (z := r (orthGraph x) (c (i + 3))) (ξ := ⟪a, un (x (c (i + 3)))⟫_ℝ)
    (η := ⟪b, un (x (c (i + 3)))⟫_ℝ) (M := M) (tt_lt h hc _) (tt_pos h hc _) (tt_lt h hc _) (Nat.cast_nonneg _) (by rw [← sqa, t4]) (by rw [← sqb, t2]) (by
    intro α β
    set p := α • a + β • b with ep
    have pv : ∀ v, ⟪p, un (x v)⟫_ℝ = α * ⟪a, un (x v)⟫_ℝ + β * ⟪b, un (x v)⟫_ℝ := fun v => by
      rw [ep, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have pp : ‖p‖ ^ 2 = α ^ 2 + β ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; nth_rewrite 2 [ep]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ep, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, aa, bb', ab, ba]; ring
    have M0 : 0 ≤ M := by
      rw [hM]
      exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (tt_nonneg _))) (Finset.sum_nonneg fun u _ => sq_nonneg' _ _)
    have q1 := tt_nonneg (x := x) (c := c) (i + 1)
    by_cases hp : p = 0
    · rw [← pp, hp, norm_zero]
      have := mul_nonneg (sq_nonneg α) q1
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (r (orthGraph x) (c (i + 3)))) (sq_nonneg (α * ⟪a, un (x (c (i + 3)))⟫_ℝ + β * ⟪b, un (x (c (i + 3)))⟫_ℝ))
      have := mul_nonneg (sq_nonneg β) M0
      linarith
    · have np : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
      have cs : ∀ v, ‖p‖ ^ 2 * cosSq x p v = (α * ⟪a, un (x v)⟫_ℝ + β * ⟪b, un (x v)⟫_ℝ) ^ 2 := fun v => by
        rw [cosSq_un hx hp, ← pv]; nth_rewrite 1 [un]; rw [real_inner_smul_left, mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ np.ne', one_mul]
      have cs0 : ∀ v, (orthGraph x).Adj v (c i) → ‖p‖ ^ 2 * cosSq x p v = β ^ 2 * sq x (c (i + 1)) v := fun v hv => by
        rw [cs, sqb, inner_un hv.symm.2]; ring
      have P := prescribe hd h hc tr hp {c i} (by
        intro u hu v hv; simp only [Finset.mem_singleton] at hu hv; subst hu hv; exact (orthGraph x).loopless.irrefl _)
      have P := mul_le_mul_of_nonneg_left P np.le
      rw [mul_one, mul_add, Finset.mul_sum, Finset.mul_sum, sum5 _ i, count_zero (Finset.mem_singleton_self _)] at P
      simp only [mul_left_comm (‖p‖ ^ 2)] at P
      rw [cs0 _ a1.symm, cs0 _ a5, cs (c (i + 2)), cs (c (i + 3)), inner_un (v := x (c (i + 1))) (w := x (c (i + 2))) a2.2, pp, t0,
        show sq x (c (i + 1)) (c (i + 1)) = 1 by rw [sqb, bb', one_pow]] at P
      have m1 : (({t ∈ bases (orthGraph x) | c (i + 1) ∈ t ∧ Disjoint t {c i}}.card : ℕ) : ℝ) ≤ TwoHoles.away (orthGraph x) (c (i + 1)) (c i) := by
        exact_mod_cast Finset.card_le_card fun t ht => by simp only [Finset.mem_filter, Finset.disjoint_singleton_right] at ht ⊢; exact ht
      have m4 : (({t ∈ bases (orthGraph x) | c (i + 4) ∈ t ∧ Disjoint t {c i}}.card : ℕ) : ℝ) ≤ TwoHoles.away (orthGraph x) (c (i + 4)) (c i) := by
        exact_mod_cast Finset.card_le_card fun t ht => by simp only [Finset.mem_filter, Finset.disjoint_singleton_right] at ht ⊢; exact ht
      have mr : ∀ v, {t ∈ bases (orthGraph x) | v ∈ t ∧ Disjoint t {c i}}.card ≤ r (orthGraph x) v := fun v =>
        Finset.card_le_card fun t ht => by simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1⟩
      have m2 : (({t ∈ bases (orthGraph x) | c (i + 2) ∈ t ∧ Disjoint t {c i}}.card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (mr _).trans hj
      have m3 : (({t ∈ bases (orthGraph x) | c (i + 3) ∈ t ∧ Disjoint t {c i}}.card : ℕ) : ℝ) ≤ r (orthGraph x) (c (i + 3)) := by exact_mod_cast mr _
      have bl : ∑ u ∈ blk (orthGraph x) c {c i}, ‖p‖ ^ 2 * cosSq x p u ≤ β ^ 2 * ∑ u ∈ near (orthGraph x) c i, sq x (c (i + 1)) u := by
        rw [Finset.mul_sum]
        have hs : blk (orthGraph x) c {c i} ⊆ near (orthGraph x) c i := by
          intro u hu
          simp only [blk, near, Finset.mem_filter, Finset.mem_singleton, exists_eq_left, Finset.disjoint_singleton_right] at hu ⊢
          exact hu
        rw [Finset.sum_congr rfl fun u hu => cs0 u (mem_near.1 (hs hu)).2.1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hs fun u _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg' _ _)
      have k1 := mul_le_mul_of_nonneg_right m1 (show 0 ≤ β ^ 2 * 1 by positivity)
      have k4 := mul_le_mul_of_nonneg_right m4 (mul_nonneg (sq_nonneg β) (tt_nonneg (x := x) (c := c) i))
      have k2 := mul_le_mul_of_nonneg_right m2 (sq_nonneg (α * ⟪a, un (x (c (i + 2)))⟫_ℝ + β * 0))
      have k3 := mul_le_mul_of_nonneg_right m3 (sq_nonneg (α * ⟪a, un (x (c (i + 3)))⟫_ℝ + β * ⟪b, un (x (c (i + 3)))⟫_ℝ))
      have k2' : 1 * (α * ⟪a, un (x (c (i + 2)))⟫_ℝ + β * 0) ^ 2 = α ^ 2 * tt x c (i + 1) := by rw [← t1, sqa]; ring
      rw [k2'] at k2
      rw [pp] at bl
      rw [hM]
      simp only [Nat.cast_zero, zero_mul, zero_add] at P
      linarith)
  refine ⟨main.1, ?_⟩
  have e1 : Km x c i + M = TwoHoles.away (orthGraph x) (c (i + 1)) (c i) + TwoHoles.away (orthGraph x) (c (i + 4)) (c i) + (near (orthGraph x) c i).card := by
    unfold Km
    rw [hM, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  linarith [main.2]

/-- The ring read backwards. -/
lemma rev (hc : Ring G c) : Ring G fun i => c (-i) :=
  ⟨fun a b e => neg_injective (hc.inj e), fun i => by
    have := hc.adj (-(i + 1))
    rw [(by decide : ∀ i : Fin 5, -(i + 1) + 1 = -i) i] at this
    exact this.symm⟩

lemma near_rev (i : Fin 5) : near G (fun i => c (-i)) (-i) = near G c i := by
  ext u; rw [mem_near, mem_near, neg_neg]
  exact and_congr_left fun _ => ⟨fun h j => by simpa using h (-j), fun h j => h (-j)⟩

lemma ix_neg (i : Fin 5) : -(-i + 1) = i + 4 ∧ -(-i + 2) = i + 3 ∧ -(-i + 3) = i + 2 ∧ -(-i + 4) = i + 1 ∧ -(i + 3) = -i + 2 := by revert i; decide

lemma tt_rev (i : Fin 5) : tt x (fun i => c (-i)) (-i) = tt x c i := by
  unfold tt; beta_reduce; rw [(ix_neg i).1, (ix_neg i).2.2.2.1, sq_comm]

/-- **(1)** for the direction towards `c (i - 1)`: the ray `c (i - 2)` is private. -/
theorem one_dir' (hd : HolesDecide (orthGraph x)) (h : IsKS x) (hc : Ring (orthGraph x) c) (tr : Meets (orthGraph x) c) (i : Fin 5)
    (hj : r (orthGraph x) (c (i + 3)) ≤ 1) :
    r (orthGraph x) (c (i + 2)) * tt x c (i + 3) < r (orthGraph x) (c (i + 2)) - 1 ∧
      Kp x c i ≤ TwoHoles.away (orthGraph x) (c (i + 1)) (c i) + TwoHoles.away (orthGraph x) (c (i + 4)) (c i) + (near (orthGraph x) c i).card -
        (r (orthGraph x) (c (i + 2)) - 1) / (r (orthGraph x) (c (i + 2)) - 1 - r (orthGraph x) (c (i + 2)) * tt x c (i + 3)) := by
  have tr' : Meets (orthGraph x) fun i => c (-i) := fun C hC => by obtain ⟨j, hj⟩ := tr C hC; exact ⟨-j, by simpa using hj⟩
  have n := ix_neg i
  have := one_dir hd h (rev hc) tr' (-i) (by rw [n.2.1]; exact hj)
  have T := tt_rev (x := x) (c := c) (i + 3)
  rw [n.2.2.2.2] at T
  have K : Km x (fun i => c (-i)) (-i) = Kp x c i := by
    unfold Km Kp; rw [near_rev, tt_rev]; beta_reduce; rw [n.1, n.2.2.2.1, neg_neg]
  rw [K, T, near_rev, n.1, n.2.2.1, n.2.2.2.1, neg_neg] at this
  refine ⟨this.1, this.2.trans (le_of_eq (by ring))⟩

/-! ### (2) and (3) -/

/-- The bases counted by `u` meet the ring in one ray only. -/
lemma mem_prs {i : Fin 5} {t : Finset V} : t ∈ prs G c i ↔ t ∈ bases G ∧ c i ∈ t ∧ ∀ u ∈ t, u ≠ c i → u ∈ only G c i := by simp [prs]

lemma prs_union (h4 : NoFourCycle G) (i : Fin 5) :
    ((prs G c i).biUnion fun t => t.erase (c i)) ⊆ only G c i ∧ ((prs G c i).biUnion fun t => t.erase (c i)).card = 2 * (prs G c i).card ∧
      ∀ g : V → ℝ, ∑ u ∈ (prs G c i).biUnion (fun t => t.erase (c i)), g u = ∑ t ∈ prs G c i, ∑ u ∈ t.erase (c i), g u := by
  have dj : ((prs G c i : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint fun t => t.erase (c i) := by
    intro s hs t ht hst
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    have hs := mem_prs.1 hs
    have ht := mem_prs.1 ht
    rw [Finset.mem_erase] at hu hu'
    exact hst (base_unique h4 hs.1 ht.1 hu.1 hu.2 hs.2.1 hu'.2 ht.2.1)
  refine ⟨fun u hu => ?_, ?_, fun g => Finset.sum_biUnion dj⟩
  · obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.1 hu
    rw [Finset.mem_erase] at hu
    exact (mem_prs.1 ht).2.2 u hu.2 hu.1
  · rw [Finset.card_biUnion dj, Finset.sum_const_nat fun t ht => ?_, mul_comm]
    rw [Finset.card_erase_of_mem (mem_prs.1 ht).2.1, (mem_bases.1 (mem_prs.1 ht).1).card_eq]

lemma prs_two (h4 : NoFourCycle G) (i : Fin 5) : 2 * (prs G c i).card ≤ (only G c i).card := by
  rw [← (prs_union h4 i).2.1]; exact Finset.card_le_card (prs_union h4 i).1

/-- A sum over `Fᵢ` in which every pair contributes `w`. -/
lemma pair_sum (h4 : NoFourCycle G) (i : Fin 5) {g : V → ℝ} {m w : ℝ} (h1 : ∀ u ∈ only G c i, g u ≤ m)
    (h2 : ∀ t ∈ prs G c i, ∑ u ∈ t.erase (c i), g u = w) :
    ∑ u ∈ only G c i, g u ≤ (((only G c i).card - 2 * (prs G c i).card : ℕ) : ℝ) * m + (prs G c i).card * w := by
  obtain ⟨s, e1, e2⟩ := prs_union (G := G) (c := c) h4 i
  rw [← Finset.sum_sdiff s, e2, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  have := Finset.sum_le_card_nsmul (only G c i \ (prs G c i).biUnion fun t => t.erase (c i)) g m fun u hu => h1 u (Finset.mem_sdiff.1 hu).1
  rw [Finset.card_sdiff_of_subset s, e1, nsmul_eq_mul] at this
  linarith

/-- In a pair the factors sum to 1. -/
lemma pair_one (hx : BowTies.IsRays x) {i : Fin 5} {y : V} (hy : (orthGraph x).Adj y (c i)) {t : Finset V} (ht : t ∈ prs (orthGraph x) c i) :
    ∑ u ∈ t.erase (c i), (1 - sq x y u) = 1 := by
  have ht := mem_prs.1 ht
  have := cosSq_base hx (hx.ne_zero y) (mem_bases.1 ht.1)
  rw [← Finset.add_sum_erase _ _ ht.2.1, cosSq_zero hy.2, zero_add] at this
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem ht.2.1, (mem_bases.1 ht.1).card_eq]
  unfold TwoHoles.sq; rw [this]; norm_num

lemma only_sum (h : IsKS x) (i : Fin 5) {y : V} (hy : (orthGraph x).Adj y (c i)) :
    ∑ u ∈ only (orthGraph x) c i, (1 - sq x y u) ≤ (((only (orthGraph x) c i).card - (prs (orthGraph x) c i).card : ℕ) : ℝ) := by
  have hx := ks_rays h
  have h4 := noFourCycle hx
  have two := prs_two (G := orthGraph x) (c := c) h4 i
  refine (pair_sum h4 i (m := 1) (w := 1) (fun u _ => by have := sq_nonneg' (x := x) y u; linarith) fun t ht => pair_one hx hy ht).trans (le_of_eq ?_)
  rw [mul_one, mul_one, ← Nat.cast_add]; congr 1; omega

/-- **(2)** for `K(xᵢ, xᵢ₋₁)`. -/
theorem Kp_pairs (h : IsKS x) (hc : Ring (orthGraph x) c) (i : Fin 5) :
    Kp x c i ≤ (((only (orthGraph x) c i).card - (prs (orthGraph x) c i).card : ℕ) : ℝ) + (thirds (orthGraph x) c (i + 4)).card +
      (thirds (orthGraph x) c i).card * tt x c i + TwoHoles.away (orthGraph x) (c (i + 1)) (c i) * (1 - tt x c i) := by
  have hx := ks_rays h
  have h4 := noFourCycle hx
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  rw [Kp, sum_near h4 hc]
  have h1 := only_sum h i a5
  have h2 : ∑ u ∈ thirds (orthGraph x) c i, (1 - sq x (c (i + 4)) u) = (thirds (orthGraph x) c i).card * tt x c i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun u hu => mate_factor hx a5 a1 (Finset.mem_filter.1 hu).1
  have h3 : ∑ u ∈ thirds (orthGraph x) c (i + 4), (1 - sq x (c (i + 4)) u) = (thirds (orthGraph x) c (i + 4)).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [sq_zero (mem_cn.1 (Finset.mem_filter.1 hu).1).1.symm]; simp
  linarith

/-- **(2)** for `K(xᵢ, xᵢ₊₁)`. -/
theorem Km_pairs (h : IsKS x) (hc : Ring (orthGraph x) c) (i : Fin 5) :
    Km x c i ≤ (((only (orthGraph x) c i).card - (prs (orthGraph x) c i).card : ℕ) : ℝ) + (thirds (orthGraph x) c i).card +
      (thirds (orthGraph x) c (i + 4)).card * tt x c i + TwoHoles.away (orthGraph x) (c (i + 4)) (c i) * (1 - tt x c i) := by
  have hx := ks_rays h
  have h4 := noFourCycle hx
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  rw [Km, sum_near h4 hc]
  have e := (ix i).2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 := only_sum h i a1.symm
  have h2 : ∑ u ∈ thirds (orthGraph x) c (i + 4), (1 - sq x (c (i + 1)) u) = (thirds (orthGraph x) c (i + 4)).card * tt x c i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu := (Finset.mem_filter.1 hu).1
    rw [e, cn_comm] at hu
    rw [mate_factor hx a1.symm a5.symm hu, tt, sq_comm]
  have h3 : ∑ u ∈ thirds (orthGraph x) c i, (1 - sq x (c (i + 1)) u) = (thirds (orthGraph x) c i).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [sq_zero (mem_cn.1 (Finset.mem_filter.1 hu).1).2.symm]; simp
  linarith

/-- **(3)** -/
theorem both_pairs (h : IsKS x) (hc : Ring (orthGraph x) c) (i : Fin 5) :
    Kp x c i + Km x c i ≤ kap (orthGraph x) c i + (((thirds (orthGraph x) c i).card : ℝ) + (thirds (orthGraph x) c (i + 4)).card - bb (orthGraph x) c i) * tt x c i +
      (((only (orthGraph x) c i).card - 2 * (prs (orthGraph x) c i).card : ℕ) : ℝ) * √(tt x c i) := by
  have hx := ks_rays h
  have h4 := noFourCycle hx
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  have e := (ix i).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF := pair_sum (G := orthGraph x) (c := c) h4 i (g := fun u => (1 - sq x (c (i + 4)) u) + (1 - sq x (c (i + 1)) u)) (m := 1 + √(tt x c i)) (w := 2)
    (fun u hu => two_factors hx a5.symm a1.symm (mem_near.1 (Finset.mem_filter.1 hu).1).2.1)
    (fun t ht => by rw [Finset.sum_add_distrib, pair_one hx a5 ht, pair_one hx a1.symm ht]; norm_num)
  rw [Finset.sum_add_distrib] at hF
  have h2 : ∑ u ∈ thirds (orthGraph x) c i, (1 - sq x (c (i + 4)) u) = (thirds (orthGraph x) c i).card * tt x c i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun u hu => mate_factor hx a5 a1 (Finset.mem_filter.1 hu).1
  have h3 : ∑ u ∈ thirds (orthGraph x) c (i + 4), (1 - sq x (c (i + 4)) u) = (thirds (orthGraph x) c (i + 4)).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [sq_zero (mem_cn.1 (Finset.mem_filter.1 hu).1).1.symm]; simp
  have h2' : ∑ u ∈ thirds (orthGraph x) c (i + 4), (1 - sq x (c (i + 1)) u) = (thirds (orthGraph x) c (i + 4)).card * tt x c i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu := (Finset.mem_filter.1 hu).1
    rw [e, cn_comm] at hu
    rw [mate_factor hx a1.symm a5.symm hu, tt, sq_comm]
  have h3' : ∑ u ∈ thirds (orthGraph x) c i, (1 - sq x (c (i + 1)) u) = (thirds (orthGraph x) c i).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [sq_zero (mem_cn.1 (Finset.mem_filter.1 hu).1).2.symm]; simp
  rw [Kp, Km, sum_near h4 hc, sum_near h4 hc, h2, h3, h2', h3']
  have two := prs_two (G := orthGraph x) (c := c) h4 i
  have ek : (kap (orthGraph x) c i : ℝ) = bb (orthGraph x) c i + (thirds (orthGraph x) c i).card + (thirds (orthGraph x) c (i + 4)).card +
    (((only (orthGraph x) c i).card - 2 * (prs (orthGraph x) c i).card : ℕ) : ℝ) + 2 * (prs (orthGraph x) c i).card := by
    unfold TwoHoles.kap; push_cast [two]; ring
  have eb : (bb (orthGraph x) c i : ℝ) = TwoHoles.away (orthGraph x) (c (i + 1)) (c i) + TwoHoles.away (orthGraph x) (c (i + 4)) (c i) := by unfold bb; push_cast; ring
  rw [ek, eb]
  linarith

end ThirteenHoles
