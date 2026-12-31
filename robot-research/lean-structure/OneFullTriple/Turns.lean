import OneFullTriple.Projection

/-! Section 1: the angles of a chain, and the bound `c(r) ≤ c_b`. -/

open scoped InnerProductSpace
open Real

set_option linter.unusedSectionVars false

namespace OneFullTriple

/-! ### Products of cosines -/

/-- The tangent of the cosine at `α`. -/
theorem cos_le_tangent {α θ : ℝ} (a0 : 0 < α) (a1 : α < π / 2) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) : cos θ ≤ cos α - sin α * (θ - α) := by
  have C : ConcaveOn ℝ (Set.Icc (-(π / 2)) (π / 2)) cos := strictConcaveOn_cos_Icc.concaveOn
  have ma : α ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, a1.le⟩
  have mt : θ ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, h1⟩
  rcases lt_trichotomy θ α with h | rfl | h
  · have := C.le_slope_of_hasDerivAt mt ma h (hasDerivAt_cos α)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := C.slope_le_of_hasDerivAt ma mt h (hasDerivAt_cos α)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

/-- **Concavity of `log cos`, with padding**: at most `n` angles in `[0, π/2]` with sum at least `σ` have product of cosines at most
`cos(σ/n)^n`. -/
theorem prod_cos_le {ι : Type*} (s : Finset ι) (θ : ι → ℝ) {n : ℕ} {σ : ℝ} (n0 : 0 < n) (hs : s.card ≤ n) (h0 : ∀ i ∈ s, 0 ≤ θ i)
    (h1 : ∀ i ∈ s, θ i ≤ π / 2) (σ0 : 0 < σ) (σ1 : σ / n < π / 2) (hσ : σ ≤ ∑ i ∈ s, θ i) : ∏ i ∈ s, cos (θ i) ≤ cos (σ / n) ^ n := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  set α := σ / n with hα
  have a0 : 0 < α := by positivity
  have c0 : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, σ1⟩
  have s0 : 0 < sin α := sin_pos_of_pos_of_lt_pi a0 (by linarith [pi_pos])
  set t := sin α / cos α with ht
  have t0 : 0 < t := by positivity
  have key : ∀ θ, 0 ≤ θ → θ ≤ π / 2 → cos θ ≤ cos α * exp (-(t * (θ - α))) := by
    intro θ h0 h1
    refine (cos_le_tangent a0 σ1 h0 h1).trans ?_
    have := add_one_le_exp (-(t * (θ - α)))
    have e : cos α - sin α * (θ - α) = cos α * (-(t * (θ - α)) + 1) := by rw [ht]; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left this c0.le
  have k0 := key 0 le_rfl (by linarith)
  rw [cos_zero] at k0
  calc ∏ i ∈ s, cos (θ i) ≤ ∏ i ∈ s, cos α * exp (-(t * (θ i - α))) :=
        Finset.prod_le_prod₀ (fun i hi => cos_nonneg_of_mem_Icc ⟨by linarith [h0 i hi, pi_pos], h1 i hi⟩) fun i hi => key _ (h0 i hi) (h1 i hi)
    _ = cos α ^ s.card * exp (-(t * (∑ i ∈ s, θ i - s.card * α))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← exp_sum]
        congr 2
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ cos α ^ s.card * exp (-(t * α)) ^ (n - s.card) := by
        rw [← exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
        have e : (n : ℝ) * α = σ := by rw [hα]; field_simp
        have : t * (n * α) ≤ t * ∑ i ∈ s, θ i := mul_le_mul_of_nonneg_left (e ▸ hσ) t0.le
        push_cast [hs]
        linarith
    _ ≤ cos α ^ s.card * cos α ^ (n - s.card) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le ?_ _) (by positivity)
        have : exp (-(t * α)) * exp (-(t * (0 - α))) = 1 := by rw [← exp_add, ← exp_zero]; congr 1; ring
        nlinarith [exp_pos (-(t * α))]
    _ = cos α ^ n := by rw [← pow_add, Nat.add_sub_cancel' hs]

/-! ### The angles of a chain -/

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {A : Finset P} {r u w a b z : P}

open InnerProductGeometry in
theorem Step.cos_angle (h : Step u w) (hw : w ≠ 0) : cos (angle u w) = ‖w‖ / ‖u‖ := by
  have := norm_pos_iff.2 hw
  have := h.norm_le
  have : 0 < ‖u‖ := by linarith
  rw [InnerProductGeometry.cos_angle, h]
  field_simp

open InnerProductGeometry in
theorem Step.angle_lt (h : Step u w) (hw : w ≠ 0) : angle u w < π / 2 := by
  have h1 := norm_pos_iff.2 hw
  have := h.norm_le
  have : 0 < cos (angle u w) := by rw [h.cos_angle hw]; exact div_pos h1 (by linarith)
  by_contra hh
  exact absurd this (not_lt.2 (cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hh) (by linarith [angle_le_pi u w, pi_pos])))

/-- What the text uses of a shortest chain: `n` turns `θ k < π/2` with sum at least `π`; the product of the cosines is
`1/|z|²`, `|z| ≤ |r|`; the lengths decrease. -/
structure Turning (A : Finset P) (r : P) (n : ℕ) (f : ℕ → P) (θ : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ θ k
  lt : ∀ k < n, θ k < π / 2
  sum : π ≤ ∑ k ∈ Finset.range n, θ k
  cos : ∀ k < n, cos (θ k) = ‖f (k + 1)‖ / ‖f k‖
  prod : ∏ k ∈ Finset.range n, Real.cos (θ k) = (‖f 0‖ ^ 2)⁻¹
  pos : ∀ k ≤ n, 0 < ‖f k‖
  anti : ∀ k < n, ‖f (k + 1)‖ ≤ ‖f k‖
  start : ‖f 0‖ ≤ ‖r‖
  last : ‖f n‖ = ‖f 0‖⁻¹
  /-- the inner slopes belong to different pairs -/
  count : ∀ (S : Finset ℕ) (B : Finset P), (∀ k ∈ S, 0 < k ∧ k < n ∧ ∃ T ∈ B, f k = T ∨ f k = opp T) → S.card ≤ B.card
  opt : ∀ k, 0 < k → k < n → IsOption A (f k)

open InnerProductGeometry in
theorem exists_turning (h0 : (0 : P) ∉ A) (h : Blocks A r) : ∃ n f θ, Turning A r n f θ := by
  obtain ⟨n, f, n0, hf, z0, hr, he, hd⟩ := exists_chain h0 h
  have ne : ∀ k ≤ n, f k ≠ 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · exact z0
    · rcases hk.lt_or_eq with h | rfl
      · exact (hf.opt k k0 h).ne_zero h0
      · rw [he]; exact opp_ne z0
  have np : ∀ k ≤ n, 0 < ‖f k‖ := fun k hk => norm_pos_iff.2 (ne k hk)
  have hc : ∀ k < n, Real.cos (angle (f k) (f (k + 1))) = ‖f (k + 1)‖ / ‖f k‖ := fun k hk => (hf.step k hk).cos_angle (ne _ hk)
  have hl : ‖f n‖ = ‖f 0‖⁻¹ := by rw [he, norm_opp]
  refine ⟨n, f, fun k => angle (f k) (f (k + 1)), fun k => angle_nonneg _ _, fun k hk => (hf.step k hk).angle_lt (ne _ hk), ?_, hc, ?_, np,
    fun k hk => (hf.step k hk).norm_le, hr.norm_le, hl, ?_, hf.opt⟩
  · have : ∀ m, angle (f 0) (f (m + 1)) ≤ ∑ k ∈ Finset.range (m + 1), angle (f k) (f (k + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ]; linarith [angle_le_angle_add_angle (f 0) (f (m + 1)) (f (m + 1 + 1))]
    have := this (n - 1)
    rw [show n - 1 + 1 = n by omega, he] at this
    refine le_trans (le_of_eq ?_) this
    have := sq_pos z0
    rw [opp, angle_neg_right, angle_smul_right_of_pos _ _ (by positivity), angle_self z0, sub_zero]
  · rw [Finset.prod_congr rfl fun k hk => hc k (Finset.mem_range.1 hk)]
    have : ∀ m ≤ n, ∏ k ∈ Finset.range m, ‖f (k + 1)‖ / ‖f k‖ = ‖f m‖ / ‖f 0‖ := by
      intro m
      induction m with
      | zero => intro _; simp [(np 0 (by omega)).ne']
      | succ m ih =>
        intro hm
        have := np m (by omega)
        rw [Finset.prod_range_succ, ih (by omega)]; field_simp
    rw [this n le_rfl, hl, sq, mul_inv, div_eq_mul_inv]
  · intro S B hS
    choose! g1 g2 g g3 using hS
    refine Finset.card_le_card_of_injOn (fun k => g k) (fun k hk => (g3 k hk).1) fun i hi j hj e => ?_
    simp only at e
    have key : ∀ i ∈ S, ∀ j ∈ S, g i = g j → ¬i < j := by
      intro i hi j hj e hij
      obtain ⟨n1, n2⟩ := hd i j (g1 i hi) hij (g2 j hj)
      have a1 := (g3 i hi).2
      have a2 := (g3 j hj).2
      rw [e] at a1
      rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rw [a1, a2] at n1 n2
      · exact n1 rfl
      · exact n2 (opp_opp _).symm
      · exact n2 rfl
      · exact n1 rfl
    have := key i hi j hj e
    have := key j hj i hi e.symm
    omega

theorem Turning.le_card {n : ℕ} {f : ℕ → P} {θ : ℕ → ℝ} (t : Turning A r n f θ) : n ≤ A.card + 1 := by
  have := t.count (Finset.Ioo 0 n) A fun k hk => ⟨(Finset.mem_Ioo.1 hk).1, (Finset.mem_Ioo.1 hk).2, t.opt k (Finset.mem_Ioo.1 hk).1 (Finset.mem_Ioo.1 hk).2⟩
  rw [Nat.card_Ioo] at this
  omega

theorem Turning.three_le {n : ℕ} {f : ℕ → P} {θ : ℕ → ℝ} (t : Turning A r n f θ) : 3 ≤ n := by
  by_contra h
  have h3 := t.sum
  interval_cases n
  · simp at h3; linarith [pi_pos]
  · have := t.lt 0 (by omega)
    simp at h3; linarith [pi_pos]
  · have := t.lt 0 (by omega)
    have := t.lt 1 (by omega)
    simp [Finset.sum_range_succ] at h3; linarith [pi_pos]

/-- **No obstruction for fewer than two pairs.** -/
theorem two_le_card (h0 : (0 : P) ∉ A) (h : Blocks A r) : 2 ≤ A.card := by
  obtain ⟨n, f, θ, t⟩ := exists_turning h0 h
  have := t.le_card
  have := t.three_le
  omega

theorem angle_small {b : ℕ} (hb : 2 ≤ b) : π / (b + 1) < π / 2 := by
  have : (2 : ℝ) ≤ b := by exact_mod_cast hb
  exact div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)

theorem p_pos {b : ℕ} (hb : 2 ≤ b) : 0 < p b :=
  pow_pos (cos_pos_of_mem_Ioo ⟨by have : 0 < π / (b + 1) := by positivity
                                  linarith [pi_pos], angle_small hb⟩) _

/-- `1/|r|² ≤ p_b`. -/
theorem inv_sq_le (h0 : (0 : P) ∉ A) (h : Blocks A r) {b : ℕ} (hb : A.card ≤ b) : (‖r‖ ^ 2)⁻¹ ≤ p b := by
  have h2 := two_le_card h0 h
  obtain ⟨n, f, θ, t⟩ := exists_turning h0 h
  have h1 := t.le_card
  have hz := t.pos 0 (by omega)
  refine (inv_anti₀ (pow_pos hz 2) (pow_le_pow_left₀ hz.le t.start 2)).trans ?_
  rw [← t.prod]
  have := prod_cos_le (Finset.range n) θ (n := b + 1) (σ := π) (by omega) (by rw [Finset.card_range]; omega) (fun k _ => t.nonneg k)
    (fun k hk => (t.lt k (Finset.mem_range.1 hk)).le) pi_pos (by push_cast; exact angle_small (by omega)) t.sum
  push_cast at this
  exact this

/-- `c = q/(1+q)` for `q = 1/|r|²`. -/
theorem overlap_le_iff {q : ℝ} (hq : 0 < q) (r : P) (hr : r ≠ 0) : overlap r ≤ q / (1 + q) ↔ (‖r‖ ^ 2)⁻¹ ≤ q := by
  have := sq_pos hr
  rw [overlap, inv_le_comm₀ this hq, inv_le_comm₀ (by positivity) (by positivity), inv_div, add_div, div_self hq.ne', one_div]
  constructor <;> intro h <;> linarith

theorem Blocks.ne_zero (h0 : (0 : P) ∉ A) (h : Blocks A r) : r ≠ 0 := by
  obtain ⟨n, f, θ, t⟩ := exists_turning h0 h
  have := t.pos 0 (by omega)
  have := t.start
  exact norm_pos_iff.1 (by linarith)

/-- **Section 1 (1).**  If `b` binary pairs prevent the selection of `r`, then `c(r) ≤ c_b`. -/
theorem overlap_le (h0 : (0 : P) ∉ A) (h : Blocks A r) {b : ℕ} (hb : A.card ≤ b) : overlap r ≤ bound b :=
  (overlap_le_iff (p_pos ((two_le_card h0 h).trans hb)) r (h.ne_zero h0)).2 (inv_sq_le h0 h hb)

end OneFullTriple
