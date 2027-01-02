import MajorityOfCaps.Statement

/-! # All colourings by majority of ordinary caps (math-model 109b, section 1): main theorems

READ THIS.  `safe`, `prescriptions`, `traces`, `maximal`, `reach_values`.  No hypothesis. -/

open scoped InnerProductSpace
open TriangleRules Finset

namespace MajorityOfCaps

/-- The values of the text. -/
theorem reach_values : (List.range 9).map reach = [2, 3, 4, 6, 9, 13, 19, 28, 42] := by decide

/-- A cap contains no right angle (Bessel's inequality for two perpendicular vectors). -/
theorem cap_safe {p y z : E} (hy : y ∈ cap p) (hz : z ∈ cap p) : ⟪y, z⟫_ℝ ≠ 0 := fun o => by
  change ‖p‖ ^ 2 * ‖y‖ ^ 2 < 2 * ⟪p, y⟫_ℝ ^ 2 at hy; change ‖p‖ ^ 2 * ‖z‖ ^ 2 < 2 * ⟪p, z⟫_ℝ ^ 2 at hz
  have y0 : y ≠ 0 := fun k => by rw [k] at hy; simp at hy
  have z0 : z ≠ 0 := fun k => by rw [k] at hz; simp at hz
  have ny := norm_pos_iff.2 y0; have nz := norm_pos_iff.2 z0
  -- the squared norm of `p` minus its two projections
  set a := ⟪p, y⟫_ℝ / ‖y‖ ^ 2 with ha
  set b := ⟪p, z⟫_ℝ / ‖z‖ ^ 2 with hb
  have sq : 0 ≤ ‖p - a • y - b • z‖ ^ 2 := by positivity
  rw [← real_inner_self_eq_norm_sq] at sq
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, o, real_inner_comm y z, real_inner_self_eq_norm_sq, real_inner_comm p y, real_inner_comm p z] at sq
  have o' : ⟪z, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
  have e1 : ⟪p, y⟫_ℝ = a * ‖y‖ ^ 2 := by rw [ha]; field_simp
  have e2 : ⟪p, z⟫_ℝ = b * ‖z‖ ^ 2 := by rw [hb]; field_simp
  have c1 : ⟪y, p⟫_ℝ = ⟪p, y⟫_ℝ := real_inner_comm _ _
  have c2 : ⟪z, p⟫_ℝ = ⟪p, z⟫_ℝ := real_inner_comm _ _
  have g1 : ‖a • y‖ ^ 2 = a ^ 2 * ‖y‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have g2 : ‖b • z‖ ^ 2 = b ^ 2 * ‖z‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [c1, c2, o', e1, e2, g1, g2] at sq
  rw [e1] at hy; rw [e2] at hz
  have h1 : ‖p‖ ^ 2 < 2 * (a ^ 2 * ‖y‖ ^ 2) := by
    have : ‖p‖ ^ 2 * ‖y‖ ^ 2 < 2 * (a ^ 2 * ‖y‖ ^ 2) * ‖y‖ ^ 2 := by nlinarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  have h2 : ‖p‖ ^ 2 < 2 * (b ^ 2 * ‖z‖ ^ 2) := by
    have : ‖p‖ ^ 2 * ‖z‖ ^ 2 < 2 * (b ^ 2 * ‖z‖ ^ 2) * ‖z‖ ^ 2 := by nlinarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  nlinarith

/-- **Every region avoids right angles.** -/
theorem safe : Safe := by
  intro k R h
  induction h with
  | cap p _ => exact fun y z hy hz => cap_safe hy hz
  | maj k A B C _ _ _ a b c =>
    intro y z hy hz
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
      first | exact a y z (by assumption) (by assumption) | exact b y z (by assumption) (by assumption) | exact c y z (by assumption) (by assumption)

/-! ### Two prescriptions -/

theorem mem_cap_smul {p y : E} {c : ℝ} (c0 : c ≠ 0) : c • y ∈ cap p ↔ y ∈ cap p := by
  change ‖p‖ ^ 2 * ‖c • y‖ ^ 2 < 2 * ⟪p, c • y⟫_ℝ ^ 2 ↔ ‖p‖ ^ 2 * ‖y‖ ^ 2 < 2 * ⟪p, y⟫_ℝ ^ 2
  have h : 0 < c ^ 2 := by positivity
  rw [norm_smul, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, show ‖p‖ ^ 2 * (c ^ 2 * ‖y‖ ^ 2) = c ^ 2 * (‖p‖ ^ 2 * ‖y‖ ^ 2) by ring, show 2 * (c ^ 2 * ⟪p, y⟫_ℝ ^ 2) = c ^ 2 * (2 * ⟪p, y⟫_ℝ ^ 2) by ring]
  exact mul_lt_mul_iff_right₀ h

/-- Unit representatives with nonnegative product. -/
theorem units {y z : E} (y0 : y ≠ 0) (z0 : z ≠ 0) : ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ ‖a • y‖ = 1 ∧ ‖b • z‖ = 1 ∧ 0 ≤ ⟪a • y, b • z⟫_ℝ := by
  have ny := norm_pos_iff.2 y0; have nz := norm_pos_iff.2 z0
  have hb : ‖‖z‖⁻¹ • z‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nz.ne']
  have ha : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ny.ne']
  rcases le_total 0 ⟪‖y‖⁻¹ • y, ‖z‖⁻¹ • z⟫_ℝ with k | k
  · exact ⟨_, _, inv_ne_zero ny.ne', inv_ne_zero nz.ne', ha, hb, k⟩
  · exact ⟨-‖y‖⁻¹, _, neg_ne_zero.2 (inv_ne_zero ny.ne'), inv_ne_zero nz.ne', by rw [neg_smul, norm_neg, ha], hb, by rw [neg_smul, inner_neg_left]; linarith⟩

theorem one_one {y z : E} (y0 : y ≠ 0) (z0 : z ≠ 0) (o : ⟪y, z⟫_ℝ ≠ 0) : ∃ p ≠ 0, y ∈ cap p ∧ z ∈ cap p := by
  obtain ⟨a, b, a0, b0, ha, hb, c⟩ := units y0 z0
  have o' : ⟪a • y, b • z⟫_ℝ ≠ 0 := by rw [real_inner_smul_left, real_inner_smul_right]; exact mul_ne_zero a0 (mul_ne_zero b0 o)
  have c' := c.lt_of_ne' o'
  suffices h : ∃ p ≠ 0, a • y ∈ cap p ∧ b • z ∈ cap p by
    obtain ⟨p, p0, h1, h2⟩ := h
    exact ⟨p, p0, (mem_cap_smul a0).1 h1, (mem_cap_smul b0).1 h2⟩
  generalize a • y = Y at *; generalize b • z = Z at *
  have n : ‖Y + Z‖ ^ 2 = 2 + 2 * ⟪Y, Z⟫_ℝ := by rw [norm_add_sq_real, ha, hb]; ring
  refine ⟨Y + Z, fun k => by rw [k] at n; simp at n; linarith, ?_, ?_⟩
  · change ‖Y + Z‖ ^ 2 * ‖Y‖ ^ 2 < 2 * ⟪Y + Z, Y⟫_ℝ ^ 2
    rw [n, ha, inner_add_left, real_inner_self_eq_norm_sq, ha, real_inner_comm Y Z]; nlinarith
  · change ‖Y + Z‖ ^ 2 * ‖Z‖ ^ 2 < 2 * ⟪Y + Z, Z⟫_ℝ ^ 2
    rw [n, hb, inner_add_left, real_inner_self_eq_norm_sq, hb]; nlinarith

theorem zero_zero {y z : E} (y0 : y ≠ 0) (z0 : z ≠ 0) : ∃ p ≠ 0, y ∉ cap p ∧ z ∉ cap p := by
  obtain ⟨p, p1, hy, hz⟩ := RotatingSectors.exists_normal y z
  have p0 : p ≠ 0 := fun k => by rw [k] at p1; simp at p1
  have gen : ∀ y : E, y ≠ 0 → ⟪y, p⟫_ℝ = 0 → y ∉ cap p := fun y y0 h k => by
    change ‖p‖ ^ 2 * ‖y‖ ^ 2 < 2 * ⟪p, y⟫_ℝ ^ 2 at k
    rw [real_inner_comm, h] at k
    have := norm_pos_iff.2 y0; rw [p1] at k; nlinarith
  exact ⟨p, p0, gen y y0 hy, gen z z0 hz⟩

theorem one_zero {y z : E} (y0 : y ≠ 0) (z0 : z ≠ 0) (np : ∀ r : ℝ, y ≠ r • z) : ∃ p ≠ 0, y ∈ cap p ∧ z ∉ cap p := by
  obtain ⟨a, b, a0, b0, ha, hb, c⟩ := units y0 z0
  have np' : ∀ r : ℝ, a • y ≠ r • b • z := fun r k => np (a⁻¹ * (r * b)) (by rw [mul_smul, mul_smul, ← k, smul_smul, inv_mul_cancel₀ a0, one_smul])
  suffices h : ∃ p ≠ 0, a • y ∈ cap p ∧ b • z ∉ cap p by
    obtain ⟨p, p0, h1, h2⟩ := h
    exact ⟨p, p0, (mem_cap_smul a0).1 h1, fun k => h2 ((mem_cap_smul b0).2 k)⟩
  generalize a • y = Y at *; generalize b • z = Z at *
  set t := ⟪Y, Z⟫_ℝ with ht
  have t' : ⟪Z, Y⟫_ℝ = t := real_inner_comm _ _
  have s0 : 0 < 1 - t ^ 2 := by
    have h : ‖Y - t • Z‖ ^ 2 = 1 - t ^ 2 := by rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, ha, hb, ← ht, Real.norm_eq_abs, mul_one, sq_abs]; ring
    rw [← h]; have := norm_pos_iff.2 (sub_ne_zero.2 (np' t)); positivity
  by_cases z' : t = 0
  · refine ⟨Y, fun k => by rw [k] at ha; simp at ha, ?_, ?_⟩
    · change ‖Y‖ ^ 2 * ‖Y‖ ^ 2 < 2 * ⟪Y, Y⟫_ℝ ^ 2; rw [real_inner_self_eq_norm_sq, ha]; norm_num
    · change ¬‖Y‖ ^ 2 * ‖Z‖ ^ 2 < 2 * ⟪Y, Z⟫_ℝ ^ 2; rw [← ht, z', ha, hb]; norm_num
  have tp := c.lt_of_ne' z'
  set s := Real.sqrt (1 - t ^ 2) with hs
  have sp : 0 < s := Real.sqrt_pos.2 s0
  have s2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt s0.le
  have p1 : ⟪Y + (s - t) • Z, Y⟫_ℝ = s ^ 2 + s * t := by rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ha, t', s2]; ring
  have p2 : ⟪Y + (s - t) • Z, Z⟫_ℝ = s := by rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb, ← ht]; ring
  have n : ‖Y + (s - t) • Z‖ ^ 2 = 2 * s ^ 2 := by rw [norm_add_sq_real, real_inner_smul_right, norm_smul, ha, hb, ← ht, Real.norm_eq_abs, mul_one, sq_abs]; nlinarith
  refine ⟨Y + (s - t) • Z, fun k => by rw [k] at n; simp at n; exact sp.ne' n, ?_, ?_⟩
  · change ‖Y + (s - t) • Z‖ ^ 2 * ‖Y‖ ^ 2 < 2 * ⟪Y + (s - t) • Z, Y⟫_ℝ ^ 2
    rw [n, p1, ha]
    have : (s ^ 2 + s * t) ^ 2 = s ^ 2 * (1 + 2 * (s * t)) := by nlinarith
    have q := mul_pos (pow_pos sp 2) (mul_pos sp tp)
    rw [this]; nlinarith
  · change ¬‖Y + (s - t) • Z‖ ^ 2 * ‖Z‖ ^ 2 < 2 * ⟪Y + (s - t) • Z, Z⟫_ℝ ^ 2
    rw [n, p2, hb]; linarith

theorem two {V : Type} {x : V → E} (hx : BowTies.IsRays x) {S : Finset V} (i : FifteenOff.Indep x S) {D : Finset V} (hD : #D ≤ 2) : ∃ p ≠ 0, ∀ v ∈ D, x v ∈ cap p ↔ v ∈ S := by
  classical
  have pair : ∀ a b, ∃ p ≠ 0, (x a ∈ cap p ↔ a ∈ S) ∧ (x b ∈ cap p ↔ b ∈ S) := fun a b => by
    have a0 := hx.1 a; have b0 := hx.1 b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · have o : ⟪x a, x b⟫_ℝ ≠ 0 := by
        by_cases e : a = b
        · subst e; rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 a0)
        · exact i a ha b hb e
      obtain ⟨p, p0, h1, h2⟩ := one_one a0 b0 o
      exact ⟨p, p0, iff_of_true h1 ha, iff_of_true h2 hb⟩
    · obtain ⟨p, p0, h1, h2⟩ := one_zero a0 b0 (hx.2 b a fun e => hb (e ▸ ha))
      exact ⟨p, p0, iff_of_true h1 ha, iff_of_false h2 hb⟩
    · obtain ⟨p, p0, h1, h2⟩ := one_zero b0 a0 (hx.2 a b fun e => ha (e ▸ hb))
      exact ⟨p, p0, iff_of_false h2 ha, iff_of_true h1 hb⟩
    · obtain ⟨p, p0, h1, h2⟩ := zero_zero a0 b0
      exact ⟨p, p0, iff_of_false h1 ha, iff_of_false h2 hb⟩
  rcases D.eq_empty_or_nonempty with e | ⟨a, ha⟩
  · subst e; exact ⟨EuclideanSpace.single 0 1, fun k => by have := congrFun (congrArg WithLp.ofLp k) 0; simp at this, fun v hv => absurd hv (notMem_empty _)⟩
  obtain ⟨b, hb⟩ : ∃ b, D ⊆ {a, b} := by
    rcases (D.erase a).eq_empty_or_nonempty with e | ⟨b, hb⟩
    · exact ⟨a, fun v hv => by by_contra k; have : v ∈ D.erase a := mem_erase.2 ⟨fun q => k (by simp [q]), hv⟩; rw [e] at this; exact absurd this (notMem_empty _)⟩
    · refine ⟨b, fun v hv => ?_⟩
      by_cases q : v = a
      · simp [q]
      · have := card_le_one.1 (show #(D.erase a) ≤ 1 by rw [card_erase_of_mem ha]; omega) v (mem_erase.2 ⟨q, hv⟩) b hb
        simp [this]
  obtain ⟨p, p0, h1, h2⟩ := pair a b
  refine ⟨p, p0, fun v hv => ?_⟩
  rcases mem_insert.1 (hb hv) with e | e
  · rw [e]; exact h1
  · rw [mem_singleton.1 e]; exact h2

/-- **Any `reach k` prescriptions.** -/
theorem prescriptions : Prescriptions := by
  classical
  intro V x hx S i k
  induction k with
  | zero => intro D hD; obtain ⟨p, p0, h⟩ := two hx i hD; exact ⟨_, Region.cap p p0, h⟩
  | succ k ih =>
    intro D hD
    have hD : #D ≤ 3 * reach k / 2 := hD
    obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (s := D) (n := #D - reach k) (by omega)
    have c1 := card_sdiff_add_card_eq_card hA
    obtain ⟨B, hB, cB⟩ := exists_subset_card_eq (s := D \ A) (n := #D - reach k) (by omega)
    have BD : B ⊆ D := hB.trans sdiff_subset
    have c2 := card_sdiff_add_card_eq_card BD
    have di : Disjoint A B := disjoint_left.2 fun v a b => (mem_sdiff.1 (hB b)).2 a
    have c3 := card_union_of_disjoint di
    obtain ⟨R1, r1, h1⟩ := ih (D \ A) (by omega)
    obtain ⟨R2, r2, h2⟩ := ih (D \ B) (by omega)
    obtain ⟨R3, r3, h3⟩ := ih (A ∪ B) (by omega)
    refine ⟨maj R1 R2 R3, Region.maj k _ _ _ r1 r2 r3, fun v hv => ?_⟩
    change (x v ∈ R1 ∧ x v ∈ R2 ∨ x v ∈ R2 ∧ x v ∈ R3 ∨ x v ∈ R3 ∧ x v ∈ R1) ↔ v ∈ S
    by_cases a : v ∈ A
    · have := h2 v (mem_sdiff.2 ⟨hv, disjoint_left.1 di a⟩); have := h3 v (mem_union_left _ a); tauto
    · have := h1 v (mem_sdiff.2 ⟨hv, a⟩)
      by_cases b : v ∈ B
      · have := h3 v (mem_union_right _ b); tauto
      · have := h2 v (mem_sdiff.2 ⟨hv, b⟩); tauto

theorem reach_large (n : ℕ) : n ≤ reach n := by
  have h : ∀ n, n + 2 ≤ reach n := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => change n + 1 + 2 ≤ 3 * reach n / 2; omega
  have := h n; omega

/-- **The theorem.** -/
theorem traces : Traces := by
  classical
  intro V _ x hx S
  constructor
  · intro i
    obtain ⟨R, r, h⟩ := prescriptions V x hx S i _ univ (reach_large _)
    exact ⟨_, R, r, fun v => h v (mem_univ v)⟩
  · rintro ⟨k, R, r, h⟩ a ha b hb -
    exact safe k R r _ _ ((h a).2 ha) ((h b).2 hb)

/-- **Maximal sets.** -/
theorem maximal : Maximal := by
  intro V _ x hx S i mx k hk
  obtain ⟨R, r, h⟩ := prescriptions V x hx S i k S hk
  refine ⟨R, r, fun v => ⟨fun hv => ?_, fun hv => (h v hv).2 hv⟩⟩
  by_contra n
  obtain ⟨s, hs, o⟩ := mx v n
  exact safe k R r _ _ ((h s hs).2 hs) hv o

end MajorityOfCaps
