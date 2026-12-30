import LocalAngles.Rot
import LocalAngles.Roots

/-! # One attachment with two whole-number parameters (049f, section 6) -/

open scoped Matrix
open CriticalFields

namespace LocalAngles

/-- `(b + t c)/√(1+t²)` with `c = q × b`: the new pole, orthogonal to `q`. -/
noncomputable def poleAt (q b : R3) (t : ℕ) : R3 := (√((1 + t ^ 2 : ℕ) : ℝ))⁻¹ • (b + (t : ℝ) • (q ⨯₃ b))
/-- `(q + s r)/√(1+s²)` with `r = q × p`: the second axis of the new piece. -/
noncomputable def armAt (q p : R3) (s : ℕ) : R3 := (√((1 + s ^ 2 : ℕ) : ℝ))⁻¹ • (q + (s : ℝ) • (q ⨯₃ p))

theorem root_pos (t : ℕ) : 0 < √((1 + t ^ 2 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
theorem root_sq (t : ℕ) : √((1 + t ^ 2 : ℕ) : ℝ) ^ 2 = 1 + (t : ℝ) ^ 2 := by
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring

/-- Dot products with a combination of `b` and `c = q × b`. -/
theorem comb_dot {q b : R3} (h : ON q b) (β γ β' γ' : ℝ) :
    (β • b + γ • (q ⨯₃ b)) ⬝ᵥ (β' • b + γ' • (q ⨯₃ b)) = β * β' + γ * γ' := by
  have b' : (q ⨯₃ b) ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact dot_cross_self q b
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h.vv, h.ww, b', dot_cross_self,
    smul_eq_mul]; ring

theorem poleAt_on {q b : R3} (h : ON q b) (t : ℕ) : ON q (poleAt q b t) := by
  refine ⟨h.pp, ?_, ?_⟩
  · have e := comb_dot h 1 t 1 t
    rw [one_smul] at e
    have := (root_pos t).ne'
    rw [poleAt, smul_dotProduct, dotProduct_smul, e, smul_eq_mul, smul_eq_mul]
    field_simp
    rw [root_sq]
  · simp [poleAt, h.pv]

theorem armAt_on {q p : R3} (h : ON q p) (s : ℕ) : ON p (armAt q p s) := by
  have h' : ON p q := h.symm
  have e : armAt q p s = (√((1 + s ^ 2 : ℕ) : ℝ))⁻¹ • ((1 : ℝ) • q + (-(s : ℝ)) • (p ⨯₃ q)) := by
    rw [armAt, one_smul, neg_smul, ← smul_neg, cross_anticomm]
  refine ⟨h.vv, ?_, ?_⟩
  · have e' := comb_dot h' 1 (-(s : ℝ)) 1 (-(s : ℝ))
    have := (root_pos s).ne'
    rw [e, smul_dotProduct, dotProduct_smul, e', smul_eq_mul, smul_eq_mul]
    field_simp
    rw [root_sq]
    try ring
  · simp [armAt, h.vp]

theorem armAt_q {q p : R3} (h : ON q p) (s : ℕ) : armAt q p s ⬝ᵥ q = (√((1 + s ^ 2 : ℕ) : ℝ))⁻¹ := by
  have : (q ⨯₃ p) ⬝ᵥ q = 0 := by rw [dotProduct_comm]; exact dot_self_cross q p
  simp [armAt, h.pp, this]

theorem third_eq {q p : R3} (h : ON q p) (s : ℕ) :
    p ⨯₃ armAt q p s = (√((1 + s ^ 2 : ℕ) : ℝ))⁻¹ • ((s : ℝ) • q - q ⨯₃ p) := by
  have e1 : p ⨯₃ (q ⨯₃ p) = q := h.cross_v
  have e2 : p ⨯₃ q = -(q ⨯₃ p) := (cross_anticomm q p).symm
  rw [armAt, map_smul, map_add, map_smul, e1, e2, neg_add_eq_sub]

theorem third_q {q p : R3} (h : ON q p) (s : ℕ) :
    (p ⨯₃ armAt q p s) ⬝ᵥ q = (√((1 + s ^ 2 : ℕ) : ℝ))⁻¹ * s := by
  have : (q ⨯₃ p) ⬝ᵥ q = 0 := by rw [dotProduct_comm]; exact dot_self_cross q p
  rw [third_eq h]; simp [h.pp, this]

/-! ### Rational local values -/

/-- A neighbour of `q` in the parent and the new pole. -/
theorem cs_pole {q b : R3} (h : ON q b) (t : ℕ) {β γ : ℝ} (hβ : β ∈ (⊥ : Subfield ℝ)) (hγ : γ ∈ (⊥ : Subfield ℝ)) :
    cs (β • b + γ • (q ⨯₃ b)) (poleAt q b t) ∈ (⊥ : Subfield ℝ) := by
  have e := comb_dot h β γ 1 t
  have e1 := comb_dot h 1 t 1 t
  have e2 := comb_dot h β γ β γ
  rw [one_smul] at e e1
  rw [poleAt, cs_smul_right (inv_ne_zero (root_pos t).ne'), cs, e, e1, e2]
  have ht : (t : ℝ) ∈ (⊥ : Subfield ℝ) := natCast_mem _ t
  exact div_mem (pow_mem (add_mem (mul_mem hβ (one_mem _)) (mul_mem hγ ht)) 2)
    (mul_mem (add_mem (mul_mem hβ hβ) (mul_mem hγ hγ)) (add_mem (mul_mem (one_mem _) (one_mem _)) (mul_mem ht ht)))

/-- A neighbour of the new pole in the new piece and `q`. -/
theorem cs_arm {q p : R3} (h : ON q p) (s : ℕ) {B C : ℝ} (hB : B ∈ (⊥ : Subfield ℝ)) (hC : C ∈ (⊥ : Subfield ℝ)) :
    cs (B • armAt q p s + C • (p ⨯₃ armAt q p s)) q ∈ (⊥ : Subfield ℝ) := by
  have e2 := comb_dot (armAt_on h s) B C B C
  have hs : (s : ℝ) ∈ (⊥ : Subfield ℝ) := natCast_mem _ s
  rw [cs, e2, h.pp, add_dotProduct, smul_dotProduct, smul_dotProduct, armAt_q h, third_q h, smul_eq_mul, smul_eq_mul]
  have : (B * (√((1 + s ^ 2 : ℕ) : ℝ))⁻¹ + C * ((√((1 + s ^ 2 : ℕ) : ℝ))⁻¹ * s)) ^ 2 = (B + C * s) ^ 2 / (1 + (s : ℝ) ^ 2) := by
    rw [← root_sq]; have := (root_pos s).ne'; field_simp
  rw [this]
  exact div_mem (div_mem (pow_mem (add_mem hB (mul_mem hC hs)) 2) (add_mem (one_mem _) (pow_mem hs 2)))
    (mul_mem (add_mem (mul_mem hB hB) (mul_mem hC hC)) (one_mem _))

/-! ### Coordinates in a field, and back -/

theorem poleAt_in {F : Subfield ℝ} {q b : R3} (hq : In F q) (hb : In F b) {t : ℕ}
    (ht : √((1 + t ^ 2 : ℕ) : ℝ) ∈ F) : In F (poleAt q b t) :=
  (hb.add ((hq.cross hb).smul (natCast_mem F t))).smul (inv_mem ht)

theorem armAt_in {F : Subfield ℝ} {q p : R3} (hq : In F q) (hp : In F p) {s : ℕ}
    (hs : √((1 + s ^ 2 : ℕ) : ℝ) ∈ F) : In F (armAt q p s) :=
  (hq.add ((hq.cross hp).smul (natCast_mem F s))).smul (inv_mem hs)

/-- The projector of a unit ray, applied to a vector. -/
theorem proj_in {F : Subfield ℝ} {y q : R3} (hy : y ⬝ᵥ y = 1) (h : ∀ i j, y i / y j ∈ F) (hq : In F q) :
    In F ((y ⬝ᵥ q) • y) := by
  intro i
  have o : ∀ i j, y i * y j ∈ F := fun i j => by simpa [hy] using outer_mem h i j
  have : ((y ⬝ᵥ q) • y) i = ∑ j, y i * y j * q j := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  rw [this]; exact sum_mem fun j _ => mul_mem (o i j) (hq j)

/-- From `v = armAt q p s` and `q`: the vector `r = q × p`. -/
theorem arm_back {F : Subfield ℝ} {q p : R3} (h : ON q p) {s : ℕ} (hs : 0 < s) (hq : In F q)
    (hv : ∀ i j, armAt q p s i / armAt q p s j ∈ F) : In F (q ⨯₃ p) := by
  have := proj_in (armAt_on h s).vv hv hq
  rw [armAt_q h] at this
  have e : q ⨯₃ p = (s : ℝ)⁻¹ • ((1 + (s : ℝ) ^ 2) • ((√((1 + s ^ 2 : ℕ) : ℝ))⁻¹ • armAt q p s) - q) := by
    have h0 := (root_pos s).ne'
    have h1 : (s : ℝ) ≠ 0 := by positivity
    rw [armAt, smul_smul, smul_smul, ← root_sq,
      show √((1 + s ^ 2 : ℕ) : ℝ) ^ 2 * (√((1 + s ^ 2 : ℕ) : ℝ))⁻¹ * (√((1 + s ^ 2 : ℕ) : ℝ))⁻¹ = 1 by field_simp,
      one_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h1, one_smul]
  rw [e]
  exact ((this.smul (add_mem (one_mem _) (pow_mem (natCast_mem F s) 2))).sub hq).smul (inv_mem (natCast_mem F s))

/-- From the child's pole at `(p + t (v × p))/√(1+t²)` and `p`: the vector `v × p`. -/
theorem pole_back {F : Subfield ℝ} {q b : R3} (h : ON q b) {t : ℕ} (ht : 0 < t) (hb : In F b)
    (hv : ∀ i j, poleAt q b t i / poleAt q b t j ∈ F) : In F (q ⨯₃ b) := by
  have := proj_in (poleAt_on h t).vv hv hb
  have e0 : poleAt q b t ⬝ᵥ b = (√((1 + t ^ 2 : ℕ) : ℝ))⁻¹ := by
    have b' : (q ⨯₃ b) ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact dot_cross_self q b
    simp [poleAt, h.vv, b']
  rw [e0] at this
  have e : q ⨯₃ b = (t : ℝ)⁻¹ • ((1 + (t : ℝ) ^ 2) • ((√((1 + t ^ 2 : ℕ) : ℝ))⁻¹ • poleAt q b t) - b) := by
    have h0 := (root_pos t).ne'
    have h1 : (t : ℝ) ≠ 0 := by positivity
    rw [poleAt, smul_smul, smul_smul, ← root_sq,
      show √((1 + t ^ 2 : ℕ) : ℝ) ^ 2 * (√((1 + t ^ 2 : ℕ) : ℝ))⁻¹ * (√((1 + t ^ 2 : ℕ) : ℝ))⁻¹ = 1 by field_simp,
      one_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h1, one_smul]
  rw [e]
  exact ((this.smul (add_mem (one_mem _) (pow_mem (natCast_mem F t) 2))).sub hb).smul (inv_mem (natCast_mem F t))

/-- `√D` from `p` itself. -/
theorem root_of_pole {F : Subfield ℝ} {q b : R3} (h : ON q b) {t : ℕ} (hb : In F b)
    (hp : In F (poleAt q b t)) : √((1 + t ^ 2 : ℕ) : ℝ) ∈ F := by
  have b' : (q ⨯₃ b) ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact dot_cross_self q b
  have := hp.dot hb
  rw [show poleAt q b t ⬝ᵥ b = (√((1 + t ^ 2 : ℕ) : ℝ))⁻¹ by simp [poleAt, h.vv, b']] at this
  rw [← inv_inv √((1 + t ^ 2 : ℕ) : ℝ)]; exact inv_mem this

/-- `√D` from `r = q × p`. -/
theorem root_of_cross {F : Subfield ℝ} {q b : R3} (h : ON q b) {t : ℕ} (hq : In F q) (hb : In F b)
    (hr : In F (q ⨯₃ poleAt q b t)) : √((1 + t ^ 2 : ℕ) : ℝ) ∈ F := by
  have := hr.dot (hq.cross hb)
  have e : (q ⨯₃ poleAt q b t) ⬝ᵥ (q ⨯₃ b) = (√((1 + t ^ 2 : ℕ) : ℝ))⁻¹ := by
    have b' : (q ⨯₃ b) ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact dot_cross_self q b
    rw [cross_dot_cross, h.pp, h.pv]
    simp [poleAt, h.vv, b']
  rw [e] at this
  rw [← inv_inv √((1 + t ^ 2 : ℕ) : ℝ)]; exact inv_mem this

/-! ### Only finitely many bad parameters -/

theorem zero_frame {q b a : R3} (h : ON q b) (h1 : b ⬝ᵥ a = 0) (h2 : (q ⨯₃ b) ⬝ᵥ a = 0) : q ⨯₃ a = 0 := by
  rw [dotProduct_comm] at h1 h2
  rw [← pt_fr h a, pt, fr]
  simp [h1, h2]

/-- Any set of excluded real numbers that is finite leaves a positive multiple of `M`. -/
theorem exists_multiple {B : Set ℝ} (hB : B.Finite) {M : ℕ} (hM : 0 < M) : ∃ t : ℕ, 0 < t ∧ M ∣ t ∧ (t : ℝ) ∉ B := by
  have inj : Function.Injective fun n : ℕ => ((M * (n + 1) : ℕ) : ℝ) := fun m n e => by
    have : M * (m + 1) = M * (n + 1) := Nat.cast_injective (R := ℝ) e
    simpa [hM.ne'] using this
  obtain ⟨n, hn⟩ := (hB.preimage inj.injOn).infinite_compl.nonempty
  exact ⟨M * (n + 1), by positivity, dvd_mul_right _ _, hn⟩

/-- If `x · a` and `x · (a × p)` are not 0, then `x` is neither orthogonal nor parallel to `a`. -/
theorem avoid_of {x a p : R3} (h1 : x ⬝ᵥ a ≠ 0) (h2 : x ⬝ᵥ (a ⨯₃ p) ≠ 0) : Avoid x a := by
  refine ⟨h1, fun e => h2 ?_⟩
  rw [triple_product_permutation, triple_product_permutation, e, dotProduct_zero]

theorem cross_cross_ne {q a : R3} (hq : q ⬝ᵥ q = 1) (h : q ⨯₃ a ≠ 0) : q ⨯₃ (a ⨯₃ q) ≠ 0 := by
  have n := cross_ne_comm h
  rw [Ne, cross_zero_iff, hq, dot_cross_self a q]
  simpa using n

theorem poleAt_bad {q b a : R3} (h : ON q b) (ha : q ⨯₃ a ≠ 0) :
    {t : ℝ | (b + t • (q ⨯₃ b)) ⬝ᵥ a = 0}.Finite := by
  refine (quad_finite (a := 0) (b := (q ⨯₃ b) ⬝ᵥ a) (c := b ⬝ᵥ a) fun e => ha (zero_frame h e.2.2 e.2.1)).subset
    fun t ht => ?_
  rw [Set.mem_ofPred_eq, add_dotProduct, smul_dotProduct, smul_eq_mul] at ht
  rw [Set.mem_ofPred_eq]; linear_combination ht

theorem armAt_bad {q p z a : R3} (h : ON q p) (hz : z 1 ≠ 0 ∨ z 2 ≠ 0) (ha : p ⨯₃ a ≠ 0) :
    {s : ℝ | (z 0 * √(1 + s ^ 2)) * (p ⬝ᵥ a) + z 1 * (q ⬝ᵥ a + s * ((q ⨯₃ p) ⬝ᵥ a)) +
      z 2 * (s * (q ⬝ᵥ a) - (q ⨯₃ p) ⬝ᵥ a) = 0}.Finite := by
  set P := p ⬝ᵥ a
  set Q := q ⬝ᵥ a with hQ
  set R := (q ⨯₃ p) ⬝ᵥ a with hR
  refine (quad_finite (a := (z 1 * R + z 2 * Q) ^ 2 - z 0 ^ 2 * P ^ 2)
    (b := 2 * (z 1 * Q - z 2 * R) * (z 1 * R + z 2 * Q)) (c := (z 1 * Q - z 2 * R) ^ 2 - z 0 ^ 2 * P ^ 2) ?_).subset
    fun s hs => ?_
  · rintro ⟨e1, e2, e3⟩
    have both : z 1 * R + z 2 * Q = 0 ∧ z 1 * Q - z 2 * R = 0 := by
      have : (z 1 * Q - z 2 * R) * (z 1 * R + z 2 * Q) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · rw [h] at e3
        have : (z 1 * R + z 2 * Q) ^ 2 = 0 := by linarith
        exact ⟨pow_eq_zero_iff two_ne_zero |>.1 this, h⟩
      · rw [h] at e1
        have : (z 1 * Q - z 2 * R) ^ 2 = 0 := by linarith
        exact ⟨h, pow_eq_zero_iff two_ne_zero |>.1 this⟩
    obtain ⟨b1, b2⟩ := both
    have hs : z 1 ^ 2 + z 2 ^ 2 ≠ 0 := by rcases hz with h | h <;> positivity
    have hQ0 : Q = 0 := by
      have : (z 1 ^ 2 + z 2 ^ 2) * Q = 0 := by linear_combination z 2 * b1 + z 1 * b2
      exact (mul_eq_zero.1 this).resolve_left hs
    have hR0 : R = 0 := by
      have : (z 1 ^ 2 + z 2 ^ 2) * R = 0 := by linear_combination z 1 * b1 - z 2 * b2
      exact (mul_eq_zero.1 this).resolve_left hs
    refine ha (zero_frame h.symm hQ0 ?_)
    rw [← cross_anticomm, neg_dotProduct, ← hR, hR0, neg_zero]
  · rw [Set.mem_ofPred_eq] at hs ⊢
    have r : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have : (z 1 * (Q + s * R) + z 2 * (s * Q - R)) ^ 2 = z 0 ^ 2 * P ^ 2 * (1 + s ^ 2) := by
      rw [← r, show z 1 * (Q + s * R) + z 2 * (s * Q - R) = -((z 0 * √(1 + s ^ 2)) * P) by linear_combination hs]; ring
    linear_combination this

/-- **The choice of `t`.** -/
theorem exists_t {q b : R3} (h : ON q b) (A : Finset R3) (hA : ∀ a ∈ A, q ⨯₃ a ≠ 0) {M : ℕ} (hM : 0 < M) :
    ∃ t : ℕ, 0 < t ∧ M ∣ t ∧ ∀ a ∈ A, Avoid (poleAt q b t) a := by
  have fin : (⋃ a ∈ A, ({t : ℝ | (b + t • (q ⨯₃ b)) ⬝ᵥ a = 0} ∪ {t : ℝ | (b + t • (q ⨯₃ b)) ⬝ᵥ (a ⨯₃ q) = 0})).Finite :=
    A.finite_toSet.biUnion fun a ha =>
      (poleAt_bad h (hA a ha)).union (poleAt_bad h (cross_cross_ne h.pp (hA a ha)))
  obtain ⟨t, t0, ht, hb⟩ := exists_multiple fin hM
  refine ⟨t, t0, ht, fun a ha => ?_⟩
  simp only [Set.mem_iUnion, not_exists, Set.mem_union, not_or, Set.mem_ofPred_eq] at hb
  obtain ⟨h1, h2⟩ := hb a ha
  have h0 := inv_ne_zero (root_pos t).ne'
  exact avoid_of (p := q) (by rw [poleAt, smul_dotProduct]; exact smul_ne_zero h0 h1)
    (by rw [poleAt, smul_dotProduct]; exact smul_ne_zero h0 h2)

/-- **The choice of `s`.** -/
theorem exists_s {q p : R3} (h : ON q p) (Z A : Finset R3) (hZ : ∀ z ∈ Z, z 1 ≠ 0 ∨ z 2 ≠ 0)
    (hA : ∀ a ∈ A, p ⨯₃ a ≠ 0) {M : ℕ} (hM : 0 < M) :
    ∃ s : ℕ, 0 < s ∧ M ∣ s ∧ ∀ z ∈ Z, ∀ a ∈ A, Avoid (pt p (armAt q p s) z) a := by
  let B : R3 → R3 → Set ℝ := fun z a => {s : ℝ | (z 0 * √(1 + s ^ 2)) * (p ⬝ᵥ a) +
    z 1 * (q ⬝ᵥ a + s * ((q ⨯₃ p) ⬝ᵥ a)) + z 2 * (s * (q ⬝ᵥ a) - (q ⨯₃ p) ⬝ᵥ a) = 0}
  have fin : (⋃ z ∈ Z, ⋃ a ∈ A, (B z a ∪ B z (a ⨯₃ p))).Finite :=
    Z.finite_toSet.biUnion fun z hz => A.finite_toSet.biUnion fun a ha =>
      (armAt_bad h (hZ z hz) (hA a ha)).union (armAt_bad h (hZ z hz) (cross_cross_ne h.vv (hA a ha)))
  obtain ⟨s, s0, hs, hb⟩ := exists_multiple fin hM
  refine ⟨s, s0, hs, fun z hz a ha => ?_⟩
  simp only [Set.mem_iUnion, not_exists, Set.mem_union, not_or] at hb
  obtain ⟨h1, h2⟩ := hb z hz a ha
  have key : ∀ a, (s : ℝ) ∉ B z a → pt p (armAt q p s) z ⬝ᵥ a ≠ 0 := by
    intro a hn e
    apply hn
    have h0 := (root_pos s).ne'
    have hr : √(1 + (s : ℝ) ^ 2) = √((1 + s ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    show _ = _
    rw [hr]
    rw [pt, third_eq h, armAt] at e
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul] at e
    field_simp at e
    linear_combination e
  exact avoid_of (p := p) (key a h1) (key _ h2)

/-! ### Arithmetic of the parameters -/

theorem not_square {t : ℕ} (h : 0 < t) : ¬IsSquare (1 + t ^ 2) := by
  rintro ⟨r, hr⟩
  have h1 : t < r := by by_contra hn; push Not at hn; nlinarith [Nat.mul_le_mul hn hn]
  have h2 : r < t + 1 := by by_contra hn; push Not at hn; nlinarith [Nat.mul_le_mul hn hn]
  omega

theorem coprime_of_dvd {t M : ℕ} (h : M ∣ t) : Nat.Coprime (1 + t ^ 2) M := by
  obtain ⟨k, rfl⟩ := h
  rw [show 1 + (M * k) ^ 2 = 1 + M * (k * (M * k)) by ring]
  simp

end LocalAngles
