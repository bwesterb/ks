import Independent.Choice

/-!
# At most two untouched bases

Not the proof of the text (arcs on a circle), but an average: if no pair `a i`, `b j` is compatible, then
`a·b + αβ ≤ √(1-α²) √(1-β²)` for all nine pairs of unit vectors (`α = a·n > 0`, `β = b·n > 0`).
Multiply by `αβ` and add up: `2 ≤ (∑ α√(1-α²)) (∑ β√(1-β²)) ≤ √2 · √2`.  So equality holds everywhere,
all `α² = β² = 1/3`, all `a·b = 1/3`: impossible for two bases.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting Interval
open StarBases (norm_sq_frame un norm_un inner_un)

namespace Independent

/-- `|r|² = ‖n‖²‖a‖²/(a·n)² - 1`. -/
lemma norm_planar_sq {n a : E} (hn : n ≠ 0) (ha : ⟪a, n⟫_ℝ ≠ 0) :
    ‖planar n a‖ ^ 2 = ‖n‖ ^ 2 * ‖a‖ ^ 2 / ⟪a, n⟫_ℝ ^ 2 - 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_planar hn ha ha, real_inner_self_eq_norm_sq, sq ⟪a, n⟫_ℝ]

lemma planar_smul {n a : E} {s : ℝ} (hs : s ≠ 0) : planar n (s • a) = planar n a := by
  unfold planar
  rw [inner_smul_left, smul_smul, conj_trivial]
  congr 2
  by_cases h : ⟪a, n⟫_ℝ = 0
  · simp [h]
  · field_simp

/-- For unit vectors with positive heights. -/
lemma compatible_of {n a b : E} (hn : ‖n‖ = 1) (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (ha : 0 < ⟪a, n⟫_ℝ)
    (hb : 0 < ⟪b, n⟫_ℝ)
    (h : √(1 - ⟪a, n⟫_ℝ ^ 2) * √(1 - ⟪b, n⟫_ℝ ^ 2) < ⟪a, b⟫_ℝ + ⟪a, n⟫_ℝ * ⟪b, n⟫_ℝ) :
    Compatible n a b := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have e : ∀ c : E, ‖c‖ = 1 → 0 < ⟪c, n⟫_ℝ → ‖planar n c‖ = √(1 - ⟪c, n⟫_ℝ ^ 2) / ⟪c, n⟫_ℝ := by
    intro c nc hc
    rw [← Real.sqrt_sq (norm_nonneg (planar n c)), norm_planar_sq n0 hc.ne', hn, nc,
      ← Real.sqrt_sq (x := ⟪c, n⟫_ℝ) hc.le, ← Real.sqrt_div' _ (sq_nonneg _)]
    rw [Real.sqrt_sq hc.le]
    congr 1; field_simp
  unfold Compatible
  rw [e a na ha, e b nb hb, inner_planar n0 ha.ne' hb.ne', hn]
  rw [div_mul_div_comm, one_pow, one_mul, sub_sub_eq_add_sub, div_add' _ _ _ (by positivity), div_sub_div_same,
    div_lt_iff₀ (by positivity)]
  linarith

/-- The three numbers `α√(1-α²)`: their sum has square at most 2, with equality only at `1/3`. -/
lemma sum_le {x y z p q r : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hp : p ^ 2 = 1 - x ^ 2) (hq : q ^ 2 = 1 - y ^ 2)
    (hr : r ^ 2 = 1 - z ^ 2) :
    (x * p + y * q + z * r) ^ 2 = 2 - (x * q - y * p) ^ 2 - (x * r - z * p) ^ 2 - (y * r - z * q) ^ 2 := by
  have : p ^ 2 + q ^ 2 + r ^ 2 = 2 := by linarith
  linear_combination (p ^ 2 + q ^ 2 + r ^ 2) * h + this

lemma third_of {x y z p q r : ℝ}
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hp : p ^ 2 = 1 - x ^ 2) (hq : q ^ 2 = 1 - y ^ 2) (hr : r ^ 2 = 1 - z ^ 2)
    (h2 : 2 ≤ (x * p + y * q + z * r) ^ 2) : x ^ 2 = 1 / 3 ∧ y ^ 2 = 1 / 3 ∧ z ^ 2 = 1 / 3 := by
  rw [sum_le h hp hq hr] at h2
  have e1 : x * q - y * p = 0 := by
    rw [← sq_eq_zero_iff]; nlinarith [sq_nonneg (x * q - y * p), sq_nonneg (x * r - z * p), sq_nonneg (y * r - z * q)]
  have e2 : x * r - z * p = 0 := by
    rw [← sq_eq_zero_iff]; nlinarith [sq_nonneg (x * q - y * p), sq_nonneg (x * r - z * p), sq_nonneg (y * r - z * q)]
  have k1 : x ^ 2 = y ^ 2 := by
    have : x ^ 2 * q ^ 2 = y ^ 2 * p ^ 2 := by linear_combination (x * q + y * p) * e1
    rw [hp, hq] at this; linarith
  have k2 : x ^ 2 = z ^ 2 := by
    have : x ^ 2 * r ^ 2 = z ^ 2 * p ^ 2 := by linear_combination (x * r + z * p) * e2
    rw [hp, hr] at this; linarith
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma two_le {a b : ℝ} (h : 2 ≤ a * b) (hb : b ^ 2 ≤ 2) : 2 ≤ a ^ 2 := by nlinarith [sq_nonneg (a - b)]

/-- The heights of an orthonormal base above a plane. -/
lemma heights {a : Fin 3 → E} (na : ∀ i, ‖a i‖ = 1) (oa : ∀ i j, i ≠ j → ⟪a i, a j⟫_ℝ = 0) (u w : E) :
    ⟪u, w⟫_ℝ = ⟪a 0, u⟫_ℝ * ⟪a 0, w⟫_ℝ + ⟪a 1, u⟫_ℝ * ⟪a 1, w⟫_ℝ + ⟪a 2, u⟫_ℝ * ⟪a 2, w⟫_ℝ := by
  rw [norm_sq_frame (na 0) (na 1) (na 2) (oa _ _ (by decide)) (oa _ _ (by decide)) (oa _ _ (by decide)) u w]
  simp only [real_inner_comm]

set_option maxHeartbeats 1000000 in
lemma twoBases_unit {a b : Fin 3 → E} {n : E} (hn : ‖n‖ = 1) (na : ∀ i, ‖a i‖ = 1) (nb : ∀ i, ‖b i‖ = 1)
    (oa : ∀ i j, i ≠ j → ⟪a i, a j⟫_ℝ = 0) (ob : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0)
    (ha : ∀ i, 0 < ⟪a i, n⟫_ℝ) (hb : ∀ i, 0 < ⟪b i, n⟫_ℝ) : ∃ i j, Compatible n (a i) (b j) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i j, ⟪a i, b j⟫_ℝ + ⟪a i, n⟫_ℝ * ⟪b j, n⟫_ℝ ≤
      √(1 - ⟪a i, n⟫_ℝ ^ 2) * √(1 - ⟪b j, n⟫_ℝ ^ 2) := fun i j => by
    by_contra h
    exact hcon i j (compatible_of hn (na i) (nb j) (ha i) (hb j) (not_le.1 h))
  have nn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have A := heights na oa n n
  have B := heights nb ob n n
  rw [nn] at A B
  have M : ∀ j, ⟪b j, n⟫_ℝ = _ := fun j => heights na oa (b j) n
  have sq : ∀ {c : Fin 3 → E}, (∀ i, ‖c i‖ = 1) → ∀ i, √(1 - ⟪c i, n⟫_ℝ ^ 2) ^ 2 = 1 - ⟪c i, n⟫_ℝ ^ 2 := by
    intro c nc i
    refine Real.sq_sqrt ?_
    have := abs_real_inner_le_norm (c i) n
    rw [nc i, hn, one_mul] at this
    have := (sq_le_one_iff_abs_le_one _).2 this
    linarith
  have pa := sq na
  have pb := sq nb
  have m0 := M 0; have m1 := M 1; have m2 := M 2
  have N : ∀ j, ⟪b j, b j⟫_ℝ = _ := fun j => heights na oa (b j) (b j)
  have n0 := N 0
  rw [real_inner_self_eq_norm_sq, nb 0] at n0
  have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
  have pa0 := pa 0; have pa1 := pa 1; have pa2 := pa 2
  have pb0 := pb 0; have pb1 := pb 1; have pb2 := pb 2
  have w : ∀ i j, 0 < ⟪a i, n⟫_ℝ * ⟪b j, n⟫_ℝ := fun i j => mul_pos (ha i) (hb j)
  have K : ∀ i j, ⟪a i, n⟫_ℝ * ⟪b j, n⟫_ℝ * (⟪a i, b j⟫_ℝ + ⟪a i, n⟫_ℝ * ⟪b j, n⟫_ℝ) ≤
      ⟪a i, n⟫_ℝ * ⟪b j, n⟫_ℝ * (√(1 - ⟪a i, n⟫_ℝ ^ 2) * √(1 - ⟪b j, n⟫_ℝ ^ 2)) :=
    fun i j => mul_le_mul_of_nonneg_left (key i j) (w i j).le
  have k00 := K 0 0; have k01 := K 0 1; have k02 := K 0 2
  have k10 := K 1 0; have k11 := K 1 1; have k12 := K 1 2
  have k20 := K 2 0; have k21 := K 2 1; have k22 := K 2 2
  have c00 := key 0 0; have c10 := key 1 0; have c20 := key 2 0
  clear K key hcon M N pa pb sq w ha hb oa ob na nb
  generalize √(1 - ⟪a 0, n⟫_ℝ ^ 2) = p0 at *
  generalize √(1 - ⟪a 1, n⟫_ℝ ^ 2) = p1 at *
  generalize √(1 - ⟪a 2, n⟫_ℝ ^ 2) = p2 at *
  generalize √(1 - ⟪b 0, n⟫_ℝ ^ 2) = q0 at *
  generalize √(1 - ⟪b 1, n⟫_ℝ ^ 2) = q1 at *
  generalize √(1 - ⟪b 2, n⟫_ℝ ^ 2) = q2 at *
  generalize ⟪a 0, b 0⟫_ℝ = x00 at *
  generalize ⟪a 1, b 0⟫_ℝ = x10 at *
  generalize ⟪a 2, b 0⟫_ℝ = x20 at *
  generalize ⟪a 0, b 1⟫_ℝ = x01 at *
  generalize ⟪a 1, b 1⟫_ℝ = x11 at *
  generalize ⟪a 2, b 1⟫_ℝ = x21 at *
  generalize ⟪a 0, b 2⟫_ℝ = x02 at *
  generalize ⟪a 1, b 2⟫_ℝ = x12 at *
  generalize ⟪a 2, b 2⟫_ℝ = x22 at *
  generalize ⟪a 0, n⟫_ℝ = α0 at *
  generalize ⟪a 1, n⟫_ℝ = α1 at *
  generalize ⟪a 2, n⟫_ℝ = α2 at *
  generalize ⟪b 0, n⟫_ℝ = β0 at *
  generalize ⟪b 1, n⟫_ℝ = β1 at *
  generalize ⟪b 2, n⟫_ℝ = β2 at *
  set SA := α0 * p0 + α1 * p1 + α2 * p2 with hSA
  set SB := β0 * q0 + β1 * q1 + β2 * q2 with hSB
  have tot : 2 ≤ SA * SB := by
    have l : (α0 * β0 * x00 + α1 * β0 * x10 + α2 * β0 * x20) + (α0 * β1 * x01 + α1 * β1 * x11 + α2 * β1 * x21)
        + (α0 * β2 * x02 + α1 * β2 * x12 + α2 * β2 * x22) = 1 := by
      linear_combination -β0 * m0 - β1 * m1 - β2 * m2 - B
    have l2 : (α0 ^ 2 + α1 ^ 2 + α2 ^ 2) * (β0 ^ 2 + β1 ^ 2 + β2 ^ 2) = 1 := by
      rw [show α0 ^ 2 + α1 ^ 2 + α2 ^ 2 = 1 by linarith, show β0 ^ 2 + β1 ^ 2 + β2 ^ 2 = 1 by linarith]; norm_num
    rw [hSA, hSB]; linarith
  have A' : α0 ^ 2 + α1 ^ 2 + α2 ^ 2 = 1 := by linarith
  have B' : β0 ^ 2 + β1 ^ 2 + β2 ^ 2 = 1 := by linarith
  have lA : SA ^ 2 ≤ 2 := by
    rw [hSA, sum_le A' pa0 pa1 pa2]
    linarith [sq_nonneg (α0 * p1 - α1 * p0), sq_nonneg (α0 * p2 - α2 * p0), sq_nonneg (α1 * p2 - α2 * p1)]
  have lB : SB ^ 2 ≤ 2 := by
    rw [hSB, sum_le B' pb0 pb1 pb2]
    linarith [sq_nonneg (β0 * q1 - β1 * q0), sq_nonneg (β0 * q2 - β2 * q0), sq_nonneg (β1 * q2 - β2 * q1)]
  have gA := two_le tot lB
  have gB := two_le (by rw [mul_comm]; exact tot) lA
  obtain ⟨a0, a1, a2⟩ := third_of A' pa0 pa1 pa2 gA
  obtain ⟨b0, -, -⟩ := third_of B' pb0 pb1 pb2 gB
  -- all heights are equal
  have e1 : α1 = α0 := (sq_eq_sq₀ ha1.le ha0.le).1 (by rw [a1, a0])
  have e2 : α2 = α0 := (sq_eq_sq₀ ha2.le ha0.le).1 (by rw [a2, a0])
  have e3 : β0 = α0 := (sq_eq_sq₀ hb0.le ha0.le).1 (by rw [b0, a0])
  subst e1 e2 e3
  have t : ∀ p q : ℝ, p ^ 2 = 1 - β0 ^ 2 → q ^ 2 = 1 - β0 ^ 2 → p * q ≤ 2 / 3 := by
    intro p q hp hq; have := sq_nonneg (p - q); rw [sub_sq] at this; linarith
  have u0 := t p0 q0 pa0 pb0
  have u1 := t p1 q0 pa1 pb0
  have u2 := t p2 q0 pa2 pb0
  have s : x00 + x10 + x20 = 1 := by
    have : β0 * (x00 + x10 + x20 - 1) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hb0.ne'
    linarith
  have bb : β0 * β0 = 1 / 3 := by rw [← sq]; exact a0
  have l0 : x00 ≤ 1 / 3 := by linarith
  have l1 : x10 ≤ 1 / 3 := by linarith
  have l2 : x20 ≤ 1 / 3 := by linarith
  have v0 : x00 = 1 / 3 := by linarith
  have v1 : x10 = 1 / 3 := by linarith
  have v2 : x20 = 1 / 3 := by linarith
  rw [v0, v1, v2] at n0
  norm_num at n0

/-- **Two bases always have a compatible pair** (used for math-model 007, first bullet; the proof by averaging is different from the text). -/
theorem twoBases : TwoBases := by
  intro a b n n0 a0 b0 oa ob ha hb
  -- unit vectors on the upper side
  let up : E → E := fun c => (⟪c, n⟫_ℝ * ‖c‖⁻¹ * |⟪c, n⟫_ℝ|⁻¹) • c
  have nn := norm_pos_iff.2 n0
  have s0 : ∀ c : E, c ≠ 0 → ⟪c, n⟫_ℝ ≠ 0 → ⟪c, n⟫_ℝ * ‖c‖⁻¹ * |⟪c, n⟫_ℝ|⁻¹ ≠ 0 := fun c h1 h2 =>
    mul_ne_zero (mul_ne_zero h2 (inv_ne_zero (norm_ne_zero_iff.2 h1))) (inv_ne_zero (abs_ne_zero.2 h2))
  have u1 : ∀ c : E, c ≠ 0 → ⟪c, n⟫_ℝ ≠ 0 → ‖up c‖ = 1 := by
    intro c h1 h2
    have := norm_pos_iff.2 h1
    have := abs_pos.2 h2
    simp only [up, norm_smul, norm_mul, norm_inv, Real.norm_eq_abs, abs_abs, abs_norm]
    field_simp
  have u2 : ∀ c : E, c ≠ 0 → ⟪c, n⟫_ℝ ≠ 0 → 0 < ⟪up c, un n⟫_ℝ := by
    intro c h1 h2
    have := norm_pos_iff.2 h1
    have := abs_pos.2 h2
    simp only [up, un, inner_smul_left, inner_smul_right, conj_trivial]
    have : 0 < ⟪c, n⟫_ℝ ^ 2 := by positivity
    have e : ⟪c, n⟫_ℝ * ‖c‖⁻¹ * |⟪c, n⟫_ℝ|⁻¹ * (‖n‖⁻¹ * ⟪c, n⟫_ℝ) =
      ⟪c, n⟫_ℝ ^ 2 * (‖c‖⁻¹ * |⟪c, n⟫_ℝ|⁻¹ * ‖n‖⁻¹) := by ring
    try rw [e]
    try rw [show ‖n‖⁻¹ * (⟪c, n⟫_ℝ * ‖c‖⁻¹ * |⟪c, n⟫_ℝ|⁻¹ * ⟪c, n⟫_ℝ) =
      ⟪c, n⟫_ℝ ^ 2 * (‖c‖⁻¹ * |⟪c, n⟫_ℝ|⁻¹ * ‖n‖⁻¹) by ring]
    positivity
  have o : ∀ c d : E, ⟪c, d⟫_ℝ = 0 → ⟪up c, up d⟫_ℝ = 0 := fun c d h => by
    simp [up, inner_smul_left, inner_smul_right, h]
  obtain ⟨i, j, h⟩ := twoBases_unit (a := fun i => up (a i)) (b := fun i => up (b i)) (n := un n) (norm_un n0)
    (fun i => u1 _ (a0 i) (ha i)) (fun i => u1 _ (b0 i) (hb i)) (fun i j h => o _ _ (oa i j h))
    (fun i j h => o _ _ (ob i j h)) (fun i => u2 _ (a0 i) (ha i)) (fun i => u2 _ (b0 i) (hb i))
  refine ⟨i, j, ?_⟩
  have pn : ∀ c : E, planar (un n) c = planar n c := by
    intro c
    unfold planar
    rw [norm_un n0]
    simp only [un, inner_smul_right, smul_smul]
    congr 2
    · by_cases h : ⟪c, n⟫_ℝ = 0
      · simp [h]
      · field_simp
    · simp
  unfold Compatible at h ⊢
  rw [planar_smul (s0 _ (a0 i) (ha i)), planar_smul (s0 _ (b0 j) (hb j)), pn, pn] at h
  exact h

/-- A ray is compatible with itself. -/
lemma compatible_self (n a : E) : Compatible n a a := by
  unfold Compatible; rw [real_inner_self_eq_norm_sq]; nlinarith

lemma Compatible.symm {n a b : E} (h : Compatible n a b) : Compatible n b a := by
  unfold Compatible at h ⊢; rw [mul_comm, real_inner_comm]; exact h

/-- The rays of a base as a family. -/
lemma base_fin {V : Type} {x : V → E} {t : Finset V} (h : IsBase x t) :
    ∃ e : Fin 3 → V, (∀ i, e i ∈ t) ∧ ∀ i j, i ≠ j → ⟪x (e i), x (e j)⟫_ℝ = 0 := by
  obtain ⟨c, o⟩ := isBase_iff.1 h
  have eq := (Finset.equivFinOfCardEq c).symm
  exact ⟨fun i => eq i, fun i => (eq i).2, fun i j hij =>
    o _ (eq i).2 _ (eq j).2 fun e => hij (eq.injective (Subtype.ext e))⟩

/-- **At most two untouched bases never force** (math-model 007, first bullet). -/
theorem twoUntouched : TwoUntouched := by
  classical
  intro V x F v hF h2
  -- two bases that contain all untouched ones
  by_cases hne : ∃ t₁ ∈ F, Untouched x v t₁
  swap
  · exact selection x F v hF (fun _ => v) (fun t ht hU => absurd ⟨t, ht, hU⟩ hne)
      fun t ht _ _ hU => absurd ⟨t, ht, hU⟩ hne
  obtain ⟨t₁, h1, U1⟩ := hne
  obtain ⟨t₂, h2F, U2, all⟩ : ∃ t₂ ∈ F, Untouched x v t₂ ∧ ∀ t ∈ F, Untouched x v t → t = t₁ ∨ t = t₂ := by
    by_cases h : ∃ t₂ ∈ F, Untouched x v t₂ ∧ t₂ ≠ t₁
    · obtain ⟨t₂, hF2, U2, ne⟩ := h
      refine ⟨t₂, hF2, U2, fun t ht hU => ?_⟩
      by_contra hc
      push Not at hc
      have s : ({t, t₁, t₂} : Set (Finset V)) ⊆ {t ∈ F | Untouched x v t} := by
        rintro s (rfl | rfl | rfl)
        exacts [⟨ht, hU⟩, ⟨h1, U1⟩, ⟨hF2, U2⟩]
      have := (Set.encard_le_encard s).trans h2
      rw [Set.encard_eq_three.2 ⟨t, t₁, t₂, hc.1, hc.2, ne.symm, rfl⟩] at this
      norm_num at this
    · push Not at h
      exact ⟨t₁, h1, U1, fun t ht hU => Or.inl (h t ht hU)⟩
  obtain ⟨a, ha, oa⟩ := base_fin (hF.misses t₁ h1).1
  obtain ⟨b, hb, ob⟩ := base_fin (hF.misses t₂ h2F).1
  have nz := hF.rays.ne_zero
  obtain ⟨i, j, hij⟩ := twoBases (fun i => x (a i)) (fun i => x (b i)) (x v) (nz v) (fun _ => nz _) (fun _ => nz _)
    oa ob (fun i => U1 _ (ha i)) (fun i => U2 _ (hb i))
  have ht : ∀ t ∈ F, Untouched x v t → t ≠ t₁ → t = t₂ := fun t h hU hne => (all t h hU).resolve_left hne
  refine selection x F v hF (fun t => if t = t₁ then a i else b j) (fun t h hU => ?_) fun t h s h' hU hU' => ?_
  · split_ifs with e
    · rw [e]; exact ha i
    · rw [ht t h hU e]; exact hb j
  · split_ifs
    exacts [compatible_self _ _, hij, hij.symm, compatible_self _ _]

end Independent
