import ModularRank.Statement
import EvenBases.Star

/-!
# Identities between projectors on unit vectors (057zzaw, sections 2 and 3; 057zzav, section 4)

`right_of_four`: `P_a + P_b = P_c + P_d` with different lines: `a ⟂ b`.  `split_of_five`: `P_a + P_b + P_c + P_d = I + P_y`: two pairs of perpendicular vectors, both planes contain `y`.
`two_choices`: the quadratic form of 057zzav, section 4.
-/

open scoped InnerProductSpace
open TriangleRules

namespace ModularRank

theorem self_one {a : E} (h : ‖a‖ = 1) : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h, one_pow]

theorem exists_normal (a b : E) : ∃ n : E, ‖n‖ = 1 ∧ ⟪n, a⟫_ℝ = 0 ∧ ⟪n, b⟫_ℝ = 0 := by
  have ne : (Submodule.span ℝ ({a, b} : Set E))ᗮ ≠ ⊥ := fun e => by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({a, b} : Set E))
    rw [e, finrank_bot, finrank_euclideanSpace_fin] at h
    have := finrank_span_le_card (R := ℝ) ({a, b} : Set E)
    have c : ({a, b} : Set E).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]; exact Finset.card_le_two
    omega
  obtain ⟨n, hn, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  rw [Submodule.mem_orthogonal'] at hn
  refine ⟨‖n‖⁻¹ • n, norm_smul_inv_norm (𝕜 := ℝ) n0, ?_, ?_⟩ <;> rw [real_inner_smul_left, hn _ (Submodule.subset_span (by simp)), mul_zero]

theorem exists_frame {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) : ∃ c, IsFrame a b c := by
  obtain ⟨n, hn, na, nb⟩ := exists_normal a b
  exact ⟨n, ha, hb, hn, ab, by rw [real_inner_comm]; exact na, by rw [real_inner_comm]; exact nb⟩

theorem frame_sq {a b c : E} (h : IsFrame a b c) (u : E) (hu : ‖u‖ = 1) : ⟪u, a⟫_ℝ ^ 2 + ⟪u, b⟫_ℝ ^ 2 + ⟪u, c⟫_ℝ ^ 2 = 1 := by
  rw [← self_one hu, h.inner u u]; ring

/-- Unit vectors with product 1 or -1 are on one line. -/
theorem line_of {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : ⟪a, b⟫_ℝ ^ 2 = 1) : b = ⟪a, b⟫_ℝ • a := by
  have : ⟪b - ⟪a, b⟫_ℝ • a, b - ⟪a, b⟫_ℝ • a⟫_ℝ = 0 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, self_one ha, self_one hb, real_inner_comm a b]
    linarith
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- **Two pairs with the same sum of projectors.** -/
theorem right_of_four {a b c d : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (ac : ⟪a, c⟫_ℝ ^ 2 ≠ 1) (bc : ⟪b, c⟫_ℝ ^ 2 ≠ 1)
    (h : ∀ w w' : E, ⟪w, a⟫_ℝ * ⟪a, w'⟫_ℝ + ⟪w, b⟫_ℝ * ⟪b, w'⟫_ℝ = ⟪w, c⟫_ℝ * ⟪c, w'⟫_ℝ + ⟪w, d⟫_ℝ * ⟪d, w'⟫_ℝ) :
    ⟪a, b⟫_ℝ = 0 ∧ ∃ n : E, ‖n‖ = 1 ∧ ⟪n, a⟫_ℝ = 0 ∧ ⟪n, b⟫_ℝ = 0 ∧ ⟪n, c⟫_ℝ = 0 ∧ ⟪n, d⟫_ℝ = 0 := by
  obtain ⟨n, hn, na, nb⟩ := exists_normal a b
  have e := h n n
  rw [na, nb, real_inner_comm n c, real_inner_comm n d] at e
  have nc : ⟪n, c⟫_ℝ = 0 := by nlinarith [mul_self_nonneg ⟪n, c⟫_ℝ, mul_self_nonneg ⟪n, d⟫_ℝ]
  have nd : ⟪n, d⟫_ℝ = 0 := by nlinarith [mul_self_nonneg ⟪n, c⟫_ℝ, mul_self_nonneg ⟪n, d⟫_ℝ]
  refine ⟨?_, n, hn, na, nb, nc, nd⟩
  obtain ⟨f, F⟩ := exists_frame hc hn (by rw [real_inner_comm]; exact nc)
  have ua := frame_sq F a ha; have ub := frame_sq F b hb; have ud := frame_sq F d hd
  have h1 := h c c; have h2 := h f f; have h3 := h c f
  rw [real_inner_comm] at na nb nd
  have cf := F.2.2.2.2.1
  rw [F.inner a b]
  rw [na] at ua ⊢; rw [nb] at ub; rw [nd] at ud
  simp only [self_one hc, cf, real_inner_comm a c, real_inner_comm b c, real_inner_comm d c, real_inner_comm a f, real_inner_comm b f, real_inner_comm d f, real_inner_comm c f] at h1 h2 h3
  generalize ⟪a, c⟫_ℝ = a1 at *; generalize ⟪b, c⟫_ℝ = b1 at *; generalize ⟪d, c⟫_ℝ = d1 at *
  generalize ⟪a, f⟫_ℝ = a2 at *; generalize ⟪b, f⟫_ℝ = b2 at *; generalize ⟪d, f⟫_ℝ = d2 at *
  have k : a2 * (b2 * (a1 * b1 + a2 * b2)) = 0 := by
    have e1 : (a1 * a1 + b1 * b1) * (a2 * a2 + b2 * b2) - (a1 * a2 + b1 * b2) ^ 2 = a2 * a2 + b2 * b2 := by
      have h1' : a1 * a1 + b1 * b1 = 1 + d1 * d1 := by linarith
      have h2' : a2 * a2 + b2 * b2 = d2 * d2 := by linarith
      have h3' : a1 * a2 + b1 * b2 = d1 * d2 := by linarith
      rw [h1', h2', h3']; ring
    have a1s : a1 ^ 2 = 1 - a2 ^ 2 := by linarith
    have b1s : b1 ^ 2 = 1 - b2 ^ 2 := by linarith
    linear_combination (-1 / 2) * e1 + (1 / 2) * b2 ^ 2 * a1s + (1 / 2) * a2 ^ 2 * b1s
  rcases mul_eq_zero.1 k with z | k
  · rw [z] at ua; exact absurd (by linarith) ac
  rcases mul_eq_zero.1 k with z | k
  · rw [z] at ub; exact absurd (by linarith) bc
  · linarith

/-- Two perpendicular pairs whose planes contain `y`. -/
structure Split (a b c d y : E) : Prop where
  ab : ⟪a, b⟫_ℝ = 0
  cd : ⟪c, d⟫_ℝ = 0
  yab : ⟪a, y⟫_ℝ ^ 2 + ⟪b, y⟫_ℝ ^ 2 = 1
  ycd : ⟪c, y⟫_ℝ ^ 2 + ⟪d, y⟫_ℝ ^ 2 = 1

/-- The Gram matrix `I + g gᵀ - w wᵀ`. -/
theorem gram (u : Fin 4 → E) {y : E} (hy : ‖y‖ = 1)
    (h : ∀ w w' : E, ∑ i, ⟪w, u i⟫_ℝ * ⟪u i, w'⟫_ℝ = ⟪w, w'⟫_ℝ + ⟪w, y⟫_ℝ * ⟪y, w'⟫_ℝ) :
    ∃ w : Fin 4 → ℝ, ∑ i, ⟪u i, y⟫_ℝ * w i = 0 ∧ ∀ i j, ⟪u i, u j⟫_ℝ = (if i = j then 1 else 0) + ⟪u i, y⟫_ℝ * ⟪u j, y⟫_ℝ / 2 - w i * w j := by
  obtain ⟨e, he, ey, -⟩ := exists_normal y y
  obtain ⟨f, F⟩ := exists_frame hy he (by rw [real_inner_comm]; exact ey)
  obtain ⟨-, -, hf, ye, yf, ef⟩ := id F
  let M : Matrix (Fin 4) (Fin 4) ℝ := ![fun i => ⟪u i, y⟫_ℝ, fun i => ⟪u i, e⟫_ℝ, fun i => ⟪u i, f⟫_ℝ, 0]
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (Matrix.det_eq_zero_of_row_eq_zero (A := M) 3 fun j => rfl)
  have v1 := congrFun hv 0; have v2 := congrFun hv 1; have v3 := congrFun hv 2
  simp only [Matrix.mulVec, dotProduct, M, Matrix.cons_val, Pi.zero_apply] at v1 v2 v3
  have pos : 0 < ∑ i, v i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by have : v i ≠ 0 := hi
                                                                             positivity⟩
  obtain ⟨r, r2⟩ : ∃ r : ℝ, r ^ 2 * ∑ i, v i ^ 2 = 1 := ⟨(√(∑ i, v i ^ 2))⁻¹, by rw [inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']⟩
  let w : Fin 4 → ℝ := fun i => r * v i
  have w1 : ∑ i, ⟪u i, y⟫_ℝ * w i = 0 := by rw [← mul_zero r, ← v1, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
  have w2 : ∑ i, ⟪u i, e⟫_ℝ * w i = 0 := by rw [← mul_zero r, ← v2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
  have w3 : ∑ i, ⟪u i, f⟫_ℝ * w i = 0 := by rw [← mul_zero r, ← v3, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
  have w4 : ∑ i, w i * w i = 1 := by rw [← r2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
  let A : Matrix (Fin 4) (Fin 4) ℝ := ![fun i => ⟪u i, y⟫_ℝ, fun i => ⟪u i, e⟫_ℝ, fun i => ⟪u i, f⟫_ℝ, w]
  let B : Matrix (Fin 4) (Fin 4) ℝ := fun i => ![⟪u i, y⟫_ℝ / 2, ⟪u i, e⟫_ℝ, ⟪u i, f⟫_ℝ, w i]
  have hyy := h y y; have hee := h e e; have hff := h f f; have hye := h y e; have hyf := h y f; have hef := h e f
  simp only [self_one hy, self_one he, self_one hf, ye, yf, ef, real_inner_comm y e, real_inner_comm y f, fun i => real_inner_comm (u i) y, fun i => real_inner_comm (u i) e] at hyy hee hff hye hyf hef
  rw [real_inner_comm] at ye yf
  simp only [ye, yf, fun i => real_inner_comm (u i) f] at hee hff
  have AB : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Fin.sum_univ_four] at *
    fin_cases i <;> fin_cases j <;> simp [A, B] <;> linarith
  have BA := mul_eq_one_comm.1 AB
  refine ⟨w, w1, fun i j => ?_⟩
  have := congrFun (congrFun BA i) j
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] at this
  simp only [A, B, Matrix.cons_val] at this
  rw [F.inner (u i) (u j)]; linarith

/-- **`P_a + P_b + P_c + P_d = I + P_y`.** -/
theorem split_of_five (u : Fin 4 → E) {y : E} (hu : ∀ i, ‖u i‖ = 1) (hy : ‖y‖ = 1) (ne : ∀ i, ⟪u i, y⟫_ℝ ^ 2 ≠ 1)
    (h : ∀ w w' : E, ∑ i, ⟪w, u i⟫_ℝ * ⟪u i, w'⟫_ℝ = ⟪w, w'⟫_ℝ + ⟪w, y⟫_ℝ * ⟪y, w'⟫_ℝ) :
    Split (u 0) (u 1) (u 2) (u 3) y ∨ Split (u 0) (u 2) (u 1) (u 3) y ∨ Split (u 0) (u 3) (u 1) (u 2) y := by
  obtain ⟨w, w0, G⟩ := gram u hy h
  have two := h y y
  rw [self_one hy] at two
  simp only [fun i => real_inner_comm (u i) y] at two
  have sg : ∀ i, √2 * w i = ⟪u i, y⟫_ℝ ∨ √2 * w i = -⟪u i, y⟫_ℝ := fun i => by
    have := G i i
    rw [self_one (hu i), ite_eq_left rfl] at this
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have w0' : ∑ i, ⟪u i, y⟫_ℝ * (√2 * w i) = 0 := by rw [← mul_zero √2, ← w0, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have G' : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = (⟪u i, y⟫_ℝ * ⟪u j, y⟫_ℝ - (√2 * w i) * (√2 * w j)) / 2 := fun i j ij => by
    rw [G i j, ite_eq_right ij, show √2 * w i * (√2 * w j) = √2 ^ 2 * (w i * w j) by ring, Real.sq_sqrt (by norm_num)]; ring
  have g01 := G' 0 1 (by decide); have g02 := G' 0 2 (by decide); have g03 := G' 0 3 (by decide)
  have g12 := G' 1 2 (by decide); have g13 := G' 1 3 (by decide); have g23 := G' 2 3 (by decide)
  rw [Fin.sum_univ_four] at two w0'
  have n0 := ne 0; have n1 := ne 1; have n2 := ne 2; have n3 := ne 3
  clear G G' h ne w0
  rcases sg 0 with s0 | s0 <;> rcases sg 1 with s1 | s1 <;> rcases sg 2 with s2 | s2 <;> rcases sg 3 with s3 | s3 <;>
    rw [s0, s1, s2, s3] at w0' <;> rw [s0, s1] at g01 <;> rw [s0, s2] at g02 <;> rw [s0, s3] at g03 <;> rw [s1, s2] at g12 <;> rw [s1, s3] at g13 <;> rw [s2, s3] at g23 <;>
    first
    | (exfalso; linarith)
    | (exfalso; exact n0 (by linarith))
    | (exfalso; exact n1 (by linarith))
    | (exfalso; exact n2 (by linarith))
    | (exfalso; exact n3 (by linarith))
    | exact Or.inl ⟨by rw [g01]; ring, by rw [g23]; ring, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by rw [g02]; ring, by rw [g13]; ring, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by rw [g03]; ring, by rw [g12]; ring, by linarith, by linarith⟩)

/-! ### At most two choices -/

/-- `(a × y) · (a × z)` for mutually perpendicular `a, b, c` with `b ⟂ y`, `c ⟂ z`. -/
theorem quadric {a b c y z : E} (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (yb : ⟪y, b⟫_ℝ = 0) (zc : ⟪z, c⟫_ℝ = 0) :
    ⟪y, z⟫_ℝ * ⟪a, a⟫_ℝ - ⟪y, a⟫_ℝ * ⟪z, a⟫_ℝ = 0 := by
  have := OneFailure.parseval a0 b0 c0 ab ac bc y z
  rw [yb, real_inner_comm z c, zc, real_inner_comm z a] at this
  have p : ⟪a, a⟫_ℝ ≠ 0 := fun k => a0 (inner_self_eq_zero.1 k)
  rw [this]; field_simp; ring

/-- **A nonzero quadratic form on a plane has at most two zeros**: three different lines in the plane of `x` cannot all satisfy the equation. -/
theorem two_choices {x y z : E} (x0 : x ≠ 0) (y0 : y ≠ 0) (z0 : z ≠ 0) (xy : ∀ r : ℝ, y ≠ r • x) (xz : ∀ r : ℝ, z ≠ r • x) (a : Fin 3 → E) (a0 : ∀ i, a i ≠ 0)
    (ln : ∀ i j, i ≠ j → ∀ r : ℝ, a j ≠ r • a i) (ax : ∀ i, ⟪a i, x⟫_ℝ = 0) (q : ∀ i, ⟪y, z⟫_ℝ * ⟪a i, a i⟫_ℝ - ⟪y, a i⟫_ℝ * ⟪z, a i⟫_ℝ = 0) : False := by
  -- a frame with first axis on `x`
  have hx : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) x0
  obtain ⟨e, he, ex, -⟩ := exists_normal ((‖x‖⁻¹ : ℝ) • x) 0
  obtain ⟨f, F⟩ := exists_frame hx he (by rw [real_inner_comm]; exact ex)
  have a1 : ∀ i, ⟪a i, (‖x‖⁻¹ : ℝ) • x⟫_ℝ = 0 := fun i => by rw [real_inner_smul_right, ax, mul_zero]
  have off : ∀ {v : E}, (∀ r : ℝ, v ≠ r • x) → ¬(⟪v, e⟫_ℝ = 0 ∧ ⟪v, f⟫_ℝ = 0) := fun {v} hv ⟨k1, k2⟩ => by
    have := F.repr v; rw [k1, k2, zero_smul, zero_smul, add_zero, add_zero, smul_smul] at this; exact hv _ this
  have oy := off xy; have oz := off xz
  have dif : ∀ i j, i ≠ j → ⟪a i, e⟫_ℝ * ⟪a j, f⟫_ℝ - ⟪a j, e⟫_ℝ * ⟪a i, f⟫_ℝ ≠ 0 := fun i j ij k => by
    have ri := F.repr (a i); have rj := F.repr (a j)
    rw [a1, zero_smul, zero_add] at ri rj
    by_cases h1 : ⟪a i, e⟫_ℝ = 0
    · by_cases h2 : ⟪a i, f⟫_ℝ = 0
      · rw [h1, h2] at ri; exact a0 i (by rw [ri]; simp)
      · refine ln i j ij (⟪a j, f⟫_ℝ / ⟪a i, f⟫_ℝ) ?_
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at k
        have := (mul_eq_zero.1 k).resolve_right h2
        rw [this, zero_smul, zero_add] at rj; rw [h1, zero_smul, zero_add] at ri
        calc a j = ⟪a j, f⟫_ℝ • f := rj
          _ = (⟪a j, f⟫_ℝ / ⟪a i, f⟫_ℝ) • (⟪a i, f⟫_ℝ • f) := by rw [smul_smul, div_mul_cancel₀ _ h2]
          _ = _ := by rw [← ri]
    · refine ln i j ij (⟪a j, e⟫_ℝ / ⟪a i, e⟫_ℝ) ?_
      calc a j = ⟪a j, e⟫_ℝ • e + ⟪a j, f⟫_ℝ • f := rj
        _ = (⟪a j, e⟫_ℝ / ⟪a i, e⟫_ℝ) • (⟪a i, e⟫_ℝ • e + ⟪a i, f⟫_ℝ • f) := by
          rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ h1]
          congr 2; field_simp; linarith
        _ = _ := by rw [← ri]
  have q' : ∀ i, ⟪y, z⟫_ℝ * (⟪a i, e⟫_ℝ ^ 2 + ⟪a i, f⟫_ℝ ^ 2) - (⟪y, e⟫_ℝ * ⟪a i, e⟫_ℝ + ⟪y, f⟫_ℝ * ⟪a i, f⟫_ℝ) * (⟪z, e⟫_ℝ * ⟪a i, e⟫_ℝ + ⟪z, f⟫_ℝ * ⟪a i, f⟫_ℝ) = 0 := fun i => by
    have := q i
    rw [F.inner (a i) (a i), F.inner y (a i), F.inner z (a i), a1] at this; linarith
  -- the three coefficients of the form vanish
  generalize ⟪y, z⟫_ℝ = m at q'
  have d01 := dif 0 1 (by decide); have d02 := dif 0 2 (by decide); have d12 := dif 1 2 (by decide)
  have q0 := q' 0; have q1 := q' 1; have q2 := q' 2
  generalize ⟪a 0, e⟫_ℝ = s0 at *; generalize ⟪a 0, f⟫_ℝ = t0 at *
  generalize ⟪a 1, e⟫_ℝ = s1 at *; generalize ⟪a 1, f⟫_ℝ = t1 at *
  generalize ⟪a 2, e⟫_ℝ = s2 at *; generalize ⟪a 2, f⟫_ℝ = t2 at *
  generalize ⟪y, e⟫_ℝ = y1 at *; generalize ⟪y, f⟫_ℝ = y2 at *; generalize ⟪z, e⟫_ℝ = z1 at *; generalize ⟪z, f⟫_ℝ = z2 at *
  have D : (s0 * t1 - s1 * t0) * ((s0 * t2 - s2 * t0) * (s1 * t2 - s2 * t1)) ≠ 0 := mul_ne_zero d01 (mul_ne_zero d02 d12)
  have A : m - y1 * z1 = 0 := by
    refine (mul_eq_zero.1 (?_ : (s0 * t1 - s1 * t0) * ((s0 * t2 - s2 * t0) * (s1 * t2 - s2 * t1)) * (m - y1 * z1) = 0)).resolve_left D
    linear_combination (t1 * t2 * (s1 * t2 - s2 * t1)) * q0 - (t0 * t2 * (s0 * t2 - s2 * t0)) * q1 + (t0 * t1 * (s0 * t1 - s1 * t0)) * q2
  have C : m - y2 * z2 = 0 := by
    refine (mul_eq_zero.1 (?_ : (s0 * t1 - s1 * t0) * ((s0 * t2 - s2 * t0) * (s1 * t2 - s2 * t1)) * (m - y2 * z2) = 0)).resolve_left D
    linear_combination (s1 * s2 * (s1 * t2 - s2 * t1)) * q0 - (s0 * s2 * (s0 * t2 - s2 * t0)) * q1 + (s0 * s1 * (s0 * t1 - s1 * t0)) * q2
  have B : y1 * z2 + y2 * z1 = 0 := by
    refine (mul_eq_zero.1 (?_ : (s0 * t1 - s1 * t0) * ((s0 * t2 - s2 * t0) * (s1 * t2 - s2 * t1)) * (y1 * z2 + y2 * z1) = 0)).resolve_left D
    linear_combination ((s1 * t2 + s2 * t1) * (s1 * t2 - s2 * t1)) * q0 - ((s0 * t2 + s2 * t0) * (s0 * t2 - s2 * t0)) * q1 + ((s0 * t1 + s1 * t0) * (s0 * t1 - s1 * t0)) * q2
  -- so `m² + (y1 z2)² = 0`
  have k : m ^ 2 + (y1 * z2) ^ 2 = 0 := by
    have e1 : m = y1 * z1 := by linarith
    have e2 : m = y2 * z2 := by linarith
    have : m ^ 2 = (y1 * z2) * (y2 * z1) := by rw [pow_two]; nth_rw 1 [e1]; rw [e2]; ring
    rw [this]; linear_combination (y1 * z2) * B
  have m0 : m = 0 := by nlinarith [sq_nonneg m, sq_nonneg (y1 * z2)]
  have k1 : y1 * z2 = 0 := by nlinarith [sq_nonneg m, sq_nonneg (y1 * z2)]
  have k2 : y2 * z1 = 0 := by linarith
  have k3 : y1 * z1 = 0 := by linarith
  have k4 : y2 * z2 = 0 := by linarith
  by_cases h1 : y1 = 0
  · have h2 : y2 ≠ 0 := fun h2 => oy ⟨h1, h2⟩
    exact oz ⟨(mul_eq_zero.1 k2).resolve_left h2, (mul_eq_zero.1 k4).resolve_left h2⟩
  · exact oz ⟨(mul_eq_zero.1 k3).resolve_left h1, (mul_eq_zero.1 k1).resolve_left h1⟩

end ModularRank
