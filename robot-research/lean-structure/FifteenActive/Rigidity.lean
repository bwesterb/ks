import FifteenActive.Reduction

/-! # Rigidity: every placement of the graph is the example (028b, "Geometric rigidity") -/

open scoped InnerProductSpace
open TriangleRules

set_option linter.unnecessarySeqFocus false

namespace FifteenActive

/-- The vector with the given coordinates. -/
noncomputable def vec (a b c : ℝ) : E := !₂[a, b, c]

theorem inner_vec (a b c a' b' c' : ℝ) : ⟪vec a b c, vec a' b' c'⟫_ℝ = a * a' + b * b' + c * c' := by
  rw [inner_eq_dot]; simp [dot, vec]

/-- `w` is a nonzero multiple of `m`. -/
def Dir (w m : E) : Prop := ∃ r : ℝ, r ≠ 0 ∧ w = r • m

theorem Dir.inner {w m w' m' : E} (h : Dir w m) (h' : Dir w' m') : ⟪w, w'⟫_ℝ = 0 ↔ ⟪m, m'⟫_ℝ = 0 := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := h'
  rw [real_inner_smul_left, real_inner_smul_right]; simp [hr, hs]

/-- A nonzero vector at right angles to two known independent directions is known. -/
theorem Dir.step {w u v m1 m2 m : E} (h1 : Dir u m1) (h2 : Dir v m2) (hw : w ≠ 0)
    (o1 : ⟪w, u⟫_ℝ = 0) (o2 : ⟪w, v⟫_ℝ = 0) (hc : crs m1 m2 ≠ 0) (hm : m ≠ 0)
    (e1 : ⟪m, m1⟫_ℝ = 0) (e2 : ⟪m, m2⟫_ℝ = 0) : Dir w m := by
  obtain ⟨r, hr, rfl⟩ := h1
  obtain ⟨s, hs, rfl⟩ := h2
  rw [real_inner_smul_right] at o1 o2
  obtain ⟨q, hq⟩ := par_of_perp hc hm ((mul_eq_zero.1 o1).resolve_left hr)
    ((mul_eq_zero.1 o2).resolve_left hs) e1 e2
  exact ⟨q, by rintro rfl; exact hw (by rw [hq, zero_smul]), hq⟩

/-- A frame along three pairwise orthogonal vectors, with signs chosen so that two further vectors
have two coordinates of the same sign. -/
theorem exists_frame {z0 z1 z2 u v : E} (h0 : z0 ≠ 0) (h1 : z1 ≠ 0) (h2 : z2 ≠ 0)
    (h01 : ⟪z0, z1⟫_ℝ = 0) (h02 : ⟪z0, z2⟫_ℝ = 0) (h12 : ⟪z1, z2⟫_ℝ = 0) :
    ∃ L : E ≃ₗᵢ[ℝ] E, Dir z0 (L (vec 1 0 0)) ∧ Dir z1 (L (vec 0 1 0)) ∧ Dir z2 (L (vec 0 0 1)) ∧
      0 ≤ ⟪u, L (vec 0 1 0)⟫_ℝ * ⟪u, L (vec 0 0 1)⟫_ℝ ∧
      0 ≤ ⟪v, L (vec 1 0 0)⟫_ℝ * ⟪v, L (vec 0 0 1)⟫_ℝ := by
  have sgn : ∀ a : ℝ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * a := by
    intro a
    rcases le_total 0 a with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨s1, hs1, g1⟩ := sgn (⟪u, z2⟫_ℝ * ⟪u, z1⟫_ℝ)
  obtain ⟨s0, hs0, g0⟩ := sgn (⟪v, z2⟫_ℝ * ⟪v, z0⟫_ℝ)
  have n0 := norm_pos_iff.2 h0
  have n1 := norm_pos_iff.2 h1
  have n2 := norm_pos_iff.2 h2
  have q0 : s0 ≠ 0 := by rcases hs0 with rfl | rfl <;> norm_num
  have q1 : s1 ≠ 0 := by rcases hs1 with rfl | rfl <;> norm_num
  have a0 : |s0| = 1 := by rcases hs0 with rfl | rfl <;> norm_num
  have a1 : |s1| = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  let f : Fin 3 → E := ![(s0 / ‖z0‖) • z0, (s1 / ‖z1‖) • z1, (1 / ‖z2‖) • z2]
  have hf : Orthonormal ℝ f := by
    constructor
    · intro i
      fin_cases i <;> simp [f, norm_smul, a0, a1, n0.ne', n1.ne', n2.ne']
    · intro i j hij
      have h10 := symm0' h01
      have h20 := symm0' h02
      have h21 := symm0' h12
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simp [f, real_inner_smul_left, real_inner_smul_right, *]
  let b := (basisOfOrthonormalOfCardEqFinrank hf (by simp)).toOrthonormalBasis (by
    rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hf)
  have hb : ∀ i, b i = f i := by intro i; simp [b]
  have hL : ∀ x y z : ℝ, b.repr.symm (vec x y z) = x • f 0 + y • f 1 + z • f 2 := by
    intro x y z
    rw [← b.sum_repr_symm]
    simp [Fin.sum_univ_three, hb, vec]
  refine ⟨b.repr.symm, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨‖z0‖ / s0, div_ne_zero n0.ne' q0, ?_⟩
    rw [hL]; simp only [f, Matrix.cons_val, smul_smul, one_mul, zero_mul, zero_smul, add_zero]
    rw [div_mul_div_cancel₀ q0, div_self n0.ne', one_smul]
  · refine ⟨‖z1‖ / s1, div_ne_zero n1.ne' q1, ?_⟩
    rw [hL]; simp only [f, Matrix.cons_val, smul_smul, one_mul, zero_mul, zero_smul, add_zero, zero_add]
    rw [div_mul_div_cancel₀ q1, div_self n1.ne', one_smul]
  · refine ⟨‖z2‖, n2.ne', ?_⟩
    rw [hL]; simp only [f, Matrix.cons_val, smul_smul, one_mul, zero_mul, zero_smul, zero_add]
    rw [mul_one_div_cancel n2.ne', one_smul]
  · rw [hL, hL]
    simp only [f, Matrix.cons_val, one_smul, zero_smul, add_zero, zero_add, real_inner_smul_right]
    have : s1 / ‖z1‖ * ⟪u, z1⟫_ℝ * (1 / ‖z2‖ * ⟪u, z2⟫_ℝ) =
      s1 * (⟪u, z2⟫_ℝ * ⟪u, z1⟫_ℝ) / (‖z1‖ * ‖z2‖) := by field_simp
    rw [this]; positivity
  · rw [hL, hL]
    simp only [f, Matrix.cons_val, one_smul, zero_smul, add_zero, zero_add, real_inner_smul_right]
    have : s0 / ‖z0‖ * ⟪v, z0⟫_ℝ * (1 / ‖z2‖ * ⟪v, z2⟫_ℝ) =
      s0 * (⟪v, z2⟫_ℝ * ⟪v, z0⟫_ℝ) / (‖z0‖ * ‖z2‖) := by field_simp
    rw [this]; positivity
where
  symm0' {u v : E} (h : ⟪u, v⟫_ℝ = 0) : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

theorem vec_ne {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : vec a b c ≠ 0 := by
  intro e
  have h0 := congrFun (congrArg (fun v : E => (v : Fin 3 → ℝ)) e) 0
  have h1 := congrFun (congrArg (fun v : E => (v : Fin 3 → ℝ)) e) 1
  have h2 := congrFun (congrArg (fun v : E => (v : Fin 3 → ℝ)) e) 2
  simp [vec] at h0 h1 h2
  tauto

theorem crs_vec (a b c a' b' c' : ℝ) :
    crs (vec a b c) (vec a' b' c') = ![b * c' - c * b', c * a' - a * c', a * b' - b * a'] := by
  simp [crs, vec]

theorem crs_vec_ne {a b c a' b' c' : ℝ}
    (h : b * c' - c * b' ≠ 0 ∨ c * a' - a * c' ≠ 0 ∨ a * b' - b * a' ≠ 0) :
    crs (vec a b c) (vec a' b' c') ≠ 0 := by
  rw [crs_vec]; intro e
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  have h2 := congrFun e 2
  simp only [Matrix.cons_val, Pi.zero_apply] at h0 h1 h2
  tauto

theorem eq_vec (w : E) : w = vec (w 0) (w 1) (w 2) := by
  ext k; fin_cases k <;> simp [vec]

theorem smul_vec (r a b c : ℝ) : r • vec a b c = vec (r * a) (r * b) (r * c) := by
  ext k; fin_cases k <;> simp [vec]

/-- A vector in the span of `a`, `b` is at a right angle to what is at a right angle to both. -/
theorem inner_span {a b p m : E} (h : p ∈ Submodule.span ℝ {a, b}) (h1 : ⟪a, m⟫_ℝ = 0)
    (h2 : ⟪b, m⟫_ℝ = 0) : ⟪p, m⟫_ℝ = 0 := by
  obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.1 h
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]; simp

/-- **Rigidity in coordinates.** -/
theorem rigid_coords {y : ℕ → E} {q : E} (h : Placement y q) (h0 : Dir (y 0) (vec 1 0 0))
    (h1 : Dir (y 1) (vec 0 1 0)) (h2 : Dir (y 2) (vec 0 0 1)) (h3 : 0 ≤ y 3 1 * y 3 2)
    (h5 : 0 ≤ y 5 0 * y 5 2) :
    (∀ i ∈ actives, Dir (y i) (ex i)) ∧ Dir q (ex 19) := by
  have T : ∀ t ∈ triples, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪y i, y j⟫_ℝ = 0 := h.triple
  have R : ∀ t ∈ pairs, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪y i, y j⟫_ℝ = 0 := h.pair
  have ne : ∀ i ∈ actives, y i ≠ 0 := h.ne_zero
  have np : ∀ {i j : ℕ} {m : E}, i ∈ actives → j ∈ actives → i ≠ j → Dir (y i) m →
      ∀ r : ℝ, y j ≠ r • m := by
    rintro i j m hi hj hij ⟨s, hs, e⟩ r e'
    refine h.not_parallel i hi j hj hij (r / s) ?_
    rw [e, e', smul_smul, div_mul_cancel₀ _ hs]
  have e30 := T {0, 3, 4} (by decide) 3 (by decide) 0 (by decide) (by decide)
  have e51 := T {1, 5, 6} (by decide) 5 (by decide) 1 (by decide) (by decide)
  have e112 := T {2, 11, 12} (by decide) 11 (by decide) 2 (by decide) (by decide)
  -- 3 = (0, 1, a)
  obtain ⟨a, ha, d3⟩ : ∃ a : ℝ, 0 < a ∧ Dir (y 3) (vec 0 1 a) := by
    have z : y 3 0 = 0 := by
      obtain ⟨r, hr, e⟩ := h0
      rw [e, real_inner_smul_right, eq_vec (y 3), inner_vec] at e30
      have := (mul_eq_zero.1 e30).resolve_left hr
      linarith
    have k1 : y 3 1 ≠ 0 := fun k => np (i := 2) (j := 3) (by decide) (by decide) (by decide) h2 (y 3 2)
      (by rw [smul_vec]; conv_lhs => rw [eq_vec (y 3), z, k]
          simp)
    have k2 : y 3 2 ≠ 0 := fun k => np (i := 1) (j := 3) (by decide) (by decide) (by decide) h1 (y 3 1)
      (by rw [smul_vec]; conv_lhs => rw [eq_vec (y 3), z, k]
          simp)
    have k3 : 0 < y 3 1 * y 3 2 := lt_of_le_of_ne h3 (mul_ne_zero k1 k2).symm
    refine ⟨y 3 2 / y 3 1, ?_, y 3 1, k1, ?_⟩
    · rw [show y 3 2 / y 3 1 = (y 3 1 * y 3 2) / (y 3 1) ^ 2 by field_simp]; positivity
    · rw [smul_vec, mul_div_cancel₀ _ k1]; conv_lhs => rw [eq_vec (y 3), z]
      simp
  -- 5 = (b, 0, 1)
  obtain ⟨b, hb, d5⟩ : ∃ b : ℝ, 0 < b ∧ Dir (y 5) (vec b 0 1) := by
    have z : y 5 1 = 0 := by
      obtain ⟨r, hr, e⟩ := h1
      rw [e, real_inner_smul_right, eq_vec (y 5), inner_vec] at e51
      have := (mul_eq_zero.1 e51).resolve_left hr
      linarith
    have k1 : y 5 0 ≠ 0 := fun k => np (i := 2) (j := 5) (by decide) (by decide) (by decide) h2 (y 5 2)
      (by rw [smul_vec]; conv_lhs => rw [eq_vec (y 5), z, k]
          simp)
    have k2 : y 5 2 ≠ 0 := fun k => np (i := 0) (j := 5) (by decide) (by decide) (by decide) h0 (y 5 0)
      (by rw [smul_vec]; conv_lhs => rw [eq_vec (y 5), z, k]
          simp)
    have k3 : 0 < y 5 0 * y 5 2 := lt_of_le_of_ne h5 (mul_ne_zero k1 k2).symm
    refine ⟨y 5 0 / y 5 2, ?_, y 5 2, k2, ?_⟩
    · rw [show y 5 0 / y 5 2 = (y 5 0 * y 5 2) / (y 5 2) ^ 2 by field_simp]; positivity
    · rw [smul_vec, mul_div_cancel₀ _ k2]; conv_lhs => rw [eq_vec (y 5), z]
      simp
  -- 11 = (1, c, 0)
  obtain ⟨c, hc, d11⟩ : ∃ c : ℝ, c ≠ 0 ∧ Dir (y 11) (vec 1 c 0) := by
    have z : y 11 2 = 0 := by
      obtain ⟨r, hr, e⟩ := h2
      rw [e, real_inner_smul_right, eq_vec (y 11), inner_vec] at e112
      have := (mul_eq_zero.1 e112).resolve_left hr
      linarith
    have k1 : y 11 0 ≠ 0 := fun k => np (i := 1) (j := 11) (by decide) (by decide) (by decide) h1
      (y 11 1) (by rw [smul_vec]; conv_lhs => rw [eq_vec (y 11), z, k]
                   simp)
    have k2 : y 11 1 ≠ 0 := fun k => np (i := 0) (j := 11) (by decide) (by decide) (by decide) h0
      (y 11 0) (by rw [smul_vec]; conv_lhs => rw [eq_vec (y 11), z, k]
                   simp)
    refine ⟨y 11 1 / y 11 0, div_ne_zero k2 k1, y 11 0, k1, ?_⟩
    rw [smul_vec, mul_div_cancel₀ _ k1]; conv_lhs => rw [eq_vec (y 11), z]
    simp
  -- 7 and 9
  have d7 : Dir (y 7) (vec (a * c) (-a) 1) := d3.step d11 (ne 7 (by decide))
    (R {3, 7} (by decide) 7 (by decide) 3 (by decide) (by decide))
    (T {7, 9, 11} (by decide) 7 (by decide) 11 (by decide) (by decide))
    (crs_vec_ne (by right; right; norm_num)) (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d9 : Dir (y 9) (vec (-c) 1 (b * c)) := d5.step d11 (ne 9 (by decide))
    (R {5, 9} (by decide) 9 (by decide) 5 (by decide) (by decide))
    (T {7, 9, 11} (by decide) 9 (by decide) 11 (by decide) (by decide))
    (crs_vec_ne (by right; left; norm_num)) (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have hbc : b * c = a * (1 + c ^ 2) := by
    have := (d7.inner d9).1 (T {7, 9, 11} (by decide) 7 (by decide) 9 (by decide) (by decide))
    rw [inner_vec] at this; linarith
  have hc0 : 0 < c := by
    have : 0 < b * c := by rw [hbc]; positivity
    exact (pos_iff_pos_of_mul_pos this).1 hb
  have d4 : Dir (y 4) (vec 0 (-a) 1) := h0.step d3 (ne 4 (by decide))
    (T {0, 3, 4} (by decide) 4 (by decide) 0 (by decide) (by decide))
    (T {0, 3, 4} (by decide) 4 (by decide) 3 (by decide) (by decide))
    (crs_vec_ne (by right; right; norm_num)) (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d6 : Dir (y 6) (vec 1 0 (-b)) := h1.step d5 (ne 6 (by decide))
    (T {1, 5, 6} (by decide) 6 (by decide) 1 (by decide) (by decide))
    (T {1, 5, 6} (by decide) 6 (by decide) 5 (by decide) (by decide))
    (crs_vec_ne (by left; norm_num)) (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d12 : Dir (y 12) (vec (-c) 1 0) := h2.step d11 (ne 12 (by decide))
    (T {2, 11, 12} (by decide) 12 (by decide) 2 (by decide) (by decide))
    (T {2, 11, 12} (by decide) 12 (by decide) 11 (by decide) (by decide))
    (crs_vec_ne (by right; left; norm_num)) (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d13 : Dir (y 13) (vec (a * b) 1 a) := d4.step d6 (ne 13 (by decide))
    (T {4, 13, 14} (by decide) 13 (by decide) 4 (by decide) (by decide))
    (R {6, 13} (by decide) 13 (by decide) 6 (by decide) (by decide))
    (crs_vec_ne (by right; left; norm_num)) (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d14 : Dir (y 14) (vec (1 + a ^ 2) (-(a * b)) (-(a ^ 2 * b))) := d4.step d13 (ne 14 (by decide))
    (T {4, 13, 14} (by decide) 14 (by decide) 4 (by decide) (by decide))
    (T {4, 13, 14} (by decide) 14 (by decide) 13 (by decide) (by decide))
    (crs_vec_ne (by left; nlinarith)) (vec_ne (by left; positivity))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d17 : Dir (y 17) (vec a (a * c) (-c)) := d3.step d12 (ne 17 (by decide))
    (by rw [real_inner_comm]; exact h.extra)
    (T {12, 16, 17} (by decide) 17 (by decide) 12 (by decide) (by decide))
    (crs_vec_ne (by right; right; simpa using hc)) (vec_ne (by left; exact ha.ne'))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d16 : Dir (y 16) (vec 1 c b) := d12.step d17 (ne 16 (by decide))
    (T {12, 16, 17} (by decide) 16 (by decide) 12 (by decide) (by decide))
    (T {12, 16, 17} (by decide) 16 (by decide) 17 (by decide) (by decide))
    (crs_vec_ne (by left; simpa using hc)) (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; linear_combination -hbc)
  -- the state
  have hs : ∀ {i j : ℕ} {mi mj m : E}, ({i, j} : Finset ℕ) ∈ pairs → Dir (y i) mi → Dir (y j) mj →
      ⟪mi, m⟫_ℝ = 0 → ⟪mj, m⟫_ℝ = 0 → ⟪q, m⟫_ℝ = 0 := by
    rintro i j mi mj m hp ⟨r, -, e⟩ ⟨s, -, e'⟩ o1 o2
    have := h.spans _ hp
    rw [Finset.coe_pair, Set.image_pair] at this
    exact inner_span this (by rw [e, real_inner_smul_left, o1, mul_zero])
      (by rw [e', real_inner_smul_left, o2, mul_zero])
  have q8 : ⟪q, vec (1 + a ^ 2) (a ^ 2 * c) (-(a * c))⟫_ℝ = 0 := hs (by decide) d3 d7
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have q10 : ⟪q, vec 1 (c * (1 + b ^ 2)) (-b)⟫_ℝ = 0 := hs (by decide) d5 d9
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have q15 : ⟪q, vec b (-(a * (1 + b ^ 2))) 1⟫_ℝ = 0 := hs (by decide) d6 d13
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have dir1 : ∀ m : E, Dir m m := fun m => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have d19 : Dir q (vec (a * b - c) 1 (a + b * c)) := (dir1 _).step (dir1 _) h.state q10 q15
    (crs_vec_ne (by right; left; nlinarith [sq_nonneg b])) (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have hac : a = c := by
    have := (d19.inner (dir1 _)).1 q8
    rw [inner_vec] at this
    have h1 : (a - c) * ((a + c) * (1 + a ^ 2 * (1 + c ^ 2))) = 0 := by
      linear_combination c * this - (a + a ^ 3 - a * c ^ 2) * hbc
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (by positivity))
  subst hac
  have hb' : b = 1 + a ^ 2 := by
    apply mul_right_cancel₀ ha.ne'; linear_combination hbc
  subst hb'
  have h4 : a ^ 4 = 1 - 2 * a ^ 2 := by
    have := (d14.inner d16).1 (R {14, 16} (by decide) 14 (by decide) 16 (by decide) (by decide))
    rw [inner_vec] at this
    have h1 : (1 + a ^ 2) * (1 - 2 * a ^ 2 - a ^ 4) = 0 := by linear_combination this
    linarith [(mul_eq_zero.1 h1).resolve_left (by positivity)]
  obtain rfl := eq_root ha h4
  have hex : ∀ {i : ℕ} {w : E} {a b c : ℝ}, Dir w (vec a b c) → a = (exZ i 0).val →
      b = (exZ i 1).val → c = (exZ i 2).val → Dir w (ex i) := by
    rintro i w a b c h rfl rfl rfl; exact h
  constructor
  · intro i hi
    simp only [actives, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine hex h0 ?_ ?_ ?_ <;> simp [exZ, Z4.val]
    · refine hex h1 ?_ ?_ ?_ <;> simp [exZ, Z4.val]
    · refine hex h2 ?_ ?_ ?_ <;> simp [exZ, Z4.val]
    · refine hex d3 ?_ ?_ ?_ <;> simp [exZ, Z4.val]
    · refine hex d4 ?_ ?_ ?_ <;> simp [exZ, Z4.val]
    · refine hex d5 ?_ ?_ ?_ <;> simp [exZ, Z4.val]
    · refine hex d6 ?_ ?_ ?_ <;> simp [exZ, Z4.val] <;> ring
    · refine hex d7 ?_ ?_ ?_ <;> simp [exZ, Z4.val] <;> ring
    · refine hex d9 ?_ ?_ ?_ <;> simp [exZ, Z4.val] <;> ring
    · refine hex d11 ?_ ?_ ?_ <;> simp [exZ, Z4.val]
    · refine hex d12 ?_ ?_ ?_ <;> simp [exZ, Z4.val]
    · refine hex d13 ?_ ?_ ?_ <;> simp [exZ, Z4.val] <;> ring
    · refine hex d14 ?_ ?_ ?_ <;> simp [exZ, Z4.val] <;> linarith
    · refine hex d16 ?_ ?_ ?_ <;> simp [exZ, Z4.val]
    · refine hex d17 ?_ ?_ ?_ <;> simp [exZ, Z4.val] <;> ring
  · refine hex d19 ?_ ?_ ?_ <;> simp [exZ, Z4.val] <;> ring

/-- A linear isometry carries placements to placements. -/
theorem Placement.map {z : ℕ → E} {p : E} (h : Placement z p) (L : E ≃ₗᵢ[ℝ] E) :
    Placement (fun i => L (z i)) (L p) where
  state := (map_ne_zero_iff L L.injective).2 h.state
  ne_zero i hi := (map_ne_zero_iff L L.injective).2 (h.ne_zero i hi)
  not_parallel i hi j hj hij r e := h.not_parallel i hi j hj hij r (L.injective (by rw [e, map_smul]))
  triple t ht i hi j hj hij := by rw [L.inner_map_map]; exact h.triple t ht i hi j hj hij
  pair t ht i hi j hj hij := by rw [L.inner_map_map]; exact h.pair t ht i hi j hj hij
  spans t ht := by
    have := Submodule.mem_map_of_mem (f := (L.toLinearEquiv : E →ₗ[ℝ] E)) (h.spans t ht)
    rw [Submodule.map_span, Set.image_image] at this
    exact this
  extra := by rw [L.inner_map_map]; exact h.extra

/-- **Rigidity** (math-model 028b, real case).  Every placement of the graph, the state included, is
the example up to an orthogonal transformation and the lengths of the vectors. -/
theorem Placement.isExample {z : ℕ → E} {p : E} (h : Placement z p) : IsExample z p := by
  obtain ⟨L, h0, h1, h2, h3, h5⟩ := exists_frame (u := z 3) (v := z 5) (h.ne_zero 0 (by decide))
    (h.ne_zero 1 (by decide)) (h.ne_zero 2 (by decide))
    (h.triple {0, 1, 2} (by decide) 0 (by decide) 1 (by decide) (by decide))
    (h.triple {0, 1, 2} (by decide) 0 (by decide) 2 (by decide) (by decide))
    (h.triple {0, 1, 2} (by decide) 1 (by decide) 2 (by decide) (by decide))
  have back : ∀ {w m : E}, Dir w (L m) → Dir (L.symm w) m := by
    rintro w m ⟨r, hr, rfl⟩; exact ⟨r, hr, by simp⟩
  have mv : ∀ u m : E, ⟪u, L m⟫_ℝ = ⟪L.symm u, m⟫_ℝ := by
    intro u m; rw [← L.symm.inner_map_map, L.symm_apply_apply]
  rw [mv, mv, eq_vec (L.symm _), inner_vec, inner_vec] at h3 h5
  obtain ⟨g, g'⟩ := rigid_coords (h.map L.symm) (back h0) (back h1) (back h2)
    (by simpa using h3) (by simpa using h5)
  have fwd : ∀ {w m : E}, Dir (L.symm w) m → ∃ r : ℝ, r ≠ 0 ∧ w = r • L m := by
    rintro w m ⟨r, hr, e⟩; exact ⟨r, hr, by rw [← map_smul, ← e, L.apply_symm_apply]⟩
  exact ⟨L, fun i hi => fwd (g i hi), fwd g'⟩

end FifteenActive
