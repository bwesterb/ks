import SphericalMixtures.Defect

/-! # 084b, section 2: nine crossings -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares Finset
open SevenAndThree (RealRays)

namespace SphericalMixtures

/-- The entry `i, j` of the projector on `v`. -/
noncomputable def pr (v : E) (i j : Fin 3) : ℝ := v i * v j / ‖v‖ ^ 2

theorem pr_comm (v : E) (i j : Fin 3) : pr v i j = pr v j i := by unfold pr; rw [mul_comm]

theorem readings_pr {V : Type} [Fintype V] (x : V → E) (H : Matrix (Fin 3) (Fin 3) ℝ) (v : V) : readings x H v = ∑ i, ∑ j, H i j * pr (x v) i j := by
  change (∑ i, ∑ j, H i j * (x v i * x v j)) / ‖x v‖ ^ 2 = _
  rw [sum_div]; refine sum_congr rfl fun i _ => ?_
  rw [sum_div]; exact sum_congr rfl fun j _ => by unfold pr; ring

/-- **Three numbers of sum zero**: if no quotient of two of them is more than 1, they are `t, t, -2t`. -/
theorem three_numbers {n m : Fin 3 → ℝ} (h0 : n 0 + n 1 + n 2 = 0) (hm : ∀ i, m i * n i = -1) (hT : ∀ i j, 0 ≤ 1 + m i * n j) :
    ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ n i = n j ∧ n l = -2 * n i := by
  have ne : ∀ i, n i ≠ 0 := fun i e => by have := hm i; rw [e] at this; norm_num at this
  have eq : ∀ i j, 0 < n i * n j → n i = n j := fun i j h => by
    have a : ∀ i j, 0 < n i * n j → n i * n j ≤ n i ^ 2 := fun i j h => by
      have k := mul_nonneg (hT i j) (sq_nonneg (n i))
      have : (1 + m i * n j) * n i ^ 2 = n i ^ 2 - n i * n j := by linear_combination n i * n j * hm i
      linarith
    have h1 := a i j h; have h2 := a j i (by rwa [mul_comm])
    have : (n i - n j) ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  rcases lt_or_gt_of_ne (mul_ne_zero (ne 0) (ne 1)) with h01 | h01
  · rcases lt_or_gt_of_ne (mul_ne_zero (ne 0) (ne 2)) with h02 | h02
    · have h12 : 0 < n 1 * n 2 := by
        have := mul_pos_of_neg_of_neg h01 h02
        have p := sq_pos_of_ne_zero (ne 0)
        by_contra hn; push Not at hn; nlinarith
      have e := eq 1 2 h12
      exact ⟨1, 2, 0, by decide, by decide, by decide, e, by linarith⟩
    · have e := eq 0 2 h02
      exact ⟨0, 2, 1, by decide, by decide, by decide, e, by linarith⟩
  · have e := eq 0 1 h01
    exact ⟨0, 1, 2, by decide, by decide, by decide, e, by linarith⟩

open Matrix in
/-- **The matrix part of the proof**: projectors on perpendicular pairs whose tensor sum is `I ⊗ I + M ⊗ N` have the same second line six times. -/
theorem six_times {κ : Type} [Fintype κ] {p q : κ → E} (hp : ∀ k, p k ≠ 0) (hq : ∀ k, q k ≠ 0) (o : ∀ k, ⟪p k, q k⟫_ℝ = 0) {M N : Matrix (Fin 3) (Fin 3) ℝ}
    (star : ∀ i j c d, ∑ k, pr (p k) i j * pr (q k) c d = (if i = j then 1 else 0) * (if c = d then 1 else 0) + M i j * N c d)
    (sumP : ∀ i j, ∑ k, pr (p k) i j = if i = j then 3 else 0) :
    ∃ e : E, ‖e‖ = 1 ∧ ∃ S : Finset κ, S.card = 6 ∧ ∀ k ∈ S, q k = ⟪e, q k⟫_ℝ • e := by
  classical
  have np : ∀ k, ‖p k‖ ^ 2 ≠ 0 := fun k => pow_ne_zero 2 (norm_ne_zero_iff.2 (hp k))
  have nq : ∀ k, ‖q k‖ ^ 2 ≠ 0 := fun k => pow_ne_zero 2 (norm_ne_zero_iff.2 (hq k))
  -- contraction
  have MN : M * N = -1 := by
    ext i d
    have h : ∑ j, ∑ k, pr (p k) i j * pr (q k) j d = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun k _ => ?_
      have := o k; rw [inner_coords] at this
      have e : ∑ j, pr (p k) i j * pr (q k) j d = p k i * q k d / (‖p k‖ ^ 2 * ‖q k‖ ^ 2) * (p k 0 * q k 0 + p k 1 * q k 1 + p k 2 * q k 2) := by
        simp only [Fin.sum_univ_three, pr]; field_simp
      rw [e, this, mul_zero]
    simp only [star, sum_add_distrib] at h
    have e : ∑ j, (if i = j then (1 : ℝ) else 0) * (if j = d then 1 else 0) = if i = d then 1 else 0 := by simp
    rw [e] at h
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]; linarith
  have M0 : ∃ i j, M i j ≠ 0 := by
    by_contra hn; push Not at hn
    have : M = 0 := by ext i j; exact hn i j
    rw [this, zero_mul] at MN
    have := congrFun (congrFun MN 0) 0; simp at this
  obtain ⟨i₀, j₀, hM⟩ := M0
  have Ns : N.IsHermitian := by
    ext c d
    rw [Matrix.conjTranspose_apply, star_trivial]
    have h1 := star i₀ j₀ d c; have h2 := star i₀ j₀ c d
    simp only [pr_comm (q _) d c] at h1
    rw [h1] at h2
    have : (if d = c then (1 : ℝ) else 0) = if c = d then 1 else 0 := by simp only [eq_comm]
    rw [this] at h2
    exact mul_left_cancel₀ hM (add_left_cancel h2)
  have trq : ∀ k, pr (q k) 0 0 + pr (q k) 1 1 + pr (q k) 2 2 = 1 := fun k => by
    unfold pr; rw [← add_div, ← add_div, div_eq_one_iff_eq (nq k), norm_sq_coords]; ring
  have trN : N.trace = 0 := by
    have h0 := star i₀ j₀ 0 0; have h1 := star i₀ j₀ 1 1; have h2 := star i₀ j₀ 2 2
    have h : ∑ k, pr (p k) i₀ j₀ * (pr (q k) 0 0 + pr (q k) 1 1 + pr (q k) 2 2) = ∑ k, pr (p k) i₀ j₀ := sum_congr rfl fun k _ => by rw [trq, mul_one]
    simp only [mul_add, sum_add_distrib] at h
    rw [h0, h1, h2, sumP] at h
    have : M i₀ j₀ * N.trace = 0 := by
      rw [Matrix.trace_fin_three]
      by_cases e : i₀ = j₀ <;> simp only [e, ite_true, ite_false] at h ⊢ <;> linarith
    exact (mul_eq_zero.1 this).resolve_left hM
  -- the eigenbasis of `N`
  let B : Axes := Ns.eigenvectorBasis
  let n : Fin 3 → ℝ := Ns.eigenvalues
  have eig : ∀ j, N *ᵥ (B j : Fin 3 → ℝ) = n j • (B j : Fin 3 → ℝ) := fun j => Ns.mulVec_eigenvectorBasis j
  let m : Fin 3 → ℝ := fun i => (B i : Fin 3 → ℝ) ⬝ᵥ M *ᵥ (B i : Fin 3 → ℝ)
  have BB : ∀ i, (B i : Fin 3 → ℝ) ⬝ᵥ (B i : Fin 3 → ℝ) = 1 := fun i => by
    have := B.norm_eq_one i
    have h := norm_sq_coords (B i); rw [this] at h
    simp only [dotProduct, Fin.sum_univ_three]; linarith
  have mn : ∀ i, m i * n i = -1 := fun i => by
    have h : M *ᵥ (N *ᵥ (B i : Fin 3 → ℝ)) = -(B i : Fin 3 → ℝ) := by rw [Matrix.mulVec_mulVec, MN, Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [eig, Matrix.mulVec_smul] at h
    have h' := congrArg (fun v => (B i : Fin 3 → ℝ) ⬝ᵥ v) h
    simp only [dotProduct_smul, dotProduct_neg, BB, smul_eq_mul] at h'
    linarith
  have n0 : n 0 + n 1 + n 2 = 0 := by
    have := Ns.trace_eq_sum_eigenvalues
    rw [trN, Fin.sum_univ_three] at this
    simpa using this.symm
  -- squared projections on the eigenbasis
  have sq : ∀ (v : E) (j : Fin 3), cosSq (B j) v = ∑ a, ∑ b, B j a * B j b * pr v a b := fun v j => by
    unfold cosSq pr; rw [B.norm_eq_one, inner_coords]; simp only [Fin.sum_univ_three]; ring
  have T : ∀ i j, ∑ k, cosSq (B i) (p k) * cosSq (B j) (q k) = 1 + m i * n j := fun i j => by
    have e : ∑ k, cosSq (B i) (p k) * cosSq (B j) (q k) = ∑ a, ∑ b, ∑ c, ∑ d, B i a * B i b * (B j c * B j d) * ∑ k, pr (p k) a b * pr (q k) c d := by
      have e' : ∀ k, cosSq (B i) (p k) * cosSq (B j) (q k) = ∑ a, ∑ b, ∑ c, ∑ d, B i a * B i b * (B j c * B j d) * (pr (p k) a b * pr (q k) c d) := fun k => by
        rw [sq, sq, sum_mul]; refine sum_congr rfl fun a _ => ?_
        rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
      simp only [e', mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
      rw [sum_comm]
    have nj : (B j : Fin 3 → ℝ) ⬝ᵥ N *ᵥ (B j : Fin 3 → ℝ) = n j := by rw [eig, dotProduct_smul, BB, smul_eq_mul, mul_one]
    have b1 := BB i; have b2 := BB j
    rw [e, ← nj]
    simp only [star, m, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at b1 b2 ⊢
    simp
    linear_combination (B j 0 * B j 0 + B j 1 * B j 1 + B j 2 * B j 2) * b1 + b2
  have nn : ∀ i j k, 0 ≤ cosSq (B i) (p k) * cosSq (B j) (q k) := fun i j k => mul_nonneg (cosSq_nonneg _ _) (cosSq_nonneg _ _)
  obtain ⟨i, j, l, ij, il, jl, e1, e2⟩ := three_numbers n0 mn fun i j => by rw [← T]; exact sum_nonneg fun k _ => nn i j k
  have zero : ∀ a b, 1 + m a * n b = 0 → ∀ k, cosSq (B a) (p k) * cosSq (B b) (q k) = 0 := fun a b h k => by
    rw [← T] at h; exact (sum_eq_zero_iff_of_nonneg fun k _ => nn a b k).1 h k (mem_univ k)
  have zii := zero i i (by rw [mn]; norm_num)
  have zij := zero i j (by rw [← e1, mn]; norm_num)
  have zji := zero j i (by rw [e1, mn]; norm_num)
  have zjj := zero j j (by rw [mn]; norm_num)
  have zll := zero l l (by rw [mn]; norm_num)
  have six : ∑ k, (cosSq (B i) (p k) + cosSq (B j) (p k)) * cosSq (B l) (q k) = 6 := by
    simp only [add_mul, sum_add_distrib, T, e2]
    have := mn i; have h2 : m j * n i = -1 := by rw [e1]; exact mn j
    linear_combination -2 * this - 2 * h2
  have full : ∀ {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l → ∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f i + f j + f l := by
    intro i j l a b c f
    fin_cases i <;> fin_cases j <;> fin_cases l <;> first | exact absurd rfl a | exact absurd rfl b | exact absurd rfl c | (simp; try ring)
  have one : ∀ v : E, v ≠ 0 → cosSq (B i) v + cosSq (B j) v + cosSq (B l) v = 1 := fun v hv => by
    rw [← full ij il jl fun a => cosSq (B a) v]
    simp only [cosSq_axis]; exact co_sq B hv
  have cases : ∀ k, (cosSq (B i) (p k) + cosSq (B j) (p k)) * cosSq (B l) (q k) = if cosSq (B l) (q k) = 1 then 1 else 0 := fun k => by
    have o1 := one _ (hp k); have o2 := one _ (hq k)
    by_cases h : cosSq (B l) (q k) = 0
    · rw [h, mul_zero, if_neg (by norm_num)]
    · have pl : cosSq (B l) (p k) = 0 := (mul_eq_zero.1 (zll k)).resolve_right h
      have s : cosSq (B i) (p k) + cosSq (B j) (p k) = 1 := by linarith
      have t : (cosSq (B i) (p k) + cosSq (B j) (p k)) * (cosSq (B i) (q k) + cosSq (B j) (q k)) = 0 := by linear_combination zii k + zij k + zji k + zjj k
      rw [s, one_mul] at t
      have : cosSq (B l) (q k) = 1 := by linarith
      rw [s, this]; simp
  refine ⟨B l, B.norm_eq_one l, univ.filter fun k => cosSq (B l) (q k) = 1, ?_, fun k hk => ?_⟩
  · simp only [cases] at six
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one] at six
    exact_mod_cast six
  · have h1 := (mem_filter.1 hk).2
    have o2 := one _ (hq k)
    have zi : ⟪B i, q k⟫_ℝ = 0 := by
      have : cosSq (B i) (q k) = 0 := by linarith [cosSq_nonneg (B i) (q k), cosSq_nonneg (B j) (q k)]
      rw [cosSq_axis] at this
      exact (div_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).resolve_right (norm_ne_zero_iff.2 (hq k))
    have zj : ⟪B j, q k⟫_ℝ = 0 := by
      have : cosSq (B j) (q k) = 0 := by linarith [cosSq_nonneg (B i) (q k), cosSq_nonneg (B j) (q k)]
      rw [cosSq_axis] at this
      exact (div_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).resolve_right (norm_ne_zero_iff.2 (hq k))
    have r := B.sum_repr (q k)
    have s : ∑ a, ⟪B a, q k⟫_ℝ • B a = ⟪B l, q k⟫_ℝ • B l := by
      refine sum_eq_single l (fun a _ hal => ?_) (by simp)
      have : a = i ∨ a = j ∨ a = l := by
        have : ∀ i j l a : Fin 3, i ≠ j → i ≠ l → j ≠ l → a = i ∨ a = j ∨ a = l := by decide
        exact this i j l a ij il jl
      rcases this with rfl | rfl | rfl
      · rw [zi, zero_smul]
      · rw [zj, zero_smul]
      · exact absurd rfl hal
    simp only [B.repr_apply_apply] at r
    rw [← s]; exact r.symm

section
variable {A B κ : Type} [Fintype A] [Fintype B] [Fintype κ] {x : A → E} {y : B → E} {a : κ → A} {b : κ → B}

/-- **One side cannot have `d = 0` with the other at most 1.** -/
theorem one_side (hx : RealRays x) (hy : RealRays y) (o : ∀ k, ⟪x (a k), y (b k)⟫_ℝ = 0) (ux : Mixture (orthGraph x) fun _ => 1 / 3) (uy : Mixture (orthGraph y) fun _ => 1 / 3)
    (one : ∀ c ∈ usable (orthGraph x) (fun _ => 1 / 3), ∀ c' ∈ usable (orthGraph y) (fun _ => 1 / 3), ∑ k, ind c (a k) * ind c' (b k) = 1)
    (h0 : defect x = 0) (h1 : defect y ≤ 1) : False := by
  classical
  obtain ⟨μ, hμ, fμ⟩ := full ux
  obtain ⟨ν, hν, fν⟩ := full uy
  have uμ : ∀ c, μ c ≠ 0 → c ∈ usable (orthGraph x) (fun _ => 1 / 3) := fun c h => usable_of_ne hμ h
  have uν : ∀ c, ν c ≠ 0 → c ∈ usable (orthGraph y) (fun _ => 1 / 3) := fun c h => usable_of_ne hν h
  -- a side at the uniform point
  have right : ∀ c' ∈ usable (orthGraph y) (fun _ => 1 / 3), ∑ k, 1 / 3 * ind c' (b k) = 1 := fun c' hc' => by
    have e : ∀ k, 1 / 3 * ind c' (b k) = ∑ c, μ c * (ind c (a k) * ind c' (b k)) := fun k => by
      have := hμ.marginal (a k); rw [this, sum_mul]; exact sum_congr rfl fun c _ => by ring
    simp only [e]; rw [sum_comm, ← hμ.total]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sum]
    by_cases h : μ c = 0
    · rw [h, zero_mul]
    · rw [one c (uμ c h) c' hc', mul_one]
  -- `V_A` against `V_B` and against the uniform point
  have left : ∀ v ∈ face (orthGraph x), ∀ c' ∈ usable (orthGraph y) (fun _ => 1 / 3), ∑ k, v (a k) * ind c' (b k) = 0 := fun v hv c' hc' => by
    obtain ⟨α, a1, a2, a3⟩ := mem_face hv
    have e : ∀ k, v (a k) * ind c' (b k) = ∑ c, α c * (ind c (a k) * ind c' (b k)) := fun k => by rw [a3, sum_mul]; exact sum_congr rfl fun c _ => by ring
    simp only [e]; rw [sum_comm, ← a2]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sum]
    by_cases h : α c = 0
    · rw [h, zero_mul]
    · rw [one c (a1 c h) c' hc', mul_one]
  have both : ∀ v ∈ face (orthGraph x), ∀ w ∈ face (orthGraph y), ∑ k, v (a k) * w (b k) = 0 := fun v hv w hw => by
    obtain ⟨α, a1, -, a3⟩ := mem_face hw
    have e : ∀ k, v (a k) * w (b k) = ∑ c, α c * (v (a k) * ind c (b k)) := fun k => by rw [a3, mul_sum]; exact sum_congr rfl fun c _ => by ring
    simp only [e]; rw [sum_comm]
    refine sum_eq_zero fun c _ => ?_
    rw [← mul_sum]
    by_cases h : α c = 0
    · rw [h, zero_mul]
    · rw [left v hv c (a1 c h), mul_zero]
  have leftU : ∀ v ∈ face (orthGraph x), ∑ k, v (a k) = 0 := fun v hv => by
    have e : ∀ k, v (a k) = 3 * ∑ c, ν c * (v (a k) * ind c (b k)) := fun k => by
      have := hν.marginal (b k)
      have h : ∑ c, ν c * (v (a k) * ind c (b k)) = v (a k) * (1 / 3) := by rw [this, mul_sum]; exact sum_congr rfl fun c _ => by ring
      rw [h]; ring
    rw [sum_congr rfl fun k _ => e k, ← mul_sum, sum_comm]
    rw [sum_eq_zero fun c _ => ?_, mul_zero]
    rw [← mul_sum]
    by_cases h : ν c = 0
    · rw [h, zero_mul]
    · rw [left v hv c (uν c h), mul_zero]
  have rightU : ∀ w ∈ face (orthGraph y), ∑ k, w (b k) = 0 := fun w hw => by
    obtain ⟨α, a1, a2, a3⟩ := mem_face hw
    have e : ∀ k, w (b k) = ∑ c, α c * (3 * (1 / 3 * ind c (b k))) := fun k => by rw [a3]; exact sum_congr rfl fun c _ => by ring
    simp only [e]; rw [sum_comm]
    have : ∑ c, α c * 3 = 0 := by rw [← sum_mul, a2, zero_mul]
    rw [← this]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sum, ← mul_sum]
    by_cases h : α c = 0
    · rw [h, zero_mul, zero_mul]
    · rw [right c (a1 c h), mul_one]
  have card : (Fintype.card κ : ℝ) = 9 := by
    have e : ∑ k : κ, (1 / 3 : ℝ) = ∑ c, ν c * ∑ k, ind c (b k) := by
      simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun k _ => hν.marginal (b k)
    have : ∑ c, ν c * ∑ k, ind c (b k) = 3 := by
      have : (3 : ℝ) = ∑ c, ν c * 3 := by rw [← sum_mul, hν.total, one_mul]
      rw [this]
      refine sum_congr rfl fun c _ => ?_
      by_cases h : ν c = 0
      · rw [h, zero_mul, zero_mul]
      · have := right c (uν c h); rw [← mul_sum] at this; congr 1; linarith
    rw [this, sum_const, card_univ, nsmul_eq_mul] at e; linarith
  -- all symmetric matrices on the side `x`
  have allH := defect_zero.1 h0
  have split : ∀ (H : Matrix (Fin 3) (Fin 3) ℝ) (v : A), readings x H v = readings x ((1 / 2 : ℝ) • (H + H.transpose) - (H.trace / 3) • 1) v + H.trace / 3 := fun H v => by
    have r1 := readings_one hx.1 v
    have rt : readings x H.transpose v = readings x H v := by
      rw [readings_pr, readings_pr, sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, pr_comm]
    simp only [map_sub, map_smul, map_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, r1, rt]; ring
  have part0 : ∀ H : Matrix (Fin 3) (Fin 3) ℝ, readings x ((1 / 2 : ℝ) • (H + H.transpose) - (H.trace / 3) • 1) ∈ face (orthGraph x) := fun H => allH _ (by
    constructor
    · simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_one, add_comm]
    · simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_one, smul_eq_mul]; simp; ring)
  have single : ∀ i j (v : A), readings x (Matrix.single i j 1) v = pr (x v) i j := fun i j v => by
    rw [readings_pr]; simp [Matrix.single_apply, ite_and]
  have trs : ∀ i j : Fin 3, (Matrix.single i j (1 : ℝ)).trace = if i = j then 1 else 0 := fun i j => by
    by_cases h : i = j
    · rw [h, Matrix.trace_single_eq_same, if_pos rfl]
    · rw [Matrix.trace_single_eq_of_ne _ _ _ h, if_neg h]
  have sumP : ∀ i j, ∑ k, pr (x (a k)) i j = if i = j then 3 else 0 := fun i j => by
    simp only [← single, split (Matrix.single i j 1), sum_add_distrib]
    rw [leftU _ (part0 _), trs, sum_const, card_univ, nsmul_eq_mul, card]; split_ifs <;> norm_num
  -- the operator `S`
  let S : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun := fun K => Matrix.of fun i j => ∑ k, pr (x (a k)) i j * readings y K (b k) - if i = j then K.trace else 0
      map_add' := fun K L => by
        ext i j; simp only [map_add, Pi.add_apply, Matrix.of_apply, Matrix.add_apply, mul_add, sum_add_distrib, Matrix.trace_add]; split_ifs <;> ring
      map_smul' := fun r K => by
        ext i j; simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.smul_apply, Matrix.trace_smul, RingHom.id_apply, mul_sub, mul_sum]
        congr 1
        · exact sum_congr rfl fun k _ => by ring
        · split_ifs <;> simp }
  have Sdef : ∀ K i j, S K i j = ∑ k, pr (x (a k)) i j * readings y K (b k) - if i = j then K.trace else 0 := fun _ _ _ => rfl
  have ker : ∀ K ∈ variations y, S K = 0 := fun K ⟨⟨_, k1⟩, k2⟩ => by
    ext i j
    rw [Sdef, k1, ite_self, sub_zero, Matrix.zero_apply]
    simp only [← single, split (Matrix.single i j 1), add_mul, sum_add_distrib]
    rw [both _ (part0 _) _ k2, ← mul_sum, rightU _ k2]; ring
  have S1 : S 1 = 0 := by
    ext i j
    rw [Sdef, Matrix.trace_one]; simp only [readings_one hy.1, mul_one]; rw [sumP]; split_ifs <;> simp
  have St : ∀ K, S K.transpose = S K := fun K => by
    ext i j
    rw [Sdef, Sdef, Matrix.trace_transpose]
    have rt : ∀ v, readings y K.transpose v = readings y K v := fun v => by
      rw [readings_pr, readings_pr, sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, pr_comm]
    simp only [rt]
  -- its range has dimension at most one
  let S0 := S.domRestrict sym0
  have rk : Module.finrank ℝ (LinearMap.range S0) ≤ 1 := by
    have rn := S0.finrank_range_add_finrank_ker
    have k4 : 4 ≤ Module.finrank ℝ (LinearMap.ker S0) := by
      have d4 : 4 ≤ Module.finrank ℝ (variations y) := by unfold defect at h1; omega
      let g : variations y →ₗ[ℝ] LinearMap.ker S0 :=
        LinearMap.codRestrict _ (Submodule.inclusion (inf_le_left : variations y ≤ sym0)) fun K => LinearMap.mem_ker.2 (ker K.1 K.2)
      have inj : Function.Injective g := fun K L h => by
        have := congrArg (fun z => z.1.1) h
        exact Subtype.ext this
      exact d4.trans (LinearMap.finrank_le_finrank_of_injective inj)
    have := finrank_sym0; omega
  obtain ⟨⟨M, hMr⟩, hM⟩ := finrank_le_one_iff.1 rk
  have coeff : ∀ K, ∃ r : ℝ, S K = r • M := fun K => by
    let K0 : sym0 := ⟨(1 / 2 : ℝ) • (K + K.transpose) - (K.trace / 3) • 1, by
      constructor
      · simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_one, add_comm]
      · simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_one, smul_eq_mul]; simp; ring⟩
    obtain ⟨r, hr⟩ := hM ⟨S0 K0, LinearMap.mem_range_self _ _⟩
    refine ⟨r, ?_⟩
    have e : S0 K0 = S K := by
      change S ((1 / 2 : ℝ) • (K + K.transpose) - (K.trace / 3) • 1) = S K
      rw [map_sub, map_smul, map_smul, map_add, S1, St, smul_zero, sub_zero, ← two_smul ℝ (S K), smul_smul]; norm_num
    rw [← e]; exact (congrArg Subtype.val hr).symm
  choose N hN using fun c d => coeff (Matrix.single c d 1)
  have singley : ∀ i j (v : B), readings y (Matrix.single i j 1) v = pr (y v) i j := fun i j v => by
    rw [readings_pr]; simp [Matrix.single_apply, ite_and]
  obtain ⟨e, he, T, T6, hT⟩ := six_times (p := fun k => x (a k)) (q := fun k => y (b k)) (fun k => hx.1 _) (fun k => hy.1 _) o (M := M) (N := Matrix.of N) (fun i j c d => by
    have := congrFun (congrFun (hN c d) i) j
    rw [Sdef, trs] at this
    simp only [singley, Matrix.smul_apply, smul_eq_mul] at this
    rw [Matrix.of_apply]
    have e : (if i = j then (1 : ℝ) else 0) * (if c = d then 1 else 0) = if i = j then (if c = d then 1 else 0) else 0 := by split_ifs <;> simp
    rw [e]; linarith) sumP
  obtain ⟨k₀, hk₀⟩ : T.Nonempty := card_pos.1 (by omega)
  have same : ∀ k ∈ T, b k = b k₀ := fun k hk => by
    by_contra hne
    have h1 := hT k hk; have h2 := hT k₀ hk₀
    have r0 : ⟪e, y (b k₀)⟫_ℝ ≠ 0 := fun h => hy.1 (b k₀) (by rw [h2, h, zero_smul])
    refine hy.2 (b k₀) (b k) (Ne.symm hne) (⟪e, y (b k)⟫_ℝ * (⟪e, y (b k₀)⟫_ℝ)⁻¹) ?_
    have : (⟪e, y (b k₀)⟫_ℝ)⁻¹ • y (b k₀) = e := (inv_smul_eq_iff₀ r0).2 h2
    rw [mul_smul, this]; exact h1
  -- a colouring of the side `y` that selects this ray
  obtain ⟨c', h', hb⟩ : ∃ c' ∈ usable (orthGraph y) (fun _ => 1 / 3), b k₀ ∈ c' := by
    have := hν.marginal (b k₀)
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero (this ▸ (by norm_num : (1 / 3 : ℝ) ≠ 0))
    refine ⟨c, uν c (left_ne_zero_of_mul hc), by_contra fun h => hc (by rw [ind_of_not h, mul_zero])⟩
  have r := right c' h'
  have : ∑ k ∈ T, 1 / 3 * ind c' (b k) ≤ ∑ k, 1 / 3 * ind c' (b k) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => mul_nonneg (by norm_num) (ind_nonneg _ _)
  rw [sum_congr rfl fun k hk => by rw [same k hk, ind_of_mem hb, mul_one], sum_const, T6, r] at this
  norm_num at this

end

section
variable {V ι κ : Type} [Fintype V] [Fintype ι] [Fintype κ] {x : V → E} {piece : V → ι} {a b : κ → V}

open Classical in
theorem two_pieces (L : Lists x piece a b) (hx : RealRays x) (hb : BasesInside x piece) (hu : Uncolourable x) (un : ∀ i, PieceUniform x piece i) (card : Fintype.card κ = 9)
    {i j : ι} (ij : i ≠ j) (two : ∀ t, t = i ∨ t = j) (sa : ∀ k, piece (a k) = i) (sb : ∀ k, piece (b k) = j) (h0 : pieceDefect x piece i = 0) (h1 : pieceDefect x piece j ≤ 1) : False := by
  have mean : ∑ k, at' (piece := piece) (fun i (_ : {v // piece v = i}) => (1 / 3 : ℝ)) (a k) * at' (piece := piece) (fun i _ => (1 / 3 : ℝ)) (b k) = 1 := by
    simp only [at', sum_const, card_univ, card]; norm_num
  have fin2 : ∀ (c : Finset {v // piece v = i}) (c' : Finset {v // piece v = j}), ∃ ω : ∀ i, Finset {v // piece v = i}, ω i = c ∧ ω j = c' := fun c c' =>
    ⟨fun t => if h : t = i then h ▸ c else (two t).resolve_left h ▸ c', by simp, by simp [ij.symm]⟩
  have key : ∀ c ∈ usable (orthGraph (part x piece i)) (fun _ => 1 / 3), ∀ c' ∈ usable (orthGraph (part x piece j)) (fun _ => 1 / 3),
      ∑ k, ind c ⟨a k, sa k⟩ * ind c' ⟨b k, sb k⟩ = 1 := fun c hc c' hc' => by
    obtain ⟨ω, rfl, rfl⟩ := fin2 c c'
    have := conflicts_eq_one L hb hu (m := fun i _ => 1 / 3) un mean (ω := ω) fun t => by
      rcases two t with e | e
      · rw [e]; exact hc
      · rw [e]; exact hc'
    rw [← this]
    have s : ∀ {i} (v : V) (h : piece v = i), ind (ω i) ⟨v, h⟩ = sel ω v := fun v h => by subst h; rfl
    exact sum_congr rfl fun k _ => by rw [s, s]
  have rays : ∀ i, RealRays (part x piece i) := fun i => ⟨fun v => hx.1 _, fun v w h => hx.2 _ _ fun e => h (Subtype.ext e)⟩
  exact one_side (x := part x piece i) (y := part x piece j) (a := fun k => ⟨a k, sa k⟩) (b := fun k => ⟨b k, sb k⟩) (rays i) (rays j) (fun k => (L.adj k).2) (un i) (un j) key h0 h1

omit [Fintype ι] [Fintype κ] in
theorem Lists.swap (L : Lists x piece a b) : Lists x piece b a := ⟨fun k => (L.adj k).symm, fun k => (L.ne k).symm, fun v w h1 h2 => (L.all v w h1 h2).imp fun _ => fun h => h.symm.imp And.symm And.symm⟩

end

theorem nineCrossings : NineCrossings := by
  classical
  intro V _ x side hx hb hu un hq
  by_contra hlt
  have L := lists (x := x) (piece := side)
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  -- orientation: `a` on the side 0, `b` on the side 1
  let a : crossings x side → V := fun k => if side (endA k) = 0 then endA k else endB k
  let b : crossings x side → V := fun k => if side (endA k) = 0 then endB k else endA k
  have sa : ∀ k, side (a k) = 0 := fun k => by
    by_cases h : side (endA k) = 0
    · simp only [a, h, ite_true]
    · simp only [a, h, ite_false]
      have := L.ne k; rcases two (side (endA k)) with e | e
      · exact absurd e h
      · rcases two (side (endB k)) with e' | e'
        · exact e'
        · exact absurd (e.trans e'.symm) this
  have sb : ∀ k, side (b k) = 1 := fun k => by
    by_cases h : side (endA k) = 0
    · simp only [b, h, ite_true]
      have := L.ne k; rcases two (side (endB k)) with e' | e'
      · exact absurd (h.trans e'.symm) this
      · exact e'
    · simp only [b, h, ite_false]; exact (two _).resolve_left h
  have L' : Lists x side a b := by
    refine ⟨fun k => ?_, fun k => by rw [sa, sb]; decide, fun v w h1 h2 => ?_⟩
    · by_cases h : side (endA k) = 0
      · simp only [a, b, h, ite_true]; exact L.adj k
      · simp only [a, b, h, ite_false]; exact (L.adj k).symm
    · obtain ⟨k, hk⟩ := L.all v w h1 h2
      refine ⟨k, ?_⟩
      by_cases h : side (endA k) = 0
      · simp only [a, b, h, ite_true]; exact hk
      · simp only [a, b, h, ite_false]; tauto
  have card : Fintype.card (crossings x side) = 9 := by rw [Fintype.card_coe, hq]
  have : pieceDefect x side 0 = 0 ∧ pieceDefect x side 1 ≤ 1 ∨ pieceDefect x side 1 = 0 ∧ pieceDefect x side 0 ≤ 1 := by omega
  rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact two_pieces L' hx hb hu un card (by decide) two sa sb h0 h1
  · exact two_pieces L'.swap hx hb hu un card (by decide) (fun t => (two t).symm) sb sa h0 h1

end SphericalMixtures
