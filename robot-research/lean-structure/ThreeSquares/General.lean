import ThreeSquares.Main
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# General forms

`𝕜` is ℝ or ℂ, `H` an inner product space over `𝕜`.  Unit vectors, and `‖⟪u, v⟫‖ ^ 2` for the
squared cosine.  The plain theorems do not use this file.

* `many_squares`  : any number of right angles `u i ⟂ a i`, any finite dimension
* `dim_squares`   : a base of `d` rays: the sum over pairs is at most `(d-1)(d-2)/2`
* `three_squares_defect`, `three_squares_sharp` : dimension 3, exact, and with `2|xyz|`
* `path_exact`, `path_rule` : the path rule as an equation, any dimension
* `base_fits_abs` : when a base fits, without a choice of signs
* `noRaysK`, `whole_complex` : the certificates exclude rays of complex 3-space as well
-/

open scoped InnerProductSpace

namespace ThreeSquares.General

open TriangleRules

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-! ### Many squares -/

theorem two_le {u a x : H} (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (h : ⟪u, a⟫_𝕜 = 0) :
    ‖⟪u, x⟫_𝕜‖ ^ 2 + ‖⟪a, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hv : Orthonormal 𝕜 ![u, a] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [hu, ha]
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [h, inner_eq_zero_symm.1 h]
  simpa using hv.sum_inner_products_le (x := x) (s := Finset.univ)

/-- Numbers between 0 and `n - κ` with sum `n`. -/
theorem spread {κ n : ℝ} {ι : Type*} [Fintype ι] {l : ι → ℝ} (h0 : ∀ i, 0 ≤ l i)
    (h1 : ∀ i, l i ≤ n - κ) (hs : ∑ i, l i = n) : ∑ i, l i ^ 2 ≤ (n - κ) ^ 2 + κ ^ 2 := by
  classical
  by_cases h : ∃ m, κ ≤ l m
  · obtain ⟨m, hm⟩ := h
    have e := Finset.add_sum_erase Finset.univ l (Finset.mem_univ m)
    have e2 := Finset.add_sum_erase Finset.univ (fun i => l i ^ 2) (Finset.mem_univ m)
    have : ∑ i ∈ Finset.univ.erase m, l i ^ 2 ≤ (n - l m) * (n - l m) := by
      have r : ∑ i ∈ Finset.univ.erase m, l i = n - l m := by linarith
      calc _ ≤ ∑ i ∈ Finset.univ.erase m, l i * (n - l m) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have : l i ≤ n - l m := r ▸ Finset.single_le_sum (fun j _ => h0 j) hi
            nlinarith [h0 i]
        _ = _ := by rw [← Finset.sum_mul, r]
    rw [← e2]
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 (h1 m))]
  · push Not at h
    have : ∑ i, l i ^ 2 ≤ ∑ i, l i * κ :=
      Finset.sum_le_sum fun i _ => by nlinarith [h0 i, h i]
    rw [← Finset.sum_mul, hs] at this
    have n0 : 0 ≤ n := hs ▸ Finset.sum_nonneg fun i _ => h0 i
    rcases le_total (2 * κ) n with hk | hk
    · nlinarith [mul_nonneg (show 0 ≤ n - κ by linarith) (sub_nonneg.2 hk)]
    · have : ∑ i, l i ^ 2 ≤ ∑ i, l i * (n - κ) :=
        Finset.sum_le_sum fun i _ => by nlinarith [h0 i, h1 i]
      rw [← Finset.sum_mul, hs] at this
      nlinarith [mul_nonneg (show 0 ≤ κ by linarith) (sub_nonneg.2 hk)]

/-- **Many squares.**  Unit vectors `u i ⟂ a i`, and the `a i` cover every direction with weight at
least `κ`: `∑ |⟪a i, x⟫|² ≥ κ |x|²` (for `k` bases `κ = k`).  With `n` right angles, the sum of the
squared cosines over all ordered pairs, `i = j` included, is at most `(n - κ)² + κ²`.
So over unordered pairs of different indices it is at most `((n - κ)² + κ² - n) / 2`. -/
theorem many_squares [FiniteDimensional 𝕜 H] {ι : Type*} [Fintype ι] (a u : ι → H) (κ : ℝ)
    (ha : ∀ i, ‖a i‖ = 1) (hu : ∀ i, ‖u i‖ = 1) (h : ∀ i, ⟪u i, a i⟫_𝕜 = 0)
    (hκ : ∀ x : H, κ * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪a i, x⟫_𝕜‖ ^ 2) :
    ∑ i, ∑ j, ‖⟪u i, u j⟫_𝕜‖ ^ 2 ≤ (Fintype.card ι - κ) ^ 2 + κ ^ 2 := by
  -- `S x = ∑ ⟪u i, x⟫ u i`
  let S : H →ₗ[𝕜] H := ∑ i, (innerₛₗ 𝕜 (u i)).smulRight (u i)
  have Sx : ∀ x, S x = ∑ i, ⟪u i, x⟫_𝕜 • u i := by intro x; simp [S]
  have hS : S.IsSymmetric := by
    intro x y
    rw [Sx, Sx, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  have xSx : ∀ x, ⟪x, S x⟫_𝕜 = ((∑ i, ‖⟪u i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    intro x
    rw [Sx, inner_sum]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, ← inner_conj_symm x (u i), RCLike.mul_conj]
  let f := hS.eigenvectorBasis rfl
  let l := hS.eigenvalues rfl
  have hf : ∀ k, S (f k) = (l k : 𝕜) • f k := fun k => hS.apply_eigenvectorBasis rfl k
  have nf : ∀ k, ‖f k‖ = 1 := fun k => f.orthonormal.1 k
  have lk : ∀ k, l k = ∑ i, ‖⟪u i, f k⟫_𝕜‖ ^ 2 := by
    intro k
    have := xSx (f k)
    rw [hf, inner_smul_right, inner_self_eq_norm_sq_to_K, nf] at this
    simp only [RCLike.ofReal_one, one_pow, mul_one] at this
    exact_mod_cast this
  have pars : ∀ i, ∑ k, ‖⟪u i, f k⟫_𝕜‖ ^ 2 = 1 := by
    intro i
    rw [f.sum_sq_norm_inner_left (u i), hu i, one_pow]
  have l0 : ∀ k, 0 ≤ l k := fun k => by rw [lk]; positivity
  have l1 : ∀ k, l k ≤ Fintype.card ι - κ := by
    intro k
    have h1 := hκ (f k)
    have h2 : ∑ i, (‖⟪u i, f k⟫_𝕜‖ ^ 2 + ‖⟪a i, f k⟫_𝕜‖ ^ 2) ≤ ∑ _i : ι, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => by simpa [nf k] using two_le (hu i) (ha i) (h i) (x := f k)
    rw [Finset.sum_add_distrib, ← lk] at h2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, nf k, one_pow] at h1 h2
    linarith
  have ls : ∑ k, l k = Fintype.card ι := by
    simp only [lk]
    rw [Finset.sum_comm]
    simp [pars]
  have sq : ∑ i, ∑ j, ‖⟪u i, u j⟫_𝕜‖ ^ 2 = ∑ k, l k ^ 2 := by
    have : ∀ j, ((∑ i, ‖⟪u i, u j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) = ((∑ k, l k * ‖⟪u j, f k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      intro j
      rw [← xSx, ← f.sum_inner_mul_inner]; push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hS, hf, inner_smul_left, RCLike.conj_ofReal, ← inner_conj_symm (f k) (u j),
        mul_left_comm, RCLike.mul_conj]
    have : ∀ j, ∑ i, ‖⟪u i, u j⟫_𝕜‖ ^ 2 = ∑ k, l k * ‖⟪u j, f k⟫_𝕜‖ ^ 2 :=
      fun j => by exact_mod_cast this j
    rw [Finset.sum_comm]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← lk, sq]
  rw [sq]
  exact spread l0 l1 ls

/-- **Squares round a base of `d` rays**, `d` the dimension, real or complex: unit vectors
`u i ⟂ b i`.  The squared cosines over the pairs `i < j` add up to at most `(d-1)(d-2)/2`. -/
theorem dim_squares {d : ℕ} (b : OrthonormalBasis (Fin d) 𝕜 H) (u : Fin d → H)
    (hu : ∀ i, ‖u i‖ = 1) (h : ∀ i, ⟪u i, b i⟫_𝕜 = 0) :
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), ‖⟪u i, u j⟫_𝕜‖ ^ 2 ≤ ((d : ℝ) - 1) * (d - 2) / 2 := by
  have : FiniteDimensional 𝕜 H := b.toBasis.finiteDimensional_of_finite
  have key := many_squares (𝕜 := 𝕜) b u 1 (fun i => b.orthonormal.1 i) hu h
    (fun x => by rw [b.sum_sq_norm_inner_right x, one_mul])
  rw [Fintype.card_fin] at key
  -- all ordered pairs = twice the pairs `i < j`, and the diagonal
  let F : Fin d → Fin d → ℝ := fun i j => ‖⟪u i, u j⟫_𝕜‖ ^ 2
  have sym : ∀ i j, F i j = F j i := fun i j => by simp only [F]; rw [norm_inner_symm]
  have split : ∑ i, ∑ j, F i j = 2 * (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), F i j) + d := by
    have e : ∀ i j, F i j = (if i < j then F i j else 0) + (if j < i then F i j else 0)
        + (if i = j then 1 else 0) := by
      intro i j
      rcases lt_trichotomy i j with l | l | l
      · simp [l, l.not_gt, l.ne]
      · subst l; simp [F, inner_self_eq_norm_sq_to_K, hu]
      · simp [l, l.not_gt, l.ne']
    have s2 : ∑ i, ∑ j, (if j < i then F i j else 0) = ∑ i, ∑ j, (if i < j then F i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [sym]
    calc _ = ∑ i, ∑ j, ((if i < j then F i j else 0) + (if j < i then F i j else 0)
        + (if i = j then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j
      _ = _ := by
        simp only [Finset.sum_add_distrib, s2, Finset.sum_filter]
        simp; ring
  have := split ▸ key
  simp only [F] at this
  nlinarith

/-- The bound is reached: `d - 1` equal vectors and one orthogonal to them. -/
theorem dim_squares_sharp {d : ℕ} (b : OrthonormalBasis (Fin (d + 2)) 𝕜 H) :
    ∃ u : Fin (d + 2) → H, (∀ i, ‖u i‖ = 1) ∧ (∀ i, ⟪u i, b i⟫_𝕜 = 0) ∧
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), ‖⟪u i, u j⟫_𝕜‖ ^ 2
        = (((d + 2 : ℕ) : ℝ) - 1) * ((d + 2 : ℕ) - 2) / 2 := by
  have on := b.orthonormal
  refine ⟨fun i => if i = 0 then b 1 else b 0, fun i => ?_, fun i => ?_, ?_⟩
  · dsimp only; split_ifs <;> exact on.1 _
  · dsimp only; split_ifs with h
    · subst h; exact on.2 (by simp)
    · exact on.2 (Ne.symm h)
  · have e : ∀ i j : Fin (d + 2), i < j → ‖⟪(if i = 0 then b 1 else b 0 : H),
        (if j = 0 then b 1 else b 0 : H)⟫_𝕜‖ ^ 2 = if i = 0 then (0 : ℝ) else 1 := by
      intro i j hij
      have hj : j ≠ 0 := (Fin.zero_le i).trans_lt hij |>.ne'
      rw [ite_eq_right hj]
      split_ifs
      · rw [on.2 (by simp)]; simp
      · rw [inner_self_eq_norm_sq_to_K, on.1]; simp
    have c : ∀ i : Fin (d + 2), ∑ j ∈ Finset.univ.filter (i < ·), ‖⟪(if i = 0 then b 1 else b 0 : H),
        (if j = 0 then b 1 else b 0 : H)⟫_𝕜‖ ^ 2 = if i = 0 then (0 : ℝ) else ((d + 1 - i.val : ℕ) : ℝ) := by
      intro i
      rw [Finset.sum_congr rfl fun j hj => e i j (Finset.mem_filter.1 hj).2, Finset.sum_const]
      split_ifs
      · simp
      · rw [show Finset.univ.filter (i < ·) = Finset.Ioi i by ext; simp, Fin.card_Ioi]
        simp
    rw [Finset.sum_congr rfl fun i _ => c i, Fin.sum_univ_succ]
    simp only [ite_true, Fin.succ_ne_zero, ite_false, zero_add, Fin.val_succ]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((d + 1 - (i + 1) : ℕ) : ℝ))]
    have g : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), ((m + 1 - (i + 1) : ℕ) : ℝ) = (m + 1) * m / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_add_right] at ih ⊢
        rw [ih]; push_cast; ring
    rw [g]; push_cast; ring

/-! ### Dimension 3: exact forms -/

section three
variable (b : OrthonormalBasis (Fin 3) 𝕜 H) {u v w : H}
include b

theorem parts {u : H} (hu : ‖u‖ = 1) :
    ‖⟪b 0, u⟫_𝕜‖ ^ 2 + ‖⟪b 1, u⟫_𝕜‖ ^ 2 + ‖⟪b 2, u⟫_𝕜‖ ^ 2 = 1 := by
  have := b.sum_sq_norm_inner_right u
  rw [hu, one_pow, Fin.sum_univ_three] at this; exact this

theorem expand3 (u v : H) : ⟪u, v⟫_𝕜 = ⟪u, b 0⟫_𝕜 * ⟪b 0, v⟫_𝕜 + ⟪u, b 1⟫_𝕜 * ⟪b 1, v⟫_𝕜
    + ⟪u, b 2⟫_𝕜 * ⟪b 2, v⟫_𝕜 := by
  rw [← b.sum_inner_mul_inner, Fin.sum_univ_three]

theorem three_abs (hu : ⟪b 0, u⟫_𝕜 = 0) (hv : ⟪b 1, v⟫_𝕜 = 0) (hw : ⟪b 2, w⟫_𝕜 = 0) :
    ‖⟪u, v⟫_𝕜‖ = ‖⟪b 2, u⟫_𝕜‖ * ‖⟪b 2, v⟫_𝕜‖ ∧ ‖⟪u, w⟫_𝕜‖ = ‖⟪b 1, u⟫_𝕜‖ * ‖⟪b 1, w⟫_𝕜‖ ∧
    ‖⟪v, w⟫_𝕜‖ = ‖⟪b 0, v⟫_𝕜‖ * ‖⟪b 0, w⟫_𝕜‖ := by
  rw [expand3 b u v, expand3 b u w, expand3 b v w, hv, hw, inner_eq_zero_symm.1 hu,
    inner_eq_zero_symm.1 hv]
  simp [norm_inner_symm]

/-- **Three squares, exact**: what is missing from 1 is the sum of two products. -/
theorem three_squares_defect (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1)
    (hu : ⟪b 0, u⟫_𝕜 = 0) (hv : ⟪b 1, v⟫_𝕜 = 0) (hw : ⟪b 2, w⟫_𝕜 = 0) :
    ‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪u, w⟫_𝕜‖ ^ 2 + ‖⟪v, w⟫_𝕜‖ ^ 2
      + (‖⟪b 0, v⟫_𝕜‖ * ‖⟪b 2, u⟫_𝕜‖ * ‖⟪b 1, w⟫_𝕜‖) ^ 2
      + (‖⟪b 1, u⟫_𝕜‖ * ‖⟪b 2, v⟫_𝕜‖ * ‖⟪b 0, w⟫_𝕜‖) ^ 2 = 1 := by
  obtain ⟨h1, h2, h3⟩ := three_abs b hu hv hw
  have U := parts b nu; have V := parts b nv; have W := parts b nw
  rw [hu, norm_zero] at U; rw [hv, norm_zero] at V; rw [hw, norm_zero] at W
  rw [h1, h2, h3]
  linear_combination -fits_square (p := ‖⟪b 1, u⟫_𝕜‖) (q := ‖⟪b 2, u⟫_𝕜‖) (r := ‖⟪b 0, v⟫_𝕜‖)
    (s := ‖⟪b 2, v⟫_𝕜‖) (t := ‖⟪b 0, w⟫_𝕜‖) (u := ‖⟪b 1, w⟫_𝕜‖) (by linarith) (by linarith)
    (by linarith)

/-- **Three squares, sharper**: `x² + y² + z² + 2|xyz| ≤ 1`, also in complex space. -/
theorem three_squares_sharp (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1)
    (hu : ⟪b 0, u⟫_𝕜 = 0) (hv : ⟪b 1, v⟫_𝕜 = 0) (hw : ⟪b 2, w⟫_𝕜 = 0) :
    ‖⟪u, v⟫_𝕜‖ ^ 2 + ‖⟪u, w⟫_𝕜‖ ^ 2 + ‖⟪v, w⟫_𝕜‖ ^ 2
      + 2 * (‖⟪u, v⟫_𝕜‖ * ‖⟪u, w⟫_𝕜‖ * ‖⟪v, w⟫_𝕜‖) ≤ 1 := by
  have := three_squares_defect b nu nv nw hu hv hw
  obtain ⟨h1, h2, h3⟩ := three_abs b hu hv hw
  have := sq_nonneg (‖⟪b 0, v⟫_𝕜‖ * ‖⟪b 2, u⟫_𝕜‖ * ‖⟪b 1, w⟫_𝕜‖
    - ‖⟪b 1, u⟫_𝕜‖ * ‖⟪b 2, v⟫_𝕜‖ * ‖⟪b 0, w⟫_𝕜‖)
  have e : ‖⟪u, v⟫_𝕜‖ * ‖⟪u, w⟫_𝕜‖ * ‖⟪v, w⟫_𝕜‖ = (‖⟪b 0, v⟫_𝕜‖ * ‖⟪b 2, u⟫_𝕜‖ * ‖⟪b 1, w⟫_𝕜‖)
    * (‖⟪b 1, u⟫_𝕜‖ * ‖⟪b 2, v⟫_𝕜‖ * ‖⟪b 0, w⟫_𝕜‖) := by rw [h1, h2, h3]; ring
  rw [e]; linarith

end three

/-! ### The path rule, any dimension -/

section path
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι 𝕜 H) (k : ι) {p q : H}

/-- **Path rule, exact.**  Every ray of a base but `b k` is orthogonal to `p` or to `q`.  In
dimension 3, with base `a, b, c` and `k` the place of `c`: `p ⟂ a`, `q ⟂ b` gives
`cos²(p,q) = (1 - cos²(p,b)) (1 - cos²(a,q))`. -/
theorem path_exact (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h : ∀ j, j ≠ k → ⟪b j, p⟫_𝕜 = 0 ∨ ⟪b j, q⟫_𝕜 = 0) :
    ‖⟪p, q⟫_𝕜‖ ^ 2 = (1 - ∑ j ∈ Finset.univ.erase k, ‖⟪b j, p⟫_𝕜‖ ^ 2)
      * (1 - ∑ j ∈ Finset.univ.erase k, ‖⟪b j, q⟫_𝕜‖ ^ 2) := by
  have one : ∀ {x : H}, ‖x‖ = 1 →
      1 - ∑ j ∈ Finset.univ.erase k, ‖⟪b j, x⟫_𝕜‖ ^ 2 = ‖⟪b k, x⟫_𝕜‖ ^ 2 := by
    intro x hx
    have h1 := b.sum_sq_norm_inner_right x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hx] at h1
    linarith
  rw [one hp, one hq, ← b.sum_inner_mul_inner, Finset.sum_eq_single k, norm_mul, mul_pow,
    norm_inner_symm p]
  · intro j _ hj
    rcases h j hj with e | e
    · rw [inner_eq_zero_symm.1 e, zero_mul]
    · rw [e, mul_zero]
  · simp

/-- **Path rule, any dimension.** -/
theorem path_rule (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h : ∀ j, j ≠ k → ⟪b j, p⟫_𝕜 = 0 ∨ ⟪b j, q⟫_𝕜 = 0) :
    1 ≤ ‖⟪p, q⟫_𝕜‖ ^ 2 + ∑ j ∈ Finset.univ.erase k, ‖⟪b j, p⟫_𝕜‖ ^ 2
      + ∑ j ∈ Finset.univ.erase k, ‖⟪b j, q⟫_𝕜‖ ^ 2 := by
  rw [path_exact b k hp hq h]
  have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase k, ‖⟪b j, p⟫_𝕜‖ ^ 2 := by positivity
  have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase k, ‖⟪b j, q⟫_𝕜‖ ^ 2 := by positivity
  nlinarith [mul_nonneg h1 h2]

end path

/-! ### A base fits, without signs -/

/-- **A base fits**, for all real unit vectors: `x² + y² + z² + 2|xyz| ≤ 1`. -/
theorem base_fits_abs (w₁ w₂ w₃ : E) (n1 : ‖w₁‖ = 1) (n2 : ‖w₂‖ = 1) (n3 : ‖w₃‖ = 1) :
    Fits w₁ w₂ w₃ ↔ ⟪w₁, w₂⟫_ℝ ^ 2 + ⟪w₁, w₃⟫_ℝ ^ 2 + ⟪w₂, w₃⟫_ℝ ^ 2
      + 2 * |⟪w₁, w₂⟫_ℝ * ⟪w₁, w₃⟫_ℝ * ⟪w₂, w₃⟫_ℝ| ≤ 1 := by
  rw [baseFits w₁ w₂ w₃ n1 n2 n3]
  have g := gram w₁ w₂ w₃ n1 n2 n3
  constructor
  · intro h
    rcases abs_cases (⟪w₁, w₂⟫_ℝ * ⟪w₁, w₃⟫_ℝ * ⟪w₂, w₃⟫_ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  · intro h
    linarith [le_abs_self (⟪w₁, w₂⟫_ℝ * ⟪w₁, w₃⟫_ℝ * ⟪w₂, w₃⟫_ℝ)]

/-! ### Certificates in complex space -/

variable (𝕜) in
/-- The graph has no rays in `𝕜³`: no nonzero vectors with joined vertices orthogonal, also with
several vertices on one line. -/
def NoRaysK (s : String) : Prop :=
  ¬∃ x : Fin (g6Order s) → EuclideanSpace 𝕜 (Fin 3),
    (∀ v, x v ≠ 0) ∧ ∀ v w, (g6Graph s).Adj v w → ⟪x v, x w⟫_𝕜 = 0

theorem orthonormal3 {a b c : H} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (nc : ‖c‖ = 1)
    (ab : ⟪a, b⟫_𝕜 = 0) (ac : ⟪a, c⟫_𝕜 = 0) (bc : ⟪b, c⟫_𝕜 = 0) : Orthonormal 𝕜 ![a, b, c] := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> simp [na, nb, nc]
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [ab, ac, bc, inner_eq_zero_symm.1 ab, inner_eq_zero_symm.1 ac, inner_eq_zero_symm.1 bc]

section space
variable (d3 : Module.finrank 𝕜 H = 3)
include d3

theorem basis3 {a b c : H} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (nc : ‖c‖ = 1)
    (ab : ⟪a, b⟫_𝕜 = 0) (ac : ⟪a, c⟫_𝕜 = 0) (bc : ⟪b, c⟫_𝕜 = 0) :
    ∃ f : OrthonormalBasis (Fin 3) 𝕜 H, f 0 = a ∧ f 1 = b ∧ f 2 = c := by
  have : FiniteDimensional 𝕜 H := Module.finite_of_finrank_eq_succ d3
  have o := orthonormal3 na nb nc ab ac bc
  obtain ⟨f, hf⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (ι := Fin 3)
    (v := ![a, b, c]) (s := Set.univ) (by simpa using d3) (o.comp _ Subtype.val_injective)
  exact ⟨f, hf 0 trivial, hf 1 trivial, hf 2 trivial⟩

theorem basis2 {a b : H} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (ab : ⟪a, b⟫_𝕜 = 0) :
    ∃ f : OrthonormalBasis (Fin 3) 𝕜 H, f 0 = a ∧ f 1 = b := by
  have : FiniteDimensional 𝕜 H := Module.finite_of_finrank_eq_succ d3
  have o : Orthonormal 𝕜 (({0, 1} : Set (Fin 3)).domRestrict ![a, b, 0]) := by
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_⟩
    · change ‖![a, b, 0] i‖ = 1
      rcases hi with rfl | rfl <;> simp [na, nb]
    · change ⟪![a, b, 0] i, ![a, b, 0] j⟫_𝕜 = 0
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first
        | exact absurd rfl hij
        | simp [ab, inner_eq_zero_symm.1 ab]
  obtain ⟨f, hf⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (ι := Fin 3)
    (by simpa using d3) o
  exact ⟨f, hf 0 (by simp), hf 1 (by simp)⟩

end space

/-- **Certificates hold for real and complex rays.** -/
theorem noRaysK {s : String} (hs : Certified s) : NoRaysK 𝕜 s := by
  rintro ⟨x, x0, hx⟩
  obtain ⟨n, len, bits, rows, h⟩ := hs
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  subst h1 h2 h3
  have d3 : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin 3)) = 3 := by simp
  -- unit vectors; 0 beyond the last vertex
  let X : ℕ → EuclideanSpace 𝕜 (Fin 3) := fun i =>
    if hi : i < g6Order s then ((‖x ⟨i, hi⟩‖⁻¹ : ℝ) : 𝕜) • x ⟨i, hi⟩ else 0
  have X1 : ∀ i, i < g6Order s → ‖X i‖ = 1 := by
    intro i hi
    have : ‖x ⟨i, hi⟩‖ ≠ 0 := norm_ne_zero_iff.2 (x0 _)
    simp [X, hi, norm_smul, this]
  have Xle : ∀ i, ‖X i‖ ≤ 1 := by
    intro i
    by_cases hi : i < g6Order s
    · exact (X1 i hi).le
    · simp [X, hi]
  have XE : ∀ i j, i < g6Order s → j < g6Order s → ed (g6Len s) (g6Bits s) i j = true →
      ⟪X i, X j⟫_𝕜 = 0 := by
    intro i j hi hj e
    simp only [ed, Bool.and_eq_true] at e
    have hij : i ≠ j := ne_iff.1 e.1
    rw [pl_eq i j hij] at e
    have h0 : ⟪x ⟨i, hi⟩, x ⟨j, hj⟩⟫_𝕜 = 0 :=
      hx ⟨i, hi⟩ ⟨j, hj⟩ ⟨fun h => hij (congrArg Fin.val h), e.2⟩
    simp only [X, hi, hj, dite_true, inner_smul_left, inner_smul_right, h0, mul_zero]
  have G : Good (g6Order s) (g6Len s) (g6Bits s) (fun i j => ‖⟪X i, X j⟫_𝕜‖ ^ 2) := by
    refine ⟨fun i j => ?_, fun i j => by positivity, fun i j => ?_, ?_, ?_, ?_, ?_⟩
    · rw [norm_inner_symm]
    · have h1 := norm_inner_le_norm (𝕜 := 𝕜) (X i) (X j)
      have h2 : ‖X i‖ * ‖X j‖ ≤ 1 := by nlinarith [Xle i, Xle j, norm_nonneg (X i), norm_nonneg (X j)]
      exact pow_le_one₀ (norm_nonneg _) (h1.trans h2)
    · intro i j hij e
      by_cases hj : j < g6Order s
      · have : ⟪X i, X j⟫_𝕜 = 0 := by
          refine XE i j (by omega) hj ?_
          simp only [ed, Bool.and_eq_true]
          refine ⟨ne_iff.2 hij.ne, ?_⟩
          rw [pl_eq i j hij.ne, min_eq_left hij.le, max_eq_right hij.le]; exact e
        simp [this]
      · have : X j = 0 := by simp [X, hj]
        simp [this]
    · intro v a b d hv ha hb hd e1 e2 e3
      obtain ⟨f, f0, f1, f2⟩ := basis3 d3 (X1 a ha) (X1 b hb) (X1 d hd) (XE a b ha hb e1)
        (XE a d ha hd e2) (XE b d hb hd e3)
      have := parts f (X1 v hv)
      rw [f0, f1, f2] at this
      rw [norm_inner_symm (X v), norm_inner_symm (X v), norm_inner_symm (X v)]; exact this
    · intro a b d u v w ha hb hd hu hv hw e1 e2 e3 e4 e5 e6
      obtain ⟨f, f0, f1, f2⟩ := basis3 d3 (X1 a ha) (X1 b hb) (X1 d hd) (XE a b ha hb e1)
        (XE a d ha hd e2) (XE b d hb hd e3)
      have := three_squares_sharp f (X1 u hu) (X1 v hv) (X1 w hw)
        (by rw [f0]; exact inner_eq_zero_symm.1 (XE u a hu ha e4))
        (by rw [f1]; exact inner_eq_zero_symm.1 (XE v b hv hb e5))
        (by rw [f2]; exact inner_eq_zero_symm.1 (XE w d hw hd e6))
      have h0 : 0 ≤ ‖⟪X u, X v⟫_𝕜‖ * ‖⟪X u, X w⟫_𝕜‖ * ‖⟪X v, X w⟫_𝕜‖ := by positivity
      linarith
    · intro p a b q hp ha hb hq e1 e2 e3
      obtain ⟨f, f0, f1⟩ := basis2 d3 (X1 a ha) (X1 b hb) (XE a b ha hb e2)
      have pa : ⟪f 0, X p⟫_𝕜 = 0 := by rw [f0]; exact inner_eq_zero_symm.1 (XE p a hp ha e1)
      have bq : ⟪f 1, X q⟫_𝕜 = 0 := by rw [f1]; exact XE b q hb hq e3
      have := path_rule f 2 (X1 p hp) (X1 q hq) (fun j hj => by
        fin_cases j
        · exact Or.inl pa
        · exact Or.inr bq
        · exact absurd rfl hj)
      rw [show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide] at this
      simp only [Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide), pa, bq] at this
      rw [f0, f1] at this
      rw [norm_inner_symm (X p) (X b)]
      simp only [norm_zero] at this; linarith
  rw [valid_sound G rows] at h4
  exact Bool.noConfusion h4

/-- None of the 15 graphs has rays in complex 3-space. -/
theorem eleven_complex : ∀ s ∈ elevenGraphs, NoRaysK ℂ s :=
  fun s h => noRaysK (elevenGraphs_certified s h)

/-- None of the 1622 graphs has rays in complex 3-space. -/
theorem whole_complex : ∀ s ∈ wholeGraphs, NoRaysK ℂ s := fun s h => noRaysK (whole_certified s h)

end ThreeSquares.General
