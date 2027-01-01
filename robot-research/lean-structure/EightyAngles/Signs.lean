import EightyAngles.Average

/-!
# Section 2 of 077c: a sign forced by the larger degrees

READ THIS.  `sign`: `⟨D, F⟩ ≤ -(47/20) δ`.  `cubic`: `6 tr(A³)² ≤ tr(A²)³` for a symmetric matrix of trace zero.  `project`: `⟨D, V_v⟩² ≤ (δ - (3/2)|D v|²) ‖V_v‖²`.
-/

open Matrix
open Classical

namespace EightyAngles

variable {V : Type} [Fintype V] {x : V → Fin 3 → ℝ}

/-- **Cauchy for sums**, from a bound for each term. -/
theorem sum_le_sqrt {ι : Type} (s : Finset ι) {t f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∈ s, t i ≤ √(f i) * √(g i)) : ∑ i ∈ s, t i ≤ √(∑ i ∈ s, f i) * √(∑ i ∈ s, g i) := by
  refine (Finset.sum_le_sum h).trans ?_
  have c := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(f i)) fun i => √(g i)
  rw [Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi), Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi)] at c
  rw [← Real.sqrt_mul (Finset.sum_nonneg hf)]
  exact Real.le_sqrt_of_sq_le c

/-! ### The cubic inequality -/

theorem cubic_numbers {a b c : ℝ} (h : a + b + c = 0) : 6 * (a ^ 3 + b ^ 3 + c ^ 3) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 := by
  obtain rfl : c = -a - b := by linarith
  have : (a ^ 2 + b ^ 2 + (-a - b) ^ 2) ^ 3 - 6 * (a ^ 3 + b ^ 3 + (-a - b) ^ 3) ^ 2 = 2 * ((a - b) * (b - (-a - b)) * ((-a - b) - a)) ^ 2 := by ring
  nlinarith [sq_nonneg ((a - b) * (b - (-a - b)) * ((-a - b) - a))]

theorem cubic {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) (t : A.trace = 0) : 6 * (A * A * A).trace ^ 2 ≤ (A * A).trace ^ 3 := by
  have hA : A.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  let Λ : Matrix (Fin 3) (Fin 3) ℝ := diagonal hA.eigenvalues
  let U : Matrix (Fin 3) (Fin 3) ℝ := hA.eigenvectorUnitary
  have UU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have sp : A = U * Λ * star U := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have tr : ∀ M, (U * M * star U).trace = M.trace := fun M => by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, UU, Matrix.one_mul]
  have mm : ∀ M N, (U * M * star U) * (U * N * star U) = U * (M * N) * star U := fun M N => by
    calc (U * M * star U) * (U * N * star U) = U * M * (star U * U) * N * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [UU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have t1 : A.trace = hA.eigenvalues 0 + hA.eigenvalues 1 + hA.eigenvalues 2 := by
    conv_lhs => rw [sp]
    rw [tr]; simp [Λ, Matrix.trace, Fin.sum_univ_three]
  have t2 : (A * A).trace = hA.eigenvalues 0 ^ 2 + hA.eigenvalues 1 ^ 2 + hA.eigenvalues 2 ^ 2 := by
    conv_lhs => rw [sp]
    rw [mm, tr]; simp [Λ, Matrix.trace, Fin.sum_univ_three, diagonal_mul_diagonal]; ring
  have t3 : (A * A * A).trace = hA.eigenvalues 0 ^ 3 + hA.eigenvalues 1 ^ 3 + hA.eigenvalues 2 ^ 3 := by
    conv_lhs => rw [sp]
    rw [mm, mm, tr]; simp [Λ, Matrix.trace, Fin.sum_univ_three, diagonal_mul_diagonal]; ring
  rw [t2, t3]; exact cubic_numbers (t1.symm.trans t)

/-! ### The matrices of rank one -/

theorem frob_vec (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) : frob A (vecMulVec a b) = a ⬝ᵥ A *ᵥ b := by
  simp [frob, vecMulVec, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, dotProduct, mulVec]; ring

theorem frob_vec_vec (a b c d : Fin 3 → ℝ) : frob (vecMulVec a b) (vecMulVec c d) = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  simp [frob, vecMulVec, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, dotProduct]; ring

theorem frob_vec_one (a b : Fin 3 → ℝ) : frob (vecMulVec a b) 1 = a ⬝ᵥ b := by
  simp [frob, vecMulVec, Matrix.trace, Fin.sum_univ_three, dotProduct]

theorem frob_add_right (A B C : Matrix (Fin 3) (Fin 3) ℝ) : frob C (A + B) = frob C A + frob C B := by
  rw [frob_comm, frob_add_left, frob_comm A, frob_comm B]

theorem dot_cs (a b : Fin 3 → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  have := frob_cs (vecMulVec a b) (vecMulVec b a)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simpa only [dotProduct, sq] using h

/-- `V_v` has trace zero and is zero on `v`, from both sides. -/
theorem Vat_vec (v : V) (a b : Fin 3 → ℝ) : frob (Vat x v) (vecMulVec a b) = ∑ y ∈ nb x v, (x y ⬝ᵥ a) * (x y ⬝ᵥ b) - (deg x v : ℝ) / 2 * (a ⬝ᵥ b - (x v ⬝ᵥ a) * (x v ⬝ᵥ b)) := by
  unfold Vat Sat
  rw [frob_sub_left, frob_sum_left, frob_smul_left, frob_sub_left, frob_comm 1, frob_vec_one]
  simp only [P, frob_vec_vec]

theorem mem_nb {v y : V} : y ∈ nb x v ↔ (perp x).Adj v y := by unfold nb; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

theorem Vat_left (hu : UnitRays x) (v : V) (b : Fin 3 → ℝ) : frob (Vat x v) (vecMulVec (x v) b) = 0 := by
  rw [Vat_vec, hu v, one_mul, sub_self, mul_zero, sub_zero]
  exact Finset.sum_eq_zero fun y hy => by rw [dotProduct_comm, (mem_nb.1 hy).2, zero_mul]

theorem Vat_right (hu : UnitRays x) (v : V) (a : Fin 3 → ℝ) : frob (Vat x v) (vecMulVec a (x v)) = 0 := by
  rw [Vat_vec, hu v, mul_one, dotProduct_comm a, sub_self, mul_zero, sub_zero]
  exact Finset.sum_eq_zero fun y hy => by rw [dotProduct_comm (x y) (x v), (mem_nb.1 hy).2, mul_zero]

theorem Vat_one (hu : UnitRays x) (v : V) : frob (Vat x v) 1 = 0 := by
  unfold Vat Sat
  rw [frob_sub_left, frob_sum_left, Finset.sum_congr rfl fun y _ => (frob_P_one (x y)).trans (hu y), frob_smul_left, frob_sub_left, frob_one_one, frob_P_one, hu v]
  simp [deg]; ring

/-! ### The projection of `D` -/

theorem Dm_symm : (Dm x)ᵀ = Dm x := by
  unfold Dm S
  rw [transpose_sub, transpose_sum, transpose_smul, transpose_one]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by unfold P; rw [transpose_vecMulVec]

/-- **`⟨D, V_v⟩² ≤ (δ - (3/2) vᵀD²v) ‖V_v‖²`.** -/
theorem project (hu : UnitRays x) (hn : Fintype.card V = 30) (v : V) :
    frob (Dm x) (Vat x v) ^ 2 ≤ (delta x - 3 / 2 * ((Dm x *ᵥ x v) ⬝ᵥ (Dm x *ᵥ x v))) * frob (Vat x v) (Vat x v) ∧ 0 ≤ delta x - 3 / 2 * ((Dm x *ᵥ x v) ⬝ᵥ (Dm x *ᵥ x v)) := by
  obtain ⟨u, hu'⟩ : ∃ u, u = Dm x *ᵥ x v := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = x v ⬝ᵥ u := ⟨_, rfl⟩
  let N := Dm x - vecMulVec (x v) u - vecMulVec u (x v) + (s / 2) • (vecMulVec (x v) (x v) + 1)
  have e : frob (Vat x v) N = frob (Vat x v) (Dm x) := by
    simp only [N, frob_add_right, frob_sub_right, frob_smul_right, Vat_left hu, Vat_right hu, Vat_one hu]; ring
  have xx := hu v
  have sy : x v ⬝ᵥ Dm x *ᵥ u = u ⬝ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, Dm_symm, ← hu']
  have one := frob_one_Dm hu hn
  have n2 : frob N N = delta x - 2 * (u ⬝ᵥ u) + s ^ 2 / 2 := by
    have c1 : ∀ a b, frob (vecMulVec a b) (Dm x) = a ⬝ᵥ Dm x *ᵥ b := fun a b => by rw [frob_comm, frob_vec]
    have c2 : ∀ a b, frob 1 (vecMulVec a b) = a ⬝ᵥ b := fun a b => by rw [frob_comm, frob_vec_one]
    have c3 : frob 1 (Dm x) = 0 := by rw [frob_comm]; exact one
    have c4 : u ⬝ᵥ x v = s := by rw [dotProduct_comm]; exact hs.symm
    simp only [N, frob_add_right, frob_sub_right, frob_smul_right, frob_add_left, frob_sub_left, frob_smul_left]
    simp only [frob_vec_vec]
    simp only [frob_vec, frob_vec_one, c1, c2, c3, one, sy, ← hu', xx, ← hs, c4, frob_one_one]
    unfold delta; ring
  have sq : s ^ 2 ≤ u ⬝ᵥ u := by have := dot_cs (x v) u; rw [xx, one_mul, ← hs] at this; exact this
  have cs := frob_cs (Vat x v) N
  have v0 := frob_self_nonneg (Vat x v)
  have nn := frob_self_nonneg N
  rw [e, n2] at cs; rw [n2] at nn
  rw [← hu', frob_comm]
  exact ⟨cs.trans (by nlinarith), by linarith⟩

theorem sum_image (hu : UnitRays x) (hn : Fintype.card V = 30) : ∑ v, (Dm x *ᵥ x v) ⬝ᵥ (Dm x *ᵥ x v) = (Dm x * Dm x * Dm x).trace + 10 * delta x := by
  have e : ∀ v, (Dm x *ᵥ x v) ⬝ᵥ (Dm x *ᵥ x v) = frob (Dm x * Dm x) (P (x v)) := fun v => by
    unfold P; rw [frob_vec, ← mulVec_mulVec, dotProduct_mulVec (x v), ← mulVec_transpose, Dm_symm]
  have S10 : S x = Dm x + (10 : ℝ) • 1 := by unfold Dm; abel
  rw [Finset.sum_congr rfl fun v _ => e v, ← frob_sum_right, show ∑ v, P (x v) = S x from rfl, S10, frob_add_right, frob_smul_right]
  unfold delta frob
  rw [Dm_symm, transpose_one, Matrix.mul_one]

/-- The sum of the `⟨D, V_v⟩` is `(3/2) Σ d_v ⟨D, P_v⟩`. -/
theorem sum_Vat (hu : UnitRays x) (hn : Fintype.card V = 30) : ∑ v, frob (Dm x) (Vat x v) = 3 / 2 * ∑ v, (deg x v : ℝ) * frob (Dm x) (P (x v)) := by
  have e : ∀ v, frob (Dm x) (Vat x v) = ∑ y ∈ nb x v, frob (Dm x) (P (x y)) + 1 / 2 * ((deg x v : ℝ) * frob (Dm x) (P (x v))) := fun v => by
    unfold Vat Sat; rw [frob_sub_right, frob_sum_right, frob_smul_right, frob_sub_right, frob_one_Dm hu hn]; ring
  have sw : ∑ v, ∑ y ∈ nb x v, frob (Dm x) (P (x y)) = ∑ y, (deg x y : ℝ) * frob (Dm x) (P (x y)) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun y => nb x y) fun v y => by simp only [mem_nb, Finset.mem_univ, true_and, and_true]; exact ⟨fun h => h.symm, fun h => h.symm⟩]
    exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_const, nsmul_eq_mul]; rfl
  rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, sw, ← Finset.mul_sum]; ring

theorem sum_P (hu : UnitRays x) (hn : Fintype.card V = 30) : ∑ v, frob (Dm x) (P (x v)) = delta x := by
  have S10 : S x = Dm x + (10 : ℝ) • 1 := by unfold Dm; abel
  rw [← frob_sum_right, show ∑ v, P (x v) = S x from rfl, S10, frob_add_right, frob_smul_right, frob_one_Dm hu hn]; unfold delta; ring

/-- **The claim (4)**: `⟨D, F⟩ ≤ -(47/20) δ`. -/
theorem sign (hu : UnitRays x) (hn : Fintype.card V = 30) (d1 : delta x < 1) (h3 : ∑ v, frob (Vat x v) (Vat x v) ≤ delta x) (h56 : ∀ v, deg x v = 5 ∨ deg x v = 6) :
    ∑ v with deg x v = 6, frob (Dm x) (P (x v)) ≤ -(47 / 20) * delta x := by
  have d0 : 0 ≤ delta x := frob_self_nonneg _
  have pr := project hu hn
  have t := sum_le_sqrt Finset.univ (t := fun v => frob (Dm x) (Vat x v)) (fun v _ => (pr v).2) (fun v _ => frob_self_nonneg (Vat x v)) fun v _ => by
    rw [← Real.sqrt_mul (pr v).2]; exact Real.le_sqrt_of_sq_le (pr v).1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_image hu hn, sum_Vat hu hn] at t
  have w : ∑ v, (deg x v : ℝ) * frob (Dm x) (P (x v)) = 5 * delta x + ∑ v with deg x v = 6, frob (Dm x) (P (x v)) := by
    rw [← sum_P hu hn, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases h56 v with k | k
    · rw [k, if_neg (by norm_num)]; push_cast; ring
    · rw [k, if_pos rfl]; push_cast; ring
  rw [w] at t
  have tr0 : (Dm x).trace = 0 := by
    have := frob_one_Dm hu hn; unfold frob at this; rwa [transpose_one, Matrix.mul_one] at this
  have cu := cubic Dm_symm tr0
  have dd : (Dm x * Dm x).trace = delta x := by unfold delta frob; rw [Dm_symm]
  rw [dd] at cu
  generalize (Dm x * Dm x * Dm x).trace = τ at t cu
  generalize ∑ v with deg x v = 6, frob (Dm x) (P (x v)) = f at t ⊢
  generalize delta x = d at *
  have tb : -(5 / 12) * d ≤ τ := by
    have : 6 * τ ^ 2 ≤ d ^ 2 := cu.trans (by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 d1.le)])
    refine (abs_le.1 (abs_le_of_sq_le_sq (a := τ) (b := 5 / 12 * d) (by nlinarith) (by positivity))).1 |> le_trans (by linarith)
  have l1 : √(∑ _v : V, d - 3 / 2 * (τ + 10 * d)) ≤ √(125 / 8 * d) := Real.sqrt_le_sqrt (by simp [hn]; linarith)
  have l2 := mul_le_mul l1 (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 125 / 8 * d by positivity)] at l2
  have l3 : √(125 / 8 * d * d) ≤ 3.975 * d := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg d]⟩
  linarith [t.trans (l2.trans l3)]

end EightyAngles
