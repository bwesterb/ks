import Mathlib

/-!
# Positivity of the Legendre kernels

`leg l t = ∑ C(l,j)² ((t+1)/2)^(l-j) ((t-1)/2)^j` is the Legendre polynomial `P_l`.  For unit vectors `v i` of
3-space the matrix `leg l ⟪v i, v j⟫` is positive semidefinite.  The proof writes it as a Gram matrix of `2l+1`
complex numbers: the coefficients of `(α + β' X)^k (β + α' X)^(2l-k)`, where `(α, β)` is a spinor of `v`.
-/

open Finset Polynomial
open scoped ComplexConjugate

namespace TenRequired

noncomputable def leg (l : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range (l + 1), (l.choose j : ℝ) ^ 2 * ((t + 1) / 2) ^ (l - j) * ((t - 1) / 2) ^ j

section
variable {S : Type*} [CommRing S]

lemma coeff_lin (u w : S) (N l : ℕ) (h : l ≤ N) :
    ((C u + C w * X) ^ N).coeff l = N.choose l * u ^ (N - l) * w ^ l := by
  rw [add_comm, add_pow, finsetSum_coeff, sum_eq_single l]
  · rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
    rw [show C (w ^ l) * X ^ l * C (u ^ (N - l)) * C ((N.choose l : ℕ) : S) =
      C (w ^ l * u ^ (N - l) * ((N.choose l : ℕ) : S)) * X ^ l by simp only [C_mul]; ring]
    rw [coeff_C_mul_X_pow, ite_eq_left rfl]; ring
  · intro m _ hm
    rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
    rw [show C (w ^ m) * X ^ m * C (u ^ (N - m)) * C ((N.choose m : ℕ) : S) =
      C (w ^ m * u ^ (N - m) * ((N.choose m : ℕ) : S)) * X ^ m by simp only [C_mul]; ring]
    rw [coeff_C_mul_X_pow, ite_eq_right hm.symm]
  · intro h'; exact absurd (mem_range.2 (by omega)) h'

/-- The feature: a coefficient of a product of powers of two linear forms. -/
noncomputable def ft (a b c d : S) (l k : ℕ) : S := ((C a + C c * X) ^ k * (C b + C d * X) ^ (2 * l - k)).coeff l

lemma sum_ft (a b c d p q : S) (l : ℕ) :
    ∑ k ∈ range (2 * l + 1), ((2 * l).choose k : S) * ft a b c d l k * (p ^ k * q ^ (2 * l - k)) =
      (2 * l).choose l * (a * p + b * q) ^ l * (c * p + d * q) ^ l := by
  have h := coeff_lin (a * p + b * q) (c * p + d * q) (2 * l) l (by omega)
  rw [show 2 * l - l = l by omega] at h
  rw [← h, show C (a * p + b * q) + C (c * p + d * q) * X = (C a + C c * X) * C p + (C b + C d * X) * C q by
    simp only [C_add, C_mul]; ring, add_pow, finsetSum_coeff]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
  rw [show (C a + C c * X) ^ k * C (p ^ k) * ((C b + C d * X) ^ (2 * l - k) * C (q ^ (2 * l - k))) *
      C (((2 * l).choose k : ℕ) : S) = C (((2 * l).choose k : ℕ) * p ^ k * q ^ (2 * l - k)) *
        ((C a + C c * X) ^ k * (C b + C d * X) ^ (2 * l - k)) by simp only [C_mul]; ring, coeff_C_mul]
  unfold ft; ring

lemma ft_C (a b c d : S) (l k : ℕ) : ft (C a) (C b) (C c) (C d) l k = C (ft a b c d l k) := by
  unfold ft
  have : ((C (C a) + C (C c) * X) ^ k * (C (C b) + C (C d) * X) ^ (2 * l - k) : S[X][X]) =
      ((C a + C c * X) ^ k * (C b + C d * X) ^ (2 * l - k)).map C := by simp
  rw [this, coeff_map]

lemma gram (a b c d a' b' c' d' : S) (l : ℕ) :
    ∑ k ∈ range (2 * l + 1), ((2 * l).choose k : S) * ft a b c d l k * ft a' b' c' d' l k =
      (2 * l).choose l * ∑ j ∈ range (l + 1), (l.choose j : S) ^ 2 *
        ((a * a' + b * b') * (c * c' + d * d')) ^ (l - j) * ((a * c' + b * d') * (c * a' + d * b')) ^ j := by
  have h := congrArg (fun P => P.coeff l) (sum_ft (C a) (C b) (C c) (C d) (C a' + C c' * X) (C b' + C d' * X) l)
  simp only [finsetSum_coeff] at h
  have e1 : ∀ k, (((2 * l).choose k : S[X]) * ft (C a) (C b) (C c) (C d) l k *
      ((C a' + C c' * X) ^ k * (C b' + C d' * X) ^ (2 * l - k))).coeff l =
        ((2 * l).choose k : S) * ft a b c d l k * ft a' b' c' d' l k := by
    intro k
    rw [ft_C, ← C_eq_natCast, ← C_mul, coeff_C_mul]; rfl
  simp only [e1] at h
  rw [h, mul_assoc, ← C_eq_natCast, coeff_C_mul]
  congr 1
  rw [show C a * (C a' + C c' * X) + C b * (C b' + C d' * X) = C (a * a' + b * b') + C (a * c' + b * d') * X by
      simp only [C_add, C_mul]; ring,
    show C c * (C a' + C c' * X) + C d * (C b' + C d' * X) = C (c * a' + d * b') + C (c * c' + d * d') * X by
      simp only [C_add, C_mul]; ring, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ l := by have := mem_range.1 hj; omega
  rw [coeff_lin _ _ _ _ hj, coeff_lin _ _ _ _ (by omega), show l - (l - j) = j by omega,
    Nat.choose_symm hj, mul_pow, mul_pow]
  ring
end

/-- A spinor of a unit vector. -/
lemma spinor {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : ∃ α β : ℂ, α * conj α = ((1 + z) / 2 : ℝ) ∧
    β * conj β = ((1 - z) / 2 : ℝ) ∧ α * conj β = (x + y * Complex.I) / 2 := by
  by_cases hz : z = -1
  · subst hz
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨0, 1, by simp, by norm_num, by simp [hx, hy]⟩
  · have hz1 : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hz2 : 0 < (1 + z) / 2 := by have := lt_of_le_of_ne hz1 (Ne.symm hz); linarith
    set r := √((1 + z) / 2)
    have r0 : 0 < r := Real.sqrt_pos.2 hz2
    have r2 : r ^ 2 = (1 + z) / 2 := Real.sq_sqrt hz2.le
    have rc : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    have r2c : (r : ℂ) ^ 2 = (1 + z) / 2 := by exact_mod_cast r2
    have hc : (x : ℂ) ^ 2 + y ^ 2 + z ^ 2 = 1 := by exact_mod_cast h
    refine ⟨r, (x - y * Complex.I) / (2 * r), ?_, ?_, ?_⟩
    · rw [Complex.conj_ofReal, ← sq, r2c]; push_cast; ring
    · simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      push_cast
      rw [div_mul_div_comm, div_eq_iff (by simp [rc])]
      have := Complex.I_sq
      linear_combination hc - (y:ℂ) ^ 2 * this - (2 - 2 * (z:ℂ)) * r2c
    · simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      field_simp; ring

/-- **The Legendre kernel is positive semidefinite** (coordinates). -/
theorem leg_psd (l : ℕ) {ι : Type*} (s : Finset ι) (c x y z : ι → ℝ) (h : ∀ i, x i ^ 2 + y i ^ 2 + z i ^ 2 = 1) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * leg l (x i * x j + y i * y j + z i * z j) := by
  choose α β h1 h2 h3 using fun i => spinor (h i)
  let φ : ι → ℕ → ℂ := fun i k => ft (α i) (β i) (-conj (β i)) (conj (α i)) l k
  have hφ : ∀ i k, conj (φ i k) = ft (conj (α i)) (conj (β i)) (-β i) (α i) l k := by
    intro i k
    have : ∀ a b c d : ℂ, conj (ft a b c d l k) = ft (conj a) (conj b) (conj c) (conj d) l k := by
      intro a b c d
      unfold ft
      rw [← coeff_map]; simp
    simp only [φ, this, map_neg, Complex.conj_conj]
  have key : ∀ i j, ((2 * l).choose l : ℂ) * (leg l (x i * x j + y i * y j + z i * z j) : ℝ) =
      ∑ k ∈ range (2 * l + 1), ((2 * l).choose k : ℂ) * φ i k * conj (φ j k) := by
    intro i j
    simp only [hφ]
    rw [gram]
    unfold leg
    push_cast
    congr 1
    refine sum_congr rfl fun m _ => ?_
    have c3 : conj (α j) * β j = (x j - y j * Complex.I) / 2 := by
      have := congrArg conj (h3 j)
      simpa [Complex.conj_ofReal, sub_eq_add_neg, map_ofNat] using this
    have c3' : conj (α i) * β i = (x i - y i * Complex.I) / 2 := by
      have := congrArg conj (h3 i)
      simpa [Complex.conj_ofReal, sub_eq_add_neg, map_ofNat] using this
    have I2 := Complex.I_sq
    have a1 := h1 i; have a2 := h1 j; have b1 := h2 i; have b2 := h2 j
    have d1 := h3 i; have d2 := h3 j
    push_cast at a1 a2 b1 b2
    congr 2
    · congr 1
      linear_combination (-(α j * conj (α j))) * a1 - (1 + (z i:ℂ)) / 2 * a2 - (β j * conj (β j)) * b1
        - (1 - (z i:ℂ)) / 2 * b2 - (conj (α j) * β j) * d1 - ((x i:ℂ) + y i * Complex.I) / 2 * c3
        - (α j * conj (β j)) * c3' - ((x i:ℂ) - y i * Complex.I) / 2 * d2 + (y i:ℂ) * y j / 2 * I2
    · linear_combination (β j * conj (β j)) * a1 + (1 + (z i:ℂ)) / 2 * b2 + (α j * conj (α j)) * b1
        + (1 - (z i:ℂ)) / 2 * a2 - (conj (α j) * β j) * d1 - ((x i:ℂ) + y i * Complex.I) / 2 * c3
        - (α j * conj (β j)) * c3' - ((x i:ℂ) - y i * Complex.I) / 2 * d2 + (y i:ℂ) * y j / 2 * I2
  have pos : (0:ℝ) < (2 * l).choose l := by exact_mod_cast Nat.choose_pos (by omega)
  refine nonneg_of_mul_nonneg_right (a := ((2 * l).choose l : ℝ)) ?_ pos
  have e : (((2 * l).choose l : ℝ) * ∑ i ∈ s, ∑ j ∈ s, c i * c j * leg l (x i * x j + y i * y j + z i * z j) : ℝ) =
      ∑ k ∈ range (2 * l + 1), ((2 * l).choose k : ℝ) * Complex.normSq (∑ i ∈ s, c i * φ i k) := by
    have : ((((2 * l).choose l : ℝ) * ∑ i ∈ s, ∑ j ∈ s, c i * c j * leg l (x i * x j + y i * y j + z i * z j) : ℝ) : ℂ) =
      ((∑ k ∈ range (2 * l + 1), ((2 * l).choose k : ℝ) * Complex.normSq (∑ i ∈ s, c i * φ i k) : ℝ) : ℂ) := by
      push_cast
      simp only [← Complex.mul_conj, map_sum, map_mul, Complex.conj_ofReal]
      rw [mul_sum]
      calc _ = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ range (2 * l + 1),
            ((2 * l).choose k : ℂ) * ((c i * φ i k) * (c j * conj (φ j k))) := by
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun j _ => ?_
            rw [show ((2 * l).choose l : ℂ) * (c i * c j * (leg l (x i * x j + y i * y j + z i * z j) : ℝ)) =
              c i * c j * (((2 * l).choose l : ℂ) * (leg l (x i * x j + y i * y j + z i * z j) : ℝ)) by ring, key, mul_sum]
            exact sum_congr rfl fun k _ => by ring
        _ = _ := by
            rw [show ∀ F : ι → ι → ℕ → ℂ, ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ range (2 * l + 1), F i j k =
              ∑ k ∈ range (2 * l + 1), ∑ i ∈ s, ∑ j ∈ s, F i j k from fun F => by
                rw [sum_comm]
                conv_rhs => rw [sum_comm]
                rw [sum_comm]
                exact sum_congr rfl fun i _ => sum_comm]
            refine sum_congr rfl fun k _ => ?_
            rw [sum_mul_sum, mul_sum]
            exact sum_congr rfl fun i _ => by rw [mul_sum]
    exact_mod_cast this
  rw [e]
  exact sum_nonneg fun k _ => mul_nonneg (by positivity) (Complex.normSq_nonneg _)

end TenRequired
