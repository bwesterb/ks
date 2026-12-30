import OverlapIslands.Poly
import TriangleRules.Statement

/-!
# Legendre polynomials are positive definite on the sphere

`legendre_psd`: `∑ cₐ c_b P(⟪yₐ, y_b⟫) ≥ 0` for unit vectors `yₐ` of Euclidean 3-space and
`P(t) = ∑_{i ≤ m} qᵢ t²ⁱ` with the recursion of the Legendre polynomial of degree `2m`.

Proof (no spherical harmonics): the polynomial `Z_y(x) = ∑ qᵢ (x·y)²ⁱ |x|²⁽ᵐ⁻ⁱ⁾` is harmonic, so for the
form `⟨p, q⟩ = p(∂) q` at 0 (`fis`), which is positive, `⟨Z_y, Z_z⟩ = q_m (2m)! P(y·z)`.
-/

open MvPolynomial

namespace OverlapIslands

abbrev R3 := MvPolynomial (Fin 3) ℝ

/-- `α! = α₀! α₁! α₂!`. -/
def fac (α : Fin 3 →₀ ℕ) : ℝ := ∏ i, ((α i).factorial : ℝ)

/-- `⟨p, q⟩ = ∑ α! p_α q_α`. -/
noncomputable def fis : R3 →ₗ[ℝ] R3 →ₗ[ℝ] ℝ :=
  (basisMonomials (Fin 3) ℝ).constr ℝ fun α => fac α • lcoeff ℝ α

lemma fis_mon (α : Fin 3 →₀ ℕ) (q : R3) : fis (monomial α 1) q = fac α * q.coeff α := by
  have : fis (monomial α 1) = fac α • lcoeff ℝ α := (basisMonomials (Fin 3) ℝ).constr_basis ℝ _ α
  rw [this]; rfl

lemma fis_X (i : Fin 3) (p q : R3) : fis (X i * p) q = fis p (pderiv i q) := by
  have : (fis.flip q) ∘ₗ LinearMap.mulLeft ℝ (X i) = fis.flip (pderiv i q) := by
    refine (basisMonomials (Fin 3) ℝ).ext fun α => ?_
    simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.flip_apply]
    have e : (X i * monomial α 1 : R3) = monomial (α + Finsupp.single i 1) 1 := by
      rw [X, monomial_mul_monomial, add_comm, one_mul]
    rw [e, fis_mon, fis_mon, coeff_pderiv]
    have f : fac (α + Finsupp.single i 1) = (α i + 1) * fac α := by
      unfold fac
      fin_cases i <;> simp [Fin.prod_univ_three, Nat.factorial_succ] <;> ring
    rw [f]; ring
  exact LinearMap.congr_fun this p

lemma fis_self (p : R3) : 0 ≤ fis p p := by
  have h : ∀ q, fis p q = ∑ α ∈ p.support, p.coeff α * (fac α * q.coeff α) := fun q => by
    calc fis p q = fis (∑ α ∈ p.support, monomial α (p.coeff α)) q := by rw [support_sum_monomial_coeff]
      _ = _ := by
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← fis_mon, show monomial α (p.coeff α) = p.coeff α • (monomial α (1:ℝ) : R3) by
          rw [smul_monomial, smul_eq_mul, mul_one], map_smul]; rfl
  rw [h]
  refine Finset.sum_nonneg fun α _ => ?_
  have : 0 ≤ fac α := Finset.prod_nonneg fun i _ => by positivity
  nlinarith [mul_nonneg this (mul_self_nonneg (p.coeff α))]

/-- `y·x`. -/
noncomputable def lin (y : Fin 3 → ℝ) : R3 := ∑ i, C (y i) * X i
/-- `|x|²`. -/
noncomputable def nrm : R3 := ∑ i, X i ^ 2
/-- `y·∂`. -/
noncomputable def dy (y : Fin 3 → ℝ) (q : R3) : R3 := ∑ i, C (y i) * pderiv i q
/-- The Laplace operator. -/
noncomputable def lap (q : R3) : R3 := ∑ i, pderiv i (pderiv i q)

lemma fis_C (c : ℝ) (p q : R3) : fis (C c * p) q = fis p (C c * q) := by
  rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul]; rfl

lemma fis_lin (y : Fin 3 → ℝ) (p q : R3) : fis (lin y * p) q = fis p (dy y q) := by
  unfold lin dy
  rw [Finset.sum_mul, map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, fis_C, fis_X, pderiv_C_mul]

lemma fis_nrm (p q : R3) : fis (nrm * p) q = fis p (lap q) := by
  unfold nrm lap
  rw [Finset.sum_mul, map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [pow_two, mul_assoc, fis_X, fis_X]

lemma hom_dy {y : Fin 3 → ℝ} {q : R3} {n : ℕ} (h : q.IsHomogeneous (n + 1)) : (dy y q).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have := (isHomogeneous_C (Fin 3) (y i)).mul (h.pderiv (i := i))
  simpa using this

/-- `⟨(y·x)ⁿ, q⟩ = n! q(y)`. -/
lemma fis_pow (y : Fin 3 → ℝ) (n : ℕ) (q : R3) (h : q.IsHomogeneous n) :
    fis (lin y ^ n) q = n.factorial * eval y q := by
  induction n generalizing q with
  | zero =>
    have e : q = C (q.coeff 0) := (totalDegree_eq_zero_iff_eq_C).1 (Nat.le_zero.1 h.totalDegree_le)
    have := fis_mon 0 q
    rw [show (monomial 0 (1:ℝ) : R3) = 1 from rfl] at this
    rw [pow_zero, this, e]; simp [fac]
  | succ n ih =>
    rw [pow_succ', fis_lin, ih _ (hom_dy h)]
    have e := congrArg (eval y) h.sum_X_mul_pderiv
    have : eval y (dy y q) = (n + 1) * eval y q := by
      unfold dy; simp only [map_sum, map_mul, eval_C, eval_X, nsmul_eq_mul, map_natCast] at e ⊢
      rw [e]; push_cast; ring
    rw [this, Nat.factorial_succ]; push_cast; ring

lemma lap_mon {y : Fin 3 → ℝ} (hy : ∑ i, y i ^ 2 = 1) (a k : ℕ) :
    lap (lin y ^ a * nrm ^ k) = C ((a:ℝ) * (a - 1)) * (lin y ^ (a - 2) * nrm ^ k) +
      C (2 * (k:ℝ) * (2 * k + 1 + 2 * a)) * (lin y ^ a * nrm ^ (k - 1)) := by
  have dl : ∀ i, pderiv i (lin y) = C (y i) := by
    intro i; unfold lin
    fin_cases i <;> simp [Fin.sum_univ_three, pderiv_X]
  have dn : ∀ i, pderiv i nrm = 2 * X i := by
    intro i; unfold nrm
    fin_cases i <;> simp [Fin.sum_univ_three, pderiv_X]
  have hy' : (∑ i, C (y i) ^ 2 : R3) = 1 := by rw [← C_1, ← hy]; simp
  have hl : (∑ i, C (y i) * X i : R3) = lin y := rfl
  have hn : (∑ i, X i ^ 2 : R3) = nrm := rfl
  rw [Fin.sum_univ_three] at hy' hl hn
  have d1 : ∀ i, pderiv i (lin y ^ a * nrm ^ k) =
      (a : R3) * lin y ^ (a - 1) * C (y i) * nrm ^ k + lin y ^ a * ((k : R3) * nrm ^ (k - 1) * (2 * X i)) := fun i => by
    rw [pderiv_mul, pderiv_pow, pderiv_pow, dl, dn]
  have dc : ∀ (i : Fin 3) (n : ℕ), pderiv i (n : R3) = 0 := fun i n => Derivation.map_natCast _ _
  have d2 : ∀ (i : Fin 3), pderiv i (2 : R3) = 0 := fun i => by simpa using dc i 2
  have e1 : (C ((a:ℝ) * (a - 1)) : R3) = (a : R3) * (a - 1) := by simp
  have e2 : (C (2 * (k:ℝ) * (2 * k + 1 + 2 * a)) : R3) = 2 * (k : R3) * (2 * k + 1 + 2 * a) := by
    simp only [map_mul, map_add, map_natCast, map_ofNat, C_1]
  rw [e1, e2]
  unfold lap
  simp only [d1, Fin.sum_univ_three, map_add, pderiv_mul, pderiv_pow, dl, dn, pderiv_C, pderiv_X_self, dc, d2]
  have f1 : ∀ n : ℕ, n + 1 + 1 - 2 = n := fun n => rfl
  have f2 : ∀ n : ℕ, n + 1 + 1 - 1 = n + 1 := fun n => rfl
  rcases a with _ | _ | a <;> rcases k with _ | _ | k <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_add, zero_mul, mul_zero, add_zero, zero_add, Nat.add_sub_cancel, pow_zero,
      f1, f2, Nat.sub_self, Nat.zero_sub, mul_one, one_mul, sub_self, pow_one] <;>
    first
    | ring1
    | linear_combination 4 * hl
    | linear_combination (4 * (k + 2 : R3) * (k + 1) * nrm ^ k) * hn
    | linear_combination (4 * (k + 2 : R3) * (k + 1) * nrm ^ k * lin y) * hn + (4 * (k + 2 : R3) * nrm ^ (k + 1)) * hl
    | linear_combination ((a + 2 : R3) * (a + 1) * lin y ^ a) * hy'
    | linear_combination ((a + 2 : R3) * (a + 1) * lin y ^ a * nrm) * hy' + (4 * (a + 2 : R3) * lin y ^ (a + 1)) * hl
    | linear_combination ((a + 2 : R3) * (a + 1) * lin y ^ a * nrm ^ (k + 2)) * hy' +
        (4 * (a + 2 : R3) * (k + 2) * lin y ^ (a + 1) * nrm ^ (k + 1)) * hl +
        (4 * (k + 2 : R3) * (k + 1) * nrm ^ k * lin y ^ (a + 2)) * hn

/-- The recursion of the coefficients of the Legendre polynomial of degree `2m` (constant factor free). -/
def Rec (m : ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ i < m, q (i + 1) * ((2 * i + 2) * (2 * i + 1)) + q i * (2 * (m - i) * (2 * m + 2 * i + 1)) = 0

/-- The zonal polynomial `∑ qᵢ (x·y)²ⁱ |x|²⁽ᵐ⁻ⁱ⁾`. -/
noncomputable def zon (m : ℕ) (q : ℕ → ℝ) (y : Fin 3 → ℝ) : R3 :=
  ∑ i ∈ Finset.range (m + 1), C (q i) * (lin y ^ (2 * i) * nrm ^ (m - i))

lemma lap_add (p q : R3) : lap (p + q) = lap p + lap q := by
  unfold lap; simp only [map_add, Finset.sum_add_distrib]

lemma lap_C (c : ℝ) (p : R3) : lap (C c * p) = C c * lap p := by
  unfold lap; simp only [pderiv_C_mul, Finset.mul_sum]

lemma lap_sum {ι : Type*} (s : Finset ι) (f : ι → R3) : lap (∑ i ∈ s, f i) = ∑ i ∈ s, lap (f i) := by
  unfold lap; simp only [map_sum]; exact Finset.sum_comm

lemma lap_zon {m : ℕ} {q : ℕ → ℝ} (hq : Rec m q) {y : Fin 3 → ℝ} (hy : ∑ i, y i ^ 2 = 1) : lap (zon m q y) = 0 := by
  unfold zon
  rw [lap_sum]
  simp only [lap_C, lap_mon hy, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ', Finset.sum_range_succ (n := m)]
  simp only [Nat.cast_zero, zero_mul, C_0, mul_zero, add_zero, Nat.sub_self]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have h := congrArg (C (σ := Fin 3)) (hq i hi)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show i + k + 1 - (i + 1) = k by omega, show i + k + 1 - i = k + 1 by omega, show 2 * (i + 1) - 2 = 2 * i by omega,
    Nat.add_sub_cancel]
  simp only [map_add, map_mul, map_sub, map_natCast, C_0, map_ofNat, C_1] at h ⊢
  push_cast at h ⊢
  linear_combination (lin y ^ (2 * i) * nrm ^ k) * h

lemma hom_lin (y : Fin 3 → ℝ) : (lin y).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C (Fin 3) (y i)).mul (isHomogeneous_X ℝ i)

lemma hom_nrm : nrm.IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℝ i).pow 2

lemma hom_zon (m : ℕ) (q : ℕ → ℝ) (y : Fin 3 → ℝ) : (zon m q y).IsHomogeneous (2 * m) := by
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have := (isHomogeneous_C (Fin 3) (q i)).mul (((hom_lin y).pow (2 * i)).mul (hom_nrm.pow (m - i)))
  rwa [show 0 + (1 * (2 * i) + 2 * (m - i)) = 2 * m by omega] at this

lemma eval_zon (m : ℕ) (q : ℕ → ℝ) {y z : Fin 3 → ℝ} (hz : ∑ i, z i ^ 2 = 1) :
    eval z (zon m q y) = ∑ i ∈ Finset.range (m + 1), q i * (∑ j, y j * z j) ^ (2 * i) := by
  have h1 : eval z (lin y) = ∑ j, y j * z j := by simp [lin]
  have h2 : eval z nrm = 1 := by rw [← hz]; simp [nrm]
  simp [zon, h1, h2]

/-- The form on two zonal polynomials. -/
lemma fis_zon {m : ℕ} {q : ℕ → ℝ} (hq : Rec m q) {y z : Fin 3 → ℝ} (hy : ∑ i, y i ^ 2 = 1) (hz : ∑ i, z i ^ 2 = 1) :
    fis (zon m q y) (zon m q z) =
      q m * (2 * m).factorial * ∑ i ∈ Finset.range (m + 1), q i * (∑ j, y j * z j) ^ (2 * i) := by
  have e : zon m q y = C (q m) * lin y ^ (2 * m) +
      nrm * ∑ i ∈ Finset.range m, C (q i) * (lin y ^ (2 * i) * nrm ^ (m - i - 1)) := by
    unfold zon
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [show i + k + 1 - i = k + 1 by omega, Nat.add_sub_cancel]; ring
  conv_lhs => rw [e]
  rw [map_add, LinearMap.add_apply, fis_nrm, lap_zon hq hz, map_zero, add_zero, ← smul_eq_C_mul, map_smul,
    LinearMap.smul_apply, fis_pow y _ _ (hom_zon m q z), eval_zon m q hy, smul_eq_mul, mul_assoc]
  simp only [mul_comm (y _)]

/-- **Positive definite.** -/
theorem legendre_psd {m : ℕ} {q : ℕ → ℝ} (hq : Rec m q) (h0 : 0 < q m) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (y : ι → TriangleRules.E) (hy : ∀ i ∈ s, ‖y i‖ = 1) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, c a * c b * ∑ i ∈ Finset.range (m + 1), q i * (inner ℝ (y a) (y b)) ^ (2 * i) := by
  have n : ∀ a ∈ s, ∑ i, (y a i) ^ 2 = 1 := fun a ha => by
    have := EuclideanSpace.real_norm_sq_eq (y a); rw [hy a ha] at this; linarith
  have h := fis_self (∑ a ∈ s, C (c a) * zon m q (y a))
  rw [map_sum] at h
  have k : (0:ℝ) < q m * (2 * m).factorial := by positivity
  refine (mul_nonneg_iff_of_pos_left k).1 (h.trans (le_of_eq ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [fis_C, ← mul_assoc, ← C_mul, ← smul_eq_C_mul, map_smul, fis_zon hq (n a ha) (n b hb), smul_eq_mul]
  have : inner ℝ (y b) (y a) = ∑ j, y a j * y b j := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  rw [this]; ring

end OverlapIslands
