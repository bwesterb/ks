import ThreeTerminals.Integer
import CosineField.Core
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! # Fifteen rays with eight bases, over a cubic field

Numbers `a + b r + c r²` with whole `a, b, c`, where `r³ = 2r² - r + 1`.  The cubic has no rational root, so `1, r, r²` are
independent over the rationals. -/

open scoped InnerProductSpace
open TriangleRules Cutting Polynomial

namespace ThreeTerminals

/-! ### The number `r` -/

/-- **There is exactly one real root**, and it lies between 1 and 2. -/
theorem root_unique : ∃! r : ℝ, IsRoot r := by
  have hc : ContinuousOn (fun r : ℝ => r ^ 3 - 2 * r ^ 2 + r - 1) (Set.Icc 1 2) := by fun_prop
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc
    (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
  have low : ∀ s : ℝ, IsRoot s → 1 < s := by
    intro s hs
    unfold IsRoot at hs
    by_contra h
    push Not at h
    have h1 : s * (s - 1) ^ 2 = 1 := by linear_combination hs
    have h2 : 0 < s := by
      by_contra h0
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h0)) (sq_nonneg (s - 1))]
    nlinarith [mul_nonneg h2.le (sub_nonneg.2 h), mul_nonneg (mul_nonneg h2.le h2.le) (sub_nonneg.2 h)]
  refine ⟨r, hr, fun s hs => ?_⟩
  have h1 := low s hs
  have h2 := low r hr
  unfold IsRoot at hs
  have hr : r ^ 3 - 2 * r ^ 2 + r - 1 = 0 := hr
  have : (s - r) * (s * (s - 1) + r * (r - 1) + (s * r - s - r + 1)) = 0 := by linear_combination hs - hr
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

theorem IsRoot.gt {r : ℝ} (h : IsRoot r) : 1 < r := by
  unfold IsRoot at h
  by_contra h'
  push Not at h'
  have h1 : r * (r - 1) ^ 2 = 1 := by linear_combination h
  have h2 : 0 < r := by
    by_contra h0
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h0)) (sq_nonneg (r - 1))]
  nlinarith [mul_nonneg h2.le (sub_nonneg.2 h'), mul_nonneg (mul_nonneg h2.le h2.le) (sub_nonneg.2 h')]

/-- The polynomial `X³ - 2X² + X - 1`. -/
noncomputable def cubicQ : ℚ[X] := X ^ 3 - C 2 * X ^ 2 + X - 1

theorem cubicQ_monic : cubicQ.Monic := by unfold cubicQ; monicity!

theorem cubicQ_deg : cubicQ.natDegree = 3 := by unfold cubicQ; compute_degree!

/-- No rational root. -/
theorem no_rat_root (q : ℚ) : q ^ 3 - 2 * q ^ 2 + q - 1 ≠ 0 := by
  intro h
  have hi : IsIntegral ℤ q := by
    refine ⟨X ^ 3 - C 2 * X ^ 2 + X - 1, by monicity!, ?_⟩
    simpa using h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  simp only [algebraMap_int_eq, eq_intCast] at hn
  have h1 : n * ((n - 1) ^ 2) = 1 := by
    have : (n : ℚ) * ((n - 1) ^ 2) = 1 := by rw [hn]; linear_combination h
    exact_mod_cast this
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1) with rfl | rfl <;> norm_num at h1

/-- **The cubic is irreducible over the rationals.** -/
theorem cubicQ_irreducible : Irreducible cubicQ := by
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three cubicQ_monic (by rw [cubicQ_deg]; norm_num)
    (by rw [cubicQ_deg])).2 ?_
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro q hq
  apply no_rat_root q
  have := (mem_roots'.1 hq).2
  simpa [cubicQ, Polynomial.IsRoot] using this

theorem IsRoot.minpoly {r : ℝ} (h : IsRoot r) : minpoly ℚ r = cubicQ :=
  (minpoly.eq_of_irreducible_of_monic cubicQ_irreducible (by unfold IsRoot at h; simpa [cubicQ] using h) cubicQ_monic).symm

/-- `a + b r + c r²` is 0 only for `a = b = c = 0`. -/
theorem IsRoot.zero {r : ℝ} (h : IsRoot r) {a b c : ℤ} : (a : ℝ) + b * r + c * r ^ 2 = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro e
    by_contra hne
    let p : ℚ[X] := C (a : ℚ) + C (b : ℚ) * X + C (c : ℚ) * X ^ 2
    have hp : p ≠ 0 := by
      intro h0
      apply hne
      have k0 := congrArg (fun q => coeff q 0) h0
      have k1 := congrArg (fun q => coeff q 1) h0
      have k2 := congrArg (fun q => coeff q 2) h0
      simp only [p, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C, coeff_zero] at k0 k1 k2
      norm_num at k0 k1 k2
      exact ⟨k0, k1, k2⟩
    have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ r hp (by simpa [p] using e))
    rw [h.minpoly, cubicQ_deg] at h1
    have h2 : p.natDegree ≤ 2 := by dsimp only [p]; compute_degree
    omega
  · rintro ⟨rfl, rfl, rfl⟩; simp

/-! ### The table -/

/-- The product of `a + b r + c r²` and `a' + b' r + c' r²`. -/
def mulR (p q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let k0 := p.1 * q.1
  let k1 := p.1 * q.2.1 + p.2.1 * q.1
  let k2 := p.1 * q.2.2 + p.2.1 * q.2.1 + p.2.2 * q.1
  let k3 := p.2.1 * q.2.2 + p.2.2 * q.2.1
  let k4 := p.2.2 * q.2.2
  -- r⁴ = 2r³ - r² + r = 3r² - r + 2
  (k0 + k3 + 2 * k4, k1 - k3 - k4, k2 + 2 * k3 + 3 * k4)

noncomputable def valR (r : ℝ) (p : ℤ × ℤ × ℤ) : ℝ := p.1 + p.2.1 * r + p.2.2 * r ^ 2

theorem IsRoot.mul {r : ℝ} (h : IsRoot r) (p q : ℤ × ℤ × ℤ) : valR r (mulR p q) = valR r p * valR r q := by
  unfold IsRoot at h
  simp only [valR, mulR]; push_cast
  linear_combination (-(p.2.1 * q.2.2 + p.2.2 * q.2.1 + 2 * p.2.2 * q.2.2 + p.2.2 * q.2.2 * r : ℝ)) * h

def dotR (u v : Fin 3 → ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := mulR (u 0) (v 0) + mulR (u 1) (v 1) + mulR (u 2) (v 2)

noncomputable def ofR (r : ℝ) (v : Fin 3 → ℤ × ℤ × ℤ) : E := !₂[valR r (v 0), valR r (v 1), valR r (v 2)]

theorem inner_ofR {r : ℝ} (h : IsRoot r) (u v : Fin 3 → ℤ × ℤ × ℤ) : ⟪ofR r u, ofR r v⟫_ℝ = valR r (dotR u v) := by
  have e : ∀ p q : ℤ × ℤ × ℤ, valR r (p + q) = valR r p + valR r q := fun p q => by simp [valR]; ring
  rw [inner_coord, dotR, e, e, h.mul, h.mul, h.mul]
  rfl

/-- The coordinates of the fifteen rays. -/
def cR : Fin 15 → Fin 3 → ℤ × ℤ × ℤ :=
  let z : ℤ × ℤ × ℤ := (0, 0, 0)
  let o : ℤ × ℤ × ℤ := (1, 0, 0)
  let r : ℤ × ℤ × ℤ := (0, 1, 0)
  let m : ℤ × ℤ × ℤ := (0, -1, 0)
  let s : ℤ × ℤ × ℤ := (0, 0, 1)
  let p : ℤ × ℤ × ℤ := (1, 0, 1)
  ![![o, z, z], ![z, o, z], ![z, z, o], ![z, o, r], ![z, m, o], ![r, z, o], ![o, z, m], ![o, r, z], ![m, o, z],
    ![p, s, m], ![r, m, o], ![m, p, s], ![o, r, m], ![s, m, p], ![m, o, r]]

theorem x15_eq (r : ℝ) (i : Fin 15) : x15 r i = ofR r (cR i) := by
  fin_cases i <;> (ext a; fin_cases a <;> simp [x15, cyc, ofR, cR, valR])

theorem table15 {r : ℝ} (h : IsRoot r) : IsTable r15 (x15 r) := fun i j => by
  have k : ∀ i j : Fin 15, decide (dotR (cR i) (cR j) = (0, 0, 0)) = bit r15 i j := by decide +kernel
  rw [← k i j, decide_eq_true_iff, x15_eq, x15_eq, inner_ofR h, valR, h.zero, Prod.ext_iff, Prod.ext_iff]

/-- **Not-all-equal on fifteen rays with eight bases**, for every root `r` of the cubic (there is one). -/
theorem ex15 {r : ℝ} (h : IsRoot r) : IsRays (x15 r) ∧ typ (x15 r) ![3, 5, 7] = {s | s ≠ s000 ∧ s ≠ s111} ∧
    HasPicture (x15 r) [(0, 1, 2), (0, 3, 4), (1, 5, 6), (2, 7, 8), (3, 9, 10), (5, 11, 12), (7, 13, 14), (9, 11, 13)]
      [(4, 14), (6, 10), (8, 12)] := by
  have hr : IsRays (x15 r) := (table15 h).rays (by decide +kernel)
  refine ⟨hr, ?_, hasPicture_of (table15 h) (by decide +kernel)⟩
  rw [typ_of (table15 h) hr _ [1, 2, 3, 4, 5, 6] (by decide +kernel) (enum r15 15) (by decide +kernel)]
  ext s; revert s; decide

/-! ### The field of squared cosines -/

open CosineField in
/-- **The squared cosines of the fifteen rays generate exactly `ℚ(r)`.** -/
theorem field15 {r : ℝ} (h : IsRoot r) : cosField (x15 r) = (IntermediateField.adjoin ℚ {r}).toSubfield := by
  have hr := h.gt
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    rintro _ ⟨v, w, rfl⟩
    change _ ∈ IntermediateField.adjoin ℚ {r}
    have m : r ∈ IntermediateField.adjoin ℚ {r} := IntermediateField.mem_adjoin_simple_self ℚ r
    have k : ∀ p : ℤ × ℤ × ℤ, valR r p ∈ IntermediateField.adjoin ℚ {r} := fun p =>
      add_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) m)) (mul_mem (intCast_mem _ _) (pow_mem m 2))
    rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, x15_eq, x15_eq, inner_ofR h, inner_ofR h, inner_ofR h]
    exact div_mem (pow_mem (k _) 2) (mul_mem (k _) (k _))
  · -- the squared cosine of 1 and 3 is 1 / (1 + r²)
    have c13 : cosSq (x15 r 1) (x15 r 3) = 1 / (1 + r ^ 2) := by
      rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_coord, inner_coord, inner_coord]
      simp [x15]; ring
    have m := cosSq_mem (x15 r) 1 3
    rw [c13] at m
    have m2 : r ^ 2 ∈ cosField (x15 r) := by
      have := sub_mem (inv_mem m) (one_mem _)
      convert this using 1; field_simp; ring
    have m1 : r ∈ cosField (x15 r) := by
      have : r = (1 + (r ^ 2 + r ^ 2)) / (1 + r ^ 2) := by
        unfold IsRoot at h; field_simp; linear_combination h
      have k := div_mem (add_mem (one_mem _) (add_mem m2 m2)) (add_mem (one_mem _) m2)
      rwa [← this] at k
    have := (IntermediateField.adjoin_simple_le_iff (F := ℚ) (K := (cosField (x15 r)).toIntermediateField fun q => by
      simp)).2 m1
    exact this

open CosineField in
/-- **The field of squared cosines is cubic.** -/
theorem field15_degree {r : ℝ} (h : IsRoot r) : Module.finrank ℚ (cosField (x15 r)) = 3 := by
  have : IsIntegral ℚ r := ⟨cubicQ, cubicQ_monic, by unfold IsRoot at h; simpa [cubicQ] using h⟩
  have k := IntermediateField.adjoin.finrank this
  rw [h.minpoly, cubicQ_deg] at k
  rw [field15 h, ← k]
  convert rfl

end ThreeTerminals
