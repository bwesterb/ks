import FiveClasses.Main
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Independence of the angles (081b, section 4)

`exp(2iθ) = (1 + w)/(1 - w)` with `w = i tan θ`, `w² = -tan² θ` rational.  An automorphism that sends `w` to `-w` inverts it.
The text multiplies all conjugates at once; here one automorphism at a time removes a label.
-/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace FiveClasses

/-! ### Automorphisms -/

section Galois
variable {K : Type*} [Field K] [Algebra ℚ K] [IsGalois ℚ K] [CharZero K]

theorem moves {w : K} {t : ℚ} (hw : w ^ 2 = algebraMap ℚ K t) (ht : ¬∃ r : ℚ, t = r ^ 2) :
    ∃ σ : Gal(K/ℚ), σ w = -w := by
  by_contra h
  push Not at h
  have fix : ∀ σ : Gal(K/ℚ), σ w = w := by
    intro σ
    have : (σ w) ^ 2 = w ^ 2 := by rw [← map_pow, hw, AlgEquiv.commutes]
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 this).resolve_right (h σ)
  obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) w).2 fix
  exact ht ⟨r, (algebraMap ℚ K).injective (by rw [← hw, ← hr, map_pow])⟩

theorem sign_or {w : K} {t : ℚ} (hw : w ^ 2 = algebraMap ℚ K t) (σ : Gal(K/ℚ)) : σ w = w ∨ σ w = -w := by
  have : (σ w) ^ 2 = w ^ 2 := by rw [← map_pow, hw, AlgEquiv.commutes]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this

theorem separate {w w' : K} {t t' : ℚ} (hw : w ^ 2 = algebraMap ℚ K (-t)) (hw' : w' ^ 2 = algebraMap ℚ K (-t'))
    (t0 : 0 < t) (t0' : 0 < t') (h : ¬∃ r : ℚ, t * t' = r ^ 2) : ∃ σ : Gal(K/ℚ), σ w = w ∧ σ w' = -w' := by
  have nz : ∀ {w : K} {t : ℚ}, w ^ 2 = algebraMap ℚ K (-t) → 0 < t → w ≠ 0 := by
    intro w t h t0 e
    rw [e] at h
    have : algebraMap ℚ K (-t) = 0 := by rw [← h]; ring
    rw [map_eq_zero] at this; linarith
  have w0 := nz hw t0; have w0' := nz hw' t0'
  have nn : ∀ {w : K}, w ≠ 0 → -w ≠ w := fun {w} h e => h (self_eq_neg.1 e.symm)
  obtain ⟨σ, hσ⟩ := moves (w := w * w') (t := t * t') (by rw [mul_pow, hw, hw', ← map_mul]; congr 1; ring) h
  obtain ⟨τ, hτ⟩ := moves (w := w') (t := -t') hw' (by rintro ⟨r, hr⟩; nlinarith [sq_nonneg r])
  rcases sign_or hw σ with a | a <;> rcases sign_or hw' σ with b | b
  · rw [map_mul, a, b] at hσ; exact (nn (mul_ne_zero w0 w0') hσ.symm).elim
  · exact ⟨σ, a, b⟩
  · rcases sign_or hw τ with c | c
    · exact ⟨τ, c, hτ⟩
    · refine ⟨σ * τ, ?_, ?_⟩
      · rw [AlgEquiv.mul_apply, c, map_neg, a, neg_neg]
      · rw [AlgEquiv.mul_apply, hτ, map_neg, b]
  · rw [map_mul, a, b] at hσ
    exact (nn (mul_ne_zero w0 w0') (by rw [← hσ]; ring)).elim

/-- A root of unity. -/
def Tors {M : Type*} [Monoid M] (x : M) : Prop := ∃ m : ℕ, 0 < m ∧ x ^ m = 1

/-- **Splitting**: phases with different square classes: if a product of powers is a root of unity, every factor is. -/
theorem split {ι : Type*} [DecidableEq ι] (t : ι → ℚ) (w : ι → K) (hw : ∀ i, w i ^ 2 = algebraMap ℚ K (-t i))
    (t0 : ∀ i, 0 < t i) (h : ∀ i j, i ≠ j → ¬∃ r : ℚ, t i * t j = r ^ 2) :
    ∀ (N : ℕ) (T : Finset ι) (n : ι → ℤ), T.card = N → Tors (∏ i ∈ T, ((1 + w i) / (1 - w i)) ^ n i) →
      ∀ i ∈ T, Tors (((1 + w i) / (1 - w i)) ^ n i) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro T n hT hp i hi
    by_cases one : ∃ j ∈ T, j ≠ i
    swap
    · push Not at one
      have : T = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, one⟩
      rw [this, Finset.prod_singleton] at hp; exact hp
    obtain ⟨j, hj, ji⟩ := one
    obtain ⟨σ, s1, s2⟩ := separate (hw i) (hw j) (t0 i) (t0 j) (h i j ji.symm)
    have pm : ∀ i, (1 + w i) ≠ 0 ∧ (1 - w i) ≠ 0 := by
      intro i
      have k : (1 + w i) * (1 - w i) ≠ 0 := by
        have : (1 + w i) * (1 - w i) = algebraMap ℚ K (1 + t i) := by
          have := hw i; rw [map_neg] at this; rw [map_add, map_one]; linear_combination -this
        rw [this, Ne, map_eq_zero]; have := t0 i; linarith
      exact ⟨left_ne_zero_of_mul k, right_ne_zero_of_mul k⟩
    have wn : ∀ i, w i ≠ -w i := fun i e => by
      have : w i = 0 := self_eq_neg.1 e
      have a := hw i
      rw [this] at a
      have : algebraMap ℚ K (-t i) = 0 := by rw [← a]; ring
      rw [map_eq_zero] at this; have := t0 i; linarith
    obtain ⟨m, m0, hm⟩ := hp
    set T' := T.filter fun k => σ (w k) = w k with hT'
    have e : (∏ i ∈ T, ((1 + w i) / (1 - w i)) ^ n i) * σ (∏ i ∈ T, ((1 + w i) / (1 - w i)) ^ n i) =
        ∏ i ∈ T', ((1 + w i) / (1 - w i)) ^ (2 * n i) := by
      rw [map_prod, ← Finset.prod_mul_distrib, hT', Finset.prod_filter]
      refine Finset.prod_congr rfl fun k _ => ?_
      obtain ⟨a, b⟩ := pm k
      split_ifs with c
      · rw [map_zpow₀, map_div₀, map_add, map_sub, map_one, c, ← zpow_add₀ (div_ne_zero a b)]; congr 1; ring
      · have c := (sign_or (hw k) σ).resolve_left c
        rw [map_zpow₀, map_div₀, map_add, map_sub, map_one, c, ← mul_zpow, sub_neg_eq_add, ← sub_eq_add_neg,
          div_mul_div_comm, mul_comm (1 + w k), div_self (mul_ne_zero b a), one_zpow]
    have lt : T'.card < N := by
      rw [← hT]
      refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨j, hj, ?_⟩)
      rw [s2]; exact fun k => wn j k.symm
    obtain ⟨m', m0', hm'⟩ := ih _ lt T' (fun i => 2 * n i) rfl
      ⟨m, m0, by rw [← e, mul_pow, ← map_pow, hm, map_one, one_mul]⟩ i (Finset.mem_filter.2 ⟨hi, s1⟩)
    refine ⟨2 * m', by omega, ?_⟩
    have sq2 : ((1 + w i) / (1 - w i)) ^ (2 * n i) = (((1 + w i) / (1 - w i)) ^ n i) ^ 2 := by
      rw [← zpow_natCast (_ ^ n i) 2, ← zpow_mul]; congr 1; push_cast; ring
    rw [pow_mul, ← sq2]; exact hm'

end Galois

/-! ### Angles -/

/-- The doubled phase. -/
theorem phase {θ : ℝ} (hc : Real.cos θ ≠ 0) : Complex.exp (2 * θ * Complex.I) =
    (1 + Complex.I * (Real.tan θ : ℝ)) / (1 - Complex.I * (Real.tan θ : ℝ)) := by
  have c0 : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hc
  have s : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq θ
  have e1 : (1 + Complex.I * (Real.tan θ : ℝ)) = Complex.exp (θ * Complex.I) / Real.cos θ := by
    rw [Complex.exp_mul_I, Real.tan_eq_sin_div_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]; field_simp
  have e2 : (1 - Complex.I * (Real.tan θ : ℝ)) = Complex.exp (-(θ * Complex.I)) / Real.cos θ := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Real.tan_eq_sin_div_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]; field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ c0, ← Complex.exp_sub]
  congr 1; ring

/-- **081b, section 4, for any angles**: angles that are irrational in units of `π`, with rational values `tan² θ` in
different square classes, are linearly independent over `ℚ` modulo `ℚπ`. -/
theorem angles_independent {ι : Type*} [Fintype ι] (θ : ι → ℝ) (t : ι → ℚ) (t0 : ∀ i, 0 < t i)
    (ht : ∀ i, Real.tan (θ i) ^ 2 = t i) (hd : ∀ i j, i ≠ j → cls (t i) ≠ cls (t j))
    (hi : ∀ i, ¬RationalAngle (θ i)) :
    LinearIndependent ℚ fun i => (Submodule.span ℚ {Real.pi}).mkQ (θ i) := by
  classical
  have hc : ∀ i, Real.cos (θ i) ≠ 0 := fun i e => by
    have := ht i
    rw [Real.tan_eq_sin_div_cos, e, div_zero] at this
    have k := t0 i
    have : (t i : ℝ) = 0 := by rw [← this]; ring
    exact k.ne' (by exact_mod_cast this)
  let K := AlgebraicClosure ℚ
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have ex : ∀ i, ∃ w : K, w ^ 2 = algebraMap ℚ K (-t i) ∧ φ w = Complex.I * (Real.tan (θ i) : ℝ) := by
    intro i
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ K (-t i)) (n := 2) (by norm_num)
    have : (φ w) ^ 2 = (Complex.I * (Real.tan (θ i) : ℝ)) ^ 2 := by
      rw [← map_pow, hw, AlgHom.commutes, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ht]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · exact ⟨w, hw, h⟩
    · exact ⟨-w, by rw [neg_sq, hw], by rw [map_neg, h, neg_neg]⟩
  choose w hw hφ using ex
  have hu : ∀ i, φ ((1 + w i) / (1 - w i)) = Complex.exp (2 * θ i * Complex.I) := fun i => by
    rw [map_div₀, map_add, map_sub, map_one, hφ, phase (hc i)]
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro n hn i
  have mem : ∑ i, (n i : ℝ) * θ i ∈ Submodule.span ℚ {Real.pi} := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum, ← hn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zsmul_eq_mul, map_zsmul]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 mem
  rw [Rat.smul_def] at hr
  have tor : Tors (∏ i ∈ Finset.univ, ((1 + w i) / (1 - w i)) ^ n i) := by
    refine ⟨r.den, r.pos, (show Function.Injective φ from φ.toRingHom.injective) ?_⟩
    rw [map_pow, map_prod, map_one]
    simp only [map_zpow₀, hu, ← Complex.exp_int_mul]
    rw [← Complex.exp_sum, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨r.num, ?_⟩
    have e : ∑ i, (n i : ℂ) * (2 * θ i * Complex.I) = 2 * Complex.I * ((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, ← hr]
    have : ((r.num : ℚ) : ℂ) = r * r.den := by exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (Rat.mul_den_eq_num r).symm
    push_cast at this ⊢
    rw [this]; ring
  obtain ⟨m, m0, hm⟩ := split t w hw t0 (fun i j ij h => hd i j ij ((cls_eq (t0 i).ne' (t0 j).ne').2 h)) _ Finset.univ n rfl tor i
    (Finset.mem_univ i)
  by_contra ni
  have h := congrArg φ hm
  rw [map_pow, map_zpow₀, hu, map_one, ← Complex.exp_int_mul, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  refine hi i ⟨k / (m * n i), ?_⟩
  have hk' : ((m * n i * θ i : ℝ) : ℂ) = ((k * Real.pi : ℝ) : ℂ) := by
    have : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    apply mul_left_cancel₀ this
    push_cast; linear_combination hk
  have hk'' : m * n i * θ i = k * Real.pi := by exact_mod_cast hk'
  have m1 : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
  have n1 : (n i : ℝ) ≠ 0 := by exact_mod_cast ni
  push_cast
  field_simp
  linear_combination hk''

/-! ### The rank -/

variable {V : Type}

/-- The rank of the turns modulo `π` is at least the number of square classes with irrational turns. -/
theorem le_turnRank {x : V → E} (hx : IsKS x) (hr : RationalSquaredCosines x) (n : ℕ)
    (hn : (n : ℕ∞) ≤ (irrationalTurnClasses x).encard) : (n : Cardinal) ≤ turnRank x := by
  classical
  obtain ⟨p, q, X, k, M⟩ := exists_model hx hr
  obtain ⟨S, hS, cS⟩ := Set.exists_subset_encard_eq hn
  have fS : S.Finite := Set.finite_of_encard_eq_coe cS
  have : Fintype S := fS.fintype
  have card : Fintype.card S = n := by
    have := Set.encard_eq_coe_toFinset_card S
    rw [cS, Set.toFinset_card] at this; exact_mod_cast this.symm
  choose hsq v y z ht hi hc using fun s : S => hS s.2
  choose t t0 h1 h2 using fun s : S => M.tan_class hx (ht s)
  have li := angles_independent (fun s : S => turnAngle x (y s) (z s)) t t0 h1 (fun i j ij e => by
    have a : ∀ s : S, cls ((s : ℕ) : ℚ) = cls (t s) := fun s => by
      rw [h2]; exact (M.inClass hx (ht s) (by exact_mod_cast (hsq s).ne_zero)).1 (hc s)
    exact ij (Subtype.ext (sqf_inj (hsq i) (hsq j) (by rw [a, a, e])))) hi
  have r := rank_span li
  rw [Cardinal.mk_range_eq _ li.injective, Cardinal.mk_fintype, card] at r
  rw [← r, turnRank]
  refine Submodule.rank_mono (Submodule.span_mono ?_)
  rintro _ ⟨s, rfl⟩
  exact ⟨_, ⟨v s, y s, z s, ht s, rfl⟩, rfl⟩

/-- **081b**: if all squared cosines are rational, the angles of the turns have rational rank at least 4 modulo `π`. -/
theorem four_le_turnRank {x : V → E} (hx : IsKS x) (hr : RationalSquaredCosines x) : 4 ≤ turnRank x := by
  exact_mod_cast le_turnRank hx hr 4 (four_irrationalTurnClasses hx hr)

end FiveClasses
