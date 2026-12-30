import Mathlib

/-!
# The Galois average of math-model 018, for any field

`L / K` is a finite Galois extension.  `S e` are elements of `L` with square `a e` in `K`, and
`R e = (1 + S e) / (1 - S e)`.  An automorphism sends `S e` to `± S e`, so `R e` to `R e` or its inverse.
Two indices have the same *class* if the ratio of their `a` is a square in `K`.
-/

namespace Partial

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- `a` and `b` differ by a nonzero square of the field. -/
def SqClass (a b : K) : Prop := ∃ k : K, k ≠ 0 ∧ a = b * k ^ 2

theorem SqClass.refl (a : K) : SqClass a a := ⟨1, one_ne_zero, by ring⟩

theorem SqClass.symm {a b : K} : SqClass a b → SqClass b a := by
  rintro ⟨k, hk, h⟩; exact ⟨k⁻¹, inv_ne_zero hk, by rw [h]; field_simp⟩

theorem SqClass.trans {a b c : K} : SqClass a b → SqClass b c → SqClass a c := by
  rintro ⟨k, hk, h⟩ ⟨l, hl, h'⟩; exact ⟨l * k, mul_ne_zero hl hk, by rw [h, h']; ring⟩

theorem prod_zpow_sum {G κ : Type*} [CommGroupWithZero G] {r : G} (hr : r ≠ 0) (s : Finset κ) (f : κ → ℤ) :
    ∏ g ∈ s, r ^ f g = r ^ ∑ g ∈ s, f g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hr]

section
variable (S : ι → L) (a : ι → K)

open Classical in
/-- `+1` if the automorphism fixes `S e`, else `-1`. -/
noncomputable def chi (g : L ≃ₐ[K] L) (e : ι) : ℤ := if g (S e) = S e then 1 else -1

variable {S a}

theorem gal_cases (hS : ∀ e, S e ^ 2 = algebraMap K L (a e)) (g : L ≃ₐ[K] L) (e : ι) :
    g (S e) = S e ∨ g (S e) = -S e := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, hS, AlgEquiv.commutes]

theorem gal_R (hS : ∀ e, S e ^ 2 = algebraMap K L (a e)) (g : L ≃ₐ[K] L) (e : ι) :
    g ((1 + S e) / (1 - S e)) = ((1 + S e) / (1 - S e)) ^ chi S g e := by
  unfold chi
  split_ifs with h
  · rw [map_div₀, map_add, map_sub, map_one, h, zpow_one]
  · rw [map_div₀, map_add, map_sub, map_one, (gal_cases hS g e).resolve_left h, zpow_neg, zpow_one, inv_div,
      sub_neg_eq_add, ← sub_eq_add_neg]

theorem chi_sq (g : L ≃ₐ[K] L) (e : ι) : chi S g e = 1 ∨ chi S g e = -1 := by
  unfold chi; split_ifs <;> simp

theorem chi_mul (h2 : (2 : L) ≠ 0) (h0 : ∀ e, S e ≠ 0) (hS : ∀ e, S e ^ 2 = algebraMap K L (a e))
    (g h : L ≃ₐ[K] L) (e : ι) : chi S (g * h) e = chi S g e * chi S h e := by
  have ne : -S e ≠ S e := fun i => h0 e (by
    have : 2 * S e = 0 := by linear_combination -i
    exact (mul_eq_zero.1 this).resolve_left h2)
  unfold chi
  rw [AlgEquiv.mul_apply]
  rcases gal_cases hS h e with i | i <;> rcases gal_cases hS g e with j | j <;> simp [i, j, ne]

variable [FiniteDimensional K L] [IsGalois K L]

/-- different classes, different characters -/
theorem exists_sep (h0 : ∀ e, S e ≠ 0) (hS : ∀ e, S e ^ 2 = algebraMap K L (a e)) {e b : ι}
    (h : ¬SqClass (a e) (a b)) : ∃ g : L ≃ₐ[K] L, chi S g e * chi S g b = -1 := by
  by_contra hn
  push Not at hn
  apply h
  have : ∀ g : L ≃ₐ[K] L, g (S e / S b) = S e / S b := by
    intro g
    have := hn g
    unfold chi at this
    rw [map_div₀]
    by_cases i : g (S e) = S e <;> by_cases j : g (S b) = S b
    · rw [i, j]
    · simp [i, j] at this
    · simp [i, j] at this
    · rw [(gal_cases hS g e).resolve_left i, (gal_cases hS g b).resolve_left j, neg_div_neg_eq]
  obtain ⟨k, hk⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (S e / S b)).2 this
  have e1 : S e = S b * algebraMap K L k := by rw [hk]; field_simp [h0 b]
  refine ⟨k, ?_, ?_⟩
  · rintro rfl; rw [map_zero, mul_zero] at e1; exact h0 e e1
  · apply (algebraMap K L).injective
    rw [← hS, e1, map_mul, map_pow, ← hS]; ring

/-- Sum of a character over the group. -/
theorem sum_chi (h2 : (2 : L) ≠ 0) (h0 : ∀ e, S e ≠ 0) (hS : ∀ e, S e ^ 2 = algebraMap K L (a e)) (e b : ι) :
    (SqClass (a e) (a b) → ∑ g : L ≃ₐ[K] L, chi S g e * chi S g b = Fintype.card (L ≃ₐ[K] L)) ∧
    (¬SqClass (a e) (a b) → ∑ g : L ≃ₐ[K] L, chi S g e * chi S g b = 0) := by
  constructor
  · rintro ⟨k, hk, h⟩
    have key : ∀ g : L ≃ₐ[K] L, chi S g e * chi S g b = 1 := by
      intro g
      have : S e = S b * algebraMap K L k ∨ S e = -(S b * algebraMap K L k) := by
        apply sq_eq_sq_iff_eq_or_eq_neg.1
        rw [mul_pow, hS, hS, h, map_mul, map_pow]
      have kn : algebraMap K L k ≠ 0 := (map_ne_zero _).2 hk
      have : g (S e) = S e ↔ g (S b) = S b := by
        rcases this with i | i
        · rw [i, map_mul, AlgEquiv.commutes, mul_left_inj' kn]
        · rw [i, map_neg, map_mul, AlgEquiv.commutes, neg_inj, mul_left_inj' kn]
      unfold chi
      by_cases j : g (S b) = S b
      · rw [ite_eq_left j, ite_eq_left (this.2 j)]; norm_num
      · rw [ite_eq_right j, ite_eq_right (fun i => j (this.1 i))]; norm_num
    simp [key]
  · intro h
    obtain ⟨s, hs⟩ := exists_sep h0 hS h
    have := Fintype.sum_equiv (Equiv.mulLeft s) (fun g => chi S (s * g) e * chi S (s * g) b)
      (fun g => chi S g e * chi S g b) fun _ => rfl
    have k : ∀ g, chi S (s * g) e * chi S (s * g) b = -(chi S g e * chi S g b) := fun g => by
      rw [chi_mul h2 h0 hS, chi_mul h2 h0 hS]; linear_combination chi S g e * chi S g b * hs
    simp only [k, Finset.sum_neg_distrib] at this
    omega

open Classical in
/-- **The average.**  If the product of the `R e` is `ε`, `ε² = 1`, then the product within each class is a root
of unity of order dividing `2 |G|`, `G` the Galois group. -/
theorem class_root (h2 : (2 : L) ≠ 0) (h0 : ∀ e, S e ≠ 0) (hS : ∀ e, S e ^ 2 = algebraMap K L (a e))
    (h1 : ∀ e, a e ≠ 1) (T : Finset ι) {ε : L} (hε : ε = 1 ∨ ε = -1)
    (hT : ∏ e ∈ T, (1 + S e) / (1 - S e) = ε) (b : ι) :
    (∏ e ∈ T with SqClass (a e) (a b), (1 + S e) / (1 - S e)) ^ (2 * Fintype.card (L ≃ₐ[K] L)) = 1 := by
  set R : ι → L := fun e => (1 + S e) / (1 - S e) with hR
  have R0 : ∀ e, R e ≠ 0 := fun e => by
    have k : (1 + S e) * (1 - S e) ≠ 0 := by
      have : (1 + S e) * (1 - S e) = algebraMap K L (1 - a e) := by
        rw [map_sub, map_one, ← hS]; ring
      rw [this]
      exact (map_ne_zero _).2 (sub_ne_zero.2 (h1 e).symm)
    exact div_ne_zero (left_ne_zero_of_mul k) (right_ne_zero_of_mul k)
  have εz : ∀ g : L ≃ₐ[K] L, g ε = ε := fun g => by rcases hε with rfl | rfl <;> simp
  have εp : ∀ n : ℤ, (ε ^ n) ^ 2 = 1 := fun n => by
    have : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, this, one_zpow]
  have A : ∀ g : L ≃ₐ[K] L, ∏ e ∈ T, R e ^ (chi S g e * chi S g b) = ε ^ chi S g b := by
    intro g
    have : ∏ e ∈ T, R e ^ chi S g e = ε := by
      rw [← εz g, ← hT, map_prod]
      exact Finset.prod_congr rfl fun e _ => (gal_R hS g e).symm
    simp only [zpow_mul, Finset.prod_zpow, this]
  have B : ∏ g : L ≃ₐ[K] L, ∏ e ∈ T, R e ^ (chi S g e * chi S g b)
      = (∏ e ∈ T with SqClass (a e) (a b), R e) ^ Fintype.card (L ≃ₐ[K] L) := by
    rw [Finset.prod_comm, Finset.prod_filter, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [prod_zpow_sum (R0 e)]
    split_ifs with h
    · rw [(sum_chi h2 h0 hS e b).1 h, zpow_natCast]
    · rw [(sum_chi h2 h0 hS e b).2 h, zpow_zero, one_pow]
  rw [mul_comm, pow_mul, ← B]
  simp only [A]
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun g _ => εp _

end

end Partial
