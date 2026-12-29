import Fields.Colour
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.Finite.Basic

/-! # Places above odd primes -/

open scoped Matrix WithZero
open IsDedekindDomain HeightOneSpectrum

namespace Fields

section Character
variable {K : Type*} [Field K]

open Classical in
/-- The character `(-1) ^ ord_v` of a discrete valuation. -/
noncomputable def valChar (v : Valuation K ℤᵐ⁰) : K →*₀ ℤ where
  toFun r := if r = 0 then 0 else if Even (WithZero.log (v r)) then 1 else -1
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    have hx' : v x ≠ 0 := (map_ne_zero v).2 hx
    have hy' : v y ≠ 0 := (map_ne_zero v).2 hy
    simp only [mul_eq_zero, hx, hy, or_self, ite_false, map_mul, WithZero.log_mul hx' hy',
      Int.even_add]
    by_cases h1 : Even (WithZero.log (v x)) <;> by_cases h2 : Even (WithZero.log (v y)) <;>
      simp [h1, h2]

open Classical in
theorem valChar_one {v : Valuation K ℤᵐ⁰} {r : K} (h : valChar v r = 1) :
    r ≠ 0 ∧ Even (WithZero.log (v r)) := by
  change (if r = 0 then (0 : ℤ) else if Even (WithZero.log (v r)) then 1 else -1) = 1 at h
  split_ifs at h with h1 h2
  all_goals first | exact ⟨h1, h2⟩ | simp at h

/-- An element of even order is a square times a unit. -/
theorem even_scale {v : Valuation K ℤᵐ⁰} (hv : Function.Surjective v) {r : K} (hr : r ≠ 0)
    (h : Even (WithZero.log (v r))) : ∃ t : K, t ≠ 0 ∧ v (t * t * r) = 1 := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨t, ht⟩ := hv (WithZero.exp (-n))
  have ht0 : t ≠ 0 := fun h => by rw [h, map_zero] at ht; exact WithZero.exp_ne_zero ht.symm
  refine ⟨t, ht0, ?_⟩
  rw [map_mul, map_mul, ht, ← WithZero.exp_log ((map_ne_zero v).2 hr), hn, ← WithZero.exp_add,
    ← WithZero.exp_add]
  simp

end Character

section Completion
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {F : Type*} [Field F] [Algebra R F]
  [IsFractionRing R F] (v : HeightOneSpectrum R)

theorem complete_aux : ∃ I : Ideal (v.adicCompletionIntegers F), IsAdicComplete I (v.adicCompletionIntegers F) ∧
    ∀ x, x ∈ I ↔ Valued.v (x : v.adicCompletion F) < 1 := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  let ϖ : v.adicCompletionIntegers F := ⟨(π : v.adicCompletion F), by
    rw [mem_adicCompletionIntegers, valuedAdicCompletion_eq_valuation', hπ, ← WithZero.exp_zero,
      WithZero.exp_le_exp]; norm_num⟩
  have hϖ : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    simp only [ϖ]; rw [valuedAdicCompletion_eq_valuation', hπ]
  have hpow : ∀ n : ℕ, Valued.v (((ϖ ^ n : v.adicCompletionIntegers F)) : v.adicCompletion F)
      = WithZero.exp (-(n : ℤ)) := by
    intro n
    have : (((ϖ ^ n : v.adicCompletionIntegers F)) : v.adicCompletion F)
      = (ϖ : v.adicCompletion F) ^ n := rfl
    rw [this, map_pow, hϖ, ← WithZero.exp_nsmul]; simp
  let I : Ideal (v.adicCompletionIntegers F) := Ideal.span {ϖ}
  have hmem : ∀ (n : ℕ) (x : v.adicCompletionIntegers F), x ∈ I ^ n ↔
      Valued.v (x : v.adicCompletion F) ≤ WithZero.exp (-(n : ℤ)) := by
    intro n x
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      (adicCompletionIntegers.integers F v).dvd_iff_le, ← hpow]; rfl
  refine ⟨I, ?_, ?_⟩
  · have : IsTopologicalRing (v.adicCompletionIntegers F) :=
      inferInstanceAs (IsTopologicalRing (v.adicCompletionIntegers F).toSubring)
    have : IsUniformAddGroup (v.adicCompletionIntegers F) :=
      inferInstanceAs (IsUniformAddGroup (v.adicCompletionIntegers F).toSubring.toAddSubgroup)
    have hI : IsAdic I := by
      rw [isAdic_iff]
      constructor
      · intro n
        apply AddSubgroup.isOpen_of_mem_nhds (I ^ n).toAddSubgroup (g := 0)
        rw [nhds_induced]
        refine Filter.mem_comap.2 ⟨{x | Valued.v x < WithZero.exp (-(n : ℤ))}, ?_, ?_⟩
        · refine Valued.mem_nhds_zero.2 ⟨Units.mk0 (Valued.v.restrict
            ((ϖ ^ n : v.adicCompletionIntegers F) : v.adicCompletion F)) ?_, ?_⟩
          · intro h0
            have : Valued.v (((ϖ ^ n : v.adicCompletionIntegers F)) : v.adicCompletion F) = 0 := by
              simpa using h0
            rw [hpow] at this; exact WithZero.exp_ne_zero this
          · intro x hx
            have := (Valued.v.restrict_lt_iff).1 hx
            rwa [hpow] at this
        · intro x hx
          exact (hmem n x).2 (le_of_lt hx)
      · intro s hs
        rw [nhds_induced] at hs
        obtain ⟨t, ht, hts⟩ := Filter.mem_comap.1 hs
        obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 ht
        have hγ0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by simp
        obtain ⟨n, hn⟩ : ∃ n : ℕ, WithZero.exp (-(n : ℤ)) <
            MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
          obtain ⟨n, h1, -⟩ := WithZero.exists_exp_neg_natCast_lt_and_lt hγ0 hγ0
          exact ⟨n, h1⟩
        refine ⟨n, fun x hx => hts (hγ ?_)⟩
        exact (Valued.v.restrict_lt_iff_lt_embedding).2 (((hmem n x).1 hx).trans_lt hn)
    refine hI.isAdicComplete_iff.2 ⟨?_, inferInstance⟩
    exact (Valued.isClosed_integer (v.adicCompletion F)).completeSpace_coe
  · intro x
    have := hmem 1 x
    rw [pow_one] at this
    rw [this]
    rcases eq_or_ne (Valued.v (x : v.adicCompletion F)) 0 with h | h
    · rw [h]; simp
    · rw [← WithZero.exp_log h, WithZero.exp_le_exp, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      push_cast; omega

/-- **Hensel for squares**: at an odd place, an element close to 1 is a square in the completion. -/
theorem square_of_close (h2 : (2 : R) ∉ v.asIdeal) (t : v.adicCompletion F)
    (ht : Valued.v (t - 1) < 1) : ∃ s : v.adicCompletion F, s * s = t := by
  obtain ⟨I, hI, hmem⟩ := complete_aux (F := F) v
  have h1 : Valued.v t ≤ 1 := by
    have : t = (t - 1) + 1 := by ring
    rw [this]; exact (Valued.v.map_add _ _).trans (max_le ht.le (by simp))
  let t' : v.adicCompletionIntegers F := ⟨t, h1⟩
  have hu : IsUnit (2 : v.adicCompletionIntegers F) := by
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have e : ((2 : v.adicCompletionIntegers F) : v.adicCompletion F) = ((2 : F) : v.adicCompletion F) :=
      (map_ofNat (algebraMap F (v.adicCompletion F)) 2).symm
    rw [e, valuedAdicCompletion_eq_valuation']
    have := (v.valuation_eq_one_iff_notMem (K := F) (r := 2)).2 h2
    rwa [map_ofNat] at this
  obtain ⟨s, hs, -⟩ := (IsAdicComplete.henselianRing _ I).is_henselian
    (Polynomial.X ^ 2 - Polynomial.C t') (Polynomial.monic_X_pow_sub_C _ two_ne_zero) 1
    (by
      rw [hmem]
      have : (((Polynomial.X ^ 2 - Polynomial.C t').eval 1 : v.adicCompletionIntegers F) :
        v.adicCompletion F) = 1 - t := by simp [t']
      rw [this, Valuation.map_sub_swap]; exact ht)
    (by
      apply IsUnit.map
      simpa [one_add_one_eq_two] using hu)
  refine ⟨s, ?_⟩
  have h3 : s ^ 2 - t' = 0 := by simpa [Polynomial.IsRoot] using hs
  have := congrArg (Subtype.val : v.adicCompletionIntegers F → v.adicCompletion F) (sub_eq_zero.1 h3)
  rw [← pow_two]; exact this

/-- Three units: the diagonal form is isotropic over the completion at an odd place with finite
residue field. -/
theorem units_isotropic (h2 : (2 : R) ∉ v.asIdeal) [hfin : Finite (R ⧸ v.asIdeal)] (a b c : F)
    (ha : v.valuation F a = 1) (hb : v.valuation F b = 1) (hc : v.valuation F c = 1) :
    ∃ x y z : v.adicCompletion F, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      algebraMap F (v.adicCompletion F) a * (x * x) + algebraMap F (v.adicCompletion F) b * (y * y)
        + algebraMap F (v.adicCompletion F) c * (z * z) = 0 := by
  -- approximate the coefficients by elements of `R`
  have appr : ∀ r : F, v.valuation F r = 1 → ∃ α : R, v.valuation F (algebraMap R F α - r) < 1 := by
    intro r hr
    obtain ⟨α, h⟩ := v.exists_valuation_sub_lt_of_integer (K := F) hr.le 1
    exact ⟨α, h⟩
  have unit : ∀ (r : F) (α : R), v.valuation F r = 1 → v.valuation F (algebraMap R F α - r) < 1 →
      α ∉ v.asIdeal := by
    intro r α hr h h0
    have h1 := (v.valuation_lt_one_iff_mem (K := F) α).2 h0
    have : r = algebraMap R F α - (algebraMap R F α - r) := by ring
    rw [this] at hr
    have := (Valuation.map_sub (v.valuation F) (algebraMap R F α) (algebraMap R F α - r)).trans_lt
      (max_lt h1 h)
    rw [hr] at this; exact lt_irrefl _ this
  obtain ⟨α, hα⟩ := appr a ha
  obtain ⟨β, hβ⟩ := appr b hb
  obtain ⟨γ, hγ⟩ := appr c hc
  have := v.isMaximal
  let k := R ⧸ v.asIdeal
  let _ : Field k := Ideal.Quotient.field v.asIdeal
  have : Fintype k := Fintype.ofFinite k
  let m := Ideal.Quotient.mk v.asIdeal
  have hm : ∀ {r : R}, r ∉ v.asIdeal → m r ≠ 0 := fun h h0 => h (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have h2k : (2 : k) ≠ 0 := by have := hm h2; rwa [map_ofNat] at this
  have hchar : ringChar k ≠ 2 := by
    intro h; apply h2k
    have := ringChar.Nat.cast_ringChar (R := k)
    rw [h] at this; exact_mod_cast this
  have hcard := FiniteField.odd_card_of_char_ne_two hchar
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.C (m α) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C (m γ))
    (g := Polynomial.C (m β) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 0)
    (Polynomial.degree_quadratic (hm (unit a α ha hα)))
    (Polynomial.degree_quadratic (hm (unit b β hb hβ))) hcard
  obtain ⟨X, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨Y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hxy' : α * X ^ 2 + γ + β * Y ^ 2 ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa using hxy
  -- the exact coefficients
  let φ := algebraMap R F
  have hint : ∀ r : R, v.valuation F (φ r) ≤ 1 := fun r => v.valuation_le_one r
  have hsum : v.valuation F (a * φ X ^ 2 + b * φ Y ^ 2 + c) < 1 := by
    have e : a * φ X ^ 2 + b * φ Y ^ 2 + c = φ (α * X ^ 2 + γ + β * Y ^ 2)
        - ((φ α - a) * φ X ^ 2 + (φ β - b) * φ Y ^ 2 + (φ γ - c)) := by
      simp only [map_add, map_mul, map_pow]; ring
    rw [e]
    have small : ∀ (p : F) (r : R), v.valuation F p < 1 → v.valuation F (p * φ r ^ 2) < 1 := by
      intro p r hp
      rw [map_mul, map_pow]
      exact mul_lt_one_of_lt_of_le hp (pow_le_one₀ zero_le (hint r))
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ((v.valuation_lt_one_iff_mem _).2 hxy') ?_)
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hγ)
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (small _ _ hα) (small _ _ hβ))
  -- the case of a unit coordinate
  have solve : ∀ (a b c : F) (X Y : R), v.valuation F a = 1 → X ∉ v.asIdeal →
      v.valuation F (a * φ X ^ 2 + b * φ Y ^ 2 + c) < 1 →
      ∃ x : v.adicCompletion F, algebraMap F (v.adicCompletion F) a * (x * x)
        + algebraMap F (v.adicCompletion F) b * (algebraMap F (v.adicCompletion F) (φ Y) * algebraMap F (v.adicCompletion F) (φ Y))
        + algebraMap F (v.adicCompletion F) c = 0 := by
    intro a b c X Y ha hX hs
    have hX1 : v.valuation F (φ X) = 1 := (v.valuation_eq_one_iff_notMem).2 hX
    have hd : v.valuation F (a * φ X ^ 2) = 1 := by rw [map_mul, map_pow, ha, hX1]; simp
    have hd0 : a * φ X ^ 2 ≠ 0 := fun h => by rw [h, map_zero] at hd; exact zero_ne_one hd
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hd0
    have hX0 : φ X ≠ 0 := fun h => hd0 (by rw [h]; ring)
    let t : F := -(b * φ Y ^ 2 + c) / (a * φ X ^ 2)
    have ht : v.valuation F (t - 1) < 1 := by
      have e : t - 1 = -(a * φ X ^ 2 + b * φ Y ^ 2 + c) / (a * φ X ^ 2) := by
        simp only [t]; field_simp; ring
      rw [e, map_div₀, hd, div_one, Valuation.map_neg]; exact hs
    let ψ := algebraMap F (v.adicCompletion F)
    obtain ⟨s, hs⟩ := square_of_close (F := F) v h2 (ψ t) (by
      have : ψ t - 1 = ψ (t - 1) := by rw [map_sub, map_one]
      rw [this]; exact (valuedAdicCompletion_eq_valuation' v (t - 1)).trans_lt ht)
    refine ⟨s * ψ (φ X), ?_⟩
    change ψ a * _ + ψ b * (ψ (φ Y) * ψ (φ Y)) + ψ c = 0
    have e : a * φ X ^ 2 * t + b * φ Y ^ 2 + c = 0 := by simp only [t]; field_simp; ring
    have e' := congrArg ψ e
    simp only [map_add, map_mul, map_pow, map_zero] at e'
    rw [← e', ← hs]; ring
  have hψ : (algebraMap F (v.adicCompletion F)) 1 = 1 := map_one _
  by_cases hX : X ∈ v.asIdeal
  · have hY : Y ∉ v.asIdeal := by
      intro hY
      apply unit c γ hc hγ
      have : γ = (α * X ^ 2 + γ + β * Y ^ 2) - (α * X * X + β * Y * Y) := by ring
      rw [this]
      exact Ideal.sub_mem _ hxy' (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hX) (Ideal.mul_mem_left _ _ hY))
    obtain ⟨y, hy⟩ := solve b a c Y X hb hY (by convert hsum using 2; ring)
    exact ⟨algebraMap F _ (φ X), y, 1, fun h => one_ne_zero h.2.2, by rw [← hy]; ring⟩
  · obtain ⟨x, hx⟩ := solve a b c X Y ha hX hsum
    exact ⟨x, algebraMap F _ (φ Y), 1, fun h => one_ne_zero h.2.2, by rw [← hx]; ring⟩

/-- **Odd primes.**  `F` the field of fractions of a Dedekind domain, `v` a prime with finite
residue field that does not contain 2.  A ternary form over `F` that is anisotropic over the
completion at `v` has a 010-colouring of all rays of `F³`. -/
theorem odd_prime_colouring {M : Matrix (Fin 3) (Fin 3) F} (hM : M.IsSymm)
    (h2 : (2 : R) ∉ v.asIdeal) [Finite (R ⧸ v.asIdeal)]
    (ha : Anisotropic (M.map (algebraMap F (v.adicCompletion F)))) :
    IsColouring M {u | valChar (v.valuation F) (M.det * bil M u u) = 1} := by
  let ψ := algebraMap F (v.adicCompletion F)
  have haF : Anisotropic M := by
    intro u h
    have := ha (ψ ∘ u) (by rw [bil_map, h, map_zero])
    ext i; exact (map_eq_zero ψ).1 (congrFun this i)
  apply character_colouring hM haF
  rintro ⟨u₁, u₂, u₃, h1, h2', h3, h12, h13, h23, e1, e2, e3⟩
  have surj := v.valuation_surjective F
  obtain ⟨n1, e1⟩ := valChar_one e1
  obtain ⟨n2, e2⟩ := valChar_one e2
  obtain ⟨n3, e3⟩ := valChar_one e3
  obtain ⟨t1, ht1, f1⟩ := even_scale surj n1 e1
  obtain ⟨t2, ht2, f2⟩ := even_scale surj n2 e2
  obtain ⟨t3, ht3, f3⟩ := even_scale surj n3 e3
  obtain ⟨x, y, z, hne, h⟩ := units_isotropic v h2 _ _ _ f1 f2 f3
  change ψ _ * _ + ψ _ * _ + ψ _ * _ = 0 at h
  rw [map_mul ψ, map_mul ψ, map_mul ψ, map_mul ψ, map_mul ψ, map_mul ψ, map_mul ψ, map_mul ψ, map_mul ψ, ← bil_map ψ, ← bil_map ψ, ← bil_map ψ] at h
  have hd : ψ M.det ≠ 0 := (map_ne_zero ψ).2 (left_ne_zero_of_mul n1)
  set N := M.map ψ
  have hN : N.IsSymm := by ext i j; simp [N, hM.apply i j]
  have o12 : bil N (ψ ∘ u₁) (ψ ∘ u₂) = 0 := by rw [bil_map, h12, map_zero]
  have o13 : bil N (ψ ∘ u₁) (ψ ∘ u₃) = 0 := by rw [bil_map, h13, map_zero]
  have o23 : bil N (ψ ∘ u₂) (ψ ∘ u₃) = 0 := by rw [bil_map, h23, map_zero]
  have q1 : bil N (ψ ∘ u₁) (ψ ∘ u₁) ≠ 0 := by
    rw [bil_map]; exact (map_ne_zero ψ).2 (right_ne_zero_of_mul n1)
  have q2 : bil N (ψ ∘ u₂) (ψ ∘ u₂) ≠ 0 := by
    rw [bil_map]; exact (map_ne_zero ψ).2 (right_ne_zero_of_mul n2)
  have q3 : bil N (ψ ∘ u₃) (ψ ∘ u₃) ≠ 0 := by
    rw [bil_map]; exact (map_ne_zero ψ).2 (right_ne_zero_of_mul n3)
  -- the isotropic vector
  let w := (x * ψ t1) • (ψ ∘ u₁) + (y * ψ t2) • (ψ ∘ u₂) + (z * ψ t3) • (ψ ∘ u₃)
  have hw : w = 0 := by
    apply ha
    simp only [w, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, o12, o13, o23,
      bil_comm hN (ψ ∘ u₂) (ψ ∘ u₁), bil_comm hN (ψ ∘ u₃) (ψ ∘ u₁), bil_comm hN (ψ ∘ u₃) (ψ ∘ u₂)]
    apply (mul_right_injective₀ hd)
    linear_combination h
  have c1 : bil N (ψ ∘ u₁) w = 0 := by rw [hw, bil_zero_right]
  have c2 : bil N (ψ ∘ u₂) w = 0 := by rw [hw, bil_zero_right]
  have c3 : bil N (ψ ∘ u₃) w = 0 := by rw [hw, bil_zero_right]
  simp only [w, bil_add_right, bil_smul_right, o12, o13, o23, bil_comm hN (ψ ∘ u₂) (ψ ∘ u₁),
    bil_comm hN (ψ ∘ u₃) (ψ ∘ u₁), bil_comm hN (ψ ∘ u₃) (ψ ∘ u₂), mul_zero, add_zero, zero_add,
    mul_eq_zero, q1, q2, q3, or_false, (map_ne_zero ψ).2 ht1, (map_ne_zero ψ).2 ht2,
    (map_ne_zero ψ).2 ht3] at c1 c2 c3
  exact hne ⟨c1, c2, c3⟩

end Completion

end Fields
