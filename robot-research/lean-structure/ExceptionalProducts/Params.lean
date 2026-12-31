import ExceptionalProducts.Main
import CosineField.Statement
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
/-!
# Section 4: the number of independent parameters
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-! ### Multiplicative rank -/

/-- The **multiplicative rank** of the absolute coordinate ratios: the dimension over `ℚ` of the space spanned by their logarithms. -/
noncomputable def multRank (x : V → E) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ {r : ℝ | ∃ v i j, co b (x v) i ≠ 0 ∧ co b (x v) j ≠ 0 ∧ r = Real.logb 2 |co b (x v) i / co b (x v) j|})

/-- With relation (1) the `2k + 1` logarithms span a space of dimension at most `2k`. -/
theorem splitSpan_rank {A : Set ℝ} (h01 : ∀ a ∈ A, 0 < a ∧ a < 1) (h : Relation A) :
    FiniteDimensional ℚ (splitSpan A) ∧ Module.finrank ℚ (splitSpan A) ≤ 2 * A.ncard := by
  classical
  obtain ⟨hA, p, q, s, h1, h2, a0, ha0, pq⟩ := h.nontrivial
  have : Fintype A := hA.fintype
  have fd : FiniteDimensional ℚ (splitSpan A) := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  refine ⟨fd, ?_⟩
  have card : Fintype.card (Option (A × Bool)) = 2 * A.ncard + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Set.ncard_eq_toFinset_card', Set.toFinset_card]; ring
  have le : Module.finrank ℚ (splitSpan A) ≤ 2 * A.ncard + 1 := by rw [← card]; exact finrank_range_le_card (rhs A)
  refine Nat.lt_succ_iff.1 (lt_of_le_of_ne le fun e => ?_)
  have li : LinearIndependent ℚ (rhs A) := linearIndependent_iff_card_eq_finrank_span.2 (by rw [card]; exact e.symm)
  have li := Fintype.linearIndependent_iff.1 li
  let z : Option (A × Bool) → ℤ := fun c => match c with
    | none => s
    | some (a, false) => p a
    | some (a, true) => q a
  have key := sum_rhs hA z (rhs A) p q (fun _ => rfl) (fun _ => rfl) (Real.logb 2) (fun a => Real.logb 2 (1 - a)) (fun _ => rfl) (fun _ => rfl)
  rw [(prod_iff (fun a ha => h01 a (hA.mem_toFinset.1 ha)) p q s).1 h1] at key
  have := li (fun c => z c) (by
    simp only [Rat.smul_def, Rat.cast_intCast]; rw [key, rhs]; simp [z])
  rcases pq with k | k
  · exact k (by exact_mod_cast this (some (⟨a0, ha0⟩, false)))
  · exact k (by exact_mod_cast this (some (⟨a0, ha0⟩, true)))

/-- **Rank at most `2k`** for a stiff system with relation (1). -/
theorem multRank_le [Finite V] (S : Stiff x) (h : Relation (Exc b x)) : multRank b x ≤ 2 * (Exc b x).ncard := by
  obtain ⟨fd, le⟩ := splitSpan_rank (fun a ha => by have := exc_range b ha; exact ⟨this.1, by linarith⟩) h
  refine le_trans ?_ le
  unfold multRank
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨v, i, j, hi, hj, rfl⟩
  exact ratio_mem_span b S v i j hi hj

/-! ### Algebraic dependence of the exceptional values -/

theorem zpow_split {r : ℝ} (h : r ≠ 0) (n : ℤ) : r ^ n = r ^ n.toNat / r ^ (-n).toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ h]; congr 1; omega

/-- **(1) is a nontrivial algebraic relation**: the exceptional values are not algebraically independent over `ℚ`. -/
theorem not_algInd {A : Set ℝ} (h01 : ∀ a ∈ A, 0 < a ∧ a < 1) (h : Relation A) : ¬AlgebraicIndependent ℚ ((↑) : A → ℝ) := by
  classical
  obtain ⟨hA, p, q, s, h1, h2⟩ := h
  have : Fintype A := hA.fintype
  intro ai
  -- both sides without negative exponents
  let P : MvPolynomial A ℚ := (∏ a : A, MvPolynomial.X a ^ (p a).toNat * (1 - MvPolynomial.X a) ^ (q a).toNat) * MvPolynomial.C (2 ^ (-s).toNat)
  let Q : MvPolynomial A ℚ := (∏ a : A, MvPolynomial.X a ^ (-p a).toNat * (1 - MvPolynomial.X a) ^ (-q a).toNat) * MvPolynomial.C (2 ^ s.toNat)
  -- for values `f a` in `(0,1)`: `P = Q` iff the product is `2^s`
  have ev : ∀ f : A → ℝ, (∀ a, 0 < f a ∧ f a < 1) → (MvPolynomial.aeval f P = MvPolynomial.aeval f Q ↔
      ∏ a : A, f a ^ p a * (1 - f a) ^ q a = 2 ^ s) := by
    intro f hf
    have f0 : ∀ a, f a ≠ 0 := fun a => (hf a).1.ne'
    have f1 : ∀ a, 1 - f a ≠ 0 := fun a => by have := (hf a).2; intro e; linarith
    have e1 : ∏ a : A, f a ^ p a * (1 - f a) ^ q a =
        (∏ a : A, f a ^ (p a).toNat * (1 - f a) ^ (q a).toNat) / ∏ a : A, f a ^ (-p a).toNat * (1 - f a) ^ (-q a).toNat := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun a _ => by rw [zpow_split (f0 a), zpow_split (f1 a)]; ring
    have n0 : ∏ a : A, f a ^ (-p a).toNat * (1 - f a) ^ (-q a).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a _ => mul_ne_zero (pow_ne_zero _ (f0 a)) (pow_ne_zero _ (f1 a))
    rw [e1, zpow_split two_ne_zero s, div_eq_div_iff n0 (by positivity)]
    simp only [P, Q, map_mul, map_prod, map_pow, map_sub, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simp only [map_ofNat]
    constructor <;> intro h <;> linarith
  have toF : ∀ G : ℝ → ℝ, ∏ a : A, G a = ∏ a ∈ hA.toFinset, G a := fun G =>
    (Finset.prod_subtype (p := fun a => a ∈ A) hA.toFinset (fun a => by simp) G).symm
  have PQ : P = Q := by
    apply ai
    exact (ev _ fun a => h01 a a.2).2 ((toF fun a => a ^ p a * (1 - a) ^ q a).trans h1)
  -- at 1/2 the two sides differ
  have h3 := (ev (fun _ => 1 / 2) fun _ => by norm_num).1 (by rw [PQ])
  rw [toF fun a => (1 / 2) ^ p a * (1 - 1 / 2) ^ q a] at h3
  have half : ∀ n : ℤ, ((1 : ℝ) / 2) ^ n = 2 ^ (-n) := fun n => by rw [one_div, inv_zpow, zpow_neg]
  have h4 : ∏ a ∈ hA.toFinset, ((1 : ℝ) / 2) ^ p a * (1 - 1 / 2) ^ q a = 2 ^ (-∑ a ∈ hA.toFinset, (p a + q a)) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Finset.sum_neg_distrib]
    have : ∀ F : Finset ℝ, ∏ a ∈ F, ((1 : ℝ) / 2) ^ p a * (1 / 2) ^ q a = 2 ^ (∑ a ∈ F, -(p a + q a)) := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | insert a F ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, half, half, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 1; ring
    exact this _
  rw [h4] at h3
  have := zpow_right_injective₀ (two_pos (α := ℝ)) (by norm_num) h3
  omega

/-! ### Transcendence degree -/

theorem coord_co (p : E) (i : Fin 3) : CosineField.coord b p i = co b p i := by
  unfold CosineField.coord co; rw [b.norm_eq_one, div_one, real_inner_comm]

/-- A positive real number with a rational combination of logarithms of algebraic numbers as logarithm is algebraic. -/
theorem alg_rpow {F : Type*} [CommRing F] [IsDomain F] [Algebra F ℝ] {r : ℝ} (h0 : 0 < r) (h : IsAlgebraic F r) (q : ℚ) : IsAlgebraic F (r ^ (q : ℝ)) := by
  have hd : 0 < q.den := q.pos
  refine IsAlgebraic.of_pow hd ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le,
    show (q : ℝ) * (q.den : ℕ) = ((q.num : ℤ) : ℝ) by exact_mod_cast Rat.mul_den_eq_num q, Real.rpow_intCast]
  rcases Int.eq_nat_or_neg q.num with ⟨n, e | e⟩ <;> rw [e]
  · rw [zpow_natCast]; exact h.pow n
  · rw [zpow_neg, zpow_natCast]; exact (h.pow n).inv

/-- All ratios are algebraic over the field of the exceptional values. -/
theorem ratio_algebraic [Finite V] (S : Stiff x) (v : V) (i j : Fin 3) (hi : co b (x v) i ≠ 0) (hj : co b (x v) j ≠ 0) :
    IsAlgebraic (Algebra.adjoin ℚ (Exc b x)) (co b (x v) i / co b (x v) j) := by
  obtain ⟨r, p, q, e⟩ := ratio_powers b S v i j hi hj
  have hA := exc_finite (x := x) b
  have : IsAlgebraic (Algebra.adjoin ℚ (Exc b x)) |co b (x v) i / co b (x v) j| := by
    rw [e]
    have ha : ∀ a ∈ Exc b x, IsAlgebraic (Algebra.adjoin ℚ (Exc b x)) a := fun a ha =>
      isAlgebraic_algebraMap (⟨a, Algebra.subset_adjoin ha⟩ : Algebra.adjoin ℚ (Exc b x))
    refine (alg_rpow two_pos (isAlgebraic_algebraMap (2 : Algebra.adjoin ℚ (Exc b x))) r).mul ?_
    refine Finset.prod_induction _ (IsAlgebraic (Algebra.adjoin ℚ (Exc b x))) (fun _ _ => IsAlgebraic.mul) isAlgebraic_one fun a m => ?_
    have m := hA.mem_toFinset.1 m
    have := exc_range b m
    exact (alg_rpow this.1 (ha a m) _).mul (alg_rpow (by linarith) (isAlgebraic_one.sub (ha a m)) _)
  rcases abs_choice (co b (x v) i / co b (x v) j) with h | h <;> rw [h] at this
  · exact this
  · simpa using this.neg

theorem trdeg_lt {A : Set ℝ} (hA : A.Finite) (dep : ¬AlgebraicIndependent ℚ ((↑) : A → ℝ)) (K : Subfield ℝ)
    (hK : ∀ r ∈ K, IsAlgebraic (Algebra.adjoin ℚ A) r) : Algebra.trdeg ℚ K < A.ncard := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  have hi : AlgebraicIndepOn ℚ id ((↑) '' s : Set ℝ) := by
    have := hs.1.map' (f := (algebraMap K ℝ).toRatAlgHom) (algebraMap K ℝ).injective
    exact (AlgebraicIndependent.image (s := s) (f := ((↑) : K → ℝ)) this)
  have h1 : ((↑) '' s : Set ℝ).encard ≤ (AlgebraicIndependent.matroid ℚ ℝ).eRk A := by
    rw [← Matroid.eRk_closure_eq]
    refine Matroid.Indep.encard_le_eRk_of_subset hi ?_
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨r, -, rfl⟩; exact hK r r.2
  have h2 : (AlgebraicIndependent.matroid ℚ ℝ).eRk A < A.encard := by
    refine lt_of_le_of_ne (Matroid.eRk_le_encard _ _) fun e => dep ?_
    exact (Matroid.indep_iff_eRk_eq_encard_of_finite hA).2 e
  have h3 := h1.trans_lt h2
  rw [Set.InjOn.encard_image Subtype.val_injective.injOn] at h3
  have fs : s.Finite := Set.finite_of_encard_le_coe (k := A.ncard) (by rw [hA.cast_ncard_eq]; exact h3.le)
  rw [← fs.cast_ncard_eq, ← hA.cast_ncard_eq] at h3
  rw [← hs.cardinalMk_eq_trdeg, ← Set.cast_ncard fs]
  exact_mod_cast h3

/-- **Transcendence degree of the coordinate field at most `k - 1`** for a stiff system with relation (1); the field `coordField x b` is
generated by all ratios of nonzero coordinates of one ray. -/
theorem trdeg_coordField [Finite V] (S : Stiff x) (h : Relation (Exc b x)) :
    Algebra.trdeg ℚ (CosineField.coordField x b) < (Exc b x).ncard := by
  refine trdeg_lt (exc_finite b) (not_algInd (fun a ha => by have := exc_range b ha; exact ⟨this.1, by linarith⟩) h) _ fun r hr => ?_
  refine Subfield.closure_induction ?_ isAlgebraic_one (fun _ _ _ _ => IsAlgebraic.add) (fun _ _ => IsAlgebraic.neg) (fun _ _ => IsAlgebraic.inv)
    (fun _ _ _ _ => IsAlgebraic.mul) hr
  rintro _ ⟨v, i, j, hi, hj, rfl⟩
  rw [coord_co] at hi hj ⊢; rw [coord_co]
  exact ratio_algebraic b S v i j hi hj

/-- **One exceptional value: all ratios are algebraic numbers.** -/
theorem algebraic_of_one [Finite V] (S : Stiff x) (h : Relation (Exc b x)) (h1 : (Exc b x).ncard = 1) :
    ∀ r ∈ CosineField.coordField x b, IsAlgebraic ℚ r := by
  have := trdeg_coordField b S h
  rw [h1, Nat.cast_one, Cardinal.lt_one_iff, trdeg_eq_zero_iff] at this
  intro r hr
  have := (this.isAlgebraic (⟨r, hr⟩ : CosineField.coordField x b)).algebraMap (A := ℝ)
  exact this

end ExceptionalProducts
