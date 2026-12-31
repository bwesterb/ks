import Specialize.Table
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Ring maps extend to square roots; tables of rank three -/

namespace Specialize

/-- **A ring map to `ℂ` extends to every integral extension.**  (Section 1: "this uses only adjoining square roots".) -/
theorem extend {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    (hi : Function.Injective (algebraMap R S)) (φ : R →+* ℂ) : ∃ ψ : S →+* ℂ, ∀ a, ψ (algebraMap R S a) = φ a := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, hQ, hP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := S) (RingHom.ker φ)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hi]; exact bot_le)
  let φ' : R ⧸ Q.under R →+* ℂ := Ideal.Quotient.lift _ φ (fun a ha => by rw [hP] at ha; exact ha)
  have inj : Function.Injective φ' := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, hP]; exact ha
  let : Algebra (R ⧸ Q.under R) ℂ := φ'.toAlgebra
  have : FaithfulSMul (R ⧸ Q.under R) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have : FaithfulSMul (R ⧸ Q.under R) (S ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.algebraMap_quotient_injective
  let l : S ⧸ Q →ₐ[R ⧸ Q.under R] ℂ := IsAlgClosed.lift
  refine ⟨l.toRingHom.comp (Ideal.Quotient.mk Q), fun a => ?_⟩
  exact l.commutes (Ideal.Quotient.mk (Q.under R) a)

variable {V : Type}

/-- Inner products (bilinear, no conjugates) of unit vectors of `ℂ³` form a table. -/
theorem table_of_vectors {H : V → V → ℂ} (u : V → Fin 3 → ℂ) (h : ∀ v w, H v w = ∑ i, u v i * u w i) (h1 : ∀ v, H v v = 1) :
    Table H where
  symm v w := by rw [h, h]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  diag := h1
  rep b hb v w := by
    let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i => u (b i)
    have h2 : M * M.transpose = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      change ∑ k, u (b i) k * u (b j) k = _
      rw [← h]
      split_ifs with e
      · rw [e, h1]
      · exact hb i j e
    have h3 : ∀ j k, ∑ i, u (b i) j * u (b i) k = if j = k then 1 else 0 := fun j k => by
      have h2' : M.transpose * M = 1 := mul_eq_one_comm.1 h2
      have := congrFun (congrFun h2' j) k
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      exact this
    simp only [h, Fin.sum_univ_three] at h3 ⊢
    have a := h3 0 0; have b' := h3 1 1; have c := h3 2 2; have d := h3 0 1; have e := h3 0 2; have f := h3 1 2
    simp only [reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide] at a b' c d e f
    linear_combination (-(u v 0 * u w 0)) * a - (u v 1 * u w 1) * b' - (u v 2 * u w 2) * c - (u v 0 * u w 1 + u v 1 * u w 0) * d
      - (u v 0 * u w 2 + u v 2 * u w 0) * e - (u v 1 * u w 2 + u v 2 * u w 1) * f

/-- A symmetric matrix of rank at most three with diagonal 1 is a table. -/
theorem table_of_rank [Fintype V] {H : Matrix V V ℂ} (hs : H.IsSymm) (h1 : ∀ v, H v v = 1) (hr : H.rank ≤ 3) :
    Table fun v w => H v w where
  symm v w := hs.apply w v
  diag := h1
  rep b hb v w := by
    classical
    have val : ∀ i j, H (b i) (b j) = if i = j then 1 else 0 := fun i j => by
      split_ifs with e
      · rw [e, h1]
      · exact hb i j e
    have li : LinearIndependent ℂ fun i => H.col (b i) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have := congrFun hg (b i)
      simpa [Finset.sum_apply, Matrix.col_apply, val] using this
    have le : Submodule.span ℂ (Set.range fun i => H.col (b i)) ≤ Submodule.span ℂ (Set.range H.col) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩)
    have eq := Submodule.eq_of_le_of_finrank_le le (by
      rw [← Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card li]; simpa using hr)
    have mem : H.col w ∈ Submodule.span ℂ (Set.range fun i => H.col (b i)) := by
      rw [eq]; exact Submodule.subset_span ⟨w, rfl⟩
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 mem
    have gi : ∀ i, g i = H w (b i) := fun i => by
      have := congrFun hg (b i)
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, val, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
      rw [this]; exact hs.apply w (b i)
    have := congrFun hg v
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, gi] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Specialize
