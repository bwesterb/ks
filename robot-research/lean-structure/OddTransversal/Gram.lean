import OddTransversal.Roots
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Section 1 of 070: Cauchy-Schwarz over the ring of entries

First for any commutative ring `R` and any finite set of labels `X`: `W : Matrix X (Fin 3) R` the coordinates (in the text `V`), `G = W * Wᵀ`, and a base `B : Fin 3 → X` is a triple of labels
whose rows are orthonormal: `G (B i) (B j)` is 1 for `i = j` and 0 otherwise.  Then for unit vectors in real space, where everything lies in `ℤ[G]`.
-/

open scoped InnerProductSpace
open TriangleRules Matrix

namespace OddTransversal

section Ring
variable {R X : Type*} [CommRing R] [Fintype X] {W : Matrix X (Fin 3) R}

/-- `B` is a base of the matrix `G`: a triple of labels on which `G` is the identity. -/
def IsBasis (G : Matrix X X R) (B : Fin 3 → X) : Prop := G.submatrix B B = 1

/-- **The base identity** `G[:,B] G[B,:] = G`. -/
theorem base_identity {B : Fin 3 → X} (hB : IsBasis (W * Wᵀ) B) : (W * Wᵀ).submatrix id B * (W * Wᵀ).submatrix B id = W * Wᵀ := by
  have o : W.submatrix B id * (W.submatrix B id)ᵀ = 1 := hB
  have o' : (W.submatrix B id)ᵀ * W.submatrix B id = 1 := mul_eq_one_comm.1 o
  have e1 : (W * Wᵀ).submatrix id B = W * (W.submatrix B id)ᵀ := rfl
  have e2 : (W * Wᵀ).submatrix B id = W.submatrix B id * Wᵀ := rfl
  rw [e1, e2, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Wᵀ, o', Matrix.one_mul]

/-- **Cauchy-Schwarz with three squares in the ring**: `(sᵀGs)(tᵀGt) - (sᵀGt)² = ∑_{i<j} (aᵢbⱼ - aⱼbᵢ)²` with `a = Wᵀs`, `b = Wᵀt`. -/
theorem cauchy_schwarz (s t : X → R) : let a := Wᵀ *ᵥ s; let b := Wᵀ *ᵥ t
    (s ⬝ᵥ (W * Wᵀ) *ᵥ s) * (t ⬝ᵥ (W * Wᵀ) *ᵥ t) - (s ⬝ᵥ (W * Wᵀ) *ᵥ t) ^ 2 = (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 := by
  intro a b
  have e : ∀ s t : X → R, s ⬝ᵥ (W * Wᵀ) *ᵥ t = (Wᵀ *ᵥ s) ⬝ᵥ (Wᵀ *ᵥ t) := fun s t => by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [e, e, e]
  simp only [dotProduct, Fin.sum_univ_three, a, b]
  ring

/-- **The quotient by the kernel is free of rank three**, isometric to `R³` by `Wᵀ`; the inverse takes the standard basis vectors to the classes of the labels of the base. -/
theorem quotient_free [DecidableEq X] {B : Fin 3 → X} (hW : W.submatrix B id = 1) :
    ∃ e : ((X → R) ⧸ LinearMap.ker (W * Wᵀ).mulVecLin) ≃ₗ[R] (Fin 3 → R), (∀ s, e (Submodule.Quotient.mk s) = Wᵀ *ᵥ s) ∧
      (∀ s t, e (Submodule.Quotient.mk s) ⬝ᵥ e (Submodule.Quotient.mk t) = s ⬝ᵥ (W * Wᵀ) *ᵥ t) ∧ ∀ i, e.symm (Pi.single i 1) = Submodule.Quotient.mk (Pi.single (B i) 1) := by
  have row : ∀ i j, W (B i) j = (1 : Matrix (Fin 3) (Fin 3) R) i j := fun i j => congrFun (congrFun hW i) j
  have ker : LinearMap.ker (W * Wᵀ).mulVecLin = LinearMap.ker Wᵀ.mulVecLin := by
    ext s
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      ext i
      have := congrFun h (B i)
      rw [← Matrix.mulVec_mulVec] at this
      have k : (W *ᵥ (Wᵀ *ᵥ s)) (B i) = (Wᵀ *ᵥ s) i := by
        show ∑ j, W (B i) j * (Wᵀ *ᵥ s) j = _
        simp [row, Matrix.one_apply]
      rwa [k] at this
    · intro h; rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have std : ∀ i, Wᵀ *ᵥ (Pi.single (B i) 1) = Pi.single i 1 := fun i => by
    ext j
    rw [Matrix.mulVec_single_one]
    show W (B i) j = _
    rw [row, Matrix.one_apply, Pi.single_apply]
    simp only [eq_comm]
  have sur : Function.Surjective Wᵀ.mulVecLin := fun a => by
    refine ⟨∑ i, a i • Pi.single (B i) 1, ?_⟩
    rw [map_sum]
    simp only [map_smul, Matrix.mulVecLin_apply, std]
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  let e := (Submodule.quotEquivOfEq _ _ ker).trans (Wᵀ.mulVecLin.quotKerEquivOfSurjective sur)
  have he : ∀ s, e (Submodule.Quotient.mk s) = Wᵀ *ᵥ s := fun s => rfl
  refine ⟨e, he, fun s t => ?_, fun i => ?_⟩
  · rw [he, he, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec s, ← Matrix.mulVec_transpose]
  · rw [LinearEquiv.symm_apply_eq, he, std]

variable {ι : Type*} [Fintype ι] [DecidableEq X]

/-- `r x`: the number of occurrences of the label `x` in a list of bases. -/
def occ (B : ι → Fin 3 → X) (x : X) : ℕ := (Finset.univ.filter fun p : ι × Fin 3 => B p.1 p.2 = x).card

/-- **The sum of the base identities**: `G diag(r) G = T G`, `T` the number of bases in the list (repetitions allowed). -/
theorem sum_identity (B : ι → Fin 3 → X) (hB : ∀ l, IsBasis (W * Wᵀ) (B l)) :
    (W * Wᵀ) * Matrix.diagonal (fun x => (occ B x : R)) * (W * Wᵀ) = (Fintype.card ι : R) • (W * Wᵀ) := by
  ext x y
  generalize hG : W * Wᵀ = G at *
  have one : ∀ l, ∑ i, G x (B l i) * G (B l i) y = G x y := fun l => by
    subst hG; exact congrFun (congrFun (base_identity (hB l)) x) y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  calc ∑ z, (G * Matrix.diagonal fun x => (occ B x : R)) x z * G z y = ∑ z, (occ B z : R) * (G x z * G z y) :=
        Finset.sum_congr rfl fun z _ => by rw [Matrix.mul_diagonal]; ring
    _ = ∑ z, ∑ p : ι × Fin 3, if B p.1 p.2 = z then G x z * G z y else 0 := Finset.sum_congr rfl fun z _ => by
        rw [occ, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ p : ι × Fin 3, G x (B p.1 p.2) * G (B p.1 p.2) y := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => by simp
    _ = ∑ l, ∑ i, G x (B l i) * G (B l i) y := Fintype.sum_prod_type _
    _ = _ := by simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Ring

/-! ### Real numbers -/

section Real
variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] {W : Matrix X (Fin 3) ℝ}

/-- **Over the real numbers** `√(r x r y) G x y / T` is an orthogonal projection of rank three, if the list is not empty. -/
theorem projection [Nonempty ι] (B : ι → Fin 3 → X) (hB : ∀ l, IsBasis (W * Wᵀ) (B l)) :
    let P : Matrix X X ℝ := Matrix.of fun x y => √(occ B x * occ B y) * (W * Wᵀ) x y / Fintype.card ι
    P * P = P ∧ Pᵀ = P ∧ P.rank = 3 := by
  intro P
  have T0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let D : Matrix X X ℝ := Matrix.diagonal fun x => √(occ B x)
  let U : Matrix X (Fin 3) ℝ := (√(Fintype.card ι))⁻¹ • (D * W)
  have sT : (√(Fintype.card ι))⁻¹ * (√(Fintype.card ι))⁻¹ = ((Fintype.card ι : ℝ))⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt T0.le]
  have PU : P = U * Uᵀ := by
    have : U * Uᵀ = ((Fintype.card ι : ℝ))⁻¹ • (D * (W * Wᵀ) * D) := by
      simp only [U, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sT, Matrix.transpose_mul, D, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [this]
    ext x y
    rw [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    show √(occ B x * occ B y) * (W * Wᵀ) x y / Fintype.card ι = _
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  have DD : D * D = Matrix.diagonal fun x => (occ B x : ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext x; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  -- `Wᵀ diag(r) W = T`: multiply the sum identity by the rows of one base
  have key : Wᵀ * (D * D) * W = (Fintype.card ι : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    obtain ⟨l⟩ := ‹Nonempty ι›
    let C := W.submatrix (B l) id
    have o : C * Cᵀ = 1 := hB l
    have o' : Cᵀ * C = 1 := mul_eq_one_comm.1 o
    have s := sum_identity B hB
    have s' : C * (Wᵀ * (D * D) * W) * Cᵀ = (Fintype.card ι : ℝ) • (C * Cᵀ) := by
      have := congrArg (fun M : Matrix X X ℝ => M.submatrix (B l) (B l)) s
      rw [← DD] at this
      have l1 : ((W * Wᵀ) * (D * D) * (W * Wᵀ)).submatrix (B l) (B l) = C * (Wᵀ * (D * D) * W) * Cᵀ := by
        rw [show (W * Wᵀ) * (D * D) * (W * Wᵀ) = W * (Wᵀ * (D * D) * W) * Wᵀ by simp only [Matrix.mul_assoc]]; rfl
      rw [← l1]; exact this
    calc Wᵀ * (D * D) * W = Cᵀ * (C * (Wᵀ * (D * D) * W) * Cᵀ) * C := by
          rw [show Cᵀ * (C * (Wᵀ * (D * D) * W) * Cᵀ) * C = (Cᵀ * C) * (Wᵀ * (D * D) * W) * (Cᵀ * C) by simp only [Matrix.mul_assoc], o', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [s', o, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, o']
  have UU : Uᵀ * U = 1 := by
    have : Uᵀ * U = ((Fintype.card ι : ℝ))⁻¹ • (Wᵀ * (D * D) * W) := by
      simp only [U, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sT, Matrix.transpose_mul, D, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [this, key, smul_smul, inv_mul_cancel₀ T0.ne', one_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [PU, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, UU, Matrix.one_mul]
  · rw [PU, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [PU, Matrix.rank_self_mul_transpose, ← Matrix.rank_transpose_mul_self, UU, Matrix.rank_one]; simp

end Real

/-! ### Rays -/

/-- **Rays**: unit vectors `x` with a base `B`.  Over the ring `R = ℤ[G]` generated by the inner products there is a matrix `W` with three columns, `W[B,:] = 1` and `W Wᵀ = G`; its entry
at `v`, `i` is `x v · x (B i)`.  So everything above holds over `ℤ[G]`, and after every change of ring. -/
theorem rays_ring {V : Type} [Fintype V] (x : V → E) {B : Fin 3 → V} (hB : Orthonormal ℝ (x ∘ B)) :
    let R := Subring.closure {r : ℝ | ∃ v w, r = ⟪x v, x w⟫_ℝ}
    ∃ W : Matrix V (Fin 3) R, (∀ v i, (W v i : ℝ) = ⟪x v, x (B i)⟫_ℝ) ∧ W.submatrix B id = 1 ∧ ∀ v w, (((W * Wᵀ) v w : R) : ℝ) = ⟪x v, x w⟫_ℝ := by
  intro R
  refine ⟨Matrix.of fun v i => ⟨⟪x v, x (B i)⟫_ℝ, Subring.subset_closure ⟨_, _, rfl⟩⟩, fun v i => rfl, ?_, fun v w => ?_⟩
  · ext i j
    show ⟪x (B i), x (B j)⟫_ℝ = _
    rw [show ⟪x (B i), x (B j)⟫_ℝ = if i = j then 1 else 0 from orthonormal_iff_ite.1 hB i j, Matrix.one_apply]
    split_ifs <;> simp
  · rw [Matrix.mul_apply]
    push_cast
    rw [SignField.expand hB (x v) (x w)]
    exact Finset.sum_congr rfl fun i _ => by show ⟪x v, x (B i)⟫_ℝ * ⟪x w, x (B i)⟫_ℝ = _; rw [real_inner_comm, real_inner_comm (x (B i)) (x w)]; rfl

end OddTransversal
