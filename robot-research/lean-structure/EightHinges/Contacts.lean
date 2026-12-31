import Hinges.Main
import ThreeContacts.Fields
import Mathlib.RingTheory.Derivation.Basic

/-! # Three right angles between two blocks (072, applied in section 3 of 079b) -/

open Matrix Hinges

namespace EightHinges

section constants
variable (L : Subfield ℝ) (D : Derivation ℤ L L)

/-- The constants of `D`, as a subfield of `L`. -/
noncomputable def constants : Subfield L where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    have ha : D a = 0 := ha
    have hb : D b = 0 := hb
    change D (a * b) = 0
    rw [Derivation.leibniz, ha, hb]; simp
  one_mem' := by change D 1 = 0; simp
  add_mem' {a b} ha hb := by
    have ha : D a = 0 := ha
    have hb : D b = 0 := hb
    change D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  neg_mem' {a} ha := by
    have ha : D a = 0 := ha
    change D (-a) = 0
    rw [map_neg, ha, neg_zero]
  inv_mem' a ha := by
    have ha : D a = 0 := ha
    change D a⁻¹ = 0
    rw [Derivation.leibniz_inv, ha, smul_zero]

/-- The constants, as real numbers. -/
noncomputable def realConstants : Subfield ℝ := (constants L D).map L.subtype

variable {L D}

theorem mem_realConstants {a : L} (h : D a = 0) : (a : ℝ) ∈ realConstants L D := ⟨a, h, rfl⟩

/-- `D` as a derivation over its constants. -/
noncomputable def overConstants : Derivation (constants L D) L L where
  toFun := D
  map_add' := D.map_add
  map_smul' c a := by
    have hc : D (c : L) = 0 := c.2
    change D ((c : L) * a) = (c : L) * D a
    rw [Derivation.leibniz, hc]; simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- **An element that is algebraic over the constants is constant.** -/
theorem const_of_algebraic {a : L} (h : IsAlgebraic (realConstants L D) (a : ℝ)) : D a = 0 := by
  have h' : IsAlgebraic (constants L D) a := by
    let e : constants L D →+* realConstants L D :=
      (L.subtype.comp (constants L D).subtype).codRestrict (realConstants L D) fun c => ⟨c, c.2, rfl⟩
    refine IsAlgebraic.of_ringHom_of_comp_eq (f := e) (g := L.subtype) h ?_ L.subtype.injective rfl
    rintro ⟨_, c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩
  have hi := h'.isIntegral
  have k : overConstants (D := D) (Polynomial.aeval a (minpoly (constants L D) a)) = 0 := by rw [minpoly.aeval, map_zero]
  rw [Derivation.map_aeval] at k
  have s := (minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval _ a)
  exact (smul_eq_zero.1 k).resolve_left s

end constants

variable {V : Type} {L : Subfield ℝ} {x : V → Fin 3 → L} {D : Derivation ℤ L L}

/-- The frame of an edge `e e'`: rows `e`, `e'`, `e × e'`. -/
noncomputable def rows (a b : Fin 3 → L) : Matrix (Fin 3) (Fin 3) L := ![a, b, a ⨯₃ b]

theorem rows_dot {a b : Fin 3 → L} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) (v w : Fin 3 → L) :
    (rows a b *ᵥ v) ⬝ᵥ (rows a b *ᵥ w) = v ⬝ᵥ w := by
  have f := frame ha hb hab w
  have r : ∀ v, rows a b *ᵥ v = ![a ⬝ᵥ v, b ⬝ᵥ v, (a ⨯₃ b) ⬝ᵥ v] := fun v => by ext i; fin_cases i <;> rfl
  conv_rhs => rw [f]
  rw [r, r]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm v a, dotProduct_comm v b, dotProduct_comm v (a ⨯₃ b), dotProduct_comm w a, dotProduct_comm w b, dotProduct_comm w (a ⨯₃ b)]
  rw [dotProduct, Fin.sum_univ_three]
  simp; ring

theorem rows_rot {a b : Fin 3 → L} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) : rows a b * (rows a b)ᵀ = 1 := by
  have hc : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = 1 := by rw [cross_norm, ha, hb, hab]; ring
  have h1 : (a ⨯₃ b) ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact dot_self_cross _ _
  have h2 : (a ⨯₃ b) ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact dot_cross_self _ _
  have k : ∀ i j, (rows a b * (rows a b)ᵀ) i j = rows a b i ⬝ᵥ rows a b j := fun i j => rfl
  ext i j
  rw [k]
  fin_cases i <;> fin_cases j <;>
    simp [rows, ha, hb, hab, hc, h1, h2, dotProduct_comm b a, Matrix.one_apply]

/-- Every row of the frame moves with the block. -/
theorem rows_move {a b p : Fin 3 → L} (ha : Dv D a = p ⨯₃ a) (hb : Dv D b = p ⨯₃ b) (i : Fin 3) : Dv D (rows a b i) = p ⨯₃ rows a b i := by
  fin_cases i
  exacts [ha, hb, rot_cross ha hb]

/-- **Three right angles between two blocks, at three different rays on each side: the blocks have the same velocity.** -/
theorem contacts (hu : UnitRays x) (hd : Distinct x) {A B : Fin 3 → L} (nA : (Block x D A).Nonempty) (nB : (Block x D B).Nonempty)
    {a b : Fin 3 → V} (ha : ∀ i, a i ∈ Block x D A) (hb : ∀ i, b i ∈ Block x D B) (ia : Function.Injective a) (ib : Function.Injective b)
    (o : ∀ i, x (a i) ⬝ᵥ x (b i) = 0) : A = B := by
  obtain ⟨e, e', he, ee⟩ := nA
  obtain ⟨g, g', hg, eg⟩ := nB
  have me := vel_spec (D := D) hu he
  have mg := vel_spec (D := D) hu hg
  rw [ee] at me
  rw [eg] at mg
  set M := rows (x e) (x e') with hM
  set N := rows (x g) (x g') with hN
  have MM := rows_rot (hu e) (hu e') he.2
  have NN := rows_rot (hu g) (hu g') hg.2
  rw [← hM] at MM
  rw [← hN] at NN
  have NN' : Nᵀ * N = 1 := mul_eq_one_comm.1 NN
  have MM' : Mᵀ * M = 1 := mul_eq_one_comm.1 MM
  -- the coordinates of the marks in the two frames are constants
  have ca : ∀ i k, D ((M *ᵥ x (a i)) k) = 0 := fun i k => D_dot_rot D (rows_move me.1 me.2 k) (block_rot hu (ha i))
  have cb : ∀ i k, D ((N *ᵥ x (b i)) k) = 0 := fun i k => D_dot_rot D (rows_move mg.1 mg.2 k) (block_rot hu (hb i))
  set T := M * Nᵀ with hT
  have TT : Tᵀ * T = 1 := by
    rw [hT, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, MM', Matrix.one_mul, NN]
  have TT' : T * Tᵀ = 1 := mul_eq_one_comm.1 TT
  have oT : ∀ i, (M *ᵥ x (a i)) ⬝ᵥ (T *ᵥ (N *ᵥ x (b i))) = 0 := fun i => by
    rw [hT, mulVec_mulVec, Matrix.mul_assoc, NN', Matrix.mul_one, hM, rows_dot (hu e) (hu e') he.2]; exact o i
  let K := realConstants L D
  let a' : Fin 3 → Fin 3 → K := fun i k => ⟨((M *ᵥ x (a i)) k : L), mem_realConstants (ca i k)⟩
  let b' : Fin 3 → Fin 3 → K := fun i k => ⟨((N *ᵥ x (b i)) k : L), mem_realConstants (cb i k)⟩
  -- different rays keep different coordinates
  have diff : ∀ {a b : Fin 3 → L}, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → a ⬝ᵥ b = 0 → ∀ {u w : V}, u ≠ w →
      ThreeContacts.Different (fun k => (((rows a b *ᵥ x u) k : L) : ℝ)) fun k => (((rows a b *ᵥ x w) k : L) : ℝ) := by
    intro a b h1 h2 h3 u w ne
    have n0 : ∀ u, (fun k => (((rows a b *ᵥ x u) k : L) : ℝ)) ≠ 0 := fun u e => by
      have : rows a b *ᵥ x u = 0 := by ext k; simpa using congrFun e k
      have k := rows_dot h1 h2 h3 (x u) (x u)
      rw [this, hu u] at k; simp at k
    refine ⟨n0 u, n0 w, fun r e => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, (rows a b *ᵥ x u) k ≠ 0 := by
      by_contra h; push Not at h
      exact n0 u (by ext k; simp [h k])
    have hr : r = (((rows a b *ᵥ x w) k / (rows a b *ᵥ x u) k : L) : ℝ) := by
      have := congrFun e k
      simp only [Pi.smul_apply, smul_eq_mul] at this
      push_cast
      rw [eq_div_iff (by simpa using hk)]; exact this.symm
    set s : L := (rows a b *ᵥ x w) k / (rows a b *ᵥ x u) k
    have e2 : rows a b *ᵥ (x w - s • x u) = 0 := by
      ext j
      have := congrFun e j
      rw [hr] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [mulVec_sub, mulVec_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      push_cast
      rw [this]; ring
    have e3 := rows_dot h1 h2 h3 (x w - s • x u) (x w - s • x u)
    rw [e2, zero_dotProduct] at e3
    have e4 := sub_eq_zero.1 (eq_zero_of_dot_self e3.symm)
    exact hd u w ne (by rw [e4, map_smul, cross_self, smul_zero])
  have one : ThreeContacts.rm K (1 : Matrix (Fin 3) (Fin 3) K) = 1 := by
    ext i j; by_cases h : i = j <;> simp [ThreeContacts.rm, Matrix.one_apply, h]
  -- the entries of `T` are constant
  have cT : ∀ i j, D (T i j) = 0 := by
    obtain ⟨n, hn⟩ : ∃ n, T 0 n ≠ 0 := by
      by_contra h; push Not at h
      have := congrFun (congrFun TT' 0) 0
      simp [mul_apply, Fin.sum_univ_three, h] at this
    set t := T 0 n with ht
    have t0 : (t : ℝ) ≠ 0 := by simpa using hn
    let R : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ((T i j / t : L) : ℝ)
    have hR : R = (t : ℝ)⁻¹ • L.subtype.mapMatrix T := by
      ext i j; simp [R, div_eq_inv_mul]
    have fd := (ThreeContacts.field_degree (K := K) (G := 1) (G' := 1) (by rw [one]; exact PosDef.one) (by rw [one]; exact PosDef.one)
      (a := a') (b := b') (fun i j ij => diff (hu e) (hu e') he.2 (ia.ne ij)) (fun i j ij => diff (hu g) (hu g') hg.2 (ib.ne ij))
      (T := R) (m := 0) (n := n) (by simp only [R]; rw [← ht, div_self hn]; simp) (μ := (t : ℝ)⁻¹ * (t : ℝ)⁻¹) (by positivity) (by
        rw [one, Matrix.mul_one, hR]
        have k : (L.subtype.mapMatrix T)ᵀ * L.subtype.mapMatrix T = 1 := by
          have := congrArg L.subtype.mapMatrix TT
          rwa [map_mul, map_one] at this
        rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, k, smul_smul]) (fun i => by
        rw [one, Matrix.one_mul, hR]
        have k := congrArg (fun a : L => (a : ℝ)) (oT i)
        have : ThreeContacts.rv K (a' i) ⬝ᵥ (((t : ℝ)⁻¹ • L.subtype.mapMatrix T) *ᵥ ThreeContacts.rv K (b' i)) =
            (t : ℝ)⁻¹ * (((M *ᵥ x (a i)) ⬝ᵥ (T *ᵥ (N *ᵥ x (b i))) : L) : ℝ) := by
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
          congr 1
        rw [this, oT i]; simp)).1
    have alg : ∀ i j, D (T i j / t) = 0 := fun i j => by
      apply const_of_algebraic
      have mem : R i j ∈ IntermediateField.adjoin K (Set.range fun p : Fin 3 × Fin 3 => R p.1 p.2) :=
        IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩
      have := Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨R i j, mem⟩ : IntermediateField.adjoin K (Set.range fun p : Fin 3 × Fin 3 => R p.1 p.2))
      exact this.algebraMap
    have ct : D t = 0 := by
      have s1 := congrFun (congrFun TT' 0) 0
      simp only [mul_apply, transpose_apply, Fin.sum_univ_three, one_apply_eq] at s1
      set S : L := T 0 0 / t * (T 0 0 / t) + T 0 1 / t * (T 0 1 / t) + T 0 2 / t * (T 0 2 / t) with hS
      have s2 : (t * t) * S = 1 := by rw [hS, ← s1]; field_simp
      have dS : D S = 0 := by rw [hS]; simp [Derivation.leibniz, alg]
      have S0 : S ≠ 0 := by rintro h; rw [h, mul_zero] at s2; exact zero_ne_one s2
      have := congrArg D s2
      rw [Derivation.leibniz, dS, smul_zero, zero_add, Derivation.leibniz] at this
      simp only [smul_eq_mul, Derivation.map_one_eq_zero] at this
      have h2 := (mul_eq_zero.1 this).resolve_left S0
      have h3 : (2 * t) * D t = 0 := by linear_combination h2
      exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero hn)
    intro i j
    have : T i j = (T i j / t) * t := (div_mul_cancel₀ _ hn).symm
    rw [this, Derivation.leibniz, ct, alg]; simp
  -- so the relative velocity is zero
  have rel : ∀ i j, (B - A) ⬝ᵥ (M i ⨯₃ N j) = 0 := fun i j => by
    have h := cT i j
    have k : T i j = M i ⬝ᵥ N j := rfl
    rw [k, D_dot, rows_move me.1 me.2 i, rows_move mg.1 mg.2 j, cross_dot A (rows (x e) (x e') i), dot_cross B (rows (x e) (x e') i)] at h
    rw [sub_dotProduct]; rw [← hM, ← hN] at h; linear_combination -h
  have zero : ∀ i, (B - A) ⨯₃ M i = 0 := fun i => by
    refine eq_zero_of_perp (a := x g) (b := x g') ?_ ?_ ?_ (adj_cross hu hg)
    · rw [cross_dot]; exact rel i 0
    · rw [cross_dot]; exact rel i 1
    · rw [cross_dot]; exact rel i 2
  exact (sub_eq_zero.1 (eq_zero_of_cross (zero 0) (zero 1) (adj_cross hu he))).symm

end EightHinges
