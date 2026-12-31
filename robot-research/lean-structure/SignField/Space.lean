import SignField.Statement
import SignField.Four

/-! # Unit vectors, Gram determinants, dual bases -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField

namespace SignField

variable {V : Type} {x : V → E} {S : Set V} {K L : Subfield ℝ}

/-- The inner product of the unit vectors. -/
noncomputable def g (x : V → E) (v w : V) : ℝ := ⟪‖x v‖⁻¹ • x v, ‖x w‖⁻¹ • x w⟫_ℝ

/-- The signed product with the unit vectors. -/
noncomputable def t (x : V → E) (i j k : V) : ℝ := g x i j * g x j k * g x k i

theorem g_comm (v w : V) : g x v w = g x w v := real_inner_comm _ _

theorem tri_eq (i j k : V) : tri (x i) (x j) (x k) = t x i j k := by
  simp only [tri, t, g, real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv, inv_pow]; ring

theorem g_sq (v w : V) : g x v w ^ 2 = cosSq (x v) (x w) := by
  simp only [cosSq, g, real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv, inv_pow]; ring

section
variable (h : Selection x S)
include h

theorem Selection.norm {v : V} (hv : v ∈ S) : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne_zero v hv)

theorem Selection.g_self {v : V} (hv : v ∈ S) : g x v v = 1 := by
  have := h.norm hv
  rw [g, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp

theorem Selection.g_ne {v w : V} (hv : v ∈ S) (hw : w ∈ S) : g x v w ≠ 0 := by
  rw [g, real_inner_smul_left, real_inner_smul_right]
  exact mul_ne_zero (inv_ne_zero (h.norm hv)) (mul_ne_zero (inv_ne_zero (h.norm hw)) (h.oblique v hv w hw))

theorem Selection.g_lt {v w : V} (hv : v ∈ S) (hw : w ∈ S) (n : v ≠ w) : g x v w ^ 2 < 1 := by
  rw [g_sq]
  exact lt_of_le_of_ne (OneFailure.cosSq_le_one _ _) fun e => by
    obtain ⟨r, hr⟩ := (cosSq_eq_one (h.ne_zero v hv) (h.ne_zero w hw)).1 e
    exact h.lines v hv w hw n r hr

theorem Selection.t_ne {i j k : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) : t x i j k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (h.g_ne hi hj) (h.g_ne hj hk)) (h.g_ne hk hi)

omit h in
theorem g_mem (hL : partField x S ≤ L) {v w : V} (hv : v ∈ S) (hw : w ∈ S) : g x v w ^ 2 ∈ L := by
  rw [g_sq]; exact hL (Subfield.subset_closure ⟨v, hv, w, hw, rfl⟩)

omit h in
theorem t_mem (hL : partField x S ≤ L) {i j k : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) : t x i j k ^ 2 ∈ L := by
  rw [t, mul_pow, mul_pow]; exact L.mul_mem (L.mul_mem (g_mem hL hi hj) (g_mem hL hj hk)) (g_mem hL hk hi)

omit h in
/-- Dependent vectors have Gram determinant 0. -/
theorem gram_zero {n : ℕ} {y : Fin n → E} (hy : ¬LinearIndependent ℝ y) : (Matrix.of fun i j => ⟪y i, y j⟫_ℝ).det = 0 := by
  rw [Fintype.not_linearIndependent_iff] at hy
  obtain ⟨c, hc, i, hi⟩ := hy
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, fun e => hi (congrFun e i), ?_⟩
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  have : ⟪y j, ∑ i, c i • y i⟫_ℝ = 0 := by rw [hc, inner_zero_right]
  rw [inner_sum] at this
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right, mul_comm]

/-- **Four different rays of `S`.** -/
theorem Selection.four (hL : partField x S ≤ L) {i j k l : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) : Four L (g x i j) (g x i k) (g x i l) (g x j k) (g x j l) (g x k l) := by
  refine ⟨h.g_ne hi hj, h.g_ne hi hk, h.g_ne hi hl, h.g_ne hj hk, h.g_ne hj hl, h.g_ne hk hl, g_mem hL hi hj, g_mem hL hi hk, g_mem hL hi hl, g_mem hL hj hk, g_mem hL hj hl,
    g_mem hL hk hl, h.g_lt hi hj ij, h.g_lt hi hk ik, h.g_lt hi hl il, h.g_lt hj hk jk, h.g_lt hj hl jl, h.g_lt hk hl kl, ?_⟩
  let y : Fin 4 → E := fun m => ‖x (![i, j, k, l] m)‖⁻¹ • x (![i, j, k, l] m)
  have dep : ¬LinearIndependent ℝ y := fun c => by
    have := c.fintype_card_le_finrank
    simp at this
  have d := gram_zero dep
  have e : (Matrix.of fun a b => ⟪y a, y b⟫_ℝ) = !![1, g x i j, g x i k, g x i l; g x i j, 1, g x j k, g x j l; g x i k, g x j k, 1, g x k l; g x i l, g x j l, g x k l, 1] := by
    ext a b
    have e0 : (Matrix.of fun a b => ⟪y a, y b⟫_ℝ) a b = g x (![i, j, k, l] a) (![i, j, k, l] b) := rfl
    rw [e0]
    fin_cases a <;> fin_cases b
    exacts [h.g_self hi, rfl, rfl, rfl, g_comm _ _, h.g_self hj, rfl, rfl, g_comm _ _, g_comm _ _, h.g_self hk, rfl, g_comm _ _, g_comm _ _, g_comm _ _, h.g_self hl]
  rw [e] at d
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at d
  linear_combination d

/-- A triangle whose product is not in `L` is not in a plane. -/
theorem Selection.indep (hL : partField x S ≤ L) {i : Fin 3 → V} (hi : ∀ m, i m ∈ S) (n : t x (i 0) (i 1) (i 2) ∉ L) : LinearIndependent ℝ (fun m => ‖x (i m)‖⁻¹ • x (i m)) := by
  by_contra dep
  have d := gram_zero dep
  have e : (Matrix.of fun a b => ⟪‖x (i a)‖⁻¹ • x (i a), ‖x (i b)‖⁻¹ • x (i b)⟫_ℝ) = !![1, g x (i 0) (i 1), g x (i 0) (i 2); g x (i 0) (i 1), 1, g x (i 1) (i 2);
      g x (i 0) (i 2), g x (i 1) (i 2), 1] := by
    ext a b
    have e0 : (Matrix.of fun a b => ⟪‖x (i a)‖⁻¹ • x (i a), ‖x (i b)‖⁻¹ • x (i b)⟫_ℝ) a b = g x (i a) (i b) := rfl
    rw [e0]
    fin_cases a <;> fin_cases b
    exacts [h.g_self (hi 0), rfl, rfl, g_comm _ _, h.g_self (hi 1), rfl, g_comm _ _, g_comm _ _, h.g_self (hi 2)]
  rw [e, Matrix.det_fin_three] at d
  simp at d
  apply n
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  have : t x (i 0) (i 1) (i 2) = (g x (i 0) (i 1) ^ 2 + g x (i 1) (i 2) ^ 2 + g x (i 0) (i 2) ^ 2 - 1) / 2 := by
    rw [t, g_comm (i 2) (i 0)]; linear_combination d / 2
  rw [this]
  exact L.div_mem (L.sub_mem (L.add_mem (L.add_mem (g_mem hL (hi 0) (hi 1)) (g_mem hL (hi 1) (hi 2))) (g_mem hL (hi 0) (hi 2))) L.one_mem) two

end

/-- A vector is given by its inner products with a basis. -/
theorem ext_dots (β : Module.Basis (Fin 3) ℝ E) {p q : E} (h : ∀ n, ⟪p, β n⟫_ℝ = ⟪q, β n⟫_ℝ) : p = q := by
  refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
  conv_lhs => rw [← β.sum_repr (p - q)]
  rw [sum_inner]
  exact Finset.sum_eq_zero fun n _ => by
    rw [real_inner_smul_left, real_inner_comm, β.sum_repr, inner_sub_left, h, sub_self, mul_zero]

/-- **The dual basis** is defined over the field of the Gram matrix. -/
theorem exists_dual {β : Module.Basis (Fin 3) ℝ E} (hG : GramIn K β) : ∃ u : Fin 3 → E, (∀ m, KVec K β (u m)) ∧ (∀ m n, ⟪u m, β n⟫_ℝ = if m = n then 1 else 0) ∧
    (∀ p, p = ∑ m, ⟪p, β m⟫_ℝ • u m) := by
  let D : Matrix (Fin 3) (Fin 3) K := fun i j => ⟨⟪β i, β j⟫_ℝ, hG i j⟩
  have hD : D.det ≠ 0 := by
    intro h0
    obtain ⟨c, c0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply c0
    have z : ∑ j, (c j : ℝ) • β j = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).1
      have : ∀ i, ⟪β i, ∑ j, (c j : ℝ) • β j⟫_ℝ = 0 := fun i => by
        have := congrArg Subtype.val (congrFun hc i)
        simp only [Matrix.mulVec, dotProduct, D, Pi.zero_apply, ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at this
        rw [inner_sum, ← this]
        exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right, mul_comm]
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left, this, mul_zero]
    ext j
    exact Fintype.linearIndependent_iff.1 β.linearIndependent (fun j => (c j : ℝ)) z j
  have inv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.2 hD)
  let u : Fin 3 → E := fun m => ∑ n, (D⁻¹ m n : ℝ) • β n
  have dual : ∀ m n, ⟪u m, β n⟫_ℝ = if m = n then 1 else 0 := fun m n => by
    have := congrArg Subtype.val (congrFun (congrFun inv m) n)
    rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum] at this
    simp only [u, sum_inner, real_inner_smul_left]
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · rw [Matrix.one_apply]; split_ifs <;> rfl
  refine ⟨u, fun m i => ?_, dual, fun p => ?_⟩
  · have : β.repr (u m) i = (D⁻¹ m i : ℝ) := by simp [u, Finsupp.single_apply]
    rw [this]; exact (D⁻¹ m i).2
  · refine ext_dots β fun n => ?_
    rw [sum_inner, Finset.sum_eq_single n]
    · rw [real_inner_smul_left, dual, ite_eq_left rfl, mul_one]
    · intro m _ hm; rw [real_inner_smul_left, dual, ite_eq_right hm, mul_zero]
    · simp

theorem kvec_of_dots {β : Module.Basis (Fin 3) ℝ E} (hG : GramIn K β) {p : E} (hp : ∀ m, ⟪p, β m⟫_ℝ ∈ K) : KVec K β p := by
  obtain ⟨u, hu, -, e⟩ := exists_dual hG
  rw [e p, Fin.sum_univ_three]
  exact (((hu 0).smul (hp 0)).add ((hu 1).smul (hp 1))).add ((hu 2).smul (hp 2))

/-- Rays known over `K` have their signed products in `K`. -/
theorem tri_kray {β : Module.Basis (Fin 3) ℝ E} (hG : GramIn K β) {p q r : E} (hp : IsKRay K β p) (hq : IsKRay K β q) (hr : IsKRay K β r) : tri p q r ∈ K := by
  obtain ⟨p', kp, -, c, hc, rfl⟩ := hp.vec
  obtain ⟨q', kq, -, d, hd, rfl⟩ := hq.vec
  obtain ⟨r', kr, -, e, he, rfl⟩ := hr.vec
  have : tri (c • p') (d • q') (e • r') = tri p' q' r' := by
    unfold tri
    simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [show d * (c * ⟪p', q'⟫_ℝ) * (e * (d * ⟪q', r'⟫_ℝ)) * (c * (e * ⟪r', p'⟫_ℝ)) = (c ^ 2 * d ^ 2 * e ^ 2) * (⟪p', q'⟫_ℝ * ⟪q', r'⟫_ℝ * ⟪r', p'⟫_ℝ) by ring,
      show c ^ 2 * ‖p'‖ ^ 2 * (d ^ 2 * ‖q'‖ ^ 2) * (e ^ 2 * ‖r'‖ ^ 2) = (c ^ 2 * d ^ 2 * e ^ 2) * (‖p'‖ ^ 2 * ‖q'‖ ^ 2 * ‖r'‖ ^ 2) by ring]
    exact mul_div_mul_left _ _ (by positivity)
  rw [this, tri, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact K.div_mem (K.mul_mem (K.mul_mem (kp.inner hG kq) (kq.inner hG kr)) (kr.inner hG kp))
    (K.mul_mem (K.mul_mem (kp.inner hG kp) (kq.inner hG kq)) (kr.inner hG kr))

/-! ### The basis of three rays of `S` (section 1) -/

/-- The basis `y_m / (y_m·y_0)` of three independent rays. -/
theorem Selection.basis (h : Selection x S) {i : Fin 3 → V} (hi : ∀ m, i m ∈ S) (li : LinearIndependent ℝ (fun m => ‖x (i m)‖⁻¹ • x (i m))) :
    ∃ β : Module.Basis (Fin 3) ℝ E, ∀ m, β m = (g x (i m) (i 0))⁻¹ • ‖x (i m)‖⁻¹ • x (i m) := by
  have li' : LinearIndependent ℝ (fun m => (g x (i m) (i 0))⁻¹ • ‖x (i m)‖⁻¹ • x (i m)) :=
    li.units_smul (fun m => Units.mk0 _ (inv_ne_zero (h.g_ne (hi m) (hi 0))))
  exact ⟨basisOfLinearIndependentOfCardEqFinrank li' (by simp), fun m => by simp⟩

variable {i : Fin 3 → V} {β : Module.Basis (Fin 3) ℝ E}

theorem dot_basis (hβ : ∀ m, β m = (g x (i m) (i 0))⁻¹ • ‖x (i m)‖⁻¹ • x (i m)) (v : V) (m : Fin 3) :
    ⟪‖x v‖⁻¹ • x v, β m⟫_ℝ = g x v (i m) / g x (i m) (i 0) := by rw [hβ, real_inner_smul_right, div_eq_inv_mul]; rfl

/-- All products inside three rays of `S`, if the one of the triangle is in `L`. -/
theorem Selection.inside (h : Selection x S) (hL : partField x S ≤ L) (hi : ∀ m, i m ∈ S) (ht : t x (i 0) (i 1) (i 2) ∈ L) (a b c : Fin 3) : t x (i a) (i b) (i c) ∈ L := by
  have s := fun a b => g_comm (x := x) a b
  have d : ∀ a b, a ∈ S → b ∈ S → t x a a b ∈ L := fun a b ha hb => by rw [t, h.g_self ha, one_mul, s b a, ← pow_two]; exact g_mem hL ha hb
  have r : ∀ a b c, t x a b c = t x b c a := fun a b c => by rw [t, t]; ring
  have f : ∀ a b c, t x a b c = t x b a c := fun a b c => by rw [t, t, s a b, s b c, s c a]; ring
  by_cases ab : a = b
  · subst ab; exact d _ _ (hi a) (hi c)
  by_cases bc : b = c
  · subst bc; rw [r]; exact d _ _ (hi b) (hi a)
  by_cases ac : a = c
  · subst ac; rw [r, r]; exact d _ _ (hi a) (hi b)
  have : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by omega
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ht
  · rw [r, r]; exact ht
  · rw [r]; exact ht
  · rw [f]; exact ht
  · rw [r, r, f]; exact ht
  · rw [r, f]; exact ht

theorem Selection.gramIn (h : Selection x S) (hL : partField x S ≤ L) (hi : ∀ m, i m ∈ S) (hβ : ∀ m, β m = (g x (i m) (i 0))⁻¹ • ‖x (i m)‖⁻¹ • x (i m))
    (ht : t x (i 0) (i 1) (i 2) ∈ L) : GramIn L β := by
  have key := h.inside hL hi ht 0
  intro m n
  have a := h.g_ne (hi m) (hi 0); have b := h.g_ne (hi n) (hi 0)
  have : ⟪β m, β n⟫_ℝ = t x (i 0) (i m) (i n) / (g x (i m) (i 0) ^ 2 * g x (i n) (i 0) ^ 2) := by
    rw [hβ m, real_inner_smul_left, dot_basis hβ, t, g_comm (i 0) (i m)]; field_simp
  rw [this]
  exact L.div_mem (key m n) (L.mul_mem (g_mem hL (hi m) (hi 0)) (g_mem hL (hi n) (hi 0)))

/-- **The rays of `S` in this basis**: over any field that contains `L` and the products of the triangles with two of the three rays. -/
theorem Selection.kray (h : Selection x S) (hL : partField x S ≤ K) (hi : ∀ m, i m ∈ S) (hβ : ∀ m, β m = (g x (i m) (i 0))⁻¹ • ‖x (i m)‖⁻¹ • x (i m))
    (hG : GramIn K β) {v : V} (hv : v ∈ S) (hK : ∀ m, m ≠ 0 → t x v (i 0) (i m) ∈ K) : IsKRay K β (x v) := by
  have v0 := h.g_ne hv (hi 0)
  refine isKRay_iff.2 ⟨h.ne_zero v hv, (g x v (i 0))⁻¹ • ‖x v‖⁻¹ • x v, kvec_of_dots hG fun m => ?_, g x v (i 0) * ‖x v‖, ?_⟩
  · have a := h.g_ne (hi m) (hi 0)
    rw [real_inner_smul_left, dot_basis hβ]
    by_cases m0 : m = 0
    · subst m0; rw [mul_div_assoc', inv_mul_cancel₀ v0, h.g_self (hi 0), div_one]; exact K.one_mem
    · have : (g x v (i 0))⁻¹ * (g x v (i m) / g x (i m) (i 0)) = t x v (i 0) (i m) / (g x v (i 0) ^ 2 * g x (i m) (i 0) ^ 2) := by
        rw [t, g_comm (i 0) (i m), g_comm (i m) v]; field_simp
      rw [this]
      exact K.div_mem (hK m m0) (K.mul_mem (g_mem hL hv (hi 0)) (g_mem hL (hi m) (hi 0)))
  · rw [smul_smul, smul_smul, show g x v (i 0) * ‖x v‖ * (g x v (i 0))⁻¹ * ‖x v‖⁻¹ = 1 by have := h.norm hv; field_simp, one_smul]

/-- **`Known`** for the field of section 1. -/
theorem Selection.known (h : Selection x S) (hL : partField x S ≤ K) (hi : ∀ m, i m ∈ S) (li : LinearIndependent ℝ (fun m => ‖x (i m)‖⁻¹ • x (i m)))
    (ht : t x (i 0) (i 1) (i 2) ∈ K) (hK : ∀ v ∈ S, ∀ m, m ≠ 0 → t x v (i 0) (i m) ∈ K) : IslandField.Known K x S := by
  obtain ⟨β, hβ⟩ := h.basis hi li
  have hG := h.gramIn hL hi hβ ht
  exact ⟨β, hG, fun v hv => h.kray hL hi hβ hG hv (hK v hv)⟩

theorem signField_le_of_known (hL : L ≤ K) (h : IslandField.Known K x S) : signField L x S ≤ K := by
  obtain ⟨β, hG, hS⟩ := h
  refine Subfield.closure_le.2 ?_
  rintro r (hr | ⟨a, ha, b, hb, c, hc, rfl⟩)
  · exact hL hr
  · exact tri_kray hG (hS a ha) (hS b hb) (hS c hc)

theorem le_signField : L ≤ signField L x S := fun _ h => Subfield.subset_closure (Or.inl h)

theorem t_mem_signField {i j k : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) : t x i j k ∈ signField L x S :=
  Subfield.subset_closure (Or.inr ⟨i, hi, j, hj, k, hk, (tri_eq i j k).symm⟩)

end SignField
