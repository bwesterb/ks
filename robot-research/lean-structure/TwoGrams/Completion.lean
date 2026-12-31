import TwoGrams.Order
import TwoGrams.Near

/-!
# 078b, sections 1 and 4, for the list with the completed bases of 078

READ THIS.  `start_six`: at the original position both ranks are six.  `ten_completed`: for a motion whose signed Gram derivative has rank six (more than four is enough), the ten columns are
independent on the list of 078.  `order_completed`, `order_bisectors`: the determinant vanishes to order exactly ten, for the list of 078 and for the list with bisectors.
-/

open scoped InnerProductSpace Topology
open Filter TriangleRules ThreeSquares RamseyTest

namespace TwoGrams

/-! ### Quadratic forms -/

/-- `H + κ I - (p qᵀ + q pᵀ)/2`. -/
noncomputable def shift (H : Matrix (Fin 3) (Fin 3) ℝ) (κ : ℝ) (p q : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => H i j + (if i = j then κ else 0) - (p i * q j + q i * p j) / 2

theorem shift_symm {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsSymm) (κ : ℝ) (p q : E) : (shift H κ p q).IsSymm := by
  ext i j
  have := hH.apply i j
  simp only [shift, Matrix.transpose_apply, Matrix.of_apply, this, eq_comm (a := i)]; ring

theorem shift_form (H : Matrix (Fin 3) (Fin 3) ℝ) (κ : ℝ) (p q r s : E) : bil (shift H κ p q) 0 r s = bil H 0 r s + κ * ⟪r, s⟫_ℝ - (⟪p, r⟫_ℝ * ⟪q, s⟫_ℝ + ⟪q, r⟫_ℝ * ⟪p, s⟫_ℝ) / 2 := by
  simp only [bil, inner_zero_left, inner_eq r s, inner_eq p, inner_eq q, Fin.sum_univ_three, shift, Matrix.of_apply]; simp; ring

theorem bil_shift (H : Matrix (Fin 3) (Fin 3) ℝ) (b r s : E) : bil H b r s = bil (shift H ⟪b, b⟫_ℝ b b) 0 r s := by
  rw [shift_form]; simp only [bil, inner_zero_left]; ring

/-- A binary quadratic with three zeros. -/
theorem three_zeros {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.IsSymm) {x y z u : E} (h : Frame x y z) (xu : ⟪x, u⟫_ℝ = 0) (n1 : ⟪y, u⟫_ℝ ≠ 0) (n2 : ⟪z, u⟫_ℝ ≠ 0) (ky : bil K 0 y y = 0)
    (kz : bil K 0 z z = 0) (ku : bil K 0 u u = 0) : bil K 0 y z = 0 := by
  have ex := h.expand u
  rw [xu, zero_smul, zero_add] at ex
  have := bil_comb (b := 0) hK ⟪y, u⟫_ℝ ⟪z, u⟫_ℝ y z
  rw [← ex, ku, ky, kz] at this
  exact (mul_eq_zero.1 (show (⟪y, u⟫_ℝ * ⟪z, u⟫_ℝ) * bil K 0 y z = 0 by linarith)).resolve_left (mul_ne_zero n1 n2)

/-- A form with six zero entries in a frame. -/
theorem form_zero {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.IsSymm) {x y z : E} (h : Frame x y z) (xx : bil K 0 x x = 0) (yy : bil K 0 y y = 0) (zz : bil K 0 z z = 0) (xy : bil K 0 x y = 0)
    (xz : bil K 0 x z = 0) (yz : bil K 0 y z = 0) (p : E) : bil K 0 p p = 0 := by
  have := h.whole (a := 0) (b := 0) hK (by simpa using xx) (by simpa using yy) (by simpa using zz) (by simpa using xy) (by simpa using xz) (by simpa using yz) p p
  simpa using this

/-! ### The original position: rank six -/

section
variable {L : Type*} [Fintype L] {X : L → E}

/-- If the rows `x xᵀ` span the symmetric matrices, both ranks are six for the pair of equal placements. -/
theorem rank_six (unit : ∀ l, ‖X l‖ = 1) (h : ∀ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm → (∀ l, bil H 0 (X l) (X l) = 0) → ∀ p, bil H 0 p p = 0) : (product X X).rank = 6 ∧ (ones L + product X X).rank = 6 := by
  classical
  let S : Matrix L Six ℝ := Matrix.of fun l s => X l s.1.1 * X l s.1.2
  have rS : S.rank = 6 := rank_of_inj S fun u hu => sym_zero (h _ (sym_symm u) fun l => by rw [sym_form]; exact congrFun hu l)
  let Z : Matrix Six (Fin 3 × Fin 3) ℝ := Matrix.of fun s q => if q = s.1 ∨ q = (s.1.2, s.1.1) then 1 else 0
  have e1 : rows9 X X = S * Z := by
    ext l ⟨i, j⟩
    have := six_sum fun q => X l q.1 * X l q.2 * if (i, j) = q ∨ (i, j) = (q.2, q.1) then 1 else 0
    rw [Matrix.mul_apply]
    simp only [S, Z, Matrix.of_apply, rows9]
    rw [this]; fin_cases i <;> fin_cases j <;> simp <;> ring
  let Z' : Matrix (Fin 3 × Fin 3) Six ℝ := Matrix.of fun q s => if q = s.1 then 1 else 0
  have e2 : S = rows9 X X * Z' := by
    ext l s
    rw [Matrix.mul_apply]; simp [S, Z', rows9]
  have r9 : (rows9 X X).rank = 6 := by
    refine le_antisymm (by rw [e1, ← rS]; exact Matrix.rank_mul_le_left _ _) ?_
    have := Matrix.rank_mul_le_left (rows9 X X) Z'
    rwa [← e2, rS] at this
  let Y : Matrix Six (Option (Fin 3 × Fin 3)) ℝ := Matrix.of fun s o => o.elim (if s.1.1 = s.1.2 then 1 else 0) fun q => Z s q
  have e3 : rows10 X X = S * Y := by
    ext l o
    rw [Matrix.mul_apply]
    rcases o with _ | q
    · have := six_sum fun q => X l q.1 * X l q.2 * if q.1 = q.2 then 1 else 0
      have u := unit_inner (unit l)
      rw [inner_eq] at u
      simp only [S, Y, Matrix.of_apply, Option.elim, rows10]
      rw [this]; simp; linarith
    · have := congrFun (congrFun e1 l) q
      rw [Matrix.mul_apply] at this; exact this
  let Y' : Matrix (Option (Fin 3 × Fin 3)) Six ℝ := Matrix.of fun o s => o.elim 0 fun q => Z' q s
  have e4 : S = rows10 X X * Y' := by
    ext l s
    have := congrFun (congrFun e2 l) s
    rw [Matrix.mul_apply] at this
    rw [Matrix.mul_apply, Fintype.sum_option, this]
    change _ = rows10 X X l none * 0 + _
    rw [mul_zero, zero_add]; rfl
  have r10 : (rows10 X X).rank = 6 := by
    refine le_antisymm (by rw [e3, ← rS]; exact Matrix.rank_mul_le_left _ _) ?_
    have := Matrix.rank_mul_le_left (rows10 X X) Y'
    rwa [← e4, rS] at this
  exact ⟨by rw [product_eq, rank_gram, r9], by rw [ones_add_eq, rank_gram, r10]⟩

end

variable {V : Type} {x v : V → E}

/-- **078b, section 1: at the original position both ranks are six**, already for the original rays, and so for every list of unit vectors that contains them. -/
theorem start_six {L : Type*} [Fintype L] {X : L → E} [Fintype V] (hc : OneCut.RayCritical x) (unit : ∀ v, ‖x v‖ = 1) (uX : ∀ l, ‖X l‖ = 1) (ray : ∀ v, ∃ l, X l = x v) :
    (product X X).rank = 6 ∧ (ones L + product X X).rank = 6 := by
  refine rank_six uX fun H hH h => ?_
  have z : ∀ v, bil H 0 (x v) (x v) = 0 := fun v => by obtain ⟨l, e⟩ := ray v; rw [← e]; exact h l
  have off : ∀ {v p q}, OneFailure.Base (orthGraph x) v p q → bil H 0 (x p) (x q) = 0 := fun {v p q} hB => by
    obtain ⟨u, vu, up, uq⟩ := (AnyDeletion.critical_of hc).third hB.1 hB.2.1 hB.2.2
    exact three_zeros hH (frame_of_base unit hB) vu.2 (oblique_of_base hc.ks (OneFailure.Base.swap hB) vu uq) (oblique_of_base hc.ks hB vu up) (z _) (z _) (z _)
  obtain ⟨v₀, -⟩ := hc.ks.uncolourable ∅ (by simp)
  obtain ⟨p, q, h1, h2, h3⟩ := (AnyDeletion.critical_of hc).in_triangle v₀
  exact form_zero hH (frame_of_base unit ⟨h1, h2, h3⟩) (z _) (z _) (z _) (off ⟨h3.symm, h2.symm, h1.symm⟩ |> fun e => by rw [bil_symm hH]; exact e) (off ⟨h1.symm, h3, h2⟩) (off ⟨h1, h2, h3⟩)

/-! ### Ten independent columns on the list of 078 -/

/-- The list of 078 with velocities: at an added direction the derivative of the cross product. -/
structure CompletedMotion {L : Type*} (x v : V → E) (f : V → V) (X W : L → E) : Prop where
  ray : ∀ i, ∃ l, X l = x i ∧ W l = v i
  normal : ∀ i, Private x i → ∃ l, (X l = cr (x i) (x (f i)) ∧ W l = cr (v i) (x (f i)) + cr (x i) (v (f i))) ∨ (X l = -cr (x i) (x (f i)) ∧ W l = -(cr (v i) (x (f i)) + cr (x i) (v (f i))))

/-- The signed Gram derivative. -/
noncomputable def gramDerivative (x v : V → E) : Matrix V V ℝ := Matrix.of fun i j => ⟪v i, x j⟫_ℝ + ⟪x i, v j⟫_ℝ

/-- **`WᵀV + VᵀW` has rank at most four** if all velocities `u` are at a right angle to one vector `a ≠ 0`. -/
theorem rank_four [Fintype V] {a : E} (a0 : a ≠ 0) {u : V → E} (h : ∀ v, ⟪a, u v⟫_ℝ = 0) : (Matrix.of fun v w => ⟪u v, x w⟫_ℝ + ⟪x v, u w⟫_ℝ).rank ≤ 4 := by
  classical
  let W : Matrix V (Fin 3) ℝ := Matrix.of fun v i => u v i
  let U : Matrix V (Fin 3) ℝ := Matrix.of fun v i => x v i
  have e : (Matrix.of fun v w => ⟪u v, x w⟫_ℝ + ⟪x v, u w⟫_ℝ) = W * U.transpose + U * W.transpose := by
    ext v w
    rw [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, inner_eq, inner_eq, Fin.sum_univ_three, Fin.sum_univ_three]; rfl
  have w2 : W.rank ≤ 2 := by
    have k : W.mulVecLin (fun i => a i) = 0 := by
      ext v
      have := h v
      rw [inner_eq] at this
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, W, Matrix.of_apply, Pi.zero_apply]
      linarith
    have n : (fun i => a i) ≠ (0 : Fin 3 → ℝ) := fun e => a0 (by ext i; exact congrFun e i)
    have r := W.mulVecLin.finrank_range_add_finrank_ker
    have p : 0 < Module.finrank ℝ (LinearMap.ker W.mulVecLin) := by
      haveI : Nontrivial (LinearMap.ker W.mulVecLin) := ⟨⟨⟨_, k⟩, 0, fun e => n (congrArg Subtype.val e)⟩⟩
      exact Module.finrank_pos
    rw [Module.finrank_fin_fun] at r
    rw [Matrix.rank]; omega
  rw [e]
  have sub : ∀ A B : Matrix V V ℝ, (A + B).rank ≤ A.rank + B.rank := fun A B => by
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine (sub _ _).trans ?_
  have h1 := Matrix.rank_mul_le_left W U.transpose
  have h2 := Matrix.rank_mul_le_right U W.transpose
  rw [Matrix.rank_transpose] at h2
  omega

theorem base_velocity (unit : ∀ v, ‖x v‖ = 1) (hv : Motion (orthGraph x) x v) {i p q : V} (hB : OneFailure.Base (orthGraph x) i p q) : ∃ ω : E, v i = cr ω (x i) ∧ v p = cr ω (x p) ∧ v q = cr ω (x q) := by
  have u := fun k => (real_inner_comm (x k) (v k)).trans (hv.unit k)
  exact skew (frame_of_base unit hB) (u i) (u p) (u q) (hv.right _ _ hB.1) (hv.right _ _ hB.2.1) (hv.right _ _ hB.2.2)

/-- The second base at a ray: an angular velocity `ω'` and tests at its two other directions. -/
theorem second_test {L : Type*} {X W : L → E} (hx : IsKS x) (unit : ∀ v, ‖x v‖ = 1) {f : V → V} (hf : Choice x f) (hv : Motion (orthGraph x) x v) (hl : CompletedMotion x v f X W) (T : E → E → Prop)
    (neg : ∀ p w, T p w → T (-p) (-w)) (all : ∀ l, T (X l) (W l)) {i p q : V} (hB : OneFailure.Base (orthGraph x) i p q) :
    ∃ u ω', (orthGraph x).Adj i u ∧ ⟪x p, x u⟫_ℝ ≠ 0 ∧ ⟪x q, x u⟫_ℝ ≠ 0 ∧ v i = cr ω' (x i) ∧ T (x u) (cr ω' (x u)) ∧ T (cr (x i) (x u)) (cr ω' (cr (x i) (x u))) := by
  have neg' : ∀ p w, T (-p) (-w) → T p w := fun p w h => by have := neg _ _ h; rwa [neg_neg, neg_neg] at this
  have ray : ∀ i, T (x i) (v i) := fun i => by obtain ⟨l, e1, e2⟩ := hl.ray i; rw [← e1, ← e2]; exact all l
  obtain ⟨u, iu, up, uq, com⟩ := exists_ready hx hf hB
  have n1 := oblique_of_base hx (OneFailure.Base.swap hB) iu uq
  have n2 := oblique_of_base hx hB iu up
  rcases com with ⟨hp, rfl⟩ | ⟨r, hr⟩
  · obtain ⟨ω, h1, h2⟩ := angular_edge (unit_inner (unit i)) (unit_inner (unit (f i))) iu.2 (hv.unit _) (hv.unit _) (hv.right _ _ iu)
    refine ⟨f i, ω, iu, n1, n2, h1, by rw [← h2]; exact ray _, ?_⟩
    have jac : cr ω (cr (x i) (x (f i))) = cr (v i) (x (f i)) + cr (x i) (v (f i)) := by
      rw [h1, h2]; ext k; fin_cases k <;> simp [cr] <;> ring
    rw [jac]
    obtain ⟨l, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hl.normal i hp
    · rw [← e1, ← e2]; exact all l
    · refine neg' _ _ ?_; rw [← e1, ← e2]; exact all l
  · obtain ⟨ω, h1, h2, h3⟩ := base_velocity unit hv hr
    refine ⟨u, ω, iu, n1, n2, h1, by rw [← h2]; exact ray _, ?_⟩
    have fr := frame_of_base unit hr
    rw [(Frame.cross' fr).1, cr_smul_right, ← h3]
    rcases orient_one (f := ![x i, x u, x r]) fr with e | e
    · change ⟪x i, cr (x u) (x r)⟫_ℝ = 1 at e; rw [e, one_smul, one_smul]; exact ray _
    · change ⟪x i, cr (x u) (x r)⟫_ℝ = -1 at e; rw [e, neg_one_smul, neg_one_smul]; exact neg _ _ (ray _)

/-- The common step of both halves: the form `C + (g₁·g₂) I - (g₁ g₂ᵀ + g₂ g₁ᵀ)/2` of two bases through `x`. -/
theorem second_zero {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.IsSymm) {x y z u n g₁ g₂ h₁ h₂ : E} (fr : Frame x y z) (fr' : Frame x u n)
    (k : ∀ p, p = x ∨ p = y ∨ p = z → bil (shift C ⟪g₁, g₂⟫_ℝ g₁ g₂) 0 p p = 0) (k' : ∀ p, p = x ∨ p = u ∨ p = n → bil (shift C ⟪h₁, h₂⟫_ℝ h₁ h₂) 0 p p = 0)
    (e1 : ⟪g₁, u⟫_ℝ = ⟪h₁, u⟫_ℝ) (e2 : ⟪g₂, u⟫_ℝ = ⟪h₂, u⟫_ℝ) (n1 : ⟪y, u⟫_ℝ ≠ 0) (n2 : ⟪z, u⟫_ℝ ≠ 0) : bil (shift C ⟪g₁, g₂⟫_ℝ g₁ g₂) 0 y z = 0 := by
  have tr : ∀ {x y z g₁ g₂ : E}, Frame x y z → (∀ p, p = x ∨ p = y ∨ p = z → bil (shift C ⟪g₁, g₂⟫_ℝ g₁ g₂) 0 p p = 0) → 2 * ⟪g₁, g₂⟫_ℝ = -(C 0 0 + C 1 1 + C 2 2) := fun {x y z g₁ g₂} fr k => by
    have t := fr.trace (H := C) (b := 0)
    have a := k x (Or.inl rfl); have b := k y (Or.inr (Or.inl rfl)); have c := k z (Or.inr (Or.inr rfl))
    have i := fr.inner g₁ g₂
    rw [real_inner_comm g₁ x, real_inner_comm g₂ x, real_inner_comm g₁ y, real_inner_comm g₂ y, real_inner_comm g₁ z, real_inner_comm g₂ z] at i
    rw [shift_form] at a b c
    rw [fr.unit.1] at a; rw [fr.unit.2.1] at b; rw [fr.unit.2.2] at c
    rw [inner_zero_left] at t
    linarith
  have s : ⟪g₁, g₂⟫_ℝ = ⟪h₁, h₂⟫_ℝ := by linarith [tr fr k, tr fr' k']
  refine three_zeros (shift_symm hC _ _ _) fr fr'.orth.1 n1 n2 (k y (Or.inr (Or.inl rfl))) (k z (Or.inr (Or.inr rfl))) ?_
  have := k' u (Or.inr (Or.inl rfl))
  rw [shift_form] at this ⊢
  rw [e1, e2, s]; exact this

theorem same_component {ω ω' p u : E} (up : ⟪p, p⟫_ℝ = 1) (o : ⟪p, u⟫_ℝ = 0) (e : cr ω p = cr ω' p) : ⟪ω, u⟫_ℝ = ⟪ω', u⟫_ℝ := by
  have k := fun ω => inner_cr_cr ω p p u
  have k1 := k ω; have k2 := k ω'
  rw [e, k2, o, up] at k1
  rw [mul_zero, mul_zero] at k1; linarith

/-- **078b, section 4, the ten columns** on the list of 078: a motion to first order whose signed Gram derivative has rank more than four (six in the text). -/
theorem ten_completed {L : Type*} {X W : L → E} [Fintype V] (hc : OneCut.RayCritical x) (unit : ∀ v, ‖x v‖ = 1) {f : V → V} (hf : Choice x f) (hv : Motion (orthGraph x) x v)
    (rk : 4 < (gramDerivative x v).rank) (hl : CompletedMotion x v f X W) : TenIndependent X W := by
  classical
  have hx := hc.ks
  have un := fun i => unit_inner (unit i)
  have cov : ∀ i, ∃ p q, OneFailure.Base (orthGraph x) i p q := fun i => by
    obtain ⟨p, q, h1, h2, h3⟩ := (AnyDeletion.critical_of hc).in_triangle i; exact ⟨p, q, h1, h2, h3⟩
  obtain ⟨v₀, -⟩ := hx.uncolourable ∅ (by simp)
  -- from the tests to the six entries, for a form that depends on the angular velocity only
  have six : ∀ {C : Matrix (Fin 3) (Fin 3) ℝ} (_ : C.IsSymm) (T : E → E → Prop) (_ : ∀ p w, T p w → T (-p) (-w)) (_ : ∀ l, T (X l) (W l)) (g₁ g₂ : E → E)
      (_ : ∀ ω ω' u, ⟪ω, u⟫_ℝ = ⟪ω', u⟫_ℝ → ⟪g₁ ω, u⟫_ℝ = ⟪g₁ ω', u⟫_ℝ ∧ ⟪g₂ ω, u⟫_ℝ = ⟪g₂ ω', u⟫_ℝ) (_ : ∀ ω p, ⟪p, p⟫_ℝ = 1 → T p (cr ω p) → bil (shift C ⟪g₁ ω, g₂ ω⟫_ℝ (g₁ ω) (g₂ ω)) 0 p p = 0),
      ∀ i p q, OneFailure.Base (orthGraph x) i p q → ∀ ω, v i = cr ω (x i) → v p = cr ω (x p) → v q = cr ω (x q) →
        (∀ j, j = i ∨ j = p ∨ j = q → bil (shift C ⟪g₁ ω, g₂ ω⟫_ℝ (g₁ ω) (g₂ ω)) 0 (x j) (x j) = 0) ∧ bil (shift C ⟪g₁ ω, g₂ ω⟫_ℝ (g₁ ω) (g₂ ω)) 0 (x p) (x q) = 0 :=
    fun {C} hC T neg all g₁ g₂ hg ht i p q hB ω h1 h2 h3 => by
      have ray : ∀ i, T (x i) (v i) := fun i => by obtain ⟨l, e1, e2⟩ := hl.ray i; rw [← e1, ← e2]; exact all l
      have z : ∀ j, j = i ∨ j = p ∨ j = q → bil (shift C ⟪g₁ ω, g₂ ω⟫_ℝ (g₁ ω) (g₂ ω)) 0 (x j) (x j) = 0 := fun j hj => ht ω _ (un j) (by
        have := ray j
        rcases hj with rfl | rfl | rfl
        exacts [h1 ▸ this, h2 ▸ this, h3 ▸ this])
      refine ⟨z, ?_⟩
      obtain ⟨u, ω', iu, n1, n2, k1, k2, k3⟩ := second_test hx unit hf hv hl T neg all hB
      have fr' := frame_cr (un i) (un u) iu.2
      have eq := same_component (un i) iu.2 (h1.symm.trans k1)
      refine second_zero hC (frame_of_base unit hB) fr' (fun r hr => ?_) (h₁ := g₁ ω') (h₂ := g₂ ω') (fun r hr => ?_) (hg _ _ _ eq).1 (hg _ _ _ eq).2 n1 n2
      · rcases hr with rfl | rfl | rfl
        exacts [z _ (Or.inl rfl), z _ (Or.inr (Or.inl rfl)), z _ (Or.inr (Or.inr rfl))]
      · rcases hr with rfl | rfl | rfl
        · exact ht ω' _ (un _) (by rw [← k1]; exact ray _)
        · exact ht ω' _ (un _) k2
        · exact ht ω' _ fr'.unit.2.2 k3
  have rotB : ∀ {i p q}, OneFailure.Base (orthGraph x) i p q → OneFailure.Base (orthGraph x) p q i := fun h => ⟨h.2.2, h.1.symm, h.2.1.symm⟩
  intro H b r hH k
  by_cases r0 : r = 0
  · -- the nine columns
    let T : E → E → Prop := fun p w => bil H 0 p p + ⟪b, cr p w⟫_ℝ = 0
    have neg : ∀ p w, T p w → T (-p) (-w) := fun p w h => by
      have e1 : bil H 0 (-p) (-p) = bil H 0 p p := by simp only [bil, inner_zero_left, Fin.sum_univ_three, PiLp.neg_apply]; ring
      have e2 : cr (-p) (-w) = cr p w := by ext i; fin_cases i <;> simp [cr]
      change bil H 0 (-p) (-p) + ⟪b, cr (-p) (-w)⟫_ℝ = 0; rw [e1, e2]; exact h
    have all : ∀ l, T (X l) (W l) := fun l => by have := k l; rw [r0, zero_mul, add_zero] at this; exact this
    have s := six hH T neg all (fun _ => b) (fun ω => ω) (fun _ _ _ e => ⟨rfl, e⟩) fun ω p up h => by
      change bil H 0 p p + ⟪b, cr p (cr ω p)⟫_ℝ = 0 at h
      rw [cross_velocity, up] at h; rw [shift_form, up]; linarith
    have full : ∀ i, ∃ ω, v i = cr ω (x i) ∧ ∀ p, bil H 0 p p + ⟪b, ω⟫_ℝ * ⟪p, p⟫_ℝ - ⟪b, p⟫_ℝ * ⟪ω, p⟫_ℝ = 0 := fun i => by
      obtain ⟨p, q, hB⟩ := cov i
      obtain ⟨ω, h1, h2, h3⟩ := base_velocity unit hv hB
      obtain ⟨z, a1⟩ := s i p q hB ω h1 h2 h3
      have a2 := (s p q i (rotB hB) ω h2 h3 h1).2
      have a3 := (s q i p (rotB (rotB hB)) ω h3 h1 h2).2
      have sy := shift_symm hH ⟪b, ω⟫_ℝ b ω
      refine ⟨ω, h1, fun r => ?_⟩
      have := form_zero sy (frame_of_base unit hB) (z _ (Or.inl rfl)) (z _ (Or.inr (Or.inl rfl))) (z _ (Or.inr (Or.inr rfl))) a3 (by rw [bil_symm sy]; exact a2) a1 r
      rw [shift_form] at this; linarith
    by_cases b0 : b = 0
    · refine ⟨fun p => ?_, b0, r0⟩
      obtain ⟨ω, -, h⟩ := full v₀
      have := h p; rw [b0, inner_zero_left, inner_zero_left] at this; linarith
    · exfalso
      obtain ⟨ω, -, h⟩ := full v₀
      have com : ∀ i, v i = cr ω (x i) := fun i => by
        obtain ⟨ω', e, h'⟩ := full i
        have d := fun p => (h p).trans (h' p).symm
        have t : ⟪b, ω⟫_ℝ = ⟪b, ω'⟫_ℝ := by
          have d1 := d !₂[1, 0, 0]; have d2 := d !₂[0, 1, 0]; have d3 := d !₂[0, 0, 1]
          simp only [inner_eq] at d1 d2 d3 ⊢; simp at d1 d2 d3; linarith
        have m : ∀ p, ⟪b, p⟫_ℝ * ⟪ω - ω', p⟫_ℝ = 0 := fun p => by have := d p; rw [t] at this; rw [inner_sub_left]; linarith
        have m1 := m b; have m2 := m (ω - ω'); have m3 := m (b + (ω - ω'))
        have bb : ⟪b, b⟫_ℝ ≠ 0 := fun z => b0 (inner_self_eq_zero.1 z)
        have c1 := (mul_eq_zero.1 m1).resolve_left bb
        have c2 : ⟪b, ω - ω'⟫_ℝ = 0 := by rw [real_inner_comm]; exact c1
        rw [inner_add_right, inner_add_right, c1, c2, add_zero, zero_add] at m3
        rw [e, sub_eq_zero.1 (inner_self_eq_zero.1 ((mul_eq_zero.1 m3).resolve_left bb))]
      have : gramDerivative x v = 0 := by
        ext i j
        change ⟪v i, x j⟫_ℝ + ⟪x i, v j⟫_ℝ = 0
        rw [com, com]; simp only [inner_eq]; simp [cr]; ring
      rw [this, Matrix.rank_zero] at rk; omega
  · -- the last column
    exfalso
    let H' := (-r⁻¹) • H
    let b' := (-(r⁻¹ / 2)) • b
    have hH' : H'.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_smul, hH]
    let T : E → E → Prop := fun p w => ⟪w - cr b' p, w - cr b' p⟫_ℝ = bil H' b' p p
    have neg : ∀ p w, T p w → T (-p) (-w) := fun p w h => by
      have e1 : bil H' b' (-p) (-p) = bil H' b' p p := by simp only [bil, Fin.sum_univ_three, PiLp.neg_apply, inner_neg_right, inner_neg_left]; ring
      have e2 : -w - cr b' (-p) = -(w - cr b' p) := by ext i; fin_cases i <;> simp [cr] <;> ring
      change ⟪-w - cr b' (-p), -w - cr b' (-p)⟫_ℝ = _; rw [e1, e2, inner_neg_neg]; exact h
    have all : ∀ l, T (X l) (W l) := fun l => by
      have e : bil H' 0 (X l) (X l) = -r⁻¹ * bil H 0 (X l) (X l) := by
        simp only [H', bil, inner_zero_left, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]; ring
      have sq := square H' b' (X l) (W l)
      have z : ⟪W l, W l⟫_ℝ - (bil H' 0 (X l) (X l) + 2 * ⟪b', cr (X l) (W l)⟫_ℝ) = 0 := by
        rw [e, real_inner_smul_left]
        have := k l
        field_simp
        linarith
      rw [z] at sq; exact sub_eq_zero.1 sq
    have s := six (C := shift H' ⟪b', b'⟫_ℝ b' b') (shift_symm hH' _ _ _) T neg all (fun ω => ω - b') (fun ω => -(ω - b'))
      (fun ω ω' u e => by simp only [inner_neg_left, inner_sub_left, e, and_self]) fun ω p up h => by
      change ⟪cr ω p - cr b' p, cr ω p - cr b' p⟫_ℝ = _ at h
      rw [sub_rot, inner_rot, up] at h
      rw [shift_form, ← bil_shift, ← h, up]; simp only [inner_neg_left, inner_neg_right]; ring
    have full : ∀ i, ∃ a, Whole H' b' a ∧ v i - cr b' (x i) = cr a (x i) := fun i => by
      obtain ⟨p, q, hB⟩ := cov i
      obtain ⟨ω, h1, h2, h3⟩ := base_velocity unit hv hB
      obtain ⟨z, a1⟩ := s i p q hB ω h1 h2 h3
      have a2 := (s p q i (rotB hB) ω h2 h3 h1).2
      have a3 := (s q i p (rotB (rotB hB)) ω h3 h1 h2).2
      have z1 := z _ (Or.inl rfl); have z2 := z _ (Or.inr (Or.inl rfl)); have z3 := z _ (Or.inr (Or.inr rfl))
      have fr := frame_of_base unit hB
      rw [shift_form, ← bil_shift] at a1 a2 a3 z1 z2 z3
      simp only [inner_neg_left, inner_neg_right, un, fr.orth.1, fr.orth.2.1, fr.orth.2.2, (real_inner_comm _ _).trans fr.orth.2.1] at a1 a2 a3 z1 z2 z3
      refine ⟨ω - b', fr.whole hH' (by linarith) (by linarith) (by linarith) (by linarith) (by rw [bil_symm hH']; linarith) (by linarith), by rw [h1, sub_rot]⟩
    obtain ⟨a, wa, -⟩ := full v₀
    let u : V → E := fun i => v i - cr b' (x i)
    have hu : ∀ i, ∃ s : ℝ, u i = s • cr a (x i) := fun i => by
      obtain ⟨a', wa', e⟩ := full i
      rcases wa.unique wa' with rfl | rfl
      · exact ⟨1, by rw [one_smul]; exact e⟩
      · exact ⟨-1, by rw [neg_one_smul, ← cr_neg_left]; exact e⟩
    have gd : gramDerivative x v = Matrix.of fun i j => ⟪u i, x j⟫_ℝ + ⟪x i, u j⟫_ℝ := by
      ext i j
      change ⟪v i, x j⟫_ℝ + ⟪x i, v j⟫_ℝ = ⟪u i, x j⟫_ℝ + ⟪x i, u j⟫_ℝ
      simp only [u, inner_eq]; simp [cr]; ring
    by_cases a0 : a = 0
    · have : gramDerivative x v = 0 := by
        have z : ∀ i, u i = 0 := fun i => by obtain ⟨s, e⟩ := hu i; rw [e, a0, cr_zero, smul_zero]
        rw [gd]; ext i j; change ⟪u i, x j⟫_ℝ + ⟪x i, u j⟫_ℝ = 0; rw [z, z, inner_zero_left, inner_zero_right, add_zero]
      rw [this, Matrix.rank_zero] at rk; omega
    · have := rank_four (x := x) a0 (u := u) fun i => by obtain ⟨s, e⟩ := hu i; rw [e, real_inner_smul_right, inner_cr_left, mul_zero]
      rw [← gd] at this; omega

end TwoGrams
