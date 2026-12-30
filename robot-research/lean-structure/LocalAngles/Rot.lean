import LocalAngles.Vec

/-! # Rotations and half turns -/

open scoped Matrix
open CriticalFields

namespace LocalAngles

/-! ### The group of rotations -/

theorem IsRot.one : IsRot 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem IsRot.mul {S T : R3 ≃ₗ[ℝ] R3} (hS : IsRot S) (hT : IsRot T) : IsRot (S * T) :=
  ⟨fun a b => by rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hS.dot, hT.dot],
    fun a b => by simp only [LinearEquiv.mul_apply]; rw [hT.cross, hS.cross]⟩
theorem IsRot.inv {T : R3 ≃ₗ[ℝ] R3} (hT : IsRot T) : IsRot T⁻¹ := by
  have e : ∀ a, T (T⁻¹ a) = a := fun a => T.apply_symm_apply a
  exact ⟨fun a b => by rw [← hT.dot, e, e], fun a b => T.injective (by rw [hT.cross, e, e, e])⟩

/-- Coordinates in an orthonormal frame. -/
def fr (a b p : R3) : R3 := ![p ⬝ᵥ a, p ⬝ᵥ b, p ⬝ᵥ (a ⨯₃ b)]

theorem fr_pt {a b : R3} (h : ON a b) (z : R3) : fr a b (pt a b z) = z := by
  have a' : (a ⨯₃ b) ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact dot_self_cross a b
  have b' : (a ⨯₃ b) ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact dot_cross_self a b
  ext i; fin_cases i <;>
    simp [fr, pt, add_dotProduct, smul_dotProduct, h.pp, h.vv, h.pv, h.vp, h.ww, a', b',
      dot_self_cross, dot_cross_self]

theorem pt_fr {a b : R3} (h : ON a b) (p : R3) : pt a b (fr a b p) = p := by
  have key : ∀ q : R3, q ⬝ᵥ a = 0 → q ⬝ᵥ b = 0 → q ⬝ᵥ (a ⨯₃ b) = 0 → q = 0 := by
    intro q h1 h2 h3
    by_contra hq
    obtain ⟨r, hr, e⟩ := perp_two h.cross_ne hq h1 h2
    rw [e, smul_dotProduct, h.ww, smul_eq_mul, mul_one] at h3
    exact hr h3
  have e := fr_pt h (fr a b p)
  refine sub_eq_zero.1 (key _ ?_ ?_ ?_) <;> rw [sub_dotProduct, sub_eq_zero]
  · exact congrFun e 0
  · exact congrFun e 1
  · exact congrFun e 2

theorem IsRot.pt {T : R3 ≃ₗ[ℝ] R3} (hT : IsRot T) (a b z : R3) : T (pt a b z) = pt (T a) (T b) z := by
  simp only [CriticalFields.pt, map_add, map_smul, hT.cross]

/-- A rotation is determined by an orthonormal pair. -/
theorem IsRot.ext {S T : R3 ≃ₗ[ℝ] R3} (hS : IsRot S) (hT : IsRot T) {a b : R3} (h : ON a b)
    (h1 : S a = T a) (h2 : S b = T b) : S = T := by
  ext1 p
  rw [← pt_fr h p, hS.pt, hT.pt, h1, h2]

/-- Any orthonormal pair can be taken to any other. -/
theorem exists_rot {a b a' b' : R3} (h : ON a b) (h' : ON a' b') : ∃ T, IsRot T ∧ T a = a' ∧ T b = b' := by
  have add : ∀ a b p q : R3, pt a b (p + q) = pt a b p + pt a b q := fun a b p q => by
    simp only [pt, Pi.add_apply, add_smul]; abel
  have smul : ∀ (a b : R3) (r : ℝ) (p : R3), pt a b (r • p) = r • pt a b p := fun a b r p => by
    simp only [pt, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
  have fadd : ∀ a b p q : R3, fr a b (p + q) = fr a b p + fr a b q := fun a b p q => by
    ext i; fin_cases i <;> simp [fr, add_dotProduct]
  have fsmul : ∀ (a b : R3) (r : ℝ) (p : R3), fr a b (r • p) = r • fr a b p := fun a b r p => by
    ext i; fin_cases i <;> simp [fr, smul_dotProduct]
  let T : R3 ≃ₗ[ℝ] R3 :=
    { toFun := fun p => pt a' b' (fr a b p)
      map_add' := fun p q => by rw [fadd, add]
      map_smul' := fun r p => by rw [fsmul, smul]; rfl
      invFun := fun p => pt a b (fr a' b' p)
      left_inv := fun p => by simp only [fr_pt h', pt_fr h]
      right_inv := fun p => by simp only [fr_pt h, pt_fr h'] }
  have hT : ∀ p, T p = pt a' b' (fr a b p) := fun _ => rfl
  have Ta : T a = a' := by rw [hT]; simp [pt, fr, h.pp, h.pv, dot_self_cross]
  have Tb : T b = b' := by rw [hT]; simp [pt, fr, h.vv, h.vp, dot_cross_self]
  refine ⟨T, ⟨fun p q => ?_, fun p q => ?_⟩, Ta, Tb⟩
  · nth_rw 2 [← pt_fr h p, ← pt_fr h q]
    rw [hT, hT, pt_dot h', pt_dot h]
  · -- both sides from the coordinates
    have key : ∀ {a b : R3}, ON a b → ∀ z y : R3, pt a b z ⨯₃ pt a b y = pt a b (z ⨯₃ y) := by
      intro a b h z y
      have e1 := h.cross_v; have e2 := h.cross_p
      have e1' : (a ⨯₃ b) ⨯₃ b = -a := by rw [← cross_anticomm, e1]
      have e2' : a ⨯₃ (a ⨯₃ b) = -b := by rw [← cross_anticomm, e2]
      have e3 : b ⨯₃ a = -(a ⨯₃ b) := (cross_anticomm a b).symm
      simp only [pt, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, e1, e2, e1', e2', e3]
      simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      module
    nth_rw 1 [← pt_fr h p, ← pt_fr h q]
    rw [key h, hT, fr_pt h, hT, hT, key h']

/-! ### Unit vectors on one line -/

theorem Same.symm {a b : R3} (h : Same a b) : Same b a := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm
theorem Same.trans {a b c : R3} (h : Same a b) (h' : Same b c) : Same a c := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)
theorem Same.map {a b : R3} (h : Same a b) (T : R3 ≃ₗ[ℝ] R3) : Same (T a) (T b) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (map_neg _ _)
theorem Same.dot_sq {a b c d : R3} (h : Same a c) (h' : Same b d) : (a ⬝ᵥ b) ^ 2 = (c ⬝ᵥ d) ^ 2 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp

theorem same_of_cross {a b : R3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (h : a ⨯₃ b = 0) : Same a b := by
  have h1 := (cross_zero_iff a b).1 h
  have e := smul_of_cross (fun h => by simp [h] at ha) h
  rw [ha, hb] at h1
  rw [ha, div_one] at e
  have : (a ⬝ᵥ b - 1) * (a ⬝ᵥ b + 1) = 0 := by linear_combination -h1
  rcases mul_eq_zero.1 this with h | h
  · left; rw [e, sub_eq_zero.1 h, one_smul]
  · right; rw [e, eq_neg_of_add_eq_zero_left h]; simp

theorem Same.cross {a b : R3} (h : Same a b) : a ⨯₃ b = 0 := by
  rcases h with rfl | rfl <;> simp

/-- Two unit vectors orthogonal to the same two lines. -/
theorem same_of_perp {a b w w' : R3} (hab : a ⨯₃ b ≠ 0) (h1 : w ⬝ᵥ w = 1) (h1' : w' ⬝ᵥ w' = 1)
    (wa : w ⬝ᵥ a = 0) (wb : w ⬝ᵥ b = 0) (wa' : w' ⬝ᵥ a = 0) (wb' : w' ⬝ᵥ b = 0) : Same w w' := by
  obtain ⟨r, -, e⟩ := perp_two hab (fun h => by simp [h] at h1) wa wb
  obtain ⟨s, -, e'⟩ := perp_two hab (fun h => by simp [h] at h1') wa' wb'
  exact same_of_cross h1 h1' (by rw [e, e']; simp)

/-! ### Half turns -/

theorem half_apply {v : R3} (hv : v ⬝ᵥ v = 1) (p : R3) : half v p = (2 * (v ⬝ᵥ p)) • v - p := by
  show (2 * (v ⬝ᵥ p) / (v ⬝ᵥ v)) • v - p = _
  rw [hv, div_one]

theorem half_sq (v : R3) : half v * half v = 1 := by
  ext1 p; exact (half v).left_inv p

theorem half_self {v : R3} (hv : v ⬝ᵥ v = 1) : half v v = v := by
  rw [half_apply hv, hv, mul_one, two_smul, add_sub_cancel_right]

theorem half_perp {v p : R3} (hv : v ⬝ᵥ v = 1) (h : v ⬝ᵥ p = 0) : half v p = -p := by
  rw [half_apply hv, h]; simp

theorem half_isRot {v : R3} (hv : v ⬝ᵥ v = 1) : IsRot (half v) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [half_apply hv, half_apply hv]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv,
      dotProduct_comm a v]; ring
  · have id : (v ⬝ᵥ v) • (a ⨯₃ b) = (v ⬝ᵥ a) • (v ⨯₃ b) + (v ⬝ᵥ b) • (a ⨯₃ v) + (v ⬝ᵥ (a ⨯₃ b)) • v := by
      ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [hv, one_smul] at id
    rw [half_apply hv, half_apply hv, half_apply hv]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, cross_self, smul_zero]
    have : (v ⬝ᵥ (a ⨯₃ b)) • v = a ⨯₃ b - (v ⬝ᵥ a) • (v ⨯₃ b) - (v ⬝ᵥ b) • (a ⨯₃ v) := by
      nth_rw 2 [id]; abel
    rw [mul_smul, this]; module

/-- Orthogonal axes: the product is the half turn about the third axis. -/
theorem half_mul {a b : R3} (h : ON a b) : half a * half b = half (a ⨯₃ b) := by
  refine ((half_isRot h.pp).mul (half_isRot h.vv)).ext (half_isRot h.ww) h ?_ ?_
  · rw [LinearEquiv.mul_apply, half_perp h.vv h.vp, map_neg, half_self h.pp,
      half_perp h.ww (by rw [dotProduct_comm]; exact dot_self_cross a b)]
  · rw [LinearEquiv.mul_apply, half_self h.vv, half_perp h.pp h.pv,
      half_perp h.ww (by rw [dotProduct_comm]; exact dot_cross_self a b)]

theorem half_ne_one {a : R3} (ha : a ⬝ᵥ a = 1) : half a ≠ 1 := by
  intro h
  obtain ⟨q, hq, -⟩ := exists_frame ha
  have := half_perp ha hq.pv
  rw [h] at this
  have h0 : q = 0 := self_eq_neg.1 this
  have := hq.vv
  simp [h0] at this

theorem half_inj {a b : R3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (h : half a = half b) : a ⨯₃ b = 0 := by
  have := half_self hb
  rw [← h, half_apply ha] at this
  have e : (2 * (a ⬝ᵥ b)) • a = (2 : ℝ) • b := by rw [two_smul, ← sub_eq_iff_eq_add, this]
  have : (2 : ℝ) • (a ⨯₃ b) = 0 := by rw [← map_smul, ← e, map_smul, cross_self, smul_zero]
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

theorem half_congr {a b : R3} (h : Same a b) : half a = half b := by
  rcases h with rfl | rfl
  · rfl
  · ext1 p
    show (2 * (-b ⬝ᵥ p) / (-b ⬝ᵥ -b)) • -b - p = (2 * (b ⬝ᵥ p) / (b ⬝ᵥ b)) • b - p
    simp [neg_div]

/-- Two half turns with product 1 have the same axis. -/
theorem half_two {a b : R3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (h : half a * half b = 1) : a ⨯₃ b = 0 :=
  half_inj ha hb (by rw [← mul_one (half a), ← half_sq b, ← mul_assoc, h, one_mul])

/-- **Three half turns with product 1**: the first two axes are orthogonal. -/
theorem half_three {a b c : R3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1)
    (h : half a * half b * half c = 1) : a ⬝ᵥ b = 0 := by
  have e : half a * half b = half c := by
    rw [← mul_one (half a * half b), ← half_sq c, ← mul_assoc, h, one_mul]
  have nab : a ⨯₃ b ≠ 0 := fun h0 => half_ne_one hc (by
    rw [← e, half_congr (same_of_cross ha hb h0), half_sq])
  have comm : half a * half b = half b * half a := by
    have : (half a * half b) * (half a * half b) = 1 := by rw [e, half_sq]
    calc half a * half b = half a * half b * ((half b * half a) * (half a * half b))⁻¹ := by
          rw [show (half b * half a) * (half a * half b) = half b * (half a * half a) * half b by group,
            half_sq, mul_one, half_sq, inv_one, mul_one]
      _ = (half b * half a)⁻¹⁻¹ * 1 := by
          rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
          have : (half b * half a)⁻¹ = half b * half a := by
            rw [inv_eq_iff_mul_eq_one]
            have i : (half a * half b)⁻¹ = half b * half a := by
              rw [inv_eq_iff_mul_eq_one, show half a * half b * (half b * half a) = half a * (half b * half b) * half a by group,
                half_sq, mul_one, half_sq]
            rw [← i, ← mul_inv_rev, this, inv_one]
          rw [this, this, mul_one]
      _ = _ := by rw [inv_inv, mul_one]
  have h1 := congrArg (fun T : R3 ≃ₗ[ℝ] R3 => T b) comm
  simp only [LinearEquiv.mul_apply, half_self hb] at h1
  have h2 : half a b = (b ⬝ᵥ half a b) • b := by
    have := half_apply hb (half a b)
    rw [← h1] at this
    have h3 : (2 : ℝ) • half a b = (2 : ℝ) • ((b ⬝ᵥ half a b) • b) := by
      rw [smul_smul, two_smul]; nth_rw 1 [this]; rw [sub_add_cancel]
    exact smul_right_injective _ two_ne_zero h3
  have h3 : (2 * (a ⬝ᵥ b)) • (b ⨯₃ a) = 0 := by
    have : b ⨯₃ half a b = 0 := by rw [h2, map_smul, cross_self, smul_zero]
    rw [half_apply ha, map_sub, map_smul, cross_self, sub_zero] at this
    exact this
  rcases smul_eq_zero.1 h3 with h | h
  · linarith
  · exact absurd h (cross_ne_comm nab)

/-- **Four half turns with product 1**: the four axes lie in one plane. -/
theorem half_four {a b c d : R3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hc : c ⬝ᵥ c = 1) (hd : d ⬝ᵥ d = 1)
    (hab : a ⨯₃ b ≠ 0) (h : half a * half b * half c * half d = 1) :
    (a ⨯₃ b) ⬝ᵥ c = 0 ∧ (a ⨯₃ b) ⬝ᵥ d = 0 := by
  set n := a ⨯₃ b with hn
  have na : a ⬝ᵥ n = 0 := dot_self_cross a b
  have nb : b ⬝ᵥ n = 0 := dot_cross_self a b
  have e1 : half c * half d = half b * half a := by
    have : half c * half d = (half a * half b)⁻¹ * (half a * half b * half c * half d) := by group
    rw [this, h, mul_one, inv_eq_iff_mul_eq_one,
      show half a * half b * (half b * half a) = half a * (half b * half b) * half a by group, half_sq, mul_one, half_sq]
  have e2 : half c (half d n) = n := by
    rw [← LinearEquiv.mul_apply, e1, LinearEquiv.mul_apply, half_perp ha na, map_neg, half_perp hb nb, neg_neg]
  have e3 : half d n = half c n := by
    have := congrArg (half c) e2
    rwa [← LinearEquiv.mul_apply, half_sq] at this
  rw [half_apply hd, half_apply hc, sub_left_inj] at e3
  by_cases h0 : c ⬝ᵥ n = 0
  · refine ⟨by rw [dotProduct_comm]; exact h0, ?_⟩
    rw [h0, mul_zero, zero_smul, smul_eq_zero] at e3
    rcases e3 with h | h
    · rw [dotProduct_comm]; linarith
    · simp [h] at hd
  · exfalso
    have : (2 * (c ⬝ᵥ n)) • (d ⨯₃ c) = 0 := by rw [← map_smul, ← e3, map_smul, cross_self, smul_zero]
    have hdc := (smul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero h0)
    rw [half_congr (same_of_cross hd hc hdc), half_sq] at e1
    exact cross_ne_comm hab (half_two hb ha e1.symm)

/-- A rotation that keeps two lines of a plane, not orthogonal to each other, and so the normal `v`
of the plane, is the identity or the half turn about `v`. -/
theorem fix_lines {D : R3 ≃ₗ[ℝ] R3} (hD : IsRot D) {v a b : R3} (va : ON v a) (vb : ON v b)
    (hab : a ⨯₃ b ≠ 0) (h0 : a ⬝ᵥ b ≠ 0) (h1 : Same (D a) a) (h2 : Same (D b) b) : D = 1 ∨ D = half v := by
  have hv : D (a ⨯₃ b) = a ⨯₃ b → D v = v := by
    intro h
    obtain ⟨r, -, e⟩ := perp_two hab (fun h => by have := va.pp; simp [h] at this) va.pv vb.pv
    rw [e, map_smul, h]
  have hd := hD.dot a b
  have hc := hD.cross a b
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hd hc
  · left; exact hD.ext IsRot.one va (hv hc) h1
  · rw [dotProduct_neg] at hd; exact absurd (neg_eq_self.1 hd) h0
  · rw [neg_dotProduct] at hd; exact absurd (neg_eq_self.1 hd) h0
  · right
    refine hD.ext (half_isRot va.pp) va ?_ ?_
    · rw [half_self va.pp]; exact hv (by rw [hc]; simp)
    · rw [h1, half_perp va.pp va.pv]

/-- **`IsRot` is `SO(3)`.** -/
theorem isRot_iff (T : R3 ≃ₗ[ℝ] R3) :
    IsRot T ↔ LinearMap.toMatrix' (T : R3 →ₗ[ℝ] R3) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  set M := LinearMap.toMatrix' (T : R3 →ₗ[ℝ] R3) with hM
  have hT : ∀ p, T p = M *ᵥ p := fun p => by
    rw [hM, LinearMap.toMatrix'_mulVec]; rfl
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  have col : ∀ i j, M i j = T (Pi.single j 1) i := fun i j => by rw [hT]; simp
  have e01 : (Pi.single 0 1 : R3) ⨯₃ Pi.single 1 1 = Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [cross_apply]
  have det : M.det = T (Pi.single 0 1) ⨯₃ T (Pi.single 1 1) ⬝ᵥ T (Pi.single 2 1) := by
    rw [Matrix.det_fin_three]
    simp only [col, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  constructor
  · intro h
    constructor
    · ext i j
      have := h.dot (Pi.single i 1) (Pi.single j 1)
      rw [Matrix.mul_apply]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (this.trans ?_)
      · show M k i * M k j = _
        rw [col, col]
      · rw [Matrix.one_apply]; simp [Pi.single_apply, eq_comm]
    · rw [det, ← h.cross, e01, h.dot]; simp
  · rintro ⟨h1, h2⟩
    have hd : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b := by
      intro a b
      rw [hT, hT, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
      have : Mᵀ * M = 1 := by simpa [Matrix.star_eq_conjTranspose] using h1
      rw [this, Matrix.vecMul_one]
    have on : ON (T (Pi.single 0 1)) (T (Pi.single 1 1)) :=
      ⟨by rw [hd]; simp, by rw [hd]; simp, by rw [hd]; simp⟩
    have on' : ON (Pi.single 0 1) (Pi.single 1 1) := ⟨by simp, by simp, by simp⟩
    obtain ⟨S, hS, S0, S1⟩ := exists_rot on' on
    have S2 : S (Pi.single 2 1) = T (Pi.single 2 1) := by
      rw [← e01, hS.cross, S0, S1, e01]
      have a := pt_fr on (T (Pi.single 2 1))
      rw [pt, fr] at a
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hd] at a
      rw [dotProduct_comm (T (Pi.single 2 1)), ← det, h2] at a
      rw [← a]; simp
    have : T = S := by
      apply LinearEquiv.toLinearMap_injective
      apply LinearMap.pi_ext'
      intro i; ext1
      fin_cases i
      · exact S0.symm
      · exact S1.symm
      · exact S2.symm
    rw [this]; exact hS

end LocalAngles
