import CriticalFields.Leaf

/-! # Turning a frame about one axis: rational circle, forbidden positions, recovery of the parameter
(049c, section 3) -/

open scoped Matrix

namespace CriticalFields

/-- Coordinate vectors. -/
abbrev R3 := Fin 3 → ℝ

/-- All coordinates of `p` lie in `F`. -/
def In (F : Subfield ℝ) (p : R3) : Prop := ∀ i, p i ∈ F

section
variable {F : Subfield ℝ} {p q : R3}

theorem In.dot (hp : In F p) (hq : In F q) : p ⬝ᵥ q ∈ F := by
  rw [dotProduct]; exact F.sum_mem fun i _ => F.mul_mem (hp i) (hq i)
theorem In.cross (hp : In F p) (hq : In F q) : In F (p ⨯₃ q) := by
  intro i; rw [cross_apply]
  fin_cases i <;> exact F.sub_mem (F.mul_mem (hp _) (hq _)) (F.mul_mem (hp _) (hq _))
theorem In.smul {r : ℝ} (hr : r ∈ F) (hp : In F p) : In F (r • p) := fun i => F.mul_mem hr (hp i)
theorem In.add (hp : In F p) (hq : In F q) : In F (p + q) := fun i => F.add_mem (hp i) (hq i)
theorem In.sub (hp : In F p) (hq : In F q) : In F (p - q) := fun i => F.sub_mem (hp i) (hq i)
end

/-! ### Orthonormal pairs -/

/-- `p`, `v` have length 1 and are orthogonal; the third vector of the frame is `p ⨯₃ v`. -/
structure ON (p v : R3) : Prop where
  pp : p ⬝ᵥ p = 1
  vv : v ⬝ᵥ v = 1
  pv : p ⬝ᵥ v = 0

theorem ON.vp {p v : R3} (h : ON p v) : v ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact h.pv

theorem ON.ww {p v : R3} (h : ON p v) : (p ⨯₃ v) ⬝ᵥ (p ⨯₃ v) = 1 := by
  rw [cross_dot_cross, h.pp, h.vv, h.pv]; ring

/-- `v × (p × v) = p`. -/
theorem ON.cross_v {p v : R3} (h : ON p v) : v ⨯₃ (p ⨯₃ v) = p := by
  have a := h.vv; have b := h.pv
  simp only [dotProduct, Fin.sum_univ_three] at a b
  ext i; fin_cases i <;> simp [cross_apply]
  · linear_combination p 0 * a - v 0 * b
  · linear_combination p 1 * a - v 1 * b
  · linear_combination p 2 * a - v 2 * b

/-- `(p × v) × p = v`. -/
theorem ON.cross_p {p v : R3} (h : ON p v) : (p ⨯₃ v) ⨯₃ p = v := by
  have a := h.pp; have b := h.pv
  simp only [dotProduct, Fin.sum_univ_three] at a b
  ext i; fin_cases i <;> simp [cross_apply]
  · linear_combination v 0 * a - p 0 * b
  · linear_combination v 1 * a - p 1 * b
  · linear_combination v 2 * a - p 2 * b

theorem ON.symm {p v : R3} (h : ON p v) : ON v p := ⟨h.vv, h.pp, h.vp⟩

theorem ON.right {p v : R3} (h : ON p v) : ON p (p ⨯₃ v) := ⟨h.pp, h.ww, dot_self_cross p v⟩
theorem ON.right' {p v : R3} (h : ON p v) : ON v (p ⨯₃ v) := ⟨h.vv, h.ww, dot_cross_self p v⟩

/-- Lines are different iff Cauchy-Schwarz is strict. -/
theorem cross_zero_iff (x y : R3) : x ⨯₃ y = 0 ↔ (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) * (x ⬝ᵥ y) = 0 := by
  rw [← dotProduct_self_eq_zero, cross_dot_cross, dotProduct_comm y x]

theorem ON.cross_ne {p v : R3} (h : ON p v) : p ⨯₃ v ≠ 0 := by
  rw [Ne, cross_zero_iff, h.pp, h.vv, h.pv]; norm_num

theorem cross_ne_comm {x y : R3} (h : x ⨯₃ y ≠ 0) : y ⨯₃ x ≠ 0 := by
  rw [← cross_anticomm]; exact neg_ne_zero.2 h

/-- The vector with coordinates `z` in the frame `p, v, p × v`. -/
def pt (p v z : R3) : R3 := z 0 • p + z 1 • v + z 2 • (p ⨯₃ v)

theorem pt_dot {p v : R3} (h : ON p v) (z y : R3) : pt p v z ⬝ᵥ pt p v y = z ⬝ᵥ y := by
  have a := dot_self_cross p v
  have b := dot_cross_self p v
  have a' : (p ⨯₃ v) ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact a
  have b' : (p ⨯₃ v) ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact b
  simp only [pt, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h.pp, h.vv, h.pv,
    h.vp, h.ww, a, b, a', b', smul_eq_mul]
  simp only [dotProduct, Fin.sum_univ_three]; ring

theorem pt_cross {p v : R3} (h : ON p v) (z y : R3) : pt p v z ⨯₃ pt p v y = 0 ↔ z ⨯₃ y = 0 := by
  rw [cross_zero_iff, cross_zero_iff, pt_dot h, pt_dot h, pt_dot h]

theorem pt_in {F : Subfield ℝ} {p v z : R3} (hp : In F p) (hv : In F v) (hz : In F z) : In F (pt p v z) :=
  ((hp.smul (hz 0)).add (hv.smul (hz 1))).add ((hp.cross hv).smul (hz 2))

/-- **A frame about `p` with coordinates in every field that contains those of `p`**: the image of the
second axis under the reflection that takes the first axis to `p`. -/
theorem exists_frame {p : R3} (hp : p ⬝ᵥ p = 1) : ∃ q, ON p q ∧ ∀ F : Subfield ℝ, In F p → In F q := by
  have h := hp
  simp only [dotProduct, Fin.sum_univ_three] at h
  by_cases h1 : p 0 = 1
  · have h2 : p 1 = 0 ∧ p 2 = 0 := by
      rw [h1] at h
      constructor <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    refine ⟨![0, 1, 0], ⟨hp, by simp [dotProduct, Fin.sum_univ_three], ?_⟩, fun F _ i => ?_⟩
    · simp [dotProduct, Fin.sum_univ_three, h2.1]
    · fin_cases i
      · exact F.zero_mem
      · exact F.one_mem
      · exact F.zero_mem
  · have hn : 1 - p 0 ≠ 0 := fun e => h1 (by linarith)
    refine ⟨![p 1, 1 - p 1 * p 1 / (1 - p 0), -(p 1 * p 2) / (1 - p 0)], ⟨hp, ?_, ?_⟩, fun F hF i => ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp
      linear_combination (p 1 ^ 2) * h
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp
      linear_combination (-p 1) * h
    · have hd := F.sub_mem F.one_mem (hF 0)
      fin_cases i
      · exact hF 1
      · exact F.sub_mem F.one_mem (F.div_mem (F.mul_mem (hF 1) (hF 1)) hd)
      · exact F.div_mem (F.neg_mem (F.mul_mem (hF 1) (hF 2))) hd

/-! ### The circle -/

/-- `C(t) = (1-t²)/(1+t²)`. -/
noncomputable def Co (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
/-- `S(t) = 2t/(1+t²)`. -/
noncomputable def Si (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)

theorem circle (t : ℝ) : Co t ^ 2 + Si t ^ 2 = 1 := by
  have : 1 + t ^ 2 ≠ 0 := by positivity
  unfold Co Si; field_simp; ring

/-- The parameter is a rational function of the point. -/
theorem param (t : ℝ) : t = Si t / (1 + Co t) := by
  have : 1 + t ^ 2 ≠ 0 := by positivity
  have e : 1 + Co t = 2 / (1 + t ^ 2) := by unfold Co; field_simp; ring
  rw [e]; unfold Si; field_simp

theorem Co_mem {F : Subfield ℝ} {t : ℝ} (h : t ∈ F) : Co t ∈ F :=
  F.div_mem (F.sub_mem F.one_mem (F.pow_mem h 2)) (F.add_mem F.one_mem (F.pow_mem h 2))
theorem Si_mem {F : Subfield ℝ} {t : ℝ} (h : t ∈ F) : Si t ∈ F :=
  F.div_mem (F.mul_mem (ofNat_mem F 2) h) (F.add_mem F.one_mem (F.pow_mem h 2))
theorem param_mem {F : Subfield ℝ} {t : ℝ} (hc : Co t ∈ F) (hs : Si t ∈ F) : t ∈ F := by
  rw [param t]; exact F.div_mem hs (F.add_mem F.one_mem hc)

/-- `q` turned about `p`. -/
noncomputable def rot (p q : R3) (t : ℝ) : R3 := Co t • q + Si t • (p ⨯₃ q)

theorem rot_dot_q {p q : R3} (h : ON p q) (t : ℝ) : rot p q t ⬝ᵥ q = Co t := by
  have b' : (p ⨯₃ q) ⬝ᵥ q = 0 := by rw [dotProduct_comm]; exact dot_cross_self p q
  simp [rot, h.vv, b']

theorem rot_dot_r {p q : R3} (h : ON p q) (t : ℝ) : rot p q t ⬝ᵥ (p ⨯₃ q) = Si t := by
  simp [rot, h.ww]

theorem ON.rot {p q : R3} (h : ON p q) (t : ℝ) : ON p (rot p q t) := by
  refine ⟨h.pp, ?_, ?_⟩
  · nth_rw 2 [CriticalFields.rot]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, rot_dot_q h, rot_dot_r h, smul_eq_mul,
      smul_eq_mul, ← circle t]; ring
  · simp [CriticalFields.rot, h.pv]

theorem rot_in {F : Subfield ℝ} {p q : R3} {t : ℝ} (hp : In F p) (hq : In F q) (ht : t ∈ F) :
    In F (rot p q t) := (hq.smul (Co_mem ht)).add ((hp.cross hq).smul (Si_mem ht))

/-- **The parameter comes back** from `p`, `q` and the turned vector. -/
theorem rot_param {F : Subfield ℝ} {p q : R3} {t : ℝ} (h : ON p q) (hp : In F p) (hq : In F q)
    (hr : In F (rot p q t)) : t ∈ F :=
  param_mem (by rw [← rot_dot_q h t]; exact hr.dot hq) (by rw [← rot_dot_r h t]; exact hr.dot (hp.cross hq))

/-! ### Only finitely many bad positions -/

/-- `x` is neither orthogonal to `a` nor on the same line. -/
def Avoid (x a : R3) : Prop := x ⬝ᵥ a ≠ 0 ∧ x ⨯₃ a ≠ 0

theorem quad_finite {a b c : ℝ} (h : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    {t : ℝ | a * t ^ 2 + b * t + c = 0}.Finite := by
  set P : Polynomial ℝ := .C a * .X ^ 2 + .C b * .X + .C c with hP
  have : P ≠ 0 := by
    intro e
    refine h ⟨?_, ?_, ?_⟩
    · have := congrArg (Polynomial.coeff · 2) e; simpa [hP, Polynomial.coeff_X, Polynomial.coeff_C] using this
    · have := congrArg (Polynomial.coeff · 1) e; simpa [hP, Polynomial.coeff_X, Polynomial.coeff_C] using this
    · have := congrArg (Polynomial.coeff · 0) e; simpa [hP, Polynomial.coeff_X, Polynomial.coeff_C] using this
  refine (Polynomial.finite_setOfPred_isRoot this).subset fun t ht => ?_
  simpa [hP, Polynomial.IsRoot] using ht

/-- A vector off the axis `p` of the turning frame is orthogonal to `a` at finitely many positions. -/
theorem bad_finite {p q z a : R3} (h : ON p q) (hz : z 1 ≠ 0 ∨ z 2 ≠ 0) (ha : p ⨯₃ a ≠ 0) :
    {t : ℝ | pt p (rot p q t) z ⬝ᵥ a = 0}.Finite := by
  set P := z 0 * (p ⬝ᵥ a)
  set Q := q ⬝ᵥ a with hQ
  set R := (p ⨯₃ q) ⬝ᵥ a with hR
  have hw : ∀ t, p ⨯₃ rot p q t = Co t • (p ⨯₃ q) - Si t • q := by
    intro t
    have : p ⨯₃ (p ⨯₃ q) = -q := by rw [← cross_anticomm, h.cross_p]
    simp [rot, this, sub_eq_add_neg]
  have key : ∀ t, pt p (rot p q t) z ⬝ᵥ a = ((P - (z 1 * Q + z 2 * R)) * t ^ 2
      + 2 * (z 1 * R - z 2 * Q) * t + (P + (z 1 * Q + z 2 * R))) / (1 + t ^ 2) := by
    intro t
    have n : 1 + t ^ 2 ≠ 0 := by positivity
    have : pt p (rot p q t) z ⬝ᵥ a = P + z 1 * (Co t * Q + Si t * R) + z 2 * (Co t * R - Si t * Q) := by
      rw [pt, hw]
      simp only [rot, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rfl
    rw [this]; unfold Co Si; field_simp; ring
  refine (quad_finite (a := P - (z 1 * Q + z 2 * R)) (b := 2 * (z 1 * R - z 2 * Q))
    (c := P + (z 1 * Q + z 2 * R)) ?_).subset fun t ht => ?_
  · rintro ⟨e1, e2, e3⟩
    have b1 : z 1 * Q + z 2 * R = 0 := by linarith
    have b2 : z 1 * R - z 2 * Q = 0 := by linarith
    have hs : 0 < z 1 ^ 2 + z 2 ^ 2 := by
      rcases hz with h | h
      · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
      · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
    have hQ0 : Q = 0 := by
      have : (z 1 ^ 2 + z 2 ^ 2) * Q = 0 := by linear_combination z 1 * b1 - z 2 * b2
      exact (mul_eq_zero.1 this).resolve_left hs.ne'
    have hR0 : R = 0 := by
      have : (z 1 ^ 2 + z 2 ^ 2) * R = 0 := by linear_combination z 2 * b1 + z 1 * b2
      exact (mul_eq_zero.1 this).resolve_left hs.ne'
    apply ha
    have : p ⨯₃ a = Q • (p ⨯₃ q) - R • q := by
      nth_rw 1 [← h.cross_v]
      rw [hQ, hR]
      ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [this, hQ0, hR0]; simp
  · rw [Set.mem_ofPred_eq, key, div_eq_zero_iff] at ht
    exact ht.resolve_right (by positivity)

/-- **A good position exists**, with parameter `s + m` for a natural number `m`. -/
theorem exists_turn {p q : R3} (h : ON p q) (s : ℝ) (Z A : Finset R3)
    (hZ : ∀ z ∈ Z, z 1 ≠ 0 ∨ z 2 ≠ 0) (hA : ∀ a ∈ A, p ⨯₃ a ≠ 0) :
    ∃ m : ℕ, ∀ z ∈ Z, ∀ a ∈ A, Avoid (pt p (rot p q (s + m)) z) a := by
  classical
  have fin : (⋃ z ∈ Z, ⋃ a ∈ A, ({t : ℝ | pt p (rot p q t) z ⬝ᵥ a = 0} ∪
      {t : ℝ | pt p (rot p q t) z ⬝ᵥ (a ⨯₃ p) = 0})).Finite := by
    refine Z.finite_toSet.biUnion fun z hz => A.finite_toSet.biUnion fun a ha =>
      (bad_finite h (hZ z hz) (hA a ha)).union (bad_finite h (hZ z hz) ?_)
    -- `p × (a × p)` is not zero: `a × p` is not zero and orthogonal to `p`
    have n := cross_ne_comm (hA a ha)
    rw [Ne, cross_zero_iff, h.pp, dot_cross_self a p]
    simpa using n
  have inj : Function.Injective fun m : ℕ => s + (m : ℝ) := fun m n e => by simpa using e
  obtain ⟨m, hm⟩ := (fin.preimage inj.injOn).infinite_compl.nonempty
  refine ⟨m, fun z hz a ha => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, not_exists, Set.mem_union, not_or] at hm
  obtain ⟨h1, h2⟩ := hm z hz a ha
  refine ⟨h1, fun e => h2 ?_⟩
  -- if `x × a = 0` then `x · (a × p) = p · (x × a) = 0`
  show _ ⬝ᵥ _ = 0
  rw [triple_product_permutation, triple_product_permutation, e, dotProduct_zero]

end CriticalFields
