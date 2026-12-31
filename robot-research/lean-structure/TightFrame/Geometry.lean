import TightFrame.Statement
import TightFrame.Sums
import TightFrame.Conf
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # From a placement to the equations of `Conf` (sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules

namespace TightFrame

/-- (2) for six unit vectors in 3-space with `∑ P = 2 I`, here three and three. -/
theorem triple_products {a b : Fin 3 → E} (ha : ∀ i, ⟪a i, a i⟫_ℝ = 1) (hb : ∀ i, ⟪b i, b i⟫_ℝ = 1)
    (f : ∀ u v : E, ∑ i, ⟪a i, u⟫_ℝ * ⟪a i, v⟫_ℝ + ∑ i, ⟪b i, u⟫_ℝ * ⟪b i, v⟫_ℝ = 2 * ⟪u, v⟫_ℝ) :
    ⟪a 0, a 1⟫_ℝ * ⟪a 1, a 2⟫_ℝ * ⟪a 2, a 0⟫_ℝ = -(⟪b 0, b 1⟫_ℝ * ⟪b 1, b 2⟫_ℝ * ⟪b 2, b 0⟫_ℝ) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j => a i j
  let B : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j => b i j
  have gA : A * A.transpose = .of fun i j => ⟪a i, a j⟫_ℝ := by
    ext i j; simp [A, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  have gB : B * B.transpose = .of fun i j => ⟪b i, b j⟫_ℝ := by
    ext i j; simp [B, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  have fr : A.transpose * A = (2 : ℝ) • (1 - ((1 / 2 : ℝ) • B.transpose) * B) := by
    ext i j
    have h := f (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have e : ⟪(EuclideanSpace.single i 1 : E), EuclideanSpace.single j 1⟫_ℝ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      rw [EuclideanSpace.inner_single_left]; simp [Matrix.one_apply, eq_comm]
    rw [e] at h
    simp only [EuclideanSpace.inner_single_right, map_one, one_mul, RCLike.conj_to_real] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, A, B, Matrix.of_apply]
    have e2 : ∑ x, 1 / 2 * b x i * b x j = 1 / 2 * ∑ x, b x i * b x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e2]; linarith
  have d : (A * A.transpose).det = 8 * (1 - (1 / 2 : ℝ) • (B * B.transpose)).det := by
    rw [Matrix.det_mul_comm, fr, Matrix.det_smul, Matrix.det_one_sub_mul_comm, Matrix.mul_smul]
    norm_num
  rw [gA, gB, Matrix.det_fin_three, Matrix.det_fin_three] at d
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ha, hb] at d
  norm_num [Fin.ext_iff] at d
  have A3 := f (a 0) (a 0); have A4 := f (a 1) (a 1); have A5 := f (a 2) (a 2)
  have B3 := f (b 0) (b 0); have B4 := f (b 1) (b 1); have B5 := f (b 2) (b 2)
  simp only [Fin.sum_univ_three, ha, hb] at A3 A4 A5 B3 B4 B5
  rw [real_inner_comm (a 0) (a 1), real_inner_comm (a 1) (a 2), real_inner_comm (a 0) (a 2), real_inner_comm (b 0) (b 1),
    real_inner_comm (b 1) (b 2), real_inner_comm (b 0) (b 2)] at *
  simp only [real_inner_comm (a 0) (b _), real_inner_comm (a 1) (b _), real_inner_comm (a 2) (b _)] at *
  nlinarith

theorem IsBase.smul_first {u v w : E} (h : IsBase ![u, v, w]) {r : ℝ} (hr : r ≠ 0) : IsBase ![r • u, v, w] where
  ne_zero k := by
    have := h.ne_zero k
    fin_cases k
    exacts [smul_ne_zero hr this, this, this]
  orth k l hkl := by
    have := h.orth k l hkl
    fin_cases k <;> fin_cases l <;> first | exact (hkl rfl).elim | skip
    all_goals simp_all [real_inner_smul_left, real_inner_smul_right]
  card := h.card

/-- A vector at a right angle to two rays of a base is on the third. -/
theorem IsBase.eq_second {u v w z : E} (h : IsBase ![u, v, w]) (hu : ⟪u, z⟫_ℝ = 0) (hw : ⟪w, z⟫_ℝ = 0) : ∃ r : ℝ, z = r • v := by
  have s := h.sum_proj z
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, proj, hu, hw, zero_div, zero_smul,
    zero_add, add_zero] at s
  exact ⟨_, s.symm⟩

/-- The graph of a shape. -/
def Shape.adj (S : Shape) (x y : Fin 6) : Bool := decide (∃ i, S.target (x, i) = y)

theorem Shape.adj_iff (S : Shape) {x y : Fin 6} : S.adj x y = true ↔ ∃ i, S.target (x, i) = y := by simp [Shape.adj]

theorem Shape.adj_target (S : Shape) (a : Arc) : S.adj a.1 (S.target a) = true := S.adj_iff.2 ⟨a.2, rfl⟩

/-- The matchings of a shape. -/
def Shape.pairs (S : Shape) (k : Fin 4) (j : Fin 3) : Pr := ((S.last (k, j)).1, S.target (S.last (k, j)))

section
variable {S : Shape} {x : Ray → E} (h : IsPlacement S x)

/-- The unit vector of a centre. -/
noncomputable def unit (x : Ray → E) (v : Fin 6) : E := (‖x (.c v)‖)⁻¹ • x (.c v)

include h

theorem IsPlacement.inv_ne (v : Fin 6) : (‖x (.c v)‖)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (h.ne_zero _))

theorem IsPlacement.unit_self (v : Fin 6) : ⟪unit x v, unit x v⟫_ℝ = 1 := by
  have := norm_ne_zero_iff.2 (h.ne_zero (.c v))
  rw [unit, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp

theorem IsPlacement.not_unit {w : Ray} {v : Fin 6} (hw : w ≠ .c v) (r : ℝ) : unit x v ≠ r • x w := by
  intro e
  refine h.not_parallel w (.c v) hw (‖x (.c v)‖ * r) ?_
  rw [mul_smul, ← e, unit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (h.ne_zero _)), one_smul]

theorem IsPlacement.not_units {v w : Fin 6} (hw : w ≠ v) (r : ℝ) : unit x v ≠ r • unit x w := by
  rw [unit.eq_1 x w, smul_smul]; exact h.not_unit (by simpa using hw) _

theorem IsPlacement.first' (v : Fin 6) : IsBase ![unit x v, x (.n (v, 0)), x (.n (v, 1))] := (h.first v).smul_first (h.inv_ne v)

theorem IsPlacement.second' (a : Arc) : IsBase ![unit x (S.target a), x (.n a), x (.p a)] := (h.second a).smul_first (h.inv_ne _)

/-- `∑ P(x) = 2 I`. -/
theorem IsPlacement.frame (u v : E) : ∑ z, ⟪unit x z, u⟫_ℝ * ⟪unit x z, v⟫_ℝ = 2 * ⟪u, v⟫_ℝ := by
  have d := directed_sum S.target id (Equiv.refl _) S.last (unit x) (fun a => x (.n a)) (fun a => x (.p a)) h.first' h.second' h.third v
  simp only [S.indegree, id] at d
  have e : ∀ z : Fin 6, ((Finset.univ.filter fun i : Fin 6 => i = z).card : ℝ) = 1 := fun z => by
    rw [Finset.filter_eq' Finset.univ z]; simp
  simp only [e] at d
  have := congrArg (fun w => ⟪u, w⟫_ℝ) d
  simp only [inner_sum, real_inner_smul_right, proj, h.unit_self] at this
  norm_num at this
  rw [← this]
  exact Finset.sum_congr rfl fun z _ => by rw [real_inner_comm u (unit x z)]; ring

/-- `p(x,y)` is on the line of `x - D y`. -/
theorem IsPlacement.p_eq (a : Arc) : ∃ r : ℝ, r ≠ 0 ∧
    r • x (.p a) = unit x a.1 - ⟪unit x a.1, unit x (S.target a)⟫_ℝ • unit x (S.target a) := by
  have b := h.second' a
  have o : ⟪x (.n a), unit x a.1⟫_ℝ = 0 := by
    obtain ⟨v, i⟩ := a
    fin_cases i
    exacts [(h.first' v).orth 1 0 (by decide), (h.first' v).orth 2 0 (by decide)]
  have s := b.sum_proj (unit x a.1)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, proj, o, h.unit_self, zero_div, zero_smul,
    add_zero, div_one] at s
  rw [real_inner_comm] at s
  refine ⟨_, ?_, eq_sub_of_add_eq' s⟩
  intro r0
  rw [r0, zero_smul, add_zero] at s
  exact h.not_units (S.loopless a) _ s.symm

theorem IsPlacement.dot_ne (a : Arc) : ⟪unit x a.1, unit x (S.target a)⟫_ℝ ≠ 0 := by
  intro e
  obtain ⟨r, -, hr⟩ := h.p_eq a
  rw [e, zero_smul, sub_zero] at hr
  exact h.not_unit (w := .p a) (by simp) r hr.symm

theorem IsPlacement.dot_lt {v w : Fin 6} (hvw : v ≠ w) : ⟪unit x v, unit x w⟫_ℝ ^ 2 < 1 := by
  have n : unit x v - ⟪unit x v, unit x w⟫_ℝ • unit x w ≠ 0 := sub_ne_zero.2 (h.not_units hvw.symm _)
  have := real_inner_self_pos.2 n
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h.unit_self,
    real_inner_comm (unit x v) (unit x w)] at this
  nlinarith

/-- (3) -/
theorem IsPlacement.dot_tri (v : Fin 6) : ⟪unit x (S.target (v, 0)), unit x (S.target (v, 1))⟫_ℝ =
    ⟪unit x v, unit x (S.target (v, 0))⟫_ℝ * ⟪unit x v, unit x (S.target (v, 1))⟫_ℝ := by
  have e := (h.first' v).inner (unit x (S.target (v, 0))) (unit x (S.target (v, 1)))
  have o0 : ⟪x (.n (v, 0)), unit x (S.target (v, 0))⟫_ℝ = 0 := (h.second' (v, 0)).orth 1 0 (by decide)
  have o1 : ⟪x (.n (v, 1)), unit x (S.target (v, 1))⟫_ℝ = 0 := (h.second' (v, 1)).orth 1 0 (by decide)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h.unit_self, o0, o1, zero_mul, mul_zero,
    zero_div, add_zero, div_one] at e
  exact e

theorem IsPlacement.tri {v y z : Fin 6} (hy : S.adj v y = true) (hz : S.adj v z = true) (hyz : y ≠ z) :
    ⟪unit x y, unit x z⟫_ℝ = ⟪unit x v, unit x y⟫_ℝ * ⟪unit x v, unit x z⟫_ℝ := by
  obtain ⟨i, rfl⟩ := S.adj_iff.1 hy
  obtain ⟨j, rfl⟩ := S.adj_iff.1 hz
  fin_cases i <;> fin_cases j
  · exact (hyz rfl).elim
  · exact h.dot_tri v
  · rw [real_inner_comm, mul_comm]; exact h.dot_tri v
  · exact (hyz rfl).elim

/-- The dot of two representatives of type `p`. -/
theorem IsPlacement.orth_eq {a b : Arc} (o : ⟪x (.p a), x (.p b)⟫_ℝ = 0) :
    ⟪unit x a.1, unit x b.1⟫_ℝ - ⟪unit x a.1, unit x (S.target a)⟫_ℝ * ⟪unit x (S.target a), unit x b.1⟫_ℝ -
      ⟪unit x b.1, unit x (S.target b)⟫_ℝ * ⟪unit x a.1, unit x (S.target b)⟫_ℝ +
      ⟪unit x a.1, unit x (S.target a)⟫_ℝ * ⟪unit x b.1, unit x (S.target b)⟫_ℝ * ⟪unit x (S.target a), unit x (S.target b)⟫_ℝ = 0 := by
  obtain ⟨r, -, hr⟩ := h.p_eq a
  obtain ⟨s, -, hs⟩ := h.p_eq b
  have e : ⟪r • x (.p a), s • x (.p b)⟫_ℝ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, o]; ring
  rw [hr, hs] at e
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at e
  linarith

/-- `x → y → z`: the two rays of type `p` are not orthogonal. -/
theorem IsPlacement.not_path {a b : Arc} (o : ⟪x (.p b), x (.p a)⟫_ℝ = 0) : S.target a ≠ b.1 := by
  intro e
  obtain ⟨s, -, hs⟩ := h.p_eq b
  have p1 : ⟪unit x b.1, x (.p a)⟫_ℝ = 0 := by rw [← e]; exact (h.second' a).orth 0 2 (by decide)
  have p2 : ⟪unit x (S.target b), x (.p a)⟫_ℝ = 0 := by
    have := congrArg (fun w => ⟪w, x (.p a)⟫_ℝ) hs
    simp only [inner_sub_left, real_inner_smul_left, o, p1, mul_zero, zero_sub] at this
    exact (mul_eq_zero.1 (neg_eq_zero.1 this.symm)).resolve_left (h.dot_ne b)
  obtain ⟨r, hr⟩ := (h.second' b).eq_second p2 o
  exact h.not_parallel (.n b) (.p a) (by simp) r hr

/-- Two orthogonal rays of type `p` come from disjoint arcs. -/
theorem IsPlacement.disjoint {a b : Arc} (ab : a ≠ b) (o : ⟪x (.p a), x (.p b)⟫_ℝ = 0) :
    a.1 ≠ b.1 ∧ a.1 ≠ S.target b ∧ S.target a ≠ b.1 ∧ S.target a ≠ S.target b := by
  have o' : ⟪x (.p b), x (.p a)⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
  refine ⟨fun e => ?_, (h.not_path o).symm, h.not_path o', fun e => ?_⟩
  · have f := h.orth_eq o
    have tt : S.target a ≠ S.target b := by
      obtain ⟨v, i⟩ := a
      obtain ⟨w, j⟩ := b
      dsimp only at e; subst e
      fin_cases i <;> fin_cases j
      exacts [(ab rfl).elim, S.simple v, (S.simple v).symm, (ab rfl).elim]
    have t := h.tri (S.adj_target a) (e ▸ S.adj_target b) tt
    have l1 := h.dot_lt (S.loopless a).symm
    have l2 := h.dot_lt (S.loopless b).symm
    rw [← e] at f l2
    rw [t, h.unit_self, real_inner_comm (unit x a.1) (unit x (S.target a))] at f
    nlinarith [mul_pos (sub_pos.2 l1) (sub_pos.2 l2)]
  · have p1 : ⟪unit x (S.target a), x (.p b)⟫_ℝ = 0 := by rw [e]; exact (h.second' b).orth 0 2 (by decide)
    obtain ⟨r, hr⟩ := (h.second' a).eq_second p1 o
    exact h.not_parallel (.n a) (.p b) (by simp) r hr

/-- **The equations.** -/
theorem IsPlacement.conf : Conf S.adj (fun v w => ⟪unit x v, unit x w⟫_ℝ) S.pairs where
  symm v w := real_inner_comm _ _
  diag := h.unit_self
  sq v w := by
    rw [← h.frame]
    exact Finset.sum_congr rfl fun z _ => by rw [real_inner_comm (unit x v)]
  ne v w hvw := by
    obtain ⟨i, rfl⟩ := S.adj_iff.1 hvw
    exact h.dot_ne (v, i)
  lt _ _ := h.dot_lt
  tri _ _ _ := h.tri
  comp e he := by
    have b : Function.Bijective e := Finite.injective_iff_bijective.1 he
    refine triple_products (a := fun i => unit x (![e 0, e 1, e 2] i)) (b := fun i => unit x (![e 3, e 4, e 5] i))
      (fun _ => h.unit_self _) (fun _ => h.unit_self _) fun u v => ?_
    rw [← h.frame, ← (Equiv.ofBijective e b).sum_comp]
    simp only [Fin.sum_univ_six, Fin.sum_univ_three, Equiv.ofBijective_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  arcs k j := S.adj_target _
  disj k i j hij := by
    have := h.disjoint (a := S.last (k, i)) (b := S.last (k, j)) (fun e => hij (by simpa using S.last.injective e))
      ((h.third k).orth i j hij)
    simp only [dis, Shape.pairs, Bool.and_eq_true]
    exact ⟨⟨⟨decide_eq_true this.1, decide_eq_true this.2.1⟩, decide_eq_true this.2.2.1⟩, decide_eq_true this.2.2.2⟩
  orth k i j hij := h.orth_eq ((h.third k).orth i j hij)
  cover a ha := by
    obtain ⟨i, hi⟩ := S.adj_iff.1 ha
    refine ⟨(S.last.symm (a.1, i)).1, (S.last.symm (a.1, i)).2, ?_⟩
    simp only [Shape.pairs, Prod.mk.eta, Equiv.apply_symm_apply, hi]

end
end TightFrame
