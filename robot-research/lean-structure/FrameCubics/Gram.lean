import FrameCubics.Main
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! # Inner products of frame polynomials and determinants of squared cosines (067, section 3) -/

open scoped InnerProductSpace
open TriangleRules (E)

namespace FrameCubics

variable {V : Type*} {x : V → E} {T : Set (Finset V)}

theorem inner_single (a : E) (i : Fin 3) : ⟪a, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = a i := by
  rw [EuclideanSpace.inner_single_right]; simp

/-- `frameForm a b c` is the polarisation of `framePoly a b c`. -/
theorem frameForm_diag (a b c s : E) : frameForm a b c s s s = framePoly a b c s := by
  simp only [frameForm, framePoly]; ring

theorem frameForm_cubic (a b c : E) : IsCubic (frameForm a b c) where
  add s s' y z := by simp only [frameForm, inner_add_right]; ring
  smul r s y z := by simp only [frameForm, inner_smul_right]; ring
  swap s y z := by simp only [frameForm]; ring
  swap' s y z := by simp only [frameForm]; ring

/-- Pairing with the tensor of a frame is evaluation on the frame. -/
theorem tensorInner_frame {C : E → E → E → ℝ} (hC : IsCubic C) (a b c : E) :
    tensorInner C (frameForm a b c) = C a b c := by
  set e : Fin 3 → E := fun i => EuclideanSpace.single i 1 with he
  have ex : ∀ y : E, y = y 0 • e 0 + y 1 • e 1 + y 2 • e 2 := by
    intro y; ext i; fin_cases i <;> simp [he]
  have s1 : ∀ i j k, C (e j) (e i) (e k) = C (e i) (e j) (e k) := fun i j k => hC.swap _ _ _
  have s2 : ∀ i j k, C (e i) (e k) (e j) = C (e i) (e j) (e k) := fun i j k => hC.swap' _ _ _
  have ev : C a b c = C (a 0 • e 0 + a 1 • e 1 + a 2 • e 2) (b 0 • e 0 + b 1 • e 1 + b 2 • e 2)
      (c 0 • e 0 + c 1 • e 1 + c 2 • e 2) := by rw [← ex a, ← ex b, ← ex c]
  rw [ev]
  simp only [hC.add, hC.add2, hC.add3, hC.smul, hC.smul2, hC.smul3]
  simp only [tensorInner, frameForm, inner_single, Fin.sum_univ_three]
  change _ = _
  simp only [show ∀ i, EuclideanSpace.single i (1 : ℝ) = e i from fun _ => rfl]
  rw [s1 0 1 0, s2 0 0 1, s1 0 2 0, s2 0 0 2, s1 0 1 1, s2 1 0 1, s1 0 1 1, s1 0 2 2, s2 2 0 2, s1 0 2 2,
    s1 1 2 1, s2 1 1 2, s1 1 2 2, s2 2 1 2, s1 1 2 2, s1 0 1 2, s2 0 1 2, s2 1 0 2, s1 0 1 2, s1 0 2 1, s2 0 1 2,
    s2 2 0 1, s1 0 2 1, s2 0 1 2]
  ring

/-- The orientation of an ordered frame: the determinant of the coordinates. -/
noncomputable def orient (F : Fin 3 → E) : ℝ := Matrix.det (Matrix.of fun i j => F i j)

/-- For an orthogonal 3 by 3 matrix the permanent is the determinant times that of the squares. -/
theorem perm_eq {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * R.transpose = 1) :
    R 0 0 * R 1 1 * R 2 2 + R 0 0 * R 1 2 * R 2 1 + R 0 1 * R 1 0 * R 2 2 + R 0 1 * R 1 2 * R 2 0
      + R 0 2 * R 1 0 * R 2 1 + R 0 2 * R 1 1 * R 2 0 = R.det * (Matrix.of fun i j => R i j ^ 2).det := by
  have hR' : R.transpose * R = 1 := mul_eq_one_comm.1 hR
  have ad : R.adjugate = R.det • R.transpose := by
    calc R.adjugate = R.adjugate * (R * R.transpose) := by rw [hR, mul_one]
      _ = R.det • R.transpose := by rw [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  have dd : R.det * R.det = 1 := by
    have := congrArg Matrix.det hR
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have col : ∀ j, R 0 j ^ 2 + R 1 j ^ 2 + R 2 j ^ 2 = 1 := fun j => by
    have := congrFun (congrFun hR' j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at this
    linarith
  have z : ∀ j, R.adjugate j 2 = R.det * R 2 j := fun j => by rw [ad]; rfl
  have z0 := z 0
  have z1 := z 1
  have z2 := z 2
  rw [Matrix.adjugate_fin_three] at z0 z1 z2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at z0 z1 z2
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = R.det := ⟨_, rfl⟩
  rw [← hδ] at z0 z1 z2 dd
  have c0 := col 0
  have c1 := col 1
  have c2 := col 2
  rw [Matrix.det_fin_three (Matrix.of fun i j => R i j ^ 2), ← hδ]
  simp only [Matrix.of_apply]
  have w0 : R 2 0 = δ * (R 0 1 * R 1 2 - R 0 2 * R 1 1) := by linear_combination -δ * z0 - R 2 0 * dd
  have w1 : R 2 1 = δ * (R 0 2 * R 1 0 - R 0 0 * R 1 2) := by linear_combination -δ * z1 - R 2 1 * dd
  have w2 : R 2 2 = δ * (R 0 0 * R 1 1 - R 0 1 * R 1 0) := by linear_combination -δ * z2 - R 2 2 * dd
  have q0 : R 2 0 ^ 2 = 1 - R 0 0 ^ 2 - R 1 0 ^ 2 := by linarith
  have q1 : R 2 1 ^ 2 = 1 - R 0 1 ^ 2 - R 1 1 ^ 2 := by linarith
  have q2 : R 2 2 ^ 2 = 1 - R 0 2 ^ 2 - R 1 2 ^ 2 := by linarith
  rw [q0, q1, q2, w0, w1, w2]
  ring

theorem onb_cosSq (u w : OrthonormalBasis (Fin 3) ℝ E) (i j : Fin 3) : cosSq (u i) (w j) = ⟪u i, w j⟫_ℝ ^ 2 := by
  rw [cosSq, onb_self, onb_self]; simp

/-- **067 (3)** with signs: for orthonormal frames `F`, `G`, six times the inner product of the two
polynomials is the determinant of the nine squared cosines, times the orientations (each 1 or -1). -/
theorem inner_eq_det (u w : OrthonormalBasis (Fin 3) ℝ E) :
    6 * tensorInner (frameForm (u 0) (u 1) (u 2)) (frameForm (w 0) (w 1) (w 2)) =
      orient u * orient w * cosDet u w := by
  rw [tensorInner_frame (frameForm_cubic _ _ _)]
  set R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ⟪u i, w j⟫_ℝ with hRdef
  have hR : R * R.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    simp only [R, Matrix.of_apply, Matrix.transpose_apply]
    rw [real_inner_comm (w 0) (u i), real_inner_comm (w 1) (u i), real_inner_comm (w 2) (u i),
      real_inner_comm (w 0) (u j), real_inner_comm (w 1) (u j), real_inner_comm (w 2) (u j), ← ip3 w, u.inner_eq_ite]
  have dR : R.det = orient u * orient w := by
    rw [orient, orient, ← Matrix.det_transpose (Matrix.of fun i j => w i j), ← Matrix.det_mul]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [R, Matrix.of_apply, Matrix.transpose_apply, ip]
  have p := perm_eq hR
  rw [dR] at p
  have m : (Matrix.of fun i j => R i j ^ 2).det = cosDet u w := by
    rw [cosDet]; congr 1; ext i j; simp only [R, Matrix.of_apply, onb_cosSq]
  rw [m] at p
  rw [← p]
  simp only [frameForm, R, Matrix.of_apply]
  ring

/-- **067 (3).**  `6⟨P_F, P_G⟩ = det (cos² (Fᵢ, Gⱼ))` for positively oriented orthonormal frames. -/
theorem inner_eq_det_of_pos (u w : OrthonormalBasis (Fin 3) ℝ E) (hu : 0 < orient u) (hw : 0 < orient w) :
    6 * tensorInner (frameForm (u 0) (u 1) (u 2)) (frameForm (w 0) (w 1) (w 2)) = cosDet u w := by
  have sq : ∀ v : OrthonormalBasis (Fin 3) ℝ E, orient v * orient v = 1 := fun v => by
    rw [orient]
    nth_rw 2 [← Matrix.det_transpose]
    rw [← Matrix.det_mul, ← Matrix.det_one (n := Fin 3) (R := ℝ)]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, ← v.inner_eq_ite, ip]
    rfl
  have one : ∀ v : OrthonormalBasis (Fin 3) ℝ E, 0 < orient v → orient v = 1 := fun v h => by
    nlinarith [sq v]
  rw [inner_eq_det, one u hu, one w hw]; ring

/-! ### The matrix of the determinants -/

/-- A symmetric trilinear form is determined by its values on the diagonal. -/
theorem IsCubic.ext_diag {C D : E → E → E → ℝ} (hC : IsCubic C) (hD : IsCubic D) (h : ∀ s, C s s s = D s s s)
    (a b c : E) : C a b c = D a b c := by
  have pol : ∀ {F : E → E → E → ℝ}, IsCubic F → 6 * F a b c = F (a + b + c) (a + b + c) (a + b + c)
      - F (a + b) (a + b) (a + b) - F (a + c) (a + c) (a + c) - F (b + c) (b + c) (b + c)
      + F a a a + F b b b + F c c c := by
    intro F hF
    simp only [hF.add, hF.add2, hF.add3]
    have s1 : F a c b = F a b c := hF.swap' _ _ _
    have s2 : F b a c = F a b c := hF.swap _ _ _
    have s3 : F b c a = F a b c := by rw [hF.swap', s2]
    have s4 : F c a b = F a b c := by rw [hF.swap, s1]
    have s5 : F c b a = F a b c := by rw [hF.swap', s4]
    rw [s1, s2, s3, s4, s5]; ring
  have e1 := pol hC
  have e2 := pol hD
  simp only [h] at e1
  linarith

theorem frameForm_eq {a b c : E} (h : IsFrame a b c) (p q r : E) :
    frameForm a b c p q r = ∑ k, tau a b c k * wgt k * tau p q r k := by
  refine (frameForm_cubic a b c).ext_diag (formOf_cubic fun k => tau a b c k * wgt k) (fun s => ?_) p q r
  rw [frameForm_diag, framePoly_eq h]
  simp [polyOf, formOf, mul_assoc]

theorem tau_scale (a b c : E) (p q r : ℝ) (k : Fin 7) : tau (p • a) (q • b) (r • c) k = p * q * r * tau a b c k := by
  have h := formOf_cubic (Pi.single k 1)
  have e : ∀ x y z, formOf (Pi.single k 1) x y z = tau x y z k := fun x y z => by
    simp [formOf, tau, Pi.single_apply]
  rw [← e, h.smul, h.smul2, h.smul3, e]; ring

theorem cosSq_scale {a b : E} {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) : cosSq (r • a) (s • b) = cosSq a b := by
  simp only [cosSq, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [show (s * (r * ⟪a, b⟫_ℝ)) ^ 2 = (r ^ 2 * s ^ 2) * ⟪a, b⟫_ℝ ^ 2 by ring,
    show r * (r * ⟪a, a⟫_ℝ) * (s * (s * ⟪b, b⟫_ℝ)) = (r ^ 2 * s ^ 2) * (⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ) by ring,
    mul_div_mul_left _ _ (by positivity)]

theorem orient_sq (v : OrthonormalBasis (Fin 3) ℝ E) : orient v * orient v = 1 := by
  rw [orient]
  nth_rw 2 [← Matrix.det_transpose]
  rw [← Matrix.det_mul, ← Matrix.det_one (n := Fin 3) (R := ℝ)]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, ← v.inner_eq_ite, ip]
  rfl

/-- The determinants of squared cosines between given frames form a Gram matrix in ℝ⁷.  The vectors
need not have length 1, and the frames need not have the same orientation. -/
theorem gram_factor {ι : Type*} (F : ι → Fin 3 → E) (hF : ∀ i, IsFrame (F i 0) (F i 1) (F i 2)) :
    ∃ s : ι → ℝ, (∀ i, s i ≠ 0) ∧ ∀ i j, cosDet (F i) (F j) =
      ∑ k, (s i * √(6 * wgt k) * tau (F i 0) (F i 1) (F i 2) k) * (s j * √(6 * wgt k) * tau (F j 0) (F j 1) (F j 2) k) := by
  choose u h0 h1 h2 using fun i => (hF i).onb
  have n0 := fun i => norm_ne_zero_iff.2 (hF i).ne_a
  have n1 := fun i => norm_ne_zero_iff.2 (hF i).ne_b
  have n2 := fun i => norm_ne_zero_iff.2 (hF i).ne_c
  have o0 : ∀ i, orient (u i) ≠ 0 := fun i h => by have := orient_sq (u i); rw [h] at this; simp at this
  refine ⟨fun i => orient (u i) / (‖F i 0‖ * ‖F i 1‖ * ‖F i 2‖), fun i =>
    div_ne_zero (o0 i) (mul_ne_zero (mul_ne_zero (n0 i) (n1 i)) (n2 i)), fun i j => ?_⟩
  have t : ∀ i k, tau (F i 0) (F i 1) (F i 2) k = ‖F i 0‖ * ‖F i 1‖ * ‖F i 2‖ * tau (u i 0) (u i 1) (u i 2) k := fun i k => by
    rw [← tau_scale, ← h0, ← h1, ← h2]
  have c : cosDet (F i) (F j) = cosDet (u i) (u j) := by
    rw [cosDet, cosDet]
    congr 1
    ext a b
    have e : ∀ i a, F i a = ‖F i a‖ • u i a := fun i a => by fin_cases a; exacts [h0 i, h1 i, h2 i]
    have n : ∀ i a, ‖F i a‖ ≠ 0 := fun i a => by fin_cases a; exacts [n0 i, n1 i, n2 i]
    simp only [Matrix.of_apply]
    nth_rw 1 [e i a, e j b]
    exact cosSq_scale (n i a) (n j b)
  have m := inner_eq_det (u i) (u j)
  rw [tensorInner_frame (frameForm_cubic _ _ _), frameForm_eq (onb_frame _)] at m
  have m' : cosDet (u i) (u j) = orient (u i) * orient (u j) *
      (6 * ∑ k, tau (u i 0) (u i 1) (u i 2) k * wgt k * tau (u j 0) (u j 1) (u j 2) k) := by
    rw [m]
    linear_combination (-(cosDet (u i) (u j)) * orient (u j) * orient (u j)) * orient_sq (u i) - cosDet (u i) (u j) * orient_sq (u j)
  rw [c, m', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [t i, t j]
  have q : √(6 * wgt k) * √(6 * wgt k) = 6 * wgt k := Real.mul_self_sqrt (by have := wgt_pos k; positivity)
  have a1 := n0 i
  have a2 := n1 i
  have a3 := n2 i
  have b1 := n0 j
  have b2 := n1 j
  have b3 := n2 j
  have v : ∀ (o N t : ℝ), N ≠ 0 → o / N * √(6 * wgt k) * (N * t) = o * √(6 * wgt k) * t := fun o N t h => by field_simp
  rw [v _ _ _ (by positivity), v _ _ _ (by positivity)]
  linear_combination (-(orient (u i) * orient (u j) * tau (u i 0) (u i 1) (u i 2) k * tau (u j 0) (u j 1) (u j 2) k)) * q

/-- The matrix is positive semidefinite, of rank at most seven. -/
theorem gram_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Fin 3 → E)
    (hF : ∀ i, IsFrame (F i 0) (F i 1) (F i 2)) :
    (Matrix.of fun i j => cosDet (F i) (F j)).PosSemidef ∧ (Matrix.of fun i j => cosDet (F i) (F j)).rank ≤ 7 := by
  obtain ⟨s, -, h⟩ := gram_factor F hF
  set B : Matrix ι (Fin 7) ℝ := Matrix.of fun i k => s i * √(6 * wgt k) * tau (F i 0) (F i 1) (F i 2) k with hB
  have e : (Matrix.of fun i j => cosDet (F i) (F j)) = B * B.conjTranspose := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, h]
    exact Finset.sum_congr rfl fun k _ => by simp [hB]
  rw [e]
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose B, ?_⟩
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width B).trans (by simp))

/-- **The rank test.**  Seven frames have linearly independent polynomials if and only if the 7 by 7
determinant of their determinants of squared cosines is positive. -/
theorem independent_iff_det (F : Fin 7 → Fin 3 → E) (hF : ∀ i, IsFrame (F i 0) (F i 1) (F i 2)) :
    LinearIndependent ℝ (fun i => framePoly (F i 0) (F i 1) (F i 2)) ↔
      0 < (Matrix.of fun i j => cosDet (F i) (F j)).det := by
  obtain ⟨s, hs, h⟩ := gram_factor F hF
  set A : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun i k => tau (F i 0) (F i 1) (F i 2) k with hA
  set d : Fin 7 → ℝ := fun k => √(6 * wgt k) with hd
  have d0 : ∀ k, d k ≠ 0 := fun k => (Real.sqrt_pos.2 (by have := wgt_pos k; positivity)).ne'
  have e : (Matrix.of fun i j => cosDet (F i) (F j)) =
      (Matrix.diagonal s * A * Matrix.diagonal d) * (Matrix.diagonal s * A * Matrix.diagonal d).transpose := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hA, hd, Matrix.of_apply]
    ring
  have li : LinearIndependent ℝ (fun i => framePoly (F i 0) (F i 1) (F i 2)) ↔ A.det ≠ 0 := by
    rw [show (fun i => framePoly (F i 0) (F i 1) (F i 2)) = polyOf ∘ A.row from funext fun i => framePoly_eq (hF i),
      polyOf.linearIndependent_iff (LinearMap.ker_eq_bot.2 polyOf_injective), Matrix.linearIndependent_rows_iff_isUnit,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [li, e, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have ps : ∏ i, s i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hs i
  have pd : ∏ i, d i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => d0 i
  constructor
  · intro ha
    exact mul_self_pos.2 (mul_ne_zero (mul_ne_zero ps ha) pd)
  · rintro hp ha
    rw [ha] at hp
    simp at hp

/-- **067i, section 2.**  At full rank, seven listed bases, their rays in some order, have a positive
7 by 7 determinant of determinants of squared cosines. -/
theorem FullRank.exists_det (hB : Bases x T) (h : FullRank x T) :
    ∃ b : Fin 7 → Fin 3 → V, (∀ i, ∃ t ∈ T, ∀ v, v ∈ t ↔ ∃ j, b i j = v) ∧
      0 < (Matrix.of fun i j => cosDet (x ∘ b i) (x ∘ b j)).det := by
  obtain ⟨-, n, hn, li⟩ := h
  have ch : ∀ i, ∃ b : Fin 3 → V, (∀ v, v ∈ n i ↔ ∃ j, b j = v) ∧ IsFrame (x (b 0)) (x (b 1)) (x (b 2)) ∧
      basePoly x (n i) = framePoly (x (b 0)) (x (b 1)) (x (b 2)) := by
    intro i
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [(hB _ (hn i)).1]; norm_num : 0 < (n i).card)
    obtain ⟨p, q, vp, vq, pq, hm, f⟩ := hB.split (hn i) hv
    refine ⟨![v, p, q], fun m => ?_, f, basePoly_eq vp vq pq hm⟩
    rw [hm]
    simp [Fin.exists_fin_succ, eq_comm]
  choose b h1 h2 h3 using ch
  refine ⟨b, fun i => ⟨n i, hn i, h1 i⟩, (independent_iff_det (fun i => x ∘ b i) h2).1 ?_⟩
  rw [show (fun i => basePoly x (n i)) = _ from funext h3] at li
  exact li

end FrameCubics
