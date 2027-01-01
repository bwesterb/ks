import Extension.Main
import ThreeProjections.Numbers

/-! # Three stars by inner products: words without a repeated letter suffice (064zd, 064zf) -/

open scoped InnerProductSpace
open TriangleRules FourAngles MissedAngles StarsAndBases Widening Extension
open ThreeSquares hiding pr

namespace ThreeProjections

/-- Three spanning centres `C i` and the dual vectors `H i` (`H i` is a common normal of the two other centres), oriented so that all products `⟪H i, H j⟫` are positive: the first check of 064zd. -/
structure Tri (C H : Fin 3 → E) : Prop where
  unit : ∀ i, ‖C i‖ = 1
  dual : ∀ i j, ⟪C i, H j⟫_ℝ = if i = j then 1 else 0
  pos : ∀ i j, 0 < ⟪H i, H j⟫_ℝ
  skew : ∀ i j, ⟪C i, C j⟫_ℝ ≠ 0

theorem span_top {C H : Fin 3 → E} (d : ∀ i j, ⟪C i, H j⟫_ℝ = if i = j then 1 else 0) {z : E} (h : ∀ i, ⟪C i, z⟫_ℝ = 0) : z = 0 := by
  have li : LinearIndependent ℝ C := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun v => ⟪v, H i⟫_ℝ) hg
    simpa [sum_inner, real_inner_smul_left, d] using this
  have top := li.span_eq_top_of_card_eq_finrank (by simp)
  have : z ∈ (Submodule.span ℝ (Set.range C))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  rw [top, Submodule.top_orthogonal_eq_bot] at this
  exact (Submodule.mem_bot ℝ).1 this

/-- Expansion in the dual vectors. -/
theorem expand {C H : Fin 3 → E} (d : ∀ i j, ⟪C i, H j⟫_ℝ = if i = j then 1 else 0) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (z : E) :
    z = ⟪C i, z⟫_ℝ • H i + ⟪C j, z⟫_ℝ • H j + ⟪C k, z⟫_ℝ • H k := by
  have ex : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := (by decide : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l : Fin 3, l = i ∨ l = j ∨ l = k) i j k ij ik jk
  refine sub_eq_zero.1 (span_top d fun l => ?_)
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, d]
  rcases ex l with rfl | rfl | rfl
  · rw [if_pos rfl, if_neg ij, if_neg ik]; ring
  · rw [if_pos rfl, if_neg ij.symm, if_neg jk]; ring
  · rw [if_pos rfl, if_neg ik.symm, if_neg jk.symm]; ring

/-- All the numbers of a triple of different indices. -/
theorem Tri.nums {C H : Fin 3 → E} (T : Tri C H) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    0 < 1 - ⟪C i, C j⟫_ℝ ^ 2 ∧ 0 < 1 - ⟪C i, C j⟫_ℝ ^ 2 - ⟪C i, C k⟫_ℝ ^ 2 - ⟪C j, C k⟫_ℝ ^ 2 + 2 * ⟪C i, C j⟫_ℝ * ⟪C i, C k⟫_ℝ * ⟪C j, C k⟫_ℝ ∧
      (1 - ⟪C i, C j⟫_ℝ ^ 2 - ⟪C i, C k⟫_ℝ ^ 2 - ⟪C j, C k⟫_ℝ ^ 2 + 2 * ⟪C i, C j⟫_ℝ * ⟪C i, C k⟫_ℝ * ⟪C j, C k⟫_ℝ) * ⟪H k, H k⟫_ℝ = 1 - ⟪C i, C j⟫_ℝ ^ 2 ∧
      (1 - ⟪C i, C j⟫_ℝ ^ 2 - ⟪C i, C k⟫_ℝ ^ 2 - ⟪C j, C k⟫_ℝ ^ 2 + 2 * ⟪C i, C j⟫_ℝ * ⟪C i, C k⟫_ℝ * ⟪C j, C k⟫_ℝ) * ⟪H i, H j⟫_ℝ = ⟪C i, C k⟫_ℝ * ⟪C j, C k⟫_ℝ - ⟪C i, C j⟫_ℝ := by
  have sc := fun x y : E => real_inner_comm x y
  have ui := inner_self_one (T.unit i); have uj := inner_self_one (T.unit j); have uk := inner_self_one (T.unit k)
  have eq : ∀ m l, ⟪C m, C i⟫_ℝ * ⟪H i, H l⟫_ℝ + ⟪C m, C j⟫_ℝ * ⟪H j, H l⟫_ℝ + ⟪C m, C k⟫_ℝ * ⟪H k, H l⟫_ℝ = if m = l then 1 else 0 := fun m l => by
    have := congrArg (fun v => ⟪v, H l⟫_ℝ) (expand T.dual ij ik jk (C m))
    simp only [inner_add_left, real_inner_smul_left, T.dual] at this
    rw [this, sc (C m) (C i), sc (C m) (C j), sc (C m) (C k)]
  have a1 := eq i k; have a2 := eq j k; have a3 := eq k k
  have b1 := eq i j; have b2 := eq j j; have b3 := eq k j
  rw [if_neg ik, ui] at a1; rw [if_neg jk, uj, sc (C i) (C j)] at a2; rw [if_pos rfl, uk, sc (C i) (C k), sc (C j) (C k)] at a3
  rw [if_neg ij, ui] at b1; rw [if_pos rfl, uj, sc (C i) (C j)] at b2; rw [if_neg jk.symm, uk, sc (C i) (C k), sc (C j) (C k)] at b3
  have pij : 0 < 1 - ⟪C i, C j⟫_ℝ ^ 2 := by
    have n : C i - ⟪C i, C j⟫_ℝ • C j ≠ 0 := fun h => by
      have := congrArg (fun v => ⟪v, H i⟫_ℝ) h
      simp only [inner_sub_left, real_inner_smul_left, T.dual, inner_zero_left, if_neg ij.symm, if_true] at this; norm_num at this
    have := real_inner_self_pos.2 n
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ui, uj, sc (C i) (C j)] at this
    linarith
  generalize ⟪C i, C j⟫_ℝ = a at *; generalize ⟪C i, C k⟫_ℝ = b at *; generalize ⟪C j, C k⟫_ℝ = c at *
  have e1 : (1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) * ⟪H k, H k⟫_ℝ = 1 - a ^ 2 := by linear_combination (a * c - b) * a1 + (a * b - c) * a2 + (1 - a ^ 2) * a3
  have e2 : (1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) * ⟪H i, H j⟫_ℝ = b * c - a := by linear_combination (1 - c ^ 2) * b1 + (b * c - a) * b2 + (a * c - b) * b3
  exact ⟨pij, (pos_iff_pos_of_mul_pos (by rw [e1]; exact pij)).2 (T.pos k k), e1, e2⟩

/-- **The cofactor inequality** `g_ij < g_ik g_jk`. -/
theorem Tri.cof {C H : Fin 3 → E} (T : Tri C H) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : 0 < ⟪C i, C k⟫_ℝ * ⟪C j, C k⟫_ℝ - ⟪C i, C j⟫_ℝ := by
  obtain ⟨-, h1, -, h2⟩ := T.nums ij ik jk
  rw [← h2]; exact mul_pos h1 (T.pos i j)

/-- Two overlaps at one centre with equal signs are both negative. -/
theorem Tri.neg {C H : Fin 3 → E} (T : Tri C H) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h : 0 < ⟪C i, C j⟫_ℝ * ⟪C i, C k⟫_ℝ) : ⟪C i, C j⟫_ℝ < 0 ∧ ⟪C i, C k⟫_ℝ < 0 := by
  have c1 := T.cof ij ik jk
  have c2 := T.cof ik ij jk.symm
  rw [real_inner_comm (C j) (C k)] at c2
  have g := (T.nums jk ij.symm ik.symm).1
  generalize ⟪C i, C j⟫_ℝ = a at *; generalize ⟪C i, C k⟫_ℝ = b at *; generalize ⟪C j, C k⟫_ℝ = c at *
  have a0 : a < 0 := by
    by_contra n
    have a0 : 0 < a := lt_of_le_of_ne (not_lt.1 n) (left_ne_zero_of_mul h.ne').symm
    have b0 : 0 < b := (mul_pos_iff_of_pos_left a0).1 h
    have bc : 0 < b * c := by linarith
    have c0 : 0 < c := (mul_pos_iff_of_pos_left b0).1 bc
    have := mul_lt_mul_of_pos_right (by linarith : b < a * c) c0
    have := mul_pos a0 g
    linarith
  exact ⟨a0, by by_contra n; have := mul_nonpos_of_nonpos_of_nonneg a0.le (not_lt.1 n); linarith⟩

/-- Projection is self-adjoint. -/
theorem adj (c x y : E) : ⟪proj c x, y⟫_ℝ = ⟪x, y⟫_ℝ - ⟪c, x⟫_ℝ * ⟪c, y⟫_ℝ ∧ ⟪x, proj c y⟫_ℝ = ⟪x, y⟫_ℝ - ⟪c, x⟫_ℝ * ⟪c, y⟫_ℝ := by
  unfold proj
  constructor
  · rw [inner_sub_left, real_inner_smul_left]
  · rw [inner_sub_right, real_inner_smul_right, real_inner_comm c x]; ring

theorem perp_proj {c : E} (h : ‖c‖ = 1) (x : E) : ⟪c, proj c x⟫_ℝ = 0 := by
  rw [(adj c c x).2, inner_self_one h]; ring

/-- **The orientation test for a prescribed ray** (second check): positive products with the six vectors `H i` and `L i = P_i H i`. -/
def Good (C H : Fin 3 → E) (u : E) : Prop := ∀ i, 0 < ⟪u, H i⟫_ℝ ∧ 0 < ⟪u, proj (C i) (H i)⟫_ℝ

/-- **The cone is invariant** (064zd, section 3), in the dual form: projections keep `Good`. -/
theorem Tri.good {C H : Fin 3 → E} (T : Tri C H) {u : E} (h : Good C H u) (i : Fin 3) : Good C H (proj (C i) u) := by
  have sw : ∀ x, ⟪proj (C i) u, x⟫_ℝ = ⟪u, proj (C i) x⟫_ℝ := fun x => by rw [(adj _ _ _).1, (adj _ _ _).2]
  have fix : ∀ j, j ≠ i → proj (C i) (H j) = H j := fun j n => by unfold proj; rw [T.dual, if_neg n.symm, zero_smul, sub_zero]
  have L : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → proj (C i) (H i) = (-⟪C i, C j⟫_ℝ) • H j + (-⟪C i, C k⟫_ℝ) • H k := fun {i j k} ij ik jk => by
    have e := expand T.dual ij ik jk (C i)
    unfold proj; rw [T.dual, if_pos rfl]
    nth_rw 1 [e]; rw [inner_self_one (T.unit i), real_inner_comm (C i) (C j), real_inner_comm (C i) (C k)]; module
  intro j
  rw [sw, sw]
  by_cases e : j = i
  · subst e
    have : proj (C j) (proj (C j) (H j)) = proj (C j) (H j) := by
      have := perp_proj (T.unit j) (H j)
      generalize proj (C j) (H j) = z at *; unfold proj; rw [this, zero_smul, sub_zero]
    rw [this]; exact ⟨(h j).2, (h j).2⟩
  · obtain ⟨k, jk, ik⟩ : ∃ k, j ≠ k ∧ i ≠ k := (by decide : ∀ i j : Fin 3, ∃ k, j ≠ k ∧ i ≠ k) i j
    rw [fix j e]
    refine ⟨(h j).1, ?_⟩
    have lin : ∀ (a b : ℝ) (x y : E), proj (C i) (a • x + b • y) = a • proj (C i) x + b • proj (C i) y := fun a b x y => by
      unfold proj; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; module
    rw [L e jk ik, lin, fix k ik.symm, L (Ne.symm e) ik jk]
    have q := T.cof jk e ik.symm
    rw [real_inner_comm (C i) (C k)] at q
    have g2 : 0 < ⟪C j, C i⟫_ℝ ^ 2 := by have := T.skew j i; positivity
    have a1 := mul_pos g2 (h j).1; have a2 := mul_pos q (h k).1
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm (C j) (C i)] at *
    linarith

theorem Tri.goods {C H : Fin 3 → E} (T : Tri C H) {u : E} (h : Good C H u) : ∀ l, Good C H (pr C l u)
  | [] => h
  | i :: l => T.good (T.goods h l) i

/-- At a failure the two products with the other centres have opposite signs. -/
theorem Tri.opp {C H : Fin 3 → E} (T : Tri C H) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {z w : E} (hz : Good C H z) (hw : Good C H w) (o : ⟪C i, z⟫_ℝ = 0) (f : ⟪z, w⟫_ℝ ≤ 0) :
    ⟪C j, z⟫_ℝ * ⟪C k, z⟫_ℝ < 0 := by
  have e := expand T.dual ij ik jk z
  rw [o, zero_smul, zero_add] at e
  have p1 := (hz i).1
  rw [e] at f p1
  simp only [inner_add_left, real_inner_smul_left] at f p1
  have wj := (hw j).1; have wk := (hw k).1
  rw [real_inner_comm (H j) w] at wj; rw [real_inner_comm (H k) w] at wk
  have hj := T.pos j i; have hk := T.pos k i
  generalize ⟪C j, z⟫_ℝ = β at *; generalize ⟪C k, z⟫_ℝ = γ at *
  by_contra n
  rcases lt_trichotomy β 0 with b | b | b
  · have c : γ ≤ 0 := by by_contra m; exact n (mul_neg_of_neg_of_pos b (not_le.1 m))
    have := mul_neg_of_neg_of_pos b hj; have := mul_nonpos_of_nonpos_of_nonneg c hk.le; linarith
  · rw [b] at f p1
    have c : 0 < γ := (pos_iff_pos_of_mul_pos (by linarith : 0 < γ * ⟪H k, H i⟫_ℝ)).2 hk
    have := mul_pos c wk; linarith
  · have c : 0 ≤ γ := by by_contra m; exact n (mul_neg_of_pos_of_neg b (not_le.1 m))
    have := mul_pos b wj; have := mul_nonneg c wk.le; linarith

/-- **Signs at a failing word `A, B, C, A`** whose shorter words are positive. -/
theorem Tri.signs {C H : Fin 3 → E} (T : Tri C H) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {v u : E} (hv : Good C H v) (hu : Good C H u) (f : ⟪v, pr C [i, j, k, i] u⟫_ℝ ≤ 0)
    (s1 : 0 < ⟪v, pr C [j, k, i] u⟫_ℝ) (s2 : 0 < ⟪v, pr C [i, k, i] u⟫_ℝ) (s3 : 0 < ⟪v, pr C [i, j, i] u⟫_ℝ) (s4 : 0 < ⟪v, pr C [i, j, k] u⟫_ℝ) :
    0 < ⟪C i, C j⟫_ℝ * ⟪C i, C k⟫_ℝ ∧ 0 < ⟪C i, C j⟫_ℝ * (⟪C i, v⟫_ℝ * ⟪C i, u⟫_ℝ) ∧ ⟪C j, C k⟫_ℝ * (⟪C j, proj (C i) u⟫_ℝ * ⟪C i, u⟫_ℝ) < 0 ∧
      0 < ⟪C i, C j⟫_ℝ * ⟪C j, C k⟫_ℝ * (⟪C j, proj (C i) v⟫_ℝ * ⟪C i, u⟫_ℝ) := by
  simp only [pr] at f s1 s2 s3 s4
  have sw : ∀ c x y : E, ⟪x, proj c y⟫_ℝ = ⟪proj c x, y⟫_ℝ := fun c x y => by rw [(adj _ _ _).1, (adj _ _ _).2]
  obtain ⟨v1, hv1⟩ : ∃ x, x = proj (C i) v := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ x, x = proj (C j) v1 := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ x, x = proj (C k) v2 := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ x, x = proj (C i) u := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ x, x = proj (C k) u3 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ x, x = proj (C j) u2 := ⟨_, rfl⟩
  rw [← hu3, ← hu2, ← hu1] at f
  rw [← hu3, ← hu2, ← hu1] at s1
  rw [← hu3, ← hu2, sw, ← hv1] at s2
  rw [← hu3, sw, sw, ← hv1, ← hv2] at s3
  rw [sw, sw, sw, ← hv1, ← hv2, ← hv3] at s4
  have f1 : ⟪v1, u1⟫_ℝ ≤ 0 := by rw [hv1, ← sw]; exact f
  have f2 : ⟪v2, u2⟫_ℝ ≤ 0 := by rw [hv2, ← sw, ← hu1]; exact f1
  have f3 : ⟪v3, u3⟫_ℝ ≤ 0 := by rw [hv3, ← sw, ← hu2]; exact f2
  have g1 := T.good hv i; rw [← hv1] at g1
  have g2 := T.good g1 j; rw [← hv2] at g2
  have g3 := T.good g2 k; rw [← hv3] at g3
  have k3 := T.good hu i; rw [← hu3] at k3
  have k2 := T.good k3 k; rw [← hu2] at k2
  have k1 := T.good k2 j; rw [← hu1] at k1
  have ov1 : ⟪C i, v1⟫_ℝ = 0 := by rw [hv1]; exact perp_proj (T.unit i) _
  have ov2 : ⟪C j, v2⟫_ℝ = 0 := by rw [hv2]; exact perp_proj (T.unit j) _
  have ov3 : ⟪C k, v3⟫_ℝ = 0 := by rw [hv3]; exact perp_proj (T.unit k) _
  have ou3 : ⟪C i, u3⟫_ℝ = 0 := by rw [hu3]; exact perp_proj (T.unit i) _
  have ou2 : ⟪C k, u2⟫_ℝ = 0 := by rw [hu2]; exact perp_proj (T.unit k) _
  have ou1 : ⟪C j, u1⟫_ℝ = 0 := by rw [hu1]; exact perp_proj (T.unit j) _
  have sy' := fun x y : E => real_inner_comm x y
  -- deletions
  have d1 : 0 < ⟪C i, v⟫_ℝ * ⟪C i, u1⟫_ℝ := by have := (adj (C i) v u1).1; rw [← hv1] at this; linarith
  have d2 : 0 < ⟪C j, v1⟫_ℝ * ⟪C j, u2⟫_ℝ := by have := (adj (C j) v1 u2).1; rw [← hv2] at this; linarith
  have d3 : 0 < ⟪C k, v2⟫_ℝ * ⟪C k, u3⟫_ℝ := by have := (adj (C k) v2 u3).1; rw [← hv3] at this; linarith
  have d4 : 0 < ⟪C i, v3⟫_ℝ * ⟪C i, u⟫_ℝ := by have := (adj (C i) v3 u).2; rw [← hu3] at this; linarith
  -- neighbours
  have n1 := T.opp ij.symm jk ik g2 k2 ov2 f2
  have n2 := T.opp ik.symm jk.symm ij g3 k3 ov3 f3
  have n3 := T.opp ik.symm jk.symm ij k2 g2 ou2 (by rw [real_inner_comm]; exact f2)
  have n4 := T.opp ij.symm jk ik k1 g1 ou1 (by rw [real_inner_comm]; exact f1)
  have n5 := T.opp ij ik jk k3 g3 ou3 (by rw [real_inner_comm]; exact f3)
  have c1 : ⟪C i, v2⟫_ℝ = -(⟪C i, C j⟫_ℝ * ⟪C j, v1⟫_ℝ) := by rw [hv2, (adj _ _ _).2, ov1, sy' (C i) (C j)]; ring
  have c2 : ⟪C j, v3⟫_ℝ = -(⟪C j, C k⟫_ℝ * ⟪C k, v2⟫_ℝ) := by rw [hv3, (adj _ _ _).2, ov2, sy' (C j) (C k)]; ring
  have c3 : ⟪C i, u2⟫_ℝ = -(⟪C i, C k⟫_ℝ * ⟪C k, u3⟫_ℝ) := by rw [hu2, (adj _ _ _).2, ou3, sy' (C i) (C k)]; ring
  have c4 : ⟪C k, u1⟫_ℝ = -(⟪C j, C k⟫_ℝ * ⟪C j, u2⟫_ℝ) := by rw [hu1, (adj _ _ _).2, ou2]; ring
  rw [c1] at n1; rw [c2] at n2; rw [c3] at n3; rw [c4] at n4
  obtain ⟨r1, r2, r3, r4⟩ := sign_chain d1 d2 d3 d4 (g1 := ⟪C i, C j⟫_ℝ) (g2 := ⟪C j, C k⟫_ℝ) (g3 := ⟪C i, C k⟫_ℝ) (by linarith) (by linarith) (by linarith) (by linarith) n5
  rw [← hu3, ← hv1]
  exact ⟨r1, r2, r3, r4⟩

/-- The bilinear form of a full turn in the plane of the first centre. -/
theorem turn_form {C : Fin 3 → E} {i j k : Fin 3} {y x : E} : ⟪y, pr C [i, j, k, i] x⟫_ℝ = ⟪proj (C i) y, proj (C i) x⟫_ℝ - ⟪C j, proj (C i) y⟫_ℝ * ⟪C j, proj (C i) x⟫_ℝ - ⟪C k, proj (C i) y⟫_ℝ * ⟪C k, proj (C i) x⟫_ℝ
      + ⟪C j, C k⟫_ℝ * (⟪C j, proj (C i) y⟫_ℝ * ⟪C k, proj (C i) x⟫_ℝ) := by
  simp only [pr]
  have sw : ∀ c x y : E, ⟪x, proj c y⟫_ℝ = ⟪proj c x, y⟫_ℝ := fun c x y => by rw [(adj _ _ _).1, (adj _ _ _).2]
  rw [sw]
  generalize proj (C i) y = a; generalize proj (C i) x = b
  rw [(adj _ _ _).2, (adj _ _ _).2, (adj (C k) (C j) b).2, real_inner_comm (C j) (C k)]; ring

/-- **Four letters cannot fail** (064zf section 2; 064zd section 4 for one positive overlap). -/
theorem Tri.four {C H : Fin 3 → E} (T : Tri C H) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {v u : E} (hv : Good C H v) (hu : Good C H u)
    (short : ∀ x ∈ ({v, u} : Set E), ∀ y ∈ ({v, u} : Set E), ∀ l : List (Fin 3), l ≠ [] → l.length ≤ 3 → 0 < ⟪x, pr C l y⟫_ℝ) : 0 < ⟪v, pr C [i, j, k, i] u⟫_ℝ := by
  have iv : v ∈ ({v, u} : Set E) := Or.inl rfl
  have iu : u ∈ ({v, u} : Set E) := Or.inr rfl
  have sg : ∀ {x y}, x ∈ ({v, u} : Set E) → y ∈ ({v, u} : Set E) → Good C H x → Good C H y → ⟪x, pr C [i, j, k, i] y⟫_ℝ ≤ 0 → _ := fun {x y} hx hy gx gy f =>
    T.signs ij ik jk gx gy f (short x hx y hy _ (by simp) (by simp)) (short x hx y hy _ (by simp) (by simp)) (short x hx y hy _ (by simp) (by simp)) (short x hx y hy _ (by simp) (by simp))
  by_contra n
  have f := not_lt.1 n
  obtain ⟨s1, s2, s3, s4⟩ := sg iv iu hv hu f
  obtain ⟨gj, gk⟩ := T.neg ij ik jk s1
  -- the diagonal entries are positive
  have diag : ∀ x ∈ ({v, u} : Set E), Good C H x → 0 < ⟪x, pr C [i, j, k, i] x⟫_ℝ := fun x hx g => by
    by_contra m
    have := (sg hx hx g g (not_lt.1 m)).2.1
    have := mul_nonpos_of_nonpos_of_nonneg gj.le (mul_self_nonneg ⟪C i, x⟫_ℝ); linarith
  have dv := diag v iv hv; have du := diag u iu hu
  have N1 := T.nums ij ik jk
  have N2 := T.nums jk ij.symm ik.symm
  have N3 := T.nums ik ij jk.symm
  have yx := short v iv u iu [i] (by simp) (by simp)
  have yH := (T.good hv i)
  have xH := (T.good hu i)
  have idem : ⟪v, pr C [i] u⟫_ℝ = ⟪proj (C i) v, proj (C i) u⟫_ℝ := by
    change ⟪v, proj (C i) u⟫_ℝ = _
    have o := perp_proj (T.unit i) u
    rw [(adj (C i) v (proj (C i) u)).1, o]; ring
  rw [idem] at yx
  have ov := perp_proj (T.unit i) v; have ou := perp_proj (T.unit i) u
  have ev := expand T.dual ij ik jk (proj (C i) v); have eu := expand T.dual ij ik jk (proj (C i) u)
  rw [ov, zero_smul, zero_add] at ev; rw [ou, zero_smul, zero_add] at eu
  have sj : ∀ x : E, ⟪proj (C i) v, x⟫_ℝ = ⟪C j, proj (C i) v⟫_ℝ * ⟪H j, x⟫_ℝ + ⟪C k, proj (C i) v⟫_ℝ * ⟪H k, x⟫_ℝ := fun x => by
    nth_rw 1 [ev]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have su : ∀ x : E, ⟪proj (C i) u, x⟫_ℝ = ⟪C j, proj (C i) u⟫_ℝ * ⟪H j, x⟫_ℝ + ⟪C k, proj (C i) u⟫_ℝ * ⟪H k, x⟫_ℝ := fun x => by
    nth_rw 1 [eu]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have c1 := real_inner_comm (C i) (C j); have c2 := real_inner_comm (C i) (C k); have c3 := real_inner_comm (C j) (C k); have c4 := real_inner_comm (H j) (H k)
  have y1 := (yH j).1; have y2 := (yH k).1; have x1 := (xH j).1; have x2 := (xH k).1
  have hjj := N3.2.2.1; have hkk := N1.2.2.1; have hjk := N2.2.2.2
  have D0 := N1.2.1
  have M0 := N1.1; have N0 := N3.1
  rw [c1, c2] at hjk; rw [c3] at hjj
  have q1 := T.cof ik ij jk.symm; have r1 := T.cof ij ik jk
  have e0 := T.cof jk ij.symm ik.symm
  rw [c3] at q1; rw [c1, c2] at e0
  rcases lt_or_gt_of_ne (T.skew j k) with g | g
  · -- all overlaps negative: the determinant of a turn is negative
    have g' : 0 < ⟪C j, proj (C i) u⟫_ℝ * ⟪C i, u⟫_ℝ := by
      by_contra m; have := mul_nonneg_of_nonpos_of_nonpos g.le (not_lt.1 m); linarith
    have sw : 0 < ⟪u, pr C [i, j, k, i] v⟫_ℝ := by
      by_contra m
      have h4 := (sg iu iv hu hv (not_lt.1 m)).2
      have a1 := h4.2.2
      have a2 := h4.1
      -- `a1' a4'` and `a2' b4'`
      have w1 : ⟪C i, u⟫_ℝ * ⟪C i, v⟫_ℝ < 0 := by
        by_contra m; have := mul_nonpos_of_nonpos_of_nonneg gj.le (not_lt.1 m); linarith
      have gg : 0 < ⟪C i, C j⟫_ℝ * ⟪C j, C k⟫_ℝ := mul_pos_of_neg_of_neg gj g
      have w2 := (mul_pos_iff_of_pos_left gg).1 a1
      have := link g' (by linarith : 0 < ⟪C i, u⟫_ℝ * -⟪C i, v⟫_ℝ)
      linarith
    rw [turn_form] at f dv du sw
    rw [sj (proj (C i) u), real_inner_comm (proj (C i) u) (H j), real_inner_comm (proj (C i) u) (H k), su, su] at f
    rw [su (proj (C i) v), real_inner_comm (proj (C i) v) (H j), real_inner_comm (proj (C i) v) (H k), sj, sj] at sw
    rw [sj (proj (C i) v), real_inner_comm (proj (C i) v) (H j), real_inner_comm (proj (C i) v) (H k), sj, sj] at dv
    rw [su (proj (C i) u), real_inner_comm (proj (C i) u) (H j), real_inner_comm (proj (C i) u) (H k), su, su] at du
    rw [c4] at f sw dv du
    have gg : ⟪C i, C j⟫_ℝ * ⟪C i, C k⟫_ℝ * ⟪C j, C k⟫_ℝ < 0 := mul_neg_of_pos_of_neg s1 g
    generalize ⟪C i, C j⟫_ℝ = a at *; generalize ⟪C i, C k⟫_ℝ = b at *; generalize ⟪C j, C k⟫_ℝ = c at *
    generalize ⟪H j, H j⟫_ℝ = X at *; generalize ⟪H k, H k⟫_ℝ = Y at *; generalize ⟪H j, H k⟫_ℝ = Z at *
    generalize ⟪C j, proj (C i) v⟫_ℝ = β at *; generalize ⟪C k, proj (C i) v⟫_ℝ = γ at *
    generalize ⟪C j, proj (C i) u⟫_ℝ = β' at *; generalize ⟪C k, proj (C i) u⟫_ℝ = γ' at *
    have det : (1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c) * ((X - 1) * (Y - 1) - Z * (Z + c)) = a * b * c := by
      obtain ⟨D, hD⟩ : ∃ D, D = 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c := ⟨_, rfl⟩
      have jj : D * X = 1 - b ^ 2 := by rw [hD]; linarith
      have kk : D * Y = 1 - a ^ 2 := by rw [hD]; linarith
      have zz : D * Z = a * b - c := by rw [hD]; linarith
      rw [← hD] at D0 ⊢
      refine mul_left_cancel₀ D0.ne' ?_
      have : D * (D * ((X - 1) * (Y - 1) - Z * (Z + c))) = (D * X - D) * (D * Y - D) - (D * Z) * (D * Z + c * D) := by ring
      rw [this, jj, kk, zz, hD]; ring
    have dn : (X - 1) * (Y - 1) - Z * (Z + c) < 0 := by
      by_contra m; have := mul_nonneg D0.le (not_lt.1 m); linarith
    have t1 := mul_pos dv du
    have t2 := mul_nonpos_of_nonpos_of_nonneg f sw.le
    have t3 := mul_nonpos_of_nonpos_of_nonneg dn.le (sq_nonneg (β * γ' - γ * β'))
    linarith
  · -- one positive overlap
    have key := mixed_turn (p := ⟪C j, C k⟫_ℝ) (q := -⟪C i, C k⟫_ℝ) (r := -⟪C i, C j⟫_ℝ) (β := ⟪C j, proj (C i) u⟫_ℝ) (γ := ⟪C k, proj (C i) u⟫_ℝ) (s := ⟪proj (C i) v, H j⟫_ℝ) (t := ⟪proj (C i) v, H k⟫_ℝ)
      g (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) y1 y2
      (by have := mul_pos D0 x1; rw [su, c4] at this; rw [neg_sq]
          have e : (1 - ⟪C i, C j⟫_ℝ ^ 2 - ⟪C i, C k⟫_ℝ ^ 2 - ⟪C j, C k⟫_ℝ ^ 2 + 2 * ⟪C i, C j⟫_ℝ * ⟪C i, C k⟫_ℝ * ⟪C j, C k⟫_ℝ) * (⟪C j, proj (C i) u⟫_ℝ * ⟪H j, H j⟫_ℝ + ⟪C k, proj (C i) u⟫_ℝ * ⟪H j, H k⟫_ℝ) = ⟪C j, proj (C i) u⟫_ℝ * (1 - ⟪C i, C k⟫_ℝ ^ 2) + ⟪C k, proj (C i) u⟫_ℝ * (⟪C i, C j⟫_ℝ * ⟪C i, C k⟫_ℝ - ⟪C j, C k⟫_ℝ) := by
            linear_combination ⟪C j, proj (C i) u⟫_ℝ * hjj + ⟪C k, proj (C i) u⟫_ℝ * hjk
          rw [e] at this; linarith)
      (by have := mul_pos D0 x2; rw [su] at this; rw [neg_sq]
          have e : (1 - ⟪C i, C j⟫_ℝ ^ 2 - ⟪C i, C k⟫_ℝ ^ 2 - ⟪C j, C k⟫_ℝ ^ 2 + 2 * ⟪C i, C j⟫_ℝ * ⟪C i, C k⟫_ℝ * ⟪C j, C k⟫_ℝ) * (⟪C j, proj (C i) u⟫_ℝ * ⟪H j, H k⟫_ℝ + ⟪C k, proj (C i) u⟫_ℝ * ⟪H k, H k⟫_ℝ) = ⟪C j, proj (C i) u⟫_ℝ * (⟪C i, C j⟫_ℝ * ⟪C i, C k⟫_ℝ - ⟪C j, C k⟫_ℝ) + ⟪C k, proj (C i) u⟫_ℝ * (1 - ⟪C i, C j⟫_ℝ ^ 2) := by
            linear_combination ⟪C j, proj (C i) u⟫_ℝ * hjk + ⟪C k, proj (C i) u⟫_ℝ * hkk
          rw [e] at this; linarith)
      (by rw [real_inner_comm, su, real_inner_comm (proj (C i) v) (H j), real_inner_comm (proj (C i) v) (H k)] at yx; exact yx)
    rw [turn_form, real_inner_comm, su, real_inner_comm (proj (C i) v) (H j), real_inner_comm (proj (C i) v) (H k)] at f
    have v1 := sj (H j); have v2 := sj (H k)
    rw [c4] at v1
    generalize ⟪proj (C i) v, H j⟫_ℝ = s at *; generalize ⟪proj (C i) v, H k⟫_ℝ = t at *
    generalize ⟪C j, proj (C i) v⟫_ℝ = β at *; generalize ⟪C k, proj (C i) v⟫_ℝ = γ at *
    generalize ⟪C j, proj (C i) u⟫_ℝ = β' at *; generalize ⟪C k, proj (C i) u⟫_ℝ = γ' at *
    generalize ⟪C i, C j⟫_ℝ = a at *; generalize ⟪C i, C k⟫_ℝ = b at *; generalize ⟪C j, C k⟫_ℝ = c at *
    have b1 : β = (1 - a ^ 2) * s - (a * b - c) * t := by
      refine mul_left_cancel₀ D0.ne' ?_
      linear_combination (-(1 - a ^ 2) * (1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c)) * v1 + ((a * b - c) * (1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c)) * v2 - (1 - a ^ 2) * β * hjj - (1 - a ^ 2) * γ * hjk + (a * b - c) * β * hjk + (a * b - c) * γ * hkk
    have b2 : γ = (1 - b ^ 2) * t - (a * b - c) * s := by
      refine mul_left_cancel₀ D0.ne' ?_
      linear_combination (-(1 - b ^ 2) * (1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c)) * v2 + ((a * b - c) * (1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c)) * v1 - (1 - b ^ 2) * β * hjk - (1 - b ^ 2) * γ * hkk + (a * b - c) * β * hjj + (a * b - c) * γ * hjk
    rw [b1, b2] at f
    linarith

/-- **Five letters can be shortened** (064zf, section 3). -/
theorem Tri.five {C H : Fin 3 → E} (T : Tri C H) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {v u : E} (hv : Good C H v) (hu : Good C H u)
    (short : ∀ l : List (Fin 3), l ≠ [] → l.length ≤ 4 → 0 < ⟪v, pr C l u⟫_ℝ) : 0 < ⟪v, pr C [i, j, k, i, j] u⟫_ℝ := by
  by_contra n
  have f := not_lt.1 n
  have sw : ∀ c x y : E, ⟪x, proj c y⟫_ℝ = ⟪proj c x, y⟫_ℝ := fun c x y => by rw [(adj _ _ _).1, (adj _ _ _).2]
  have h1 := T.signs ij ik jk hv (T.good hu j) f (short [j, k, i, j] (by simp) (by simp)) (short [i, k, i, j] (by simp) (by simp)) (short [i, j, i, j] (by simp) (by simp)) (short [i, j, k, j] (by simp) (by simp))
  have f' : ⟪proj (C i) v, pr C [j, k, i, j] u⟫_ℝ ≤ 0 := by rw [← sw]; exact f
  have s' : ∀ l : List (Fin 3), l.length ≤ 3 → 0 < ⟪proj (C i) v, pr C l u⟫_ℝ := fun l hl => by rw [← sw]; exact short (i :: l) (by simp) (by simp only [List.length_cons]; omega)
  have h2 := T.signs jk ij.symm ik.symm (T.good hv i) hu f' (s' _ (by simp)) (s' _ (by simp)) (s' _ (by simp)) (s' _ (by simp))
  obtain ⟨gj, gk⟩ := T.neg ij ik jk h1.1
  obtain ⟨gc, -⟩ := T.neg jk ij.symm ik.symm h2.1
  have gg : 0 < ⟪C i, C j⟫_ℝ * ⟪C j, C k⟫_ℝ := mul_pos_of_neg_of_neg gj gc
  have same := (mul_pos_iff_of_pos_left gg).1 h1.2.2.2
  have F3 := short [i, k, j] (by simp) (by simp)
  have D0 := (T.nums ij ik jk).2.1
  have p2 := (T.nums ij ik jk).1
  -- expansions in the centres
  have d' : ∀ a b, ⟪H a, C b⟫_ℝ = if a = b then 1 else 0 := fun a b => by rw [real_inner_comm, T.dual]; by_cases e : a = b <;> simp [e, eq_comm]
  have ev := expand d' ij ik jk v
  have eu := expand d' ij ik jk u
  rw [real_inner_comm v (H i), real_inner_comm v (H j), real_inner_comm v (H k)] at ev
  rw [real_inner_comm u (H i), real_inner_comm u (H j), real_inner_comm u (H k)] at eu
  have mj := (hv j).1; have mk := (hv k).1; have mi' := (hu i).1; have mk' := (hu k).1
  have ui := inner_self_one (T.unit i); have uj := inner_self_one (T.unit j); have uk := inner_self_one (T.unit k)
  have c1 := real_inner_comm (C i) (C j); have c2 := real_inner_comm (C i) (C k); have c3 := real_inner_comm (C j) (C k)
  have av : ∀ x : E, ⟪x, v⟫_ℝ = ⟪v, H i⟫_ℝ * ⟪x, C i⟫_ℝ + ⟪v, H j⟫_ℝ * ⟪x, C j⟫_ℝ + ⟪v, H k⟫_ℝ * ⟪x, C k⟫_ℝ := fun x => by nth_rw 1 [ev]; simp only [inner_add_right, real_inner_smul_right]
  have au : ∀ x : E, ⟪x, u⟫_ℝ = ⟪u, H i⟫_ℝ * ⟪x, C i⟫_ℝ + ⟪u, H j⟫_ℝ * ⟪x, C j⟫_ℝ + ⟪u, H k⟫_ℝ * ⟪x, C k⟫_ℝ := fun x => by nth_rw 1 [eu]; simp only [inner_add_right, real_inner_smul_right]
  have vu : ⟪v, u⟫_ℝ = ⟪u, H i⟫_ℝ * ⟪C i, v⟫_ℝ + ⟪u, H j⟫_ℝ * ⟪C j, v⟫_ℝ + ⟪u, H k⟫_ℝ * ⟪C k, v⟫_ℝ := by rw [au v, real_inner_comm v (C i), real_inner_comm v (C j), real_inner_comm v (C k)]
  have v1 := av (C i); have v2 := av (C j); have v3 := av (C k); have u1 := au (C i); have u2 := au (C j); have u3 := au (C k)
  rw [ui] at v1 u1; rw [uj, c1] at v2 u2; rw [uk, c2, c3] at v3 u3
  have sb : ⟪C j, proj (C i) v⟫_ℝ = ⟪C j, v⟫_ℝ - ⟪C i, C j⟫_ℝ * ⟪C i, v⟫_ℝ := (adj _ _ _).2
  have sa : ⟪C i, proj (C j) u⟫_ℝ = ⟪C i, u⟫_ℝ - ⟪C i, C j⟫_ℝ * ⟪C j, u⟫_ℝ := by rw [(adj _ _ _).2, c1]
  rw [sb, sa] at same
  have g3 : ⟪v, pr C [i, k, j] u⟫_ℝ = ⟪v, u⟫_ℝ - ⟪C i, v⟫_ℝ * ⟪C i, u⟫_ℝ - ⟪C j, v⟫_ℝ * ⟪C j, u⟫_ℝ + ⟪C i, C j⟫_ℝ * ⟪C i, v⟫_ℝ * ⟪C j, u⟫_ℝ - (⟪C k, v⟫_ℝ - ⟪C i, C k⟫_ℝ * ⟪C i, v⟫_ℝ) * (⟪C k, u⟫_ℝ - ⟪C j, C k⟫_ℝ * ⟪C j, u⟫_ℝ) := by
    simp only [pr]
    rw [sw, sw]; simp only [(adj _ _ _).1, (adj _ _ _).2, c1, c2, c3, ui, uj, uk]; ring
  have g5 : ⟪v, pr C [i, j, k, i, j] u⟫_ℝ = ⟪v, u⟫_ℝ - ⟪C i, v⟫_ℝ * ⟪C i, u⟫_ℝ - ⟪C j, v⟫_ℝ * ⟪C j, u⟫_ℝ + ⟪C i, C j⟫_ℝ * ⟪C i, v⟫_ℝ * ⟪C j, u⟫_ℝ
      + ⟪C i, C j⟫_ℝ * ((⟪C j, v⟫_ℝ - ⟪C i, C j⟫_ℝ * ⟪C i, v⟫_ℝ) * (⟪C i, u⟫_ℝ - ⟪C i, C j⟫_ℝ * ⟪C j, u⟫_ℝ))
      - ((⟪C k, v⟫_ℝ - ⟪C i, C k⟫_ℝ * ⟪C i, v⟫_ℝ) - ⟪C j, C k⟫_ℝ * (⟪C j, v⟫_ℝ - ⟪C i, C j⟫_ℝ * ⟪C i, v⟫_ℝ)) * ((⟪C k, u⟫_ℝ - ⟪C j, C k⟫_ℝ * ⟪C j, u⟫_ℝ) - ⟪C i, C k⟫_ℝ * (⟪C i, u⟫_ℝ - ⟪C i, C j⟫_ℝ * ⟪C j, u⟫_ℝ)) := by
    simp only [pr]
    rw [sw, sw, sw]; simp only [(adj _ _ _).1, (adj _ _ _).2, c1, c2, c3, ui, uj, uk]; ring
  obtain ⟨W3, w3⟩ : ∃ W, W = ⟪v, pr C [i, k, j] u⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨W5, w5⟩ : ∃ W, W = ⟪v, pr C [i, j, k, i, j] u⟫_ℝ := ⟨_, rfl⟩
  rw [← w3] at F3; rw [← w5] at f
  rw [g3, vu, v1, v2, v3, u1, u2, u3] at w3
  rw [g5, vu, v1, v2, v3, u1, u2, u3] at w5
  rw [v1, v2, u1, u2] at same
  clear g3 g5 vu v1 v2 v3 u1 u2 u3 av au ev eu sa sb h1 h2 short s' sw n f'
  generalize ⟪C i, C j⟫_ℝ = a at *; generalize ⟪C i, C k⟫_ℝ = b at *; generalize ⟪C j, C k⟫_ℝ = c at *
  generalize ⟪v, H i⟫_ℝ = o at *; generalize ⟪v, H j⟫_ℝ = m at *; generalize ⟪v, H k⟫_ℝ = n at *
  generalize ⟪u, H i⟫_ℝ = m' at *; generalize ⟪u, H j⟫_ℝ = o' at *; generalize ⟪u, H k⟫_ℝ = n' at *
  have a1 : -a < 1 := by nlinarith
  have := ThreeProjections.five (F5 := W5) (p := -a) (q := -b) (r := -c) (m := m) (n := n) (m' := m') (n' := n') (β := m * (1 - (-a) ^ 2) - n * (-c + -a * -b)) (α := m' * (1 - (-a) ^ 2) - n' * (-b + -a * -c))
    (by linarith) (by linarith) (by linarith) a1 (by linarith) mj mk mi' mk' rfl rfl (by linarith) (by rw [w3]; ring) (by rw [w5]; ring) F3
  linarith

/-- Equal neighbours and immediate returns can be removed anywhere. -/
theorem mid {C : Fin 3 → E} (x y : E) : ∀ l m : List (Fin 3), ⟪y, pr C (l ++ m) x⟫_ℝ = ⟪pr C l.reverse y, pr C m x⟫_ℝ
  | [], m => rfl
  | i :: l, m => by
    change ⟪y, proj (C i) (pr C (l ++ m) x)⟫_ℝ = _
    have ap : ∀ (l m : List (Fin 3)) (z : E), pr C (l ++ m) z = pr C l (pr C m z) := fun l m z => by
      induction l with
      | nil => rfl
      | cons i l ih => exact congrArg (proj (C i)) ih
    rw [(adj _ _ _).2, ← (adj (C i) y _).1, mid x (proj (C i) y) l m, List.reverse_cons, ap]; rfl

theorem Tri.repeat_ {C H : Fin 3 → E} (T : Tri C H) (x y : E) (l m : List (Fin 3)) (i : Fin 3) : ⟪y, pr C (l ++ i :: i :: m) x⟫_ℝ = ⟪y, pr C (l ++ i :: m) x⟫_ℝ := by
  rw [mid, mid, pr_idem T.unit]

theorem Tri.back {C H : Fin 3 → E} (T : Tri C H) {x y : E} (hx : Good C H x) (hy : Good C H y) (l m : List (Fin 3)) {i j : Fin 3} (ij : i ≠ j) (h : 0 < ⟪y, pr C (l ++ i :: m) x⟫_ℝ) :
    0 < ⟪y, pr C (l ++ i :: j :: i :: m) x⟫_ℝ := by
  rw [mid] at h ⊢
  have gv := T.goods hy l.reverse
  have gu := T.goods hx m
  change 0 < ⟪_, proj (C i) (pr C m x)⟫_ℝ at h
  change 0 < ⟪_, proj (C i) (proj (C j) (proj (C i) (pr C m x)))⟫_ℝ
  generalize pr C l.reverse y = v at *; generalize pr C m x = u at *
  obtain ⟨k, ik, jk⟩ : ∃ k, i ≠ k ∧ j ≠ k := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
  have N := T.nums ij ik jk
  have ou := perp_proj (T.unit i) u; have ov := perp_proj (T.unit i) v
  have gu := T.good gu i; have gv := T.good gv i
  have idem : ⟪v, proj (C i) u⟫_ℝ = ⟪proj (C i) v, proj (C i) u⟫_ℝ := by rw [(adj (C i) v (proj (C i) u)).1, ou]; ring
  have sw : ∀ c x y : E, ⟪x, proj c y⟫_ℝ = ⟪proj c x, y⟫_ℝ := fun c x y => by rw [(adj _ _ _).1, (adj _ _ _).2]
  rw [idem] at h; rw [sw, (adj _ _ _).2]
  generalize proj (C i) u = u' at *; generalize proj (C i) v = v' at *
  have ev := expand T.dual ij ik jk v'; have eu := expand T.dual ij ik jk u'
  rw [ov, zero_smul, zero_add] at ev; rw [ou, zero_smul, zero_add] at eu
  have pv := (gv k).1; have pu := (gu k).1
  have c4 := real_inner_comm (H j) (H k)
  have e1 : ⟪v', H k⟫_ℝ = ⟪C j, v'⟫_ℝ * ⟪H j, H k⟫_ℝ + ⟪C k, v'⟫_ℝ * ⟪H k, H k⟫_ℝ := by nth_rw 1 [ev]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e2 : ⟪u', H k⟫_ℝ = ⟪C j, u'⟫_ℝ * ⟪H j, H k⟫_ℝ + ⟪C k, u'⟫_ℝ * ⟪H k, H k⟫_ℝ := by nth_rw 1 [eu]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e3 : ⟪v', u'⟫_ℝ = ⟪C j, v'⟫_ℝ * (⟪C j, u'⟫_ℝ * ⟪H j, H j⟫_ℝ + ⟪C k, u'⟫_ℝ * ⟪H j, H k⟫_ℝ) + ⟪C k, v'⟫_ℝ * (⟪C j, u'⟫_ℝ * ⟪H j, H k⟫_ℝ + ⟪C k, u'⟫_ℝ * ⟪H k, H k⟫_ℝ) := by
    nth_rw 1 [ev]; nth_rw 1 [eu]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, c4]; ring
  have N3 := (T.nums ik ij jk.symm).2.2.1; have N2 := (T.nums jk ij.symm ik.symm).2.2.2; have N1 := N.2.2.1
  rw [real_inner_comm (C j) (C k)] at N3; rw [real_inner_comm (C i) (C j), real_inner_comm (C i) (C k)] at N2
  have D0 := N.2.1; have K0 := N.1
  have KK := T.pos k k
  have g2 : 0 < ⟪C i, C j⟫_ℝ ^ 2 := by have := T.skew i j; positivity
  have t1 := mul_pos pv pu
  have t2 := mul_pos (mul_pos g2 h) KK
  refine (mul_pos_iff_of_pos_left KK).1 ?_
  rw [e1, e2] at t1; rw [e3] at t2 ⊢
  have key : ⟪H j, H j⟫_ℝ * ⟪H k, H k⟫_ℝ - ⟪H j, H k⟫_ℝ ^ 2 = ⟪H k, H k⟫_ℝ * 1 + ⟪C i, C j⟫_ℝ ^ 2 * (⟪H j, H j⟫_ℝ * ⟪H k, H k⟫_ℝ - ⟪H j, H k⟫_ℝ ^ 2) := by
    generalize ⟪C i, C j⟫_ℝ = a at *; generalize ⟪C i, C k⟫_ℝ = b at *; generalize ⟪C j, C k⟫_ℝ = c at *
    generalize ⟪H j, H j⟫_ℝ = X at *; generalize ⟪H k, H k⟫_ℝ = Y at *; generalize ⟪H j, H k⟫_ℝ = Z at *
    obtain ⟨D, hD⟩ : ∃ D, D = 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c := ⟨_, rfl⟩
    have jj : D * X = 1 - b ^ 2 := by rw [hD]; linarith
    have kk : D * Y = 1 - a ^ 2 := by rw [hD]; linarith
    have zz : D * Z = a * b - c := by rw [hD]; linarith
    rw [← hD] at D0
    refine mul_left_cancel₀ (mul_pos D0 D0).ne' ?_
    have : D * D * (Y * 1 + a ^ 2 * (X * Y - Z ^ 2)) = D * (D * Y) + a ^ 2 * ((D * X) * (D * Y) - (D * Z) ^ 2) := by ring
    rw [this]
    have : D * D * (X * Y - Z ^ 2) = (D * X) * (D * Y) - (D * Z) ^ 2 := by ring
    rw [this, jj, kk, zz, hD]; ring
  have t3 := mul_pos K0 t1
  have : ⟪H k, H k⟫_ℝ * (⟪C j, v'⟫_ℝ * (⟪C j, u'⟫_ℝ * ⟪H j, H j⟫_ℝ + ⟪C k, u'⟫_ℝ * ⟪H j, H k⟫_ℝ) + ⟪C k, v'⟫_ℝ * (⟪C j, u'⟫_ℝ * ⟪H j, H k⟫_ℝ + ⟪C k, u'⟫_ℝ * ⟪H k, H k⟫_ℝ) - ⟪C j, v'⟫_ℝ * ⟪C j, u'⟫_ℝ)
      = ⟪C i, C j⟫_ℝ ^ 2 * (⟪C j, v'⟫_ℝ * (⟪C j, u'⟫_ℝ * ⟪H j, H j⟫_ℝ + ⟪C k, u'⟫_ℝ * ⟪H j, H k⟫_ℝ) + ⟪C k, v'⟫_ℝ * (⟪C j, u'⟫_ℝ * ⟪H j, H k⟫_ℝ + ⟪C k, u'⟫_ℝ * ⟪H k, H k⟫_ℝ)) * ⟪H k, H k⟫_ℝ
        + (1 - ⟪C i, C j⟫_ℝ ^ 2) * ((⟪C j, v'⟫_ℝ * ⟪H j, H k⟫_ℝ + ⟪C k, v'⟫_ℝ * ⟪H k, H k⟫_ℝ) * (⟪C j, u'⟫_ℝ * ⟪H j, H k⟫_ℝ + ⟪C k, u'⟫_ℝ * ⟪H k, H k⟫_ℝ)) := by
    linear_combination (⟪C j, v'⟫_ℝ * ⟪C j, u'⟫_ℝ) * key
  rw [this]; linarith

theorem fourth : ∀ a b c d : Fin 3, (a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ c ≠ d ∧ b ≠ d) → d = a := by decide

/-- **064zf: words without a repeated letter suffice, for both signs of the product of the overlaps.**  If all prescribed rays pass the orientation test and all nonempty words without a repeated letter
(so of at most three projections) have positive products, then every nonempty word has. -/
theorem all_words {C H : Fin 3 → E} (T : Tri C H) {S : Set E} (hS : ∀ X ∈ S, Good C H X) (test : ∀ X ∈ S, ∀ Y ∈ S, ∀ l : List (Fin 3), l ≠ [] → l.Nodup → 0 < ⟪Y, pr C l X⟫_ℝ) :
    ∀ X ∈ S, ∀ Y ∈ S, ∀ l : List (Fin 3), l ≠ [] → 0 < ⟪Y, pr C l X⟫_ℝ := by
  have main : ∀ n : ℕ, ∀ X ∈ S, ∀ Y ∈ S, ∀ l : List (Fin 3), l.length = n → l ≠ [] → 0 < ⟪Y, pr C l X⟫_ℝ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X hX Y hY l hl h0
      have rep : ∀ (a m : List (Fin 3)) (i : Fin 3), l = a ++ i :: i :: m → 0 < ⟪Y, pr C l X⟫_ℝ := fun a m i e => by
        rw [e, T.repeat_]; exact ih _ (by rw [← hl, e]; simp) X hX Y hY _ rfl (by simp)
      have ret : ∀ (a m : List (Fin 3)) (i j : Fin 3), l = a ++ i :: j :: i :: m → 0 < ⟪Y, pr C l X⟫_ℝ := fun a m i j e => by
        by_cases ij : i = j
        · subst ij; exact rep a (i :: m) i e
        · rw [e]; exact T.back (hS X hX) (hS Y hY) a m ij (ih _ (by rw [← hl, e]; simp) X hX Y hY _ rfl (by simp))
      match l, h0 with
      | [a], _ => exact test X hX Y hY _ (by simp) (by simp)
      | [a, b], _ =>
        by_cases ab : a = b
        · subst ab; exact rep [] [] a rfl
        · exact test X hX Y hY _ (by simp) (by simp [ab])
      | a :: b :: c :: m, _ =>
        by_cases ab : a = b
        · subst ab; exact rep [] _ a rfl
        by_cases bc : b = c
        · subst bc; exact rep [a] _ b rfl
        by_cases ac : a = c
        · subst ac; exact ret [] _ a b rfl
        match m with
        | [] => exact test X hX Y hY _ (by simp) (by simp [ab, bc, ac])
        | d :: m =>
          by_cases cd : c = d
          · subst cd; exact rep [a, b] _ c rfl
          by_cases bd : b = d
          · subst bd; exact ret [a] _ b c rfl
          have ad : d = a := fourth a b c d ⟨ab, bc, ac, cd, bd⟩
          subst ad
          match m with
          | [] =>
            simp only [List.length_cons, List.length_nil] at hl
            have mem : ∀ x ∈ ({Y, X} : Set E), x ∈ S := by rintro x (rfl | rfl) <;> assumption
            exact T.four ab ac bc (hS Y hY) (hS X hX) fun x hx y hy l' h0 h3 => ih _ (by omega) y (mem y hy) x (mem x hx) l' rfl h0
          | e :: m =>
            by_cases de : d = e
            · subst de; exact rep [d, b, c] _ d rfl
            by_cases ce : c = e
            · subst ce; exact ret [d, b] _ c d rfl
            have eb : e = b := fourth b d c e ⟨Ne.symm ab, ac, bc, ce, de⟩
            subst eb
            simp only [List.length_cons] at hl
            have ap : ∀ (l m : List (Fin 3)) (z : E), pr C (l ++ m) z = pr C l (pr C m z) := fun l m z => by
              induction l with
              | nil => rfl
              | cons i l ih => exact congrArg (proj (C i)) ih
            have := T.five ab ac bc (hS Y hY) (T.goods (hS X hX) m) fun l' h0 h4 => by
              rw [← ap]; exact ih _ (by rw [List.length_append]; omega) X hX Y hY _ rfl (by simp [h0])
            exact this
  exact fun X hX Y hY l => main _ X hX Y hY l rfl

end ThreeProjections
