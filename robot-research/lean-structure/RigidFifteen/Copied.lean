import RigidFifteen.Statement
import ThreeSquares.Space

/-! Taken over from the library ThreeColours (M445, `Search.lean` and `Thirteen.lean`, still being made on 31 December 2026), so that this library does not depend on it: the equations hold for real rays;
no four-cycle; the thirteen rays are fixed by their right angles, one of them not needed (073, section 3). -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace RigidFifteen

variable {V : Type}

/-- The path formula. -/
theorem path_formula {p a b q : E} (hp : p ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (pa : ⟪p, a⟫_ℝ = 0) (ab : ⟪a, b⟫_ℝ = 0) (bq : ⟪b, q⟫_ℝ = 0) :
    cosSq p q = (1 - cosSq p b) * (1 - cosSq a q) := by
  have F := frame_cr (norm_nz ha) (norm_nz hb) (inner_nz_zero ab)
  have P := unit_sq F (norm_nz hp)
  have Q := unit_sq F (norm_nz hq)
  simp only [cosSq_nz]
  rw [real_inner_comm (nz q) (nz a), F.inner (nz p) (nz q)]
  have qb : ⟪nz q, nz b⟫_ℝ = 0 := inner_nz_zero (by rw [real_inner_comm]; exact bq)
  rw [inner_nz_zero pa] at P ⊢
  rw [qb] at Q ⊢
  have e1 : ⟪nz p, cr (nz a) (nz b)⟫_ℝ ^ 2 = 1 - ⟪nz p, nz b⟫_ℝ ^ 2 := by linarith
  have e2 : ⟪nz q, cr (nz a) (nz b)⟫_ℝ ^ 2 = 1 - ⟪nz q, nz a⟫_ℝ ^ 2 := by linarith
  rw [← e1, ← e2]; ring

/-- Two orthogonal nonzero vectors complete to a base. -/
theorem base_cr {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (h : ⟪a, b⟫_ℝ = 0) : IsBase a b (cr a b) := by
  refine ⟨ha, hb, fun e => ?_, h, inner_cr_left a b, inner_cr_right a b⟩
  have := inner_cr_cr a b a b
  rw [e, inner_zero_left, h, zero_mul, sub_zero] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · exact ha (inner_self_eq_zero.1 h)
  · exact hb (inner_self_eq_zero.1 h)

/-- **The squared cosines satisfy the equations.** -/
theorem cosSystem {x : V → E} (hx : RealRays x) : CosSystem (orthGraph x) fun v w => cosSq (x v) (x w) where
  symm v w := cosSq_comm _ _
  nonneg v w := cosSq_nonneg _ _
  le_one v w := cosSq_le_one _ _
  edge v w h := cosSq_orth h.2
  base a b c hab hac hbc u _ _ _ := baseSum _ _ _ _ ⟨hx.1 a, hx.1 b, hx.1 c, hab.2, hac.2, hbc.2⟩ (hx.1 u)
  pair a b h _ u _ _ := by
    have := baseSum _ _ _ _ (base_cr (hx.1 a) (hx.1 b) h.2) (hx.1 u)
    have := cosSq_nonneg (x u) (cr (x a) (x b))
    linarith
  path p a b q pa ab bq _ _ _ _ _ := path_formula (hx.1 p) (hx.1 a) (hx.1 b) (hx.1 q) pa.2 ab.2 bq.2

/-- A vector orthogonal to two vectors on different lines is a multiple of their cross product. -/
theorem parallel_cr {a b v : E} (hc : cr a b ≠ 0) (ha : ⟪v, a⟫_ℝ = 0) (hb : ⟪v, b⟫_ℝ = 0) : ∃ r : ℝ, v = r • cr a b := by
  have hd : ⟪cr a b, cr a b⟫_ℝ ≠ 0 := fun h => hc (inner_self_eq_zero.1 h)
  refine ⟨⟪v, cr a b⟫_ℝ / ⟪cr a b, cr a b⟫_ℝ, ?_⟩
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hd]
  rw [inner_eq] at ha hb
  simp only [inner_eq]
  ext i; fin_cases i <;> simp [cr]
  · linear_combination ((a 2 * b 0 - a 0 * b 2) * a 2 - (a 0 * b 1 - a 1 * b 0) * a 1) * hb - ((a 2 * b 0 - a 0 * b 2) * b 2 - (a 0 * b 1 - a 1 * b 0) * b 1) * ha
  · linear_combination ((a 0 * b 1 - a 1 * b 0) * a 0 - (a 1 * b 2 - a 2 * b 1) * a 2) * hb - ((a 0 * b 1 - a 1 * b 0) * b 0 - (a 1 * b 2 - a 2 * b 1) * b 2) * ha
  · linear_combination ((a 1 * b 2 - a 2 * b 1) * a 1 - (a 2 * b 0 - a 0 * b 2) * a 0) * hb - ((a 1 * b 2 - a 2 * b 1) * b 1 - (a 2 * b 0 - a 0 * b 2) * b 0) * ha

theorem cr_ne {a b : E} (ha : a ≠ 0) (h : ∀ r : ℝ, b ≠ r • a) : cr a b ≠ 0 := by
  intro e
  have hd : ⟪a, a⟫_ℝ ≠ 0 := fun h => ha (inner_self_eq_zero.1 h)
  have e0 := congrArg (fun v : E => v 0) e
  have e1 := congrArg (fun v : E => v 1) e
  have e2 := congrArg (fun v : E => v 2) e
  simp [cr] at e0 e1 e2
  apply h (⟪b, a⟫_ℝ / ⟪a, a⟫_ℝ)
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hd]
  simp only [inner_eq]
  ext i; fin_cases i <;> simp
  · linear_combination (-a 1) * e2 + a 2 * e1
  · linear_combination (a 0) * e2 - a 2 * e0
  · linear_combination (-a 0) * e1 + a 1 * e0

/-- Real rays have no four-cycle. -/
theorem noSquare {x : V → E} (hx : RealRays x) : NoSquare (orthGraph x) := by
  intro u v w z huv uw vw uz vz
  by_contra hwz
  have hc := cr_ne (hx.1 u) (hx.2 u v huv)
  obtain ⟨r, hr⟩ := parallel_cr hc (by rw [real_inner_comm]; exact uw.2) (by rw [real_inner_comm]; exact vw.2)
  obtain ⟨s, hs⟩ := parallel_cr hc (by rw [real_inner_comm]; exact uz.2) (by rw [real_inner_comm]; exact vz.2)
  have r0 : r ≠ 0 := by rintro rfl; exact hx.1 w (by rw [hr, zero_smul])
  exact hx.2 w z hwz (s * r⁻¹) (by rw [hs, hr, smul_smul, inv_mul_cancel_right₀ r0])

/-! ### Transport along bijections -/

theorem realRays_comp {W : Type} {x : V → E} (hx : RealRays x) {f : W → V} (hf : Function.Injective f) : RealRays (x ∘ f) :=
  ⟨fun _ => hx.1 _, fun _ _ h => hx.2 _ _ (hf.ne h)⟩

/-- The rays named by the elements of an equivalent type. -/
def orthIso {W : Type} (x : V → E) (e : W ≃ V) : orthGraph (x ∘ e) ≃g orthGraph x where
  toEquiv := e
  map_rel_iff' := by intro a b; simp [orthGraph]

theorem colorable_iso {W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {n : ℕ} (h : G.Colorable n) : H.Colorable n :=
  h.of_hom e.symm.toHom

/-! ### Frames and integer vectors -/

/-- The isometry that brings the coordinate axes to a frame. -/
theorem ofFrame' {A B C : E} (h : IsFrame A B C) : ∃ U : E ≃ₗᵢ[ℝ] E, ∀ z : E, U z = z 0 • A + z 1 • B + z 2 • C := by
  obtain ⟨na, nb, nc, ab, ac, bc⟩ := h
  have ho : Orthonormal ℝ ![A, B, C] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [na, nb, nc, ab, ac, bc, real_inner_comm A, real_inner_comm B C]
  let b := basisOfOrthonormalOfCardEqFinrank ho (by simp)
  have hb : ⇑b = ![A, B, C] := coe_basisOfOrthonormalOfCardEqFinrank ho (by simp)
  let o : OrthonormalBasis (Fin 3) ℝ E := b.toOrthonormalBasis (by rw [hb]; exact ho)
  have hob : ⇑o = ![A, B, C] := by rw [Module.Basis.coe_toOrthonormalBasis, hb]
  refine ⟨o.repr.symm, fun z => ?_⟩
  rw [← o.sum_repr_symm, Fin.sum_univ_three]
  simp [hob]

theorem ofFrame {A B C : E} (h : IsFrame A B C) : ∃ U : E ≃ₗᵢ[ℝ] E, ∀ z : Fin 3 → ℤ, U (rv z) = (z 0 : ℝ) • A + (z 1 : ℝ) • B + (z 2 : ℝ) • C := by
  obtain ⟨U, hU⟩ := ofFrame' h
  exact ⟨U, fun z => by rw [hU]; simp [rv]⟩

theorem inner_rv (z w : Fin 3 → ℤ) : ⟪rv z, rv w⟫_ℝ = ((z 0 * w 0 + z 1 * w 1 + z 2 * w 2 : ℤ) : ℝ) := by
  rw [inner_eq]; simp [rv]

/-- The integer cross product. -/
def crZ (z w : Fin 3 → ℤ) : Fin 3 → ℤ := ![z 1 * w 2 - z 2 * w 1, z 2 * w 0 - z 0 * w 2, z 0 * w 1 - z 1 * w 0]

theorem cr_rv (z w : Fin 3 → ℤ) : cr (rv z) (rv w) = rv (crZ z w) := by
  ext i; fin_cases i <;> simp [cr, rv, crZ]

theorem rv_eq_zero {z : Fin 3 → ℤ} : rv z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    have h2 := congrArg (fun v : E => v 2) h
    simp [rv] at h0 h1 h2
    funext i; fin_cases i <;> simp [h0, h1, h2]
  · rintro rfl; ext i; fin_cases i <;> simp [rv]

theorem rv_smul (k : ℤ) (z : Fin 3 → ℤ) : rv (k • z) = (k : ℝ) • rv z := by
  ext i; fin_cases i <;> simp [rv]

/-- Integer vectors with nonzero cross products are different rays. -/
theorem realRays_rv {V : Type} {z : V → Fin 3 → ℤ} (h0 : ∀ v, z v ≠ 0) (h : ∀ v w, v ≠ w → crZ (z v) (z w) ≠ 0) : RealRays fun v => rv (z v) := by
  refine ⟨fun v e => h0 v (rv_eq_zero.1 e), fun v w hvw r e => h v w hvw (rv_eq_zero.1 ?_)⟩
  have e' : rv (z w) = r • rv (z v) := e
  rw [← cr_rv, e']
  ext i; fin_cases i <;> simp [cr] <;> ring

/-! ### The real equations -/

/-- **073, section 3**: `X, Y, Z` are the coordinates in the frame of the three axes. -/
theorem core {X Y Z : Fin 13 → ℝ} (a1 : X 1 = 0) (a3 : X 3 = 0) (a7 : Y 7 = 0) (a9 : Y 9 = 0) (a5 : Z 5 = 0) (a11 : Z 11 = 0)
    (y1 : Y 1 ≠ 0) (y3 : Y 3 ≠ 0) (x5 : X 5 ≠ 0) (y5 : Y 5 ≠ 0) (x7 : X 7 ≠ 0) (z7 : Z 7 ≠ 0) (z9 : Z 9 ≠ 0) (y11 : Y 11 ≠ 0)
    (n4 : ¬(X 4 = 0 ∧ Y 4 = 0 ∧ Z 4 = 0)) (n6 : ¬(X 6 = 0 ∧ Y 6 = 0 ∧ Z 6 = 0)) (n10 : ¬(X 10 = 0 ∧ Y 10 = 0 ∧ Z 10 = 0)) (n12 : ¬(X 12 = 0 ∧ Y 12 = 0 ∧ Z 12 = 0))
    (h : ∀ i j : Fin 13, (i, j) ∈ [((5 : Fin 13), (11 : Fin 13)), (7, 9), (4, 1), (4, 9), (4, 11), (6, 3), (6, 7), (6, 11), (10, 3), (10, 5), (10, 9), (12, 1), (12, 5), (12, 7)] →
      X i * X j + Y i * Y j + Z i * Z j = 0) :
    ∃ m n : ℝ, m * m = 1 ∧ n * n = 1 ∧ (Z 1 = -(m * n) * Y 1 ∧ Z 3 = m * n * Y 3) ∧ (Y 5 = -m * X 5 ∧ Y 11 = m * X 11) ∧ (Z 7 = -n * X 7 ∧ Z 9 = n * X 9) ∧
      (Y 4 = -m * X 4 ∧ Z 4 = -n * X 4) ∧ (Y 6 = -m * X 6 ∧ Z 6 = n * X 6) ∧ (Y 10 = m * X 10 ∧ Z 10 = -n * X 10) ∧ (Y 12 = m * X 12 ∧ Z 12 = n * X 12) := by
  obtain ⟨m, hm⟩ : ∃ m, Y 5 = -m * X 5 := ⟨-(Y 5 / X 5), by field_simp⟩
  obtain ⟨n, hn⟩ : ∃ n, Z 7 = -n * X 7 := ⟨-(Z 7 / X 7), by field_simp⟩
  have m0 : m ≠ 0 := by rintro rfl; exact y5 (by rw [hm]; ring)
  have n0 : n ≠ 0 := by rintro rfl; exact z7 (by rw [hn]; ring)
  have e1 := h 5 11 (by simp)
  have e2 := h 7 9 (by simp)
  have e3 := h 4 1 (by simp)
  have e4 := h 4 9 (by simp)
  have e5 := h 4 11 (by simp)
  have e6 := h 6 3 (by simp)
  have e7 := h 6 7 (by simp)
  have e8 := h 6 11 (by simp)
  have e9 := h 10 3 (by simp)
  have e10 := h 10 5 (by simp)
  have e11 := h 10 9 (by simp)
  have e12 := h 12 1 (by simp)
  have e13 := h 12 5 (by simp)
  have e14 := h 12 7 (by simp)
  simp only [a1, a3, a7, a9, a5, a11, hm, hn, mul_zero, zero_add, add_zero] at *
  have cn : ∀ {a b : ℝ}, a ≠ 0 → a * b = 0 → b = 0 := fun ha h => (mul_eq_zero.1 h).resolve_left ha
  have f1 : X 11 - m * Y 11 = 0 := cn x5 (by linear_combination e1)
  have f2 : X 9 - n * Z 9 = 0 := cn x7 (by linear_combination e2)
  have f3 : Y 4 + m * X 4 = 0 := cn y11 (by linear_combination e5 - X 4 * f1)
  have f4 : Z 4 + n * X 4 = 0 := cn z9 (by linear_combination e4 - X 4 * f2)
  have f5 : X 6 - n * Z 6 = 0 := cn x7 (by linear_combination e7)
  have f6 : Y 6 + m * X 6 = 0 := cn y11 (by linear_combination e8 - X 6 * f1)
  have f7 : X 10 - m * Y 10 = 0 := cn x5 (by linear_combination e10)
  have f8 : Z 10 + n * X 10 = 0 := cn z9 (by linear_combination e11 - X 10 * f2)
  have f9 : X 12 - m * Y 12 = 0 := cn x5 (by linear_combination e13)
  have f10 : X 12 - n * Z 12 = 0 := cn x7 (by linear_combination e14)
  have x4 : X 4 ≠ 0 := fun h => n4 ⟨h, by linear_combination f3 - m * h, by linear_combination f4 - n * h⟩
  have z6 : Z 6 ≠ 0 := fun h => by
    have h' : X 6 = 0 := by linear_combination f5 + n * h
    exact n6 ⟨h', by linear_combination f6 - m * h', h⟩
  have y10 : Y 10 ≠ 0 := fun h => by
    have h' : X 10 = 0 := by linear_combination f7 + m * h
    exact n10 ⟨h', h, by linear_combination f8 - n * h'⟩
  have x12 : X 12 ≠ 0 := fun h => n12 ⟨h, cn m0 (by linear_combination h - f9), cn n0 (by linear_combination h - f10)⟩
  have g1 : m * Y 1 + n * Z 1 = 0 := cn x4 (by linear_combination -e3 + Y 1 * f3 + Z 1 * f4)
  have g2 : n * Y 1 + m * Z 1 = 0 := cn x12 (by linear_combination m * n * e12 + n * Y 1 * f9 + m * Z 1 * f10)
  have g3 : Z 3 - m * n * Y 3 = 0 := cn z6 (by linear_combination e6 - Y 3 * f6 + m * Y 3 * f5)
  have g4 : Y 3 - m * n * Z 3 = 0 := cn y10 (by linear_combination e9 - Z 3 * f8 + n * Z 3 * f7)
  have g5 : m * m - n * n = 0 := cn y1 (by linear_combination m * g1 - n * g2)
  have g6 : m * n * (m * n) - 1 = 0 := cn y3 (by linear_combination -g4 - m * n * g3)
  have g7 : m * m = 1 := by
    have : (m * m + 1) * (m * m - 1) = 0 := by linear_combination g6 + m * m * g5
    have := cn (by nlinarith [mul_self_nonneg m]) this
    linarith
  have g8 : n * n = 1 := by linarith
  refine ⟨m, n, g7, g8, ⟨?_, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination n * g1 - Z 1 * g8
  · linear_combination g3
  · linear_combination -m * f1 - Y 11 * g7
  · linear_combination -n * f2 - Z 9 * g8
  · linear_combination f3
  · linear_combination f4
  · linear_combination f6
  · linear_combination -n * f5 - Z 6 * g8
  · linear_combination -m * f7 - Y 10 * g7
  · linear_combination f8
  · linear_combination -m * f9 - Y 12 * g7
  · linear_combination -n * f10 - Z 12 * g8

/-! ### In space -/

theorem inner_nz_right {u v : E} (h : ⟪u, v⟫_ℝ = 0) : ⟪u, nz v⟫_ℝ = 0 := by rw [nz, real_inner_smul_right, h, mul_zero]

theorem orthZ {V : Type} {z : V → Fin 3 → ℤ} {i j : V} : (orthGraph fun k => rv (z k)).Adj i j ↔ i ≠ j ∧ z i 0 * z j 0 + z i 1 * z j 1 + z i 2 * z j 2 = 0 := by
  change (i ≠ j ∧ ⟪rv (z i), rv (z j)⟫_ℝ = 0) ↔ _
  rw [inner_rv, Int.cast_eq_zero]

/-- **073, section 3**: thirteen different rays with the right angles of the poles except perhaps the one between `(0,1,-1)` and `(0,1,1)` are the thirteen poles up to an isometry and lengths. -/
theorem missingPair (x : Fin 13 → E) (hx : RealRays x) (h : ∀ i j, (i, j) ≠ (1, 3) → (i, j) ≠ (3, 1) → (orthGraph fun k => rv (poles k)).Adj i j → ⟪x i, x j⟫_ℝ = 0) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, ∃ r : ℝ, x i = r • U (rv (poles i)) := by
  have P : ∀ i j : Fin 13, ((i, j) ≠ (1, 3) ∧ (i, j) ≠ (3, 1) ∧ i ≠ j ∧ poles i 0 * poles j 0 + poles i 1 * poles j 1 + poles i 2 * poles j 2 = 0) → ⟪x i, x j⟫_ℝ = 0 :=
    fun i j hij => h i j hij.1 hij.2.1 (orthZ.2 hij.2.2)
  have F : IsFrame (nz (x 8)) (nz (x 2)) (nz (x 0)) := IsBase.frame ⟨hx.1 _, hx.1 _, hx.1 _, P _ _ (by decide), P _ _ (by decide), P _ _ (by decide)⟩
  have par : ∀ (i j : Fin 13) (t : ℝ), i ≠ j → x i = t • nz (x j) → False := fun i j t hij e => hx.2 j i hij.symm (t * ‖x j‖⁻¹) (by rw [e, nz, smul_smul])
  have R := fun i => F.repr (x i)
  have pX : ∀ i, i ≠ 8 → ⟪x i, nz (x 2)⟫_ℝ = 0 → ⟪x i, nz (x 0)⟫_ℝ = 0 → False := fun i hi h1 h2 => par i 8 ⟪x i, nz (x 8)⟫_ℝ hi ((R i).trans (by rw [h1, h2]; simp))
  have pY : ∀ i, i ≠ 2 → ⟪x i, nz (x 8)⟫_ℝ = 0 → ⟪x i, nz (x 0)⟫_ℝ = 0 → False := fun i hi h1 h2 => par i 2 ⟪x i, nz (x 2)⟫_ℝ hi ((R i).trans (by rw [h1, h2]; simp))
  have pZ : ∀ i, i ≠ 0 → ⟪x i, nz (x 8)⟫_ℝ = 0 → ⟪x i, nz (x 2)⟫_ℝ = 0 → False := fun i hi h1 h2 => par i 0 ⟪x i, nz (x 0)⟫_ℝ hi ((R i).trans (by rw [h1, h2]; simp))
  have a1 := inner_nz_right (P 1 8 (by decide))
  have a3 := inner_nz_right (P 3 8 (by decide))
  have a7 := inner_nz_right (P 7 2 (by decide))
  have a9 := inner_nz_right (P 9 2 (by decide))
  have a5 := inner_nz_right (P 5 0 (by decide))
  have a11 := inner_nz_right (P 11 0 (by decide))
  obtain ⟨m, n, hm, hn, ⟨e1, e3⟩, ⟨e5, e11⟩, ⟨e7, e9⟩, ⟨e4, e4'⟩, ⟨e6, e6'⟩, ⟨e10, e10'⟩, e12, e12'⟩ := core (X := fun i => ⟪x i, nz (x 8)⟫_ℝ) (Y := fun i => ⟪x i, nz (x 2)⟫_ℝ)
    (Z := fun i => ⟪x i, nz (x 0)⟫_ℝ) a1 a3 a7 a9 a5 a11 (pZ 1 (by decide) a1) (pZ 3 (by decide) a3) (fun h => pY 5 (by decide) h a5) (fun h => pX 5 (by decide) h a5)
    (fun h => pZ 7 (by decide) h a7) (pX 7 (by decide) a7) (pX 9 (by decide) a9) (fun h => pX 11 (by decide) h a11)
    (F.ne (hx.1 _)) (F.ne (hx.1 _)) (F.ne (hx.1 _)) (F.ne (hx.1 _)) (fun i j hij => by rw [← F.inner]; exact P i j (by revert i j; decide))
  have nn : ∀ t : ℝ, t * t = 1 → ‖t‖ = 1 := fun t ht => by
    rcases mul_self_eq_one_iff.1 ht with rfl | rfl <;> simp
  have F' : IsFrame (nz (x 8)) (m • nz (x 2)) (n • nz (x 0)) := by
    obtain ⟨n1, n2, n3, i1, i2, i3⟩ := F
    exact ⟨n1, by rw [norm_smul, n2, nn m hm, mul_one], by rw [norm_smul, n3, nn n hn, mul_one], by rw [real_inner_smul_right, i1, mul_zero], by rw [real_inner_smul_right, i2, mul_zero],
      by rw [real_inner_smul_right, real_inner_smul_left, i3, mul_zero, mul_zero]⟩
  obtain ⟨U, hU⟩ := ofFrame F'
  refine ⟨U, ?_⟩
  have fin : ∀ i, ∀ r : ℝ, ⟪x i, nz (x 8)⟫_ℝ = r * poles i 0 → ⟪x i, nz (x 2)⟫_ℝ = r * m * poles i 1 → ⟪x i, nz (x 0)⟫_ℝ = r * n * poles i 2 → ∃ r : ℝ, x i = r • U (rv (poles i)) := by
    intro i r h1 h2 h3
    refine ⟨r, ?_⟩
    conv_lhs => rw [R i, h1, h2, h3]
    rw [hU]; module
  have ax : ∀ j, x j = ‖x j‖ • nz (x j) := fun j => by rw [nz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hx.1 j)), one_smul]
  have h13 : ∀ i : Fin 13, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by decide
  intro i
  rcases h13 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨‖x 0‖ * n, ?_⟩
    rw [hU]; conv_lhs => rw [ax 0]
    simp [poles, smul_smul, mul_assoc, hn]
  · exact fin 1 (m * ⟪x 1, nz (x 2)⟫_ℝ) (by simp [poles, a1]) (by simp [poles]; linear_combination (-⟪x 1, nz (x 2)⟫_ℝ) * hm) (by simp [poles]; linear_combination e1)
  · refine ⟨‖x 2‖ * m, ?_⟩
    rw [hU]; conv_lhs => rw [ax 2]
    simp [poles, smul_smul, mul_assoc, hm]
  · exact fin 3 (m * ⟪x 3, nz (x 2)⟫_ℝ) (by simp [poles, a3]) (by simp [poles]; linear_combination (-⟪x 3, nz (x 2)⟫_ℝ) * hm) (by simp [poles]; linear_combination e3)
  · exact fin 4 ⟪x 4, nz (x 8)⟫_ℝ (by simp [poles]) (by simp [poles]; linear_combination e4) (by simp [poles]; linear_combination e4')
  · exact fin 5 ⟪x 5, nz (x 8)⟫_ℝ (by simp [poles]) (by simp [poles]; linear_combination e5) (by simp [poles, a5])
  · exact fin 6 ⟪x 6, nz (x 8)⟫_ℝ (by simp [poles]) (by simp [poles]; linear_combination e6) (by simp [poles]; linear_combination e6')
  · exact fin 7 ⟪x 7, nz (x 8)⟫_ℝ (by simp [poles]) (by simp [poles, a7]) (by simp [poles]; linear_combination e7)
  · refine ⟨‖x 8‖, ?_⟩
    rw [hU]; conv_lhs => rw [ax 8]
    simp [poles]
  · exact fin 9 ⟪x 9, nz (x 8)⟫_ℝ (by simp [poles]) (by simp [poles, a9]) (by simp [poles]; linear_combination e9)
  · exact fin 10 ⟪x 10, nz (x 8)⟫_ℝ (by simp [poles]) (by simp [poles]; linear_combination e10) (by simp [poles]; linear_combination e10')
  · exact fin 11 ⟪x 11, nz (x 8)⟫_ℝ (by simp [poles]) (by simp [poles]; linear_combination e11) (by simp [poles, a11])
  · exact fin 12 ⟪x 12, nz (x 8)⟫_ℝ (by simp [poles]) (by simp [poles]; linear_combination e12) (by simp [poles]; linear_combination e12')

end RigidFifteen
