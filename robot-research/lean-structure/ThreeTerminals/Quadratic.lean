import ThreeTerminals.Integer

/-! # Seventeen rays with six bases, over a quadratic field

Numbers `a + b t` with whole `a, b`, where `19 t² = 99 t + 1`; `t` is irrational because 9877 lies between 99² and 100². -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace ThreeTerminals

theorem tt_eq : 19 * tt ^ 2 = 99 * tt + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 9877 by norm_num)
  rw [tt]; linear_combination (19 / 1444) * h

theorem tt_pos : 0 < tt := by rw [tt]; positivity

/-- The equation has one positive root. -/
theorem tt_unique {t : ℝ} (h0 : 0 < t) (h : 19 * t ^ 2 - 99 * t - 1 = 0) : t = tt := by
  have h1 := tt_eq
  have h2 := tt_pos
  have : (t - tt) * (19 * t * tt + 1) = 0 := by linear_combination tt * h - t * h1
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · have := mul_pos h0 h2; nlinarith

theorem sqrt_irr : Irrational (√9877) := by
  have : Irrational (√((9877 : ℕ) : ℝ)) := by
    rw [irrational_sqrt_natCast_iff]
    rintro ⟨a, ha⟩
    rcases le_or_gt a 99 with h | h
    · have := Nat.mul_le_mul h h; omega
    · have := Nat.mul_le_mul h h; omega
  simpa using this

theorem tt_irr : Irrational tt := by
  rintro ⟨q, hq⟩
  apply sqrt_irr
  exact ⟨38 * q - 99, by push_cast; rw [hq, tt]; ring⟩

/-- `a + b t` is 0 only for `a = b = 0`. -/
theorem affine_zero {a b : ℤ} : (a : ℝ) + b * tt = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hb : b = 0 := by
      by_contra hn
      have hn' : (b : ℝ) ≠ 0 := by exact_mod_cast hn
      apply tt_irr
      refine ⟨(-a : ℚ) / b, ?_⟩
      push_cast
      field_simp
      linarith
    subst hb
    exact ⟨by simpa using h, rfl⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- 19 times the inner product of vectors with coordinates `a + b t`, as such a number. -/
def dotT (u v : Fin 3 → ℤ × ℤ) : ℤ × ℤ :=
  let m (p q : ℤ × ℤ) : ℤ × ℤ := (19 * p.1 * q.1 + p.2 * q.2, 19 * (p.1 * q.2 + p.2 * q.1) + 99 * p.2 * q.2)
  ((m (u 0) (v 0)).1 + (m (u 1) (v 1)).1 + (m (u 2) (v 2)).1, (m (u 0) (v 0)).2 + (m (u 1) (v 1)).2 + (m (u 2) (v 2)).2)

noncomputable def ofT (v : Fin 3 → ℤ × ℤ) : E := !₂[((v 0).1 : ℝ) + (v 0).2 * tt, ((v 1).1 : ℝ) + (v 1).2 * tt, ((v 2).1 : ℝ) + (v 2).2 * tt]

theorem inner_ofT (u v : Fin 3 → ℤ × ℤ) : 19 * ⟪ofT u, ofT v⟫_ℝ = (dotT u v).1 + (dotT u v).2 * tt := by
  have h := tt_eq
  rw [inner_coord]
  simp only [ofT, dotT, PiLp.toLp_apply, Matrix.cons_val]
  push_cast
  linear_combination ((u 0).2 * (v 0).2 + (u 1).2 * (v 1).2 + (u 2).2 * (v 2).2 : ℝ) * h

/-- The coordinates; the last ray is multiplied by 19. -/
def cT : Fin 17 → Fin 3 → ℤ × ℤ :=
  ![![(1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 0), (1, 0)], ![(0, 0), (1, 0), (1, 0)],
    ![(0, 0), (-1, 0), (1, 0)], ![(1, 0), (0, 0), (1, 0)], ![(1, 0), (1, 0), (-1, 0)], ![(-1, 0), (2, 0), (1, 0)],
    ![(1, 0), (0, 0), (-3, 0)], ![(3, 0), (1, 0), (1, 0)], ![(3, 0), (-10, 0), (1, 0)], ![(-1, 0), (-3, 0), (0, 0)],
    ![(-3, 0), (1, 0), (-1, 0)], ![(3, 0), (-1, 0), (-10, 0)], ![(0, 0), (1, 0), (0, 1)], ![(-1, -10), (0, -3), (3, 0)],
    ![(60, 297), (-10, -1009), (19, 190)]]

theorem x17_eq (i : Fin 17) : ∃ k : ℝ, k ≠ 0 ∧ ofT (cT i) = k • x17 i := by
  have h := tt_eq
  by_cases hi : i = 16
  · subst hi
    refine ⟨19, by norm_num, ?_⟩
    change !₂[_, _, _] = (19 : ℝ) • !₂[_, _, _]
    ext a; fin_cases a <;> simp [cT] <;> linarith
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    fin_cases i <;> first
      | exact absurd rfl hi
      | (change !₂[_, _, _] = !₂[_, _, _]; ext a; fin_cases a <;> simp [cT, c000] <;> ring)

def r17 : List ℕ := [16414, 293, 2051, 4177, 521, 194, 168, 608, 5634, 1424, 33536, 12292, 10504, 71680, 98305, 82944, 57344]

theorem t17 : IsTable r17 x17 := fun i j => by
  obtain ⟨k, hk, e⟩ := x17_eq i
  obtain ⟨l, hl, e'⟩ := x17_eq j
  have h : ∀ i j : Fin 17, decide (dotT (cT i) (cT j) = (0, 0)) = bit r17 i j := by decide +kernel
  have h1 : ⟪ofT (cT i), ofT (cT j)⟫_ℝ = 0 ↔ ⟪x17 i, x17 j⟫_ℝ = 0 := by
    rw [e, e', real_inner_smul_left, real_inner_smul_right]; simp [hk, hl]
  rw [← h i j, decide_eq_true_iff, ← h1, Prod.ext_iff, ← affine_zero, ← inner_ofT]
  simp

/-- **Not-all-equal on seventeen rays with six bases.**  The only new right angles outside the new base are 0-14, 10-15, 13-16. -/
theorem ex17 : IsRays x17 ∧ typ x17 ![0, 10, 13] = {s | s ≠ s000 ∧ s ≠ s111} ∧
    HasPicture x17 [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)]
      [(1, 5), (1, 8), (2, 11), (3, 6), (3, 12), (4, 9), (7, 9), (8, 12), (0, 14), (10, 15), (13, 16)] := by
  have hr : IsRays x17 := t17.rays (by decide +kernel)
  refine ⟨hr, ?_, hasPicture_of t17 (by decide +kernel)⟩
  rw [typ_of t17 hr _ [1, 2, 3, 4, 5, 6] (by decide +kernel) (enum r17 17) (by decide +kernel)]
  ext s; revert s; decide

end ThreeTerminals
