import ThreeTerminals.Frame

/-! # The hand exclusions of section 3

The three marked graphs on thirteen vertices and the one on fourteen (`bad13`, `bad14` of boundary.py) have no placement: no
different rays have (at least) these right angles.  The text uses that the graph is the full graph of right angles (u, v ≠ 0 in
case 2); this is not needed: only the listed right angles and "different rays" are used. -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace ThreeTerminals

theorem v3_ne0 {a b c : ℝ} (h : a ≠ 0) : v3 a b c ≠ 0 := fun e => h (v3_zero.1 e).1
theorem v3_ne1 {a b c : ℝ} (h : b ≠ 0) : v3 a b c ≠ 0 := fun e => h (v3_zero.1 e).2.1
theorem v3_ne2 {a b c : ℝ} (h : c ≠ 0) : v3 a b c ≠ 0 := fun e => h (v3_zero.1 e).2.2

/-- Solve an orthogonality of two explicit vectors. -/
macro "o3" : tactic => `(tactic| (rw [inner_v3]; ring))

/-- **Case 1.**  With 5 = (b, 0, 1) instead of (1, 0, b) the product of 10 and 12 is `b (1 + 2a² + b² + a²b²)`. -/
theorem no13a (y : Fin 13 → E) : ¬Fits g13a y := by
  intro h'
  obtain ⟨L, d0, d1, d2⟩ := h'.frame 0 1 2 rfl rfl rfl
  have h := h'.map L
  clear h'
  obtain ⟨a, ha, d3⟩ := h.plane0 (k := 3) d0 d1 d2 (by decide) (by decide) rfl
  obtain ⟨b, hb, d5⟩ := h.plane1 (k := 5) d0 d1 d2 (by decide) (by decide) rfl
  have d4 := h.step (k := 4) (m := v3 0 (-a) 1) d0 d3 (by decide) rfl rfl (v3_ne2 one_ne_zero) (by o3) (by o3)
  have d6 := h.step (k := 6) (m := v3 1 0 (-b)) d1 d5 (by decide) rfl rfl (v3_ne0 one_ne_zero) (by o3) (by o3)
  have d9 := h.step (k := 9) (m := v3 (-b) a (-1)) d3 d6 (by decide) rfl rfl (v3_ne1 ha) (by o3) (by o3)
  have d11 := h.step (k := 11) (m := v3 (-a) b (a * b)) d4 d5 (by decide) rfl rfl (v3_ne1 hb) (by o3) (by o3)
  have d10 := h.step (k := 10) (m := v3 (-1 - a ^ 2) (-(a * b)) b) d3 d9 (by decide) rfl rfl (v3_ne2 hb) (by o3) (by o3)
  have d12 := h.step (k := 12) (m := v3 (-b) (-a - a * b ^ 2) (b ^ 2)) d5 d11 (by decide) rfl rfl
    (v3_ne0 (neg_ne_zero.2 hb)) (by o3) (by o3)
  have e := h.dot d10 d12 rfl
  have : b * (1 + 2 * a ^ 2 + b ^ 2 + a ^ 2 * b ^ 2) = 0 := by linear_combination e
  exact absurd this (mul_ne_zero hb (by positivity))

/-- What cases 2 and 3 share: the rays 0 to 7 and 10. -/
theorem common {rows : List ℕ} {y : Fin 13 → E} (h : Fits rows y) (b01 : bit rows 0 1 = true) (b02 : bit rows 0 2 = true)
    (b12 : bit rows 1 2 = true) (b30 : bit rows 3 0 = true) (b40 : bit rows 4 0 = true) (b43 : bit rows 4 3 = true)
    (b61 : bit rows 6 1 = true) (b65 : bit rows 6 5 = true) (b75 : bit rows 7 5 = true) (b76 : bit rows 7 6 = true)
    (b2 : bit rows 10 2 = true) (b7 : bit rows 10 7 = true) :
    ∃ (L : E ≃ₗᵢ[ℝ] E) (a u v : ℝ), a ≠ 0 ∧ Dir (L (y 2)) (v3 0 0 1) ∧ Dir (L (y 3)) (v3 0 1 a) ∧ Dir (L (y 4)) (v3 0 (-a) 1) ∧
      Dir (L (y 5)) (v3 1 u v) ∧ Dir (L (y 7)) (v3 (-u) (1 + v ^ 2) (-(u * v))) ∧ Dir (L (y 10)) (v3 (1 + v ^ 2) u 0) := by
  obtain ⟨L, d0, d1, d2⟩ := h.frame 0 1 2 b01 b02 b12
  have h := h.map L
  obtain ⟨a, ha, d3⟩ := h.plane0 (k := 3) d0 d1 d2 (by decide) (by decide) b30
  have d4 := h.step (k := 4) (m := v3 0 (-a) 1) d0 d3 (by decide) b40 b43 (v3_ne2 one_ne_zero) (by o3) (by o3)
  -- 5 is not at a right angle to 0: otherwise 6 would be 0 (or 5 would be 1)
  have h50 : L (y 5) 0 ≠ 0 := by
    intro e
    have r : Dir (L (y 5)) (v3 0 (L (y 5) 1) (L (y 5) 2)) := ⟨1, one_ne_zero, by rw [one_smul, ← e]; exact v3_eta _⟩
    refine h.not_dir (i := 6) (j := 0) (by decide) (h.step (k := 6) d1 r (by decide) b61 b65 (v3_ne0 one_ne_zero) (by o3) (by o3)) d0
  obtain ⟨u, v, d5⟩ := Fits.general (y := fun i => L (y i)) h50
  have d6 := h.step (k := 6) (m := v3 (-v) 0 1) d1 d5 (by decide) b61 b65 (v3_ne2 one_ne_zero) (by o3) (by o3)
  have p : (1 + v ^ 2) ≠ 0 := by positivity
  have d7 := h.step (k := 7) (m := v3 (-u) (1 + v ^ 2) (-(u * v))) d5 d6 (by decide) b75 b76 (v3_ne1 p) (by o3) (by o3)
  have d10 := h.step (k := 10) (m := v3 (1 + v ^ 2) u 0) d2 d7 (by decide) b2 b7 (v3_ne0 p) (by o3) (by o3)
  exact ⟨L, a, u, v, ha, d2, d3, d4, d5, d7, d10⟩

/-- **Case 2.**  `u²v⁴ = (1 + v²)²(1 + u²)` is impossible. -/
theorem no13b (y : Fin 13 → E) : ¬Fits g13b y := by
  intro h'
  obtain ⟨L, a, u, v, ha, d2, d3, d4, d5, d7, d10⟩ := common h' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h := h'.map L
  clear h'
  have p : (1 + u ^ 2) ≠ 0 := by positivity
  -- 8 = 2 × 5; if it vanished, 5 would be 2
  have d8 := h.step (k := 8) (m := v3 (-u) 1 0) d2 d5 (by decide) rfl rfl (v3_ne1 one_ne_zero) (by o3) (by o3)
  have d9 := h.step (k := 9) (m := v3 (-v) (-(u * v)) (1 + u ^ 2)) d5 d8 (by decide) rfl rfl (v3_ne2 p) (by o3) (by o3)
  have e1 := h.dot d3 d7 rfl
  have e1 : 1 + v ^ 2 = a * u * v := by linear_combination e1
  have hv : v ≠ 0 := by rintro rfl; simp at e1
  have d11 := h.step (k := 11) (m := v3 (-(a * (1 + u ^ 2)) + u * v) (-v) (-(a * v))) d4 d9 (by decide) rfl rfl
    (v3_ne1 (neg_ne_zero.2 hv)) (by o3) (by o3)
  have e2 := h.dot d10 d11 rfl
  have e2 : u * v ^ 3 = a * (1 + v ^ 2) * (1 + u ^ 2) := by linear_combination e2
  have e3 : u ^ 2 * v ^ 4 = (1 + v ^ 2) ^ 2 * (1 + u ^ 2) := by
    linear_combination u * v * e2 - (1 + v ^ 2) * (1 + u ^ 2) * e1
  nlinarith [sq_nonneg v, sq_nonneg (u * v), sq_nonneg u, sq_nonneg (v ^ 2)]

/-- **Case 3.**  `(1 + v²)(1 + a² + (v - au)²) + u² + auv > 0`. -/
theorem no13c (y : Fin 13 → E) : ¬Fits g13c y := by
  intro h'
  obtain ⟨L, a, u, v, ha, d2, d3, d4, d5, d7, d10⟩ := common h' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h := h'.map L
  clear h'
  -- 8 is at a right angle to 3 and 5
  have n8 : v3 (v - a * u) a (-1) ≠ 0 := v3_ne1 ha
  have d8 := h.step (k := 8) d3 d5 (by decide) rfl rfl n8 (by o3) (by o3)
  have d9 := h.step (k := 9) (m := v3 (-(u + a * v)) (1 + v ^ 2 - a * u * v) (a * (1 + u ^ 2) - u * v)) d5 d8 (by decide) rfl rfl
    (by
      intro e
      obtain ⟨e1, e2, e3⟩ := v3_zero.1 e
      have : 1 + v ^ 2 + a ^ 2 * v ^ 2 = 0 := by linear_combination e2 - a * v * e1
      exact absurd this (by positivity)) (by o3) (by o3)
  have d11 := h.step (k := 11) (m := v3 (-(a * (a * (1 + u ^ 2) - u * v)) - (1 + v ^ 2 - a * u * v)) (-(u + a * v)) (-(a * (u + a * v))))
    d4 d9 (by decide) rfl rfl
    (by
      intro e
      obtain ⟨e1, e2, -⟩ := v3_zero.1 e
      have : 1 + v ^ 2 + a ^ 2 + a ^ 2 * u ^ 2 - 2 * a * u * v = 0 := by linear_combination -e1
      nlinarith [sq_nonneg (v - a * u), sq_nonneg a]) (by o3) (by o3)
  have e := h.dot d10 d11 rfl
  have : (1 + v ^ 2) * (1 + a ^ 2 + (v - a * u) ^ 2) + u ^ 2 + a * u * v = 0 := by linear_combination -e
  nlinarith [sq_nonneg (u + a * v / 2), sq_nonneg (a * v), mul_nonneg (sq_nonneg v) (sq_nonneg (v - a * u)), sq_nonneg (v - a * u),
    sq_nonneg v, sq_nonneg a]

/-- **The graph on fourteen vertices.**  `b²c(1 + a²) + ab + c = 0` with `c = ab ≠ 0`. -/
theorem no14 (y : Fin 14 → E) : ¬Fits g14 y := by
  intro h'
  obtain ⟨L, d0, d1, d2⟩ := h'.frame 0 1 2 rfl rfl rfl
  have h := h'.map L
  clear h'
  obtain ⟨a, ha, d3⟩ := h.plane0 (k := 3) d0 d1 d2 (by decide) (by decide) rfl
  obtain ⟨b, hb, d5⟩ := h.plane1 (k := 5) d0 d1 d2 (by decide) (by decide) rfl
  obtain ⟨c, hc, d7⟩ := h.plane2 (k := 7) d0 d1 d2 (by decide) (by decide) rfl
  have d6 := h.step (k := 6) (m := v3 1 0 (-b)) d1 d5 (by decide) rfl rfl (v3_ne0 one_ne_zero) (by o3) (by o3)
  have d8 := h.step (k := 8) (m := v3 (-c) 1 0) d2 d7 (by decide) rfl rfl (v3_ne1 one_ne_zero) (by o3) (by o3)
  have d9 := h.step (k := 9) (m := v3 1 (a * b) (-b)) d3 d5 (by decide) rfl rfl (v3_ne0 one_ne_zero) (by o3) (by o3)
  have e := h.dot d8 d9 rfl
  have e : c = a * b := by linear_combination -e
  have d10 := h.step (k := 10) (m := v3 (-b - a ^ 2 * b) a (-1)) d3 d9 (by decide) rfl rfl (v3_ne1 ha) (by o3) (by o3)
  have d13 := h.step (k := 13) (m := v3 (-(b * c)) b (-c)) d6 d7 (by decide) rfl rfl (v3_ne1 hb) (by o3) (by o3)
  have e' := h.dot d10 d13 rfl
  have : c * (b ^ 2 * (1 + a ^ 2) + 2) = 0 := by linear_combination e' + e
  exact absurd this (mul_ne_zero hc (by positivity))

end ThreeTerminals
