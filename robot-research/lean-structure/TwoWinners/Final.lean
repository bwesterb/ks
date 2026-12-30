import TwoWinners.Corner

/-! # The two inequalities between polynomials that remain -/

namespace TwoWinners

/-- `4 p₀ x² - (8.3 - 21 x²) x⁴`, times 340: an upper bound for the terms with only one of the two angles. -/
def fH {R : Type} [Add R] [Mul R] (k : ℤ → ℤ → R) (x : R) : R :=
  k (-19040) 13600 * (x * x) + (k (-2822) 0 + k 7140 0 * (x * x)) * (x * x * (x * x))

def fF {R : Type} [Add R] [Mul R] (k : ℤ → ℤ → R) (x y : R) : R :=
  (x + y) * (x + y) * (fP k x (k (-1) 0 * y) + fP k y (k (-1) 0 * x)) +
    (x + k (-1) 0 * y) * (x + k (-1) 0 * y) * (fP k x y + fP k (k (-1) 0 * y) (k (-1) 0 * x)) +
      k (-1) 0 * fH k x + k (-1) 0 * fH k y

theorem v_fF (s t : Ex) (x y : ℝ) : (fF Ex.c s t).val x y = fF kR (s.val x y) (t.val x y) := by
  simp only [fF, fH, fP, v_add, v_mul, v_c]

/-- `90` times: `(4 p₀ - (8.3 - 21 X) X)(1 + X)⁴ - 4 c (1 + c) u (1 - X)² + 4 c u (1 - X/3)² (1 + X)⁴`. -/
def fG {R : Type} [Add R] [Mul R] (k : ℤ → ℤ → R) (z : R) : R :=
  let w := (k 1 0 + z) * (k 1 0 + z)
  (k (-5040) 3600 + (k (-747) 0 + k 1890 0 * z) * z) * (w * w) +
    k 6480 (-4680) * ((k 1 0 + k (-1) 0 * z) * (k 1 0 + k (-1) 0 * z)) +
      k (-160) 120 * ((k 3 0 + k (-1) 0 * z) * (k 3 0 + k (-1) 0 * z) * (w * w))

theorem v_fG (s : Ex) (x y : ℝ) : (fG Ex.c s).val x y = fG kR (s.val x y) := by
  simp only [fG, v_add, v_mul, v_c]

def xF : Ex := Ex.c (-1) 1 * Ex.x
def yF : Ex := Ex.c (-1) 1 * (Ex.x * Ex.y)
def zG : Ex := Ex.c 3 (-2) * Ex.x

/-- One polynomial, with a power of `X` divided out. -/
def one (n : ℕ) (e : Ex) : List Pol := [(divX n e.pol).getD [[(-1, 0)]]]

theorem one_sound {n : ℕ} {e : Ex} {T : Tree} (hd : (divX n e.pol).isSome = true)
    (h : check (fun l => l == [0]) T (one n e) = true) {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y)
    (y1 : y ≤ 1) : 0 ≤ e.val x y := by
  obtain ⟨l, hl, hp⟩ := check_sound _ T _ h x y x0 x1 y0 y1
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hd
  have hl : l = [0] := by simpa using hl
  have := hp 0 (by simp [hl])
  have e0 : (one n e).getD 0 [] = q := by simp only [one, List.getD_cons_zero, hq, Option.getD_some]
  rw [e0] at this
  rw [← Ex.val_pol, ev_divX x y n _ _ hq]; positivity

theorem runF : check (fun l => l == [0]) (.sy (.leaf [0]) (.leaf [0])) (one 4 (fF Ex.c xF yF)) = true := by
  decide +kernel
theorem divF : (divX 4 (fF Ex.c xF yF).pol).isSome = true := by decide +kernel
theorem runG : check (fun l => l == [0]) (.sx (.sx (.leaf [0]) (.leaf [0])) (.leaf [0])) (one 1 (fG Ex.c zG)) = true := by
  decide +kernel
theorem divG : (divX 1 (fG Ex.c zG).pol).isSome = true := by decide +kernel

/-- The bound for the terms with one angle. -/
noncomputable def hh (x : ℝ) : ℝ := 4 * (10 * √2 - 14) * x ^ 2 - (8.3 - 21 * x ^ 2) * x ^ 4

/-- **The four losses together** are at least the two terms. -/
theorem four_losses {x y : ℝ} (y0 : 0 ≤ y) (h : y ≤ x) (h3 : x ≤ √2 - 1) :
    hh x + hh y ≤ (x + y) ^ 2 * (pc x (-y) + pc y (-x)) + (x - y) ^ 2 * (pc x y + pc (-y) (-x)) := by
  have x0 := y0.trans h
  have u0 : 0 < √2 - 1 := by linarith [q_gt]
  have key : 0 ≤ fF kR x y := by
    obtain ⟨w, w0, w1, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ y = x * w := by
      rcases x0.eq_or_lt with e | e
      · exact ⟨0, le_rfl, zero_le_one, by rw [← e] at h ⊢; linarith⟩
      · exact ⟨y / x, by positivity, (div_le_one e).2 h, by field_simp⟩
    have := one_sound divF runF (x := x / (√2 - 1)) (y := w) (by positivity) ((div_le_one u0).2 h3) w0 w1
    rw [v_fF] at this
    have e1 : xF.val (x / (√2 - 1)) w = x := by
      change ((-1 : ℤ) + (1 : ℤ) * √2) * (x / (√2 - 1)) = x
      push_cast; field_simp; ring
    have e2 : yF.val (x / (√2 - 1)) w = y := by
      change ((-1 : ℤ) + (1 : ℤ) * √2) * (x / (√2 - 1) * w) = y
      rw [hw]; push_cast; field_simp; ring
    rwa [e1, e2] at this
  have k1 : kR (-1) 0 = -1 := by simp [kR]
  have eH : ∀ x : ℝ, fH kR x = 340 * hh x := by
    intro x; simp only [fH, kR, hh]; push_cast; ring
  simp only [fF, k1, eH] at key
  unfold pc
  have e : (x + -1 * y) = x - y := by ring
  rw [e, show (-1 : ℝ) * y = -y by ring, show (-1 : ℝ) * x = -x by ring] at key
  linarith

theorem one_angle {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ (√2 - 1) ^ 2) :
    4 * (13 * √2 - 18) * (1 - X) ^ 2 / (1 + X) ^ 4 - 4 * (3 * √2 - 4) * (1 - X / 3) ^ 2 ≤
      4 * (10 * √2 - 14) - (8.3 - 21 * X) * X := by
  have u0 : 0 < √2 - 1 := by linarith [q_gt]
  have e0 : (√2 - 1) ^ 2 = 3 - 2 * √2 := by linear_combination q2
  have v0 : 0 < 3 - 2 * √2 := by rw [← e0]; positivity
  rw [e0] at h1
  have := one_sound divG runG (x := X / (3 - 2 * √2)) (y := 0) (by positivity) ((div_le_one v0).2 h1) le_rfl zero_le_one
  rw [v_fG] at this
  have e1 : zG.val (X / (3 - 2 * √2)) 0 = X := by
    change ((3 : ℤ) + (-2 : ℤ) * √2) * (X / (3 - 2 * √2)) = X
    push_cast; field_simp; ring
  rw [e1] at this
  simp only [fG, kR] at this
  push_cast at this
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

end TwoWinners
