import SevenAndThree.Shapes

/-!
# 056bp23, section 3: the table of contacts determines the seven bases

`config_of`: from the 42 right angles of the table alone all 21 rays have the exact coordinates over the cubic field (each new ray is the common perpendicular of two known ones; two further
right angles give `y (x + 1) = 1` and `x^2 = y + 1`).  Nothing is assumed.
-/

open scoped InnerProductSpace
open TriangleRules ThirtyContacts

namespace SevenAndThree

variable {V : Type} {p : V → E} {old : Fin 21 → V}

theorem at_congr {X Y Z v : E} {a b c a' b' c' : ℝ} (h : At X Y Z v a b c) (e1 : a = a') (e2 : b = b') (e3 : c = c') : At X Y Z v a' b' c' := by subst e1 e2 e3; exact h

theorem neg_ne' {s : ℝ} (h : 0 < -s) : s ≠ 0 := (neg_pos.1 h).ne

/-- **Rigidity**: real rays with the right angles of the table have the coordinates of 056bp23. -/
theorem config_of (n0 : ∀ v, p v ≠ 0) (ln : ∀ v w, v ≠ w → ∀ r : ℝ, p w ≠ r • p v) (inj : Function.Injective old) (e : ∀ i j : Fin 21, edge i j = true → ⟪p (old i), p (old j)⟫_ℝ = 0) :
    ∃ X Y Z t C, Config p old X Y Z t C := by
  have li : ∀ i j, i ≠ j → LinearIndependent ℝ ![p (old i), p (old j)] := fun i j k => indep n0 ln (inj.ne k)
  have sq := noSquare n0 ln
  have ad : ∀ {v w}, ⟪p v, p w⟫_ℝ = 0 → (orthGraph p).Adj v w := fun {v w} z => ⟨fun k => n0 w (inner_self_eq_zero.1 (k ▸ z)), z⟩
  have no : ∀ i a b c : Fin 21, ⟪p (old i), p (old a)⟫_ℝ = 0 → edge i b = true → edge c a = true → edge c b = true → a ≠ b → i ≠ c → False := fun i a b c h1 h2 h3 h4 ab ic =>
    ic (inj (sq (old a) (old b) (old i) (old c) (inj.ne ab) (ad h1).symm (ad (e i b h2)).symm (ad (e c a h3)).symm (ad (e c b h4)).symm))
  obtain ⟨X, Y, Z, x, y, C, A, h12, h13, h14, h15, h16, h17⟩ := normal_form (v0 := p (old 13)) (v1 := p (old 12)) (v2 := p (old 14)) (v8 := p (old 15)) (v9 := p (old 16)) (v10 := p (old 17))
    (n0 _) (n0 _) (n0 _) (e 12 13 (by decide)) (e 12 14 (by decide)) (e 13 14 (by decide)) (e 15 16 (by decide)) (e 15 17 (by decide)) (e 16 17 (by decide)) (e 12 15 (by decide))
    (fun z => no 15 13 12 14 z (by decide) (by decide) (by decide) (by decide) (by decide)) (fun z => no 15 14 12 13 z (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun z => no 12 16 15 17 (by rw [real_inner_comm]; exact z) (by decide) (by decide) (by decide) (by decide) (by decide)) (fun z => no 16 13 15 12 z (by decide) (by decide) (by decide) (by decide) (by decide)) (fun z => no 12 17 15 16 (by rw [real_inner_comm]; exact z) (by decide) (by decide) (by decide) (by decide) (by decide))
  have xp := A.xpos; have yp := A.ypos
  have h1 : At X Y Z (p (old 1)) 0 (-1) x := A.step _ _ _ h12 h15 (n0 _) (li 12 15 (by decide)) (e 1 12 (by decide)) (e 1 15 (by decide)) (Or.inr (Or.inr ((by positivity : (0:ℝ) < x).ne'))) (by ring) (by ring)
  have h4 : At X Y Z (p (old 4)) (-1) 0 (-(y*(x+1))) := A.step _ _ _ h13 h16 (n0 _) (li 13 16 (by decide)) (e 4 13 (by decide)) (e 4 16 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have h10 : At X Y Z (p (old 10)) (-1) (x*y+x+y) x := A.step _ _ _ h16 h4 (n0 _) (li 16 4 (by decide)) (e 10 16 (by decide)) (e 10 4 (by decide)) (Or.inr (Or.inr ((by positivity : (0:ℝ) < x).ne'))) (by ring) (by ring)
  have h11 : At X Y Z (p (old 11)) (-(x*y+x+y)) (-(y*(x+1))) 0 := A.step _ _ _ h14 h10 (n0 _) (li 14 10 (by decide)) (e 11 14 (by decide)) (e 11 10 (by decide)) (Or.inl (neg_ne' (by rw [neg_neg]; positivity))) (by ring) (by ring)
  have h7 : At X Y Z (p (old 7)) 1 (-(x*y+x+y)) 0 := A.step _ _ _ h14 h11 (n0 _) (li 14 11 (by decide)) (e 7 14 (by decide)) (e 7 11 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have h9 : At X Y Z (p (old 9)) 1 (-(x*y+x+y)) ((x*y+x+y)*(x*y+x+y)+(y*(x+1))) := A.step _ _ _ h10 h11 (n0 _) (li 10 11 (by decide)) (e 9 10 (by decide)) (e 9 11 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have h0 : At X Y Z (p (old 0)) (-((x+1)*(y+1))) x x := A.step _ _ _ h1 h9 (n0 _) (li 1 9 (by decide)) (e 0 1 (by decide)) (e 0 9 (by decide)) (Or.inr (Or.inl ((by positivity : (0:ℝ) < x).ne'))) (by ring) (by ring)
  have h8 : At X Y Z (p (old 8)) (x*y+x+y) (y*(x+1)) (-(x*(y*(x+1)))) := A.step _ _ _ h15 h7 (n0 _) (li 15 7 (by decide)) (e 8 15 (by decide)) (e 8 7 (by decide)) (Or.inl ((by positivity : (0:ℝ) < (x*y+x+y)).ne')) (by ring) (by ring)
  have h20 : At X Y Z (p (old 20)) (y*(x+1)) (x^2+(y*(x+1))*(x+1)) (x^2) := A.step _ _ _ h17 h9 (n0 _) (li 17 9 (by decide)) (e 20 17 (by decide)) (e 20 9 (by decide)) (Or.inl ((by positivity : (0:ℝ) < (y*(x+1))).ne')) (by ring) (by ring)
  have h2 : At X Y Z (p (old 2)) (-1) (-((y*(x+1))*(y+1))) (-((y*(x+1))*(y+1))) := A.step _ _ _ h1 h0 (n0 _) (li 1 0 (by decide)) (e 2 1 (by decide)) (e 2 0 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have h3 : At X Y Z (p (old 3)) x ((x*y+x+y)*((y*(x+1))+1)) (-(x^2)) := A.step _ _ _ h4 h0 (n0 _) (li 4 0 (by decide)) (e 3 4 (by decide)) (e 3 0 (by decide)) (Or.inl ((by positivity : (0:ℝ) < x).ne')) (by ring) (by ring)
  have h6 : At X Y Z (p (old 6)) (x*(x*y+x+y)) (x*(y*(x+1))) ((y*(x+1))*(x+1)*(y+1)*(x*y+x+y)) := A.step _ _ _ h7 h3 (n0 _) (li 7 3 (by decide)) (e 6 7 (by decide)) (e 6 3 (by decide)) (Or.inl ((by positivity : (0:ℝ) < (x*(x*y+x+y))).ne')) (by ring) (by ring)
  have h18 : At X Y Z (p (old 18)) (-(y+1)) 0 x := A.step _ _ _ h13 h2 (n0 _) (li 13 2 (by decide)) (e 18 13 (by decide)) (e 18 2 (by decide)) (Or.inr (Or.inr ((by positivity : (0:ℝ) < x).ne'))) (by ring) (by ring)
  have h19 : At X Y Z (p (old 19)) 1 ((x+1)*y^2-x) ((y*(x+1))*(y+1)) := A.step _ _ _ h8 h18 (n0 _) (li 8 18 (by decide)) (e 19 8 (by decide)) (e 19 18 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have h5 : At X Y Z (p (old 5)) ((y*(x+1))+1) (-x) (-(x*((y*(x+1))+1))) := A.step _ _ _ h4 h3 (n0 _) (li 4 3 (by decide)) (e 5 4 (by decide)) (e 5 3 (by decide)) (Or.inl ((by positivity : (0:ℝ) < ((y*(x+1))+1)).ne')) (by ring) (by ring)
  -- the two further right angles
  have z1 := A.zero h18 h20 (e 18 20 (by decide))
  have z2 := A.zero h6 h8 (e 6 8 (by decide))
  have P : (y * (x + 1)) ^ 2 * (y + 1) - x ^ 2 = 0 := by
    have : x * ((y * (x + 1)) ^ 2 * (y + 1) - x ^ 2) = 0 := by linear_combination -z1
    exact (mul_eq_zero.1 this).resolve_left xp.ne'
  have T : y * (x + 1) = 1 := by
    have : (x * (y * (x + 1)) * x ^ 2) * (1 - y * (x + 1)) = 0 := by linear_combination -z2 - x * (y * (x + 1)) * (x + 1) * P
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linear_combination -this
  obtain rfl : y = x ^ 2 - 1 := by rw [T] at P; linear_combination P
  have root : x ^ 3 + x ^ 2 - x - 2 = 0 := by linear_combination T
  refine ⟨X, Y, Z, x, C, ⟨A, root⟩, n0, ln, fun i => ?_⟩
  fin_cases i
  · exact at_congr h0 (by change _ = ev x ((-2, -1, 0) : Triple); simp only [ev]; push_cast; linear_combination ((-1) * x ^ 0) * root)
      (by change _ = ev x ((0, 1, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, 1, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h1 (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((-1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, 1, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h2 (by change _ = ev x ((-1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, 0, -1) : Triple); simp only [ev]; push_cast; linear_combination ((-1) * x ^ 2) * root)
      (by change _ = ev x ((0, 0, -1) : Triple); simp only [ev]; push_cast; linear_combination ((-1) * x ^ 2) * root)
  · exact at_congr h3 (by change _ = ev x ((0, 1, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((2, 2, 0) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 3 + (1) * x ^ 2 + (1) * x ^ 0) * root)
      (by change _ = ev x ((0, 0, -1) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h4 (by change _ = ev x ((-1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((-1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination ((-1) * x ^ 0) * root)
  · exact at_congr h5 (by change _ = ev x ((2, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 0) * root)
      (by change _ = ev x ((0, -1, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, -2, 0) : Triple); simp only [ev]; push_cast; linear_combination ((-1) * x ^ 1) * root)
  · exact at_congr h6 (by change _ = ev x ((0, 1, 1) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 1) * root)
      (by change _ = ev x ((0, 1, 0) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 1) * root)
      (by change _ = ev x ((2, 3, 1) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 6 + (2) * x ^ 5 + (1) * x ^ 4 + (1) * x ^ 1 + (1) * x ^ 0) * root)
  · exact at_congr h7 (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((-1, -1, 0) : Triple); simp only [ev]; push_cast; linear_combination ((-1) * x ^ 0) * root)
      (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h8 (by change _ = ev x ((1, 1, 0) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 0) * root)
      (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 0) * root)
      (by change _ = ev x ((0, -1, 0) : Triple); simp only [ev]; push_cast; linear_combination ((-1) * x ^ 1) * root)
  · exact at_congr h9 (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((-1, -1, 0) : Triple); simp only [ev]; push_cast; linear_combination ((-1) * x ^ 0) * root)
      (by change _ = ev x ((2, 2, 1) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 3 + (1) * x ^ 2 + (1) * x ^ 1 + (1) * x ^ 0) * root)
  · exact at_congr h10 (by change _ = ev x ((-1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((1, 1, 0) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 0) * root)
      (by change _ = ev x ((0, 1, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h11 (by change _ = ev x ((-1, -1, 0) : Triple); simp only [ev]; push_cast; linear_combination ((-1) * x ^ 0) * root)
      (by change _ = ev x ((-1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination ((-1) * x ^ 0) * root)
      (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h12 (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h13 (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h14 (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h15 (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h16 (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, -1, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h17 (by change _ = ev x ((-1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((-1, 0, 1) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((-2, 0, 1) : Triple); simp only [ev]; push_cast; linear_combination ((-1) * x ^ 0) * root)
  · exact at_congr h18 (by change _ = ev x ((0, 0, -1) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((0, 1, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
  · exact at_congr h19 (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)
      (by change _ = ev x ((-1, -1, 1) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 2 + (-1) * x ^ 0) * root)
      (by change _ = ev x ((0, 0, 1) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 2) * root)
  · exact at_congr h20 (by change _ = ev x ((1, 0, 0) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 0) * root)
      (by change _ = ev x ((1, 1, 1) : Triple); simp only [ev]; push_cast; linear_combination ((1) * x ^ 1 + (1) * x ^ 0) * root)
      (by change _ = ev x ((0, 0, 1) : Triple); simp only [ev]; push_cast; linear_combination (0) * root)

end SevenAndThree
