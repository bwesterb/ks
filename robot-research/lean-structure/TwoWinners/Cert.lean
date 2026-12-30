import TwoWinners.Forms

/-! # The certificate: the loss is at least the cubic -/

namespace TwoWinners

/-- A list of polynomials that decides a leaf: `[4]`: the cubic is not positive; `[0, 2]`: the first corner is in
the region and gives enough; `[1, 3]`: the second; `[0, 1]`: both give enough. -/
def okLeaf (l : List ℕ) : Bool := l == [4] || l == [0, 2] || l == [1, 3] || l == [0, 1]

/-- The five polynomials, with `X²` divided out of the first. -/
def five (s t : Ex) : List Pol :=
  [((divX 2 (fN1 Ex.c s t).pol).getD [[(-1, 0)]]), (fN2 Ex.c s t).pol, (fA Ex.c s t).pol,
    (Ex.c (-1) 0 * fA Ex.c s t).pol, (Ex.c (-1) 0 * fP Ex.c s t).pol]

/-- `s = u X`, `t = u X (2 Y - 1)`. -/
def sA : Ex := Ex.c (-1) 1 * Ex.x
def tA : Ex := Ex.c (-1) 1 * (Ex.x * (Ex.c 2 0 * Ex.y + Ex.c (-1) 0))
/-- `s = u X (2 Y - 1)`, `t = - u X`. -/
def sB : Ex := tA
def tB : Ex := Ex.c 1 (-1) * Ex.x

def treeA : Tree :=
  .sy (.sx (.leaf [0, 2]) (.leaf [0, 1])) (.leaf [0, 1])

def treeB : Tree :=
  .sy (.leaf [0, 2]) (.leaf [0, 2])

theorem runA : check okLeaf treeA (five sA tA) = true := by decide +kernel
theorem runB : check okLeaf treeB (five sB tB) = true := by decide +kernel
theorem divA : (divX 2 (fN1 Ex.c sA tA).pol).isSome = true := by decide +kernel
theorem divB : (divX 2 (fN1 Ex.c sB tB).pol).isSome = true := by decide +kernel

theorem core {s t : Ex} {T : Tree} (h : check okLeaf T (five s t) = true)
    (hd : (divX 2 (fN1 Ex.c s t).pol).isSome = true) {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    fP kR (s.val x y) (t.val x y) ≤ 0 ∨
      0 ≤ fA kR (s.val x y) (t.val x y) ∧ 0 ≤ fN1 kR (s.val x y) (t.val x y) ∨
      fA kR (s.val x y) (t.val x y) ≤ 0 ∧ 0 ≤ fN2 kR (s.val x y) (t.val x y) := by
  obtain ⟨l, hl, hp⟩ := check_sound okLeaf T _ h x y x0 x1 y0 y1
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hd
  have a0 : 0 ≤ ev2 x y ((five s t).getD 0 []) → 0 ≤ fN1 kR (s.val x y) (t.val x y) := by
    intro h
    have e : (five s t).getD 0 [] = q := by
      simp only [five, List.getD_cons_zero, hq, Option.getD_some]
    rw [e] at h
    have := ev_divX x y 2 _ _ hq
    rw [Ex.val_pol, v_fN1] at this
    rw [this]; positivity
  have a1 : ev2 x y ((five s t).getD 1 []) = fN2 kR (s.val x y) (t.val x y) := by
    rw [show (five s t).getD 1 [] = (fN2 Ex.c s t).pol by simp only [five, List.getD_cons_succ, List.getD_cons_zero],
      Ex.val_pol, v_fN2]
  have a2 : ev2 x y ((five s t).getD 2 []) = fA kR (s.val x y) (t.val x y) := by
    rw [show (five s t).getD 2 [] = (fA Ex.c s t).pol by simp only [five, List.getD_cons_succ, List.getD_cons_zero],
      Ex.val_pol, v_fA]
  have a3 : ev2 x y ((five s t).getD 3 []) = kR (-1) 0 * fA kR (s.val x y) (t.val x y) := by
    rw [show (five s t).getD 3 [] = (Ex.c (-1) 0 * fA Ex.c s t).pol by
      simp only [five, List.getD_cons_succ, List.getD_cons_zero], Ex.val_pol, v_mul, v_c, v_fA]
  have a4 : ev2 x y ((five s t).getD 4 []) = kR (-1) 0 * fP kR (s.val x y) (t.val x y) := by
    rw [show (five s t).getD 4 [] = (Ex.c (-1) 0 * fP Ex.c s t).pol by
      simp only [five, List.getD_cons_succ, List.getD_cons_zero], Ex.val_pol, v_mul, v_c, v_fP]
  have k1 : kR (-1) 0 = -1 := by simp [kR]
  rw [k1] at a3 a4
  simp only [okLeaf, Bool.or_eq_true, beq_iff_eq] at hl
  rcases hl with ((rfl | rfl) | rfl) | rfl
  · left; have := hp 4 (by simp); rw [a4] at this; linarith
  · right; left; have := hp 2 (by simp); rw [a2] at this; exact ⟨this, a0 (hp 0 (by simp))⟩
  · right; right; have := hp 3 (by simp); rw [a3] at this
    have h1 := hp 1 (by simp); rw [a1] at h1; exact ⟨by linarith, h1⟩
  · right
    have h1 := hp 1 (by simp); rw [a1] at h1
    rcases le_total 0 (fA kR (s.val x y) (t.val x y)) with h | h
    · exact Or.inl ⟨h, a0 (hp 0 (by simp))⟩
    · exact Or.inr ⟨h, h1⟩

/-- **The certificate.**  For `-u ≤ t ≤ s ≤ u` the cubic is not positive, or a corner gives enough. -/
theorem certificate {s t : ℝ} (h1 : -(√2 - 1) ≤ t) (h2 : t ≤ s) (h3 : s ≤ √2 - 1) :
    fP kR s t ≤ 0 ∨ 0 ≤ fA kR s t ∧ 0 ≤ fN1 kR s t ∨ fA kR s t ≤ 0 ∧ 0 ≤ fN2 kR s t := by
  have u0 : 0 < √2 - 1 := by
    have : (1:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  set u := √2 - 1 with hu
  -- `m` is the larger of `|s|`, `|t|`
  have point : ∀ z m : ℝ, 0 ≤ m → |z| ≤ m → ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ z = m * (2 * y - 1) := by
    intro z m m0 hz
    have := abs_le.1 hz
    rcases eq_or_lt_of_le m0 with h | h
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      rw [← h] at this ⊢; linarith [this.1, this.2]
    · refine ⟨(z / m + 1) / 2, ?_, ?_, ?_⟩
      · have : -1 ≤ z / m := by rw [le_div_iff₀ h]; linarith [this.1]
        linarith
      · have : z / m ≤ 1 := by rw [div_le_one h]; exact this.2
        linarith
      · field_simp; ring
  by_cases h : |t| ≤ s
  · obtain ⟨y, y0, y1, hy⟩ := point t s ((abs_nonneg _).trans h) h
    have := core runA divA (x := s / u) (y := y) (div_nonneg ((abs_nonneg _).trans h) u0.le)
      ((div_le_one u0).2 h3) y0 y1
    have e1 : sA.val (s / u) y = s := by
      change ((-1 : ℤ) + (1 : ℤ) * √2) * (s / u) = s
      rw [show (((-1 : ℤ) : ℝ) + (1 : ℤ) * √2) = u by rw [hu]; push_cast; ring]; field_simp
    have e2 : tA.val (s / u) y = t := by
      change ((-1 : ℤ) + (1 : ℤ) * √2) * ((s / u) * (((2 : ℤ) + (0 : ℤ) * √2) * y + ((-1 : ℤ) + (0 : ℤ) * √2))) = t
      rw [show (((-1 : ℤ) : ℝ) + (1 : ℤ) * √2) = u by rw [hu]; push_cast; ring, hy]; push_cast; field_simp; ring
    rwa [e1, e2] at this
  · have ht : |s| ≤ -t := by
      rcases abs_cases t with ⟨h', h''⟩ | ⟨h', h''⟩
      · rw [h'] at h; exact absurd h2 h
      · rw [h'] at h; rw [abs_le]; constructor <;> linarith
    have t0 := (abs_nonneg _).trans ht
    obtain ⟨y, y0, y1, hy⟩ := point s (-t) t0 ht
    have := core runB divB (x := -t / u) (y := y) (div_nonneg t0 u0.le) ((div_le_one u0).2 (by linarith)) y0 y1
    have e1 : tB.val (-t / u) y = t := by
      change ((1 : ℤ) + (-1 : ℤ) * √2) * (-t / u) = t
      rw [show (((1 : ℤ) : ℝ) + (-1 : ℤ) * √2) = -u by rw [hu]; push_cast; ring]; field_simp
    have e2 : sB.val (-t / u) y = s := by
      change ((-1 : ℤ) + (1 : ℤ) * √2) * ((-t / u) * (((2 : ℤ) + (0 : ℤ) * √2) * y + ((-1 : ℤ) + (0 : ℤ) * √2))) = s
      rw [show (((-1 : ℤ) : ℝ) + (1 : ℤ) * √2) = u by rw [hu]; push_cast; ring, hy]; push_cast; field_simp; ring
    rwa [e1, e2] at this

end TwoWinners
