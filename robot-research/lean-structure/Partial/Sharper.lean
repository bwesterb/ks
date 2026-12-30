import Partial.Moment

/-!
# Three rings of five: the cut with a smaller constant

Generalisation of math-model 014.  The moment bound holds with 4 in front, and the coefficient 128 of the cut
can be replaced by 5.  Also a quadratic form, from which the whole family with `6 - ε` in front of `D` follows.
-/

namespace Partial

open TriangleRules Pentagon

/-! ### Proofs -/

/-- the polynomial inequality behind the moment bound -/
theorem poly {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    r * t * (1 + r + t) * (1 + r + t - r * t) ^ 2 ≤
      (6 * (1 + r + t) + r * t * (r + 2 * t - 13)) * ((1 + r) ^ 2 * (1 + t) ^ 2) := by
  rw [← sub_nonneg]
  rcases le_total 3 r with h | h <;> rcases le_total 2 t with k | k
  · obtain ⟨a, rfl⟩ := exists_add_of_le h
    obtain ⟨b, rfl⟩ := exists_add_of_le k
    have a0 : 0 ≤ a := by linarith
    have b0 : 0 ≤ b := by linarith
    ring_nf; positivity
  · obtain ⟨a, rfl⟩ := exists_add_of_le h
    have a0 : 0 ≤ a := by linarith
    obtain ⟨b, b0, rfl⟩ : ∃ b, 0 ≤ b ∧ t = 2 / (1 + b) :=
      ⟨2 / t - 1, by rw [sub_nonneg, le_div_iff₀ ht]; linarith, by field_simp; ring⟩
    have p : 0 < 1 + b := by linarith
    rw [← mul_nonneg_iff_of_pos_right (pow_pos p 4)]
    field_simp; ring_nf; positivity
  · obtain ⟨b, rfl⟩ := exists_add_of_le k
    have b0 : 0 ≤ b := by linarith
    obtain ⟨a, a0, rfl⟩ : ∃ a, 0 ≤ a ∧ r = 3 / (1 + a) :=
      ⟨3 / r - 1, by rw [sub_nonneg, le_div_iff₀ hr]; linarith, by field_simp; ring⟩
    have p : 0 < 1 + a := by linarith
    rw [← mul_nonneg_iff_of_pos_right (pow_pos p 4)]
    field_simp; ring_nf; positivity
  · obtain ⟨a, a0, rfl⟩ : ∃ a, 0 ≤ a ∧ r = 3 / (1 + a) :=
      ⟨3 / r - 1, by rw [sub_nonneg, le_div_iff₀ hr]; linarith, by field_simp; ring⟩
    obtain ⟨b, b0, rfl⟩ : ∃ b, 0 ≤ b ∧ t = 2 / (1 + b) :=
      ⟨2 / t - 1, by rw [sub_nonneg, le_div_iff₀ ht]; linarith, by field_simp; ring⟩
    have p : 0 < 1 + a := by linarith
    have q : 0 < 1 + b := by linarith
    rw [← mul_nonneg_iff_of_pos_right (mul_pos (pow_pos p 4) (pow_pos q 4))]
    field_simp; ring_nf; positivity

theorem tup_moment4 {x : Fin 5 → ℝ} (h : Tup x) : x 0 * (1 - 2 * x 0) ^ 2 ≤ T x := by
  have x0 := h.nonneg 0
  have x1 := h.le_one 0
  rcases h.defect_nonneg.eq_or_lt with e | hD
  · refine le_trans ?_ (T_zero h e.symm)
    have : (1 - 2 * x 0) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · obtain ⟨r, t, hr, ht, e1, e2, e3⟩ := coords h hD
    have m : (1 + r + t) * (1 - 2 * x 0) ^ 2 ≤ 6 * (1 / r + 1 / t + 1 / (r * t)) + r + 2 * t - 13 := by
      have p := poly hr ht
      have e4 : (1 + r + t) * (1 - 2 * x 0) ^ 2 =
          (r * t * (1 + r + t) * (1 + r + t - r * t) ^ 2) / (r * t * ((1 + r) ^ 2 * (1 + t) ^ 2)) := by
        rw [e1]; field_simp; ring
      have e5 : 6 * (1 / r + 1 / t + 1 / (r * t)) + r + 2 * t - 13 =
          ((6 * (1 + r + t) + r * t * (r + 2 * t - 13)) * ((1 + r) ^ 2 * (1 + t) ^ 2)) /
            (r * t * ((1 + r) ^ 2 * (1 + t) ^ 2)) := by field_simp; ring
      rw [e4, e5]
      gcongr
    have m := mul_le_mul_of_nonneg_left m hD.le
    rw [← e3, ← mul_assoc, ← e2] at m
    exact m

theorem moment4 : Moment4 := fun _ h => tup_moment4 h.tup

/-- `w₃ = x₀ x₁`. -/
theorem w3_eq {y : Fin 5 → ℝ} (h : Tup y) : wt y 3 = y 0 * y 1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h.five
  rw [wt3, defect_eq]; linear_combination h3

/-- `D (x + y - x y) = x y (1 - x) (1 - y)` for neighbouring diagonals. -/
theorem D_eq {y : Fin 5 → ℝ} (h : Tup y) :
    defect y * (y 0 + y 1 - y 0 * y 1) = y 0 * y 1 * ((1 - y 0) * (1 - y 1)) := by
  have w := h.wt_mul 3
  have x3 : y 3 = (1 - y 0) * (1 - y 1) := h.five.2.2.2.1
  rw [w3_eq h, x3] at w; linear_combination -w

theorem square {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (x1 : x ≤ 1) (y1 : y ≤ 1) :
    x * y * (5 - 7 * (x + y) + 7 * (x * y)) ≤
      5 * (x + y - x * y) * (x * (1 - 2 * x) ^ 2 + y * (1 - 2 * y) ^ 2) := by
  have hq : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have e : x * (1 - 2 * x) ^ 2 + y * (1 - 2 * y) ^ 2
      = (x + y) * (1 - 2 * (x + y)) ^ 2 + x * y * (8 - 12 * (x + y)) := by ring
  have q0 := mul_nonneg x0 y0
  have pq : 0 ≤ x + y - x * y := by nlinarith
  have r0 : 0 ≤ x * (1 - 2 * x) ^ 2 + y * (1 - 2 * y) ^ 2 := by positivity
  have p0 := add_nonneg x0 y0
  have hp2 : x + y ≤ 2 := by linarith
  rw [e] at r0 ⊢
  generalize x + y = p at *
  generalize x * y = q at *
  have E1 : 0 ≤ 5 * (p - p ^ 2 / 4) * (p * (1 - 2 * p) ^ 2 + p ^ 2 / 4 * (8 - 12 * p))
      - p ^ 2 / 4 * (5 - 7 * p + 7 * (p ^ 2 / 4)) := by
    have : 5 * (p - p ^ 2 / 4) * (p * (1 - 2 * p) ^ 2 + p ^ 2 / 4 * (8 - 12 * p))
      - p ^ 2 / 4 * (5 - 7 * p + 7 * (p ^ 2 / 4)) =
      p ^ 2 / 16 * (80 * (1 - p / 4) * (1 - p) ^ 2 - 20 + 28 * p - 7 * p ^ 2) := by ring
    rw [this]
    refine mul_nonneg (by positivity) ?_
    have p2 : p ≤ 2 := hp2
    nlinarith [mul_nonneg (sub_nonneg.2 p2) (sq_nonneg (p - 7 / 8)), sq_nonneg (p - 7 / 8)]
  by_cases hp : 47 ≤ 60 * p
  · by_cases hn : 5 - 7 * p + 7 * q ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos q0 hn).trans (by positivity)
    · push Not at hn
      have q1 : q ≤ p ^ 2 / 4 := by linarith
      have A : 0 ≤ p * (1 - 2 * p) ^ 2 + p ^ 2 / 4 * (8 - 12 * p) := by
        have : p * (1 - 2 * p) ^ 2 + p ^ 2 / 4 * (8 - 12 * p) = p * (1 - p) ^ 2 := by ring
        rw [this]; positivity
      have B : p * (1 - 2 * p) ^ 2 + p ^ 2 / 4 * (8 - 12 * p) ≤ p * (1 - 2 * p) ^ 2 + q * (8 - 12 * p) := by
        nlinarith
      calc q * (5 - 7 * p + 7 * q) ≤ p ^ 2 / 4 * (5 - 7 * p + 7 * (p ^ 2 / 4)) :=
            mul_le_mul q1 (by linarith) hn.le (by positivity)
        _ ≤ 5 * (p - p ^ 2 / 4) * (p * (1 - 2 * p) ^ 2 + p ^ 2 / 4 * (8 - 12 * p)) := by linarith
        _ ≤ _ := mul_le_mul (by linarith) B A (by linarith)
  · push Not at hp
    -- concave in `q`: enough at `q = 0` and at `q = p² / 4`
    have k : 0 ≤ p ^ 2 * (20 * (1 - 2 * p) ^ 2 * p ^ 0) := by positivity
    rcases p0.eq_or_lt with z | z
    · rw [← z] at hq; have : q = 0 := by nlinarith
      rw [this, ← z]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, q = m * (p ^ 2 / 4) := ⟨q / (p ^ 2 / 4), by field_simp⟩
      have p2 : 0 < p ^ 2 / 4 := by positivity
      have m0 : 0 ≤ m := nonneg_of_mul_nonneg_left q0 p2
      have m1 : m ≤ 1 := by
        by_contra hc; push Not at hc; nlinarith
      have : 5 * (p - m * (p ^ 2 / 4)) * (p * (1 - 2 * p) ^ 2 + m * (p ^ 2 / 4) * (8 - 12 * p))
          - m * (p ^ 2 / 4) * (5 - 7 * p + 7 * (m * (p ^ 2 / 4))) =
          (1 - m) * (5 * p ^ 2 * (1 - 2 * p) ^ 2) + m * (5 * (p - p ^ 2 / 4) * (p * (1 - 2 * p) ^ 2 + p ^ 2 / 4 * (8 - 12 * p))
          - p ^ 2 / 4 * (5 - 7 * p + 7 * (p ^ 2 / 4))) + m * (1 - m) * (p ^ 2 / 4) ^ 2 * (47 - 60 * p) := by ring
      have : 0 ≤ m * (1 - m) * (p ^ 2 / 4) ^ 2 * (47 - 60 * p) := by
        have := sub_nonneg.2 m1; have : 0 ≤ 47 - 60 * p := by linarith
        positivity
      have : 0 ≤ (1 - m) * (5 * p ^ 2 * (1 - 2 * p) ^ 2) := by
        have := sub_nonneg.2 m1; positivity
      have := mul_nonneg m0 E1
      linarith

theorem tup_cut {x y z : Fin 5 → ℝ} (hx : Tup x) (hy : Tup y) (hz : Tup z) (e0 : x 0 = y 0)
    (e1 : z 0 = y 1) : 5 * defect y ≤ 2 * wt y 3 + 5 * (T x + T z) := by
  have a := tup_moment4 hx
  have b := tup_moment4 hz
  rw [e0] at a; rw [e1] at b
  rcases hy.defect_nonneg.eq_or_lt with e | hD
  · rw [← e]
    have := hy.wt_nonneg 3
    have : 0 ≤ y 0 * (1 - 2 * y 0) ^ 2 := mul_nonneg (hy.nonneg 0) (sq_nonneg _)
    have : 0 ≤ y 1 * (1 - 2 * y 1) ^ 2 := mul_nonneg (hy.nonneg 1) (sq_nonneg _)
    linarith
  · have p0 := hy.pos hD 0
    have p1 := hy.pos hD 1
    have l1 := hy.lt_one hD 1
    have pq : 0 < y 0 + y 1 - y 0 * y 1 := by nlinarith
    have s := square p0.le p1.le (hy.le_one 0) l1.le
    have d := D_eq hy
    rw [w3_eq hy]
    have : (5 * defect y - 2 * (y 0 * y 1)) * (y 0 + y 1 - y 0 * y 1) ≤
        5 * (y 0 * (1 - 2 * y 0) ^ 2 + y 1 * (1 - 2 * y 1) ^ 2) * (y 0 + y 1 - y 0 * y 1) := by
      refine le_trans (le_of_eq ?_) (s.trans (le_of_eq (by ring)))
      linear_combination 5 * d
    have := le_of_mul_le_mul_right this pq
    linarith

theorem threeRings5 : ThreeRings5 := fun _ _ _ ha hb hc e0 e1 => tup_cut ha.tup hb.tup hc.tup e0 e1

theorem threeRingsFamily : ThreeRingsFamily := by
  intro a b c ha hb hc e0 e1 s hs
  have m0 := tup_moment4 ha.tup
  have m1 := tup_moment4 hc.tup
  have k := middle hb.tup
  have hD := hb.tup.defect_nonneg
  rw [e0] at m0; rw [e1] at m1
  have q0 := mul_le_mul_of_nonneg_right (defect_le_diag hb.tup 0) (sq_nonneg (1 - 2 * diag b 0))
  have q1 := mul_le_mul_of_nonneg_right (defect_le_diag hb.tup 1) (sq_nonneg (1 - 2 * diag b 1))
  have a0 : (1 - 2 * diag b 0) ^ 2 = 4 * |diag b 0 - 1 / 2| ^ 2 := by rw [sq_abs]; ring
  have a1 : (1 - 2 * diag b 1) ^ 2 = 4 * |diag b 1 - 1 / 2| ^ 2 := by rw [sq_abs]; ring
  rw [a0] at q0 m0; rw [a1] at q1 m1
  generalize |diag b 0 - 1 / 2| = α at *
  generalize |diag b 1 - 1 / 2| = β at *
  have M : defect (diag b) * (4 * α ^ 2) + defect (diag b) * (4 * β ^ 2) ≤ T (diag a) + T (diag c) := by linarith
  have M := mul_le_mul_of_nonneg_left M (by positivity : 0 ≤ 8 / s)
  have e : ∀ u : ℝ, 8 * u ≤ s / 2 + 8 / s * (4 * u ^ 2) := fun u => by
    have : s / 2 + 8 / s * (4 * u ^ 2) - 8 * u = (s - 8 * u) ^ 2 / (2 * s) := by field_simp; ring
    have : 0 ≤ (s - 8 * u) ^ 2 / (2 * s) := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left (add_le_add (e α) (e β)) hD
  linarith

theorem threeRingsAll : ThreeRingsAll := by
  intro a b c ha hb hc i j k e0 e1 R R'
  have rw1 : ∀ (x : Fin 5 → ℝ) n, T (rot n x) = R x n := fun x n => by
    simp only [T, wt_rot, defect_rot, add_zero, R]
  have rw2 : ∀ (x : Fin 5 → ℝ) n, T (rev (rot n x)) = R' x n := fun x n => by
    unfold T
    rw [wt_rev, defect_rev]
    simp only [rev, Matrix.cons_val, wt_rot, defect_rot, add_zero, R']
  have key : ∀ x z : Fin 5 → ℝ, Tup x → Tup z → x 0 = diag b i → z 0 = diag b (i + 1) →
      5 * defect (diag b) ≤ 2 * wt (diag b) (i + 3) + 5 * (T x + T z) := fun x z hx hz f0 f1 => by
    have := tup_cut hx (hb.tup.rot i) hz (by rw [f0]; simp [rot]) (by rw [f1]; rfl)
    rwa [defect_rot, wt_rot] at this
  have A : ∀ {r : Fin 5 → E} (h : IsRing r) (n : Fin 5), ∃ x, Tup x ∧ x 0 = diag r n ∧
      T x = min (R (diag r) n) (R' (diag r) n) := fun {r} h n => by
    rcases le_total (R (diag r) n) (R' (diag r) n) with l | l
    · exact ⟨_, h.tup.rot n, by simp [rot], by rw [min_eq_left l, rw1]⟩
    · exact ⟨_, (h.tup.rot n).rev, by simp [rev, rot], by rw [min_eq_right l, rw2]⟩
  obtain ⟨x, hx, x0, xT⟩ := A ha j
  obtain ⟨z, hz, z0, zT⟩ := A hc k
  rw [← xT, ← zT]
  exact key x z hx hz (x0.trans e0) (z0.trans e1)

end Partial
