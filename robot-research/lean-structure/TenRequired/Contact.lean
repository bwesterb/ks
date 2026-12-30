import TenRequired.Mesh

/-! # The contact inequality for all angles -/

namespace TenRequired

open Real WeightedWinners

set_option maxRecDepth 100000

/-! ### Piecewise linear functions -/

/-- Linear interpolation of the values `a 0, a 1, …`. -/
noncomputable def pl (a : ℕ → ℝ) (s : ℝ) : ℝ := (1 - (s - ⌊s⌋₊)) * a ⌊s⌋₊ + (s - ⌊s⌋₊) * a (⌊s⌋₊ + 1)

lemma pl_eq (a : ℕ → ℝ) (i : ℕ) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) : pl a (i + w) = (1 - w) * a i + w * a (i + 1) := by
  rcases w1.lt_or_eq with h | rfl
  · have : ⌊(i:ℝ) + w⌋₊ = i := by rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
    unfold pl; rw [this]; ring
  · have : ⌊(i:ℝ) + 1⌋₊ = i + 1 := by exact_mod_cast Nat.floor_natCast (i + 1)
    unfold pl; rw [this]; push_cast; ring

/-- A number in `[0, n]` in a cell. -/
lemma cell {n : ℕ} (hn : 0 < n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ n) :
    ∃ (i : ℕ) (w : ℝ), i < n ∧ 0 ≤ w ∧ w ≤ 1 ∧ s = i + w := by
  rcases h1.lt_or_eq with h | rfl
  · exact ⟨⌊s⌋₊, s - ⌊s⌋₊, (Nat.floor_lt h0).2 h, sub_nonneg.2 (Nat.floor_le h0),
      by linarith [Nat.lt_floor_add_one s], by ring⟩
  · exact ⟨n - 1, 1, by omega, by norm_num, le_rfl, by rw [Nat.cast_sub hn]; push_cast; ring⟩

/-- The end-point function `G`. -/
noncomputable def Gf (t : ℝ) : ℝ := pl gv (t / hD)

lemma gv_symm {i : ℕ} (hi : i ≤ 240) : gv (240 - i) = gv i := by
  unfold gv; rw [show min (240 - i) (240 - (240 - i)) = min i (240 - i) by omega]

lemma mid : 240 * hD = π / 2 := by unfold hD; ring

lemma Gf_symm {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : Gf (π / 2 - t) = Gf t := by
  have p := hD_pos
  obtain ⟨i, w, hi, w0, w1, e⟩ := cell (n := 240) (by norm_num) (div_nonneg h0 p.le)
    ((div_le_iff₀ p).2 (by push_cast; rw [mid]; exact h1))
  have e2 : (π / 2 - t) / hD = ((239 - i : ℕ) : ℝ) + (1 - w) := by
    rw [sub_div, e, ← mid, mul_div_cancel_right₀ _ p.ne', Nat.cast_sub (by omega)]; push_cast; ring
  unfold Gf
  rw [e2, e, pl_eq _ _ w0 w1, pl_eq _ _ (by linarith) (by linarith), show 239 - i = 240 - (i + 1) by omega,
    gv_symm (by omega), show 240 - (i + 1) + 1 = 240 - i by omega, gv_symm (by omega)]
  ring

lemma gI_nonpos : ∀ x ∈ gI, x ≤ 0 := by decide +kernel

lemma gv_nonpos (i : ℕ) : gv i ≤ 0 := by
  unfold gv
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
  have : gI.getD (min i (240 - i)) 0 ≤ 0 := by
    rcases lt_or_ge (min i (240 - i)) gI.length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact gI_nonpos _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]
  exact_mod_cast this

lemma Gf_nonpos {t : ℝ} (h0 : 0 ≤ t) : Gf t ≤ 0 := by
  have := Nat.floor_le (div_nonneg h0 hD_pos.le)
  have := Nat.lt_floor_add_one (t / hD)
  unfold Gf pl
  nlinarith [gv_nonpos ⌊t / hD⌋₊, gv_nonpos (⌊t / hD⌋₊ + 1)]

/-! ### Second derivatives -/

/-- The sum of `16 m² |b_mn|`. -/
lemma curv : ∑ m : Fin 7, ∑ n : Fin 7, 16 * (m : ℝ) ^ 2 * |bt m n| ≤ 1083 / 10000 := by
  have h : ∑ m : Fin 7, ∑ n : Fin 7, 16 * (m : ℕ) ^ 2 * ((bI.getD m []).getD n 0).natAbs * 10000 ≤ 1083 * bD := by decide +kernel
  have D0 : (0:ℝ) < ((bD : ℕ) : ℝ) := by norm_num [bD]
  unfold bt
  generalize bD = d at *
  have e : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by rw [Nat.cast_natAbs]; push_cast; rfl
  have h' : ∑ m : Fin 7, ∑ n : Fin 7, 16 * (((m : ℕ) : ℝ)) ^ 2 * |(((bI.getD m []).getD n 0 : ℤ) : ℝ)| * 10000 ≤ 1083 * (d : ℝ) := by
    simp only [e]; exact_mod_cast h
  rw [le_div_iff₀ (by norm_num)]
  refine le_of_mul_le_mul_right ?_ D0
  refine le_trans (le_of_eq ?_) h'
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [abs_div, abs_of_pos D0]
  field_simp

lemma trigS_interp (y a h w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    trigS (a + w * h) y ≤ (1 - w) * trigS a y + w * trigS (a + h) y + 1083 / 10000 / 8 * h ^ 2 := by
  let b : Fin 7 → ℝ := fun m => ∑ n : Fin 7, bt m n * cos (n * (4 * y))
  have e : ∀ x, trigS x y = ∑ m : Fin 7, b m * cos (4 * m * x) := by
    intro x; unfold trigS
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show (m:ℝ) * (4 * x) = 4 * m * x by ring]; ring
  have l : ∀ (m : Fin 7) (x : ℝ), HasDerivAt (fun x => 4 * (m : ℝ) * x) (4 * m) x := fun m x => by
    simpa using (hasDerivAt_id x).const_mul (4 * (m : ℝ))
  have := interp (f := fun x => ∑ m : Fin 7, b m * cos (4 * m * x))
    (f' := fun x => ∑ m : Fin 7, b m * (-sin (4 * m * x) * (4 * m)))
    (f'' := fun x => ∑ m : Fin 7, b m * (-(cos (4 * m * x) * (4 * m)) * (4 * m))) (C := 1083 / 10000)
    (fun x => HasDerivAt.fun_sum fun m _ => ((l m x).cos).const_mul (b m))
    (fun x => HasDerivAt.fun_sum fun m _ => ((((l m x).sin).neg).mul_const _).const_mul (b m))
    (fun x => ?_) a h w w0 w1
  · simp only [← e] at this
    linarith [(abs_le.1 this).2]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun m _ => ?_) curv)
    have b1 : |b m| ≤ ∑ n : Fin 7, |bt m n| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    rw [← Finset.mul_sum]
    calc |b m * (-(cos (4 * m * x) * (4 * m)) * (4 * m))| = 16 * (m:ℝ) ^ 2 * (|b m| * |cos (4 * m * x)|) := by
          rw [show b m * (-(cos (4 * m * x) * (4 * m)) * (4 * m)) = -(16 * (m:ℝ) ^ 2 * (b m * cos (4 * m * x))) by ring,
            abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 16 * (m:ℝ) ^ 2), abs_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans b1

/-- The polynomial inside the penalty, along a line. -/
noncomputable def pin (k x : ℝ) : ℝ := acc * ((k * cos x ^ 2 - 1 / 2) * (3 / 4 - k * cos x ^ 2))

lemma pin_interp {k : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) (a h w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |pin k (a + w * h) - ((1 - w) * pin k a + w * pin k (a + h))| ≤ 5 / 2 * acc / 8 * h ^ 2 := by
  have e : pin k = fun x => acc * (-(k ^ 2 * (3 + 4 * cos (2 * x) + cos (4 * x)) / 8) + 5 / 8 * k * (1 + cos (2 * x)) - 3 / 8) := by
    funext x
    have h1 : cos (4 * x) = 2 * cos (2 * x) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
    have h2 := cos_two_mul x
    unfold pin; rw [h1, h2]; ring
  have a0 : 0 < acc := by norm_num [acc]
  have l : ∀ (c x : ℝ), HasDerivAt (fun x => c * x) c x := fun c x => by simpa using (hasDerivAt_id x).const_mul c
  have := interp (C := 5 / 2 * acc) (f := fun x => acc * (-(k ^ 2 * (3 + 4 * cos (2 * x) + cos (4 * x)) / 8) + 5 / 8 * k * (1 + cos (2 * x)) - 3 / 8)) (f' := fun x => acc * (-(k ^ 2 * (-(8 * sin (2 * x)) - 4 * sin (4 * x)) / 8) - 5 / 4 * k * sin (2 * x)))
    (f'' := fun x => acc * (k * ((2 * k - 5 / 2) * cos (2 * x) + 2 * k * cos (4 * x)))) ?_ ?_ ?_ a h w w0 w1
  · rw [e]; exact this
  · intro x
    have c2 := (l 2 x).cos
    have c4 := (l 4 x).cos
    refine ((((((c2.const_mul 4).const_add 3).add c4).const_mul (k ^ 2)).div_const 8).neg.add
      ((c2.const_add 1).const_mul (5 / 8 * k)) |>.sub_const (3 / 8) |>.const_mul acc).congr_deriv ?_
    ring
  · intro x
    have c2 := (l 2 x).sin
    have c4 := (l 4 x).sin
    refine (((((c2.const_mul 8).neg.sub (c4.const_mul 4)).const_mul (k ^ 2)).div_const 8).neg.sub
      (c2.const_mul (5 / 4 * k)) |>.const_mul acc).congr_deriv ?_
    ring
  · intro x
    rw [abs_mul, abs_of_pos a0, abs_mul, abs_of_nonneg k0, mul_comm (5 / 2) acc]
    refine mul_le_mul_of_nonneg_left ?_ a0.le
    have i1 : |(2 * k - 5 / 2) * cos (2 * x)| ≤ 5 / 2 - 2 * k := by
      rw [abs_mul, abs_of_nonpos (by linarith : 2 * k - 5 / 2 ≤ 0)]
      have := mul_le_of_le_one_right (by linarith : 0 ≤ -(2 * k - 5 / 2)) (abs_cos_le_one (2 * x)); linarith
    have i2 : |2 * k * cos (4 * x)| ≤ 2 * k := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * k)]
      exact mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)
    have i3 : |(2 * k - 5 / 2) * cos (2 * x) + 2 * k * cos (4 * x)| ≤ 5 / 2 := (abs_add_le _ _).trans (by linarith)
    calc _ ≤ k * (5 / 2) := mul_le_mul_of_nonneg_left i3 k0
      _ ≤ _ := by linarith

lemma bump_interp {k : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) (a h w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    bump (k * cos (a + w * h) ^ 2) ≤ (1 - w) * bump (k * cos a ^ 2) + w * bump (k * cos (a + h) ^ 2) +
      5 / 2 * acc / 8 * h ^ 2 := by
  have := (abs_le.1 (pin_interp k0 k1 a h w w0 w1)).2
  have a0 : 0 < acc := by norm_num [acc]
  have p : ∀ x, pin k x ≤ bump (k * cos x ^ 2) := fun x => le_max_right _ _
  have q : ∀ x, 0 ≤ bump (k * cos x ^ 2) := fun x => le_max_left _ _
  have m1 := mul_le_mul_of_nonneg_left (p a) (sub_nonneg.2 w1)
  have m2 := mul_le_mul_of_nonneg_left (p (a + h)) w0
  have n1 := mul_nonneg (sub_nonneg.2 w1) (q a)
  have n2 := mul_nonneg w0 (q (a + h))
  refine max_le (by positivity) ?_
  change pin k (a + w * h) ≤ _
  linarith

/-! ### The contact inequality -/

/-- The certified bound of the cost of a contact. -/
noncomputable def P0 : ℝ := 63691430 / 10 ^ 10 + (1083 / 10000 + 5 / 2 * acc) / 4 * hD ^ 2

theorem contact_small {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ π / 4) (y0 : 0 ≤ y) (y1 : y ≤ π / 4) :
    trigS x y + bump (cos x ^ 2 * cos y ^ 2) - Gf x - Gf y ≤ P0 := by
  have p := hD_pos
  have half : 120 * hD = π / 4 := by unfold hD; ring
  obtain ⟨i, α, hi, α0, α1, ex⟩ := cell (n := 120) (by norm_num) (div_nonneg x0 p.le)
    ((div_le_iff₀ p).2 (by push_cast; rw [half]; exact x1))
  obtain ⟨j, β, hj, β0, β1, ey⟩ := cell (n := 120) (by norm_num) (div_nonneg y0 p.le)
    ((div_le_iff₀ p).2 (by push_cast; rw [half]; exact y1))
  have gx : Gf x = (1 - α) * gv i + α * gv (i + 1) := by unfold Gf; rw [ex, pl_eq _ _ α0 α1]
  have gy : Gf y = (1 - β) * gv j + β * gv (j + 1) := by unfold Gf; rw [ey, pl_eq _ _ β0 β1]
  have ex' : x = i * hD + α * hD := by rw [← add_mul, ← ex, div_mul_cancel₀ _ p.ne']
  have ey' : y = j * hD + β * hD := by rw [← add_mul, ← ey, div_mul_cancel₀ _ p.ne']
  have i1 : (i:ℝ) * hD + hD = ((i + 1 : ℕ) : ℝ) * hD := by push_cast; ring
  have j1 : (j:ℝ) * hD + hD = ((j + 1 : ℕ) : ℝ) * hD := by push_cast; ring
  -- first in `x`
  have s1 := trigS_interp y (i * hD) hD α α0 α1
  have b1 := bump_interp (sq_nonneg (cos y)) (cos_sq_le_one y) (i * hD) hD α α0 α1
  rw [← ex', i1] at s1 b1
  rw [mul_comm (cos x ^ 2)]
  -- then in `y`
  have two : ∀ k : ℕ, k ≤ 120 → trigS (k * hD) y + bump (cos y ^ 2 * cos (k * hD) ^ 2) - gv k - Gf y ≤
      63691430 / 10 ^ 10 + (1083 / 10000 + 5 / 2 * acc) / 8 * hD ^ 2 := by
    intro k hk
    have s2 := trigS_interp (k * hD) (j * hD) hD β β0 β1
    have b2 := bump_interp (sq_nonneg (cos (k * hD))) (cos_sq_le_one (k * hD)) (j * hD) hD β β0 β1
    rw [← ey', j1] at s2 b2
    rw [trigS_symm (k * hD) y, mul_comm (cos y ^ 2), gy]
    have m1 := mesh hk hj.le
    have m2 := mesh hk (show j + 1 ≤ 120 by omega)
    rw [trigS_symm] at m1 m2
    have := mul_le_mul_of_nonneg_left m1 (sub_nonneg.2 β1)
    have := mul_le_mul_of_nonneg_left m2 β0
    linarith
  have t1 := mul_le_mul_of_nonneg_left (two i hi.le) (sub_nonneg.2 α1)
  have t2 := mul_le_mul_of_nonneg_left (two (i + 1) (by omega)) α0
  rw [gx]
  unfold P0
  linarith

lemma trigS_nine (x y : ℝ) : trigS x y = 2 * nine (cos x ^ 2) (cos y ^ 2) := (nine_cos x y).symm

lemma nine_flip (C D : ℝ) : nine (1 - C) D = nine C D := by
  unfold nine; rw [show 1 - (1 - C) = C by ring]; ring
lemma nine_flip' (C D : ℝ) : nine C (1 - D) = nine C D := by
  unfold nine; rw [show 1 - (1 - D) = D by ring]; ring

lemma bump_low {z : ℝ} (h : z ≤ 1 / 2) : bump z = 0 := by
  have a0 : 0 < acc := by norm_num [acc]
  refine max_eq_left (mul_nonpos_of_nonneg_of_nonpos a0.le (by nlinarith))
lemma bump_high {z : ℝ} (h : 3 / 4 ≤ z) : bump z = 0 := by
  have a0 : 0 < acc := by norm_num [acc]
  refine max_eq_left (mul_nonpos_of_nonneg_of_nonpos a0.le (by nlinarith))
lemma bump_nonneg (z : ℝ) : 0 ≤ bump z := le_max_left _ _
lemma bump_le (z : ℝ) : bump z ≤ acc / 64 := by
  have a0 : 0 < acc := by norm_num [acc]
  refine max_le (by positivity) ?_
  nlinarith [sq_nonneg (z - 5 / 8)]

/-- One angle folded into `[0, π/4]`. -/
lemma folding {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ π / 2) : ∃ x', 0 ≤ x' ∧ x' ≤ π / 4 ∧ Gf x' = Gf x ∧
    (∀ D, nine (cos x' ^ 2) D = nine (cos x ^ 2) D) ∧ 1 / 2 ≤ cos x' ^ 2 ∧
    (cos x' ^ 2 = cos x ^ 2 ∨ cos x ^ 2 ≤ 1 / 2) := by
  have half : ∀ {t}, 0 ≤ t → t ≤ π / 4 → 1 / 2 ≤ cos t ^ 2 := by
    intro t t0 t1
    have h1 := cos_le_cos_of_nonneg_of_le_pi t0 (by linarith) t1
    have h2 : cos (π / 4) ^ 2 = 1 / 2 := by rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
    rw [← h2]
    exact pow_le_pow_left₀ (by rw [cos_pi_div_four]; positivity) h1 2
  rcases le_total x (π / 4) with h | h
  · exact ⟨x, x0, h, rfl, fun _ => rfl, half x0 h, Or.inl rfl⟩
  · have e : cos (π / 2 - x) ^ 2 = 1 - cos x ^ 2 := by rw [cos_pi_div_two_sub]; linarith [sin_sq_add_cos_sq x]
    have a := half (show 0 ≤ π / 2 - x by linarith) (by linarith)
    exact ⟨π / 2 - x, by linarith, by linarith, Gf_symm x0 x1, fun D => by rw [e, nine_flip], a, Or.inr (by rw [e] at a; linarith)⟩

lemma nine_symm (C D : ℝ) : nine C D = nine D C := by
  unfold nine; rw [mul_comm C D, mul_comm C (1 - D), mul_comm (1 - C) D, mul_comm (1 - C) (1 - D)]; ring

/-- **The contact inequality.** -/
theorem contact {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ π / 2) (y0 : 0 ≤ y) (y1 : y ≤ π / 2) :
    2 * nine (cos x ^ 2) (cos y ^ 2) + bump (cos x ^ 2 * cos y ^ 2) - Gf x - Gf y ≤ P0 := by
  obtain ⟨x', a0, a1, a2, a3, a4, a5⟩ := folding x0 x1
  obtain ⟨y', b0, b1, b2, b3, b4, b5⟩ := folding y0 y1
  have h := contact_small a0 a1 b0 b1
  rw [trigS_nine, a2, b2, a3, nine_symm, b3, nine_symm] at h
  have hx := cos_sq_le_one x; have hy := cos_sq_le_one y
  have hx0 := sq_nonneg (cos x); have hy0 := sq_nonneg (cos y)
  have key : bump (cos x ^ 2 * cos y ^ 2) ≤ bump (cos x' ^ 2 * cos y' ^ 2) := by
    rcases a5 with a5 | a5
    · rcases b5 with b5 | b5
      · rw [a5, b5]
      · rw [bump_low (z := cos x ^ 2 * cos y ^ 2) (by nlinarith)]; exact bump_nonneg _
    · rw [bump_low (z := cos x ^ 2 * cos y ^ 2) (by nlinarith)]; exact bump_nonneg _
  linarith

end TenRequired
