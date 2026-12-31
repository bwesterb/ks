import NineRequired.Tables

/-!
# The price of a contact with enlarged arcs (056aa, section 3)

`inc p s T`: twice the increase of the overlap bound when the sum of the widths grows from `s` to `T`, inequality (1).
`one`, `two`: this increase for one and for two marked endpoints; `α = w(c)`, `α' = w(1 - c)`, `β = w(d)`, `β' = w(1 - d)`.
From the knots of the grid to all heights: `lift`.  In whole numbers: `repOK`.
-/

open Real Set NineRequired

namespace ActivePairs

noncomputable def inc (p s T : ℝ) : ℝ := max 0 (max (T - s) (2 * (T - p)))

theorem inc_nonneg (p s T : ℝ) : 0 ≤ inc p s T := le_max_left _ _

/-- **Inequality (1)**. -/
theorem ovl_max (p s T δ : ℝ) : ovl p (max s T) δ ≤ ovl p s δ + inc p s T / 2 := by
  have a0 := le_max_left (0 : ℝ) (max ((s - p * δ) / 2) (s - p))
  have a1 := (le_max_left ((s - p * δ) / 2) (s - p)).trans (le_max_right 0 _)
  have a2 := (le_max_right ((s - p * δ) / 2) (s - p)).trans (le_max_right 0 _)
  have b0 := le_max_left (0 : ℝ) (max (T - s) (2 * (T - p)))
  have b1 := (le_max_left (T - s) (2 * (T - p))).trans (le_max_right 0 _)
  have b2 := (le_max_right (T - s) (2 * (T - p))).trans (le_max_right 0 _)
  unfold inc
  rcases le_total s T with h | h
  · rw [max_eq_right h]
    unfold ovl
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · rw [max_eq_left h]
    unfold ovl
    linarith

noncomputable def one (p α α' β _β' : ℝ) : ℝ := inc p (α + β) (p - α' + β)

noncomputable def two (p α α' β β' : ℝ) : ℝ :=
  max (inc p (α + β) (p - α' + β)) (max (inc p (α + β) (α + (p - β'))) (inc p (α + β) (p - α' + (p - β'))))

/-- Convex in the four widths together. -/
def Conv (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop := (∀ p a a' b b', 0 ≤ J p a a' b b') ∧
  ∀ p (l a a' b b' : Fin 3 → ℝ), (∀ i, 0 ≤ l i) → l 0 + l 1 + l 2 = 1 →
    J p (l 0 * a 0 + l 1 * a 1 + l 2 * a 2) (l 0 * a' 0 + l 1 * a' 1 + l 2 * a' 2) (l 0 * b 0 + l 1 * b 1 + l 2 * b 2)
      (l 0 * b' 0 + l 1 * b' 1 + l 2 * b' 2) ≤
    l 0 * J p (a 0) (a' 0) (b 0) (b' 0) + l 1 * J p (a 1) (a' 1) (b 1) (b' 1) + l 2 * J p (a 2) (a' 2) (b 2) (b' 2)

theorem inc_conv (p : ℝ) (l s T : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ l i) (h1 : l 0 + l 1 + l 2 = 1) :
    inc p (l 0 * s 0 + l 1 * s 1 + l 2 * s 2) (l 0 * T 0 + l 1 * T 1 + l 2 * T 2) ≤
      l 0 * inc p (s 0) (T 0) + l 1 * inc p (s 1) (T 1) + l 2 * inc p (s 2) (T 2) := by
  have b0 := fun i => mul_le_mul_of_nonneg_left (le_max_left (0 : ℝ) (max (T i - s i) (2 * (T i - p)))) (h0 i)
  have b1 := fun i => mul_le_mul_of_nonneg_left ((le_max_left (T i - s i) (2 * (T i - p))).trans (le_max_right 0 _)) (h0 i)
  have b2 := fun i => mul_le_mul_of_nonneg_left ((le_max_right (T i - s i) (2 * (T i - p))).trans (le_max_right 0 _)) (h0 i)
  unfold inc
  have hp : p = l 0 * p + l 1 * p + l 2 * p := by linear_combination -p * h1
  refine max_le ?_ (max_le ?_ ?_)
  · linarith [b0 0, b0 1, b0 2]
  · linarith [b1 0, b1 1, b1 2]
  · linarith [b2 0, b2 1, b2 2]

theorem one_conv : Conv one := by
  refine ⟨fun _ _ _ _ _ => inc_nonneg _ _ _, fun p l a a' b b' h0 h1 => ?_⟩
  have := inc_conv p l (fun i => a i + b i) (fun i => p - a' i + b i) h0 h1
  unfold one
  refine le_trans (le_of_eq ?_) this
  congr 1
  · ring
  · linear_combination -p * h1

theorem two_conv : Conv two := by
  refine ⟨fun _ _ _ _ _ => (inc_nonneg _ _ _).trans (le_max_left _ _), fun p l a a' b b' h0 h1 => ?_⟩
  have t1 := inc_conv p l (fun i => a i + b i) (fun i => p - a' i + b i) h0 h1
  have t2 := inc_conv p l (fun i => a i + b i) (fun i => a i + (p - b' i)) h0 h1
  have t3 := inc_conv p l (fun i => a i + b i) (fun i => p - a' i + (p - b' i)) h0 h1
  have m1 : ∀ i, l i * inc p (a i + b i) (p - a' i + b i) ≤ l i * two p (a i) (a' i) (b i) (b' i) := fun i =>
    mul_le_mul_of_nonneg_left (le_max_left _ _) (h0 i)
  have m2 : ∀ i, l i * inc p (a i + b i) (a i + (p - b' i)) ≤ l i * two p (a i) (a' i) (b i) (b' i) := fun i =>
    mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (h0 i)
  have m3 : ∀ i, l i * inc p (a i + b i) (p - a' i + (p - b' i)) ≤ l i * two p (a i) (a' i) (b i) (b' i) := fun i =>
    mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (h0 i)
  conv_lhs => unfold two
  refine max_le ?_ (max_le ?_ ?_)
  · refine (le_of_eq ?_).trans (t1.trans (by linarith [m1 0, m1 1, m1 2]))
    congr 1
    · ring
    · linear_combination -p * h1
  · refine (le_of_eq ?_).trans (t2.trans (by linarith [m2 0, m2 1, m2 2]))
    congr 1
    · ring
    · linear_combination -p * h1
  · refine (le_of_eq ?_).trans (t3.trans (by linarith [m3 0, m3 1, m3 2]))
    congr 1
    · ring
    · linear_combination -2 * p * h1

section
variable {ι : Type} [Fintype ι] {N : ℕ} {p : ι → ℝ} {W : ι → ℕ → ℝ} {e : ι → ℕ} {Q : ℕ → ℕ → ℝ} {L B C : ℝ}

omit [Fintype ι] in
/-- The width at the opposite height `1 - c`. -/
theorem wid_compl (hN : 0 < N) (t : ι) {i : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (h : i + x ≤ N) (hi : 0 < i + x) :
    wid N W t (1 - (i + x) / N) = (1 - x) * W t (N - i) + x * W t (N - (i + 1)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases h0.eq_or_lt with rfl | hx
  · have hiN : i ≤ N := by have : (i : ℝ) ≤ N := by linarith
                           exact_mod_cast this
    have := wid_eq (W := W) hN t (i := N - i) (x := 0) le_rfl zero_lt_one (by rw [Nat.cast_sub hiN]; linarith)
    rw [Nat.cast_sub hiN] at this
    rw [show 1 - ((i : ℝ) + 0) / N = ((N : ℝ) - i + 0) / N by field_simp; ring, this]
    ring
  · have hiN : i + 1 ≤ N := by
      have : (i : ℝ) < N := by linarith
      have : i < N := by exact_mod_cast this
      omega
    have := wid_eq (W := W) hN t (i := N - (i + 1)) (x := 1 - x) (by linarith) (by linarith)
      (by rw [Nat.cast_sub hiN]; push_cast; have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith)
    rw [Nat.cast_sub hiN, show N - (i + 1) + 1 = N - i by omega] at this
    rw [show 1 - ((i : ℝ) + x) / N = ((N : ℝ) - ((i + 1 : ℕ) : ℝ) + (1 - x)) / N by push_cast; field_simp; ring, this]
    ring

/-- The sum over the rows of the increases at a knot; only rows with both heights at or above the activation threshold count. -/
noncomputable def gridInc (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (N : ℕ) (p : ι → ℝ) (W : ι → ℕ → ℝ) (e : ι → ℕ) (i j : ℕ) : ℝ :=
  ∑ t, if e t ≤ i ∧ e t ≤ j then J (p t) (W t i) (W t (N - i)) (W t j) (W t (N - j)) else 0

open Classical in
/-- The same at any two heights: only rows with both heights above the threshold count. -/
noncomputable def realInc (J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (p : ι → ℝ) (w : ι → ℝ → ℝ) (θ : ι → ℝ) (c d : ℝ) : ℝ :=
  ∑ t, if θ t < c ∧ θ t < d then J (p t) (w t c) (w t (1 - c)) (w t d) (w t (1 - d)) else 0

/-- One cell: the increase is below the same mean of the three knots. -/
theorem inc_cell (G : IsGrid N p W e Q L B C) {J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hJ : Conv J) {i j : ℕ} {x y : ℝ}
    (x0 : 0 ≤ x) (x1 : x < 1) (y0 : 0 ≤ y) (y1 : y < 1) (hs : (i + x) + (j + y) ≤ N) (hc : 0 < i + x) (hd : 0 < j + y)
    (I K : Fin 3 → ℕ) (l : Fin 3 → ℝ) (l0 : ∀ k, 0 ≤ l k) (l1 : l 0 + l 1 + l 2 = 1) (hI : ∀ k, I k = i ∨ I k = i + 1)
    (hK : ∀ k, K k = j ∨ K k = j + 1)
    (eI : ∀ g : ℕ → ℝ, (1 - x) * g i + x * g (i + 1) = l 0 * g (I 0) + l 1 * g (I 1) + l 2 * g (I 2))
    (eK : ∀ g : ℕ → ℝ, (1 - y) * g j + y * g (j + 1) = l 0 * g (K 0) + l 1 * g (K 1) + l 2 * g (K 2)) :
    realInc J p (wid N W) (fun t => (e t : ℝ) / N) ((i + x) / N) ((j + y) / N) ≤
      l 0 * gridInc J N p W e (I 0) (K 0) + l 1 * gridInc J N p W e (I 1) (K 1) + l 2 * gridInc J N p W e (I 2) (K 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast G.N_pos
  unfold realInc gridInc
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have nn : ∀ k, 0 ≤ l k * (if e t ≤ I k ∧ e t ≤ K k then J (p t) (W t (I k)) (W t (N - I k)) (W t (K k)) (W t (N - K k)) else 0) :=
    fun k => mul_nonneg (l0 k) (by split_ifs; exacts [hJ.1 _ _ _ _ _, le_rfl])
  beta_reduce
  by_cases h : (e t : ℝ) / N < (i + x) / N ∧ (e t : ℝ) / N < (j + y) / N
  swap
  · rw [ite_eq_right h]; linarith [nn 0, nn 1, nn 2]
  have act : ∀ (n : ℕ) (z : ℝ), z < 1 → (e t : ℝ) / N < (n + z) / N → e t ≤ n := by
    intro n z hz h
    rw [div_lt_div_iff_of_pos_right hN'] at h
    have : (e t : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have : e t < n + 1 := by exact_mod_cast this
    omega
  have ei := act _ _ x1 h.1
  have ej := act _ _ y1 h.2
  have cond : ∀ k, e t ≤ I k ∧ e t ≤ K k := fun k => by
    have := hI k; have := hK k; omega
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [ite_eq_left h, ite_eq_left (cond 0), ite_eq_left (cond 1), ite_eq_left (cond 2), wid_eq G.N_pos t x0 x1 (by linarith),
    wid_eq G.N_pos t y0 y1 (by linarith), wid_compl G.N_pos t x0 x1 (by linarith) hc, wid_compl G.N_pos t y0 y1 (by linarith) hd,
    eI (W t), eK (W t), eI fun n => W t (N - n), eK fun n => W t (N - n)]
  exact hJ.2 (p t) l (fun k => W t (I k)) (fun k => W t (N - I k)) (fun k => W t (K k)) (fun k => W t (N - K k)) l0 l1

/-- **From the knots to all heights.** -/
theorem lift (G : IsGrid N p W e Q L B C) {J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hJ : Conv J) {R : ℝ}
    (hR : ∀ i j, i + j ≤ N → 2 * Q i j + gridInc J N p W e i j ≤ 2 * R) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hs : c + d ≤ 1) :
    ov p (wid N W) c d + realInc J p (wid N W) (fun t => (e t : ℝ) / N) c d / 2 ≤ R := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast G.N_pos
  obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos hc
  obtain ⟨j, y, y0, y1, hj, rfl⟩ := exists_place G.N_pos hd
  have hs' : (i + x) + (j + y) ≤ N := by rw [← add_div, div_le_one hN'] at hs; exact hs
  have hij : i + j ≤ N := by
    have : ((i + j : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  rcases le_or_gt (x + y) 1 with h | h
  · have a := cell_lower G x0 x1 y0 y1 hs' hi hj h
    have b := inc_cell G hJ x0 x1 y0 y1 hs' hi hj ![i, i + 1, i] ![j, j, j + 1] ![1 - x - y, x, y]
      (fun k => by fin_cases k <;> simp <;> linarith) (by simp; try ring) (fun k => by fin_cases k <;> simp)
      (fun k => by fin_cases k <;> simp) (fun g => by simp; ring) (fun g => by simp; ring)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at b
    have v3 := mul_le_mul_of_nonneg_left (hR i j hij) (show 0 ≤ 1 - x - y by linarith)
    have v : x * (2 * Q (i + 1) j + gridInc J N p W e (i + 1) j) ≤ x * (2 * R) ∧
        y * (2 * Q i (j + 1) + gridInc J N p W e i (j + 1)) ≤ y * (2 * R) := by
      rcases (add_nonneg x0 y0).eq_or_lt with h' | h'
      · have hx : x = 0 := by linarith
        have hy : y = 0 := by linarith
        subst hx; subst hy; simp
      · have n : i + j + 1 ≤ N := by
          have : ((i + j : ℕ) : ℝ) < N := by push_cast; linarith
          have : i + j < N := by exact_mod_cast this
          omega
        exact ⟨mul_le_mul_of_nonneg_left (hR (i + 1) j (by omega)) x0, mul_le_mul_of_nonneg_left (hR i (j + 1) (by omega)) y0⟩
    linarith [v.1, v.2]
  · obtain ⟨n, a⟩ := cell_upper G x0 x1 y0 y1 hs' h
    have b := inc_cell G hJ x0 x1 y0 y1 hs' hi hj ![i + 1, i, i + 1] ![j, j + 1, j + 1] ![1 - y, 1 - x, x + y - 1]
      (fun k => by fin_cases k <;> simp <;> linarith) (by simp; try ring) (fun k => by fin_cases k <;> simp)
      (fun k => by fin_cases k <;> simp) (fun g => by simp; ring) (fun g => by simp; ring)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at b
    have v1 := mul_le_mul_of_nonneg_left (hR (i + 1) j (by omega)) (show 0 ≤ 1 - y by linarith)
    have v2 := mul_le_mul_of_nonneg_left (hR i (j + 1) (by omega)) (show 0 ≤ 1 - x by linarith)
    have v3 := mul_le_mul_of_nonneg_left (hR (i + 1) (j + 1) (by omega)) (show 0 ≤ x + y - 1 by linarith)
    linarith

end

/-! ### Whole numbers -/

/-- `one` in whole numbers (with cut-off subtraction). -/
def oneN (p a a' b _b' : ℕ) : ℕ := max (p - (a' + a)) (2 * (b - a'))

/-- `two` in whole numbers. -/
def twoN (p a a' b b' : ℕ) : ℕ :=
  max (oneN p a a' b b') (max (max (p - (b' + b)) (2 * (a - b'))) (max (2 * p - (a' + b' + a + b)) (2 * (p - (a' + b')))))

theorem le_sub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  have : (a : ℝ) ≤ ((a - b + b : ℕ) : ℝ) := by exact_mod_cast (by omega)
  push_cast at this; linarith

theorem inc_le {p s T R : ℝ} (h0 : 0 ≤ R) (h1 : T - s ≤ R) (h2 : 2 * (T - p) ≤ R) : inc p s T ≤ R := max_le h0 (max_le h1 h2)

theorem one_le_N (p a a' b b' : ℕ) : one p a a' b b' ≤ (oneN p a a' b b' : ℝ) := by
  have h1 := le_sub p (a' + a)
  have h2 := le_sub b a'
  have m1 : ((p - (a' + a) : ℕ) : ℝ) ≤ (oneN p a a' b b' : ℝ) := by exact_mod_cast le_max_left _ _
  have m2 : ((2 * (b - a') : ℕ) : ℝ) ≤ (oneN p a a' b b' : ℝ) := by exact_mod_cast le_max_right _ _
  push_cast at h1 m2
  exact inc_le (Nat.cast_nonneg _) (by linarith) (by linarith)

theorem two_le_N (p a a' b b' : ℕ) : two p a a' b b' ≤ (twoN p a a' b b' : ℝ) := by
  have h1 := le_sub p (b' + b)
  have h2 := le_sub a b'
  have h3 := le_sub (2 * p) (a' + b' + a + b)
  have h4 := le_sub p (a' + b')
  have m0 : (oneN p a a' b b' : ℝ) ≤ (twoN p a a' b b' : ℝ) := by exact_mod_cast le_max_left _ _
  have m1 : ((p - (b' + b) : ℕ) : ℝ) ≤ (twoN p a a' b b' : ℝ) := by
    exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have m2 : ((2 * (a - b') : ℕ) : ℝ) ≤ (twoN p a a' b b' : ℝ) := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have m3 : ((2 * p - (a' + b' + a + b) : ℕ) : ℝ) ≤ (twoN p a a' b b' : ℝ) := by
    exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have m4 : ((2 * (p - (a' + b')) : ℕ) : ℝ) ≤ (twoN p a a' b b' : ℝ) := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  push_cast at h1 h3 h4 m2 m4
  have p0 : (0 : ℝ) ≤ (twoN p a a' b b' : ℝ) := Nat.cast_nonneg _
  exact max_le ((one_le_N p a a' b b').trans m0) (max_le (inc_le p0 (by linarith) (by linarith)) (inc_le p0 (by linarith) (by linarith)))

end ActivePairs
