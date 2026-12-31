import SixPaths.Space

/-! # Section 2: octants in a fixed cyclic order never close up -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings SixPaths

namespace PathsGenerate

/-- The size of the coordinate `j` of `u` in the axes `f` (scaled to unit length). -/
noncomputable def size (f : Fin 3 → E) (u : E) (j : Fin 3) : ℝ := |⟪u, f j⟫_ℝ| / ‖f j‖

/-- The coordinate in which the octants `a ≠ b` (up to sign) differ, the two others having the same relative sign.
(For `a = b` the value has no meaning.) -/
def slot (a b : Fin 4) : Fin 3 := ![0, 1, 0, 2] (Fin.ofNat 4 (a.1 ^^^ b.1))

/-- `u` has no zero coordinate in the axes `f`. -/
def Off (f : Fin 3 → E) (u : E) : Prop := ∀ j, ⟪u, f j⟫_ℝ ≠ 0

variable {f : Fin 3 → E} {u w : E}

theorem size_pos (hf : IsAxes f) (hu : Off f u) (j : Fin 3) : 0 < size f u j :=
  div_pos (abs_pos.2 (hu j)) (norm_pos_iff.2 (hf.ne_zero j))

/-- Three numbers with sum zero, the first of the other sign than both others. -/
theorem abs_sum {p q r : ℝ} (h : p + q + r = 0) (h1 : p * q < 0) (h2 : p * r < 0) : |p| = |q| + |r| := by
  rcases lt_trichotomy p 0 with c | c | c
  · have a := pos_of_mul_neg_right h1 c.le
    have b := pos_of_mul_neg_right h2 c.le
    rw [abs_of_neg c, abs_of_pos a, abs_of_pos b]; linarith
  · simp [c] at h1
  · have a := neg_of_mul_neg_right h1 c.le
    have b := neg_of_mul_neg_right h2 c.le
    rw [abs_of_pos c, abs_of_neg a, abs_of_neg b]; linarith

/-- The signs behind the octant. -/
theorem octant_sign (u : E) : (0 < ⟪u, f 0⟫_ℝ * ⟪u, f 2⟫_ℝ ↔ octant f u = 0 ∨ octant f u = 1) ∧
    (0 < ⟪u, f 1⟫_ℝ * ⟪u, f 2⟫_ℝ ↔ octant f u = 0 ∨ octant f u = 2) := by
  unfold octant
  split_ifs with h1 h2 h2 <;> simp [h1, h2]

/-- **A right angle between two octants**: in the coordinate where they differ, the product is as large as both other products together. -/
theorem opposite (hf : IsAxes f) (hu : Off f u) (hw : Off f w) (o : ⟪u, w⟫_ℝ = 0) {s t : Fin 3} (hs : s ≠ slot (octant f u) (octant f w))
    (ht : t ≠ slot (octant f u) (octant f w)) (hst : s ≠ t) :
    size f u (slot (octant f u) (octant f w)) * size f w (slot (octant f u) (octant f w)) =
      size f u s * size f w s + size f u t * size f w t := by
  have ne := octant_ne hf hu hw o
  obtain ⟨u1, u2⟩ := octant_sign (f := f) u
  obtain ⟨w1, w2⟩ := octant_sign (f := f) w
  -- the three products
  let p := fun j => ⟪u, f j⟫_ℝ * ⟪w, f j⟫_ℝ / ⟪f j, f j⟫_ℝ
  have q := fun i => real_inner_self_pos.2 (hf.ne_zero i)
  have sum : p 0 + p 1 + p 2 = 0 := by rw [← o, inner_axes hf, Fin.sum_univ_three]
  have sz : ∀ j, size f u j * size f w j = |p j| := fun j => by
    simp only [size, p, abs_div, abs_mul, real_inner_self_eq_norm_sq, abs_pow, abs_norm]
    field_simp
  have p0 : ∀ j, p j ≠ 0 := fun j => div_ne_zero (mul_ne_zero (hu j) (hw j)) (q j).ne'
  -- signs of the products of two
  have sg : ∀ i j, p i * p j = (⟪u, f i⟫_ℝ * ⟪u, f j⟫_ℝ) * (⟪w, f i⟫_ℝ * ⟪w, f j⟫_ℝ) / (⟪f i, f i⟫_ℝ * ⟪f j, f j⟫_ℝ) := fun i j => by
    have := (q i).ne'; have := (q j).ne'
    simp only [p]; field_simp
  have pos : ∀ i j, 0 < (⟪u, f i⟫_ℝ * ⟪u, f j⟫_ℝ) * (⟪w, f i⟫_ℝ * ⟪w, f j⟫_ℝ) → 0 < p i * p j := fun i j h => by
    rw [sg]; exact div_pos h (mul_pos (q i) (q j))
  have neg : ∀ i j, (⟪u, f i⟫_ℝ * ⟪u, f j⟫_ℝ) * (⟪w, f i⟫_ℝ * ⟪w, f j⟫_ℝ) < 0 → p i * p j < 0 := fun i j h => by
    rw [sg]; exact div_neg_of_neg_of_pos h (mul_pos (q i) (q j))
  have nu := fun i j => mul_ne_zero (hu i) (hu j)
  have nw := fun i j => mul_ne_zero (hw i) (hw j)
  -- `0, 2` agree or not, `1, 2` agree or not
  have A : (0 < p 0 * p 2 ↔ ((octant f u = 0 ∨ octant f u = 1) ↔ (octant f w = 0 ∨ octant f w = 1))) := by
    rw [← u1, ← w1]
    rcases (nu 0 2).lt_or_gt with a | a <;> rcases (nw 0 2).lt_or_gt with b | b
    · simp [pos _ _ (mul_pos_of_neg_of_neg a b), a.not_gt, b.not_gt]
    · simp [(neg _ _ (mul_neg_of_neg_of_pos a b)).not_gt, a.not_gt, b]
    · simp [(neg _ _ (mul_neg_of_pos_of_neg a b)).not_gt, a, b.not_gt]
    · simp [pos _ _ (mul_pos a b), a, b]
  have B : (0 < p 1 * p 2 ↔ ((octant f u = 0 ∨ octant f u = 2) ↔ (octant f w = 0 ∨ octant f w = 2))) := by
    rw [← u2, ← w2]
    rcases (nu 1 2).lt_or_gt with a | a <;> rcases (nw 1 2).lt_or_gt with b | b
    · simp [pos _ _ (mul_pos_of_neg_of_neg a b), a.not_gt, b.not_gt]
    · simp [(neg _ _ (mul_neg_of_neg_of_pos a b)).not_gt, a.not_gt, b]
    · simp [(neg _ _ (mul_neg_of_pos_of_neg a b)).not_gt, a, b.not_gt]
    · simp [pos _ _ (mul_pos a b), a, b]
  -- the one coordinate that has the other sign
  have key : ∀ r, r = slot (octant f u) (octant f w) → ∀ j, j ≠ r → p r * p j < 0 := by
    have tab : ∀ x y : Fin 4, x ≠ y →
        (slot x y = 0 ∧ ¬((x = 0 ∨ x = 1) ↔ (y = 0 ∨ y = 1)) ∧ ((x = 0 ∨ x = 2) ↔ (y = 0 ∨ y = 2))) ∨
        (slot x y = 1 ∧ ((x = 0 ∨ x = 1) ↔ (y = 0 ∨ y = 1)) ∧ ¬((x = 0 ∨ x = 2) ↔ (y = 0 ∨ y = 2))) ∨
        (slot x y = 2 ∧ ¬((x = 0 ∨ x = 1) ↔ (y = 0 ∨ y = 1)) ∧ ¬((x = 0 ∨ x = 2) ↔ (y = 0 ∨ y = 2))) := by decide
    have n02 := mul_ne_zero (p0 0) (p0 2)
    have n12 := mul_ne_zero (p0 1) (p0 2)
    have sq : ∀ j, 0 < p j * p j := fun j => mul_self_pos.2 (p0 j)
    rintro r rfl j hj
    rcases tab _ _ ne with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ <;> rw [e] at hj ⊢ <;> rw [← A] at h1 <;> rw [← B] at h2
    · have h1 := lt_of_le_of_ne (not_lt.1 h1) n02
      have : p 0 * p 1 < 0 := by
        have h := mul_neg_of_neg_of_pos h1 h2
        nlinarith [sq 2, show p 0 * p 2 * (p 1 * p 2) = (p 0 * p 1) * (p 2 * p 2) by ring]
      fin_cases j; exacts [(hj rfl).elim, this, h1]
    · have h2 := lt_of_le_of_ne (not_lt.1 h2) n12
      have : p 1 * p 0 < 0 := by
        have h := mul_neg_of_pos_of_neg h1 h2
        nlinarith [sq 2, show p 0 * p 2 * (p 1 * p 2) = (p 1 * p 0) * (p 2 * p 2) by ring]
      fin_cases j; exacts [this, (hj rfl).elim, h2]
    · have h1 := lt_of_le_of_ne (not_lt.1 h1) n02
      have h2 := lt_of_le_of_ne (not_lt.1 h2) n12
      fin_cases j; exacts [(mul_comm _ _).trans_lt h1, (mul_comm _ _).trans_lt h2, (hj rfl).elim]
  rw [sz, sz, sz]
  refine abs_sum ?_ (key _ rfl s hs) (key _ rfl t ht)
  rw [← sum]
  generalize slot (octant f u) (octant f w) = r at hs ht
  revert hs ht hst
  fin_cases r <;> fin_cases s <;> fin_cases t <;> intro hs ht hst <;> first | exact (hs rfl).elim | exact (ht rfl).elim | exact (hst rfl).elim | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; done) | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)

/-- So the product in this coordinate is larger than each other product. -/
theorem opposite_gt (hf : IsAxes f) (hu : Off f u) (hw : Off f w) (o : ⟪u, w⟫_ℝ = 0) {s : Fin 3} (hs : s ≠ slot (octant f u) (octant f w)) :
    size f u s * size f w s < size f u (slot (octant f u) (octant f w)) * size f w (slot (octant f u) (octant f w)) := by
  obtain ⟨t, h1, h2⟩ : ∃ t, t ≠ slot (octant f u) (octant f w) ∧ s ≠ t := by
    generalize slot (octant f u) (octant f w) = r at hs
    revert r s; decide
  rw [opposite hf hu hw o hs h1 h2]
  linarith [mul_pos (size_pos hf hu t) (size_pos hf hw t)]

/-- The quantity that decreases along the cyclic order `d` of the octants, for a vector in the octant `d i`: the tangent of the azimuth about the
right pole, counted in each quadrant from its end. -/
noncomputable def pot (f : Fin 3 → E) (d : Fin 4 → Fin 4) (i : Fin 4) (u : E) : ℝ := size f u (slot (d i) (d (i + 1))) / size f u (slot (d i) (d (i - 1)))

/-- **One step in the cyclic order `d`** at a right angle makes `pot` smaller. -/
theorem pot_lt (hf : IsAxes f) {d : Fin 4 → Fin 4} (hd : Function.Injective d) (hu : Off f u) (hw : Off f w) (o : ⟪u, w⟫_ℝ = 0) {i : Fin 4}
    (h1 : octant f u = d i) (h2 : octant f w = d (i + 1)) : pot f d (i + 1) w < pot f d i u := by
  have tab : ∀ x y z t : Fin 4, x ≠ y → x ≠ z → x ≠ t → y ≠ z → y ≠ t → z ≠ t → slot x y = slot y x ∧ slot y z = slot x t ∧ slot x t ≠ slot x y := by decide
  have e : ∀ i : Fin 4, i ≠ i + 1 ∧ i ≠ i + 1 + 1 ∧ i ≠ i - 1 ∧ i + 1 ≠ i + 1 + 1 ∧ i + 1 ≠ i - 1 ∧ i + 1 + 1 ≠ i - 1 ∧ i + 1 - 1 = i := by decide
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e i
  obtain ⟨t1, t2, t3⟩ := tab (d i) (d (i + 1)) (d (i + 1 + 1)) (d (i - 1)) (hd.ne e1) (hd.ne e2) (hd.ne e3) (hd.ne e4) (hd.ne e5) (hd.ne e6)
  have g := opposite_gt hf hu hw o (s := slot (d i) (d (i - 1))) (by rw [h1, h2]; exact t3)
  rw [h1, h2] at g
  unfold pot
  rw [e7, ← t1, t2, div_lt_div_iff₀ (size_pos hf hw _) (size_pos hf hu _)]
  linarith

/-- **No finite set closed under steps**: in a nonempty finite set of vectors some member has no neighbour in the next octant. -/
theorem exists_last (hf : IsAxes f) {d : Fin 4 → Fin 4} (hd : Function.Injective d) {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (x : ι → E) (o : ι → Fin 4)
    (h0 : ∀ i ∈ S, Off f (x i) ∧ octant f (x i) = d (o i)) : ∃ i ∈ S, ∀ j ∈ S, ⟪x i, x j⟫_ℝ = 0 → o j ≠ o i + 1 := by
  obtain ⟨i, hi, h⟩ := S.exists_min_image (fun i => pot f d (o i) (x i)) hS
  refine ⟨i, hi, fun j hj oj e => ?_⟩
  have := pot_lt hf hd (h0 i hi).1 (h0 j hj).1 oj (h0 i hi).2 (e ▸ (h0 j hj).2)
  have := h j hj
  rw [e] at this
  linarith

/-- **No closed walk follows the four octants in a fixed cyclic order.** -/
theorem no_cyclic (hf : IsAxes f) {d : Fin 4 → Fin 4} (hd : Function.Injective d) {m : ℕ} (hm : 0 < m) (x : ℕ → E) (o : ℕ → Fin 4)
    (h0 : ∀ i, Off f (x i) ∧ octant f (x i) = d (o i)) (h1 : ∀ i, o (i + 1) = o i + 1) (h2 : ∀ i < m, ⟪x i, x (i + 1)⟫_ℝ = 0) (h3 : x m = x 0) : False := by
  have key : ∀ i, i ≤ m → 0 < i → pot f d (o i) (x i) < pot f d (o 0) (x 0) := by
    intro i
    induction i with
    | zero => intro _ h; omega
    | succ i ih =>
      intro hi _
      have st := pot_lt hf hd (h0 i).1 (h0 (i + 1)).1 (h2 i (by omega)) (h0 i).2 (h1 i ▸ (h0 (i + 1)).2)
      rw [← h1] at st
      rcases Nat.eq_zero_or_pos i with rfl | c
      · exact st
      · exact st.trans (ih (by omega) c)
  have e : o m = o 0 := hd (by rw [← (h0 m).2, ← (h0 0).2, h3])
  have := key m le_rfl hm
  rw [e, h3] at this
  exact lt_irrefl _ this

/-- The labelling by the octants of a frame. -/
noncomputable def coloring {f : Fin 3 → E} (hf : IsAxes f) {V : Type} {x : V → E} (h : ∀ v, Off f (x v)) : (orthGraph x).Coloring (Fin 4) :=
  SimpleGraph.Coloring.mk (fun v => octant f (x v)) fun {v w} o => octant_ne hf (h v) (h w) o.2

end PathsGenerate
