import WeightedWinners.Turn

/-!
# From all positions to finitely many: a table and a dual certificate

`n` equally spaced azimuths, mesh `h = π/n`.  Tables with values in units of `10⁻⁷`:
`UpTable r T`: `T k` is at least `|wave r (k h)|` plus the interpolation error, `LowTable L`: `L k` is at most
`low (k h)` minus this error.  `Cert`: numbers `v j`, `R k` with
`T k (j - a) ≤ M j + v j + (…)`, in sum at most `R k`; the total `∑ v + ∑ R` bounds the sum over the grid
of the best of several blockers, for **every** choice of the blockers (weak duality; no order of the
blockers on the circle is needed).
-/

namespace WeightedWinners

open Finset

/-- The step of the grid. -/
noncomputable def hh (n : ℕ) : ℝ := Real.pi / n

structure UpTable (n : ℕ) (r : ℝ) (T : ℤ → ℕ) : Prop where
  per : ∀ k, T (k + n) = T k
  up : ∀ k : ℤ, 10 ^ 7 * (|wave r (k * hh n)| + 0.14 * hh n ^ 2) ≤ T k

structure LowTable (n : ℕ) (L : ℤ → ℕ) : Prop where
  half : ∀ k, L (k + n / 2) = L k
  low : ∀ k : ℤ, (L k : ℝ) ≤ 10 ^ 7 * (low (k * hh n) - 0.14 * hh n ^ 2)

variable {n : ℕ}

lemma hh_pos (hn : 0 < n) : 0 < hh n := by
  unfold hh; have := Real.pi_pos; positivity

/-! ### Interpolation -/

/-- Interpolation from above, for a blocker at `θ`. -/
lemma up_interp (hn : 0 < n) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1.04) {T : ℤ → ℕ} (hT : UpTable n r T) (θ : ℝ) :
    ∃ w : ℝ, w = θ / hh n - ⌊θ / hh n⌋ ∧ 0 ≤ w ∧ w ≤ 1 ∧ ∀ j : ℤ, 10 ^ 7 * |wave r (j * hh n - θ)| ≤
      w * T (j - (⌊θ / hh n⌋ + 1)) + (1 - w) * T (j - ⌊θ / hh n⌋) := by
  have h0 := hh_pos hn
  set h := hh n
  set a := ⌊θ / h⌋
  have f1 : (a : ℝ) ≤ θ / h := Int.floor_le _
  have f2 : θ / h < a + 1 := Int.lt_floor_add_one _
  refine ⟨θ / h - a, rfl, by linarith, by linarith, fun j => ?_⟩
  set w := θ / h - a with hw
  have i := wave_interp r0 r1 (((j - (a + 1) : ℤ) : ℝ) * h) h (1 - w) (by linarith) (by linarith)
  have e1 : ((j - (a + 1) : ℤ) : ℝ) * h + (1 - w) * h = j * h - θ := by
    have : θ = (w + a) * h := by rw [hw]; field_simp; ring
    rw [this]; push_cast; ring
  have e2 : ((j - (a + 1) : ℤ) : ℝ) * h + h = ((j - a : ℤ) : ℝ) * h := by push_cast; ring
  rw [e1, e2, sub_sub_cancel] at i
  have t1 := hT.up (j - (a + 1))
  have t2 := hT.up (j - a)
  have b1 := abs_le.1 i
  set A := wave r (((j - (a + 1) : ℤ) : ℝ) * h)
  set B := wave r (((j - a : ℤ) : ℝ) * h)
  have w0 : 0 ≤ w := by linarith
  have w1 : 0 ≤ 1 - w := by linarith
  have tri : |wave r (j * h - θ)| ≤ w * |A| + (1 - w) * |B| + 0.14 * h ^ 2 := by
    have q1 := mul_le_mul_of_nonneg_left (le_abs_self A) w0
    have q2 := mul_le_mul_of_nonneg_left (neg_abs_le A) w0
    have q3 := mul_le_mul_of_nonneg_left (le_abs_self B) w1
    have q4 := mul_le_mul_of_nonneg_left (neg_abs_le B) w1
    rw [abs_le]; constructor <;> linarith [b1.1, b1.2]
  have m1 := mul_le_mul_of_nonneg_left t1 w0
  have m2 := mul_le_mul_of_nonneg_left t2 w1
  nlinarith

lemma low_per (s : ℝ) : low (s + Real.pi / 2) = low s := by
  unfold low
  have : wave 1 (s + Real.pi / 2 + Real.pi / 2) = - wave 1 s := by
    rw [show s + Real.pi / 2 + Real.pi / 2 = s + Real.pi by ring, wave, wave, Real.cos_add_pi]; ring_nf
  rw [this, abs_neg, max_comm]

lemma low_perz (q : ℤ) (s : ℝ) : low (s + q * (Real.pi / 2)) = low s := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih => rw [← ih, ← low_per (s + (k:ℤ) * (Real.pi / 2))]; push_cast; ring_nf
  | pred k ih =>
    rw [← ih, ← low_per (s + ((-(k:ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2))]; push_cast; ring_nf

lemma low_near {t : ℝ} (h1 : -(Real.pi / 4) ≤ t) (h2 : t ≤ Real.pi / 4) : low t = wave 1 t := by
  have hπ := Real.pi_pos
  have c0 : 0 ≤ Real.cos t := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have cs : Real.sin t ^ 2 ≤ Real.cos t ^ 2 := by
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := 2 * t) (by linarith) (by linarith)
    rw [Real.cos_two_mul] at this
    have := Real.sin_sq_add_cos_sq t
    linarith
  have w0 : 0 ≤ wave 1 t := by unfold wave; positivity
  unfold low
  rw [abs_of_nonneg w0, max_eq_left]
  refine abs_le_of_sq_le_sq ?_ w0
  unfold wave
  rw [Real.cos_add_pi_div_two, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Interpolation from below, for a base at `φ`; `π/4` is a multiple of the step. -/
lemma low_interp {m : ℕ} (hm : 0 < m) (hn : n = 4 * m) {L : ℤ → ℕ} (hL : LowTable n L) (φ : ℝ) :
    ∃ w : ℝ, w = φ / hh n - ⌊φ / hh n⌋ ∧ 0 ≤ w ∧ w ≤ 1 ∧ ∀ j : ℤ, w * L (j - (⌊φ / hh n⌋ + 1)) + (1 - w) * L (j - ⌊φ / hh n⌋) ≤
      10 ^ 7 * low (j * hh n - φ) := by
  have hπ := Real.pi_pos
  have h0 := hh_pos (n := n) (by omega)
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have hmh : (m : ℝ) * hh n = Real.pi / 4 := by unfold hh; rw [hn]; push_cast; field_simp
  set h := hh n
  set a := ⌊φ / h⌋
  have f1 : (a : ℝ) ≤ φ / h := Int.floor_le _
  have f2 : φ / h < a + 1 := Int.lt_floor_add_one _
  refine ⟨φ / h - a, rfl, by linarith, by linarith, fun j => ?_⟩
  set w := φ / h - a with hw
  set k : ℤ := j - (a + 1) with hk
  -- the cell `[k h, (k+1) h]` lies between two corners
  set q : ℤ := (k + m) / (2 * m) with hq
  have m2 : (0:ℤ) < 2 * m := by omega
  have q1 : q * (2 * m) ≤ k + m := Int.ediv_mul_le _ m2.ne'
  have q2 : k + m < (q + 1) * (2 * m) := Int.lt_ediv_add_one_mul_self _ m2
  have q2' : k + m + 1 ≤ (q + 1) * (2 * m) := q2
  have q1r : (q : ℝ) * (2 * m) ≤ k + m := by exact_mod_cast q1
  have q2r : (k : ℝ) + m + 1 ≤ (q + 1) * (2 * m) := by exact_mod_cast q2'
  have b1 : -(Real.pi / 4) ≤ k * h - q * (Real.pi / 2) := by
    have := mul_le_mul_of_nonneg_right q1r h0.le
    have e : (q : ℝ) * (2 * m) * h = q * (Real.pi / 2) := by linear_combination 2 * (q:ℝ) * hmh
    rw [e] at this; linarith
  have b2 : k * h - q * (Real.pi / 2) + h ≤ Real.pi / 4 := by
    have := mul_le_mul_of_nonneg_right q2r h0.le
    have e : ((q : ℝ) + 1) * (2 * m) * h = q * (Real.pi / 2) + Real.pi / 2 := by
      linear_combination 2 * ((q:ℝ) + 1) * hmh
    rw [e] at this; linarith
  set t := k * h - q * (Real.pi / 2) with ht
  have w0 : 0 ≤ w := by linarith
  have w1 : 0 ≤ 1 - w := by linarith
  have i := wave_interp (r := 1) (by norm_num) (by norm_num) t h (1 - w) (by linarith) (by linarith)
  have wh : 0 ≤ (1 - w) * h := mul_nonneg w1 h0.le
  have wh' : (1 - w) * h ≤ h := by nlinarith
  have l0 : low (k * h) = wave 1 t := by
    rw [← low_near b1 (by linarith), ht, ← low_perz q (k * h - q * (Real.pi / 2))]; ring_nf
  have l1 : low (((j - a : ℤ) : ℝ) * h) = wave 1 (t + h) := by
    rw [← low_near (by linarith) b2, ht, ← low_perz q (k * h - q * (Real.pi / 2) + h), hk]
    push_cast; ring_nf
  have l2 : low (j * h - φ) = wave 1 (t + (1 - w) * h) := by
    rw [← low_near (by linarith) (by linarith), ht,
      ← low_perz q (k * h - q * (Real.pi / 2) + (1 - w) * h), hk]
    have : φ = (w + a) * h := by rw [hw]; field_simp; ring
    rw [this]; push_cast; ring_nf
  have t1 := hL.low k
  have t2 := hL.low (j - a)
  rw [l0] at t1; rw [l1] at t2; rw [l2]
  rw [sub_sub_cancel] at i
  have m1 := mul_le_mul_of_nonneg_left t1 w0
  have m2 := mul_le_mul_of_nonneg_left t2 w1
  have := (abs_le.1 i).1
  nlinarith

/-! ### Duality -/

/-- A dual certificate for blockers with the tables `T k`, the blocker `k` at a grid point in `A k`, and a
winner with the least heights `M j`. -/
def Cert {κ : Type} [Fintype κ] (n : ℕ) (T : κ → ℤ → ℕ) (A : κ → Set ℤ) (M : ℤ → ℕ) (K : ℕ) : Prop :=
  ∃ (v : ℤ → ℕ) (R : κ → ℕ), (∀ j, v (j + n) = v j) ∧
    (∀ k, ∀ a ∈ A k, ∑ j ∈ range n, (T k (j - a) - (M j + v j)) ≤ R k) ∧
    ∑ j ∈ range n, v j + ∑ k, R k ≤ n * K

lemma pos_mix {w s : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) {W X Y : ℕ} (h : s ≤ w * X + (1 - w) * Y) :
    max (s - W) 0 ≤ w * ((X - W : ℕ) : ℝ) + (1 - w) * ((Y - W : ℕ) : ℝ) := by
  have c : ∀ X : ℕ, (X : ℝ) - W ≤ ((X - W : ℕ) : ℝ) := fun X => by
    have : X ≤ (X - W) + W := by omega
    rw [sub_le_iff_le_add]; exact_mod_cast this
  have w2 : 0 ≤ 1 - w := by linarith
  refine max_le ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left (c X) w0
  have := mul_le_mul_of_nonneg_left (c Y) w2
  linarith

/-- **Weak duality**: the certificate bounds the sum for all real positions of the blockers. -/
theorem dual {κ : Type} [Fintype κ] (hn : 0 < n) {r : κ → ℝ} (r0 : ∀ k, 0 ≤ r k) (r1 : ∀ k, r k ≤ 1.04)
    {T : κ → ℤ → ℕ} (hT : ∀ k, UpTable n (r k) (T k)) {A : κ → Set ℤ} {M : ℤ → ℕ} {K : ℕ}
    (hc : Cert n T A M K) (θ : κ → ℝ) (hA : ∀ k, ⌊θ k / hh n⌋ ∈ A k ∧ ⌊θ k / hh n⌋ + 1 ∈ A k)
    {B : ℝ → ℝ} (hB : ∀ u, B u ≤ 0 ∨ ∃ k, B u ≤ |wave (r k) (u - θ k)|) :
    ∑ j ∈ range n, max ((10:ℝ) ^ 7 * B (j * hh n) - M j) 0 ≤ (n : ℝ) * K := by
  obtain ⟨v, R, -, h1, h2⟩ := hc
  have one : ∀ k : κ, ∑ j ∈ range n, max ((10:ℝ) ^ 7 * |wave (r k) (j * hh n - θ k)| - ((M j + v j : ℕ) : ℝ)) 0 ≤
      (R k : ℝ) := by
    intro k
    obtain ⟨w, -, w0, w1, hw⟩ := up_interp hn (r0 k) (r1 k) (hT k) (θ k)
    refine (sum_le_sum fun (j : ℕ) _ => pos_mix (W := M j + v j) w0 w1 (hw j)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have a1 : (∑ j ∈ range n, ((T k (j - (⌊θ k / hh n⌋ + 1)) - (M j + v j) : ℕ) : ℝ)) ≤ R k := by
      exact_mod_cast h1 k _ (hA k).2
    have a2 : (∑ j ∈ range n, ((T k (j - ⌊θ k / hh n⌋) - (M j + v j) : ℕ) : ℝ)) ≤ R k := by
      exact_mod_cast h1 k _ (hA k).1
    have := mul_le_mul_of_nonneg_left a1 w0
    have := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 w1)
    linarith
  have h2' : (∑ j ∈ range n, (v j : ℝ)) + ∑ k, (R k : ℝ) ≤ (n : ℝ) * K := by exact_mod_cast h2
  refine le_trans ?_ h2'
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum fun k _ => one k))
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have nn : ∀ k ∈ (univ : Finset κ), 0 ≤ max (10 ^ 7 * |wave (r k) (j * hh n - θ k)| - ((M j + v j : ℕ) : ℝ)) 0 :=
    fun k _ => le_max_right _ _
  have s0 := sum_nonneg nn
  refine max_le ?_ (by positivity)
  rcases hB (j * hh n) with h | ⟨k, h⟩
  · have : (0:ℝ) ≤ M j := by positivity
    have : (0:ℝ) ≤ v j := by positivity
    linarith
  · have := single_le_sum nn (mem_univ k)
    have := le_max_left (10 ^ 7 * |wave (r k) (j * hh n - θ k)| - ((M j + v j : ℕ) : ℝ)) 0
    push_cast at *
    linarith

/-- Two fractional parts, coupled: the pair `(1,0)` occurs only for `x < y`, `(0,1)` only for `y < x`. -/
lemma couple {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    ∃ p q r s : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ p + q = y ∧ p + r = x ∧ r + s = 1 - y ∧ q + s = 1 - x ∧
      (q = 0 ∨ x < y) ∧ (r = 0 ∨ y < x) := by
  rcases lt_trichotomy x y with h | h | h
  · exact ⟨x, y - x, 0, 1 - y, x0, by linarith, le_rfl, by linarith, by ring, by ring, by ring, by ring, Or.inr h, Or.inl rfl⟩
  · subst h
    exact ⟨x, 0, 0, 1 - x, x0, le_rfl, le_rfl, by linarith, by ring, by ring, by ring, by ring, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨y, 0, x - y, 1 - x, y0, le_rfl, by linarith, by linarith, by ring, by ring, by ring, by ring, Or.inl rfl, Or.inr h⟩

/-- **One base.**  The grid points of the base and of each blocker are coupled, so that only the two
integers next to `(θ k - φ)/h` occur as distances: `D k` contains them. -/
theorem grid_one {κ : Type} [Fintype κ] {m : ℕ} (hm : 0 < m) (hn : n = 4 * m) {r : κ → ℝ} (r0 : ∀ k, 0 ≤ r k)
    (r1 : ∀ k, r k ≤ 1.04) {T : κ → ℤ → ℕ} (hT : ∀ k, UpTable n (r k) (T k)) {L : ℤ → ℕ} (hL : LowTable n L)
    {D : κ → Set ℤ} {K : ℕ} (θ : κ → ℝ) (φ : ℝ)
    (hc : ∀ b, Cert n T (fun k => {a | a - b ∈ D k}) (fun j => L (j - b)) K)
    (hD : ∀ k (i : ℤ), (θ k - φ) / hh n - 1 < i → i < (θ k - φ) / hh n + 1 → i ∈ D k)
    {B : ℝ → ℝ} (hB : ∀ u, B u ≤ 0 ∨ ∃ k, B u ≤ |wave (r k) (u - θ k)|) :
    ∑ j ∈ range n, (10:ℝ) ^ 7 * max (B (j * hh n) - low (j * hh n - φ)) 0 ≤ (n : ℝ) * K := by
  obtain ⟨x, hx, x0, x1, hw⟩ := low_interp hm hn hL φ
  obtain ⟨v, R, -, h1, h2⟩ := hc (⌊φ / hh n⌋ + 1)
  obtain ⟨v', R', -, h1', h2'⟩ := hc ⌊φ / hh n⌋
  have x2 : 0 ≤ 1 - x := by linarith
  have low0 : ∀ s, 0 ≤ low s := fun s => (abs_nonneg _).trans (le_max_left _ _)
  -- one blocker
  have one : ∀ k : κ, ∃ Z : ℕ → ℝ, (∀ j, 0 ≤ Z j) ∧
      (∀ j : ℕ, 10 ^ 7 * |wave (r k) (j * hh n - θ k)| - 10 ^ 7 * low (j * hh n - φ) ≤
        x * v j + (1 - x) * v' j + Z j) ∧ ∑ j ∈ range n, Z j ≤ x * R k + (1 - x) * R' k := by
    intro k
    obtain ⟨y, hy, y0, y1, hz⟩ := up_interp (by omega) (r0 k) (r1 k) (hT k) (θ k)
    obtain ⟨p, q, r, s, p0, q0, r0', s0, e1, e2, e3, e4, hq, hr⟩ := couple x0 x1 y0 y1
    set a := ⌊θ k / hh n⌋
    set b := ⌊φ / hh n⌋
    have δ : (θ k - φ) / hh n = a + y - (b + x) := by rw [hy, hx]; ring
    have dD := hD k
    rw [δ] at dD
    let z : ℤ → ℤ → (ℤ → ℕ) → ℕ → ℕ := fun a b v j => T k (j - a) - (L (j - b) + v j)
    have cz : ∀ a b v (j : ℕ), (T k (j - a) : ℝ) - L (j - b) ≤ v j + z a b v j := fun a b v j => by
      have : T k (j - a) ≤ z a b v j + (L (j - b) + v j) := by simp only [z]; omega
      have : (T k (j - a) : ℝ) ≤ z a b v j + (L (j - b) + v j) := by exact_mod_cast this
      linarith
    have sz : ∀ a, a - (b + 1) ∈ D k → ∑ j ∈ range n, (z a (b + 1) v j : ℝ) ≤ R k := fun a ha => by
      exact_mod_cast h1 k a ha
    have sz' : ∀ a, a - b ∈ D k → ∑ j ∈ range n, (z a b v' j : ℝ) ≤ R' k := fun a ha => by
      exact_mod_cast h1' k a ha
    have m11 : p * ∑ j ∈ range n, (z (a + 1) (b + 1) v j : ℝ) ≤ p * R k := by
      rcases p0.eq_or_lt with h | h
      · rw [← h]; simp
      · refine mul_le_mul_of_nonneg_left (sz _ (dD _ ?_ ?_)) p0 <;> push_cast <;> linarith
    have m01 : r * ∑ j ∈ range n, (z a (b + 1) v j : ℝ) ≤ r * R k := by
      rcases hr with h | h
      · rw [h]; simp
      · refine mul_le_mul_of_nonneg_left (sz _ (dD _ ?_ ?_)) r0' <;> push_cast <;> linarith
    have m10 : q * ∑ j ∈ range n, (z (a + 1) b v' j : ℝ) ≤ q * R' k := by
      rcases hq with h | h
      · rw [h]; simp
      · refine mul_le_mul_of_nonneg_left (sz' _ (dD _ ?_ ?_)) q0 <;> push_cast <;> linarith
    have m00 : s * ∑ j ∈ range n, (z a b v' j : ℝ) ≤ s * R' k := by
      rcases s0.eq_or_lt with h | h
      · rw [← h]; simp
      · refine mul_le_mul_of_nonneg_left (sz' _ (dD _ ?_ ?_)) s0 <;> push_cast <;> linarith
    refine ⟨fun j => p * z (a + 1) (b + 1) v j + r * z a (b + 1) v j + q * z (a + 1) b v' j + s * z a b v' j,
      fun j => by positivity, fun j => ?_, ?_⟩
    · have t1 := hz j
      have t2 := hw j
      push_cast at t1 t2
      have c1 := mul_le_mul_of_nonneg_left (cz (a + 1) (b + 1) v j) p0
      have c2 := mul_le_mul_of_nonneg_left (cz a (b + 1) v j) r0'
      have c3 := mul_le_mul_of_nonneg_left (cz (a + 1) b v' j) q0
      have c4 := mul_le_mul_of_nonneg_left (cz a b v' j) s0
      rw [← e1, show 1 - (p + q) = r + s by linarith] at t1
      rw [← e2, show 1 - (p + r) = q + s by linarith] at t2 ⊢
      linarith
    · simp only [sum_add_distrib, ← mul_sum]
      have f1 : x * (R k : ℝ) = p * R k + r * R k := by rw [← e2]; ring
      have f2 : (1 - x) * (R' k : ℝ) = q * R' k + s * R' k := by rw [← e4]; ring
      linarith
  choose Z Z0 Z1 Z2 using one
  have g : ∀ j ∈ range n, 10 ^ 7 * max (B (j * hh n) - low (j * hh n - φ)) 0 ≤
      x * v j + (1 - x) * v' j + ∑ k, Z k j := by
    intro j _
    have nn : ∀ k ∈ (univ : Finset κ), 0 ≤ Z k j := fun k _ => Z0 k j
    have s0 := sum_nonneg nn
    have v0 : 0 ≤ x * (v j : ℝ) + (1 - x) * v' j := by positivity
    rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]
    refine max_le ?_ (by linarith)
    rcases hB (j * hh n) with h | ⟨k, h⟩
    · have := low0 (j * hh n - φ); linarith
    · have := single_le_sum nn (mem_univ k)
      have := Z1 k j
      linarith
  refine (sum_le_sum g).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  have s1 := sum_le_sum fun k (_ : k ∈ (univ : Finset κ)) => Z2 k
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at s1
  have g1 : (∑ j ∈ range n, (v j : ℝ)) + ∑ k, (R k : ℝ) ≤ (n : ℝ) * K := by exact_mod_cast h2
  have g2 : (∑ j ∈ range n, (v' j : ℝ)) + ∑ k, (R' k : ℝ) ≤ (n : ℝ) * K := by exact_mod_cast h2'
  have := mul_le_mul_of_nonneg_left g1 x0
  have := mul_le_mul_of_nonneg_left g2 x2
  linarith

/-- Two bases. -/
theorem grid_two {κ : Type} [Fintype κ] {m : ℕ} (hm : 0 < m) (hn : n = 4 * m) {r : κ → ℝ} (r0 : ∀ k, 0 ≤ r k)
    (r1 : ∀ k, r k ≤ 1.04) {T : κ → ℤ → ℕ} (hT : ∀ k, UpTable n (r k) (T k)) {L : ℤ → ℕ} (hL : LowTable n L)
    {K : ℕ} (hc : ∀ b₁ b₂ : ℤ, Cert n T (fun _ => Set.univ) (fun j => min (L (j - b₁)) (L (j - b₂))) K)
    (θ : κ → ℝ) (φ₁ φ₂ : ℝ) {B : ℝ → ℝ} (hB : ∀ u, B u ≤ 0 ∨ ∃ k, B u ≤ |wave (r k) (u - θ k)|) :
    ∑ j ∈ range n, (10:ℝ) ^ 7 * max (B (j * hh n) - min (low (j * hh n - φ₁)) (low (j * hh n - φ₂))) 0 ≤
      (n : ℝ) * K := by
  obtain ⟨w, -, w0, w1, hw⟩ := low_interp hm hn hL φ₁
  obtain ⟨z, -, z0, z1, hz⟩ := low_interp hm hn hL φ₂
  have w2 : 0 ≤ 1 - w := by linarith
  have z2 : 0 ≤ 1 - z := by linarith
  have d := fun b₁ b₂ => dual (by omega) r0 r1 hT (hc b₁ b₂) θ (fun k => ⟨trivial, trivial⟩) hB
  set a := ⌊φ₁ / hh n⌋
  set b := ⌊φ₂ / hh n⌋
  set Q : ℤ → ℤ → ℕ → ℝ := fun b₁ b₂ j =>
    max (10 ^ 7 * B (j * hh n) - ((min (L (j - b₁)) (L (j - b₂)) : ℕ) : ℝ)) 0 with hQ
  have : ∀ j ∈ range n, 10 ^ 7 * max (B (j * hh n) - min (low (j * hh n - φ₁)) (low (j * hh n - φ₂))) 0 ≤
      w * z * Q (a + 1) (b + 1) j + w * (1 - z) * Q (a + 1) b j +
      (1 - w) * z * Q a (b + 1) j + (1 - w) * (1 - z) * Q a b j := by
    intro j _
    have h := hw j
    have h' := hz j
    push_cast at h h'
    have q0 : ∀ b₁ b₂, 0 ≤ Q b₁ b₂ j := fun _ _ => le_max_right _ _
    rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]
    refine max_le ?_ (by have := q0 (a+1) (b+1); have := q0 (a+1) b; have := q0 a (b+1); have := q0 a b; positivity)
    have g1 : ∀ b₁ b₂, 10 ^ 7 * B (j * hh n) - L (j - b₁) ≤ Q b₁ b₂ j := fun b₁ b₂ => by
      refine le_trans ?_ (le_max_left _ _)
      have : ((min (L (j - b₁)) (L (j - b₂)) : ℕ) : ℝ) ≤ L (j - b₁) := by exact_mod_cast min_le_left _ _
      linarith
    have g2 : ∀ b₁ b₂, 10 ^ 7 * B (j * hh n) - L (j - b₂) ≤ Q b₁ b₂ j := fun b₁ b₂ => by
      refine le_trans ?_ (le_max_left _ _)
      have : ((min (L (j - b₁)) (L (j - b₂)) : ℕ) : ℝ) ≤ L (j - b₂) := by exact_mod_cast min_le_right _ _
      linarith
    have c1 := mul_nonneg w0 z0
    have c2 := mul_nonneg w0 z2
    have c3 := mul_nonneg w2 z0
    have c4 := mul_nonneg w2 z2
    rcases min_choice (low (j * hh n - φ₁)) (low (j * hh n - φ₂)) with e | e <;> rw [e]
    · have x1 := mul_le_mul_of_nonneg_left (g1 (a+1) (b+1)) c1
      have x2 := mul_le_mul_of_nonneg_left (g1 (a+1) b) c2
      have x3 := mul_le_mul_of_nonneg_left (g1 a (b+1)) c3
      have x4 := mul_le_mul_of_nonneg_left (g1 a b) c4
      linarith
    · have x1 := mul_le_mul_of_nonneg_left (g2 (a+1) (b+1)) c1
      have x2 := mul_le_mul_of_nonneg_left (g2 (a+1) b) c2
      have x3 := mul_le_mul_of_nonneg_left (g2 a (b+1)) c3
      have x4 := mul_le_mul_of_nonneg_left (g2 a b) c4
      linarith
  refine (sum_le_sum this).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have x1 := mul_le_mul_of_nonneg_left (d (a+1) (b+1)) (mul_nonneg w0 z0)
  have x2 := mul_le_mul_of_nonneg_left (d (a+1) b) (mul_nonneg w0 z2)
  have x3 := mul_le_mul_of_nonneg_left (d a (b+1)) (mul_nonneg w2 z0)
  have x4 := mul_le_mul_of_nonneg_left (d a b) (mul_nonneg w2 z2)
  simp only [hQ]
  linarith

/-! ### Moving a certificate -/

lemma sum_shift {f : ℤ → ℕ} (per : ∀ j, f (j + n) = f j) (b : ℤ) :
    ∑ j ∈ range n, f (j + b) = ∑ j ∈ range n, f j := by
  have one : ∀ b : ℤ, ∑ j ∈ range n, f (j + (b + 1)) = ∑ j ∈ range n, f (j + b) := by
    intro b
    have h1 := sum_range_succ (fun j : ℕ => f (j + b)) n
    have h2 := sum_range_succ' (fun j : ℕ => f (j + b)) n
    rw [h1] at h2
    have e : f ((n:ℤ) + b) = f (((0:ℕ):ℤ) + b) := by rw [add_comm, per]; simp
    rw [e] at h2
    have := Nat.add_right_cancel h2
    rw [this]
    refine sum_congr rfl fun j _ => by push_cast; ring_nf
  induction b using Int.induction_on with
  | zero => simp
  | succ k ih => rw [one, ih]
  | pred k ih => rw [← ih, ← one, sub_add_cancel]

lemma Cert.shift {κ : Type} [Fintype κ] {T : κ → ℤ → ℕ} (hT : ∀ k j, T k (j + n) = T k j) {A : κ → Set ℤ}
    {M : ℤ → ℕ} (hM : ∀ j, M (j + n) = M j) {K : ℕ} (hc : Cert n T A M K) (b : ℤ) :
    Cert n T (fun k => {a | a - b ∈ A k}) (fun j => M (j - b)) K := by
  obtain ⟨v, R, pv, h1, h2⟩ := hc
  refine ⟨fun j => v (j - b), R, fun j => ?_, fun k a ha => ?_, ?_⟩
  · show v (j + n - b) = v (j - b)
    rw [← pv (j - b)]; ring_nf
  · refine le_trans (le_of_eq ?_) (h1 k _ ha)
    have := sum_shift (n := n) (f := fun j => T k (j - (a - b)) - (M j + v j)) (fun j => ?_) (-b)
    · rw [← this]
      refine sum_congr rfl fun j _ => ?_
      ring_nf
    · rw [hM, pv, show j + n - (a - b) = j - (a - b) + n by ring, hT]
  · have := sum_shift (n := n) pv (-b)
    simp only [← sub_eq_add_neg] at this
    rwa [this]

end WeightedWinners
