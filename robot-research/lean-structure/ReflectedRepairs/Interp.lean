import ReflectedRepairs.Azimuth
import WeightedWinners.Check

/-!
# Tables on a grid of azimuths

Mesh `h = π/n`, values in units of `10⁻⁷`.  `Upper n f T`: on every cell the chord of the table `T` lies above `f`;
`Lower n f L`: below.  `upper_wave`, `lower_low`: tables for the height at which a ray is beaten and for the least height
at which a base is won.  Rounding all azimuths of a position to the grid, up or down at random with the fractional parts
as probabilities, reduces the mean over the grid to positions on the grid: `grid_three`, `grid_pair`.
-/

namespace ReflectedRepairs

open Finset WeightedWinners

variable {n : ℕ}

structure Upper (n : ℕ) (f : ℝ → ℝ) (T : ℤ → ℕ) : Prop where
  per : ∀ k, T (k + n) = T k
  up : ∀ (k : ℤ) (w : ℝ), 0 ≤ w → w ≤ 1 → 10 ^ 7 * f ((k + w) * hh n) ≤ (1 - w) * T k + w * T (k + 1)

structure Lower (n : ℕ) (f : ℝ → ℝ) (L : ℤ → ℕ) : Prop where
  per : ∀ k, L (k + n) = L k
  low : ∀ (k : ℤ) (w : ℝ), 0 ≤ w → w ≤ 1 → (1 - w) * L k + w * L (k + 1) ≤ 10 ^ 7 * f ((k + w) * hh n)

/-- The value at `y + j` of the broken line of a table. -/
noncomputable def pl (T : ℤ → ℕ) (y : ℝ) (j : ℕ) : ℝ :=
  (1 - Int.fract y) * T (j + ⌊y⌋) + Int.fract y * T (j + ⌊y⌋ + 1)

lemma pl_arg (hn : 0 < n) (u φ : ℝ) (j : ℕ) :
    u + j * (Real.pi / n) - φ = (((j + ⌊(u - φ) / hh n⌋ : ℤ) : ℝ) + Int.fract ((u - φ) / hh n)) * hh n := by
  have h0 := hh_pos hn
  have := Int.floor_add_fract ((u - φ) / hh n)
  push_cast
  rw [add_assoc, this, add_mul, div_mul_cancel₀ _ h0.ne']; unfold hh; ring

lemma Upper.le (hn : 0 < n) {f : ℝ → ℝ} {T : ℤ → ℕ} (h : Upper n f T) (u φ : ℝ) (j : ℕ) :
    10 ^ 7 * f (u + j * (Real.pi / n) - φ) ≤ pl T ((u - φ) / hh n) j := by
  rw [pl_arg hn]
  exact h.up _ _ (Int.fract_nonneg _) (Int.fract_lt_one _).le

lemma Lower.le (hn : 0 < n) {f : ℝ → ℝ} {T : ℤ → ℕ} (h : Lower n f T) (u φ : ℝ) (j : ℕ) :
    pl T ((u - φ) / hh n) j ≤ 10 ^ 7 * f (u + j * (Real.pi / n) - φ) := by
  rw [pl_arg hn]
  exact h.low _ _ (Int.fract_nonneg _) (Int.fract_lt_one _).le

/-! ### Chords -/

/-- A function with second derivative at least `-C` on an interval lies at most `C h²/8` above its chord. -/
lemma chord {f f' f'' : ℝ → ℝ} {C a h w : ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (h0 : 0 ≤ h) (C0 : 0 ≤ C) (hC : ∀ x, a ≤ x → x ≤ a + h → -C ≤ f'' x)
    (w0 : 0 ≤ w) (w1 : w ≤ 1) : f (a + w * h) ≤ (1 - w) * f a + w * f (a + h) + C / 8 * h ^ 2 := by
  have conv : ConvexOn ℝ (Set.Icc a (a + h)) fun x => C / 2 * x ^ 2 + f x := by
    have d1 : ∀ x, HasDerivAt (fun x => C / 2 * x ^ 2 + f x) (C * x + f' x) x := fun x => by
      refine (((hasDerivAt_pow 2 x).const_mul (C / 2)).add (h1 x)).congr_deriv ?_
      push_cast; ring
    have d2 : ∀ x, HasDerivAt (fun x => C * x + f' x) (C + f'' x) x := fun x => by
      refine (((hasDerivAt_id x).const_mul C).add (h2 x)).congr_deriv ?_
      ring
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x _ => (d1 x).continuousAt.continuousWithinAt) (fun x _ => (d1 x).hasDerivWithinAt)
      (fun x _ => (d2 x).hasDerivWithinAt) fun x hx => ?_
    have hx := interior_subset hx
    linarith [hC x hx.1 hx.2]
  have := conv.2 (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith)) (sub_nonneg.2 w1) w0 (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1 - w) * a + w * (a + h) = a + w * h by ring] at this
  have q : C / 2 * (w * (1 - w)) * h ^ 2 ≤ C / 8 * h ^ 2 := by
    have : w * (1 - w) ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
    nlinarith [mul_nonneg C0 (sq_nonneg h), mul_le_mul_of_nonneg_left this (mul_nonneg C0 (sq_nonneg h))]
  nlinarith

/-- **The table for a blocker**, with an error `e k ≥ C h²/8` at each grid point, `C` a bound for the second derivative
in the two cells at this point. -/
theorem upper_wave (hn : 0 < n) {T : ℤ → ℕ} (per : ∀ k, T (k + n) = T k) {C : ℤ → ℝ} (C0 : ∀ k, 0 ≤ C k)
    (hC : ∀ (k : ℤ) s, |s - k * hh n| ≤ hh n → |wave'' 1 s| ≤ C k)
    (hT : ∀ k : ℤ, 10 ^ 7 * (|wave 1 (k * hh n)| + C k / 8 * hh n ^ 2) ≤ T k) : Upper n (fun s => |wave 1 s|) T := by
  refine ⟨per, fun k w w0 w1 => ?_⟩
  have h0 := hh_pos hn
  set h := hh n
  have t1 := hT k
  have t2 := hT (k + 1)
  have e : (k + w) * h = k * h + w * h := by ring
  have e' : ((k + 1 : ℤ) : ℝ) * h = k * h + h := by push_cast; ring
  rw [e'] at t2
  have cell : ∀ s, k * h ≤ s → s ≤ k * h + h → |wave'' 1 s| ≤ min (C k) (C (k + 1)) := fun s s1 s2 =>
    le_min (hC k s (abs_le.2 ⟨by linarith, by linarith⟩)) (hC (k + 1) s (by rw [e']; exact abs_le.2 ⟨by linarith, by linarith⟩))
  have m0 : 0 ≤ min (C k) (C (k + 1)) := le_min (C0 _) (C0 _)
  have c1 := chord (hasDerivAt_wave 1) (hasDerivAt_wave' 1) h0.le m0 (fun s s1 s2 => (abs_le.1 (cell s s1 s2)).1) w0 w1
  have c2 := chord (f := fun s => -wave 1 s) (fun x => (hasDerivAt_wave 1 x).neg) (fun x => (hasDerivAt_wave' 1 x).neg) h0.le m0
    (fun s s1 s2 => neg_le_neg (abs_le.1 (cell s s1 s2)).2) w0 w1
  have w2 : 0 ≤ 1 - w := by linarith
  have h2 : 0 ≤ h ^ 2 := by positivity
  have b1 := mul_le_mul_of_nonneg_left t1 w2
  have b2 := mul_le_mul_of_nonneg_left t2 w0
  have b3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left (C k) (C (k + 1))) h2) w2
  have b4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right (C k) (C (k + 1))) h2) w0
  have a1 := mul_le_mul_of_nonneg_left (le_abs_self (wave 1 (k * h))) w2
  have a2 := mul_le_mul_of_nonneg_left (neg_abs_le (wave 1 (k * h))) w2
  have a3 := mul_le_mul_of_nonneg_left (le_abs_self (wave 1 (k * h + h))) w0
  have a4 := mul_le_mul_of_nonneg_left (neg_abs_le (wave 1 (k * h + h))) w0
  show 10 ^ 7 * |wave 1 ((k + w) * h)| ≤ _
  rw [e]
  rcases abs_cases (wave 1 (k * h + w * h)) with ⟨g, -⟩ | ⟨g, -⟩ <;> rw [g] <;> linarith

lemma wave''_nonpos {s : ℝ} (hs : 0 ≤ Real.cos s) : wave'' 1 s ≤ 0 := by
  unfold wave''
  have := Real.cos_sq_le_one s
  refine div_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg (root_pos _).le 5)
  have : 0 ≤ 1 * Real.cos s * (1 + 3 * 1 ^ 2 - 2 * (1 * Real.cos s) ^ 2) := mul_nonneg (by linarith) (by nlinarith)
  linarith

/-- **The table for a base**: no error is needed, since the function is concave on each cell. -/
theorem lower_low {m : ℕ} (hm : 0 < m) (hn : n = 4 * m) {L : ℤ → ℕ} (per : ∀ k, L (k + n) = L k)
    (hL : ∀ k : ℤ, (L k : ℝ) ≤ 10 ^ 7 * low (k * hh n)) : Lower n low L := by
  refine ⟨per, fun k w w0 w1 => ?_⟩
  have hπ := Real.pi_pos
  have h0 := hh_pos (n := n) (by omega)
  have hmh : (m : ℝ) * hh n = Real.pi / 4 := by
    have m0 : (0:ℝ) < m := by exact_mod_cast hm
    unfold hh; rw [hn]; push_cast; field_simp
  set h := hh n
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
  have wh : 0 ≤ w * h := mul_nonneg w0 h0.le
  have wh' : w * h ≤ h := by nlinarith
  have l0 : low (k * h) = wave 1 t := by
    rw [← low_near b1 (by linarith), ht, ← low_perz q (k * h - q * (Real.pi / 2))]; ring_nf
  have l1 : low (((k + 1 : ℤ) : ℝ) * h) = wave 1 (t + h) := by
    rw [← low_near (by linarith) b2, ht, ← low_perz q (k * h - q * (Real.pi / 2) + h)]
    push_cast; ring_nf
  have l2 : low ((k + w) * h) = wave 1 (t + w * h) := by
    rw [← low_near (by linarith) (by linarith), ht, ← low_perz q (k * h - q * (Real.pi / 2) + w * h)]
    ring_nf
  have t1 := hL k
  have t2 := hL (k + 1)
  rw [l0] at t1; rw [l1] at t2; rw [l2]
  have c := chord (f := fun s => -wave 1 s) (C := 0) (fun x => (hasDerivAt_wave 1 x).neg) (fun x => (hasDerivAt_wave' 1 x).neg)
    h0.le le_rfl (a := t) (fun s s1 s2 => by
      have := wave''_nonpos (s := s) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
      linarith) w0 w1
  have m1 := mul_le_mul_of_nonneg_left t1 (sub_nonneg.2 w1)
  have m2 := mul_le_mul_of_nonneg_left t2 w0
  linarith

/-! ### Rounding -/

/-- The mean over the roundings of three numbers with fractional parts `x, y, z`. -/
def m3 (x y z : ℝ) (f : ℤ → ℤ → ℤ → ℝ) : ℝ :=
  (1 - x) * ((1 - y) * ((1 - z) * f 0 0 0 + z * f 0 0 1) + y * ((1 - z) * f 0 1 0 + z * f 0 1 1)) +
  x * ((1 - y) * ((1 - z) * f 1 0 0 + z * f 1 0 1) + y * ((1 - z) * f 1 1 0 + z * f 1 1 1))

lemma m3_mono {x y z : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    {f g : ℤ → ℤ → ℤ → ℝ} (h : ∀ a b c, f a b c ≤ g a b c) : m3 x y z f ≤ m3 x y z g := by
  unfold m3
  have x2 := sub_nonneg.2 x1
  have y2 := sub_nonneg.2 y1
  have z2 := sub_nonneg.2 z1
  gcongr <;> exact h _ _ _

lemma m3_sum {x y z : ℝ} (s : Finset ℕ) (f : ℕ → ℤ → ℤ → ℤ → ℝ) :
    ∑ j ∈ s, m3 x y z (f j) = m3 x y z fun a b c => ∑ j ∈ s, f j a b c := by
  unfold m3; simp only [sum_add_distrib, ← mul_sum]

lemma m3_const (x y z k : ℝ) : (m3 x y z fun _ _ _ => k) = k := by unfold m3; ring

/-- The entry `j` of the difference between blockers and bases. -/
def ent (T T' L : ℤ → ℕ) (a b c : ℤ) (j : ℕ) : ℕ :=
  max (max (T (j + a)) (T' (j + b))) (T (j + c)) - min (L (j + a)) (L (j + b))

/-- **Two bases** at `y₁`, `y₂`, blockers at `y₁`, `y₂` (with the table `T'`) and `y₃`. -/
theorem grid_three {T T' L : ℤ → ℕ} {K : ℕ}
    (hK : ∀ a b c : ℤ, ∑ j ∈ range n, ent T T' L a b c j ≤ n * K) (y₁ y₂ y₃ : ℝ) {B M : ℕ → ℝ}
    (hB : ∀ j, B j ≤ max (max (pl T y₁ j) (pl T' y₂ j)) (pl T y₃ j)) (hM : ∀ j, min (pl L y₁ j) (pl L y₂ j) ≤ M j) :
    ∑ j ∈ range n, max (B j - M j) 0 ≤ (n : ℝ) * K := by
  have f1 := fun y : ℝ => Int.fract_nonneg y
  have f2 := fun y : ℝ => (Int.fract_lt_one y).le
  have mono := fun {f g : ℤ → ℤ → ℤ → ℝ} => m3_mono (f1 y₁) (f2 y₁) (f1 y₂) (f2 y₂) (f1 y₃) (f2 y₃) (f := f) (g := g)
  let Q : ℕ → ℤ → ℤ → ℤ → ℝ := fun j a b c => ent T T' L (⌊y₁⌋ + a) (⌊y₂⌋ + b) (⌊y₃⌋ + c) j
  have q : ∀ (j : ℕ) a b c, ∀ X Y : ℕ, X ≤ max (max (T (j + (⌊y₁⌋ + a))) (T' (j + (⌊y₂⌋ + b)))) (T (j + (⌊y₃⌋ + c))) →
      min (L (j + (⌊y₁⌋ + a))) (L (j + (⌊y₂⌋ + b))) ≤ Y → (X : ℝ) - Y ≤ Q j a b c := fun j a b c X Y h1 h2 => by
    have : X ≤ ent T T' L (⌊y₁⌋ + a) (⌊y₂⌋ + b) (⌊y₃⌋ + c) j + Y := by unfold ent; omega
    have : (X : ℝ) ≤ ent T T' L (⌊y₁⌋ + a) (⌊y₂⌋ + b) (⌊y₃⌋ + c) j + Y := by exact_mod_cast this
    show _ ≤ (ent T T' L (⌊y₁⌋ + a) (⌊y₂⌋ + b) (⌊y₃⌋ + c) j : ℝ); linarith
  have main : ∀ j ∈ range n, max (B j - M j) 0 ≤ m3 (Int.fract y₁) (Int.fract y₂) (Int.fract y₃) (Q j) := by
    intro j _
    refine max_le ?_ ?_
    · have h1 := hB j
      have h2 := hM j
      have p1 : ∀ (T : ℤ → ℕ), pl T y₁ j = m3 (Int.fract y₁) (Int.fract y₂) (Int.fract y₃) fun a _ _ => (T (j + (⌊y₁⌋ + a)) : ℝ) :=
        fun T => by unfold pl m3; simp only [add_zero, ← add_assoc]; ring
      have p2 : ∀ (T : ℤ → ℕ), pl T y₂ j = m3 (Int.fract y₁) (Int.fract y₂) (Int.fract y₃) fun _ b _ => (T (j + (⌊y₂⌋ + b)) : ℝ) :=
        fun T => by unfold pl m3; simp only [add_zero, ← add_assoc]; ring
      have p3 : ∀ (T : ℤ → ℕ), pl T y₃ j = m3 (Int.fract y₁) (Int.fract y₂) (Int.fract y₃) fun _ _ c => (T (j + (⌊y₃⌋ + c)) : ℝ) :=
        fun T => by unfold pl m3; simp only [add_zero, ← add_assoc]; ring
      have sb : ∀ f g : ℤ → ℤ → ℤ → ℝ, m3 (Int.fract y₁) (Int.fract y₂) (Int.fract y₃) f -
          m3 (Int.fract y₁) (Int.fract y₂) (Int.fract y₃) g =
          m3 (Int.fract y₁) (Int.fract y₂) (Int.fract y₃) fun a b c => f a b c - g a b c := fun f g => by
        unfold m3; ring
      rcases le_max_iff.1 h1 with h1 | h1
      · rcases le_max_iff.1 h1 with h1 | h1
        · rcases min_le_iff.1 h2 with h2 | h2
          · refine (sub_le_sub h1 h2).trans ?_
            rw [p1, p1, sb]; exact mono fun a b c => q j a b c _ _ (by simp) (by simp)
          · refine (sub_le_sub h1 h2).trans ?_
            rw [p1, p2, sb]; exact mono fun a b c => q j a b c _ _ (by simp) (by simp)
        · rcases min_le_iff.1 h2 with h2 | h2
          · refine (sub_le_sub h1 h2).trans ?_
            rw [p2, p1, sb]; exact mono fun a b c => q j a b c _ _ (by simp) (by simp)
          · refine (sub_le_sub h1 h2).trans ?_
            rw [p2, p2, sb]; exact mono fun a b c => q j a b c _ _ (by simp) (by simp)
      · rcases min_le_iff.1 h2 with h2 | h2
        · refine (sub_le_sub h1 h2).trans ?_
          rw [p3, p1, sb]; exact mono fun a b c => q j a b c _ _ (by simp) (by simp)
        · refine (sub_le_sub h1 h2).trans ?_
          rw [p3, p2, sb]; exact mono fun a b c => q j a b c _ _ (by simp) (by simp)
    · rw [← m3_const (Int.fract y₁) (Int.fract y₂) (Int.fract y₃) 0]
      exact mono fun a b c => Nat.cast_nonneg _
  refine (sum_le_sum main).trans ?_
  rw [m3_sum, ← m3_const (Int.fract y₁) (Int.fract y₂) (Int.fract y₃) ((n:ℝ) * K)]
  refine mono fun a b c => ?_
  have := hK (⌊y₁⌋ + a) (⌊y₂⌋ + b) (⌊y₃⌋ + c)
  show ∑ j ∈ range n, (ent T T' L (⌊y₁⌋ + a) (⌊y₂⌋ + b) (⌊y₃⌋ + c) j : ℝ) ≤ n * K
  exact_mod_cast this

lemma sum_per {f : ℤ → ℕ} (per : ∀ j, f (j + n) = f j) (a : ℤ) :
    ∑ j ∈ range n, f (j + a) = ∑ j ∈ range n, f j := sum_shift per a

/-- **One base and one blocker** at the distance `e + f`, `0 ≤ f ≤ 1`. -/
theorem grid_pair {T L : ℤ → ℕ} (pT : ∀ k, T (k + n) = T k) (pL : ∀ k, L (k + n) = L k) (y y' : ℝ) (e : ℤ) {f : ℝ}
    (f0 : 0 ≤ f) (f1 : f ≤ 1) (hd : y' - y = e + f) {B M : ℕ → ℝ} (hB : ∀ j, B j ≤ pl T y' j) (hM : ∀ j, pl L y j ≤ M j) :
    ∑ j ∈ range n, max (B j - M j) 0 ≤
      (1 - f) * (∑ j ∈ range n, (T (j + e) - L j) : ℕ) + f * (∑ j ∈ range n, (T (j + (e + 1)) - L j) : ℕ) := by
  let S : ℤ → ℕ := fun d => ∑ j ∈ range n, (T (j + d) - L j)
  let Q : ℤ → ℤ → ℕ → ℝ := fun a b j => ((T (j + a) - L (j + b) : ℕ) : ℝ)
  have sQ : ∀ a b, ∑ j ∈ range n, Q a b j = S (a - b) := fun a b => by
    have := sum_per (n := n) (f := fun j => T (j + (a - b)) - L j)
      (fun j => by rw [pL, show j + n + (a - b) = j + (a - b) + n by ring, pT]) b
    simp only [Q, S]
    rw [← this]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [show (j:ℤ) + b + (a - b) = j + a by ring]
  set x := Int.fract y with hx
  set x' := Int.fract y' with hx'
  set b := ⌊y⌋
  set a := ⌊y'⌋
  have x0 : 0 ≤ x := Int.fract_nonneg _
  have x1 : x < 1 := Int.fract_lt_one _
  have x0' : 0 ≤ x' := Int.fract_nonneg _
  have x1' : x' < 1 := Int.fract_lt_one _
  have ed : (a : ℝ) + x' - (b + x) = e + f := by rw [← hd, hx, hx', Int.floor_add_fract, Int.floor_add_fract]
  have q : ∀ (a b : ℤ) (j : ℕ), (T (j + a) : ℝ) - L (j + b) ≤ Q a b j := fun a b j => by
    have : T (j + a) ≤ (T (j + a) - L (j + b)) + L (j + b) := by omega
    rw [sub_le_iff_le_add]
    show (T (j + a) : ℝ) ≤ ((T (j + a) - L (j + b) : ℕ) : ℝ) + L (j + b)
    exact_mod_cast this
  have q0 : ∀ a b j, 0 ≤ Q a b j := fun _ _ _ => Nat.cast_nonneg _
  -- weights `p, r, s, t` of the roundings (up, up), (up, down), (down, up), (down, down)
  have core : ∀ p r s t : ℝ, 0 ≤ p → 0 ≤ r → 0 ≤ s → 0 ≤ t → p + r = x' → p + s = x → s + t = 1 - x' → r + t = 1 - x →
      ∑ j ∈ range n, max (B j - M j) 0 ≤ p * S (a - b) + r * S (a - b + 1) + s * S (a - b - 1) + t * S (a - b) := by
    intro p r s t p0 r0 s0 t0 h1 h2 h3 h4
    have : ∀ j ∈ range n, max (B j - M j) 0 ≤ p * Q (a + 1) (b + 1) j + r * Q (a + 1) b j + s * Q a (b + 1) j + t * Q a b j := by
      intro j _
      refine max_le ?_ (by have := q0 (a+1) (b+1) j; have := q0 (a+1) b j; have := q0 a (b+1) j; have := q0 a b j; positivity)
      have g1 := hB j
      have g2 := hM j
      unfold pl at g1 g2
      rw [← hx', ← h3, ← h1, add_assoc] at g1
      rw [← hx, ← h4, ← h2, add_assoc] at g2
      have i1 := mul_le_mul_of_nonneg_left (q (a + 1) (b + 1) j) p0
      have i2 := mul_le_mul_of_nonneg_left (q (a + 1) b j) r0
      have i3 := mul_le_mul_of_nonneg_left (q a (b + 1) j) s0
      have i4 := mul_le_mul_of_nonneg_left (q a b j) t0
      linarith
    refine (sum_le_sum this).trans (le_of_eq ?_)
    simp only [sum_add_distrib, ← mul_sum, sQ]
    rw [show a + 1 - (b + 1) = a - b by ring, show a + 1 - b = a - b + 1 by ring, show a - (b + 1) = a - b - 1 by ring]
  show _ ≤ (1 - f) * (S e : ℝ) + f * (S (e + 1) : ℝ)
  have dz : (((a - b - e : ℤ)) : ℝ) = f + x - x' := by push_cast; linarith
  rcases le_or_gt x x' with h | h
  · have c := core x (x' - x) 0 (1 - x') x0 (by linarith) le_rfl (by linarith) (by ring) (by ring) (by ring) (by ring)
    -- `a - b` is `e` or `e + 1`, the second only for `f = 1`
    have u1 : a - b - e ≤ 1 := by
      have : (((a - b - e : ℤ)) : ℝ) < 2 := by rw [dz]; linarith
      have : a - b - e < 2 := by exact_mod_cast this
      omega
    have u2 : 0 ≤ a - b - e := by
      have : (-1 : ℝ) < ((a - b - e : ℤ) : ℝ) := by rw [dz]; linarith
      have : -1 < a - b - e := by exact_mod_cast this
      omega
    have : a - b - e = 0 ∨ a - b - e = 1 := by omega
    rcases this with h' | h'
    · rw [h'] at dz; push_cast at dz
      rw [show a - b = e by omega] at c
      have : f = x' - x := by linarith
      rw [this]; linarith
    · rw [h'] at dz; push_cast at dz
      have f' : f = 1 := by linarith
      have : x' = x := by linarith
      rw [show a - b = e + 1 by omega, this] at c
      rw [f']; linarith
  · have c := core x' 0 (x - x') (1 - x) x0' le_rfl (by linarith) (by linarith) (by ring) (by ring) (by ring) (by ring)
    have u1 : a - b - e ≤ 1 := by
      have : (((a - b - e : ℤ)) : ℝ) < 2 := by rw [dz]; linarith
      have : a - b - e < 2 := by exact_mod_cast this
      omega
    have u2 : 1 ≤ a - b - e := by
      have : (0 : ℝ) < ((a - b - e : ℤ) : ℝ) := by rw [dz]; linarith
      have : 0 < a - b - e := by exact_mod_cast this
      omega
    have h' : a - b - e = 1 := by omega
    rw [h'] at dz; push_cast at dz
    rw [show a - b = e + 1 by omega, show e + 1 - 1 = e by ring] at c
    have : x - x' = 1 - f := by linarith
    rw [this] at c
    have : x' + (1 - x) = f := by linarith
    nlinarith [c]

end ReflectedRepairs
