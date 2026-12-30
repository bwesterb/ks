import TurnsHarmonic.Tables
import TangentTurns.Tangent
import TangentTurns.TanTab

/-!
# The tables of the penalty and of the reward are right
-/

namespace TangentTurns

open TurnsHarmonic WeightedWinners Real

set_option maxRecDepth 20000

/-! ### The penalty -/

theorem pen_per (q : ℤ) (x : ℝ) : pen (x + q * (π / 2)) = pen x := by
  unfold pen
  rw [show 2 * (x + q * (π / 2)) = 2 * x + q * π by ring, cos_add_int_mul_pi, abs_mul, abs_zpow]
  simp

theorem pen_even (x : ℝ) : pen (-x) = pen x := by
  unfold pen; rw [show 2 * -x = -(2 * x) by ring, cos_neg]

/-- The tangent is not far below its chords. -/
theorem tan_chord {u v w : ℝ} (hu : u ∈ Set.Icc 0 (π / 4)) (hv : v ∈ Set.Icc 0 (π / 4)) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    (1 - w) * tan u + w * tan v - 2 * (w * (1 - w)) * (v - u) ^ 2 ≤ tan ((1 - w) * u + w * v) := by
  have hπ := pi_pos
  have cp : ∀ x ∈ Set.Icc (0:ℝ) (π / 4), 0 < cos x := fun x hx => cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have dt : ∀ x ∈ Set.Icc (0:ℝ) (π / 4), HasDerivAt (fun x => tan x - 2 * x ^ 2) (1 / cos x ^ 2 - 4 * x) x := fun x hx => by
    refine ((hasDerivAt_tan (cp x hx).ne').sub ((hasDerivAt_pow 2 x).const_mul 2)).congr_deriv ?_
    norm_num; ring
  have dd : ∀ x ∈ Set.Icc (0:ℝ) (π / 4), HasDerivAt (fun x => 1 / cos x ^ 2 - 4 * x) (2 * sin x / cos x ^ 3 - 4) x := fun x hx => by
    have c := (cp x hx).ne'
    have := (((hasDerivAt_cos x).pow 2).inv (pow_ne_zero 2 c)).sub ((hasDerivAt_id x).const_mul 4)
    simp only [one_div]
    refine this.congr_deriv ?_
    have : (cos ^ 2) x = cos x ^ 2 := rfl
    rw [this]
    field_simp
    push_cast
    ring
  have cc : ConcaveOn ℝ (Set.Icc (0:ℝ) (π / 4)) fun x => tan x - 2 * x ^ 2 := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (f' := fun x => 1 / cos x ^ 2 - 4 * x)
      (f'' := fun x => 2 * sin x / cos x ^ 3 - 4) (fun x hx => (dt x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dt x (interior_subset hx)).hasDerivWithinAt) (fun x hx => (dd x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx := interior_subset hx
    have c := cp x hx
    have sc : sin x ≤ cos x := by
      rw [← cos_pi_div_two_sub]
      exact cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [hx.1]) (by linarith [hx.2])
    have s0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
    have sq := sin_sq_add_cos_sq x
    have c2 : 1 ≤ 2 * cos x ^ 2 := by nlinarith
    rw [sub_nonpos, div_le_iff₀ (pow_pos c 3)]
    have : cos x ≤ 2 * cos x ^ 3 := by nlinarith
    linarith
  have := cc.2 hu hv (sub_nonneg.2 w1) w0 (by ring)
  simp only [smul_eq_mul] at this
  nlinarith

/-- On `0 … 45°` the penalty is not far above its chords. -/
theorem pen_chord {u v w : ℝ} (hu : u ∈ Set.Icc 0 (π / 4)) (hv : v ∈ Set.Icc 0 (π / 4)) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    pen ((1 - w) * u + w * v) ≤ (1 - w) * pen u + w * pen v + √2 / 2 * (v - u) ^ 2 := by
  have w2 := sub_nonneg.2 w1
  have hs : (1 - w) * u + w * v ∈ Set.Icc 0 (π / 4) := by
    constructor
    · have := mul_nonneg w2 hu.1; have := mul_nonneg w0 hv.1; linarith
    · have := mul_le_mul_of_nonneg_left hu.2 w2; have := mul_le_mul_of_nonneg_left hv.2 w0; linarith
  have pe : ∀ x ∈ Set.Icc (0:ℝ) (π / 4), pen x = max 0 (1 - √2 * tan x) := fun x hx => by
    have := pen_eq (θ := x) (by rw [abs_of_nonneg hx.1]; exact hx.2)
    rwa [abs_of_nonneg hx.1] at this
  have h := tan_chord hu hv w0 w1
  have q0 : 0 ≤ √2 := sqrt_nonneg 2
  have p1 := mul_le_mul_of_nonneg_left (pe u hu ▸ le_max_right _ _ : 1 - √2 * tan u ≤ pen u) w2
  have p2 := mul_le_mul_of_nonneg_left (pe v hv ▸ le_max_right _ _ : 1 - √2 * tan v ≤ pen v) w0
  have p3 := mul_nonneg w2 (pe u hu ▸ le_max_left _ _ : 0 ≤ pen u)
  have p4 := mul_nonneg w0 (pe v hv ▸ le_max_left _ _ : 0 ≤ pen v)
  have e0 : 0 ≤ √2 / 2 * (v - u) ^ 2 := by positivity
  rw [pe _ hs]
  refine max_le (by linarith) ?_
  have h2 := mul_le_mul_of_nonneg_left h q0
  have h3 : √2 * (2 * (w * (1 - w)) * (v - u) ^ 2) ≤ √2 / 2 * (v - u) ^ 2 := by
    have : 0 ≤ √2 * (v - u) ^ 2 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (1 - 2 * w))]
  nlinarith

/-- One entry of the table of the penalty. -/
def penOK (c : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : Bool := Nat.ble ((18001 - t) * c.2.1 * 10 ^ 8) (18000 * 141421356 * c.2.2.1) && Nat.ble 1 t

theorem pen_tab_int (H : List ℕ) (hl : H.length = 97) (h : chk penOK 1 H = true) (k : ℤ) :
    18000 * pen (k * hh 384) + 1 ≤ tab 192 H k := by
  have hπ := pi_pos
  refine tab_le (m := 192) (by norm_num) (g := fun x => 18000 * pen (x * hh 384) + 1) (fun q x => ?_) (fun x => ?_) (by omega)
    (fun i hi => ?_) k
  · rw [show (q * (192 : ℕ) + x) * hh 384 = x * hh 384 + q * (π / 2) by rw [hh384]; push_cast; ring, pen_per]
  · rw [neg_mul, pen_even]
  · obtain ⟨e, e1, e2, e3⟩ := chk_get h hi
    rw [one_mul] at e1 e3
    rw [penOK, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at e2
    set x := (i : ℝ) * hh 384 with hx
    set t := H.getD i 0
    have i96 : (i : ℝ) ≤ 96 := by exact_mod_cast (show i ≤ 96 by omega)
    have x0 : 0 ≤ x := by rw [hx, hh384]; positivity
    have x1 : x ≤ π / 4 := by rw [hx, hh384]; nlinarith
    have pe := pen_eq (θ := x) (by rw [abs_of_nonneg x0]; exact x1)
    rw [abs_of_nonneg x0] at pe
    have t1 : (1 : ℝ) ≤ t := by exact_mod_cast e2.2
    show 18000 * pen x + 1 ≤ t
    have c0 : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    suffices 18000 * (1 - √2 * tan x) + 1 ≤ t by
      rw [pe]
      rcases le_total (1 - √2 * tan x) 0 with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]; exact this
    have q : (1.41421356 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
    have s1 := e1.sl
    have c1 := e1.ch
    have s0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi x0 (by linarith)
    push_cast at s1 c1
    have key : (18001 - (t:ℝ)) * cos x ≤ 18000 * √2 * sin x := by
      rcases le_total (18001 : ℝ) t with ht | ht
      · have : (18001 - (t:ℝ)) * cos x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) c0.le
        have : 0 ≤ 18000 * √2 * sin x := by positivity
        linarith
      · have ht' : t ≤ 18001 := by exact_mod_cast ht
        have e4 : ((18001 - t : ℕ) : ℝ) * e.2.1 * 10 ^ 8 ≤ 18000 * 141421356 * e.2.2.1 := by exact_mod_cast e2.1
        rw [Nat.cast_sub ht'] at e4
        push_cast at e4
        have a1 := mul_le_mul_of_nonneg_left c1 (sub_nonneg.2 ht)
        have a2 : 1.41421356 * sin x ≤ √2 * sin x := mul_le_mul_of_nonneg_right q s0
        nlinarith
    rw [tan_eq_sin_div_cos]
    have : 18000 * (1 - √2 * (sin x / cos x)) + 1 = (18001 * cos x - 18000 * √2 * sin x) / cos x := by field_simp; ring
    rw [this, div_le_iff₀ c0]; linarith

theorem pen_tab (H : List ℕ) (hl : H.length = 97) (h : chk penOK 1 H = true) :
    Up (fun x => 18000 * pen (x * hh 384)) (tab 192 H) := by
  have hπ := pi_pos
  have hT := pen_tab_int H hl h
  have hq := hh_sq
  intro x
  have t0 := Int.fract_nonneg x
  have t1 := (Int.fract_lt_one x).le
  have h1 := mul_le_mul_of_nonneg_left (hT ⌊x⌋) (sub_nonneg.2 t1)
  have h2 := mul_le_mul_of_nonneg_left (hT (⌊x⌋ + 1)) t0
  have hx := Int.floor_add_fract x
  set n := ⌊x⌋
  set w := Int.fract x
  -- the cell in `0 … 45°`
  have key : pen (x * hh 384) ≤ (1 - w) * pen (n * hh 384) + w * pen ((n + 1) * hh 384) + √2 / 2 * hh 384 ^ 2 := by
    have hh1 := hh384
    have cell : ∀ (j : ℤ) (y z : ℝ), 0 ≤ j → j < 96 → (y = j * hh 384 ∧ z = (j + 1) * hh 384 ∨ z = j * hh 384 ∧ y = (j + 1) * hh 384) →
        pen ((1 - w) * y + w * z) ≤ (1 - w) * pen y + w * pen z + √2 / 2 * hh 384 ^ 2 := by
      intro j y z j0 j1 hyz
      have j0 : (0 : ℝ) ≤ j := by exact_mod_cast j0
      have j1 : (j : ℝ) + 1 ≤ 96 := by exact_mod_cast j1
      have m1 : (j : ℝ) * hh 384 ∈ Set.Icc 0 (π / 4) := by
        rw [hh1]; exact ⟨by positivity, by nlinarith⟩
      have m2 : ((j : ℝ) + 1) * hh 384 ∈ Set.Icc 0 (π / 4) := by
        rw [hh1]; exact ⟨by positivity, by nlinarith⟩
      rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine (pen_chord m1 m2 t0 t1).trans (le_of_eq ?_); ring
      · refine (pen_chord m2 m1 t0 t1).trans (le_of_eq ?_); ring
    obtain ⟨q, r, hr, r0, r1⟩ : ∃ q r : ℤ, n = 192 * q + r ∧ 0 ≤ r ∧ r < 192 := ⟨n / 192, n % 192, by omega, by omega, by omega⟩
    have hn : (n : ℝ) = 192 * q + r := by exact_mod_cast hr
    by_cases hr2 : r < 96
    · have := cell r (r * hh 384) ((r + 1) * hh 384) r0 hr2 (Or.inl ⟨rfl, rfl⟩)
      have e1 : x * hh 384 = ((1 - w) * (r * hh 384) + w * ((r + 1) * hh 384)) + q * (π / 2) := by rw [← hx, hn, hh1]; ring
      have e2 : (n : ℝ) * hh 384 = r * hh 384 + q * (π / 2) := by rw [hn, hh1]; ring
      have e3 : ((n : ℝ) + 1) * hh 384 = (r + 1) * hh 384 + q * (π / 2) := by rw [hn, hh1]; ring
      rw [e1, e2, e3, pen_per, pen_per, pen_per]; exact this
    · have := cell (191 - r) ((192 - r) * hh 384) ((191 - r) * hh 384) (by omega) (by omega)
        (Or.inr ⟨by push_cast; ring, by push_cast; ring⟩)
      have e1 : x * hh 384 = -((1 - w) * ((192 - r) * hh 384) + w * ((191 - r) * hh 384)) + (q + 1 : ℤ) * (π / 2) := by
        rw [← hx, hn, hh1]; push_cast; ring
      have e2 : (n : ℝ) * hh 384 = -((192 - r) * hh 384) + (q + 1 : ℤ) * (π / 2) := by rw [hn, hh1]; push_cast; ring
      have e3 : ((n : ℝ) + 1) * hh 384 = -((191 - r) * hh 384) + (q + 1 : ℤ) * (π / 2) := by rw [hn, hh1]; push_cast; ring
      rw [e1, e2, e3, pen_per, pen_per, pen_per, pen_even, pen_even, pen_even]; exact this
  have q2 : √2 ≤ 1.5 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have err : 18000 * (√2 / 2 * hh 384 ^ 2) ≤ 1 := by nlinarith [sq_nonneg (hh 384)]
  push_cast at h2
  show 18000 * pen (x * hh 384) ≤ (1 - w) * (tab 192 H n : ℝ) + w * (tab 192 H (n + 1) : ℝ)
  nlinarith

/-! ### The reward -/

/-- One entry of the table of `36000 |cos|`. -/
def cosOK (c : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : Bool := Nat.ble (36000 * c.2.1 + 10 ^ 15) (t * 10 ^ 15)

theorem cos_tab (H : List ℕ) (hl : H.length = 193) (h : chk cosOK 1 H = true) :
    Up (fun x => 36000 * |cos (x * hh 384)|) (tab 384 H) := by
  have hq := hh_sq
  refine up_one (e := 1) (fun a w w0 w1 => ?_) fun k => ?_
  · have := interp (C := 1) (f := cos) (f' := fun x => -sin x) (f'' := fun x => -cos x) hasDerivAt_cos (fun x => (hasDerivAt_sin x).neg)
      (fun x => by rw [abs_neg]; exact abs_cos_le_one x) (a * hh 384) (hh 384) w w0 w1
    rw [show a * hh 384 + w * hh 384 = (a + w) * hh 384 by ring, show a * hh 384 + hh 384 = (a + 1) * hh 384 by ring] at this
    have t := abs_le.1 this
    set A := cos (a * hh 384)
    set B := cos ((a + 1) * hh 384)
    have w2 : 0 ≤ 1 - w := by linarith
    have tri : |cos ((a + w) * hh 384)| ≤ (1 - w) * |A| + w * |B| + 1 / 8 * hh 384 ^ 2 := by
      have q1 := mul_le_mul_of_nonneg_left (le_abs_self A) w2
      have q2 := mul_le_mul_of_nonneg_left (neg_abs_le A) w2
      have q3 := mul_le_mul_of_nonneg_left (le_abs_self B) w0
      have q4 := mul_le_mul_of_nonneg_left (neg_abs_le B) w0
      rw [abs_le]; constructor <;> linarith [t.1, t.2]
    show 36000 * |cos ((a + w) * hh 384)| ≤ _
    linarith
  · refine tab_le (m := 384) (by norm_num) (g := fun x => 36000 * |cos (x * hh 384)| + 1) (fun q x => ?_) (fun x => ?_) (by omega)
      (fun i hi => ?_) k
    · rw [n384, abs_cos_int]
    · rw [neg_mul, cos_neg]
    · obtain ⟨e, e1, e2, e3⟩ := chk_get h hi
      rw [one_mul] at e1 e3
      rw [cosOK, Nat.ble_eq] at e2
      have e2' : 36000 * (e.2.1 : ℝ) + 10 ^ 15 ≤ (H.getD i 0 : ℕ) * 10 ^ 15 := by exact_mod_cast e2
      have c1 := e1.ch
      push_cast at c1
      show 36000 * |cos (i * hh 384)| + 1 ≤ _
      rw [abs_of_nonneg e3]
      linarith

end TangentTurns
