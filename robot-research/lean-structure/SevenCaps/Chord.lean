import SevenCaps.Checker
import SevenCaps.Config

/-!
# The table of half widths

`HalfOK h x a`: a ray of squared height `x` leaves no room for the gap on the circle number `h` at distance at most `a`
from its place.  The table gives `a` at the ends of intervals; `chordOK` proves the straight line in between.
-/

open Real Set CapCircles

namespace SevenCaps

/-- Half width `a` is safe for squared height `x` on the circle number `h`. -/
def HalfOK (h : ℕ) (x a : ℝ) : Prop :=
  0 ≤ a ∧ 2 * a ≤ Per ∧
    (0 < a → 1 < 2 * (latCos h * √x + latSin h * (√(1 - x) * Real.cos (rad a))) ^ 2 ∧
      0 ≤ latCos h * √x + latSin h * (√(1 - x) * Real.cos (rad a)))

theorem rad_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ rad a := by unfold rad Per; have := Real.pi_pos; positivity

theorem rad_le_pi {a : ℝ} (h : 2 * a ≤ Per) : rad a ≤ π := by
  have := Real.pi_pos
  unfold rad
  rw [div_le_iff₀ (by unfold Per; norm_num)]
  nlinarith

theorem rad_mono {a b : ℝ} (h : a ≤ b) : rad a ≤ rad b := by
  have := Real.pi_pos
  unfold rad Per; gcongr

/-- What `HalfOK` is for. -/
theorem HalfOK.near {h : ℕ} {x a : ℝ} (H : HalfOK h x a) (ha : 0 < a) {r z : ℝ} (hr : |r - z| ≤ a) :
    1 < 2 * scal (latCos h) (latSin h) x r z ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := H
  obtain ⟨h3, h4⟩ := h3 ha
  have hS : 0 ≤ latSin h := by unfold latSin; positivity
  have hc : Real.cos (rad a) ≤ Real.cos (rad (r - z)) := by
    have e : Real.cos (rad (r - z)) = Real.cos (rad |r - z|) := by
      rcases abs_cases (r - z) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      rw [rad_neg, Real.cos_neg]
    rw [e]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (rad_nonneg (abs_nonneg _)) (rad_le_pi h2) (rad_mono hr)
  unfold scal
  have : latCos h * √x + latSin h * (√(1 - x) * Real.cos (rad a)) ≤
      latCos h * √x + latSin h * (√(1 - x) * Real.cos (rad (r - z))) := by gcongr
  nlinarith

/-! ### Cosine -/

theorem rho_gt : (1 : ℝ) < 2 * (759250125 / S) ^ 2 := by unfold S; norm_num

theorem S_pos : (0 : ℝ) < S := by unfold S; norm_num

theorem cosFrac_le (p n : ℕ) : (cosFrac p n : ℝ) ≤ 1073741824 * ((p : ℝ) - n) / cosDen := by
  have hD : 0 < cosDen := by unfold cosDen; norm_num
  have hD' : (0 : ℝ) < cosDen := by exact_mod_cast hD
  unfold cosFrac
  rw [le_div_iff₀ hD']
  rcases h : Nat.ble n p with _ | _
  · have hnp : p ≤ n := by
      by_contra hcon
      rw [Nat.ble_eq_true_of_le (by omega)] at h
      exact absurd h (by simp)
    rw [Bool.cond_false, Int.negOfNat_eq]
    have h1 := Nat.lt_div_mul_add (a := 1073741824 * (n - p) + (cosDen - 1)) hD
    set q := (1073741824 * (n - p) + (cosDen - 1)) / cosDen
    have h2 : 1073741824 * (n - p) ≤ q * cosDen := by omega
    have h3 : (1073741824 : ℝ) * (n - p) ≤ q * cosDen := by rw [← Nat.cast_sub hnp]; exact_mod_cast h2
    rw [Int.ofNat_eq_natCast]; push_cast; linarith
  · have hnp := Nat.le_of_ble_eq_true h
    rw [Bool.cond_true, Int.ofNat_eq_natCast, Int.cast_natCast]
    have h1 := Nat.div_mul_le_self (1073741824 * (p - n)) cosDen
    rw [← Nat.cast_sub hnp]
    exact_mod_cast h1

theorem cosLo_sound (k : ℕ) (hk : 2 * k ≤ W) : (cosLo k : ℝ) / S ≤ Real.cos (rad k) := by
  unfold cosLo
  rcases h : Nat.ble W (2 * k) with _ | _
  · have h1 : 2 * k < W := by
      by_contra hcon
      rw [Nat.ble_eq_true_of_le (by omega)] at h
      exact absurd h (by simp)
    unfold W at h1
    rw [Bool.cond_false]
    have hk' : (k : ℝ) ≤ 524287 := by exact_mod_cast (by omega : k ≤ 524287)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    set t : ℝ := k * 31415926536 / 5242880000000000 with ht
    have ht0 : 0 ≤ t := by positivity
    have hpi : π < 3.1415926536 := by
      have := Real.pi_lt_d20; norm_num at this ⊢; linarith
    have hpi' : 3.1415926535 < π := by
      have := Real.pi_gt_d20; norm_num at this ⊢; linarith
    have h2 : rad k ≤ t := by
      rw [ht]; unfold rad Per
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      norm_num at hpi ⊢
      nlinarith
    have h3 : t ≤ π := by
      rw [ht, div_le_iff₀ (by norm_num)]
      norm_num at hpi' ⊢
      nlinarith
    have h4 := (cos_ge t ht0).trans (Real.cos_le_cos_of_nonneg_of_le_pi (rad_nonneg hk0) h3 h2)
    refine le_trans ?_ h4
    set z : ℕ := (k * 31415926536) ^ 2 with hz
    have hD : (0 : ℝ) < cosDen := by unfold cosDen; norm_num
    have hzt : (z : ℝ) = t ^ 2 * 27487790694400000000000000000000 := by
      rw [hz, ht]; push_cast; ring
    refine (div_le_div_of_nonneg_right (cosFrac_le _ _) S_pos.le).trans (le_of_eq ?_)
    unfold cosPos cosNeg cosDen S
    push_cast
    rw [hzt]
    ring
  · rw [Bool.cond_true]
    have : (((-1073741824 : ℤ)) : ℝ) / S = -1 := by unfold S; norm_num
    rw [this]; exact Real.neg_one_le_cos _

/-- Concavity of the cosine up to a square: the chord loses at most `(β - α)² / 8`. -/
theorem cos_chord {α β τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (1 - τ) * Real.cos α + τ * Real.cos β - (β - α) ^ 2 / 8 ≤ Real.cos ((1 - τ) * α + τ * β) := by
  have hc : ConcaveOn ℝ univ fun t : ℝ => Real.cos t - t ^ 2 / 2 := by
    refine concaveOn_of_deriv2_nonpos convex_univ (by fun_prop) (by fun_prop) ?_ ?_
    · have : deriv (fun t : ℝ => Real.cos t - t ^ 2 / 2) = fun t => -Real.sin t - t := by
        funext t
        have := (Real.hasDerivAt_cos t).sub ((hasDerivAt_pow 2 t).div_const 2)
        refine this.deriv.trans ?_; norm_num
      rw [this]; fun_prop
    · intro t _
      have : deriv (fun t : ℝ => Real.cos t - t ^ 2 / 2) = fun t => -Real.sin t - t := by
        funext t
        have := (Real.hasDerivAt_cos t).sub ((hasDerivAt_pow 2 t).div_const 2)
        refine this.deriv.trans ?_; norm_num
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, this]
      have := (Real.hasDerivAt_sin t).neg.sub (hasDerivAt_id t)
      have h' : deriv (fun t : ℝ => -Real.sin t - t) t = -Real.cos t - 1 := this.deriv
      rw [h']
      linarith [Real.neg_one_le_cos t]
  have := hc.2 (mem_univ α) (mem_univ β) (by linarith : 0 ≤ 1 - τ) h0 (by ring)
  simp only [smul_eq_mul] at this
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (β - α)), mul_nonneg (sq_nonneg (1 - 2 * τ)) (sq_nonneg (β - α))]

theorem cos_chord' {α β τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (ha : 0 ≤ α) (ha' : α ≤ π / 2) (hb : 0 ≤ β) (hb' : β ≤ π / 2) :
    (1 - τ) * Real.cos α + τ * Real.cos β ≤ Real.cos ((1 - τ) * α + τ * β) := by
  have := strictConcaveOn_cos_Icc.concaveOn.2 (x := α) (y := β) ⟨by linarith [Real.pi_pos], ha'⟩
    ⟨by linarith [Real.pi_pos], hb'⟩ (by linarith : 0 ≤ 1 - τ) h0 (by ring)
  simpa only [smul_eq_mul] using this

/-- Product of two lines above its chord, up to a quarter of the product of the differences. -/
theorem prod_chord {X₀ X₁ c₀ c₁ K τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hK : 0 ≤ K) (h : (X₀ - X₁) * (c₀ - c₁) ≤ K) :
    (1 - τ) * (X₀ * c₀) + τ * (X₁ * c₁) - K / 4 ≤ ((1 - τ) * X₀ + τ * X₁) * ((1 - τ) * c₀ + τ * c₁) := by
  have h2 : 0 ≤ τ * (1 - τ) := mul_nonneg h0 (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h h2
  nlinarith [mul_nonneg (sq_nonneg (1 - 2 * τ)) hK]

/-! ### Square roots -/

theorem sqrt_line {x y A B τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hA : A ^ 2 ≤ x) (hB : B ^ 2 ≤ y) :
    (1 - τ) * A + τ * B ≤ √((1 - τ) * x + τ * y) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (A - B)), mul_le_mul_of_nonneg_left hA (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left hB h0]

theorem sqrt_line_up {x y A B τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : 4 * x + (A - B) ^ 2 ≤ 4 * A ^ 2) (hB : 4 * y + (A - B) ^ 2 ≤ 4 * B ^ 2) :
    √((1 - τ) * x + τ * y) ≤ (1 - τ) * A + τ * B := by
  apply Real.sqrt_le_iff.2
  constructor
  · have := mul_nonneg (sub_nonneg.2 h1) hA0; have := mul_nonneg h0 hB0; linarith
  · nlinarith [mul_nonneg (sq_nonneg (1 - 2 * τ)) (sq_nonneg (A - B)), mul_le_mul_of_nonneg_left hA (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left hB h0]

/-- Real form of the data of `rootsOK`, at the point `(i + τ) / N`. -/
structure Roots (A₀ A₁ B₀ B₁ U₀ U₁ : ℕ) (x τ : ℝ) : Prop where
  lo : 0 ≤ τ
  hi : τ ≤ 1
  a : ((1 - τ) * A₀ + τ * A₁) / S ≤ √x
  b : ((1 - τ) * B₀ + τ * B₁) / S ≤ √(1 - x)
  u : √(1 - x) ≤ ((1 - τ) * U₀ + τ * U₁) / S

theorem rootsOK_sound {N i A₀ A₁ B₀ B₁ U₀ U₁ : ℕ} (hi : i + 1 ≤ N) (h : rootsOK N i A₀ A₁ B₀ B₁ U₀ U₁ = true)
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : Roots A₀ A₁ B₀ B₁ U₀ U₁ ((i + τ) / N) τ := by
  unfold rootsOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a0, a1⟩, b0⟩, b1⟩, u⟩, u0⟩, u1⟩ := h
  have a0 := Nat.le_of_ble_eq_true a0; have a1 := Nat.le_of_ble_eq_true a1
  have b0 := Nat.le_of_ble_eq_true b0; have b1 := Nat.le_of_ble_eq_true b1
  have u := Nat.le_of_ble_eq_true u
  have u0 := Nat.le_of_ble_eq_true u0; have u1 := Nat.le_of_ble_eq_true u1
  have hS := S_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  have c1 : ((N - i : ℕ) : ℝ) = N - i := Nat.cast_sub (by omega)
  have c2 : ((N - i - 1 : ℕ) : ℝ) = N - i - 1 := by rw [Nat.cast_sub (by omega), c1]; simp
  have c3 : ((U₀ - U₁ : ℕ) : ℝ) = U₀ - U₁ := Nat.cast_sub u
  have a0' : (N : ℝ) * A₀ ^ 2 ≤ i * S ^ 2 := by exact_mod_cast a0
  have a1' : (N : ℝ) * A₁ ^ 2 ≤ (i + 1) * S ^ 2 := by exact_mod_cast a1
  have b0' : (N : ℝ) * B₀ ^ 2 ≤ (N - i) * S ^ 2 := by rw [← c1]; exact_mod_cast b0
  have b1' : (N : ℝ) * B₁ ^ 2 ≤ (N - i - 1) * S ^ 2 := by rw [← c2]; exact_mod_cast b1
  have u0' : 4 * ((N : ℝ) - i) * S ^ 2 + N * (U₀ - U₁) ^ 2 ≤ 4 * N * U₀ ^ 2 := by
    rw [← c1, ← c3]; exact_mod_cast u0
  have u1' : 4 * ((N : ℝ) - i - 1) * S ^ 2 + N * (U₀ - U₁) ^ 2 ≤ 4 * N * U₁ ^ 2 := by
    rw [← c2, ← c3]; exact_mod_cast u1
  have e1 : ((i : ℝ) + τ) / N = (1 - τ) * (i / N) + τ * ((i + 1) / N) := by field_simp; ring
  have e2 : 1 - ((i : ℝ) + τ) / N = (1 - τ) * ((N - i) / N) + τ * ((N - i - 1) / N) := by field_simp; ring
  have sc : ∀ A c : ℝ, (N : ℝ) * A ^ 2 ≤ c * S ^ 2 → (A / S) ^ 2 ≤ c / N := fun A c h => by
    rw [div_pow, div_le_div_iff₀ (by positivity) hN]; linarith
  have ex : ∀ a b : ℝ, ((1 - τ) * a + τ * b) / S = (1 - τ) * (a / S) + τ * (b / S) := fun a b => by ring
  have su : ∀ A c : ℝ, 4 * c * S ^ 2 + (N : ℝ) * (U₀ - U₁) ^ 2 ≤ 4 * N * A ^ 2 →
      4 * (c / N) + ((U₀ : ℝ) / S - U₁ / S) ^ 2 ≤ 4 * (A / S) ^ 2 := fun A c h => by
    have : 4 * (c / N) + ((U₀ : ℝ) / S - U₁ / S) ^ 2 = (4 * c * S ^ 2 + (N : ℝ) * (U₀ - U₁) ^ 2) / (N * S ^ 2) := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have : 4 * (A / S) ^ 2 * (N * S ^ 2) = 4 * N * A ^ 2 := by field_simp
    rw [this]; exact h
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · rw [e1, ex]
    exact sqrt_line h0 h1 (sc _ _ a0') (sc _ _ a1')
  · rw [e2, ex]
    exact sqrt_line h0 h1 (sc _ _ b0') (sc _ _ b1')
  · rw [e2, ex]
    exact sqrt_line_up h0 h1 (by positivity) (by positivity) (su _ _ u0') (su _ _ u1')

/-! ### The chord test -/

theorem bend_sound (a b : ℕ) : (rad b - rad a) ^ 2 / 8 ≤ (bend a b : ℝ) / S := by
  have hS := S_pos
  rw [le_div_iff₀ hS]
  set D := (a - b) + (b - a) with hD
  have hDr : ((D : ℕ) : ℝ) ^ 2 = ((b : ℝ) - a) ^ 2 := by
    rcases le_total a b with h | h
    · have : D = b - a := by omega
      rw [this, Nat.cast_sub h]
    · have : D = a - b := by omega
      rw [this, Nat.cast_sub h]; ring
  have h1 : D ^ 2 * 986960440115348959296 * S < (8 * 27487790694400000000000000000000) * bend a b := by
    unfold bend
    exact Nat.lt_mul_div_succ _ (by norm_num)
  have h1' : (D : ℝ) ^ 2 * 986960440115348959296 * S < (8 * 27487790694400000000000000000000) * bend a b := by
    exact_mod_cast h1
  have hpi : π ^ 2 ≤ 9.86960440115348959296 := by
    have h := Real.pi_lt_d20
    have h' := Real.pi_pos
    have : π ≤ 3.1415926536 := by norm_num at h ⊢; linarith
    calc π ^ 2 ≤ 3.1415926536 ^ 2 := by gcongr
      _ = _ := by norm_num
  have e : (rad b - rad a) ^ 2 / 8 = π ^ 2 * (D : ℝ) ^ 2 / (8 * 274877906944) := by
    rw [hDr]; unfold rad Per; ring
  rw [e, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  have h2 : π ^ 2 * (D : ℝ) ^ 2 * S ≤ 9.86960440115348959296 * (D : ℝ) ^ 2 * S := by gcongr
  norm_num at h2 h1' ⊢
  linarith

theorem lat_eq (h : ℕ) (hh : h ≤ 8192) : latCos h = ((67108864 - h * h : ℕ) : ℝ) / ((67108864 + h * h : ℕ) : ℝ) ∧
    latSin h = ((16384 * h : ℕ) : ℝ) / ((67108864 + h * h : ℕ) : ℝ) := by
  unfold latCos latSin
  rw [Nat.cast_sub (by nlinarith)]
  push_cast
  constructor <;> congr 1 <;> ring

theorem endOK_sound {p q R A X corr : ℕ} {C : ℤ} (h : endOK p q R A X corr C = true) :
    (4 * R + corr : ℝ) ≤ 4 * p * A * S + 4 * q * X * C := by
  unfold endOK at h
  have := of_decide_eq_true h
  have : (((4 * R : ℕ) : ℤ) + corr : ℤ) ≤ ((4 * (p * A * S) : ℕ) : ℤ) + ((4 * (q * X) : ℕ) : ℤ) * C := this
  have h2 : ((((4 * R : ℕ) : ℤ) + corr : ℤ) : ℝ) ≤ ((((4 * (p * A * S) : ℕ) : ℤ) + ((4 * (q * X) : ℕ) : ℤ) * C : ℤ) : ℝ) := by
    exact_mod_cast this
  push_cast at h2
  linarith

attribute [local irreducible] S W cosLo bend latCos latSin in
set_option maxHeartbeats 1000000 in
theorem chordOK_sound {h A₀ A₁ B₀ B₁ U₀ U₁ a₀ a₁ : ℕ} (hh : h ≤ 8192) {x τ : ℝ} (hR : Roots A₀ A₁ B₀ B₁ U₀ U₁ x τ)
    (H : chordOK h A₀ A₁ B₀ B₁ U₀ U₁ a₀ a₁ = true) : HalfOK h x ((1 - τ) * a₀ + τ * a₁) := by
  obtain ⟨t0, t1, ra, rb, ru⟩ := hR
  have hτ : 0 ≤ 1 - τ := by linarith
  unfold chordOK at H
  rw [Bool.or_eq_true] at H
  rcases H with H | H
  · rw [Bool.and_eq_true] at H
    rw [Nat.eq_of_beq_eq_true H.1, Nat.eq_of_beq_eq_true H.2]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact ⟨le_rfl, by unfold Per; norm_num, fun h => absurd h (lt_irrefl _)⟩
  rw [Bool.and_eq_true, Bool.and_eq_true] at H
  obtain ⟨⟨w0, w1⟩, H⟩ := H
  have w0 := Nat.le_of_ble_eq_true w0; have w1 := Nat.le_of_ble_eq_true w1
  have hS := S_pos
  have w0' : 2 * (a₀ : ℝ) ≤ Per := by
    have : ((2 * a₀ : ℕ) : ℝ) ≤ ((W : ℕ) : ℝ) := by exact_mod_cast w0
    unfold W at this; unfold Per; push_cast at this; exact this
  have w1' : 2 * (a₁ : ℝ) ≤ Per := by
    have : ((2 * a₁ : ℕ) : ℝ) ≤ ((W : ℕ) : ℝ) := by exact_mod_cast w1
    unfold W at this; unfold Per; push_cast at this; exact this
  have a0n : (0 : ℝ) ≤ a₀ := Nat.cast_nonneg _
  have a1n : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg _
  refine ⟨by positivity, by nlinarith, fun _ => ?_⟩
  -- the cosine
  set e : ℤ := cond (Nat.ble (4 * a₀) W && Nat.ble (4 * a₁) W) 0 (bend a₀ a₁ : ℤ) with he
  dsimp only at H
  set c₀ : ℤ := cosLo a₀ - e with hc0
  set c₁ : ℤ := cosLo a₁ - e with hc1
  set p := 67108864 - h * h with hp
  set q := 16384 * h with hq
  set R := 759250125 * S * (67108864 + h * h) with hRd
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨⟨E1, E2⟩, E3⟩, E4⟩ := H
  have E1 := endOK_sound E1; have E2 := endOK_sound E2; have E3 := endOK_sound E3; have E4 := endOK_sound E4
  have l0 := cosLo_sound a₀ w0
  have l1 := cosLo_sound a₁ w1
  have hrad : rad ((1 - τ) * a₀ + τ * a₁) = (1 - τ) * rad a₀ + τ * rad a₁ := by unfold rad; ring
  have hcos : ((1 - τ) * c₀ + τ * c₁) / S ≤ Real.cos (rad ((1 - τ) * a₀ + τ * a₁)) := by
    rw [hrad]
    have g0 := mul_le_mul_of_nonneg_left l0 hτ
    have g1 := mul_le_mul_of_nonneg_left l1 t0
    have ex : ((1 - τ) * c₀ + τ * c₁) / (S : ℝ) = (1 - τ) * ((cosLo a₀ : ℝ) / S) + τ * ((cosLo a₁ : ℝ) / S) - e / S := by
      rw [hc0, hc1]; push_cast; ring
    rw [ex]
    rcases hb : (Nat.ble (4 * a₀) W && Nat.ble (4 * a₁) W) with _ | _
    · rw [hb, Bool.cond_false] at he
      have := cos_chord (α := rad a₀) (β := rad a₁) t0 t1
      have h3 := bend_sound a₀ a₁
      rw [he, Int.cast_natCast]
      linarith
    · rw [hb, Bool.cond_true] at he
      rw [Bool.and_eq_true] at hb
      have q0 := Nat.le_of_ble_eq_true hb.1; have q1 := Nat.le_of_ble_eq_true hb.2
      have qq : ∀ a : ℕ, 4 * a ≤ W → rad a ≤ π / 2 := fun a ha => by
        have h4 : ((4 * a : ℕ) : ℝ) ≤ ((W : ℕ) : ℝ) := by exact_mod_cast ha
        unfold W at h4; push_cast at h4
        have := Real.pi_pos
        unfold rad Per
        rw [div_le_iff₀ (by norm_num)]
        nlinarith
      have := cos_chord' (α := rad a₀) (β := rad a₁) t0 t1 (rad_nonneg a0n) (qq _ q0) (rad_nonneg a1n) (qq _ q1)
      rw [he, Int.cast_zero, zero_div]; linarith
  set c : ℝ := ((1 - τ) * c₀ + τ * c₁) with hc
  -- both products
  have hpq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hpp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have main : ∀ X₀ X₁ : ℕ, (4 * (R : ℝ) + ((q * (((X₀ : ℤ) - X₁) * (c₀ - c₁)).toNat : ℕ) : ℝ) ≤ 4 * p * A₀ * S + 4 * q * X₀ * c₀) →
      (4 * (R : ℝ) + ((q * (((X₀ : ℤ) - X₁) * (c₀ - c₁)).toNat : ℕ) : ℝ) ≤ 4 * p * A₁ * S + 4 * q * X₁ * c₁) →
      (R : ℝ) ≤ p * ((1 - τ) * A₀ + τ * A₁) * S + q * (((1 - τ) * X₀ + τ * X₁) * c) := by
    intro X₀ X₁ F0 F1
    set K := (((X₀ : ℤ) - X₁) * (c₀ - c₁)).toNat with hK
    have hK1 : ((X₀ : ℝ) - X₁) * (c₀ - c₁) ≤ K := by
      have := Int.self_le_toNat (((X₀ : ℤ) - X₁) * (c₀ - c₁))
      rw [← hK] at this
      exact_mod_cast this
    have h3 := prod_chord t0 t1 (Nat.cast_nonneg K) hK1
    have h4 := mul_le_mul_of_nonneg_left h3 hpq
    have h5 := mul_le_mul_of_nonneg_left F0 hτ
    have h6 := mul_le_mul_of_nonneg_left F1 t0
    push_cast at h5 h6
    rw [hc]
    linarith
  have P1 := main B₀ B₁ E1 E2
  have P2 := main U₀ U₁ E3 E4
  -- from numbers to the scalar product
  have hprod : p * ((1 - τ) * A₀ + τ * A₁) * S + q * (√(1 - x) * S * c) ≥ (R : ℝ) := by
    rcases le_total 0 c with hc | hc
    · have : ((1 - τ) * B₀ + τ * B₁) * c ≤ √(1 - x) * S * c := by
        apply mul_le_mul_of_nonneg_right _ hc
        rwa [div_le_iff₀ hS] at rb
      have := mul_le_mul_of_nonneg_left this hpq
      linarith
    · have : ((1 - τ) * U₀ + τ * U₁) * c ≤ √(1 - x) * S * c := by
        apply mul_le_mul_of_nonpos_right _ hc
        rwa [le_div_iff₀ hS] at ru
      have := mul_le_mul_of_nonneg_left this hpq
      linarith
  have hM : (0 : ℝ) < ((67108864 + h * h : ℕ) : ℝ) := by positivity
  have hfin : (759250125 : ℝ) / S ≤ latCos h * √x + latSin h * (√(1 - x) * Real.cos (rad ((1 - τ) * a₀ + τ * a₁))) := by
    obtain ⟨L1, L2⟩ := lat_eq h hh
    rw [L1, L2, ← hp, ← hq]
    have k1 : (p : ℝ) * (((1 - τ) * A₀ + τ * A₁) / S) ≤ p * √x := mul_le_mul_of_nonneg_left ra hpp
    have k2 : (q : ℝ) * (√(1 - x) * (c / S)) ≤ q * (√(1 - x) * Real.cos (rad ((1 - τ) * a₀ + τ * a₁))) := by gcongr
    have k3 : (R : ℝ) = 759250125 * S * ((67108864 + h * h : ℕ) : ℝ) := by rw [hRd]; push_cast; ring
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_div_iff₀ hS hM]
    have k4 : (p : ℝ) * (((1 - τ) * A₀ + τ * A₁) / S) * S ^ 2 = p * ((1 - τ) * A₀ + τ * A₁) * S := by field_simp
    have k5 : (q : ℝ) * (√(1 - x) * (c / S)) * S ^ 2 = q * (√(1 - x) * S * c) := by field_simp
    have k6 : (R : ℝ) ≤ (p * √x + q * (√(1 - x) * Real.cos (rad ((1 - τ) * a₀ + τ * a₁)))) * S ^ 2 := by
      have := mul_le_mul_of_nonneg_right (add_le_add k1 k2) (sq_nonneg (S : ℝ))
      rw [add_mul, k4, k5] at this
      linarith
    rw [k3] at k6
    have : 759250125 * ((67108864 + h * h : ℕ) : ℝ) * S ≤
        (p * √x + q * (√(1 - x) * Real.cos (rad ((1 - τ) * a₀ + τ * a₁)))) * S * S := by
      calc _ = 759250125 * (S : ℝ) * ((67108864 + h * h : ℕ) : ℝ) := by ring
        _ ≤ _ := k6
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hS
  have hρ := rho_gt
  have hρ0 : (0 : ℝ) ≤ 759250125 / S := by positivity
  exact ⟨by nlinarith, hρ0.trans hfin⟩

/-! ### The table -/

/-- All half widths of the packed number `P` (left end) and `up P` (right end) are safe. -/
def ArcsOK (radii : List ℕ) (P N i : ℕ) : Prop :=
  ∀ ρ : ℕ, ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
    HalfOK (radii.getD ρ 0) ((i + τ) / N) ((1 - τ) * arc P ρ + τ * arc (up P) ρ)

theorem arc_zero (ρ : ℕ) : arc 0 ρ = 0 := by simp [arc]
theorem up_zero : up 0 = 0 := by simp [up]

theorem arcsOK_zero (radii : List ℕ) (N i : ℕ) : ArcsOK radii 0 N i := by
  intro ρ τ _ _
  rw [up_zero, arc_zero]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  exact ⟨le_rfl, by unfold Per; norm_num, fun h => absurd h (lt_irrefl _)⟩

theorem arc_succ (P ρ : ℕ) : arc P (ρ + 1) = arc (P / 1099511627776) ρ := by
  have e : 2 ^ (40 * (ρ + 1)) = 1099511627776 * 2 ^ (40 * ρ) := by
    rw [mul_add, pow_add, mul_comm (2 ^ (40 * ρ))]; norm_num
  unfold arc
  rw [e, Nat.div_div_eq_div_mul]

theorem arc_at_zero (P : ℕ) : arc P 0 = P % 1048576 := by simp [arc]
theorem arc_up_zero (P : ℕ) : arc (up P) 0 = P / 1048576 % 1048576 := by simp [arc, up]
theorem up_div (P : ℕ) : up P / 1099511627776 = up (P / 1099511627776) := by
  unfold up; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]

theorem chordsOK_nil (A₀ A₁ B₀ B₁ U₀ U₁ P : ℕ) : chordsOK A₀ A₁ B₀ B₁ U₀ U₁ [] P = Nat.beq P 0 := rfl
theorem chordsOK_cons (A₀ A₁ B₀ B₁ U₀ U₁ h P : ℕ) (l : List ℕ) : chordsOK A₀ A₁ B₀ B₁ U₀ U₁ (h :: l) P =
    (chordOK h A₀ A₁ B₀ B₁ U₀ U₁ (P % 1048576) (P / 1048576 % 1048576) &&
      chordsOK A₀ A₁ B₀ B₁ U₀ U₁ l (P / 1099511627776)) := rfl

attribute [local irreducible] arc up chordOK chordsOK in
theorem chordsOK_sound {A₀ A₁ B₀ B₁ U₀ U₁ : ℕ} {x τ : ℝ} (hR : Roots A₀ A₁ B₀ B₁ U₀ U₁ x τ)
    (l : List ℕ) (hl : ∀ h ∈ l, h ≤ 8192) : ∀ P : ℕ, chordsOK A₀ A₁ B₀ B₁ U₀ U₁ l P = true → ∀ ρ,
      HalfOK (l.getD ρ 0) x ((1 - τ) * arc P ρ + τ * arc (up P) ρ) := by
  induction l with
  | nil =>
    intro P H ρ
    rw [chordsOK_nil] at H
    have : P = 0 := Nat.eq_of_beq_eq_true H
    rw [this, up_zero, arc_zero]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    exact ⟨le_rfl, by unfold Per; norm_num, fun h => absurd h (lt_irrefl _)⟩
  | cons h l ih =>
    intro P H ρ
    rw [chordsOK_cons, Bool.and_eq_true] at H
    cases ρ with
    | zero =>
      have := chordOK_sound (hl h (by simp)) hR H.1
      rw [arc_at_zero, arc_up_zero, List.getD_cons_zero]; exact this
    | succ ρ =>
      have := ih (fun h hh => hl h (by simp [hh])) _ H.2 ρ
      rw [arc_succ, arc_succ, up_div, List.getD_cons_succ]; exact this

/-- A checked part of the table, for the interval `[i, i + 1] / N`. -/
def LineOK (radii : List ℕ) : Line → ℕ → ℕ → Prop
  | .nil, _, _ => True
  | .node P _ _ _ _ _ _ l r, N, i => ArcsOK radii P N i ∧ LineOK radii l (2 * N) (2 * i) ∧ LineOK radii r (2 * N) (2 * i + 1)

theorem lineOK_sound {radii : List ℕ} (hr : ∀ h ∈ radii, h ≤ 8192) : ∀ (X : Line) (N i : ℕ), i + 1 ≤ N →
    lineOK radii X N i = true → LineOK radii X N i
  | .nil, _, _, _, _ => trivial
  | .node P A₀ A₁ B₀ B₁ U₀ U₁ l r, N, i, hi, H => by
    unfold lineOK at H
    rw [Bool.and_eq_true, Bool.and_eq_true] at H
    refine ⟨?_, lineOK_sound hr l _ _ (by omega) H.1.2, lineOK_sound hr r _ _ (by omega) H.2⟩
    have h := H.1.1
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [Nat.eq_of_beq_eq_true h]; exact arcsOK_zero _ _ _
    · intro ρ τ t0 t1
      exact chordsOK_sound (rootsOK_sound hi h.1 t0 t1) radii hr P h.2 ρ

theorem LineOK.val {radii : List ℕ} {X : Line} {N i : ℕ} (h : LineOK radii X N i) : ArcsOK radii X.val N i := by
  cases X with
  | nil => exact arcsOK_zero _ _ _
  | node => exact h.1

theorem LineOK.left {radii : List ℕ} {X : Line} {N i : ℕ} (h : LineOK radii X N i) :
    LineOK radii X.left (2 * N) (2 * i) := by
  cases X with
  | nil => trivial
  | node => exact h.2.1

theorem LineOK.right {radii : List ℕ} {X : Line} {N i : ℕ} (h : LineOK radii X N i) :
    LineOK radii X.right (2 * N) (2 * i + 1) := by
  cases X with
  | nil => trivial
  | node => exact h.2.2

end SevenCaps
