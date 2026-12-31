import Mathlib.Tactic

/-! Sections 3 and 4: the inequalities.  Two families of positions are left after section 1.  In both `K` is the ratio of the heights at a right
angle, `W = S²`, `L = C² = 1 - W`.

First family (`s` meets `O 0`): `G = 1/(K³-K) > 1`, `H = K²G`; everything follows from `W K ≥ 1`.
Second family (`s` meets `O 2`): with `r = H/K` one has `K² = 1 + 1/r`, `H² = r² + r`, `W = (r²+r)/(r²+r+1)`; `B` and `q` (in the text
`Q/W`) are free.  The two choices of section 4 leave two values of `q` and, for each, two values of `B`. -/

namespace SixNeighbours

/-- The first table of section 4 gives `P ≤ 1`; `c` is the constant summand. -/
theorem first_le {L P c : ℝ} (L0 : 0 < L) (P0 : 0 < P) (c1 : 1 < c) (cL : (c + 1) * L ≤ 1) {j : ℕ}
    (h : 1 / P * L ^ j = 1 ∨ (c + 1 / P) * L ^ j = 1 ∨ L / P * L ^ j = 1) : P ≤ 1 := by
  have L1 : L ≤ 1 := by nlinarith
  have p1 := pow_le_one₀ (n := j) L0.le L1
  have p0 := pow_pos L0 j
  rcases h with h | h | h
  · rw [div_mul_eq_mul_div, div_eq_iff P0.ne'] at h; linarith
  · rcases j with - | j
    · rw [pow_zero, mul_one] at h
      have : 0 < 1 / P := by positivity
      linarith
    · have p2 := pow_le_one₀ (n := j) L0.le L1
      have p3 : L ^ (j + 1) ≤ L := by rw [pow_succ]; nlinarith
      have q0 : 0 < 1 / P := by positivity
      have : 1 ≤ 1 / P := by
        by_contra! con
        have : (c + 1 / P) * L ^ (j + 1) ≤ (c + 1 / P) * L := mul_le_mul_of_nonneg_left p3 (by linarith)
        nlinarith
      rwa [one_le_div P0] at this
  · rw [div_mul_eq_mul_div, div_eq_iff P0.ne'] at h; nlinarith

/-- `W K ≥ 1` turns a bound by a power of `K` into a product above one. -/
theorem big {W K X : ℝ} (W0 : 0 < W) (K1 : 1 ≤ K) (WK : 1 ≤ W * K) {k n : ℕ} (kn : k ≤ n) (hX : K ^ n < X) : W ^ k * X ≠ 1 := by
  have h1 : 1 ≤ W ^ k * K ^ k := by rw [← mul_pow]; exact one_le_pow₀ WK
  have h2 : K ^ k ≤ K ^ n := pow_le_pow_right₀ K1 kn
  have h3 := pow_pos W0 k
  have : W ^ k * K ^ k < W ^ k * X := mul_lt_mul_of_pos_left (h2.trans_lt hX) h3
  intro e
  linarith

/-- The same for an inequality. -/
theorem big' {W K X : ℝ} (W0 : 0 < W) (K1 : 1 ≤ K) (WK : 1 ≤ W * K) {k n : ℕ} (kn : k ≤ n) (hX : K ^ n < X) : ¬W ^ k * X ≤ 1 := by
  have h1 : 1 ≤ W ^ k * K ^ k := by rw [← mul_pow]; exact one_le_pow₀ WK
  have h2 : K ^ k ≤ K ^ n := pow_le_pow_right₀ K1 kn
  have h3 := pow_pos W0 k
  have : W ^ k * K ^ k < W ^ k * X := mul_lt_mul_of_pos_left (h2.trans_lt hX) h3
  linarith

/-- In the first family `W K ≥ 1`: this is `K³ ≤ K + 1`. -/
theorem wk_one {K D : ℝ} (K1 : 1 < K) (hD : K - 1 / K = D) (hK : K ^ 3 < K + 1) : 1 ≤ 1 / (1 + D ^ 2) * K := by
  have K0 : 0 < K := by linarith
  rw [div_mul_eq_mul_div, one_mul, one_le_div (by positivity), ← hD]
  have e : K - (1 + (K - 1 / K) ^ 2) = (K - 1) * (1 + K - K ^ 3) / K ^ 2 := by field_simp; ring
  have : 0 ≤ (K - 1) * (1 + K - K ^ 3) / K ^ 2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

/-- A power of `L = 1/N`. -/
theorem pow_value {N y : ℝ} (N0 : 0 < N) {j : ℕ} (h : y * (1 / N) ^ j = 1) : y = N ^ j := by
  have : (1 / N) ^ j * N ^ j = 1 := by rw [← mul_pow, one_div_mul_cancel N0.ne', one_pow]
  linear_combination N ^ j * h - y * this

/-- **The second family: the choices of section 4 leave four curves**; two of them do not satisfy `1 < K < B < H`, the others are listed here.
`q = 1`, `B = W + 1/r`; or `q = r²` and `B = N/r³` or `B = W + 1/r³`. -/
theorem curves {r B q N : ℝ} (r1 : 1 < r) (hN : N = r ^ 2 + r + 1) (B1 : 1 < B) (BH : B ^ 2 < r ^ 2 + r) (q0 : 0 < q) {i j : ℕ}
    (h1 : N / (B * r * q) * (1 / N) ^ i = 1 ∨ ((r ^ 2 + r) / B + N / (B * r * q)) * (1 / N) ^ i = 1 ∨ 1 / N * (N / (B * r * q)) * (1 / N) ^ i = 1)
    (h2 : q * (1 / N) ^ j = 1 ∨ (r + 1 + q) * (1 / N) ^ j = 1 ∨ q * (1 / N) * (1 / N) ^ j = 1) :
    q = 1 ∧ B = (r ^ 2 + r) / N + 1 / r ∨ q = r ^ 2 ∧ (B = N / r ^ 3 ∨ B = (r ^ 2 + r) / N + 1 / r ^ 3) := by
  have r0 : 0 < r := by linarith
  have B0 : 0 < B := by linarith
  have N3 : 3 < N := by rw [hN]; nlinarith
  have N0 : 0 < N := by linarith
  have big : ∀ j : ℕ, N ≤ N ^ (j + 1) := fun j => le_self_pow₀ (by linarith) (by omega)
  have big2 : ∀ j : ℕ, 3 * N ≤ N ^ (j + 2) := fun j => by have := big j; rw [pow_succ]; nlinarith
  have Q : q = 1 ∨ q = r ^ 2 ∨ N ≤ q := by
    rcases h2 with h | h | h
    · have := pow_value N0 h
      rcases j with - | j
      · left; simpa using this
      · right; right; rw [this]; exact big j
    · have := pow_value N0 h
      rcases j with - | - | j
      · rw [pow_zero] at this; linarith
      · right; left; rw [zero_add, pow_one, hN] at this; linarith
      · right; right; have := big2 j; nlinarith
    · have := pow_value N0 h
      have e : q = N ^ (j + 1) := by rw [pow_succ, ← this]; field_simp
      right; right; rw [e]; exact big j
  have q1 : 1 ≤ q := by rcases Q with e | e | e <;> nlinarith
  have rq : 1 < B * r * q := by
    have := mul_lt_mul'' B1 r1 zero_le_one zero_le_one
    nlinarith
  have small : N / (B * r * q) < N := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  have Z0 : 0 < N / (B * r * q) := by positivity
  have c1 : 1 < (r ^ 2 + r) / B := by rw [one_lt_div B0]; nlinarith
  have c2 : (r ^ 2 + r) / B < N := by rw [div_lt_iff₀ B0]; nlinarith
  have R : B * r * q = N ∨ B = (r ^ 2 + r) / N + 1 / (r * q) := by
    rcases h1 with h | h | h
    · have := pow_value N0 h
      rcases i with - | i
      · left; rw [pow_zero, div_eq_one_iff_eq (by linarith)] at this; exact this.symm
      · have := big i; linarith
    · have := pow_value N0 h
      rcases i with - | - | i
      · rw [pow_zero] at this; linarith
      · right; rw [zero_add, pow_one] at this
        field_simp at this ⊢
        linarith
      · have := big2 i; linarith
    · have := pow_value N0 h
      have e : N / (B * r * q) = N ^ (i + 1) := by rw [pow_succ, ← this]; field_simp
      have := big i; linarith
  rcases Q with rfl | rfl | Q
  · rcases R with R | R
    · exfalso
      rw [mul_one] at R
      have : (B * r) ^ 2 < (r ^ 2 + r) * r ^ 2 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right BH (by positivity)
      rw [R, hN] at this
      nlinarith [pow_pos r0 3]
    · rw [mul_one] at R; exact Or.inl ⟨rfl, R⟩
  · right
    refine ⟨rfl, ?_⟩
    rcases R with R | R
    · left; rw [← R]; field_simp
    · right; rw [R]; congr 2; ring
  · exfalso
    rcases R with R | R
    · nlinarith [mul_lt_mul_of_pos_right (mul_lt_mul'' B1 r1 zero_le_one zero_le_one) q0]
    · have : 1 / (r * q) ≤ 1 / N := one_div_le_one_div_of_le N0 (by nlinarith)
      have e : (r ^ 2 + r) / N + 1 / N = 1 := by rw [← add_div, hN]; field_simp
      linarith

section second
variable {r W : ℝ}

theorem W_ge {c : ℝ} (hW : W = (r ^ 2 + r) / (r ^ 2 + r + 1)) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (hr : ρ ≤ r) (hc : c * (ρ ^ 2 + ρ + 1) ≤ ρ ^ 2 + ρ) (c1 : c ≤ 1) :
    c ≤ W := by
  have := ρ0.trans hr
  rw [hW, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 c1) (show 0 ≤ r ^ 2 + r - (ρ ^ 2 + ρ) by nlinarith)]

theorem W_lt (hr : 0 < r) (hW : W = (r ^ 2 + r) / (r ^ 2 + r + 1)) : W < 1 := by
  rw [hW, div_lt_one (by positivity)]; linarith

/-- On the curve `q = 1`, `B = W + 1/r`, the condition `B < H` gives `r > 1.14`. -/
theorem curve_one (r1 : 1 < r) (hW : W = (r ^ 2 + r) / (r ^ 2 + r + 1)) (BH : (W + 1 / r) ^ 2 < r ^ 2 + r) : 1.14 ≤ r := by
  by_contra! c
  obtain ⟨t, rfl⟩ : ∃ t, r = 1 + t := ⟨r - 1, by ring⟩
  have t0 : 0 < t := by linarith
  have t1 : t < 0.14 := by linarith
  have w : 2 / 3 + 0.3 * t ≤ W := by
    rw [hW, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos t0 t0, mul_nonneg (mul_nonneg t0.le t0.le) (sub_nonneg.2 t1.le)]
  have i : 1 - t ≤ 1 / (1 + t) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have s : 5 / 3 - 0.7 * t ≤ W + 1 / (1 + t) := by linarith
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 5 / 3 - 0.7 * t) s]

/-- On the curve `q = r²`, `B = W + 1/r³`, the condition `B < H` gives `r > 1.07`. -/
theorem curve_two (r1 : 1 < r) (hW : W = (r ^ 2 + r) / (r ^ 2 + r + 1)) (BH : (W + 1 / r ^ 3) ^ 2 < r ^ 2 + r) : 1.07 ≤ r := by
  by_contra! c
  obtain ⟨t, rfl⟩ : ∃ t, r = 1 + t := ⟨r - 1, by ring⟩
  have t0 : 0 < t := by linarith
  have t1 : t < 0.07 := by linarith
  have w : 2 / 3 + 0.3 * t ≤ W := by
    rw [hW, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos t0 t0, mul_nonneg (mul_nonneg t0.le t0.le) (sub_nonneg.2 t1.le)]
  have i : 1 - 3 * t + 5 * t ^ 2 ≤ 1 / (1 + t) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have e : (1 - 3 * t + 5 * t ^ 2) * (1 + t) ^ 3 = 1 - t ^ 2 * (1 - 7 * t - 12 * t ^ 2 - 5 * t ^ 3) := by ring
    have : 0 ≤ 1 - 7 * t - 12 * t ^ 2 - 5 * t ^ 3 := by nlinarith [mul_pos t0 t0, mul_pos (mul_pos t0 t0) t0, mul_nonneg t0.le (sub_nonneg.2 t1.le), mul_nonneg (mul_nonneg t0.le t0.le) (sub_nonneg.2 t1.le)]
    rw [e]; nlinarith [mul_nonneg (sq_nonneg t) this]
  have s : 5 / 3 - 2.7 * t + 5 * t ^ 2 ≤ W + 1 / (1 + t) ^ 3 := by linarith
  have q := mul_self_le_mul_self (by nlinarith : 0 ≤ 5 / 3 - 2.7 * t + 5 * t ^ 2) s
  nlinarith [mul_nonneg t0.le (sub_nonneg.2 t1.le), mul_nonneg (mul_nonneg t0.le t0.le) (sub_nonneg.2 t1.le), mul_pos t0 t0, pow_pos t0 3, pow_pos t0 4]

/-- A product with at most three factors `W`. -/
theorem three {X : ℝ} (W0 : 0 < W) (W1 : W ≤ 1) {k : ℕ} (hk : k ≤ 3) (h : 1 < W ^ 3 * X) : W ^ k * X ≠ 1 := by
  have X0 : 0 < X := (pos_iff_pos_of_mul_pos (by linarith : 0 < W ^ 3 * X)).1 (pow_pos W0 3)
  have := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one W0.le W1 hk) X0.le
  intro e; linarith

set_option maxHeartbeats 1000000 in
/-- **The second family.**  With at most seven projections only one product can be one: seven projections from `Y 3` to `O 3`, on the curve
`q = r²`, `B = W + 1/r³`.  The five lines of `h` are those of `Fig.mixed`. -/
theorem second_family (r1 : 1 < r) (hW : W = (r ^ 2 + r) / (r ^ 2 + r + 1)) {B q : ℝ} (BH : B ^ 2 < r ^ 2 + r)
    (cu : q = 1 ∧ B = W + 1 / r ∨ q = r ^ 2 ∧ (B = (r ^ 2 + r + 1) / r ^ 3 ∨ B = W + 1 / r ^ 3)) {m k : ℕ} (hm : m ≤ 7)
    (h : m = 2 * k ∧ W ^ k * (r + 1 + (r ^ 2 + r + 1) / q) = 1 ∨ m = 2 * k + 1 ∧ W ^ k * (r + 1 + (r ^ 2 + r) / q) = 1 ∨
      m = 2 * k ∧ W ^ k * (B * (r + q)) = 1 ∨ m = 2 * k + 1 ∧ W ^ k * (B * (r + W * q)) = 1 ∨
      2 * k ≤ m ∧ W ^ (k + 1) * (4 * (r ^ 2 + r)) ≤ 1) :
    m = 7 ∧ q = r ^ 2 ∧ B = W + 1 / r ^ 3 ∧ W ^ 3 * (B * (r + W * q)) = 1 := by
  have r0 : 0 < r := by linarith
  have w := W_ge (c := 2 / 3) hW zero_le_one r1.le (by norm_num) (by norm_num)
  have W1 := W_lt r0 hW
  have W0 : 0 < W := by linarith
  have w3 : 8 / 27 ≤ W ^ 3 := by have := pow_le_pow_left₀ (by norm_num) w 3; norm_num at this; linarith
  have WN : W * (r ^ 2 + r + 1) = r ^ 2 + r := by rw [hW]; field_simp
  have q0 : 0 < q := by rcases cu with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> positivity
  -- the products from `X 0`
  have x : 4 ≤ r + 1 + (r ^ 2 + r) / q := by
    rcases cu with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · nlinarith
    · have : (r ^ 2 + r) / r ^ 2 = 1 + 1 / r := by field_simp
      rw [this]
      have : 2 ≤ r + 1 / r := by
        have : r + 1 / r - 2 = (r - 1) ^ 2 / r := by field_simp; ring
        have := div_nonneg (sq_nonneg (r - 1)) r0.le
        linarith
      linarith
  rcases h with ⟨hk, h⟩ | ⟨hk, h⟩ | h | h | ⟨hk, h⟩
  · refine absurd h (three W0 W1.le (by omega) ?_)
    have : (r ^ 2 + r) / q ≤ (r ^ 2 + r + 1) / q := div_le_div_of_nonneg_right (by linarith) q0.le
    nlinarith
  · refine absurd h (three W0 W1.le (by omega) ?_)
    nlinarith
  · obtain ⟨hk, h⟩ := h
    refine absurd h (three W0 W1.le (by omega) ?_)
    rcases cu with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · have r2 := curve_one r1 hW BH
      have w' := W_ge (c := 0.709) hW (by norm_num) r2 (by norm_num) (by norm_num)
      have w3' : 0.356 ≤ W ^ 3 := by have := pow_le_pow_left₀ (by norm_num) w' 3; norm_num at this; linarith
      have e : (W + 1 / r) * (r + 1) = W * r + 1 / r + W + 1 := by field_simp; ring
      have : 0.709 * r + 1 / r ≥ 1.6 := by
        have : 0.709 * r + 1 / r - 1.6 = (0.709 * r ^ 2 - 1.6 * r + 1) / r := by field_simp; ring
        have := div_nonneg (show 0 ≤ 0.709 * r ^ 2 - 1.6 * r + 1 by nlinarith [sq_nonneg (r - 1.128)]) r0.le
        linarith
      rw [e]; nlinarith
    · have e : (r ^ 2 + r + 1) / r ^ 3 * (r + r ^ 2) = (r ^ 2 + r + 1) * (1 + r) / r ^ 2 := by field_simp
      have : 4 ≤ (r ^ 2 + r + 1) * (1 + r) / r ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (r - 1)]
      rw [e]; nlinarith
    · have r2 := curve_two r1 hW BH
      have w' := W_ge (c := 0.688) hW (by norm_num) r2 (by norm_num) (by norm_num)
      have w3' : 0.325 ≤ W ^ 3 := by have := pow_le_pow_left₀ (by norm_num) w' 3; norm_num at this; linarith
      have e : (W + 1 / r ^ 3) * (r + r ^ 2) = W * (r + r ^ 2) + (r + 1) / r ^ 2 := by field_simp; ring
      have : 3.2 ≤ 0.688 * (r + r ^ 2) + (r + 1) / r ^ 2 := by
        have : 0.688 * (r + r ^ 2) + (r + 1) / r ^ 2 - 3.2 = (0.688 * (r + r ^ 2) * r ^ 2 + r + 1 - 3.2 * r ^ 2) / r ^ 2 := by field_simp; ring
        have := div_nonneg (show 0 ≤ 0.688 * (r + r ^ 2) * r ^ 2 + r + 1 - 3.2 * r ^ 2 by
          nlinarith [sq_nonneg (r ^ 2 - 1.3), sq_nonneg (r - 1.14), mul_nonneg r0.le (sq_nonneg (r - 1.14))]) (sq_nonneg r)
        linarith
      have : W * (r + r ^ 2) ≥ 0.688 * (r + r ^ 2) := mul_le_mul_of_nonneg_right w' (by positivity)
      rw [e]; nlinarith
  · obtain ⟨hk, h⟩ := h
    rcases cu with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · refine absurd h (three W0 W1.le (by omega) ?_)
      have r2 := curve_one r1 hW BH
      have w' := W_ge (c := 0.709) hW (by norm_num) r2 (by norm_num) (by norm_num)
      have w3' : 0.356 ≤ W ^ 3 := by have := pow_le_pow_left₀ (by norm_num) w' 3; norm_num at this; linarith
      have e : (W + 1 / r) * (r + W * 1) = 1 + W ^ 2 + W * (r + 1 / r) := by field_simp; ring
      have : 2 ≤ r + 1 / r := by
        have : r + 1 / r - 2 = (r - 1) ^ 2 / r := by field_simp; ring
        have := div_nonneg (sq_nonneg (r - 1)) r0.le
        linarith
      rw [e]
      have : 2.9 ≤ 1 + W ^ 2 + W * (r + 1 / r) := by nlinarith
      nlinarith
    · refine absurd h (three W0 W1.le (by omega) ?_)
      have e : W ^ 3 * ((r ^ 2 + r + 1) / r ^ 3 * (r + W * r ^ 2)) = W ^ 2 * ((r + 1) * (1 / r + W)) := by
        have : W ^ 3 * ((r ^ 2 + r + 1) / r ^ 3 * (r + W * r ^ 2)) = W ^ 2 * ((W * (r ^ 2 + r + 1)) / r ^ 3 * (r + W * r ^ 2)) := by ring
        rw [this, WN]; field_simp
      have w2 : 4 / 9 ≤ W ^ 2 := by nlinarith
      have : 3 ≤ (r + 1) * (1 / r + W) := by
        have : 2 / 3 * r + 1 / r ≥ 1.6 := by
          have : 2 / 3 * r + 1 / r - 1.6 = (2 / 3 * r ^ 2 - 1.6 * r + 1) / r := by field_simp; ring
          have := div_nonneg (show 0 ≤ 2 / 3 * r ^ 2 - 1.6 * r + 1 by nlinarith [sq_nonneg (r - 1.2)]) r0.le
          linarith
        have e : (r + 1) * (1 / r + W) = 1 + 1 / r + W * r + W := by field_simp; ring
        rw [e]; nlinarith
      rw [e]; nlinarith
    · have k3 : k = 3 ∨ k ≤ 2 := by omega
      rcases k3 with rfl | k2
      · exact ⟨hk, rfl, rfl, h⟩
      exfalso
      have r2 := curve_two r1 hW BH
      have w' := W_ge (c := 0.688) hW (by norm_num) r2 (by norm_num) (by norm_num)
      have e : (W + 1 / r ^ 3) * (r + W * r ^ 2) = W * (r + 1 / r) + W ^ 2 * r ^ 2 + 1 / r ^ 2 := by field_simp; ring
      have z1 : 2 ≤ r + 1 / r := by
        have : r + 1 / r - 2 = (r - 1) ^ 2 / r := by field_simp; ring
        have := div_nonneg (sq_nonneg (r - 1)) r0.le
        linarith
      have z2 : 2 * W ≤ W ^ 2 * r ^ 2 + 1 / r ^ 2 := by
        have : W ^ 2 * r ^ 2 + 1 / r ^ 2 - 2 * W = (W * r - 1 / r) ^ 2 := by field_simp; ring
        have := sq_nonneg (W * r - 1 / r)
        linarith
      have z3 : 2.7 ≤ (W + 1 / r ^ 3) * (r + W * r ^ 2) := by rw [e]; nlinarith
      have z4 : 0.47 ≤ W ^ 2 := by nlinarith
      have z5 := pow_le_pow_of_le_one W0.le W1.le k2
      nlinarith
  · exfalso
    have z5 := pow_le_pow_of_le_one W0.le W1.le (by omega : k + 1 ≤ 4)
    have w4 : 16 / 81 ≤ W ^ 4 := by have := pow_le_pow_left₀ (by norm_num) w 4; norm_num at this; linarith
    nlinarith

/-- **The remaining point** has `1.11 < r < 1.15`. -/
theorem point (r1 : 1 < r) (hW : W = (r ^ 2 + r) / (r ^ 2 + r + 1)) (h : W ^ 3 * ((W + 1 / r ^ 3) * (r + W * r ^ 2)) = 1) :
    1.11 < r ∧ r < 1.15 := by
  have r0 : 0 < r := by linarith
  have w := W_ge (c := 2 / 3) hW zero_le_one r1.le (by norm_num) (by norm_num)
  have W0 : 0 < W := by linarith
  have e : (W + 1 / r ^ 3) * (r + W * r ^ 2) = W * (r + 1 / r) + W ^ 2 * r ^ 2 + 1 / r ^ 2 := by field_simp; ring
  rw [e] at h
  constructor
  · by_contra! c
    obtain ⟨t, rfl⟩ : ∃ t, r = 1 + t := ⟨r - 1, by ring⟩
    have t0 : 0 < t := by linarith
    have t1 : t ≤ 0.11 := by linarith
    have w' : W ≤ 2 / 3 + t / 3 := by
      rw [hW, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos t0 t0, pow_pos t0 3]
    have i1 : 1 / (1 + t) ≤ 1 - t + t ^ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos t0 3]
    have i2 : 1 / (1 + t) ^ 2 ≤ 1 - 2 * t + 3 * t ^ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos t0 3, pow_pos t0 4]
    have w1 : W ≤ 0.70334 := by linarith
    have w2 : W ^ 2 ≤ 0.4947 := by nlinarith
    have b : W * (1 + t + 1 / (1 + t)) + W ^ 2 * (1 + t) ^ 2 + 1 / (1 + t) ^ 2 ≤ 2.9014 - 0.54 * t := by
      have b1 : W * (1 + t + 1 / (1 + t)) ≤ 0.70334 * (2 + t ^ 2) := mul_le_mul w1 (by linarith) (by positivity) (by norm_num)
      have b2 : W ^ 2 * (1 + t) ^ 2 ≤ 0.4947 * (1 + t) ^ 2 := mul_le_mul_of_nonneg_right w2 (by positivity)
      nlinarith
    have b0 : 0 < W * (1 + t + 1 / (1 + t)) + W ^ 2 * (1 + t) ^ 2 + 1 / (1 + t) ^ 2 := by positivity
    rcases le_total t 0.08 with c | c
    · have w3 : W ^ 3 ≤ 0.3334 := by
        have := pow_le_pow_left₀ W0.le (show W ≤ 0.69334 by linarith) 3; norm_num at this; linarith
      nlinarith
    · have w3 : W ^ 3 ≤ 0.34794 := by
        have := pow_le_pow_left₀ W0.le w1 3; norm_num at this; linarith
      nlinarith
  · by_contra! c
    have w' := W_ge (c := 0.712) hW (by norm_num) c (by norm_num) (by norm_num)
    have z1 : 2 ≤ r + 1 / r := by
      have : r + 1 / r - 2 = (r - 1) ^ 2 / r := by field_simp; ring
      have := div_nonneg (sq_nonneg (r - 1)) r0.le
      linarith
    have z2 : 2 * W ≤ W ^ 2 * r ^ 2 + 1 / r ^ 2 := by
      have : W ^ 2 * r ^ 2 + 1 / r ^ 2 - 2 * W = (W * r - 1 / r) ^ 2 := by field_simp; ring
      have := sq_nonneg (W * r - 1 / r)
      linarith
    have w3 : 0.3609 ≤ W ^ 3 := by have := pow_le_pow_left₀ (by norm_num) w' 3; norm_num at this; linarith
    have z3 : 2.84 ≤ W * (r + 1 / r) + W ^ 2 * r ^ 2 + 1 / r ^ 2 := by
      have := mul_le_mul_of_nonneg_left z1 W0.le
      linarith
    have := mul_le_mul w3 z3 (by norm_num) (by positivity)
    norm_num at this h
    linarith

/-- **At that point none of the three relations holds that save rays**: `O 1 ⟂ O 2` (`B = r`), `O 2 ⟂ O 3` (`B = K²`), or one neighbour of `s`
for both contacts (`B² = HK`). -/
theorem point_out (r1 : 1 < r) (hW : W = (r ^ 2 + r) / (r ^ 2 + r + 1)) {B : ℝ} (hB : B = W + 1 / r ^ 3)
    (h : W ^ 3 * (B * (r + W * r ^ 2)) = 1) : B ≠ r ∧ B ≠ 1 + 1 / r ∧ B ^ 2 ≠ r + 1 := by
  have r0 : 0 < r := by linarith
  have w := W_ge (c := 2 / 3) hW zero_le_one r1.le (by norm_num) (by norm_num)
  have W1 := W_lt r0 hW
  rw [hB] at h
  obtain ⟨h1, h2⟩ := point r1 hW h
  have i1 : 1 / r ^ 3 ≤ 0.7312 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num) h1.le 3; norm_num at this; linarith
  have i2 : 0.65 ≤ 1 / r ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ r0.le h2.le 3; norm_num at this; linarith
  have w2 : W ≤ 0.7122 := by
    rw [hW, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> rw [hB]
  · intro e; linarith
  · intro e
    have : 1 / r ^ 3 ≤ 1 / r := one_div_le_one_div_of_le r0 (by nlinarith [sq_nonneg (r - 1), mul_pos r0 r0])
    linarith
  · intro e; nlinarith
end second

end SixNeighbours
