import BridgeIntegral.Statement
import IndependentHoles.Main

/-!
# The coordinates of a bridge (062g sections 1 and 4)
-/

open Set
namespace BridgeIntegral

open Classical in
/-- One orientation. -/
noncomputable def side (σ : Bool) (t p q u v : ℝ) : ℝ :=
  if σ then (if lo p q u v < t ∧ t < up p q u v then 1 else 0) else (if 1 / up p q u v < t ∧ t < 1 / lo p q u v then 1 else 0)

def sg (σ : Bool) : ℝ := if σ then 1 else -1

theorem sg_sq (σ : Bool) : sg σ ^ 2 = 1 := by cases σ <;> simp [sg]
theorem sg_abs (σ : Bool) : |sg σ| = 1 := by cases σ <;> simp [sg]

theorem side_sum (t p q u v : ℝ) : side true t p q u v + side false t p q u v = cnt t p q u v := by simp [side, cnt]
theorem side_nonneg (σ : Bool) (t p q u v : ℝ) : 0 ≤ side σ t p q u v := by unfold side; split_ifs <;> norm_num

/-- The first of three numbers is the largest in absolute value. -/
def Fst (a b c : ℝ) : Prop := |b| < |a| ∧ |c| < |a|

/-- **The interval for the tangent**, 062g section 4. -/
theorem arc {p q u v t : ℝ} (σ : Bool) (p0 : 0 < p) (p1 : p < 1 / 2) (u0 : 0 < u) (u1 : u < 1 / 2) (q0 : 3 / 4 < q) (v0 : 3 / 4 < v) (ht : 0 ≤ t)
    (hf : Fst (R p q * u + sg σ * t * (q + v)) (R p q * v - sg σ * t * (p + u)) (-R p q + sg σ * t * (q * u - p * v)))
    (hg : Fst ((q + v) - sg σ * t * (R p q * u)) (-(p + u) - sg σ * t * (R p q * v)) ((q * u - p * v) + sg σ * t * R p q)) : side σ t p q u v = 1 := by
  have R0 : 0 < R p q := Real.sqrt_pos.2 (by positivity)
  obtain ⟨f1, f2⟩ := hf
  obtain ⟨g1, g2⟩ := hg
  have d1 : 0 < q * (1 + u) + v * (1 - p) := by nlinarith
  have d2 : 0 < R p q * (u + v) := by positivity
  have n1 : 0 < R p q * (1 - u) := mul_pos R0 (by linarith)
  have n2 : 0 < q + v - p - u := by linarith
  generalize hR : R p q = r at *
  have tr : 0 ≤ t * r := by positivity
  unfold side lo up
  rw [hR]
  cases σ
  · simp only [sg, Bool.false_eq_true, ite_false] at *
    rw [ite_eq_left]
    rw [one_div_div, one_div_div, div_lt_iff₀ n2, lt_div_iff₀ n1]
    constructor
    · -- `|u - ta| > v + tb`
      have a1 := (le_abs_self _).trans_lt f1
      have : r * u + -1 * t * (q + v) < 0 := by
        by_contra k
        rw [abs_of_nonneg (not_lt.1 k)] at a1
        nlinarith [mul_nonneg ht (show 0 ≤ q + v by linarith), mul_nonneg ht (show 0 ≤ p + u by linarith), mul_pos R0 (show 0 < v - u by linarith)]
      rw [abs_of_neg this] at a1
      nlinarith
    · have a2 := (neg_abs_le _).trans_lt' (neg_lt_neg g2)
      have : 0 ≤ q + v - -1 * t * (r * u) := by nlinarith [mul_nonneg tr u0.le]
      rw [abs_of_nonneg this] at a2
      nlinarith
  · simp only [sg, ite_true] at *
    rw [ite_eq_left]
    rw [div_lt_iff₀ d1, lt_div_iff₀ d2]
    constructor
    · have a2 := (neg_abs_le _).trans_lt' (neg_lt_neg f2)
      have : 0 ≤ r * u + 1 * t * (q + v) := by have := mul_nonneg ht (show 0 ≤ q + v by linarith); have := mul_pos R0 u0; linarith
      rw [abs_of_nonneg this] at a2
      nlinarith
    · have a1 := (neg_abs_le _).trans_lt' (neg_lt_neg g1)
      have : 0 ≤ q + v - 1 * t * (r * u) := by
        by_contra k
        rw [abs_of_neg (not_le.1 k)] at a1
        nlinarith [mul_nonneg tr (show 0 ≤ v - u by linarith)]
      rw [abs_of_nonneg this] at a1
      nlinarith

/-- Common factors do not matter. -/
theorem Fst.scale {a b c a' b' c' k : ℝ} (h : Fst a b c) (ha : |a| = k * |a'|) (hb : |b| = k * |b'|) (hc : |c| = k * |c'|) (k0 : 0 < k) : Fst a' b' c' := by
  unfold Fst at *; rw [ha, hb, hc] at h
  exact ⟨lt_of_mul_lt_mul_left h.1 k0.le, lt_of_mul_lt_mul_left h.2 k0.le⟩

theorem sgn_cases {s : ℝ} (hs : s ^ 2 = 1) : s = 1 ∨ s = -1 := by
  have : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

theorem sqm {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) : (a * b) ^ 2 = 1 := by rw [mul_pow, ha, hb, mul_one]
theorem sqn {a : ℝ} (ha : a ^ 2 = 1) : (-a) ^ 2 = 1 := by rw [neg_sq, ha]

theorem abs_eq_of {a b s k : ℝ} (hs : s ^ 2 = 1) (k0 : 0 ≤ k) (h : a = s * (k * b)) : |a| = k * |b| := by
  have : |s| = 1 := by rcases sgn_cases hs with h | h <;> simp [h]
  rw [h, abs_mul, this, one_mul, abs_mul, abs_of_nonneg k0]

theorem sg_eqv (a b : Bool) : sg (a == b) = sg a * sg b := by cases a <;> cases b <;> simp [sg]
theorem ex_sg {s : ℝ} (hs : s ^ 2 = 1) : ∃ b, s = sg b := by
  rcases sgn_cases hs with h | h
  exacts [⟨true, by simp [sg, h]⟩, ⟨false, by simp [sg, h]⟩]
theorem ex_sign (x : ℝ) : ∃ s : ℝ, s ^ 2 = 1 ∧ x = s * |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩

/-- **The event of a bridge in coordinates**: `x`, `y` rows with the third entry largest, `n` their common normal; `y + τn`, `n - τy`, `x + ρn`, `n - ρx`
with the first entry largest. -/
def Ev (x y n : Fin 3 → ℝ) (τ ρ : ℝ) : Prop :=
  (Fst (x 2) (x 0) (x 1) ∧ Fst (y 2) (y 0) (y 1)) ∧
  (Fst (y 0 + τ * n 0) (y 1 + τ * n 1) (y 2 + τ * n 2) ∧ Fst (n 0 - τ * y 0) (n 1 - τ * y 1) (n 2 - τ * y 2)) ∧
  (Fst (x 0 + ρ * n 0) (x 1 + ρ * n 1) (x 2 + ρ * n 2) ∧ Fst (n 0 - ρ * x 0) (n 1 - ρ * x 1) (n 2 - ρ * x 2))

set_option maxHeartbeats 2000000 in
/-- The representatives `(p, q, 1)` and `(-u, -v, 1)` with arbitrary signs. -/
theorem core {p q u v X Y t s0 s1 s2 c d τ : ℝ} (x y n : Fin 3 → ℝ) (X0 : 0 < X) (Y0 : 0 < Y) (hX : X * R p q = 1) (hY : Y * R u v = 1)
    (e0 : s0 ^ 2 = 1) (e1 : s1 ^ 2 = 1) (e2 : s2 ^ 2 = 1) (ec : c ^ 2 = 1) (ed : d ^ 2 = 1)
    (x0 : x 0 = s0 * (p * X)) (x1 : x 1 = s1 * (q * X)) (x2 : x 2 = s2 * X)
    (y0 : y 0 = -(s0 * s2 * u * d * Y)) (y1 : y 1 = -(s1 * s2 * v * d * Y)) (y2 : y 2 = d * Y)
    (n0 : n 0 = c * (x 1 * y 2 - x 2 * y 1)) (n1 : n 1 = c * (x 2 * y 0 - x 0 * y 2)) (n2 : n 2 = c * (x 0 * y 1 - x 1 * y 0)) :
    (∀ σ, τ = -(c * s0 * s1 * s2) * sg σ * t → Fst (y 0 + τ * n 0) (y 1 + τ * n 1) (y 2 + τ * n 2) → Fst (n 0 - τ * y 0) (n 1 - τ * y 1) (n 2 - τ * y 2) →
      Fst (R p q * u + sg σ * t * (q + v)) (R p q * v - sg σ * t * (p + u)) (-R p q + sg σ * t * (q * u - p * v)) ∧
      Fst ((q + v) - sg σ * t * (R p q * u)) (-(p + u) - sg σ * t * (R p q * v)) ((q * u - p * v) + sg σ * t * R p q)) ∧
    (∀ σ, τ = c * d * s0 * s1 * sg σ * t → Fst (x 0 + τ * n 0) (x 1 + τ * n 1) (x 2 + τ * n 2) → Fst (n 0 - τ * x 0) (n 1 - τ * x 1) (n 2 - τ * x 2) →
      Fst (R u v * p + sg σ * t * (v + q)) (R u v * q - sg σ * t * (u + p)) (-R u v + sg σ * t * (v * p - u * q)) ∧
      Fst ((v + q) - sg σ * t * (R u v * p)) (-(u + p) - sg σ * t * (R u v * q)) ((v * p - u * q) + sg σ * t * R u v)) := by
  have k0 : 0 < X * Y := mul_pos X0 Y0
  generalize R p q = r at *
  generalize R u v = w at *
  rw [n0, n1, n2, x0, x1, x2, y0, y1, y2]
  constructor
  · intro σ hτ h1 h2
    obtain ⟨T, hT⟩ : ∃ T, T = sg σ * t := ⟨_, rfl⟩
    rw [mul_assoc, ← hT] at hτ
    rw [← hT]
    subst hτ
    clear hT
    refine ⟨h1.scale (abs_eq_of (s := -(s0 * s2 * d)) (sqn (sqm (sqm e0 e2) ed)) k0.le ?_) (abs_eq_of (s := -(s1 * s2 * d)) (sqn (sqm (sqm e1 e2) ed)) k0.le ?_) (abs_eq_of (s := -d) (sqn ed) k0.le ?_) k0,
      h2.scale (abs_eq_of (s := c * s1 * d) (sqm (sqm ec e1) ed) k0.le ?_) (abs_eq_of (s := c * s0 * d) (sqm (sqm ec e0) ed) k0.le ?_) (abs_eq_of (s := c * d * s0 * s1 * s2) (sqm (sqm (sqm (sqm ec ed) e0) e1) e2) k0.le ?_) k0⟩ <;>
    (clear h1 h2
     rcases sgn_cases e0 with rfl | rfl <;> rcases sgn_cases e1 with rfl | rfl <;> rcases sgn_cases e2 with rfl | rfl <;>
      rcases sgn_cases ec with rfl | rfl <;> rcases sgn_cases ed with rfl | rfl <;> first
        | (linear_combination (u * Y) * hX)
        | (linear_combination (-(u * Y)) * hX)
        | (linear_combination (v * Y) * hX)
        | (linear_combination (-(v * Y)) * hX)
        | (linear_combination (Y) * hX)
        | (linear_combination (-(Y)) * hX)
        | (linear_combination (T * u * Y) * hX)
        | (linear_combination (-(T * u * Y)) * hX)
        | (linear_combination (T * v * Y) * hX)
        | (linear_combination (-(T * v * Y)) * hX)
        | (linear_combination (T * Y) * hX)
        | (linear_combination (-(T * Y)) * hX))
  · intro σ hτ h1 h2
    obtain ⟨T, hT⟩ : ∃ T, T = sg σ * t := ⟨_, rfl⟩
    rw [mul_assoc, ← hT] at hτ
    rw [← hT]
    subst hτ
    clear hT
    refine ⟨h1.scale (abs_eq_of (s := s0) e0 k0.le ?_) (abs_eq_of (s := s1) e1 k0.le ?_) (abs_eq_of (s := -s2) (sqn e2) k0.le ?_) k0,
      h2.scale (abs_eq_of (s := c * s1 * d) (sqm (sqm ec e1) ed) k0.le ?_) (abs_eq_of (s := c * s0 * d) (sqm (sqm ec e0) ed) k0.le ?_) (abs_eq_of (s := -(c * d * s0 * s1 * s2)) (sqn (sqm (sqm (sqm (sqm ec ed) e0) e1) e2)) k0.le ?_) k0⟩ <;>
    (clear h1 h2
     rcases sgn_cases e0 with rfl | rfl <;> rcases sgn_cases e1 with rfl | rfl <;> rcases sgn_cases e2 with rfl | rfl <;>
      rcases sgn_cases ec with rfl | rfl <;> rcases sgn_cases ed with rfl | rfl <;> first
        | (linear_combination (p * X) * hY)
        | (linear_combination (-(p * X)) * hY)
        | (linear_combination (q * X) * hY)
        | (linear_combination (-(q * X)) * hY)
        | (linear_combination (X) * hY)
        | (linear_combination (-(X)) * hY)
        | (linear_combination (T * p * X) * hY)
        | (linear_combination (-(T * p * X)) * hY)
        | (linear_combination (T * q * X) * hY)
        | (linear_combination (-(T * q * X)) * hY)
        | (linear_combination (T * X) * hY)
        | (linear_combination (-(T * X)) * hY))

/-- The factor in the weight: `0 < p, u < 1/2`, `1 - pu < q < 1`, and the two counts. -/
def Dom (p q u : ℝ) : Prop := (0 < p ∧ p < 1 / 2) ∧ (0 < u ∧ u < 1 / 2) ∧ 1 - p * u < q ∧ q < 1

theorem side_le (σ : Bool) (t p q u v : ℝ) : side σ t p q u v ≤ 1 := by unfold side; split_ifs <;> norm_num

theorem R_inv {a b c : ℝ} (hc : 0 < c) (h : c ^ 2 * (1 + a ^ 2 + b ^ 2) = 1) : c * R a b = 1 := by
  have : 1 + a ^ 2 + b ^ 2 = (1 / c) ^ 2 := by field_simp; linarith
  unfold R; rw [this, Real.sqrt_sq (by positivity)]; field_simp

theorem small {p q u v : ℝ} (p00 : 0 ≤ p) (p2 : p < 1 / 2) (ua : -(1 / 2) < u ∧ u < 1 / 2) (v1 : v < 1) (q00 : 0 ≤ q) (q1 : q < 1)
    (h : p * u + q * v = 1) : 0 < p ∧ 0 < u ∧ 3 / 4 < q ∧ 3 / 4 < v ∧ 1 - p * u < q := by
  have q0 : 0 < q := by
    rcases q00.lt_or_eq with k | k
    · exact k
    · rw [← k] at h; nlinarith
  have pu : 0 < p * u := by nlinarith
  have p0 : 0 < p := by
    rcases p00.lt_or_eq with k | k
    · exact k
    · rw [← k] at pu; simp at pu
  have u0 : 0 < u := (mul_pos_iff_of_pos_left p0).1 pu
  have pu4 : p * u < 1 / 4 := by nlinarith
  have v0 : 0 < v := by by_contra k; nlinarith
  exact ⟨p0, u0, by nlinarith, by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1000000 in
/-- **062g section 1**: what the event forces, and the orientations. -/
theorem local_sign {x y n : Fin 3 → ℝ} {c ς t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hxy : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0) (ec : c ^ 2 = 1)
    (n0 : n 0 = c * (x 1 * y 2 - x 2 * y 1)) (n1 : n 1 = c * (x 2 * y 0 - x 0 * y 2)) (n2 : n 2 = c * (x 0 * y 1 - x 1 * y 0))
    (eς : ς ^ 2 = 1) (hς : x 0 * x 2 = ς * |x 0 * x 2|) {σ₀ ω₀ : Bool} (h₀ : Ev x y n (sg σ₀ * t) (sg ω₀ * s)) :
    let p := |x 0| / |x 2|; let q := |x 1| / |x 2|; let u := -(ς * y 0 / y 2); let v := (1 - p * u) / q
    Dom p q u ∧ ∃ α β : Bool, ∀ σ ω, Ev x y n (sg σ * t) (sg ω * s) → side (σ == α) t p q u v = 1 ∧ side (ω == β) s u v p q = 1 := by
  intro p q u v
  have nn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    rw [n0, n1, n2]
    linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * ec + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * hx + hy -
      c ^ 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * hxy
  have xn : x 0 * n 0 + x 1 * n 1 + x 2 * n 2 = 0 := by rw [n0, n1, n2]; ring
  have yn : y 0 * n 0 + y 1 * n 1 + y 2 * n 2 = 0 := by rw [n0, n1, n2]; ring
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, ⟨⟨f1, f2⟩, g1, g2⟩, ⟨h1, h2⟩, j1, j2⟩ := h₀
  have X0 : 0 < |x 2| := (abs_nonneg _).trans_lt a1
  have Y0 : 0 < |y 2| := (abs_nonneg _).trans_lt b1
  have p1 : 2 * |x 0| < |x 2| := IndependentHoles.half a2 f1 f2 g1 g2 (by linear_combination hxy + sg σ₀ * t * xn)
    (by linear_combination xn - sg σ₀ * t * hxy) (by linear_combination (1 - (sg σ₀ * t) ^ 2) * yn + sg σ₀ * t * (nn - hy))
  have u1 : 2 * |y 0| < |y 2| := IndependentHoles.half b2 h1 h2 j1 j2 (by linear_combination hxy + sg ω₀ * s * yn)
    (by linear_combination yn - sg ω₀ * s * hxy) (by linear_combination (1 - (sg ω₀ * s) ^ 2) * xn + sg ω₀ * s * (nn - hx))
  obtain ⟨s0, e0, hs0⟩ := ex_sign (x 0)
  obtain ⟨s1, e1, hs1⟩ := ex_sign (x 1)
  obtain ⟨s2, e2, hs2⟩ := ex_sign (x 2)
  obtain ⟨d, ed, hd⟩ := ex_sign (y 2)
  have x20 : x 2 ≠ 0 := abs_pos.1 X0
  have y20 : y 2 ≠ 0 := abs_pos.1 Y0
  have q1 : q < 1 := (div_lt_one X0).2 a2
  have q00 : 0 ≤ q := by positivity
  have p00 : 0 ≤ p := by positivity
  have p2 : p < 1 / 2 := by rw [div_lt_iff₀ X0]; linarith
  have px : p * |x 2| = |x 0| := div_mul_cancel₀ _ X0.ne'
  have qx : q * |x 2| = |x 1| := div_mul_cancel₀ _ X0.ne'
  have uy : y 0 = -(ς * (u * y 2)) := by
    have : u * y 2 = -(ς * y 0) := by simp only [u]; field_simp
    rw [this]; linear_combination -y 0 * eς
  have u2 : |u| < 1 / 2 := by
    have : |y 0| = |u| * |y 2| := by
      rw [uy, abs_neg, abs_mul, abs_mul]; rcases sgn_cases eς with h | h <;> simp [h]
    rw [this] at u1; exact lt_of_mul_lt_mul_right (a := |y 2|) (by linarith) Y0.le
  -- the second coordinate
  let v' := -(s1 * s2 * y 1 / y 2)
  have vy : y 1 = -(s1 * s2 * (v' * y 2)) := by
    have : v' * y 2 = -(s1 * s2 * y 1) := by simp only [v']; field_simp
    rw [this]; linear_combination -(y 1 * s2 ^ 2) * e1 - y 1 * e2
  have v1 : |v'| < 1 := by
    have : |y 1| = |v'| * |y 2| := by
      rw [vy, abs_neg, abs_mul, abs_mul, abs_mul]; rcases sgn_cases e1 with h | h <;> rcases sgn_cases e2 with h' | h' <;> simp [h, h']
    rw [this] at b2; exact lt_of_mul_lt_mul_right (a := |y 2|) (by linarith) Y0.le
  have x0p : x 0 = s0 * (p * |x 2|) := by rw [px]; exact hs0
  have x1q : x 1 = s1 * (q * |x 2|) := by rw [qx]; exact hs1
  have ςp : ς * s2 * (p * |x 2|) = x 0 := by
    -- `x0 x2 = ς |x0| |x2|`
    have h := hς
    rw [abs_mul, ← px] at h
    have k : x 0 * (s2 * |x 2|) = ς * (p * |x 2| * |x 2|) := by rw [← hs2]; exact h
    have k2 : |x 2| * (ς * s2 * (p * |x 2|) - x 0) = 0 := by linear_combination -s2 * k + x 0 * |x 2| * e2
    rcases mul_eq_zero.1 k2 with z | z
    · exact absurd z X0.ne'
    · linarith
  have puqv : p * u + q * v' = 1 := by
    have k : x 2 * y 2 * (1 - p * u - q * v') = 0 := by
      linear_combination hxy - (-y 0 * ςp + ς * s2 * p * |x 2| * uy - s2 * p * |x 2| * u * y 2 * eς + p * u * y 2 * hs2) -
        (y 1 * x1q + s1 * q * |x 2| * vy - s2 * q * |x 2| * v' * y 2 * e1 + q * v' * y 2 * hs2)
    rcases mul_eq_zero.1 k with z | z
    · exact absurd z (mul_ne_zero x20 y20)
    · linarith
  have ua := abs_lt.1 u2
  have va := abs_lt.1 v1
  obtain ⟨p0, u0, q34, v34, quv⟩ := small p00 p2 ua va.2 q00 q1 puqv
  have q0 : 0 < q := by linarith
  have vv' : v = v' := by simp only [v]; rw [div_eq_iff q0.ne']; linarith
  have x00 : x 0 ≠ 0 := fun h => by rw [h, abs_zero] at px; exact absurd px (mul_pos p0 X0).ne'
  have ςs : ς = s0 * s2 := by
    have h : (ς * s2 - s0) * (p * |x 2|) = 0 := by linear_combination ςp + x0p
    rcases mul_eq_zero.1 h with z | z
    · linear_combination s2 * z - ς * e2
    · exact absurd z (mul_pos p0 X0).ne'
  refine ⟨⟨⟨p0, p2⟩, ⟨u0, ua.2⟩, quv, q1⟩, ?_⟩
  have hX : |x 2| * R p q = 1 := R_inv X0 (by
    have h := hx; rw [← sq_abs (x 0), ← sq_abs (x 1), ← sq_abs (x 2), ← px, ← qx] at h; linear_combination h)
  have hY : |y 2| * R u v' = 1 := R_inv Y0 (by
    have h := hy
    rw [← sq_abs (y 2)] at h
    have z0 : y 0 ^ 2 = u ^ 2 * |y 2| ^ 2 := by rw [uy, sq_abs]; linear_combination u ^ 2 * y 2 ^ 2 * eς
    have z1 : y 1 ^ 2 = v' ^ 2 * |y 2| ^ 2 := by
      rw [vy, sq_abs]; linear_combination v' ^ 2 * y 2 ^ 2 * s2 ^ 2 * e1 + v' ^ 2 * y 2 ^ 2 * e2
    rw [z0, z1] at h; linear_combination h)
  have C := fun τ t => core (p := p) (q := q) (u := u) (v := v') (t := t) (τ := τ) x y n X0 Y0 hX hY e0 e1 e2 ec ed x0p x1q hs2
    (by rw [uy, ςs]; nth_rewrite 1 [hd]; ring) (by rw [vy]; nth_rewrite 1 [hd]; ring) hd n0 n1 n2
  obtain ⟨α, hα⟩ := ex_sg (s := -(c * s0 * s1 * s2)) (by rw [neg_sq, mul_pow, mul_pow, mul_pow, ec, e0, e1, e2]; norm_num)
  obtain ⟨β, hβ⟩ := ex_sg (s := c * d * s0 * s1) (by rw [mul_pow, mul_pow, mul_pow, ec, ed, e0, e1]; norm_num)
  have aa := sg_sq α
  have bb := sg_sq β
  rw [vv']
  refine ⟨α, β, fun σ ω h => ?_⟩
  obtain ⟨-, ⟨hf, hg⟩, hh, hj⟩ := h
  constructor
  · obtain ⟨z1, z2⟩ := (C (sg σ * t) t).1 (σ == α) (by rw [hα, sg_eqv]; linear_combination -(sg σ * t) * aa) hf hg
    exact arc _ p0 p2 u0 ua.2 q34 v34 ht z1 z2
  · obtain ⟨z1, z2⟩ := (C (sg ω * s) s).2 (ω == β) (by rw [hβ, sg_eqv]; linear_combination -(sg ω * s) * bb) hh hj
    exact arc _ u0 ua.2 p0 p2 v34 q34 hs z1 z2

open Classical in
/-- The sum over the four orientations. -/
theorem local_count {x y n : Fin 3 → ℝ} {c ς t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hxy : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0) (ec : c ^ 2 = 1)
    (n0 : n 0 = c * (x 1 * y 2 - x 2 * y 1)) (n1 : n 1 = c * (x 2 * y 0 - x 0 * y 2)) (n2 : n 2 = c * (x 0 * y 1 - x 1 * y 0))
    (eς : ς ^ 2 = 1) (hς : x 0 * x 2 = ς * |x 0 * x 2|) :
    let p := |x 0| / |x 2|; let q := |x 1| / |x 2|; let u := -(ς * y 0 / y 2); let v := (1 - p * u) / q
    ∑ σ : Bool, ∑ ω : Bool, (if Ev x y n (sg σ * t) (sg ω * s) then (1 : ℝ) else 0) ≤ if Dom p q u then cnt t p q u v * cnt s u v p q else 0 := by
  intro p q u v
  by_cases h : ∃ σ ω, Ev x y n (sg σ * t) (sg ω * s)
  swap
  · push Not at h
    rw [Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun ω _ => ite_eq_right (h σ ω)]
    rw [← side_sum, ← side_sum]
    split_ifs
    · have := side_nonneg; exact mul_nonneg (add_nonneg (this _ _ _ _ _ _) (this _ _ _ _ _ _)) (add_nonneg (this _ _ _ _ _ _) (this _ _ _ _ _ _))
    · exact le_rfl
  obtain ⟨σ₀, ω₀, h⟩ := h
  obtain ⟨D, α, β, k⟩ := local_sign ht hs hx hy hxy ec n0 n1 n2 eς hς h
  rw [ite_eq_left D]
  have b : ∀ σ ω, (if Ev x y n (sg σ * t) (sg ω * s) then (1 : ℝ) else 0) ≤ side (σ == α) t p q u v * side (ω == β) s u v p q := fun σ ω => by
    split_ifs with e
    · obtain ⟨k1, k2⟩ := k σ ω e
      exact le_of_eq (by rw [k1, k2, mul_one])
    · exact mul_nonneg (side_nonneg _ _ _ _ _ _) (side_nonneg _ _ _ _ _ _)
  refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun ω _ => b σ ω).trans (le_of_eq ?_)
  rw [← side_sum, ← side_sum]
  simp only [Fintype.sum_bool]
  cases α <;> cases β <;> simp <;> ring

end BridgeIntegral
