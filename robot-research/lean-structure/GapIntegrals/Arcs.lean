import GapIntegrals.Statement

/-!
# The allowed spins (062c section 3)
-/

open MeasureTheory Set
open scoped ENNReal
namespace GapIntegrals

/-- `θ` is within `m` of `c`, modulo `π/2`. -/
def Near (c m θ : ℝ) : Prop := ∃ n : ℤ, |θ - c - n * (Real.pi / 2)| < m

theorem near_add (c m θ : ℝ) (k : ℤ) : Near c m (θ + k * (Real.pi / 2)) ↔ Near c m θ := by
  constructor
  · rintro ⟨n, h⟩; exact ⟨n - k, by push_cast; rwa [show θ - c - (n - k) * (Real.pi / 2) = θ + k * (Real.pi / 2) - c - n * (Real.pi / 2) by ring]⟩
  · rintro ⟨n, h⟩; exact ⟨n + k, by push_cast; rwa [show θ + k * (Real.pi / 2) - c - (n + k) * (Real.pi / 2) = θ - c - n * (Real.pi / 2) by ring]⟩

theorem meas_near (c m : ℝ) : MeasurableSet {θ | Near c m θ} := by
  have : {θ | Near c m θ} = ⋃ n : ℤ, {θ | |θ - c - n * (Real.pi / 2)| < m} := by ext; simp [Near]
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_lt (by fun_prop) measurable_const

/-- Shift of the window for a set with period `π/2`. -/
theorem window {S : Set ℝ} (mS : MeasurableSet S) (p : ∀ θ, ∀ k : ℤ, θ + k * (Real.pi / 2) ∈ S ↔ θ ∈ S) (a b : ℝ) :
    volume (S ∩ Ioc a (a + Real.pi / 2)) = volume (S ∩ Ioc b (b + Real.pi / 2)) := by
  have T : 0 < Real.pi / 2 := by have := Real.pi_pos; linarith
  refine (isAddFundamentalDomain_Ioc T a).measure_set_eq (isAddFundamentalDomain_Ioc T b) mS fun g => ?_
  obtain ⟨g, k, rfl⟩ := g
  ext θ
  have := p θ k
  rw [mem_preimage]
  change (k • (Real.pi / 2)) + θ ∈ S ↔ _
  rw [zsmul_eq_mul, add_comm]; exact this

theorem L_nonneg (U V h : ℝ) : 0 ≤ L U V h := le_max_left _ _

theorem overlap (m m' h c : ℝ) : volume {θ | |θ - c| < m ∧ |θ - c + h| < m'} ≤ ENNReal.ofReal (L m m' |h|) := by
  have sub : {θ | |θ - c| < m ∧ |θ - c + h| < m'} ⊆ Ioo (max (c - m) (c - h - m')) (min (c + m) (c - h + m')) := by
    rintro θ ⟨h1, h2⟩
    rw [abs_lt] at h1 h2
    exact ⟨max_lt (by linarith) (by linarith), lt_min (by linarith) (by linarith)⟩
  refine (measure_mono sub).trans ?_
  rw [Real.volume_Ioo]
  refine ENNReal.ofReal_le_ofReal ((le_min ?_ (le_min ?_ ?_)).trans (le_max_right _ _))
  · linarith [le_max_left (c - m) (c - h - m'), min_le_left (c + m) (c - h + m')]
  · linarith [le_max_right (c - m) (c - h - m'), min_le_right (c + m) (c - h + m')]
  · rcases abs_cases h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · linarith [le_max_left (c - m) (c - h - m'), min_le_right (c + m) (c - h + m')]
    · linarith [le_max_right (c - m) (c - h - m'), min_le_left (c + m) (c - h + m')]

/-- **Two arcs** with half-widths at most `π/4`, centres `γ` apart modulo `π/2`. -/
theorem two_arcs {m m' γ c c' : ℝ} (hm : m ≤ Real.pi / 4) (hm' : m' ≤ Real.pi / 4) (g0 : 0 ≤ γ) (g1 : γ ≤ Real.pi / 2)
    (hc : ∃ k : ℤ, c - c' = γ + k * (Real.pi / 2) ∨ c - c' = -γ + k * (Real.pi / 2)) :
    volume ({θ | Near c m θ ∧ Near c' m' θ} ∩ Ioc 0 (Real.pi / 2)) ≤ ENNReal.ofReal (L m m' γ + L m m' (Real.pi / 2 - γ)) := by
  have T := Real.pi_pos
  have w := window (S := {θ | Near c m θ ∧ Near c' m' θ}) ((meas_near c m).inter (meas_near c' m'))
    (fun θ k => and_congr (near_add c m θ k) (near_add c' m' θ k)) 0 (c - Real.pi / 4)
  rw [zero_add] at w
  rw [w, ENNReal.ofReal_add (L_nonneg _ _ _) (L_nonneg _ _ _)]
  obtain ⟨s, hs, k, hk⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ k : ℤ, c - c' = s * γ + k * (Real.pi / 2) := by
    obtain ⟨k, h | h⟩ := hc
    exacts [⟨1, Or.inl rfl, k, by rw [h]; ring⟩, ⟨-1, Or.inr rfl, k, by rw [h]; ring⟩]
  have e1 := overlap m m' (s * γ) c
  have e2 := overlap m m' (s * (γ - Real.pi / 2)) c
  have a1 : |s * γ| = γ := by rcases hs with rfl | rfl <;> simp [abs_of_nonneg g0]
  have a2 : |s * (γ - Real.pi / 2)| = Real.pi / 2 - γ := by
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_nonpos (by linarith)]; ring
    · rw [show (-1 : ℝ) * (γ - Real.pi / 2) = Real.pi / 2 - γ by ring, abs_of_nonneg (by linarith)]
  rw [a1] at e1; rw [a2] at e2
  refine le_trans (le_trans (measure_mono ?_) (measure_union_le _ _)) (add_le_add e1 e2)
  rintro θ ⟨⟨⟨n, h1⟩, n', h2⟩, h3, h4⟩
  have n0 : n = 0 := by
    rw [abs_lt] at h1
    have b1 : (n : ℝ) < 1 := by by_contra q; push Not at q; nlinarith
    have b2 : (-1 : ℝ) < n := by by_contra q; push Not at q; nlinarith
    have : n < 1 := by exact_mod_cast b1
    have : -1 < n := by exact_mod_cast b2
    omega
  subst n0
  rw [Int.cast_zero, zero_mul, sub_zero] at h1
  have e : θ - c' - n' * (Real.pi / 2) = θ - c + s * γ + ((k - n' : ℤ) : ℝ) * (Real.pi / 2) := by push_cast; linear_combination hk
  rw [e] at h2
  generalize k - n' = j at h2
  have l1 := abs_lt.1 h1
  have l2 := abs_lt.1 h2
  rcases hs with rfl | rfl
  · have b1 : (j : ℝ) < 1 := by by_contra q; push Not at q; nlinarith
    have b2 : (-2 : ℝ) < j := by by_contra q; push Not at q; nlinarith
    have : j < 1 := by exact_mod_cast b1
    have : -2 < j := by exact_mod_cast b2
    rcases (by omega : j = 0 ∨ j = -1) with rfl | rfl
    · left; exact ⟨h1, by simpa using h2⟩
    · right; refine ⟨h1, ?_⟩; rwa [show θ - c + 1 * (γ - Real.pi / 2) = θ - c + 1 * γ + ((-1 : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring]
  · have b1 : (j : ℝ) < 2 := by by_contra q; push Not at q; nlinarith
    have b2 : (-1 : ℝ) < j := by by_contra q; push Not at q; nlinarith
    have : j < 2 := by exact_mod_cast b1
    have : -1 < j := by exact_mod_cast b2
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · left; exact ⟨h1, by simpa using h2⟩
    · right; refine ⟨h1, ?_⟩; rwa [show θ - c + -1 * (γ - Real.pi / 2) = θ - c + -1 * γ + ((1 : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring]

/-- One arc. -/
theorem one_arc {m c : ℝ} (hm : m ≤ Real.pi / 4) (h0 : 0 ≤ m) : volume ({θ | Near c m θ} ∩ Ioc 0 (Real.pi / 2)) ≤ ENNReal.ofReal (2 * m) := by
  have h := two_arcs (m := m) (m' := m) (γ := 0) (c := c) (c' := c) hm hm le_rfl (by have := Real.pi_pos; linarith) ⟨0, Or.inl (by simp)⟩
  have e : {θ | Near c m θ ∧ Near c m θ} = {θ | Near c m θ} := by ext; simp
  rw [e] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold L
  rw [max_eq_right (le_min (by linarith) (le_min (by linarith) (by linarith))), max_eq_left]
  · rw [add_zero]; exact min_le_left _ _
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

/-- **The condition for one ray**: both horizontal coordinates below `cos σ` in units of the horizontal length. -/
theorem near_of {ψ σ : ℝ} (s0 : 0 ≤ σ) (s1 : σ ≤ Real.pi / 2) (h1 : |Real.cos ψ| < Real.cos σ) (h2 : |Real.sin ψ| < Real.cos σ) :
    Near (Real.pi / 4) (Real.pi / 4 - σ) ψ := by
  have T := Real.pi_pos
  have T2 : 0 < Real.pi / 2 := by linarith
  let n := ⌊ψ / (Real.pi / 2)⌋
  have f1 := Int.floor_le (ψ / (Real.pi / 2))
  have f2 := Int.lt_floor_add_one (ψ / (Real.pi / 2))
  rw [le_div_iff₀ T2] at f1
  rw [div_lt_iff₀ T2] at f2
  obtain ⟨r, hr⟩ : ∃ r, r = ψ - n * (Real.pi / 2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; change 0 ≤ ψ - ⌊ψ / (Real.pi / 2)⌋ * (Real.pi / 2); linarith
  have r1 : r < Real.pi / 2 := by rw [hr]; change ψ - ⌊ψ / (Real.pi / 2)⌋ * (Real.pi / 2) < _; linarith
  have key : Real.cos r < Real.cos σ ∧ Real.sin r < Real.cos σ := by
    have e : ψ = r + n * (Real.pi / 2) := by rw [hr]; ring
    have c0 : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have q0 : 0 ≤ Real.sin r := Real.sin_nonneg_of_mem_Icc ⟨r0, by linarith⟩
    clear_value n
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have e' : ψ = r + k * Real.pi := by rw [e]; push_cast; ring
      have a1 : |Real.cos ψ| = Real.cos r := by rw [e', Real.cos_add_int_mul_pi, abs_mul, abs_zpow]; simp [abs_of_nonneg c0]
      have a2 : |Real.sin ψ| = Real.sin r := by rw [e', Real.sin_add_int_mul_pi, abs_mul, abs_zpow]; simp [abs_of_nonneg q0]
      rw [a1] at h1; rw [a2] at h2; exact ⟨h1, h2⟩
    · have e' : ψ = (r + Real.pi / 2) + k * Real.pi := by rw [e]; push_cast; ring
      have a1 : |Real.cos ψ| = Real.sin r := by rw [e', Real.cos_add_int_mul_pi, abs_mul, abs_zpow, Real.cos_add_pi_div_two]; simp [abs_of_nonneg q0]
      have a2 : |Real.sin ψ| = Real.cos r := by rw [e', Real.sin_add_int_mul_pi, abs_mul, abs_zpow, Real.sin_add_pi_div_two]; simp [abs_of_nonneg c0]
      rw [a1] at h1; rw [a2] at h2; exact ⟨h2, h1⟩
  have k1 : σ < r := by
    by_contra q; push Not at q
    exact absurd key.1 (not_lt.2 (Real.cos_le_cos_of_nonneg_of_le_pi r0 (by linarith) q))
  have k2 : σ < Real.pi / 2 - r := by
    by_contra q; push Not at q
    rw [← Real.cos_pi_div_two_sub] at key
    exact absurd key.2 (not_lt.2 (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) q))
  refine ⟨n, ?_⟩
  rw [show ψ - Real.pi / 4 - n * (Real.pi / 2) = r - Real.pi / 4 by rw [hr]; ring, abs_lt]
  constructor <;> linarith

theorem M_bounds (s : ℝ) : 0 ≤ M s ∧ M s ≤ Real.pi / 4 := by
  have T := Real.pi_pos
  unfold M
  split_ifs with h1 h2
  · exact ⟨le_rfl, by linarith⟩
  · have s0 : 0 < s ^ 2 := by by_contra q; push Not at q; nlinarith
    have : Real.arctan √(1 / s ^ 2 - 2) ≤ Real.pi / 4 := by
      rw [← Real.arctan_one]
      refine Real.arctan_strictMono.monotone (Real.sqrt_le_one.2 ?_)
      have : 1 / s ^ 2 ≤ 3 := by rw [div_le_iff₀ s0]; linarith
      linarith
    have := Real.arctan_nonneg.2 (Real.sqrt_nonneg (1 / s ^ 2 - 2))
    constructor <;> linarith
  · exact ⟨by linarith, le_rfl⟩

/-- `s` is the largest coordinate: `p cos ψ`, `p sin ψ` the horizontal ones. -/
theorem near_M {s p ψ : ℝ} (s0 : 0 ≤ s) (p0 : 0 < p) (hp : p ^ 2 = 1 - s ^ 2) (h1 : p * |Real.cos ψ| < s) (h2 : p * |Real.sin ψ| < s)
    (ax : ∀ n : ℤ, ψ ≠ n * (Real.pi / 2)) : Near (Real.pi / 4) (M s) ψ := by
  have cs := Real.cos_sq_add_sin_sq ψ
  have q1 := mul_self_lt_mul_self (by positivity) h1
  have q2 := mul_self_lt_mul_self (by positivity) h2
  have q3 : 1 - s ^ 2 < 2 * s ^ 2 := by
    have : p ^ 2 * (|Real.cos ψ| ^ 2 + |Real.sin ψ| ^ 2) < 2 * s ^ 2 := by nlinarith
    rw [sq_abs, sq_abs, cs, hp] at this; linarith
  unfold M
  rw [ite_eq_right (by linarith)]
  have s2 : 0 < s ^ 2 := by nlinarith
  have s1 : 0 < s := by by_contra k; have : s = 0 := le_antisymm (not_lt.1 k) s0; rw [this] at s2; simp at s2
  split_ifs with h3
  · have e : Real.cos (Real.arctan √(1 / s ^ 2 - 2)) = s / p := by
      have : 0 ≤ 1 / s ^ 2 - 2 := by rw [sub_nonneg, le_div_iff₀ s2]; linarith
      rw [Real.cos_arctan, Real.sq_sqrt this, show 1 + (1 / s ^ 2 - 2) = (p / s) ^ 2 by rw [div_pow, hp]; field_simp; ring,
        Real.sqrt_sq (by positivity), one_div_div]
    refine near_of (Real.arctan_nonneg.2 (Real.sqrt_nonneg _)) (Real.arctan_lt_pi_div_two _).le ?_ ?_ <;> rw [e, lt_div_iff₀ p0] <;> linarith
  · have c1 : |Real.cos ψ| < 1 := by
      refine lt_of_le_of_ne (Real.abs_cos_le_one _) fun q => ?_
      have z : Real.sin ψ = 0 := by rw [← sq_abs (Real.cos ψ), q] at cs; nlinarith [sq_nonneg (Real.sin ψ)]
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 z
      exact ax (2 * n) (by rw [← hn]; push_cast; ring)
    have c2 : |Real.sin ψ| < 1 := by
      refine lt_of_le_of_ne (Real.abs_sin_le_one _) fun q => ?_
      have z : Real.cos ψ = 0 := by rw [← sq_abs (Real.sin ψ), q] at cs; nlinarith [sq_nonneg (Real.cos ψ)]
      obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 z
      exact ax (2 * n + 1) (by rw [hn]; push_cast; ring)
    have := near_of (ψ := ψ) (σ := 0) le_rfl (by have := Real.pi_pos; linarith) (by rwa [Real.cos_zero]) (by rwa [Real.cos_zero])
    rwa [sub_zero] at this

/-- All horizontal coordinates below `1/√2`. -/
theorem near_U {d p ψ : ℝ} (p0 : 0 < p) (hp : p ^ 2 = 1 - d ^ 2) (hd : 2 * d ^ 2 < 1) (h1 : (p * |Real.cos ψ|) ^ 2 < 1 / 2)
    (h2 : (p * |Real.sin ψ|) ^ 2 < 1 / 2) : Near (Real.pi / 4) (U d) ψ := by
  have e : Real.cos (Real.arctan √(1 - 2 * d ^ 2)) = √(1 / 2) / p := by
    rw [Real.cos_arctan, Real.sq_sqrt (by linarith), show 1 + (1 - 2 * d ^ 2) = 2 * p ^ 2 by rw [hp]; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq p0.le,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
    field_simp
  have k : ∀ x : ℝ, 0 ≤ x → (p * x) ^ 2 < 1 / 2 → x < √(1 / 2) / p := fun x x0 h => by
    rw [lt_div_iff₀ p0]; exact Real.lt_sqrt_of_sq_lt (by rwa [mul_comm])
  exact near_of (Real.arctan_nonneg.2 (Real.sqrt_nonneg _)) (Real.arctan_lt_pi_div_two _).le (by rw [e]; exact k _ (abs_nonneg _) h1)
    (by rw [e]; exact k _ (abs_nonneg _) h2)

/-- The centres of the two arcs. -/
theorem centres {a b d p q δ : ℝ} (d0 : d ≠ 0) (p0 : 0 < p) (q0 : 0 < q) (hp : p ^ 2 = 1 - a ^ 2) (hq : q ^ 2 = 1 - b ^ 2)
    (h : a ^ 2 + b ^ 2 + d ^ 2 = 1) (hc : p * q * Real.cos δ = -(a * b)) :
    ∃ k : ℤ, δ = Real.arctan (|a| * |b| / |d|) + k * (Real.pi / 2) ∨ δ = -Real.arctan (|a| * |b| / |d|) + k * (Real.pi / 2) := by
  have pq : (p * q) ^ 2 = d ^ 2 + (a * b) ^ 2 := by rw [mul_pow, hp, hq]; linear_combination -h
  have pq0 : 0 < (p * q) ^ 2 := by positivity
  have c1 : Real.cos δ ^ 2 = (a * b) ^ 2 / (p * q) ^ 2 := by
    rw [eq_div_iff pq0.ne', ← mul_pow, mul_comm (Real.cos δ), hc]; ring
  have c2 : Real.cos (Real.arctan (|a| * |b| / |d|)) ^ 2 = d ^ 2 / (p * q) ^ 2 := by
    rw [Real.cos_sq_arctan, pq, div_pow, mul_pow, sq_abs, sq_abs, sq_abs]
    have : d ^ 2 ≠ 0 := by positivity
    have : d ^ 2 + (a * b) ^ 2 ≠ 0 := by positivity
    have : 1 + a ^ 2 * b ^ 2 / d ^ 2 ≠ 0 := by positivity
    field_simp
  set γ := Real.arctan (|a| * |b| / |d|)
  have e : Real.cos (2 * δ) = Real.cos (Real.pi - 2 * γ) := by
    have s : (a * b) ^ 2 / (p * q) ^ 2 + d ^ 2 / (p * q) ^ 2 = 1 := by rw [← add_div, pq, add_comm, div_self]; rw [← pq]; exact pq0.ne'
    rw [Real.cos_pi_sub, Real.cos_two_mul, Real.cos_two_mul, c1, c2]; linarith
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 e
  · exact ⟨1 - 2 * k, Or.inr (by push_cast; linarith)⟩
  · exact ⟨2 * k - 1, Or.inl (by push_cast; linarith)⟩

end GapIntegrals
