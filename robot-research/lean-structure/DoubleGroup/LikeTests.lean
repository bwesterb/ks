import DoubleGroup.Two
import DoubleGroup.Sectors

/-! # The tests of 064t for two positive parameters `0 < s < t` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes PointsBack SecondInterior

namespace DoubleGroup

theorem pick (a b : ℝ) : ∃ n : ℝ, 0 ≤ n ∧ a ≤ n ∧ b ≤ n ∧ (n = 0 ∨ n = a ∨ n = b) := by
  rcases le_total a b with h | h
  · rcases le_total 0 b with c | c
    exacts [⟨b, c, h, le_rfl, by simp⟩, ⟨0, le_rfl, h.trans c, c, by simp⟩]
  · rcases le_total 0 a with c | c
    exacts [⟨a, c, le_rfl, h, by simp⟩, ⟨0, le_rfl, c, h.trans c, by simp⟩]

theorem quo (a : ℝ) {b : ℝ} (b0 : 0 < b) : ∃ c, c * b = a := ⟨a / b, div_mul_cancel₀ _ b0.ne'⟩

/-- A bound just below `M`. -/
theorem below {a b c M : ℝ} (M0 : 0 < M) (ha : a < M) (hb : b < M) (hc : c < M) : ∃ n : ℝ, 0 ≤ n ∧ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ n < M :=
  ⟨max 0 (max a (max b c)), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _), ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _), max_lt M0 (max_lt ha (max_lt hb hc))⟩

variable {u v y z t s : ℝ}

/-- **Both blockers of the third axis** (064t (2)). -/
theorem Conf.two (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (s0 : 0 < s) (st' : s < t) (vz : v ≤ z) (c1 : t * (1 + s * t) < u * v * ((1 + t ^ 2) * (1 + s ^ 2)))
    (c2 : t * (1 + s * t) * (y - s) < v * z * ((1 + t ^ 2) * (1 + s ^ 2))) : False := by
  have t0 := s0.trans st'
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have n0 : 0 < 1 + s ^ 2 := by positivity
  have w0 : 0 < 1 + s * t := by positivity
  obtain ⟨a, ha⟩ := quo 1 u0; obtain ⟨b, hb⟩ := quo (y - s) z0
  obtain ⟨l, hl⟩ := quo t v0; obtain ⟨l', hl'⟩ := quo s v0
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [hl]; exact t0) v0.le
  have l0' : 0 < l' := pos_of_mul_pos_left (by rw [hl']; exact s0) v0.le
  obtain ⟨n, n0', an, bn, or⟩ := pick a b
  have key : n * l * (1 + t * s) < (1 + t ^ 2) * (1 + s ^ 2) := by
    rcases or with rfl | rfl | rfl
    · rw [zero_mul, zero_mul]; positivity
    · refine lt_of_mul_lt_mul_right (?_ : _ * (u * v) < _ * (u * v)) (by positivity)
      have : n * l * (1 + t * s) * (u * v) = (n * u) * (l * v) * (1 + t * s) := by ring
      rw [this, ha, hl]; linarith
    · refine lt_of_mul_lt_mul_right (?_ : _ * (z * v) < _ * (z * v)) (by positivity)
      have : n * l * (1 + t * s) * (z * v) = (n * z) * (l * v) * (1 + t * s) := by ring
      rw [this, hb, hl]; linarith
  have ll : l' ≤ l := le_of_mul_le_mul_right (by rw [hl, hl']; exact st'.le) v0
  have nl := mul_nonneg n0' l0.le
  have nl' := mul_le_mul_of_nonneg_left ll n0'
  have ts := sub_pos.2 st'
  have a1 := mul_le_mul_of_nonneg_right an u0.le; have b1 := mul_le_mul_of_nonneg_right bn z0.le
  have l1 := mul_le_mul_of_nonneg_left vz l0.le; have l2 := mul_le_mul_of_nonneg_left vz l0'.le
  have nv := mul_nonneg n0' v0.le
  refine h.ts u0 v0 z0 (by positivity) l n l' n l0.le l0'.le n0' n0' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ key
  · refine lt_of_mul_lt_mul_right (?_ : _ * (1 + s ^ 2) < _ * (1 + s ^ 2)) n0.le
    have := mul_le_mul_of_nonneg_left (by have := mul_nonneg s0.le ts.le; linarith : 1 + s ^ 2 ≤ 1 + t * s) nl; linarith
  · -- `n s / v < 1 + s²` from the same comparison, as `s (1 + t²) ≤ t (1 + s t)`
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + t ^ 2) < _ * (1 + t ^ 2)) m0.le
    have e : l' * (1 + t ^ 2) ≤ l * (1 + t * s) := le_of_mul_le_mul_right (by rw [mul_right_comm, hl', mul_right_comm, hl]; linarith) v0
    have := mul_le_mul_of_nonneg_left e n0'; linarith
  · have := mul_le_mul_of_nonneg_right nl' (by positivity : 0 ≤ 1 + t * s); linarith

/-- **`A` and the larger parameter** (064t (3)), with cleared denominators. -/
theorem Conf.aC (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (s0 : 0 < s) (st' : s < t) (g : u * y - z ≤ u * s) (jA : u ^ 2 * (s * t) + u * v * s * (1 + t ^ 2) < (1 + u ^ 2) * t ^ 2)
    (fA : s * u * z * (1 + t ^ 2) < (t - y) * ((1 + u ^ 2) * t - u ^ 2 * s)) : False := by
  have t0 := s0.trans st'
  have ts := sub_pos.2 st'
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have u2 := sq_nonneg u
  have hs : 0 < (1 + u ^ 2) * t - u ^ 2 * s := by have := mul_nonneg u2 ts.le; linarith
  have yt : 0 < t - y := pos_of_mul_pos_left ((by positivity : 0 < s * u * z * (1 + t ^ 2)).trans fA) hs.le
  have gB : 0 < u * t + v := by positivity
  have gD : 0 < u * (t - s) := by positivity
  have gE : 0 < u * (t - y) + z := by positivity
  have X0 : 0 < 1 + u ^ 2 + u ^ 2 * t ^ 2 := by positivity
  obtain ⟨l, hl⟩ := quo (1 + u ^ 2 + u ^ 2 * t * s) gD
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [hl]; positivity) gD.le
  obtain ⟨a, ha⟩ := quo (u * t * v - (1 + u ^ 2)) gB; obtain ⟨b, hb⟩ := quo (-(1 + u ^ 2 + u * t * (u * y - z))) gE
  obtain ⟨a', ha'⟩ := quo (u * v * (1 + t ^ 2) - t) gB; obtain ⟨b', hb'⟩ := quo (y - t + u * z * (1 + t ^ 2)) gE
  obtain ⟨n, n0, an, bn, or⟩ := pick a b
  obtain ⟨n', n0', an', bn', or'⟩ := pick a' b'
  obtain ⟨k, hk⟩ := quo 1 u0
  have k0 : 0 < k := pos_of_mul_pos_left (by rw [hk]; exact one_pos) u0.le
  -- the two consequences `p s < 1`, `r s < 1`
  have ps : s * (u * v) < 1 + u ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * t ^ 2 < _ * t ^ 2) (sq_nonneg t)
    have : 0 < u * v * s := by positivity
    have : 0 < u ^ 2 * (s * t) := by positivity
    linarith
  have rs : s * (u * (z - u * y)) < 1 + u ^ 2 := by
    have y1 : 0 < s * u * z := by positivity
    have a1 : s * u * z * t ^ 2 < (t - y) * ((1 + u ^ 2) * t) := by have : 0 < (t - y) * (u ^ 2 * s) := (by positivity); linarith
    have a2 : s * u * z * t < (t - y) * (1 + u ^ 2) := lt_of_mul_lt_mul_right (by linarith : s * u * z * t * t < (t - y) * (1 + u ^ 2) * t) t0.le
    refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
    have : 0 < (1 + u ^ 2) * y + u ^ 2 * s * y * t := by positivity
    linarith
  have na : a < u * t := by refine lt_of_mul_lt_mul_right (?_ : _ * (u * t + v) < _ * (u * t + v)) gB.le; rw [ha]; have := mul_pos (mul_pos u0 t0) (mul_pos u0 t0); linarith
  have nb : b < u * t := by refine lt_of_mul_lt_mul_right (?_ : _ * (u * (t - y) + z) < _ * (u * (t - y) + z)) gE.le; rw [hb]; have := mul_pos (mul_pos u0 t0) (mul_pos u0 t0); linarith
  have um := mul_pos u0 m0
  have na' : a' < u * (1 + t ^ 2) := by refine lt_of_mul_lt_mul_right (?_ : _ * (u * t + v) < _ * (u * t + v)) gB.le; rw [ha']; have := mul_pos um (mul_pos u0 t0); linarith
  have nb' : b' < u * (1 + t ^ 2) := by refine lt_of_mul_lt_mul_right (?_ : _ * (u * (t - y) + z) < _ * (u * (t - y) + z)) gE.le; rw [hb']; have := mul_pos um (mul_pos u0 yt); linarith
  have nn : n < u * t := by rcases or with rfl | rfl | rfl; exacts [mul_pos u0 t0, na, nb]
  have nn' : n' < u * (1 + t ^ 2) := by rcases or' with rfl | rfl | rfl; exacts [um, na', nb']
  have jA' := mul_pos X0 (sub_pos.2 jA)
  have fA' := mul_pos X0 (sub_pos.2 fA)
  have ps' := mul_pos X0 (sub_pos.2 ps)
  have rs' := mul_pos X0 (sub_pos.2 rs)
  have g' := mul_nonneg X0.le (sub_nonneg.2 g)
  have an1 := mul_le_mul_of_nonneg_right an gB.le; have bn1 := mul_le_mul_of_nonneg_right bn gE.le
  have an2 := mul_le_mul_of_nonneg_right an' gB.le; have bn2 := mul_le_mul_of_nonneg_right bn' gE.le
  rw [ha] at an1; rw [hb] at bn1; rw [ha'] at an2; rw [hb'] at bn2
  have nD := mul_nonneg n0 gD.le
  have u3 := pow_pos u0 3
  refine h.at u0 v0 t0 st' gE l n k n' n0 l0.le n0' ?_ (by linarith) an1 ?_ an2 ?_ ?_ (by rw [hl]) bn1 ?_ bn2 ?_ ?_ ?_ ?_ ?_
  · refine le_of_mul_le_mul_right (?_ : _ * (u * (t - s)) ≤ _ * (u * (t - s))) gD
    have e : l * (u * t) * (u * (t - s)) = (l * (u * (t - s))) * (u * t) := by ring
    rw [e, hl]; have := mul_pos (mul_pos u0 s0) X0; linarith
  · refine le_of_mul_le_mul_right (?_ : _ * (u * (t - s)) ≤ _ * (u * (t - s))) gD
    have e : l * (u * t + v) * (u * (t - s)) = (l * (u * (t - s))) * (u * t + v) := by ring
    rw [e, hl]; have := mul_pos (mul_pos u0 s0) X0; have := mul_pos v0 X0; linarith
  · have e : k * (u * t + v) = k * u * t + k * v := by ring
    rw [e, hk]; have := mul_pos k0 v0; have := mul_pos (mul_pos u0 v0) m0; linarith
  · have : 0 < u ^ 2 * t * s := by positivity
    linarith
  · refine le_of_mul_le_mul_right (?_ : _ * (u * (t - s)) ≤ _ * (u * (t - s))) gD
    have e : l * (u * (t - y) + z) * (u * (t - s)) = (l * (u * (t - s))) * (u * (t - y) + z) := by ring
    rw [e, hl]; linarith
  · have e : k * (u * (t - y) + z) = k * u * (t - y) + k * z := by ring
    rw [e, hk]; have := mul_pos k0 z0; have := mul_pos (mul_pos u0 z0) m0; linarith
  · rcases or with rfl | rfl | rfl
    · rw [zero_mul]; exact H0
    · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * t + v) * (u * (t - s))) < _ * ((u * t + v) * (u * (t - s)))) (by positivity)
      have e : n * l * ((u * t + v) * (u * (t - s))) = (n * (u * t + v)) * (l * (u * (t - s))) := by ring
      rw [e, ha, hl]; linarith
    · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * (t - y) + z) * (u * (t - s))) < _ * ((u * (t - y) + z) * (u * (t - s)))) (by positivity)
      have e : n * l * ((u * (t - y) + z) * (u * (t - s))) = (n * (u * (t - y) + z)) * (l * (u * (t - s))) := by ring
      rw [e, hb, hl]; linarith
  · have := mul_lt_mul_of_pos_right nn' k0
    have e : u * (1 + t ^ 2) * k = k * u * (1 + t ^ 2) := by ring
    rw [e, hk] at this; linarith
  · have := mul_lt_mul_of_pos_right nn (mul_pos k0 t0)
    have e : u * t * (k * t) = k * u * t ^ 2 := by ring
    rw [e, hk] at this; have := mul_nonneg u2 m0.le; linarith
  · rcases or' with rfl | rfl | rfl
    · rw [zero_mul, zero_mul]; positivity
    · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * t + v) * (u * (t - s))) < _ * ((u * t + v) * (u * (t - s)))) (by positivity)
      have e : n' * l * t * ((u * t + v) * (u * (t - s))) = (n' * (u * t + v)) * (l * (u * (t - s))) * t := by ring
      rw [e, ha', hl]; linarith
    · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * (t - y) + z) * (u * (t - s))) < _ * ((u * (t - y) + z) * (u * (t - s)))) (by positivity)
      have e : n' * l * t * ((u * (t - y) + z) * (u * (t - s))) = (n' * (u * (t - y) + z)) * (l * (u * (t - s))) * t := by ring
      rw [e, hb', hl]; linarith

/-- **`B` and the smaller parameter**, the exchanged test. -/
theorem Conf.bD (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (s0 : 0 < s) (st' : s < t) (g : (v - z) * t ≤ v * y) (jB : v ^ 2 * s + u * v * (1 + s ^ 2) < (1 + v ^ 2) * t)
    (fB : v * z * (1 + s ^ 2) < (y - s) * ((1 + v ^ 2) * t - v ^ 2 * s)) : False := by
  have t0 := s0.trans st'
  refine h.ex.cd.aC v0 u0 (by positivity) (by positivity) (by positivity) (one_div_lt_one_div_of_lt s0 st') ?_ ?_ ?_
  · rw [show v * (1 / y) - z / y = ((v - z) * t) / (y * t) by field_simp, show v * (1 / t) = v * y / (y * t) by field_simp]; gcongr
  · rw [show v ^ 2 * (1 / t * (1 / s)) + v * u * (1 / t) * (1 + (1 / s) ^ 2) = (v ^ 2 * s + u * v * (1 + s ^ 2)) / (s ^ 2 * t) by field_simp; ring, show (1 + v ^ 2) * (1 / s) ^ 2 = (1 + v ^ 2) * t / (s ^ 2 * t) by field_simp]; gcongr
  · rw [show 1 / t * v * (z / y) * (1 + (1 / s) ^ 2) = v * z * (1 + s ^ 2) / (s ^ 2 * t * y) by field_simp; ring, show (1 / s - 1 / y) * ((1 + v ^ 2) * (1 / s) - v ^ 2 * (1 / t)) = (y - s) * ((1 + v ^ 2) * t - v ^ 2 * s) / (s ^ 2 * t * y) by field_simp]; gcongr

/-- **`B`, `C` and `D`**, the exchange of `Conf.acd`. -/
theorem Conf.bcd (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (s0 : 0 < s) (st' : s < t) {L : ℝ} (L0 : 0 < L) (L1 : v ≤ L * s) (L2 : 1 + v ^ 2 ≤ L * u) (L3 : (1 + v ^ 2) * y ≤ L * (z - v))
    (hz : (t - y) * ((v * s + L) * (1 + s * t)) < z * ((1 + s ^ 2) * (1 + t ^ 2))) : False := by
  have t0 := s0.trans st'
  refine h.ex.cd.acd v0 u0 (by positivity) (by positivity) (by positivity) (one_div_lt_one_div_of_lt s0 st') L0 ?_ L2 ?_ ?_
  · rw [mul_one_div, div_le_iff₀ s0]; exact L1
  · rw [show L * (z / y - v * (1 / y)) = L * (z - v) / y by field_simp, le_div_iff₀ y0]; exact L3
  · rw [show (1 / y - 1 / t) * ((v + 1 / s * L) * (1 + 1 / t * (1 / s))) = (t - y) * ((v * s + L) * (1 + s * t)) / (y * s ^ 2 * t ^ 2) by field_simp; ring, show z / y * ((1 + (1 / t) ^ 2) * (1 + (1 / s) ^ 2)) = z * ((1 + s ^ 2) * (1 + t ^ 2)) / (y * s ^ 2 * t ^ 2) by field_simp; ring]; gcongr

end DoubleGroup
