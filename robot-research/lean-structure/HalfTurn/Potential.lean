import HalfTurn.Words

/-!
# A lower bound for the cost of reaching a frame

`Within w x y z T` is a condition on the unit quaternion `(w, x, y, z)` that holds for every frame that can be reached
from the standard one at cost `T ≤ 90` degrees (`Step.lean`).  Its first part is `w - |x| - |y| - |z| ≥ cos (T/2) - sin (T/2)`;
in particular at a cost below 90 degrees `w > |x| + |y| + |z|`.  The other three parts are needed for the induction: if
`|x y| > |w z|`, then the angles by which the axes 1 and 2 have moved have sum at most `T`. -/

open Real

namespace HalfTurn

/-- Unless `|a b| ≤ |w c|`: the sum of the angles of the two axes `a`, `b` with their first positions is at most `T`. -/
def Pair (w a b c T : ℝ) : Prop :=
  |a * b| ≤ |w * c| ∨ arccos (w ^ 2 + a ^ 2 - b ^ 2 - c ^ 2) + arccos (w ^ 2 + b ^ 2 - a ^ 2 - c ^ 2) ≤ T

structure Within (w x y z T : ℝ) : Prop where
  low : cos (T / 2) - sin (T / 2) ≤ w - |x| - |y| - |z|
  xy : Pair w x y z T
  yz : Pair w y z x T
  zx : Pair w z x y T

/-- Half angles of the two axes. -/
theorem halves {w a b c : ℝ} (h1 : w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ∃ α β, α = arccos (w ^ 2 + a ^ 2 - b ^ 2 - c ^ 2) / 2 ∧ β = arccos (w ^ 2 + b ^ 2 - a ^ 2 - c ^ 2) / 2 ∧
      0 ≤ α ∧ α ≤ π / 2 ∧ 0 ≤ β ∧ β ≤ π / 2 ∧ 0 ≤ cos α ∧ 0 ≤ sin α ∧ 0 ≤ cos β ∧ 0 ≤ sin β ∧
      cos α ^ 2 = w ^ 2 + a ^ 2 ∧ sin α ^ 2 = b ^ 2 + c ^ 2 ∧ cos β ^ 2 = w ^ 2 + b ^ 2 ∧ sin β ^ 2 = a ^ 2 + c ^ 2 := by
  have key : ∀ m : ℝ, -1 ≤ m → m ≤ 1 → 0 ≤ arccos m / 2 ∧ arccos m / 2 ≤ π / 2 ∧ 0 ≤ cos (arccos m / 2) ∧
      0 ≤ sin (arccos m / 2) ∧ cos (arccos m / 2) ^ 2 = (1 + m) / 2 := by
    intro m h1 h2
    have a := arccos_nonneg m
    have b := arccos_le_pi m
    refine ⟨by linarith, by linarith, cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith),
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith), ?_⟩
    rw [cos_sq, show 2 * (arccos m / 2) = arccos m by ring, cos_arccos h1 h2]; ring
  obtain ⟨a1, a2, a3, a4, a5⟩ := key (w ^ 2 + a ^ 2 - b ^ 2 - c ^ 2) (by nlinarith [sq_nonneg w, sq_nonneg a])
    (by nlinarith [sq_nonneg b, sq_nonneg c])
  obtain ⟨b1, b2, b3, b4, b5⟩ := key (w ^ 2 + b ^ 2 - a ^ 2 - c ^ 2) (by nlinarith [sq_nonneg w, sq_nonneg b])
    (by nlinarith [sq_nonneg a, sq_nonneg c])
  refine ⟨_, _, rfl, rfl, a1, a2, b1, b2, a3, a4, b3, b4, by linarith, ?_, by linarith, ?_⟩
  · rw [sin_sq]; linarith
  · rw [sin_sq]; linarith

/-- On the border `w c = a b` the first part gives the bound for the pair. -/
theorem pair_eq {w a b c T : ℝ} (h1 : w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 1) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (w0 : 0 ≤ w) (h : a * b = w * c) (T0 : 0 ≤ T) (T1 : T ≤ π / 2) (hl : cos (T / 2) - sin (T / 2) ≤ w - a - b - c) :
    arccos (w ^ 2 + a ^ 2 - b ^ 2 - c ^ 2) + arccos (w ^ 2 + b ^ 2 - a ^ 2 - c ^ 2) ≤ T := by
  obtain ⟨α, β, ha, hb, α0, α1, β0, β1, p1, p2, p3, p4, e1, e2, e3, e4⟩ := halves h1
  have q1 : cos α * cos β = w := by
    rw [← sq_eq_sq₀ (by positivity) w0, mul_pow, e1, e3]
    linear_combination w ^ 2 * h1 + (a * b + w * c) * h
  have q2 : sin α * sin β = c := by
    rw [← sq_eq_sq₀ (by positivity) c0, mul_pow, e2, e4]
    linear_combination c ^ 2 * h1 + (a * b + w * c) * h
  have q3 : sin α * cos β = b := by
    rw [← sq_eq_sq₀ (by positivity) b0, mul_pow, e2, e3]
    linear_combination b ^ 2 * h1 - (a * b + w * c) * h
  have q4 : cos α * sin β = a := by
    rw [← sq_eq_sq₀ (by positivity) a0, mul_pow, e1, e4]
    linear_combination a ^ 2 * h1 - (a * b + w * c) * h
  have hc : cos (α + β) = w - c := by rw [cos_add, q1, q2]
  have hs : sin (α + β) = b + a := by rw [sin_add, q3, q4]
  by_contra hn
  push Not at hn
  have h2 : T / 2 < α + β := by linarith
  have h3 := cos_lt_cos_of_nonneg_of_le_pi (by linarith : (0 : ℝ) ≤ T / 2) (by linarith) h2
  have h5 : sin (T / 2) ≤ cos (T / 2) := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have h4 : α + β ≤ π / 2 := by
    by_contra hn
    push Not at hn
    have := cos_neg_of_pi_div_two_lt_of_lt hn (by linarith [pi_pos])
    rw [hc] at this
    linarith
  have h6 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ T / 2) h4 h2.le
  rw [hc] at h3
  rw [hs] at h6
  linarith

/-- The polynomial inequality behind `pair_lt`. -/
theorem core {R U d s v : ℝ} (hU : 0 ≤ U) (hR : 0 < R) (hUR : U ≤ R) (h1 : R ^ 2 + U ^ 2 = 1) (hd : 0 < d)
    (hs : (R + d) ^ 2 ≤ s ^ 2) (hv : v ^ 2 = 2 - (R + d) ^ 2 - (U + d) ^ 2 - s ^ 2) :
    0 < U ^ 2 * (R ^ 2 - (R + d) ^ 2 * s ^ 2) - R ^ 2 * ((U + d) ^ 2 * v ^ 2) := by
  have e : U ^ 2 * (R ^ 2 - (R + d) ^ 2 * s ^ 2) - R ^ 2 * ((U + d) ^ 2 * v ^ 2) =
      d ^ 2 * (8 * U * R ^ 3 + (4 * R ^ 3 + 8 * R ^ 2 * U - 4 * R * U ^ 2) * d + (3 * R ^ 2 - U ^ 2) * d ^ 2) +
      (s ^ 2 - (R + d) ^ 2) * (d * (R - U) * (R * (U + d) + U * (R + d))) := by
    rw [hv]
    linear_combination (U ^ 2 * R ^ 2 + 4 * U * R ^ 2 * d + 2 * R ^ 2 * d ^ 2) * h1
  rw [e]
  have a1 : 0 ≤ (s ^ 2 - (R + d) ^ 2) * (d * (R - U) * (R * (U + d) + U * (R + d))) :=
    mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hd.le (by linarith)) (by positivity))
  have a2 : U ^ 2 ≤ R ^ 2 := by nlinarith
  have a3 : 0 < 4 * R ^ 3 + 8 * R ^ 2 * U - 4 * R * U ^ 2 := by
    have : 0 < R ^ 3 := by positivity
    by_cases hU0 : U = 0
    · subst hU0; nlinarith
    · have : 0 < R ^ 2 * U := by positivity
      nlinarith [mul_nonneg hR.le (sub_nonneg.2 a2)]
  have a4 : 0 ≤ (3 * R ^ 2 - U ^ 2) * d ^ 2 := mul_nonneg (by nlinarith) (by positivity)
  have a5 : 0 ≤ 8 * U * R ^ 3 := by positivity
  have : 0 < d ^ 2 * (8 * U * R ^ 3 + (4 * R ^ 3 + 8 * R ^ 2 * U - 4 * R * U ^ 2) * d + (3 * R ^ 2 - U ^ 2) * d ^ 2) := by
    have := mul_pos a3 hd
    positivity
  linarith

/-- The algebra of `pair_lt`: `P = cos (α + β)`, `S = cos (α - β)`, `R = cos (T/2)`, `U = sin (T/2)`. -/
theorem pair_alg {w a b c P S R U : ℝ} (h1 : w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 1) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (w0 : 0 ≤ w) (h : w * c < a * b) (hUR : U ≤ R) (hU : 0 ≤ U) (hR : 0 < R) (hRU : R ^ 2 + U ^ 2 = 1)
    (hl : R - U = w - a - b - c) (hP : R ≤ P) (hPS : P ≤ S) (m : P * S = w ^ 2 - c ^ 2)
    (k : (1 - P ^ 2) * (1 - S ^ 2) = (b ^ 2 - a ^ 2) ^ 2) : False := by
  obtain ⟨d, hd⟩ : ∃ d, w - c = R + d := ⟨w - c - R, by ring⟩
  have hd' : a + b = U + d := by linarith
  have d0 : 0 < d := by
    by_contra hn
    push Not at hn
    have h2 : 0 ≤ w - c := by linarith
    have h3 := mul_self_le_mul_self h2 (by linarith : w - c ≤ R)
    have h4 := mul_self_le_mul_self (by linarith : 0 ≤ a + b) (by linarith : a + b ≤ U)
    nlinarith
  have wc := mul_nonneg w0 c0
  have c1 := core (s := w + c) (v := a - b) hU hR hUR hRU d0 (by rw [← hd]; nlinarith)
    (by rw [← hd, ← hd']; linear_combination 2 * h1)
  rw [← hd, ← hd'] at c1
  have c2 : (R ^ 2 - P ^ 2) * (R ^ 2 - S ^ 2) =
      -(U ^ 2 * (R ^ 2 - (w - c) ^ 2 * (w + c) ^ 2) - R ^ 2 * ((a + b) ^ 2 * (a - b) ^ 2)) := by
    linear_combination (P * S + w ^ 2 - c ^ 2) * (1 - R ^ 2) * m + R ^ 2 * k + (R ^ 2 - (w - c) ^ 2 * (w + c) ^ 2) * hRU
  have c3 : 0 ≤ (R ^ 2 - P ^ 2) * (R ^ 2 - S ^ 2) := by
    apply mul_nonneg_of_nonpos_of_nonpos
    · have := mul_self_le_mul_self hR.le hP; nlinarith
    · have := mul_self_le_mul_self hR.le (hP.trans hPS); nlinarith
  linarith

/-- Beyond the border the bound for the pair is the stronger one: it excludes equality in the first part. -/
theorem pair_lt {w a b c T : ℝ} (h1 : w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 1) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (w0 : 0 ≤ w) (h : w * c < a * b) (T0 : 0 ≤ T) (T1 : T ≤ π / 2) (hl : cos (T / 2) - sin (T / 2) = w - a - b - c)
    (hA : arccos (w ^ 2 + a ^ 2 - b ^ 2 - c ^ 2) + arccos (w ^ 2 + b ^ 2 - a ^ 2 - c ^ 2) ≤ T) : False := by
  obtain ⟨α, β, ha, hb, α0, α1, β0, β1, p1, p2, p3, p4, e1, e2, e3, e4⟩ := halves h1
  have hUR : sin (T / 2) ≤ cos (T / 2) := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have hU : 0 ≤ sin (T / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hR : 0 < cos (T / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hRU : cos (T / 2) ^ 2 + sin (T / 2) ^ 2 = 1 := cos_sq_add_sin_sq _
  have hP : cos (T / 2) ≤ cos (α + β) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have hPS : cos (α + β) ≤ cos (α - β) := by rw [cos_add, cos_sub]; nlinarith [mul_nonneg p2 p4]
  have m : cos (α + β) * cos (α - β) = w ^ 2 - c ^ 2 := by
    rw [cos_add, cos_sub]
    have : (cos α * cos β - sin α * sin β) * (cos α * cos β + sin α * sin β) =
      cos α ^ 2 * cos β ^ 2 - sin α ^ 2 * sin β ^ 2 := by ring
    rw [this, e1, e2, e3, e4]
    linear_combination (w ^ 2 - c ^ 2) * h1
  have k : (1 - cos (α + β) ^ 2) * (1 - cos (α - β) ^ 2) = (b ^ 2 - a ^ 2) ^ 2 := by
    rw [← sin_sq, ← sin_sq, sin_add, sin_sub]
    have : (sin α * cos β + cos α * sin β) ^ 2 * (sin α * cos β - cos α * sin β) ^ 2 =
      (sin α ^ 2 * cos β ^ 2 - cos α ^ 2 * sin β ^ 2) ^ 2 := by ring
    rw [this, e1, e2, e3, e4]
    congr 1
    linear_combination (b ^ 2 - a ^ 2) * h1
  exact pair_alg h1 a0 b0 c0 w0 h hUR hU hR hRU hl hP hPS m k

end HalfTurn
