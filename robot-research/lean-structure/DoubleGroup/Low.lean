import DoubleGroup.Opp

/-! # Opposite signs, below both heights (064v sections 5 to 8) -/

namespace DoubleGroup

variable {u v y z t d : ℝ}

/-- **The case `t = T`, `W = q`, `d t < b`** (064v section 5): `A` and `B` change, `e₁` is added. -/
theorem Conf.six1 (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (t0 : 0 < t) (d0 : 0 < d) (zu : z < u * y) (eT : u * v * t = 1 + u ^ 2) (eW : (1 + v ^ 2) * y = u * (v - z))
    (hg : v * (u * y - z) < 1 + u ^ 2) (c : (1 + v ^ 2) * (d * t) < v ^ 2) : False := by
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have S0 : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
  have uv := mul_pos u0 v0
  have HJ := mul_pos H0 J0
  have c1 : d * ((1 + u ^ 2) * (1 + v ^ 2)) < v ^ 2 * (u * v) := by
    have := mul_lt_mul_of_pos_right c uv; rw [← eT]; linarith
  have g1 : 0 < v - u * d := by
    refine pos_of_mul_pos_right (?_ : 0 < ((1 + u ^ 2) * (1 + v ^ 2)) * (v - u * d)) HJ.le
    have := mul_lt_mul_of_pos_left c1 u0; have := pow_pos v0 3; have := mul_pos (pow_pos u0 2) v0; linarith
  have g2 : 0 < v + u * t := by positivity
  have g3 : 0 < v + u * y - z := by linarith
  have Jt : u * v < (1 + v ^ 2) * t := by
    refine lt_of_mul_lt_mul_left (?_ : u * v * _ < u * v * _) uv.le
    rw [show u * v * ((1 + v ^ 2) * t) = (1 + v ^ 2) * (u * v * t) by ring, eT]; linarith
  have vt : v * (v + u * t) = 1 + u ^ 2 + v ^ 2 := by linarith
  obtain ⟨l, hl⟩ := quo (1 + u ^ 2 + u * v * d) g1; obtain ⟨l', hl'⟩ := quo (u * v + (1 + v ^ 2) * d) g1; obtain ⟨n, hn⟩ := quo ((1 + v ^ 2) * t - u * v) g2
  have uvd := mul_pos uv d0
  have Jd := mul_pos J0 d0
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [hl]; positivity) g1.le
  have l0' : 0 < l' := pos_of_mul_pos_left (by rw [hl']; positivity) g1.le
  have n0 : 0 < n := pos_of_mul_pos_left (by rw [hn]; linarith) g2.le
  have lH : 1 + u ^ 2 ≤ l * v := by have := mul_pos l0 (mul_pos u0 d0); linarith
  have lu : u ≤ l' := by
    refine le_of_mul_le_mul_right (?_ : _ * (v - u * d) ≤ _ * (v - u * d)) g1
    rw [hl']; have := mul_pos (pow_pos u0 2) d0; linarith
  refine h.ab u0 v0 (l₁ := l) (n₁ := 0) (l₂ := l') (n₂ := n) ⟨l0.le, l0'.le, g2, by linarith, g3, by linarith, by have := mul_pos l0 g2; linarith, hn.ge, by have := mul_pos l0' g2; linarith, by linarith, by linarith, by have := mul_pos n0 g1; linarith, by linarith,
    by linarith, by have := mul_pos l0 (sub_pos.2 zu); have := mul_pos v0 (sub_pos.2 zu); linarith, by have := mul_pos n0 g3; linarith, by have := mul_pos l0' g3; linarith, by rw [zero_mul]; exact H0, ?_, by rw [zero_mul, zero_mul]; exact HJ, ?_⟩ {0}
    Set.subsingleton_singleton (by simp) (fun _ => ⟨le_rfl, n0.le, lH, lu⟩) (by simp)
  · refine lt_of_mul_lt_mul_right (?_ : _ * ((v + u * t) * (v - u * d)) < _ * ((v + u * t) * (v - u * d))) (by positivity)
    rw [show n * l' * ((v + u * t) * (v - u * d)) = (n * (v + u * t)) * (l' * (v - u * d)) by ring, hn, hl']
    have := mul_pos S0 (sub_pos.2 c); linarith
  · refine lt_of_mul_lt_mul_right (?_ : _ * ((v + u * t) * (v - u * d)) < _ * ((v + u * t) * (v - u * d))) (by positivity)
    rw [show n * l * (u * v) * ((v + u * t) * (v - u * d)) = (n * (v + u * t)) * (u * v) * (l * (v - u * d)) by ring, hn, hl]
    have e1 : ((1 + v ^ 2) * t - u * v) * (u * v) = 1 + u ^ 2 + v ^ 2 := by linear_combination (1 + v ^ 2) * eT
    rw [e1]
    refine lt_of_mul_lt_mul_left (?_ : v * _ < v * _) v0.le
    rw [show v * ((1 + u ^ 2) * (1 + v ^ 2) * ((v + u * t) * (v - u * d))) = (1 + u ^ 2) * (1 + v ^ 2) * (v * (v + u * t)) * (v - u * d) by ring, vt]
    have i1 : v * (1 + u ^ 2 + u * v * d) < (1 + u ^ 2) * (1 + v ^ 2) * (v - u * d) := by
      refine lt_of_mul_lt_mul_left (?_ : ((1 + u ^ 2) * (1 + v ^ 2)) * _ < ((1 + u ^ 2) * (1 + v ^ 2)) * _) HJ.le
      have a := mul_lt_mul_of_pos_right c1 (by positivity : 0 < u * (v ^ 2 + (1 + u ^ 2) * (1 + v ^ 2)))
      have b : 0 < v ^ 3 * ((1 + u ^ 2) * (1 + v ^ 2)) := by positivity
      have b' : 0 < v ^ 3 * (1 + u ^ 2 + v ^ 2) := by positivity
      linarith
    have := mul_lt_mul_of_pos_left i1 S0; linarith

/-- **The case `t = T`, `W = q`, `d g > P`** (064v section 5): `A` and `B` change, `e₂` is added. -/
theorem Conf.six2 (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (t0 : 0 < t) (d0 : 0 < d) (zu : z < u * y) (dv : v < u * d) (eT : u * v * t = 1 + u ^ 2) (eW : (1 + v ^ 2) * y = u * (v - z))
    (hg : v * (u * y - z) < 1 + u ^ 2) (c : 1 + u ^ 2 < u * d * (u * y - z)) : False := by
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have S0 : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
  have uv := mul_pos u0 v0
  have HJ := mul_pos H0 J0
  have g1 := sub_pos.2 dv
  have g2 : 0 < v + u * t := by positivity
  have g3 : 0 < v + u * y - z := by linarith
  have uvd := mul_pos uv d0
  have Jd := mul_pos J0 d0
  have hv := sub_pos.2 hg
  obtain ⟨l, hl⟩ := quo (1 + u ^ 2 - v * (u * y - z)) g3; obtain ⟨n, hn⟩ := quo (1 + u ^ 2 + u * v * d) g1; obtain ⟨n', hn'⟩ := quo (u * v + (1 + v ^ 2) * d) g1
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [hl]; exact hv) g3.le
  have n0 : 0 < n := pos_of_mul_pos_left (by rw [hn]; positivity) g1.le
  have n0' : 0 < n' := pos_of_mul_pos_left (by rw [hn']; positivity) g1.le
  have nv : v ≤ n := by
    refine le_of_mul_le_mul_right (?_ : _ * (u * d - v) ≤ _ * (u * d - v)) g1
    rw [hn]; have := sq_nonneg u; have := sq_nonneg v; linarith
  have nu : 1 + v ^ 2 ≤ n' * u := by
    refine le_of_mul_le_mul_right (?_ : _ * (u * d - v) ≤ _ * (u * d - v)) g1
    rw [show n' * u * (u * d - v) = (n' * (u * d - v)) * u by ring, hn']; have := mul_pos J0 v0; have := mul_pos (pow_pos u0 2) v0; linarith
  have nt := mul_le_mul_of_nonneg_right nu t0.le
  have nn := mul_pos n0' v0
  -- `v + G = y S / u`
  have y1 : u * (v + u * y - z) = y * (1 + u ^ 2 + v ^ 2) := by linarith
  have c' : 1 + u ^ 2 + u * v * d < d * (y * (1 + u ^ 2 + v ^ 2)) := by rw [← y1]; linarith
  have Jt : u * v < (1 + v ^ 2) * t := by
    refine lt_of_mul_lt_mul_left (?_ : u * v * _ < u * v * _) uv.le
    rw [show u * v * ((1 + v ^ 2) * t) = (1 + v ^ 2) * (u * v * t) by ring, eT]; linarith
  refine h.abn u0 v0 (l₁ := l) (n₁ := n) (l₂ := 0) (n₂ := n') ⟨l0.le, le_rfl, g2, g1, g3, by have := mul_pos n0 g2; linarith, by have := mul_pos l0 g2; linarith, by linarith, by linarith, hn.ge, by have := mul_pos l0 g1; linarith, hn'.ge, by linarith,
    by have := mul_pos n0 g3; linarith, hl.ge, by have := mul_pos n0' g3; linarith, by linarith, ?_, by rw [mul_zero]; exact J0, by rw [mul_zero, zero_mul]; exact HJ, ?_⟩ {1} Set.subsingleton_singleton (by simp) (by simp) (fun _ => ⟨nv, nu⟩)
  · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * d - v) * (v + u * y - z)) < _ * ((u * d - v) * (v + u * y - z))) (by positivity)
    rw [show n * l * ((u * d - v) * (v + u * y - z)) = (n * (u * d - v)) * (l * (v + u * y - z)) by ring, hn, hl]
    have := mul_pos (by positivity : 0 < 1 + u ^ 2 + v ^ 2) (sub_pos.2 c); linarith
  · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * d - v) * (v + u * y - z)) < _ * ((u * d - v) * (v + u * y - z))) (by positivity)
    rw [show n' * l * (u * v) * ((u * d - v) * (v + u * y - z)) = (n' * (u * d - v)) * (l * (v + u * y - z)) * (u * v) by ring, hn', hl]
    refine lt_of_mul_lt_mul_left (?_ : u * _ < u * _) u0.le
    have e1 : u * ((1 + u ^ 2) * (1 + v ^ 2) * ((u * d - v) * (v + u * y - z))) = (1 + u ^ 2) * (1 + v ^ 2) * (u * d - v) * (y * (1 + u ^ 2 + v ^ 2)) := by rw [← y1]; ring
    have e2 : u * (1 + u ^ 2 - v * (u * y - z)) = (1 + u ^ 2 + v ^ 2) * (u - v * y) := by linear_combination (-v) * y1
    have e3 : u * ((u * v + (1 + v ^ 2) * d) * (1 + u ^ 2 - v * (u * y - z)) * (u * v)) = (1 + u ^ 2 + v ^ 2) * ((u * v + (1 + v ^ 2) * d) * (u - v * y) * (u * v)) := by linear_combination ((u * v + (1 + v ^ 2) * d) * (u * v)) * e2
    rw [e1, e3]
    have k : (u * v + (1 + v ^ 2) * d) * (u - v * y) * (u * v) < (1 + u ^ 2) * (1 + v ^ 2) * (u * d - v) * y := by
      have X0 : 0 < (1 + u ^ 2) * (1 + v ^ 2) * (u * d - v) + u * v ^ 2 * (u * v + (1 + v ^ 2) * d) := by positivity
      refine lt_of_mul_lt_mul_left (?_ : d * (1 + u ^ 2 + v ^ 2) * _ < d * (1 + u ^ 2 + v ^ 2) * _) (by positivity)
      have a := mul_lt_mul_of_pos_right c' X0
      have b := mul_pos (mul_pos H0 (mul_pos S0 g1)) S0
      have b' := mul_pos (mul_pos H0 S0) g1
      linarith
    have := mul_lt_mul_of_pos_left k S0; linarith

end DoubleGroup
