import DoubleGroup.OppTests

/-! # Two blockers of the third axis with opposite signs, at or above one of the two heights (064v sections 3 and 4) -/

namespace DoubleGroup

variable {u v y z t d : ℝ}

/-- **Between the two heights** (064v section 3): `v ≤ z < u y`. -/
theorem Conf.mid (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (vz : v ≤ z) (zu : z < u * y) : False := by
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have uv := mul_pos u0 v0
  have G0 := sub_pos.2 zu
  have yt : y ≤ t := by by_contra c; exact h.far' u0 v0 y0 z0 t0 d0 (not_le.1 c) vz
  have dt : 0 < d * t := by positivity
  have uy := mul_le_mul_of_nonneg_left yt u0.le
  rcases lt_or_ge (u * v) ((1 + v ^ 2) * t) with c | c
  · have e : v ^ 2 = (1 + v ^ 2) * (d * t) := by
      rcases h.wB with e | e | e | e | e | e
      · exfalso; linarith
      · exfalso; have := mul_pos J0 d0; linarith
      · exfalso; have := mul_pos J0 y0; have := mul_nonneg u0.le (sub_nonneg.2 vz); linarith
      · linarith
      · exfalso
        have i1 := mul_lt_mul_of_pos_right c y0; have i2 := mul_pos v0 G0; have i3 := mul_pos v0 v0; linarith
      · exfalso; have := mul_pos J0 (mul_pos d0 y0); have := mul_le_mul_of_nonneg_left vz v0.le; linarith
    refine h.neg' u0 v0 y0 z0 t0 d0 ?_ zu c ?_
    · refine lt_of_mul_lt_mul_right (?_ : _ * v < _ * v) v0.le
      have := mul_lt_mul_of_pos_right c d0; linarith
    · have := mul_pos J0 y0; have := mul_nonneg u0.le (sub_nonneg.2 vz); linarith
  have tuv : t < u * v := by have := mul_pos (pow_pos v0 2) t0; linarith
  have hd : 1 + u ^ 2 ≤ u ^ 2 * (d * t) := by
    have big : u * v * t < 1 + u ^ 2 := by
      refine lt_of_mul_lt_mul_left (?_ : (1 + v ^ 2) * _ < (1 + v ^ 2) * _) J0.le
      have := mul_le_mul_of_nonneg_left c uv.le; have := sq_nonneg u; have := sq_nonneg v; linarith
    rcases h.wA with e | e | e | e | e | e
    · exfalso; linarith
    · exfalso; have := mul_pos uv d0; linarith
    · exfalso; have := mul_le_mul_of_nonneg_left uy v0.le; have := mul_pos v0 z0; linarith
    · linarith
    · exfalso; have := mul_pos (mul_pos u0 t0) G0; linarith
    · have := mul_le_mul_of_nonneg_left uy (mul_pos u0 d0).le; have := mul_pos (mul_pos u0 d0) z0; linarith
  have dt1 : 1 < d * t := lt_of_mul_lt_mul_left (by linarith : u ^ 2 * 1 < u ^ 2 * (d * t)) (sq_nonneg u)
  have dv : v < u * d := by
    refine lt_of_mul_lt_mul_left (?_ : u ^ 2 * v * _ < u ^ 2 * v * _) (by positivity)
    have i1 := mul_le_mul_of_nonneg_left hd J0.le; have i2 := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ u ^ 2 * d); have := sq_nonneg u; have := sq_nonneg v; linarith
  obtain ⟨k, hk⟩ := quo 1 u0; obtain ⟨l, hl⟩ := quo t v0; obtain ⟨a, ha⟩ := quo (t + d) v0
  have k0 : 0 < k := pos_of_mul_pos_left (by rw [hk]; exact one_pos) u0.le
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [hl]; exact t0) v0.le
  obtain ⟨n, n0, n1, n2, or⟩ := pick k a
  have a1 := mul_le_mul_of_nonneg_right n1 u0.le; have a2 := mul_le_mul_of_nonneg_right n2 v0.le
  rw [hk] at a1; rw [ha] at a2
  have b1 := mul_le_mul_of_nonneg_left vz l0.le; have b2 := mul_le_mul_of_nonneg_left vz n0
  have kv := mul_pos k0 v0; have kz := mul_pos k0 z0
  have mm : 0 < (1 + t ^ 2) * (1 + d ^ 2) := by positivity
  have t2 : 0 < t ^ 2 * (1 + d ^ 2) := by positivity
  refine h.ts' u0 v0 z0 (by linarith) l k n 0 l0.le n0 k0.le le_rfl hk.ge a1 hl.ge (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ (by rw [zero_mul]; positivity) ?_ (by rw [zero_mul, zero_mul, neg_sq]; exact mm)
  · refine lt_of_mul_lt_mul_right (?_ : _ * (u * v) < _ * (u * v)) uv.le
    rw [show k * l * (u * v) = (k * u) * (l * v) by ring, hk, hl]; have := mul_pos (pow_pos t0 2) uv; linarith
  · rw [neg_sq]
    have dd : (d * t - 1) * d < t * (1 + d ^ 2) := by linarith
    rcases or with rfl | rfl | rfl
    · rw [mul_zero, zero_mul]; exact mm
    · refine lt_of_mul_lt_mul_right (?_ : _ * (u ^ 2 * d) < _ * (u ^ 2 * d)) (by positivity)
      rw [show n * n * (-1 - t * -d) * (u ^ 2 * d) = (n * u) ^ 2 * ((d * t - 1) * d) by ring, hk]
      have i1 : t < u ^ 2 * d := by have := mul_lt_mul_of_pos_left dv u0; linarith
      have i2 := mul_lt_mul_of_pos_right i1 (by positivity : 0 < 1 + d ^ 2)
      have i3 := mul_pos t2 (by positivity : 0 < u ^ 2 * d); linarith
    · refine lt_of_mul_lt_mul_right (?_ : _ * (u * v) < _ * (u * v)) uv.le
      rw [show k * n * (-1 - t * -d) * (u * v) = (k * u) * (n * v) * (d * t - 1) by ring, hk, ha]
      have i1 := mul_lt_mul_of_pos_right tuv mm
      have i2 : d * (t + d) < (1 + t ^ 2) * (1 + d ^ 2) := by have := sq_nonneg (d * t - 1); have := pow_pos t0 2; linarith
      have i3 := mul_lt_mul_of_pos_left i2 t0
      linarith

/-- **The horizontal test for `y = t`**, conditions (4) of 064v. -/
theorem Conf.hor (h : Conf u v t z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (dt : d * t < 1) (c1 : t < u * v * (1 + t ^ 2)) (c2 : t * d < v ^ 2 * ((1 + t ^ 2) * (1 + d ^ 2)))
    (c3 : t * (t + d) < v * z * ((1 + t ^ 2) * (1 + d ^ 2))) : False := by
  have uv := mul_pos u0 v0
  have mm : 0 < (1 + t ^ 2) * (1 + d ^ 2) := by positivity
  have td := mul_pos d0 t0
  obtain ⟨k, hk⟩ := quo 1 u0; obtain ⟨l, hl⟩ := quo t v0; obtain ⟨a, ha⟩ := quo d v0; obtain ⟨b, hb⟩ := quo (t + d) z0
  have k0 : 0 < k := pos_of_mul_pos_left (by rw [hk]; exact one_pos) u0.le
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [hl]; exact t0) v0.le
  have a0 : 0 < a := pos_of_mul_pos_left (by rw [ha]; exact d0) v0.le
  have b0 : 0 < b := pos_of_mul_pos_left (by rw [hb]; positivity) z0.le
  have red : ∀ x : ℝ, 0 ≤ x → x * l < (1 + t ^ 2) * (1 + d ^ 2) → x * l * (1 + t * -d) < (1 + t ^ 2) * (1 + d ^ 2) := fun x x0 h => by
    have := mul_nonneg (mul_nonneg x0 l0.le) td.le; linarith
  have r1 : k * l < 1 + t ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (u * v) < _ * (u * v)) uv.le
    rw [show k * l * (u * v) = (k * u) * (l * v) by ring, hk, hl]; linarith
  have r2 : a * l < (1 + t ^ 2) * (1 + d ^ 2) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (v * v) < _ * (v * v)) (by positivity)
    rw [show a * l * (v * v) = (a * v) * (l * v) by ring, ha, hl]; linarith
  have r3 : b * l < (1 + t ^ 2) * (1 + d ^ 2) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (z * v) < _ * (z * v)) (by positivity)
    rw [show b * l * (z * v) = (b * z) * (l * v) by ring, hb, hl]; linarith
  obtain ⟨n, n0, n1, n2, n3, n4⟩ : ∃ n, 0 ≤ n ∧ k ≤ n ∧ a ≤ n ∧ b ≤ n ∧ n * l < (1 + t ^ 2) * (1 + d ^ 2) := by
    obtain ⟨n, n0, n1, n2, or⟩ := pick k a; obtain ⟨n', n0', n1', n2', or'⟩ := pick n b
    refine ⟨n', n0', n1.trans n1', n2.trans n1', n2', ?_⟩
    have r1' : k * l < (1 + t ^ 2) * (1 + d ^ 2) := by have : 0 < (1 + t ^ 2) * d ^ 2 := (by positivity); linarith
    have z' : 0 * l < (1 + t ^ 2) * (1 + d ^ 2) := by rw [zero_mul]; exact mm
    rcases or' with rfl | rfl | rfl
    · exact z'
    · rcases or with rfl | rfl | rfl; exacts [z', r1', r2]
    · exact r3
  have a1 := mul_le_mul_of_nonneg_right n1 u0.le; have a2 := mul_le_mul_of_nonneg_right n2 v0.le; have a3 := mul_le_mul_of_nonneg_right n3 z0.le
  rw [hk] at a1; rw [ha] at a2; rw [hb] at a3
  have kv := mul_pos k0 v0; have kz := mul_pos k0 z0; have lz := mul_pos l0 z0
  refine h.ts u0 v0 z0 (by linarith) l k 0 n l0.le le_rfl k0.le n0 hk.ge a1 hl.ge (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) r1 (by rw [mul_zero]; positivity) (by rw [mul_zero, zero_mul]; positivity)
    (by rw [neg_sq]; exact red n n0 n4)

/-- **At or above both heights** (064v section 4), for `d t < 1`. -/
theorem Conf.high1 (h : Conf u v t z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (dt : d * t < 1) (zu : u * t ≤ z) : False := by
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have uv := mul_pos u0 v0
  have ut := mul_pos u0 t0
  have td := mul_pos d0 t0
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have mm : 1 + t ^ 2 ≤ (1 + t ^ 2) * (1 + d ^ 2) := by have : 0 < (1 + t ^ 2) * d ^ 2 := (by positivity); linarith
  have tt : t * (t + d) < 1 + t ^ 2 := by linarith
  have cs : u * v * t = 1 + u ^ 2 ∨ u * t * z = 1 + u ^ 2 + u ^ 2 * t ^ 2 := by
    have g := sub_nonneg.2 zu
    rcases h.wA with e | e | e | e | e | e
    · exact Or.inl e
    · exfalso; have := mul_pos uv d0; linarith
    · exfalso; have := mul_nonneg v0.le g; linarith
    · exfalso; have := mul_lt_mul_of_pos_left dt (pow_pos u0 2); linarith
    · exact Or.inr (by linarith)
    · exfalso; have := mul_nonneg (mul_pos u0 d0).le g; linarith
  rcases cs with e | e
  · have vt : 2 ≤ v * t := le_of_mul_le_mul_left (by have := sq_nonneg (u - 1); linarith : u * 2 ≤ u * (v * t)) u0
    have v2 : 1 < v ^ 2 * (1 + t ^ 2) := by have := pow_le_pow_left₀ (by norm_num) vt 2; have := pow_pos v0 2; linarith
    have vz1 : 1 < v * z := by have := mul_le_mul_of_nonneg_left zu v0.le; have := pow_pos u0 2; linarith
    refine h.hor u0 v0 z0 t0 d0 dt ?_ ?_ ?_
    · have := mul_pos (pow_pos u0 2) t0; have e' : u * v * (1 + t ^ 2) = u * v + (u * v * t) * t := by ring
      rw [e', e]; linarith
    · have := mul_le_mul_of_nonneg_left mm (sq_nonneg v); linarith
    · have := mul_le_mul_of_nonneg_left mm (mul_pos v0 z0).le; have := mul_lt_mul_of_pos_right vz1 m0; linarith
  · rcases le_or_gt (v * t) u with c | c
    · exact h.ae u0 v0 z0 t0 d0 dt e c
    rcases le_or_gt (u * v * (1 + t ^ 2)) t with c' | c'
    · exact h.aec u0 v0 z0 t0 d0 dt e c'
    have v2 : 1 < v ^ 2 * (1 + t ^ 2) := by
      refine lt_of_mul_lt_mul_left (?_ : u * t * _ < u * t * _) ut.le
      have i1 := mul_lt_mul_of_pos_right c (by positivity : 0 < u * v * (1 + t ^ 2)); have i2 := mul_lt_mul_of_pos_left c' u0
      linarith
    have vz1 : 1 < v * z := by
      refine lt_of_mul_lt_mul_left (?_ : u * t * _ < u * t * _) ut.le
      have i1 := mul_lt_mul_of_pos_left c' ut
      have i2 : u * t * (v * z) = v * (1 + u ^ 2 + u ^ 2 * t ^ 2) := by rw [← e]; ring
      have i3 := mul_pos u0 (sub_pos.2 c')
      rw [i2]; linarith
    refine h.hor u0 v0 z0 t0 d0 dt c' ?_ ?_
    · have := mul_le_mul_of_nonneg_left mm (sq_nonneg v); linarith
    · have := mul_le_mul_of_nonneg_left mm (mul_pos v0 z0).le; have := mul_lt_mul_of_pos_right vz1 m0; linarith

/-- **At or above both heights** (064v section 4). -/
theorem Conf.high (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (zu : u * y ≤ z) (vz : v ≤ z) : False := by
  rcases lt_trichotomy y t with c | rfl | c
  · exact h.far u0 v0 z0 t0 d0 c zu
  · rcases lt_trichotomy (d * y) 1 with c | c | c
    · exact h.high1 u0 v0 z0 t0 d0 c zu
    · exact h.non.2.2.2.2.2.2.2.1 (by linarith)
    · refine h.exd.high1 v0 u0 (by positivity) (by positivity) (by positivity) ?_ ?_
      · rw [show 1 / d * (1 / y) = 1 / (d * y) by field_simp, div_lt_one (by positivity)]; exact c
      · rw [mul_one_div]; gcongr
  · exact h.far' u0 v0 y0 z0 t0 d0 c vz

end DoubleGroup
