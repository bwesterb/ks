import DoubleGroup.Low

/-! # Opposite signs, below both heights, the equality `d g = P` (064v section 8) -/

namespace DoubleGroup

variable {u v y z t d : ℝ}

/-- **(11) and (12) of 064v**, with cleared denominators: `l = z / (v - z)`, `c = T / t`. -/
theorem edge12 {u v l c : ℝ} (v0 : 0 < v) (l0 : 0 < l) (c0 : 0 < c) (c1 : c ≤ 1) (lc : v ^ 2 * c < (1 + v ^ 2) * l)
    (h : (1 + v ^ 2) ^ 2 * (1 + l) ^ 2 + u ^ 2 * v ^ 2 + (1 + v ^ 2) ^ 2 * (v ^ 2 * l ^ 2) ≤ u ^ 2 * v ^ 2 * ((1 + (1 + v ^ 2) * l) * (1 + v ^ 2 * c))) :
    (1 + v ^ 2) ^ 2 * (1 + l) < u ^ 2 * v ^ 2 * ((1 + v ^ 2) * l + v ^ 2) := by
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have v2 := pow_pos v0 2
  obtain ⟨B, hB⟩ : ∃ B, B = (1 + v ^ 2) * l + v ^ 2 * c + (1 + v ^ 2) * l * (v ^ 2 * c) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  have h' : (1 + v ^ 2) ^ 2 * ((1 + l) ^ 2 + v ^ 2 * l ^ 2) ≤ u ^ 2 * v ^ 2 * B := by rw [hB]; linarith
  have key : B * (1 + l) < ((1 + l) ^ 2 + v ^ 2 * l ^ 2) * ((1 + v ^ 2) * l + v ^ 2) := by
    have w0 : 0 < (1 + (1 + v ^ 2) * l) * (1 + l) := by positivity
    rcases le_or_gt (v ^ 2) ((1 + v ^ 2) * l) with a | a
    · have b1 : B * (1 + l) ≤ ((1 + v ^ 2) * l + v ^ 2 + (1 + v ^ 2) * l * v ^ 2) * (1 + l) := by
        have := mul_le_mul_of_nonneg_left c1 (mul_pos v2 w0).le; rw [hB]; linarith
      have b2 := mul_nonneg (mul_nonneg l0.le (sub_nonneg.2 a)) (by positivity : 0 ≤ (1 + v ^ 2) * l + v ^ 2)
      have b3 : 0 < l * l := by positivity
      nlinarith
    · have b1 : B * (1 + l) ≤ ((1 + v ^ 2) * l + (1 + v ^ 2) * l + (1 + v ^ 2) * l * ((1 + v ^ 2) * l)) * (1 + l) := by
        have := mul_le_mul_of_nonneg_left lc.le w0.le; rw [hB]; linarith
      have b2 := mul_pos l0 (sub_pos.2 a)
      have b3 := mul_pos v2 l0
      nlinarith
  refine lt_of_mul_lt_mul_left (?_ : B * _ < B * _) B0.le
  have a1 := mul_lt_mul_of_pos_left key (pow_pos J0 2)
  have a2 := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (1 + v ^ 2) * l + v ^ 2)
  linarith

/-- **The equality `d g = P`** (064v section 8). -/
theorem Conf.edge (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (zu : z < u * y) (zv : z < v) (W : v * y < t * (v - z)) (dv : v < u * d) (dy : 1 < d * y)
    (hT : 1 + u ^ 2 ≤ u * v * t) (tq : u * v < (1 + v ^ 2) * t) (e : (1 + v ^ 2) * y = u * (v - z)) (f : v ^ 2 * (1 + u ^ 2) ≤ z * (v + u * ((1 + v ^ 2) * t))) : False := by
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have uv := mul_pos u0 v0
  have g0 := sub_pos.2 tq
  have zv' := sub_pos.2 zv
  have fail : (1 + y ^ 2 + z ^ 2) * ((1 + v ^ 2) * t - u * v) ≤ v * y * ((1 + v * z) * (v + u * t)) := by
    by_contra c; push Not at c
    exact h.be u0 v0 y0 z0 d0 dv tq e (by linarith) c
  obtain ⟨l, hl⟩ := quo z zv'
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [hl]; exact z0) zv'.le
  have zL : z * (1 + l) = v * l := by linarith
  have yL : (1 + v ^ 2) * (y * (1 + l)) = u * v := by
    have : (1 + v ^ 2) * (y * (1 + l)) = (1 + v ^ 2) * y * (1 + l) := by ring
    rw [this, e]; linear_combination u * hl
  obtain ⟨c, hc⟩ := quo (1 + u ^ 2) (mul_pos uv t0)
  have c0 : 0 < c := pos_of_mul_pos_left (by rw [hc]; exact H0) (mul_pos uv t0).le
  have c1 : c ≤ 1 := le_of_mul_le_mul_right (by rw [hc]; linarith) (mul_pos uv t0)
  obtain ⟨r, hr⟩ := quo 1 c0
  have r0 : 0 < r := pos_of_mul_pos_left (by rw [hr]; exact one_pos) c0.le
  have r1 : 1 ≤ r := by have := mul_le_mul_of_nonneg_left c1 r0.le; linarith
  have rH : r * (1 + u ^ 2) = u * v * t := by rw [← hc, ← mul_assoc, hr, one_mul]
  -- the bound for the ratio
  have R1 : (1 + v ^ 2) * (v + u * t) ≤ u * (1 + v ^ 2 * c) * ((1 + v ^ 2) * t - u * v) := by
    have a := mul_nonneg (by positivity : 0 ≤ v * (u ^ 2 * v ^ 2)) (sub_nonneg.2 c1)
    have b : u * (1 + v ^ 2 * c) * ((1 + v ^ 2) * t - u * v) = u * (1 + v ^ 2) * t - u ^ 2 * v + v * (1 + v ^ 2) * (c * (u * v * t)) - u ^ 2 * v ^ 3 * c := by ring
    rw [b, hc]; linarith
  have K1 : (1 + y ^ 2 + z ^ 2) * (1 + v ^ 2) ≤ u * v * y * ((1 + v * z) * (1 + v ^ 2 * c)) := by
    refine le_of_mul_le_mul_right (?_ : _ * ((1 + v ^ 2) * t - u * v) ≤ _ * ((1 + v ^ 2) * t - u * v)) g0
    have a := mul_le_mul_of_nonneg_left fail J0.le
    have b := mul_le_mul_of_nonneg_left R1 (by positivity : 0 ≤ v * y * (1 + v * z))
    linarith
  have K2 : (1 + v ^ 2) ^ 2 * (1 + l) ^ 2 + u ^ 2 * v ^ 2 + (1 + v ^ 2) ^ 2 * (v ^ 2 * l ^ 2) ≤ u ^ 2 * v ^ 2 * ((1 + (1 + v ^ 2) * l) * (1 + v ^ 2 * c)) := by
    have a := mul_le_mul_of_nonneg_left K1 (by positivity : 0 ≤ (1 + v ^ 2) * (1 + l) ^ 2)
    have b1 : (1 + v ^ 2) * (1 + l) ^ 2 * ((1 + y ^ 2 + z ^ 2) * (1 + v ^ 2)) = (1 + v ^ 2) ^ 2 * (1 + l) ^ 2 + ((1 + v ^ 2) * (y * (1 + l))) ^ 2 + (1 + v ^ 2) ^ 2 * (z * (1 + l)) ^ 2 := by ring
    have b2 : (1 + v ^ 2) * (1 + l) ^ 2 * (u * v * y * ((1 + v * z) * (1 + v ^ 2 * c))) = u * v * ((1 + v ^ 2) * (y * (1 + l))) * ((1 + l + v * (z * (1 + l))) * (1 + v ^ 2 * c)) := by ring
    rw [b1, b2, zL, yL] at a; linarith
  -- `z ≥ f(t)`
  have lc : v ^ 2 * c < (1 + v ^ 2) * l := by
    have a1 := mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ 1 + l)
    have a2 : z * (v + u * ((1 + v ^ 2) * t)) * (1 + l) = v * l * (v + u * ((1 + v ^ 2) * t)) := by rw [← zL]; ring
    rw [a2] at a1
    have a3 : v * l * (v + u * ((1 + v ^ 2) * t)) = v ^ 2 * l + (1 + v ^ 2) * l * (r * (1 + u ^ 2)) := by rw [rH]; ring
    rw [a3] at a1
    have a4 : 0 < u ^ 2 * v ^ 2 * l := by positivity
    have a5 : v ^ 2 < (1 + v ^ 2) * l * r := lt_of_mul_lt_mul_right (by linarith : v ^ 2 * (1 + u ^ 2) < (1 + v ^ 2) * l * r * (1 + u ^ 2)) H0.le
    have a6 := mul_lt_mul_of_pos_right a5 c0
    rw [show (1 + v ^ 2) * l * r * c = (1 + v ^ 2) * l * (r * c) by ring, hr] at a6; linarith
  have K3 := edge12 v0 l0 c0 c1 lc K2
  -- (13)
  have K4 : 1 + y ^ 2 < u * t * z := by
    refine lt_of_mul_lt_mul_left (?_ : (1 + v ^ 2) ^ 2 * (1 + l) ^ 2 * _ < (1 + v ^ 2) ^ 2 * (1 + l) ^ 2 * _) (by positivity)
    have b1 : (1 + v ^ 2) ^ 2 * (1 + l) ^ 2 * (1 + y ^ 2) = (1 + v ^ 2) ^ 2 * (1 + l) ^ 2 + ((1 + v ^ 2) * (y * (1 + l))) ^ 2 := by ring
    have b2 : (1 + v ^ 2) ^ 2 * (1 + l) ^ 2 * (u * t * z) = (1 + v ^ 2) ^ 2 * (1 + l) * (u * t * (z * (1 + l))) := by ring
    have b3 : u * t * (v * l) = r * (1 + u ^ 2) * l := by rw [rH]; ring
    rw [b1, b2, yL, zL, b3]
    have a5 : v ^ 2 < (1 + v ^ 2) * l * r := by
      have := mul_lt_mul_of_pos_right lc r0; rw [show v ^ 2 * c * r = v ^ 2 * (r * c) by ring, hr] at this; linarith
    have c2 := mul_le_mul_of_nonneg_left r1 (by positivity : 0 ≤ (1 + v ^ 2) ^ 2 * (1 + l) * l)
    have c3 := mul_lt_mul_of_pos_left a5 (by positivity : 0 < u ^ 2 * (1 + v ^ 2) * (1 + l))
    linarith
  -- the two horizontal blockers
  have ty : y < t := lt_of_mul_lt_mul_left (by have := mul_pos t0 z0; linarith : v * y < v * t) v0.le
  have dt1 : 1 < d * t := by have := mul_lt_mul_of_pos_left ty d0; linarith
  have n0 : 0 < 1 + d ^ 2 := by positivity
  have uz := mul_pos u0 z0
  obtain ⟨k, hk⟩ := quo 1 u0; obtain ⟨a, ha⟩ := quo (t - y) z0; obtain ⟨b, hb⟩ := quo (y + d) z0
  have k0 : 0 < k := pos_of_mul_pos_left (by rw [hk]; exact one_pos) u0.le
  have a0 : 0 < a := pos_of_mul_pos_left (by rw [ha]; exact sub_pos.2 ty) z0.le
  have b0 : 0 < b := pos_of_mul_pos_left (by rw [hb]; positivity) z0.le
  have kv := mul_pos k0 v0; have kz := mul_pos k0 z0
  have big : t * (1 + y ^ 2) < u * z * (1 + t ^ 2) := by have := mul_lt_mul_of_pos_left K4 t0; linarith
  have s2 : (d * t - 1) * (y + d) < t * (1 + y ^ 2) * (1 + d ^ 2) := by
    refine lt_of_mul_lt_mul_left (?_ : d * _ < d * _) d0.le
    have i1 : d * (d * t - 1) < t * (1 + d ^ 2) := by linarith
    have i2 := mul_lt_mul_of_pos_right i1 (by positivity : 0 < y + d)
    have i3 := mul_pos (mul_pos t0 n0) (mul_pos y0 (sub_pos.2 dy))
    linarith
  have s1 : (t - y) * (1 + d ^ 2) < (d * t - 1) * (y + d) := by have := mul_pos (sub_pos.2 dy) (by positivity : 0 < t + d); linarith
  refine h.ts' u0 v0 z0 (by linarith) a k b 0 a0.le b0.le k0.le le_rfl hk.ge ?_ ?_ (by linarith) (by linarith) ?_ ha.ge (by linarith) (by linarith) (by linarith) ?_ (by rw [zero_mul]; positivity) ?_ (by rw [zero_mul, zero_mul]; positivity)
  · refine le_of_mul_le_mul_right (?_ : _ * z ≤ _ * z) z0
    rw [show b * u * z = b * z * u by ring, hb]; have := mul_pos u0 d0; linarith
  · refine le_of_mul_le_mul_right (?_ : _ * z ≤ _ * z) z0
    rw [show a * v * z = a * z * v by ring, ha]; linarith
  · refine le_of_mul_le_mul_right (?_ : _ * z ≤ _ * z) z0
    rw [show b * v * z = b * z * v by ring, hb]; have := mul_pos d0 zv'; have := mul_pos v0 y0; linarith
  · refine lt_of_mul_lt_mul_right (?_ : _ * (u * z) < _ * (u * z)) uz.le
    rw [show k * a * (u * z) = (k * u) * (a * z) by ring, hk, ha]
    have : t - y < t * (1 + y ^ 2) := lt_of_mul_lt_mul_right (s1.trans s2) n0.le
    linarith
  · refine lt_of_mul_lt_mul_right (?_ : _ * (u * z) < _ * (u * z)) uz.le
    rw [show k * b * (-1 - t * -d) * (u * z) = (k * u) * (b * z) * (d * t - 1) by ring, hk, hb, neg_sq]
    have := mul_lt_mul_of_pos_right big n0; linarith

/-- **Below both heights** (064v sections 5 and 7), for `y ≤ t`. -/
theorem Conf.low1 (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (zu : z < u * y) (zv : z < v) (yt : y ≤ t) : False := by
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have S0 : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
  have uv := mul_pos u0 v0
  have ud := mul_pos u0 d0
  have G0 := sub_pos.2 zu
  have zv' := sub_pos.2 zv
  have uy := mul_le_mul_of_nonneg_left yt u0.le
  have vG : v * (u * y - z) < u * v * t := by have := mul_le_mul_of_nonneg_left uy v0.le; have := mul_pos v0 z0; linarith
  have dG : u * d * (u * y - z) < u ^ 2 * (d * t) := by have := mul_le_mul_of_nonneg_left uy ud.le; have := mul_pos ud z0; linarith
  have tG := mul_pos (mul_pos u0 t0) G0
  have uvd := mul_pos uv d0
  have vz := mul_pos v0 z0
  have v2 := pow_pos v0 2
  have vv := mul_lt_mul_of_pos_left zv v0
  -- `t ≥ T`
  have hT : 1 + u ^ 2 ≤ u * v * t := by
    by_contra c; push Not at c
    have hd : 1 + u ^ 2 ≤ u ^ 2 * (d * t) := by
      rcases h.wA with e | e | e | e | e | e <;> first | linarith | (exfalso; linarith)
    exact h.neg u0 v0 y0 z0 t0 d0 (lt_of_mul_lt_mul_left (by linarith : u * t * v < u * t * (u * d)) (mul_pos u0 t0).le) zv c (by linarith)
  have tq : u * v < (1 + v ^ 2) * t := by
    refine lt_of_mul_lt_mul_left (?_ : u * v * _ < u * v * _) uv.le
    have := mul_le_mul_of_nonneg_left hT J0.le; linarith
  -- `W ≤ q`
  have hW : (1 + v ^ 2) * y ≤ u * (v - z) := by
    by_contra c; push Not at c
    have hd : u * d < v := by
      rcases h.wB with e | e | e | e | e | e
      · exfalso; linarith
      · exfalso; have := mul_pos J0 d0; linarith
      · exfalso; linarith
      · refine lt_of_mul_lt_mul_right (?_ : _ * v < _ * v) v0.le
        have := mul_lt_mul_of_pos_right tq d0; linarith
      · exfalso; have := mul_pos J0 (mul_pos t0 y0); linarith
      · refine lt_of_mul_lt_mul_right (?_ : _ * (v - z) < _ * (v - z)) zv'.le
        have := mul_lt_mul_of_pos_right c d0; linarith
    exact h.neg' u0 v0 y0 z0 t0 d0 hd zu tq c
  have W : v * y < t * (v - z) := by
    refine lt_of_mul_lt_mul_left (?_ : (1 + v ^ 2) * _ < (1 + v ^ 2) * _) J0.le
    have := mul_le_mul_of_nonneg_left hW v0.le; have := mul_lt_mul_of_pos_right tq zv'; linarith
  have yq : (1 + v ^ 2) * y < u * v := by have := mul_pos u0 z0; linarith
  have gT : v * (u * y - z) < 1 + u ^ 2 := by
    refine lt_of_mul_lt_mul_left (?_ : (1 + v ^ 2) * _ < (1 + v ^ 2) * _) J0.le
    have := mul_lt_mul_of_pos_left yq uv; have := mul_pos J0 vz; linarith
  -- (6), first half
  have b6 : v ^ 2 ≤ (1 + v ^ 2) * (d * t) := by
    by_contra c; push Not at c
    have dt1 : d * t < 1 := by
      refine lt_of_mul_lt_mul_left (?_ : (1 + v ^ 2) * _ < (1 + v ^ 2) * _) J0.le
      linarith
    have eT : u * v * t = 1 + u ^ 2 := by
      have := mul_lt_mul_of_pos_left dt1 (pow_pos u0 2)
      rcases h.wA with e | e | e | e | e | e <;> first | exact e | (exfalso; linarith)
    have dv : u * d < v := by
      refine lt_of_mul_lt_mul_right (?_ : _ * v < _ * v) v0.le
      have := mul_lt_mul_of_pos_right tq d0; linarith
    have eW : (1 + v ^ 2) * y = u * (v - z) := by
      rcases h.wB with e | e | e | e | e | e
      · exfalso; linarith
      · exfalso; have := mul_pos J0 d0; linarith
      · exact e
      · exfalso; linarith
      · exfalso; have := mul_pos J0 (mul_pos t0 y0); linarith
      · exfalso; have := mul_le_mul_of_nonneg_right hW d0.le; have := mul_lt_mul_of_pos_right dv zv'; linarith
    exact h.six1 u0 v0 y0 t0 d0 zu eT eW gT c
  -- (6), second half
  have g6 : u * d * (u * y - z) ≤ 1 + u ^ 2 := by
    by_contra c; push Not at c
    have dv : v < u * d := lt_of_mul_lt_mul_right (by linarith : v * (u * y - z) < u * d * (u * y - z)) G0.le
    have eT : u * v * t = 1 + u ^ 2 := by
      rcases h.wA with e | e | e | e | e | e <;> first | exact e | (exfalso; linarith)
    have dJ : v ^ 2 < (1 + v ^ 2) * (d * y) := by
      have a1 : 1 + u ^ 2 < u ^ 2 * (d * y) := by have := mul_pos ud z0; linarith
      have a2 : 1 < d * y := lt_of_mul_lt_mul_left (by linarith : u ^ 2 * 1 < u ^ 2 * (d * y)) (sq_nonneg u)
      have := mul_lt_mul_of_pos_left a2 J0; linarith
    have dty : (1 + v ^ 2) * (d * y) ≤ (1 + v ^ 2) * (d * t) := by gcongr
    have eW : (1 + v ^ 2) * y = u * (v - z) := by
      rcases h.wB with e | e | e | e | e | e
      · exfalso; linarith
      · exfalso; have := mul_pos J0 d0; linarith
      · exact e
      · exfalso; linarith
      · exfalso; have := mul_pos J0 (mul_pos t0 y0); linarith
      · exfalso; linarith
    exact h.six2 u0 v0 y0 t0 d0 zu dv eT eW gT c
  have big : 1 < d * y → u * v * t = 1 + u ^ 2 ∨ u * d * (u * y - z) = 1 + u ^ 2 := fun dy => by
    have a1 : (1 + v ^ 2) < u * v * d := by
      have := mul_lt_mul_of_pos_left dy J0; have := mul_lt_mul_of_pos_right yq d0; linarith
    have a2 : 1 + u ^ 2 < u ^ 2 * (d * t) := by
      refine lt_of_mul_lt_mul_left (?_ : v ^ 2 * _ < v ^ 2 * _) v2.le
      have := mul_lt_mul_of_pos_right a1 (by positivity : 0 < u * v * t); have := mul_le_mul_of_nonneg_left hT J0.le; linarith
    rcases h.wA with e | e | e | e | e | e
    · exact Or.inl e
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact Or.inr (by linarith)
  -- the equality `d g = P`
  have eq8 : u * d * (u * y - z) = 1 + u ^ 2 → False := fun e => by
    have dy : 1 < d * y := lt_of_mul_lt_mul_left (by have := mul_pos ud z0; linarith : u ^ 2 * 1 < u ^ 2 * (d * y)) (sq_nonneg u)
    have dv : v < u * d := lt_of_mul_lt_mul_right (by linarith : v * (u * y - z) < u * d * (u * y - z)) G0.le
    have eW : (1 + v ^ 2) * y = u * (v - z) := by
      have a := mul_lt_mul_of_pos_left dy J0
      have b : (1 + v ^ 2) * (d * y) ≤ (1 + v ^ 2) * (d * t) := by gcongr
      rcases h.wB with e | e | e | e | e | e
      · exfalso; linarith
      · exfalso; have := mul_pos J0 d0; linarith
      · exact e
      · exfalso; linarith
      · exfalso; have := mul_pos J0 (mul_pos t0 y0); linarith
      · exfalso; linarith
    refine h.edge u0 v0 y0 z0 t0 d0 zu zv W dv dy hT tq eW ?_
    by_contra c; push Not at c
    exact h.abd2 u0 v0 y0 z0 t0 d0 zu zv yt W.le dy tq c
  rcases eq_or_lt_of_le g6 with e | g6
  · exact eq8 e
  -- `g ≥ h(t)`
  have gh : (1 + u ^ 2) * t ^ 2 ≤ (u * y - z) * (u * t + v * (1 + t ^ 2)) := by
    by_contra c; push Not at c
    exact h.posr u0 v0 y0 z0 t0 d0 zu yt W gT g6 c
  -- (10)
  have t10 : (1 + v ^ 2) * (t * z) < v ^ 3 * y := by
    have a1 : u * (z * (v + (u * y - z))) ≤ y * (u ^ 2 * v - (1 + v ^ 2) * (u * y - z)) := by
      have := mul_nonneg G0.le (sub_nonneg.2 hW); linarith
    have P0 : 0 < u * t + v * (1 + t ^ 2) := by positivity
    have a2 : (1 + v ^ 2) * t * (u ^ 2 * v) - u * v ^ 4 < (u * y - z) * ((1 + v ^ 2) ^ 2 * t + u * v ^ 3) := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (u * t + v * (1 + t ^ 2)) < _ * (u * t + v * (1 + t ^ 2))) P0.le
      have b1 := mul_le_mul_of_nonneg_right gh (by positivity : 0 ≤ (1 + v ^ 2) ^ 2 * t + u * v ^ 3)
      have b2 : ((1 + v ^ 2) * t * (u ^ 2 * v) - u * v ^ 4) * (u * t + v * (1 + t ^ 2)) < (1 + u ^ 2) * t ^ 2 * ((1 + v ^ 2) ^ 2 * t + u * v ^ 3) := by
        have c1 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ t ^ 2 * (u * v))
        have c2 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ t * v ^ 2)
        have c3 : 0 < t ^ 3 * (1 + 2 * v ^ 2 + v ^ 4 + u ^ 2) := by positivity
        have c4 : 0 < t ^ 2 * (u * v ^ 5) + u * v ^ 5 + t ^ 2 * (u * v) + t * v ^ 2 := by positivity
        have c5 : 0 < t ^ 3 * (v ^ 2 * (1 + v ^ 2)) := by positivity
        linarith
      linarith
    have a3 : 0 < v + (u * y - z) := by linarith
    refine lt_of_mul_lt_mul_right (?_ : _ * (u * (v + (u * y - z))) < _ * (u * (v + (u * y - z)))) (by positivity)
    have b1 := mul_le_mul_of_nonneg_left a1 (mul_pos J0 t0).le
    have b2 := mul_lt_mul_of_pos_left a2 y0
    linarith
  have n0 : 0 < 1 + d ^ 2 := by positivity
  rcases lt_trichotomy (d * y) 1 with dy | dy | dy
  · refine h.abd1 u0 v0 y0 z0 t0 d0 zu zv yt W.le ?_ ?_
    · have := mul_lt_mul_of_pos_right zu n0; have := mul_lt_mul_of_pos_left dy ud; linarith
    · have a1 : z < d * v * y := by
        refine lt_of_mul_lt_mul_left (?_ : v ^ 2 * _ < v ^ 2 * _) v2.le
        have := mul_le_mul_of_nonneg_right b6 z0.le; have := mul_lt_mul_of_pos_left t10 d0; linarith
      have := mul_lt_mul_of_pos_right a1 n0; have := mul_lt_mul_of_pos_left dy (by positivity : 0 < d ^ 2 * v); linarith
  · exact h.non.2.2.2.2.2.2.2.2.2 (by linarith)
  rcases big dy with eT | e
  swap
  · exact eq8 e
  refine h.abd2 u0 v0 y0 z0 t0 d0 zu zv yt W.le dy tq ?_
  -- `v > P`
  have vP : 1 + u ^ 2 < u ^ 2 * v := by
    have a1 : (1 + v ^ 2) * ((1 + u ^ 2) * t ^ 2) < u ^ 2 * v * (u * t + v * (1 + t ^ 2)) := by
      have b1 := mul_le_mul_of_nonneg_left gh J0.le
      have b2 : (1 + v ^ 2) * (u * y - z) < u ^ 2 * v := by have := mul_lt_mul_of_pos_left yq u0; have := mul_pos J0 z0; linarith
      have := mul_lt_mul_of_pos_right b2 (by positivity : 0 < u * t + v * (1 + t ^ 2)); linarith
    have a2 : (1 + u ^ 2 + v ^ 2) * t ^ 2 < u ^ 3 * v * t + u ^ 2 * v ^ 2 := by linarith
    have a3 := mul_lt_mul_of_pos_right a2 (by positivity : 0 < (u * v) ^ 2)
    have a4 : (1 + u ^ 2 + v ^ 2) * (u * v * t) ^ 2 < u ^ 3 * v * (u * v) * (u * v * t) + u ^ 2 * v ^ 2 * (u * v) ^ 2 := by linarith
    rw [eT] at a4
    have a5 : (1 + u ^ 2 + v ^ 2) * (1 + u ^ 2) ^ 2 < (1 + u ^ 2 + v ^ 2) * (u ^ 2 * v) ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ H0.le (by positivity) two_ne_zero).1 (lt_of_mul_lt_mul_left a5 S0.le)
  have a1 := mul_lt_mul_of_pos_right t10 J0
  have a2 := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ v ^ 3)
  have a3 : (1 + v ^ 2) ^ 2 * (t * z) < v ^ 3 * (u * (v - z)) := by linarith
  have a4 := mul_lt_mul_of_pos_right a3 uv
  have a5 : (1 + v ^ 2) ^ 2 * (1 + u ^ 2) * z < u ^ 2 * v ^ 4 * (v - z) := by rw [← eT]; linarith
  have z2 : 2 * z < v := by
    have c1 : u ^ 2 * v ^ 4 < (1 + v ^ 2) ^ 2 * (1 + u ^ 2) := by
      have : 0 < 1 + 2 * v ^ 2 + v ^ 4 + u ^ 2 * (1 + 2 * v ^ 2) := by positivity
      linarith
    have c2 := mul_lt_mul_of_pos_right c1 z0
    have := lt_of_mul_lt_mul_left (by linarith : u ^ 2 * v ^ 4 * z < u ^ 2 * v ^ 4 * (v - z)) (by positivity); linarith
  have f2 : (1 + v ^ 2) * (1 + u ^ 2) + v ^ 2 < 2 * v ^ 2 * (1 + u ^ 2) := by
    have c1 := pow_lt_pow_left₀ vP H0.le two_ne_zero
    have c2 : (1 + u ^ 2) ^ 2 * ((1 + v ^ 2) * (1 + u ^ 2) + v ^ 2) < (1 + u ^ 2) ^ 2 * (2 * v ^ 2 * (1 + u ^ 2)) := by
      have d1 := mul_lt_mul_of_pos_right c1 H0
      have d2 : 0 < v ^ 2 * (1 + u ^ 2) * 1 := by positivity
      have d3 : 0 < v ^ 2 * (u ^ 2 * (1 + u ^ 2)) := by positivity
      linarith
    exact lt_of_mul_lt_mul_left c2 (sq_nonneg _)
  refine lt_of_mul_lt_mul_left (?_ : v * _ < v * _) v0.le
  have e1 : v * (z * (v + u * ((1 + v ^ 2) * t))) = z * ((1 + v ^ 2) * (u * v * t) + v ^ 2) := by ring
  rw [e1, eT]
  have := mul_lt_mul_of_pos_left f2 z0; have := mul_lt_mul_of_pos_right z2 (by positivity : 0 < v ^ 2 * (1 + u ^ 2)); linarith

/-- **Two blockers of the third axis with opposite signs** (064v) do not occur. -/
theorem Conf.opp (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) : False := by
  have e1 : ∀ {a b : ℝ}, a < b → a / y < b * (1 / y) := fun {a b} c => by rw [mul_one_div]; gcongr
  have e2 : u * y ≤ z → u ≤ z / y := fun c => by rw [le_div_iff₀ y0]; exact c
  rcases lt_or_ge z (u * y) with a | a <;> rcases lt_or_ge z v with b | b
  · rcases le_total y t with c | c
    · exact h.low1 u0 v0 y0 z0 t0 d0 a b c
    · exact h.exd.low1 v0 u0 (by positivity) (by positivity) (by positivity) (by positivity) (e1 b) (by rw [div_lt_iff₀ y0]; exact a) (one_div_le_one_div_of_le t0 c)
  · exact h.mid u0 v0 y0 z0 t0 d0 b a
  · exact h.exd.mid v0 u0 (by positivity) (by positivity) (by positivity) (by positivity) (e2 a) (e1 b)
  · exact h.high u0 v0 y0 z0 t0 d0 a b

end DoubleGroup
