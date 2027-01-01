import DoubleGroup.LikeTests

/-! # Two blockers of the third axis with the same sign (064t) -/

namespace DoubleGroup

variable {u v y z t s : ℝ}

/-- **Below both heights** (064r section 1): `A` and `B` change, `e₂` is added. -/
theorem Conf.low (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (t0 : 0 < t) (s0 : 0 < s) (zu : z < u * y) (zv : z ≤ v) : False := by
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have gt : 0 < v + u * t := by positivity
  have gs : 0 < v + u * s := by positivity
  have ge : 0 < v + u * y - z := by linarith
  obtain ⟨M, hM⟩ := quo (1 + u ^ 2) v0; obtain ⟨n₂, hn⟩ := quo (1 + v ^ 2) u0
  have M0 : 0 < M := pos_of_mul_pos_left (by rw [hM]; exact H0) v0.le
  have n0 : 0 < n₂ := pos_of_mul_pos_left (by rw [hn]; exact J0) u0.le
  have uv := mul_pos u0 v0
  obtain ⟨a, ha⟩ := quo (1 + u ^ 2 - u * v * t) gt; obtain ⟨b, hb⟩ := quo (1 + u ^ 2 - u * v * s) gs; obtain ⟨c, hc⟩ := quo (1 + u ^ 2 - v * (u * y - z)) ge
  obtain ⟨a', ha'⟩ := quo (u * v - (1 + v ^ 2) * t) gt; obtain ⟨b', hb'⟩ := quo (u * v - (1 + v ^ 2) * s) gs; obtain ⟨c', hc'⟩ := quo (u * (v - z) - (1 + v ^ 2) * y) ge
  have lim : ∀ {a x g : ℝ}, 0 < g → a * g = x → x < M * g → a < M := fun g0 e h => lt_of_mul_lt_mul_right (by rw [e]; exact h) g0.le
  have lim' : ∀ {a x g : ℝ}, 0 < g → a * g = x → x < u * g → a < u := fun g0 e h => lt_of_mul_lt_mul_right (by rw [e]; exact h) g0.le
  have ut := mul_pos u0 t0; have us := mul_pos u0 s0; have uy := sub_pos.2 zu
  obtain ⟨l₁, l0, l1, l2, l3, l4⟩ := below M0 (lim gt ha (by have := mul_pos M0 ut; have := mul_pos uv t0; linarith)) (lim gs hb (by have := mul_pos M0 us; have := mul_pos uv s0; linarith))
    (lim ge hc (by have := mul_pos M0 uy; have := mul_pos v0 uy; linarith))
  obtain ⟨l₂, l0', l1', l2', l3', l4'⟩ := below u0 (lim' gt ha' (by have := mul_pos u0 ut; have := mul_pos J0 t0; linarith)) (lim' gs hb' (by have := mul_pos u0 us; have := mul_pos J0 s0; linarith))
    (lim' ge hc' (by have := mul_pos u0 (mul_pos u0 y0); have := mul_pos J0 y0; linarith))
  have a1 := mul_le_mul_of_nonneg_right l1 gt.le; have a2 := mul_le_mul_of_nonneg_right l2 gs.le; have a3 := mul_le_mul_of_nonneg_right l3 ge.le
  have b1 := mul_le_mul_of_nonneg_right l1' gt.le; have b2 := mul_le_mul_of_nonneg_right l2' gs.le; have b3 := mul_le_mul_of_nonneg_right l3' ge.le
  rw [ha] at a1; rw [hb] at a2; rw [hc] at a3; rw [ha'] at b1; rw [hb'] at b2; rw [hc'] at b3
  have nt : n₂ * (u * t) = (1 + v ^ 2) * t := by rw [← hn]; ring
  have ns : n₂ * (u * s) = (1 + v ^ 2) * s := by rw [← hn]; ring
  have ny : n₂ * (u * y) = (1 + v ^ 2) * y := by rw [← hn]; ring
  have nv := mul_pos n0 v0; have nz := mul_nonneg n0.le (sub_nonneg.2 zv); have uz := mul_nonneg u0.le (sub_nonneg.2 zv)
  have v2 := mul_pos v0 v0; have u2 := sq_nonneg u
  refine h.ab u0 v0 (l₁ := l₁) (n₁ := v) (l₂ := l₂) (n₂ := n₂) ⟨l0, l0', gt, gs, ge, by linarith, a1, by linarith, b1, by linarith, a2, by linarith, b2, by linarith, a3, by linarith, b3, ?_, ?_, ?_, ?_⟩ {1} Set.subsingleton_singleton (by simp) (by simp)
    (fun _ => ⟨le_rfl, hn.ge⟩)
  · have := mul_lt_mul_of_pos_right l4 v0; linarith
  · have := mul_lt_mul_of_pos_left l4' n0; linarith
  · have := mul_lt_mul_of_pos_left l4' (mul_pos v0 uv); have := sq_nonneg v; linarith
  · have e : n₂ * l₁ * (u * v) = (1 + v ^ 2) * (l₁ * v) := by rw [← hn]; ring
    have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right l4 v0) J0; rw [hM] at this; rw [e]; linarith

/-- The bound `R < 3/4` of 064t (1). -/
theorem small (t s : ℝ) : 4 * (t * (1 + s * t)) ≤ 3 * ((1 + t ^ 2) * (1 + s ^ 2)) := by
  nlinarith [sq_nonneg (1 + s * t - 4 / 3 * t), sq_nonneg (1 - s * t), sq_nonneg s, sq_nonneg t]

/-- **The first range** (064t section 4) for `y ≤ 1`. -/
theorem Conf.first (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (s0 : 0 < s) (st' : s < t) (g : u * y - z ≤ u * s) (hT : 1 + u ^ 2 ≤ u * v * t) (hq : (1 + v ^ 2) * s ≤ u * v)
    (zz : z ≤ u * y + v) (w : u * v * ((1 + t ^ 2) * (1 + s ^ 2)) ≤ t * (1 + s * t)) (y1 : y ≤ 1) : False := by
  have t0 := s0.trans st'
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have uv := mul_pos u0 v0
  have w34 : u * v ≤ 3 / 4 := le_of_mul_le_mul_right (by linarith [small t s] : _ ≤ 3 / 4 * ((1 + t ^ 2) * (1 + s ^ 2))) (by positivity)
  obtain ⟨x, hx⟩ := quo 1 t0
  have x0 : 0 < x := pos_of_mul_pos_left (by rw [hx]; exact one_pos) t0.le
  obtain ⟨p, hp⟩ := quo (u * v) H0
  have p0 : 0 < p := pos_of_mul_pos_left (by rw [hp]; exact uv) H0.le
  have xp : x ≤ p := by
    refine le_of_mul_le_mul_right (?_ : _ * (1 + u ^ 2) ≤ _ * (1 + u ^ 2)) H0
    rw [hp]; have := mul_le_mul_of_nonneg_left hT x0.le
    have e : x * (u * v * t) = u * v * (x * t) := by ring
    rw [e, hx] at this; linarith
  have up : u * p ≤ u * v / 2 := by
    have := mul_nonneg p0.le (sq_nonneg (u - 1)); linarith
  have K1 : 0 < 1 + u ^ 2 + v ^ 2 - u ^ 2 * (u * v) - (u ^ 2 * (u * v) + (1 + u ^ 2) * (1 + v ^ 2)) * x - (u * v) ^ 2 * x ^ 2 := by
    have b1 := mul_le_mul_of_nonneg_left xp (by positivity : 0 ≤ u ^ 2 * (u * v) + (1 + u ^ 2) * (1 + v ^ 2))
    have b2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0.le xp 2) (sq_nonneg (u * v))
    have e : 1 + u ^ 2 + v ^ 2 - u ^ 2 * (u * v) - (u ^ 2 * (u * v) + (1 + u ^ 2) * (1 + v ^ 2)) * p - (u * v) ^ 2 * p ^ 2 = (1 + u ^ 2 + v ^ 2) * (1 - u * v - (u * p) ^ 2) := by
      linear_combination (-(1 + v ^ 2) + u ^ 2 * p) * hp
    have b3 : (u * p) ^ 2 ≤ (3 / 8) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have : 0 < (1 + u ^ 2 + v ^ 2) * (1 - u * v - (u * p) ^ 2) := mul_pos (by positivity) (by linarith)
    linarith
  have K2 : 0 < (1 + u ^ 2 + v ^ 2) * t ^ 2 - u ^ 2 * (u * v) * t ^ 2 - (u ^ 2 * (u * v) + (1 + u ^ 2) * (1 + v ^ 2)) * t - (u * v) ^ 2 := by
    have := mul_pos K1 (pow_pos t0 2)
    have e : (1 + u ^ 2 + v ^ 2 - u ^ 2 * (u * v) - (u ^ 2 * (u * v) + (1 + u ^ 2) * (1 + v ^ 2)) * x - (u * v) ^ 2 * x ^ 2) * t ^ 2
        = (1 + u ^ 2 + v ^ 2) * t ^ 2 - u ^ 2 * (u * v) * t ^ 2 - (u ^ 2 * (u * v) + (1 + u ^ 2) * (1 + v ^ 2)) * (x * t) * t - (u * v) ^ 2 * (x * t) ^ 2 := by ring
    rw [e, hx] at this; linarith
  have K3 : 0 < (1 + u ^ 2) * t ^ 2 - u ^ 2 * s * t - s * (u * v) * (1 + t ^ 2) - t * (1 + u ^ 2) - u ^ 2 * s * t ^ 2 := by
    refine pos_of_mul_pos_right (?_ : 0 < (1 + v ^ 2) * _) J0.le
    have := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ u ^ 2 * t + u * v * (1 + t ^ 2) + u ^ 2 * t ^ 2)
    linarith
  have yy := mul_le_mul_of_nonneg_right y1 (by positivity : 0 ≤ t * (1 + u ^ 2 + u ^ 2 * s * t))
  have zs := mul_le_mul_of_nonneg_left zz (by positivity : 0 ≤ s * u * (1 + t ^ 2))
  have q1 : 0 < t * (1 + u ^ 2) + u ^ 2 * s * t ^ 2 := by positivity
  exact h.aC u0 v0 y0 z0 s0 st' g (by linarith) (by linarith)

/-- **The first range** (064t section 4). -/
theorem Conf.range1 (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (s0 : 0 < s) (st' : s < t) (vz : v ≤ z) (g : u * y - z ≤ u * s) (hT : 1 + u ^ 2 ≤ u * v * t) (hq : (1 + v ^ 2) * s ≤ u * v)
    (zz : z ≤ u * y + v) : False := by
  have t0 := s0.trans st'
  have uv := mul_pos u0 v0
  have mn : 0 < (1 + t ^ 2) * (1 + s ^ 2) := by positivity
  rcases lt_or_ge (t * (1 + s * t)) (u * v * ((1 + t ^ 2) * (1 + s ^ 2))) with w | w
  · refine h.two u0 v0 y0 z0 s0 st' vz w ?_
    rcases le_or_gt y s with c | c
    · have := mul_nonneg (by positivity : 0 ≤ t * (1 + s * t)) (sub_nonneg.2 c); have := mul_pos (mul_pos v0 z0) mn; linarith
    · refine lt_of_lt_of_le (mul_lt_mul_of_pos_right w (sub_pos.2 c)) ?_
      have := mul_le_mul_of_nonneg_left (by linarith : u * (y - s) ≤ z) (mul_pos v0 mn).le; linarith
  rcases le_total y 1 with c | c
  · exact h.first u0 v0 y0 z0 s0 st' g hT hq zz w c
  · refine h.ex.cd.first v0 u0 (by positivity) (by positivity) (by positivity) (one_div_lt_one_div_of_lt s0 st') ?_ ?_ ?_ ?_ ?_ ((div_le_one y0).2 c)
    · rw [show v * (1 / y) - z / y = (v - z) / y by field_simp]; exact (div_nonpos_of_nonpos_of_nonneg (by linarith) y0.le).trans (by positivity)
    · rw [mul_one_div, le_div_iff₀ s0]; linarith
    · rw [mul_one_div, div_le_iff₀ t0]; linarith
    · rw [show v * (1 / y) + u = (v + u * y) / y by field_simp]; gcongr; linarith
    · rw [show v * u * ((1 + (1 / s) ^ 2) * (1 + (1 / t) ^ 2)) = u * v * ((1 + t ^ 2) * (1 + s ^ 2)) / (s ^ 2 * t ^ 2) by field_simp; ring, show 1 / s * (1 + 1 / t * (1 / s)) = t * (1 + s * t) / (s ^ 2 * t ^ 2) by field_simp; ring]; gcongr

/-- The final contradiction of 064t section 5. -/
theorem final5 {P Q d e x s D : ℝ} (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (x0 : 0 < x) (s0 : 0 < s) (d0 : 0 < d) (hd : d = 1 - s * x) (he : e = x + s) (hD : D = (1 + x ^ 2) * (1 + s ^ 2)) {w : ℝ} (wD : w * D ≤ e)
    (h7 : D * (1 + P + Q) < d * (2 + P + Q + w * e)) (f1 : d * (1 + P * (1 + s ^ 2)) ≤ s * e * (Q + w * s)) (f2 : d * (1 + Q * (1 + x ^ 2)) ≤ x * e * (P + w * x)) : False := by
  have D1 : D = d + (x ^ 2 + s ^ 2 + s * x + s ^ 2 * x ^ 2) := by rw [hD, hd]; ring
  have D0 : 0 < D := by rw [hD]; positivity
  have e0 : 0 < e := by rw [he]; positivity
  have sx := mul_pos s0 x0
  have De : e ^ 2 < D := by rw [hD, he]; nlinarith [sq_nonneg (1 - s * x)]
  have we : w * e < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * D < _ * D) D0.le
    have := mul_le_mul_of_nonneg_right wD e0.le; linarith
  have k1 := mul_lt_mul_of_pos_right we (by positivity : 0 < d + x ^ 2 + s ^ 2)
  have a1 := mul_nonneg P0 (by positivity : 0 ≤ s ^ 2 + s ^ 2 * x ^ 2); have a2 := mul_nonneg Q0 (by positivity : 0 ≤ x ^ 2 + s ^ 2 * x ^ 2)
  have a3 := mul_nonneg d0.le (mul_nonneg P0 (sq_nonneg s)); have a4 := mul_nonneg d0.le (mul_nonneg Q0 (sq_nonneg x)); have a5 := mul_nonneg d0.le P0; have a6 := mul_nonneg d0.le Q0
  have i1 : s * e * Q + x * e * P ≤ (x ^ 2 + s ^ 2 + s * x + s ^ 2 * x ^ 2) * (P + Q) := by rw [he]; linarith
  have h7' : (x ^ 2 + s ^ 2 + s * x + s ^ 2 * x ^ 2) * (P + Q) < d * (1 + w * e) - (x ^ 2 + s ^ 2 + s * x + s ^ 2 * x ^ 2) := by rw [D1] at h7; linarith
  have : 0 < s ^ 2 * x ^ 2 := by positivity
  linarith

/-- **The last range** (064t section 5): `z > u y + v`. -/
theorem Conf.range5 (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (s0 : 0 < s) (st' : s < t) (zz : u * y + v < z) : False := by
  have t0 := s0.trans st'
  have uv := mul_pos u0 v0
  have uy := mul_pos u0 y0
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have n0 : 0 < 1 + s ^ 2 := by positivity
  have mn : 0 < (1 + t ^ 2) * (1 + s ^ 2) := by positivity
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have w1 : 0 < 1 + s * t := by positivity
  have vz : v * z < z ^ 2 := by have := mul_lt_mul_of_pos_right (by linarith : v < z) z0; linarith
  have b1 : v * (v * (y ^ 2 + z ^ 2) + z) ≤ y * (1 + v ^ 2) * t := by
    by_contra c; push Not at c
    exact h.abe u0 v0 y0 z0 t0 s0 (by linarith) (by linarith [sq_nonneg y]) c (lt_trans (mul_lt_mul_of_pos_left st' (by positivity)) c)
  have b2 : s * (u * (u * (1 + z ^ 2) + z * y)) ≤ (1 + u ^ 2) * y := by
    by_contra c; push Not at c
    have e1 : 1 / y * (1 + u ^ 2) * (1 / s) < u * (u * ((1 / y) ^ 2 + (z / y) ^ 2) + z / y) := by
      rw [show 1 / y * (1 + u ^ 2) * (1 / s) = (1 + u ^ 2) * y / (y ^ 2 * s) by field_simp, show u * (u * ((1 / y) ^ 2 + (z / y) ^ 2) + z / y) = s * (u * (u * (1 + z ^ 2) + z * y)) / (y ^ 2 * s) by field_simp]; gcongr
    refine h.ex.cd.abe v0 u0 (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_ e1 (lt_trans (mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt s0 st') (by positivity)) e1)
    · rw [mul_one_div]; gcongr; linarith
    · rw [show u * (z / y) = u * y * z / y ^ 2 by field_simp, show (1 / y) ^ 2 + (z / y) ^ 2 = (1 + z ^ 2) / y ^ 2 by field_simp]; gcongr
      have := mul_lt_mul_of_pos_right (by linarith : u * y < z) z0; linarith
  have sr : s * (u * (z - u * y)) < 1 + u ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * y < _ * y) y0.le
    have : 0 < s * u ^ 2 * (1 + y ^ 2 + z ^ 2) := by positivity
    linarith
  have zv : 0 < z - u * y - v := by linarith
  have pt := mul_pos (mul_pos u0 t0) zv
  have ps := mul_pos (mul_pos u0 s0) zv
  have A : 1 + u ^ 2 ≤ u * t * (z - u * y) ∧ u * v * t ≤ 1 + u ^ 2 := by
    rcases h.wA with e | e | e | e | e | e
    · exact ⟨by linarith, e.le⟩
    · exfalso; linarith
    · exfalso; have := mul_pos v0 (by linarith : 0 < z - u * y); linarith
    · exfalso; have : 0 < u ^ 2 * (t * s) := by positivity
      linarith
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  have pv := mul_pos v0 zv
  have pr : 0 < v * (v * (y ^ 2 + z ^ 2)) := by positivity
  have B : u * v ≤ (1 + v ^ 2) * s ∧ (1 + v ^ 2) * s * y ≤ v * (z - v) := by
    rcases h.wB with e | e | e | e | e | e
    · exfalso; have e1 : y * (1 + v ^ 2) * t = u * v * y := by rw [← e]; ring
      have := mul_pos v0 v0; linarith
    · refine ⟨e.ge, ?_⟩; rw [e]; linarith
    · exfalso; have := mul_pos J0 y0; have := mul_pos u0 (by linarith : 0 < z - v); linarith
    · exfalso; have : 0 < (1 + v ^ 2) * (t * s) := by positivity
      have := sq_nonneg v; linarith
    · exfalso; have := mul_pos v0 v0; linarith
    · exact ⟨le_of_mul_le_mul_right (by linarith : _ * y ≤ _ * y) y0, by linarith⟩
  obtain ⟨A1, A2⟩ := A; obtain ⟨B1, B2⟩ := B
  have w : u * v * ((1 + t ^ 2) * (1 + s ^ 2)) ≤ t * (1 + s * t) := by
    by_contra c; push Not at c
    refine h.two u0 v0 y0 z0 s0 st' (by linarith) c ?_
    rcases le_or_gt y s with d | d
    · have := mul_nonneg (by positivity : 0 ≤ t * (1 + s * t)) (sub_nonneg.2 d); have := mul_pos (mul_pos v0 z0) mn; linarith
    · refine lt_of_lt_of_le (mul_lt_mul_of_pos_right c (sub_pos.2 d)) ?_
      have := mul_le_mul_of_nonneg_left (by have := mul_pos u0 s0; linarith : u * (y - s) ≤ z) (mul_pos v0 mn).le; linarith
  obtain ⟨L, hL⟩ := quo (1 + u ^ 2) v0; obtain ⟨M, hM⟩ := quo (1 + v ^ 2) u0
  have L0 : 0 < L := pos_of_mul_pos_left (by rw [hL]; exact H0) v0.le
  have M0 : 0 < M := pos_of_mul_pos_left (by rw [hM]; exact J0) u0.le
  have c1 : z * ((1 + s ^ 2) * (1 + t ^ 2)) ≤ (y - s) * ((u + t * L) * (1 + s * t)) := by
    by_contra c; push Not at c
    refine h.acd u0 v0 y0 z0 s0 st' L0 (le_of_mul_le_mul_right (by rw [hL]; linarith : _ * v ≤ _ * v) v0) hL.ge ?_ c
    have := mul_pos L0 zv; linarith
  have c2 : z * ((1 + s ^ 2) * (1 + t ^ 2)) ≤ (t - y) * ((v * s + M) * (1 + s * t)) := by
    by_contra c; push Not at c
    refine h.bcd u0 v0 y0 z0 s0 st' M0 (le_of_mul_le_mul_right (by rw [mul_right_comm, hM]; linarith : _ * u ≤ _ * u) u0) hM.ge ?_ c
    have := mul_pos M0 zv; rw [← hM]; linarith
  have ys : 0 < y - s := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) c1) (by positivity)
  have ty : 0 < t - y := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) c2) (by positivity)
  have c1' : v * z * ((1 + t ^ 2) * (1 + s ^ 2)) ≤ (y - s) * ((u * v + t * (1 + u ^ 2)) * (1 + s * t)) := by
    have := mul_le_mul_of_nonneg_right c1 v0.le; rw [← hL]; linarith
  have c2' : u * z * ((1 + t ^ 2) * (1 + s ^ 2)) ≤ (t - y) * ((u * v * s + (1 + v ^ 2)) * (1 + s * t)) := by
    have := mul_le_mul_of_nonneg_right c2 u0.le; rw [← hM]; linarith
  have ts := sub_pos.2 st'
  have hu : 0 < (1 + u ^ 2) * t - u ^ 2 * s := by have := mul_nonneg (sq_nonneg u) ts.le; linarith
  have hv : 0 < (1 + v ^ 2) * t - v ^ 2 * s := by have := mul_nonneg (sq_nonneg v) ts.le; linarith
  have f1 : (t - y) * ((1 + u ^ 2) * t - u ^ 2 * s) ≤ s * u * z * (1 + t ^ 2) := by
    by_contra c; push Not at c
    refine h.aC u0 v0 y0 z0 s0 st' (by have := mul_pos u0 s0; linarith) (lt_of_mul_lt_mul_left (?_ : t * _ < t * _) t0.le) c
    have a1 := mul_lt_mul_of_pos_left c t0
    have a2 : 0 < y * t * ((1 + u ^ 2) * t - u ^ 2 * s) := by positivity
    have a3 : 0 < t * (s * u * (1 + t ^ 2)) * (z - v) := mul_pos (by positivity) (by linarith)
    linarith
  have f2 : (y - s) * ((1 + v ^ 2) * t - v ^ 2 * s) ≤ v * z * (1 + s ^ 2) := by
    by_contra c; push Not at c
    refine h.bD u0 v0 y0 z0 s0 st' (by have := mul_pos t0 (by linarith : 0 < z - v); have := mul_pos v0 y0; linarith) (lt_of_mul_lt_mul_left (?_ : y * _ < y * _) y0.le) c
    have a2 := mul_pos s0 hv
    have a3 : 0 < v * (1 + s ^ 2) * (z - u * y) := mul_pos (by positivity) (by linarith)
    linarith
  -- (7)
  have g1 : ((1 + t ^ 2) * (1 + s ^ 2)) * (1 + u ^ 2 + u ^ 2 * (s * t)) < t * (t - s) * ((u * v * s + (1 + v ^ 2)) * (1 + s * t)) := by
    have a1 := mul_le_mul_of_nonneg_left c2' t0.le
    have a2 := mul_le_mul_of_nonneg_left A1 mn.le
    have a3 := mul_pos mn (mul_pos (mul_pos (pow_pos u0 2) t0) ys)
    have a4 : 0 < t * (y - s) * ((u * v * s + (1 + v ^ 2)) * (1 + s * t)) := by positivity
    linarith
  have g2 : ((1 + t ^ 2) * (1 + s ^ 2)) * ((1 + v ^ 2) * (s * t) + v ^ 2) < (t - s) * ((u * v + t * (1 + u ^ 2)) * (1 + s * t)) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * y < _ * y) y0.le
    have a1 := mul_le_mul_of_nonneg_left c1' t0.le
    have a2 := mul_le_mul_of_nonneg_left B2 (mul_pos mn t0).le
    have a3 := mul_pos mn (mul_pos (pow_pos v0 2) ty)
    have a4 : 0 < s * (t - y) * ((u * v + t * (1 + u ^ 2)) * (1 + s * t)) := by positivity
    linarith
  have h7 : ((1 + t ^ 2) * (1 + s ^ 2)) * (1 + u ^ 2 + v ^ 2) < (t - s) * (t * (2 + u ^ 2 + v ^ 2) + u * v * (1 + s * t)) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + s * t) < _ * (1 + s * t)) w1.le
    linarith
  have k1 : (t - s) * (1 + u ^ 2 * (1 + s ^ 2)) ≤ s * (1 + s * t) * (v ^ 2 + u * v * s) := by
    have a : ((1 + u ^ 2) * t - u ^ 2 * s) * (1 + s ^ 2) ≤ s * ((u * v * s + (1 + v ^ 2)) * (1 + s * t)) := by
      refine le_of_mul_le_mul_right (?_ : _ * ((t - y) * (1 + t ^ 2)) ≤ _ * ((t - y) * (1 + t ^ 2))) (by positivity)
      have a1 := mul_le_mul_of_nonneg_right f1 mn.le; have a2 := mul_le_mul_of_nonneg_left c2' (by positivity : 0 ≤ s * (1 + t ^ 2))
      have a3 : ((1 + u ^ 2) * t - u ^ 2 * s) * (1 + s ^ 2) * ((t - y) * (1 + t ^ 2)) * 1 ≤ s * ((u * v * s + (1 + v ^ 2)) * (1 + s * t)) * ((t - y) * (1 + t ^ 2)) * 1 := by linarith
      linarith
    linarith
  have k2 : (t - s) * (t ^ 2 + v ^ 2 * (1 + t ^ 2)) ≤ (1 + s * t) * (u ^ 2 * t + u * v) := by
    have a : ((1 + v ^ 2) * t - v ^ 2 * s) * (1 + t ^ 2) ≤ (u * v + t * (1 + u ^ 2)) * (1 + s * t) := by
      refine le_of_mul_le_mul_right (?_ : _ * ((y - s) * (1 + s ^ 2)) ≤ _ * ((y - s) * (1 + s ^ 2))) (by positivity)
      have a1 := mul_le_mul_of_nonneg_right f2 mn.le; have a2 := mul_le_mul_of_nonneg_left c1' n0.le
      linarith
    linarith
  have tn := t0.ne'
  have d0 : 0 < 1 - s * (1 / t) := by rw [show 1 - s * (1 / t) = (t - s) / t by field_simp]; positivity
  refine final5 (P := u ^ 2) (Q := v ^ 2) (x := 1 / t) (s := s) (w := u * v) (by positivity) (by positivity) (by positivity) s0 d0 rfl rfl rfl ?_ ?_ ?_ ?_
  · rw [show u * v * ((1 + (1 / t) ^ 2) * (1 + s ^ 2)) = u * v * ((1 + t ^ 2) * (1 + s ^ 2)) / t ^ 2 by field_simp; ring, show 1 / t + s = t * (1 + s * t) / t ^ 2 by field_simp]; gcongr
  · rw [show (1 + (1 / t) ^ 2) * (1 + s ^ 2) * (1 + u ^ 2 + v ^ 2) = ((1 + t ^ 2) * (1 + s ^ 2)) * (1 + u ^ 2 + v ^ 2) / t ^ 2 by field_simp; ring,
      show (1 - s * (1 / t)) * (2 + u ^ 2 + v ^ 2 + u * v * (1 / t + s)) = (t - s) * (t * (2 + u ^ 2 + v ^ 2) + u * v * (1 + s * t)) / t ^ 2 by field_simp]; gcongr
  · rw [show (1 - s * (1 / t)) * (1 + u ^ 2 * (1 + s ^ 2)) = (t - s) * (1 + u ^ 2 * (1 + s ^ 2)) / t by field_simp, show s * (1 / t + s) * (v ^ 2 + u * v * s) = s * (1 + s * t) * (v ^ 2 + u * v * s) / t by field_simp]; gcongr
  · rw [show (1 - s * (1 / t)) * (1 + v ^ 2 * (1 + (1 / t) ^ 2)) = (t - s) * (t ^ 2 + v ^ 2 * (1 + t ^ 2)) / t ^ 3 by field_simp; ring, show 1 / t * (1 / t + s) * (u ^ 2 + u * v * (1 / t)) = (1 + s * t) * (u ^ 2 * t + u * v) / t ^ 3 by field_simp]; gcongr

/-- **The intermediate range** (064t section 6): `v < z < u y`. -/
theorem Conf.range6 (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (s0 : 0 < s) (st' : s < t) (vz : v < z) (zu : z < u * y) : False := by
  have t0 := s0.trans st'
  have uv := mul_pos u0 v0
  have mn : 0 < (1 + t ^ 2) * (1 + s ^ 2) := by positivity
  have n0 : 0 < 1 + s ^ 2 := by positivity
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have w1 : 0 < 1 + s * t := by positivity
  have zv := sub_pos.2 vz
  have G0 := sub_pos.2 zu
  have ts := sub_pos.2 st'
  have yt : y < t := by
    by_contra c; push Not at c
    have a1 : 0 < v / s := by positivity
    have a2 : 0 < (1 + v ^ 2) / u := by positivity
    have a3 : 0 < (1 + v ^ 2) * y / (z - v) := by positivity
    refine h.bcd u0 v0 y0 z0 s0 st' (L := v / s + (1 + v ^ 2) / u + (1 + v ^ 2) * y / (z - v)) (by positivity) ?_ ?_ ?_ ?_
    · rw [← div_le_iff₀ s0]; linarith
    · rw [← div_le_iff₀ u0]; linarith
    · rw [← div_le_iff₀ zv]; linarith
    · have := mul_nonneg (sub_nonneg.2 c) (by positivity : 0 ≤ (v * s + (v / s + (1 + v ^ 2) / u + (1 + v ^ 2) * y / (z - v))) * (1 + s * t)); have := mul_pos z0 mn; linarith
  have hT : 1 + u ^ 2 ≤ u * v * t := by
    rcases h.wA with e | e | e | e | e | e
    · exact e.ge
    · rw [← e]; gcongr
    · have := mul_pos uv (sub_pos.2 yt); have := mul_pos v0 z0; linarith
    · exfalso; have : 0 < u ^ 2 * (t * s) := by positivity
      linarith
    · exfalso; have := mul_pos (mul_pos u0 t0) G0; linarith
    · exfalso; have := mul_pos (mul_pos u0 s0) G0; linarith
  have big : u * v < (1 + v ^ 2) * t := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (u * v) < _ * (u * v)) uv.le
    have := mul_le_mul_of_nonneg_left hT J0.le; have := sq_nonneg u; have := sq_nonneg v; linarith
  have hq : (1 + v ^ 2) * s = u * v ∨ (1 + v ^ 2) * s * y = v * (z - v) := by
    rcases h.wB with e | e | e | e | e | e
    · exfalso; linarith
    · exact Or.inl e
    · exfalso; have := mul_pos J0 y0; have := mul_pos u0 zv; linarith
    · exfalso; have : 0 < (1 + v ^ 2) * (t * s) := by positivity
      have := sq_nonneg v; linarith
    · exfalso; have := mul_lt_mul_of_pos_right big y0; have := mul_pos v0 G0; have := mul_pos v0 v0; linarith
    · exact Or.inr (by linarith)
  have sq : (1 + v ^ 2) * s ≤ u * v := by
    rcases hq with e | e
    · exact e.le
    · refine le_of_mul_le_mul_right (?_ : _ * y ≤ _ * y) y0
      rw [e]; have := mul_pos v0 G0; have := mul_pos v0 v0; linarith
  rcases le_or_gt (u * y - z) (u * s) with g | g
  · exact h.range1 u0 v0 y0 z0 s0 st' vz.le g hT sq (by linarith)
  have ys : 0 < y - s := pos_of_mul_pos_right (by linarith : 0 < u * (y - s)) u0.le
  have jB : (1 + v ^ 2) * t ≤ v ^ 2 * s + u * v * (1 + s ^ 2) := by
    by_contra c; push Not at c
    refine h.bD u0 v0 y0 z0 s0 st' (by have := mul_pos t0 zv; have := mul_pos v0 y0; linarith) c ?_
    have a1 := mul_lt_mul_of_pos_left c ys
    have a2 := mul_pos (mul_pos v0 n0) (by linarith : 0 < u * (y - s) - z)
    linarith
  have S0 : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
  have tb : (1 + v ^ 2) * (1 + u ^ 2) ≤ u * v * (v ^ 2 * s + u * v * (1 + s ^ 2)) := by
    have := mul_le_mul_of_nonneg_left jB uv.le; have := mul_le_mul_of_nonneg_left hT J0.le; linarith
  have uJ : 1 + v ^ 2 ≤ u * v ^ 2 := by
    have a1 : (1 + v ^ 2) ^ 2 * ((1 + v ^ 2) * (1 + u ^ 2)) ≤ u * v * (v ^ 2 * (1 + v ^ 2) * (u * v) + u * v * ((1 + v ^ 2) ^ 2 + (u * v) ^ 2)) := by
      have i1 := mul_le_mul_of_nonneg_left tb (sq_nonneg (1 + v ^ 2))
      have i2 := mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ u * v * (v ^ 2 * (1 + v ^ 2)))
      have i3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sq 2) (by positivity : 0 ≤ (u * v) ^ 2)
      linarith
    have a2 : (1 + v ^ 2) ^ 2 ≤ (u * v ^ 2) ^ 2 := le_of_mul_le_mul_right (by linarith : _ * (1 + u ^ 2 + v ^ 2) ≤ _ * (1 + u ^ 2 + v ^ 2)) S0
    exact (pow_le_pow_iff_left₀ J0.le (by positivity) two_ne_zero).1 a2
  have w2 : 2 ≤ u * v := le_of_mul_le_mul_right (by have := sq_nonneg (v - 1); linarith : _ * v ≤ _ * v) v0
  have c2 : v * z * ((1 + t ^ 2) * (1 + s ^ 2)) ≤ t * (1 + s * t) * (y - s) := by
    by_contra c; push Not at c
    exact h.two u0 v0 y0 z0 s0 st' vz.le (by have := small t s; have := mul_le_mul_of_nonneg_right w2 mn.le; linarith) c
  rcases hq with e | e
  · -- `s = q`: `A` and `B` change, `e₂` is added
    have vy : v * z < y := by
      refine lt_of_mul_lt_mul_right (?_ : _ * ((1 + t ^ 2) * (1 + s ^ 2)) < _ * ((1 + t ^ 2) * (1 + s ^ 2))) mn.le
      have a1 := mul_le_mul_of_nonneg_right (small t s) ys.le; have a2 := mul_pos s0 mn; have a3 := mul_pos y0 mn; linarith
    have uuvv : 1 + v ^ 2 ≤ u ^ 2 * v ^ 2 := by
      refine le_of_mul_le_mul_right (?_ : _ * v ^ 2 ≤ _ * v ^ 2) (pow_pos v0 2)
      have a1 := pow_le_pow_left₀ J0.le uJ 2; have a2 := sq_nonneg v; linarith
    have key : (u ^ 2 + (1 + u ^ 2) * (1 + v ^ 2)) * z < u ^ 3 * y * (1 + v ^ 2) := by
      refine lt_of_mul_lt_mul_right (?_ : _ * v < _ * v) v0.le
      have a1 := mul_lt_mul_of_pos_left vy (by positivity : 0 < u ^ 2 + (1 + u ^ 2) * (1 + v ^ 2))
      have a2 := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ u ^ 2 * (1 + v ^ 2) * y)
      have a3 := mul_le_mul_of_nonneg_right uuvv y0.le
      linarith
    have ge : 0 < v + u * y - z := by linarith
    obtain ⟨k, hk⟩ := quo 1 v0
    have k0 : 0 < k := pos_of_mul_pos_left (by rw [hk]; exact one_pos) v0.le
    obtain ⟨N, hN⟩ := quo ((1 + v ^ 2) * y + u * (z - v)) ge
    have N0 : 0 < N := pos_of_mul_pos_left (by rw [hN]; positivity) ge.le
    have Nu : 1 + v ^ 2 ≤ N * u := by
      refine le_of_mul_le_mul_right (?_ : _ * (v + u * y - z) ≤ _ * (v + u * y - z)) ge
      have e : N * u * (v + u * y - z) = (N * (v + u * y - z)) * u := by ring
      rw [e, hN]; have := mul_pos (pow_pos u0 2) zv; have := mul_pos J0 zv; linarith
    have Nt := mul_le_mul_of_nonneg_right Nu t0.le
    have kus : 1 + u ^ 2 - u * v * s ≤ 1 + k * (u * s) := by
      refine le_of_mul_le_mul_right (?_ : _ * ((1 + v ^ 2) * v) ≤ _ * ((1 + v ^ 2) * v)) (by positivity)
      have e1 : (1 + u ^ 2 - u * v * s) * ((1 + v ^ 2) * v) = (1 + u ^ 2) * ((1 + v ^ 2) * v) - u * v * v * ((1 + v ^ 2) * s) := by ring
      have e2 : (1 + k * (u * s)) * ((1 + v ^ 2) * v) = (1 + v ^ 2) * v + (k * v) * u * ((1 + v ^ 2) * s) := by ring
      rw [e1, e2, hk, e]; linarith
    have kG := mul_le_mul_of_nonneg_left g.le k0.le
    have vG := mul_le_mul_of_nonneg_left g.le v0.le
    have kt := mul_pos k0 (mul_pos u0 t0)
    have Nv := mul_pos N0 v0; have Ns := mul_pos N0 (mul_pos u0 s0); have v2 := mul_pos v0 v0; have u2 := sq_nonneg u
    have Jt := mul_pos J0 ts
    refine h.ab u0 v0 (l₁ := k) (n₁ := v) (l₂ := 0) (n₂ := N) ⟨k0.le, le_rfl, by positivity, by positivity, ge, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by have := mul_pos J0 y0; have := mul_pos u0 zv; linarith, by have := pow_pos u0 2; linarith, by rw [mul_zero]; exact J0, by rw [mul_zero, zero_mul]; positivity, ?_⟩ {1} Set.subsingleton_singleton (by simp) (by simp) (fun _ => ⟨le_rfl, Nu⟩)
    have e1 : N * k * (u * v) = N * u := by rw [show N * k * (u * v) = N * u * (k * v) by ring, hk, mul_one]
    rw [e1]
    refine lt_of_mul_lt_mul_right (?_ : _ * (v + u * y - z) < _ * (v + u * y - z)) ge.le
    rw [show N * u * (v + u * y - z) = (N * (v + u * y - z)) * u by ring, hN]
    have := mul_pos (by positivity : 0 < u ^ 2 + (1 + u ^ 2) * (1 + v ^ 2)) v0
    linarith
  · -- `s = v (z - v) / (y J)`
    have c3 : v * z * t ≤ (1 + s * t) * (y - s) := by
      refine le_of_mul_le_mul_right (?_ : _ * t ≤ _ * t) t0
      have a1 := mul_le_mul_of_nonneg_left (by have := mul_nonneg (sq_nonneg t) (sq_nonneg s); have := sq_nonneg s; linarith : t ^ 2 ≤ (1 + t ^ 2) * (1 + s ^ 2)) (mul_pos v0 z0).le
      linarith
    have c4 : v ^ 2 * t + y * (v ^ 2 * (s * t)) < y := by
      have a1 := mul_pos w1 s0
      have a2 : v * z * t = v ^ 2 * t + (1 + v ^ 2) * s * y * t := by rw [e]; ring
      rw [a2] at c3; linarith
    have a0 : 0 < y * (v ^ 2 * (s * t)) := by positivity
    have v1 : v ^ 2 < 1 := lt_of_mul_lt_mul_right (by linarith : v ^ 2 * t < 1 * t) t0.le
    have a1 : v ^ 2 * (s * t) < 1 := lt_of_mul_lt_mul_left (by have := mul_pos (pow_pos v0 2) t0; linarith : y * _ < y * _) y0.le
    have a2 : s * (v * (1 + u ^ 2)) < u := by
      refine lt_of_mul_lt_mul_right (?_ : _ * v < _ * v) v0.le
      have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ s * v ^ 2); have := mul_lt_mul_of_pos_left a1 uv; linarith
    have a3 : s * (u * v) < 1 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (1 + u ^ 2) < _ * (1 + u ^ 2)) H0.le
      have := mul_lt_mul_of_pos_left a2 u0; linarith
    have s2 : s ≤ 1 / 2 := by have := mul_le_mul_of_nonneg_left w2 s0.le; linarith
    have s4 : s ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ s0.le s2 2
    have b1 := mul_lt_mul_of_pos_left a3 (pow_pos v0 2)
    have b2 := mul_le_mul_of_nonneg_left s4 (sq_nonneg (u * v))
    have b3 := mul_lt_mul_of_pos_left v1 (pow_pos u0 2)
    linarith

/-- **Two blockers of the third axis with the same sign** (064t) do not occur. -/
theorem Conf.like (h : Conf u v y z t s) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (s0 : 0 < s) : False := by
  have main : ∀ {t s}, Conf u v y z t s → 0 < s → s < t → False := fun {t s} h s0 st' => by
    have t0 := s0.trans st'
    have ex := one_div_lt_one_div_of_lt s0 st'
    have uv := mul_pos u0 v0
    have uy := mul_pos u0 y0
    have J0 : 0 < 1 + v ^ 2 := by positivity
    have high : u * y ≤ z → v ≤ z → False := fun a b => by
      rcases le_or_gt z (u * y + v) with c | c
      swap
      · exact h.range5 u0 v0 y0 z0 s0 st' c
      refine h.range1 u0 v0 y0 z0 s0 st' b (by have := mul_pos u0 s0; linarith) ?_ ?_ c
      · have i1 := mul_le_mul_of_nonneg_left c (mul_pos u0 t0).le; have i2 := mul_le_mul_of_nonneg_left c (mul_pos u0 s0).le
        have i3 := mul_lt_mul_of_pos_left st' uv
        rcases h.wA with e | e | e | e | e | e
        · exact e.ge
        · linarith
        · exfalso; have := mul_nonneg v0.le (sub_nonneg.2 a); have := sq_nonneg u; linarith
        · exfalso; have : 0 < u ^ 2 * (t * s) := by positivity
          have := sq_nonneg u; linarith
        · linarith
        · linarith
      · have i1 := mul_le_mul_of_nonneg_left c v0.le
        have i3 := mul_lt_mul_of_pos_left st' J0
        rcases h.wB with e | e | e | e | e | e
        · linarith
        · exact e.le
        · exfalso; have := mul_nonneg u0.le (sub_nonneg.2 b); have := mul_pos J0 y0; linarith
        · exfalso; have : 0 < (1 + v ^ 2) * (t * s) := by positivity
          have := sq_nonneg v; linarith
        · have : (1 + v ^ 2) * t ≤ u * v := le_of_mul_le_mul_right (by linarith : _ * y ≤ _ * y) y0
          linarith
        · exact le_of_mul_le_mul_right (by linarith : _ * y ≤ _ * y) y0
    have e3 : ∀ {a b : ℝ}, a < b → a / y < b * (1 / y) := fun {a b} c => by rw [mul_one_div]; gcongr
    rcases lt_or_ge z (u * y) with a | a <;> rcases lt_or_ge v z with b | b
    · exact h.range6 u0 v0 y0 z0 s0 st' b a
    · exact h.low u0 v0 y0 t0 s0 a b
    · exact high a b.le
    · rcases eq_or_lt_of_le b with c | c
      · exact high a c.ge
      rcases eq_or_lt_of_le a with d | d
      · exact h.ex.low v0 u0 (by positivity) (by positivity) (by positivity) (e3 c) (by rw [div_le_iff₀ y0]; exact d.ge)
      · exact h.ex.cd.range6 v0 u0 (by positivity) (by positivity) (by positivity) ex (by rw [lt_div_iff₀ y0]; exact d) (e3 c)
  rcases lt_trichotomy t s with c | c | c
  · exact main h.cd t0 c
  · exact h.non.2.2.2.2.2.2.1 c
  · exact main h s0 c

end DoubleGroup
