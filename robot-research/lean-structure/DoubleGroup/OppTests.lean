import DoubleGroup.LikeTests

/-! # The tests of 064v for two parameters `t > 0` and `-d < 0` -/

namespace DoubleGroup

variable {u v y z t d : ℝ}

theorem Conf.exd (h : Conf u v y z t (-d)) : Conf v u (1 / y) (z / y) (1 / t) (-(1 / d)) := by
  have := h.ex; rwa [one_div_neg_eq_neg_one_div] at this

/-- **064r section 3**: `y < t` and `z ≥ u y` are impossible together. -/
theorem Conf.far (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (yt : y < t) (zu : u * y ≤ z) : False := by
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have ut := mul_pos u0 t0
  have um := mul_pos u0 m0
  have ty := sub_pos.2 yt
  have g1 : 0 < u * t + v := by positivity
  have g2 : 0 < u * (t - -d) := mul_pos u0 (by linarith)
  have g3 : 0 < u * (t - y) + z := by have := mul_pos u0 ty; linarith
  obtain ⟨l, hl⟩ := quo (1 + u ^ 2) ut; obtain ⟨k, hk⟩ := quo 1 u0
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [hl]; exact H0) ut.le
  have k0 : 0 < k := pos_of_mul_pos_left (by rw [hk]; exact one_pos) u0.le
  obtain ⟨a, ha⟩ := quo (u * t * v - (1 + u ^ 2)) g1; obtain ⟨b, hb⟩ := quo (-(1 + u ^ 2 + u ^ 2 * t * -d)) g2; obtain ⟨c, hc⟩ := quo (-(1 + u ^ 2 + u * t * (u * y - z))) g3
  obtain ⟨a', ha'⟩ := quo (u * v * (1 + t ^ 2) - t) g1; obtain ⟨c', hc'⟩ := quo (y - t + u * z * (1 + t ^ 2)) g3
  have lim : ∀ {M a x g : ℝ}, 0 < g → a * g = x → x < M * g → a < M := fun g0 e h => lt_of_mul_lt_mul_right (by rw [e]; exact h) g0.le
  have uu := mul_pos ut ut
  obtain ⟨n, n0, n1, n2, n3, n4⟩ := below ut (lim g1 ha (by linarith)) (lim g2 hb (by linarith)) (lim g3 hc (by linarith))
  obtain ⟨n', n0', n1', -, n3', n4'⟩ := below um (lim g1 ha' (by have := mul_pos um ut; linarith)) um (lim g3 hc' (by have := mul_pos um (mul_pos u0 ty); linarith))
  have a1 := mul_le_mul_of_nonneg_right n1 g1.le; have a2 := mul_le_mul_of_nonneg_right n2 g2.le; have a3 := mul_le_mul_of_nonneg_right n3 g3.le
  have b1 := mul_le_mul_of_nonneg_right n1' g1.le; have b3 := mul_le_mul_of_nonneg_right n3' g3.le
  rw [ha] at a1; rw [hb] at a2; rw [hc] at a3; rw [ha'] at b1; rw [hc'] at b3
  have lv := mul_pos l0 v0; have ld := mul_pos l0 (mul_pos u0 d0); have lg := mul_nonneg l0.le (sub_nonneg.2 zu)
  have kv := mul_pos k0 v0; have kz := mul_pos k0 z0
  have e1 : ∀ r, k * (u * r) = r := fun r => by rw [← mul_assoc, hk, one_mul]
  have uv := mul_pos u0 v0
  have p1 := mul_pos uv t0; have p2 := mul_pos uv m0; have p3 := mul_pos (mul_pos u0 z0) m0
  have p4 : 0 < u ^ 2 * t * d := by positivity
  have p5 := mul_nonneg ut.le (sub_nonneg.2 zu)
  refine h.at u0 v0 t0 (by linarith) g3 l n k n' n0 l0.le n0' hl.ge hk.ge a1 (by linarith) b1 (by have := e1 t; linarith) a2 (by linarith) a3 (by linarith) b3 (by have := e1 (t - y); linarith) ?_ ?_ ?_ ?_
  · have := mul_lt_mul_of_pos_right n4 l0; linarith
  · have := mul_lt_mul_of_pos_right n4' k0; have := e1 (1 + t ^ 2); linarith
  · have := mul_lt_mul_of_pos_right n4 (mul_pos k0 t0); have := e1 (t * t); have := mul_nonneg (sq_nonneg u) m0.le; linarith
  · have := mul_lt_mul_of_pos_right n4' (mul_pos l0 t0); have e : u * (1 + t ^ 2) * (l * t) = l * (u * t) * (1 + t ^ 2) := by ring
    rw [e, hl] at this; linarith

/-- The exchange of `Conf.far`. -/
theorem Conf.far' (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (yt : t < y) (zv : v ≤ z) : False :=
  h.exd.far v0 u0 (by positivity) (by positivity) (by positivity) (one_div_lt_one_div_of_lt t0 yt) (by rw [mul_one_div]; gcongr)

/-- **The negative rule** (064v section 2): `A` and the blocker with parameter `-d` change. -/
theorem Conf.neg (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (dv : v < u * d) (zv : z < v) (hT : u * v * t < 1 + u ^ 2) (hg : v * (u * y - z) < 1 + u ^ 2) : False := by
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have n0 : 0 < 1 + d ^ 2 := by positivity
  have X0 : 0 < 1 + u ^ 2 * (1 + d ^ 2) := by positivity
  have uv := mul_pos u0 v0; have ud := mul_pos u0 d0; have uy := mul_pos u0 y0
  have g1 := sub_pos.2 dv
  have g2 : 0 < u * (d + t) := by positivity
  have g3 : 0 < u * (d + y) - z := by linarith
  obtain ⟨l, hl⟩ := quo (1 + u ^ 2 + u * d * v) g1; obtain ⟨k, hk⟩ := quo (d + u * v * (1 + d ^ 2)) g1
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [hl]; positivity) g1.le
  have k0 : 0 < k := pos_of_mul_pos_left (by rw [hk]; positivity) g1.le
  obtain ⟨a, ha⟩ := quo (u ^ 2 * d * t - (1 + u ^ 2)) g2; obtain ⟨b, hb⟩ := quo (u * d * (u * y - z) - (1 + u ^ 2)) g3
  obtain ⟨n, hn, an, bn, or⟩ := pick a b
  have a1 := mul_le_mul_of_nonneg_right an g2.le; have b1 := mul_le_mul_of_nonneg_right bn g3.le
  rw [ha] at a1; rw [hb] at b1
  have up : ∀ {c x g : ℝ}, 0 < g → x * (u * d - v) ≤ c * g → c = k * (u * d - v) → x ≤ k * g := fun {c x g} g0 h e => by
    refine le_of_mul_le_mul_right (?_ : _ * (u * d - v) ≤ _ * (u * d - v)) g1
    have : k * g * (u * d - v) = k * (u * d - v) * g := by ring
    rw [this, ← e]; exact h
  have up' : ∀ {c x g : ℝ}, 0 < g → x * (u * d - v) ≤ c * g → c = l * (u * d - v) → x ≤ l * g := fun {c x g} g0 h e => by
    refine le_of_mul_le_mul_right (?_ : _ * (u * d - v) ≤ _ * (u * d - v)) g1
    have : l * g * (u * d - v) = l * (u * d - v) * g := by ring
    rw [this, ← e]; exact h
  have i1 := mul_pos v0 X0; have i2 := mul_pos (mul_pos u0 t0) X0; have i3 := mul_pos (by linarith : 0 < v + (u * y - z)) X0
  have i4 : 0 < (d * (v - z) + v * y) * (1 + u ^ 2 * (1 + d ^ 2)) := mul_pos (by have := mul_pos d0 (sub_pos.2 zv); have := mul_pos v0 y0; linarith) X0
  have j1 := mul_pos X0 (sub_pos.2 hT); have j2 := mul_pos X0 (sub_pos.2 hg)
  have j3 : 0 < (1 + u ^ 2 * (1 + d ^ 2)) * (u * t * (u * d - v) + d ^ 2 * (1 + u ^ 2 - u * v * t)) := mul_pos X0 (by have := mul_pos (mul_pos u0 t0) g1; have := mul_pos (pow_pos d0 2) (sub_pos.2 hT); linarith)
  have gg : 0 < (u * y - z) * (u * d - v) + d ^ 2 * (1 + u ^ 2 - v * (u * y - z)) ∨ u * y - z < 0 := by
    rcases lt_or_ge (u * y - z) 0 with c | c
    · exact Or.inr c
    · exact Or.inl (by have := mul_nonneg c g1.le; have := mul_pos (pow_pos d0 2) (sub_pos.2 hg); linarith)
  refine h.ad u0 d0 dv (by linarith) g3 l n k 0 hn l0.le le_rfl ?_ ?_ ?_ hl.ge ?_ hk.ge a1 ?_ b1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact up' ud (by linarith) hl.symm
  · have := up (c := d + u * v * (1 + d ^ 2)) (x := 1) u0 (by linarith) hk.symm; exact this
  · have := mul_nonneg hn g1.le; have : 0 < 1 + u ^ 2 + u * d * v := by positivity
    linarith
  · have : 0 < d + u * v * (1 + d ^ 2) := by positivity
    linarith
  · exact up' g2 (by linarith) hl.symm
  · exact up' g3 (by linarith) hl.symm
  · have : 0 < d + y + u * z * (1 + d ^ 2) := by positivity
    linarith
  · exact up g3 (by linarith) hk.symm
  · rcases or with rfl | rfl | rfl
    · rw [zero_mul]; exact H0
    · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * (d + t)) * (u * d - v)) < _ * ((u * (d + t)) * (u * d - v))) (by positivity)
      rw [show n * l * ((u * (d + t)) * (u * d - v)) = (n * (u * (d + t))) * (l * (u * d - v)) by ring, ha, hl]; linarith
    · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * (d + y) - z) * (u * d - v)) < _ * ((u * (d + y) - z) * (u * d - v))) (by positivity)
      rw [show n * l * ((u * (d + y) - z) * (u * d - v)) = (n * (u * (d + y) - z)) * (l * (u * d - v)) by ring, hb, hl]; linarith
  · rw [zero_mul]; exact n0
  · rcases or with rfl | rfl | rfl
    · rw [zero_mul, zero_mul]; positivity
    · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * (d + t)) * (u * d - v)) < _ * ((u * (d + t)) * (u * d - v))) (by positivity)
      rw [show n * k * d * ((u * (d + t)) * (u * d - v)) = (n * (u * (d + t))) * (k * (u * d - v)) * d by ring, ha, hk]; linarith
    · rcases gg with c | c
      · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * (d + y) - z) * (u * d - v)) < _ * ((u * (d + y) - z) * (u * d - v))) (by positivity)
        rw [show n * k * d * ((u * (d + y) - z) * (u * d - v)) = (n * (u * (d + y) - z)) * (k * (u * d - v)) * d by ring, hb, hk]
        have := mul_pos X0 c; linarith
      · have : n ≤ 0 := by
          refine nonpos_of_mul_nonpos_left (b := u * (d + y) - z) ?_ g3
          rw [hb]; have := mul_pos ud (neg_pos.2 c); linarith
        have := mul_nonneg (mul_nonneg (neg_nonneg.2 this) k0.le) d0.le; have := mul_pos H0 n0; linarith
  · rw [zero_mul, zero_mul]; positivity

/-- The exchange of `Conf.neg`. -/
theorem Conf.neg' (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (dv : u * d < v) (zu : z < u * y) (hT : u * v < (1 + v ^ 2) * t) (hg : u * (v - z) < (1 + v ^ 2) * y) : False := by
  refine h.exd.neg v0 u0 (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · rw [mul_one_div, lt_div_iff₀ d0]; exact dv
  · rw [div_lt_iff₀ y0]; exact zu
  · rw [mul_one_div, div_lt_iff₀ t0]; linarith
  · rw [show u * (v * (1 / y) - z / y) = u * (v - z) / y by field_simp, div_lt_iff₀ y0]; exact hg

/-- **The positive rule** (064v section 2): `A` and `C` change. -/
theorem Conf.posr (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (zu : z < u * y) (yt : y ≤ t) (W : v * y < t * (v - z)) (hg : v * (u * y - z) < 1 + u ^ 2)
    (hd : u * d * (u * y - z) < 1 + u ^ 2) (hh : (u * y - z) * (u * t + v * (1 + t ^ 2)) < (1 + u ^ 2) * t ^ 2) : False := by
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have X0 : 0 < 1 + u ^ 2 * (1 + t ^ 2) := by positivity
  have ut := mul_pos u0 t0; have um := mul_pos u0 m0; have ud := mul_pos u0 d0
  have G0 := sub_pos.2 zu
  have td : 0 < t + d := by linarith
  have g1 : 0 < u * t + v := by positivity
  have g2 : 0 < u * (t - -d) := mul_pos u0 (by linarith)
  have g3 : 0 < u * (t - y) + z := by have := mul_nonneg u0.le (sub_nonneg.2 yt); linarith
  obtain ⟨l, hl⟩ := quo (1 + u ^ 2 + u * t * (u * y - z)) g3; obtain ⟨k, hk⟩ := quo 1 u0
  have l0 : 0 < l := pos_of_mul_pos_left (by rw [hl]; positivity) g3.le
  have k0 : 0 < k := pos_of_mul_pos_left (by rw [hk]; exact one_pos) u0.le
  obtain ⟨a, ha⟩ := quo (u * t * v - (1 + u ^ 2)) g1; obtain ⟨b, hb⟩ := quo (-(1 + u ^ 2 + u ^ 2 * t * -d)) g2
  obtain ⟨a', ha'⟩ := quo (u * v * (1 + t ^ 2) - t) g1
  obtain ⟨n, n0, n1, n2, or⟩ := pick a b
  obtain ⟨n', n0', n1', -, or'⟩ := pick a' a'
  have a1 := mul_le_mul_of_nonneg_right n1 g1.le; have a2 := mul_le_mul_of_nonneg_right n2 g2.le
  have b1 := mul_le_mul_of_nonneg_right n1' g1.le
  rw [ha] at a1; rw [hb] at a2; rw [ha'] at b1
  have lim : ∀ {M a x g : ℝ}, 0 < g → a * g = x → x < M * g → a < M := fun g0 e h => lt_of_mul_lt_mul_right (by rw [e]; exact h) g0.le
  have uu := mul_pos ut ut
  have nn : n < u * t := by rcases or with rfl | rfl | rfl; exacts [ut, lim g1 ha (by linarith), lim g2 hb (by linarith)]
  have nn' : n' < u * (1 + t ^ 2) := by
    have : a' < u * (1 + t ^ 2) := lim g1 ha' (by have := mul_pos um ut; linarith)
    rcases or' with rfl | rfl | rfl; exacts [um, this, this]
  have up : ∀ {x g : ℝ}, x * (u * (t - y) + z) ≤ (1 + u ^ 2 + u * t * (u * y - z)) * g → x ≤ l * g := fun {x g} h => by
    refine le_of_mul_le_mul_right (?_ : _ * (u * (t - y) + z) ≤ _ * (u * (t - y) + z)) g3
    have : l * g * (u * (t - y) + z) = l * (u * (t - y) + z) * g := by ring
    rw [this, hl]; exact h
  have i1 := mul_pos G0 X0; have i2 := mul_pos v0 X0; have i3 := mul_pos ud X0
  have i4 := mul_pos (sub_pos.2 W) X0
  have j1 := mul_pos X0 (sub_pos.2 hg); have j2 := mul_pos X0 (sub_pos.2 hd); have j3 := mul_pos X0 (sub_pos.2 hh)
  have e1 : ∀ r, k * (u * r) = r := fun r => by rw [← mul_assoc, hk, one_mul]
  have kv := mul_pos k0 v0; have kz := mul_pos k0 z0
  have p2 := mul_pos (mul_pos u0 v0) m0; have p3 := mul_pos (mul_pos u0 z0) m0
  refine h.at u0 v0 t0 (by linarith) g3 l n k n' n0 l0.le n0' (up (by linarith)) hk.ge a1 (up (by linarith)) b1 (by have := e1 t; linarith) a2 (up (by linarith)) ?_ hl.ge ?_ (by have := e1 (t - y); linarith) ?_ ?_ ?_ ?_
  · have := mul_nonneg n0 g3.le; have := mul_pos ut G0; linarith
  · refine le_of_mul_le_mul_right (?_ : _ * (u * t + v) ≤ _ * (u * t + v)) g1
    have := mul_le_mul_of_nonneg_right b1 g3.le; linarith
  · rcases or with rfl | rfl | rfl
    · rw [zero_mul]; exact H0
    · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * t + v) * (u * (t - y) + z)) < _ * ((u * t + v) * (u * (t - y) + z))) (by positivity)
      rw [show n * l * ((u * t + v) * (u * (t - y) + z)) = (n * (u * t + v)) * (l * (u * (t - y) + z)) by ring, ha, hl]; linarith
    · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * (t - -d)) * (u * (t - y) + z)) < _ * ((u * (t - -d)) * (u * (t - y) + z))) (by positivity)
      rw [show n * l * ((u * (t - -d)) * (u * (t - y) + z)) = (n * (u * (t - -d))) * (l * (u * (t - y) + z)) by ring, hb, hl]; linarith
  · have := mul_lt_mul_of_pos_right nn' k0; have := e1 (1 + t ^ 2); linarith
  · have := mul_lt_mul_of_pos_right nn (mul_pos k0 t0); have := e1 (t * t); have := mul_nonneg (sq_nonneg u) m0.le; linarith
  · have c : n' = 0 ∨ n' = a' := by tauto
    rcases c with rfl | rfl
    · rw [zero_mul, zero_mul]; positivity
    · refine lt_of_mul_lt_mul_right (?_ : _ * ((u * t + v) * (u * (t - y) + z)) < _ * ((u * t + v) * (u * (t - y) + z))) (by positivity)
      rw [show n' * l * t * ((u * t + v) * (u * (t - y) + z)) = (n' * (u * t + v)) * (l * (u * (t - y) + z)) * t by ring, ha', hl]; linarith

/-- **Three sectors, first condition** (064v (7)): `M₀ ≤ u`, `M₀ < d v` for `M₀ (y + d) = z (1 + d²)`. -/
theorem Conf.abd1 (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (zu : z < u * y) (zv : z < v) (yt : y ≤ t) (W : v * y ≤ t * (v - z))
    (c1 : z * (1 + d ^ 2) ≤ u * (y + d)) (c2 : z * (1 + d ^ 2) < d * v * (y + d)) : False := by
  have g : 0 < y + d := by positivity
  obtain ⟨M, hM⟩ := quo (z * (1 + d ^ 2)) g
  have M0 : 0 < M := pos_of_mul_pos_left (by rw [hM]; positivity) g.le
  have Mu : M ≤ u := le_of_mul_le_mul_right (by rw [hM]; exact c1) g
  have Mv : M < d * v := lt_of_mul_lt_mul_right (by rw [hM]; exact c2) g.le
  have Mv' := sub_pos.2 Mv
  have H0 : 0 < 1 + u ^ 2 := by positivity
  obtain ⟨N, hN⟩ : ∃ N, N = (1 + v ^ 2) * t / v + u * (1 + v ^ 2) + (1 + v ^ 2) / (d * v - M) + 1 := ⟨_, rfl⟩
  have p1 : 0 < (1 + v ^ 2) * t / v := by positivity
  have p2 : 0 < u * (1 + v ^ 2) := by positivity
  have p3 : 0 < (1 + v ^ 2) / (d * v - M) := by positivity
  have N0 : 0 < N := by rw [hN]; positivity
  have q1 : 0 < u * t := by positivity
  have q2 : 0 < (u * N + 1) / v := by positivity
  have q3 : 0 < (u * M + (1 + d ^ 2)) / (d * M) := by positivity
  obtain ⟨L, hL⟩ := quo (u * t + (u * N + 1) / v + (u * M + (1 + d ^ 2)) / (d * M)) H0
  have L0 : 0 < L := pos_of_mul_pos_left (by rw [hL]; positivity) H0.le
  have hL : (1 + u ^ 2) * L = u * t + (u * N + 1) / v + (u * M + (1 + d ^ 2)) / (d * M) := by rw [← hL]; ring
  refine h.abd u0 v0 y0 z0 t0 d0 zu zv yt W L0 N0 M0 ?_ ?_ (by linarith) ?_ ?_ ?_ ?_ ?_
  · rw [hL]; linarith
  · have : (1 + v ^ 2) * t / v < N := by rw [hN]; linarith
    rw [div_lt_iff₀ v0] at this; linarith
  · rw [hL, ← div_le_iff₀ v0]; linarith
  · have := mul_le_mul_of_nonneg_right (by rw [hN]; linarith : u * (1 + v ^ 2) ≤ N) L0.le; have := mul_pos N0 v0; linarith
  · rw [hL, mul_assoc, ← div_le_iff₀ (by positivity)]; linarith
  · have := mul_nonneg L0.le (sub_nonneg.2 Mu); linarith
  · have : (1 + v ^ 2) / (d * v - M) < N := by rw [hN]; linarith
    rw [div_lt_iff₀ Mv'] at this; linarith

/-- **Three sectors, second condition** (064v (7)): `d y > 1` and `z (v + u J t) < v² H`. -/
theorem Conf.abd2 (h : Conf u v y z t (-d)) (u0 : 0 < u) (v0 : 0 < v) (y0 : 0 < y) (z0 : 0 < z) (t0 : 0 < t) (d0 : 0 < d) (zu : z < u * y) (zv : z < v) (yt : y ≤ t) (W : v * y ≤ t * (v - z))
    (dy : 1 < d * y) (tq : u * v < (1 + v ^ 2) * t) (c : z * (v + u * ((1 + v ^ 2) * t)) < v ^ 2 * (1 + u ^ 2)) : False := by
  have g : 0 < y + d := by positivity
  have J0 : 0 < 1 + v ^ 2 := by positivity
  have n1 : 1 + d ^ 2 < d * (y + d) := by linarith
  have c2 : z * (1 + d ^ 2) < d * z * (y + d) := by have := mul_lt_mul_of_pos_left n1 z0; linarith
  rcases le_or_gt (z * (1 + d ^ 2)) (u * (y + d)) with c1 | c1
  · refine h.abd1 u0 v0 y0 z0 t0 d0 zu zv yt W c1 (c2.trans ?_)
    have := mul_pos (mul_pos d0 g) (sub_pos.2 zv); linarith
  obtain ⟨M, hM⟩ := quo (z * (1 + d ^ 2)) g
  have M0 : 0 < M := pos_of_mul_pos_left (by rw [hM]; positivity) g.le
  have Mu : u < M := lt_of_mul_lt_mul_right (by rw [hM]; exact c1) g.le
  have Mz : M < d * z := lt_of_mul_lt_mul_right (by rw [hM]; exact c2) g.le
  have Mn : M ≤ u * (1 + d ^ 2) := by
    refine le_of_mul_le_mul_right (?_ : _ * (y + d) ≤ _ * (y + d)) g
    rw [hM]; have := mul_pos (sub_pos.2 zu) (by positivity : 0 < 1 + d ^ 2); have : 0 < u * d * (1 + d ^ 2) := by positivity
    linarith
  have Mu' := sub_pos.2 Mu
  obtain ⟨L, hL⟩ := quo d Mu'
  have L0 : 0 < L := pos_of_mul_pos_left (by rw [hL]; exact d0) Mu'.le
  have Lz : 1 < L * z := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (M - u) < _ * (M - u)) Mu'.le
    rw [show L * z * (M - u) = L * (M - u) * z by ring, hL]; linarith
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have big : v + u * ((1 + v ^ 2) * t) < v ^ 2 * (1 + u ^ 2) * L := by
    have a := mul_lt_mul_of_pos_right c L0
    have b := mul_lt_mul_of_pos_right Lz (by positivity : 0 < v + u * ((1 + v ^ 2) * t)); linarith
  obtain ⟨N, hN⟩ := quo ((1 + u ^ 2) * L * v - 1) u0
  have Nt : (1 + v ^ 2) * t < v * N := by
    refine lt_of_mul_lt_mul_left (?_ : u * _ < u * _) u0.le
    have : u * (v * N) = v * (N * u) := by ring
    rw [this, hN]; linarith
  have N0 : 0 < N := pos_of_mul_pos_right ((by positivity : 0 < (1 + v ^ 2) * t).trans Nt) v0.le
  have Nu : u < N := lt_of_mul_lt_mul_left (by linarith : v * u < v * N) v0.le
  refine h.abd u0 v0 y0 z0 t0 d0 zu zv yt W L0 N0 M0 ?_ Nt (by linarith) (by linarith) ?_ ?_ hL.le ?_
  · refine lt_of_mul_lt_mul_left (?_ : v ^ 2 * _ < v ^ 2 * _) (sq_nonneg v)
    have := mul_pos u0 t0; linarith
  · refine le_of_mul_le_mul_right (?_ : _ * (v * (1 + u ^ 2)) ≤ _ * (v * (1 + u ^ 2))) (by positivity)
    have e : (1 + u ^ 2) * L * v = N * u + 1 := by linarith
    have a := mul_nonneg (sub_nonneg.2 Nu.le) (by positivity : 0 ≤ u * N + (1 + v ^ 2))
    have e1 : u * L * (1 + v ^ 2) * (v * (1 + u ^ 2)) = u * (1 + v ^ 2) * ((1 + u ^ 2) * L * v) := by ring
    have e2 : N * (v + L) * (v * (1 + u ^ 2)) = N * v ^ 2 * (1 + u ^ 2) + N * ((1 + u ^ 2) * L * v) := by ring
    rw [e1, e2, e]; linarith
  · refine le_of_mul_le_mul_right (?_ : _ * (M - u) ≤ _ * (M - u)) Mu'
    have a := mul_nonneg (by positivity : 0 ≤ u * M + 1) (sub_nonneg.2 Mn)
    have e1 : (1 + u ^ 2) * L * d * M * (M - u) = (1 + u ^ 2) * (L * (M - u)) * d * M := by ring
    rw [e1, hL]; linarith
  · have a : v < t * d * (v - z) := by
      have a1 := mul_le_mul_of_nonneg_left W d0.le; have a2 := mul_lt_mul_of_pos_right dy v0; linarith
    have b1 := mul_lt_mul_of_pos_left Mz N0
    have b2 := mul_lt_mul_of_pos_right Nt (mul_pos d0 (sub_pos.2 zv))
    have b3 := mul_lt_mul_of_pos_left a J0
    have b4 : v * (1 + v ^ 2) < v * (N * (d * (v - z))) := by linarith
    have b5 := lt_of_mul_lt_mul_left b4 v0.le
    linarith

end DoubleGroup
