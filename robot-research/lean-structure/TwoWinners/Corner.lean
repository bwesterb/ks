import TwoWinners.Cert

/-! # The third corner of the triangle, with all it needs -/

namespace TwoWinners

theorem q2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
theorem q_gt : (1.414 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
theorem q_lt : √2 < (1.4143 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-- `1 + 2 s - s² = √2 (1 + s²) sin θ`, `1 - 2 s - s² = √2 (1 + s²) cos θ`. -/
def rE (s : ℝ) : ℝ := 1 + 2 * s - s * s
def rC (s : ℝ) : ℝ := 1 - 2 * s - s * s
def rS (s : ℝ) : ℝ := 1 + s * s
/-- The two squared lengths, plus `m = 5 - 2 √2`. -/
noncomputable def rY (s : ℝ) : ℝ := 10 - 4 * √2 + (2 - 2 * √2) * s + (7 - 4 * √2) * (s * s)
noncomputable def rQ (x y z : ℝ) : ℝ := x * x + y * y + z * z + (5 - 2 * √2) * (y * y)
/-- The cubic `p` of the certificate. -/
noncomputable def pc (s t : ℝ) : ℝ := fP kR s t / 340

theorem kE (s : ℝ) : fE kR s = rE s := by simp only [fE, kR, rE]; push_cast; ring
theorem kC (s : ℝ) : fC kR s = rC s := by simp only [fC, kR, rC]; push_cast; ring
theorem kS (s : ℝ) : fS kR s = rS s := by simp only [fS, kR, rS]; push_cast; ring
theorem kY (s : ℝ) : fY kR s = rY s := by simp only [fY, kR, rY]; push_cast; ring
theorem kQ (x y z : ℝ) : fQ kR x y z = rQ x y z := by simp only [fQ, kR, rQ]; push_cast; ring

theorem rE_nonneg {s : ℝ} (h1 : -(√2 - 1) ≤ s) (h3 : s ≤ √2 - 1) : 0 ≤ rE s := by
  have := q2; have := q_gt; have := q_lt
  have e : rE s = (√2 + 1) * (√2 - 1 + s) * (1 - (√2 - 1) * s) := by
    unfold rE; linear_combination (√2 * s + s ^ 2 - s - 1) * q2
  rw [e]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

theorem rC_nonneg {s : ℝ} (h1 : -(√2 - 1) ≤ s) (h3 : s ≤ √2 - 1) : 0 ≤ rC s := by
  have := q2; have := q_gt; have := q_lt
  have e : rC s = (√2 - 1 - s) * (s + √2 + 1) := by unfold rC; linear_combination (-1 : ℝ) * q2
  rw [e]
  exact mul_nonneg (by linarith) (by linarith)

theorem rS_pos (s : ℝ) : 0 < rS s := by unfold rS; linarith [mul_self_nonneg s]

theorem rY_pos (s : ℝ) : 0 < rY s := by
  have := q_gt; have := q_lt
  unfold rY
  nlinarith [sq_nonneg (s - (1/3 : ℝ)), sq_nonneg s]

theorem rC_le (s : ℝ) : rC s ≤ √2 * rS s := by
  have := q2; have := q_gt; have := q_lt; unfold rC rS; nlinarith [sq_nonneg ((√2 + 1) * s + 1)]
theorem rE_le (s : ℝ) : rE s ≤ √2 * rS s := by
  have := q2; have := q_gt; have := q_lt; unfold rE rS; nlinarith [sq_nonneg ((√2 + 1) * s - 1)]

/-- The conditions on a corner `(x, y, z)`: it lies in the closed region, and the tetrahedron is large
enough. -/
structure Good (s t x y z : ℝ) : Prop where
  x0 : 0 ≤ x
  xy : x < y
  z0 : 0 ≤ z
  l1 : 0 ≤ √2 * rS s * x - rC s * y - rE s * z
  l3 : 0 ≤ √2 * rS s * x - rE s * y + rC s * z
  l4 : 0 ≤ √2 * rS s * x + rE s * y - rC s * z
  l6 : 0 ≤ rC t * x + rE t * z - √2 * rS t * y
  big : (s - t) * pc s t * (rY s * rY t * rQ x y z) ≤ 4 * (2 - √2) * (245 - 166 * √2) * (y * (y - x))

theorem corner_pi {s t : ℝ} (hs : s = √2 - 1) (ht : t = -(√2 - 1)) : fP kR s t ≤ 0 := by
  have := q2; have := q_gt; have := q_lt
  have e : fP kR s t = 8449 * √2 - 11968 := by
    simp only [fP, kR, hs, ht]; push_cast
    ring_nf
    have h2 : √2 ^ 2 = 2 := by rw [pow_two]; exact q2
    have h3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, h2]
    simp only [h2, h3]; ring
  rw [e]; nlinarith

set_option maxHeartbeats 2000000 in
theorem exists_corner {s t : ℝ} (h1 : -(√2 - 1) ≤ t) (h2 : t < s) (h3 : s ≤ √2 - 1) (hp : 0 < pc s t) :
    -(√2 - 1) < t ∧ s < √2 - 1 ∧ ∃ x y z, Good s t x y z := by
  have h := q2; have g1 := q_gt; have g2 := q_lt
  have hP : 0 < fP kR s t := by unfold pc at hp; linarith
  have Es := rE_nonneg (h1.trans h2.le) h3
  have Et := rE_nonneg h1 (h2.le.trans h3)
  have Cs := rC_nonneg (h1.trans h2.le) h3
  have Ct := rC_nonneg h1 (h2.le.trans h3)
  have Ss := rS_pos s
  have St := rS_pos t
  have Ys := rY_pos s
  have Yt := rY_pos t
  have us : 0 < √2 - 1 + s := by linarith
  have ut : 0 ≤ √2 - 1 + t := by linarith
  have q0 : 0 < √2 := by linarith
  rcases certificate h1 h2.le h3 with h0 | ⟨hA, hN⟩ | ⟨hA, hN⟩
  · linarith
  · -- the first corner
    simp only [fN1, fA, x1, y1, z1, kE, kC, kS, kY, kQ, fU] at hA hN
    simp only [kR] at hA hN
    push_cast at hA hN
    set A := √2 * (rE s * rS t) + √2 * (rC s * rS t) - √2 * (rC t * rS s) - rE s * rE t + rC s * rE t with hAd
    have hA : 0 ≤ A := by rw [hAd]; linarith
    set x := √2 * (rE s * rS t) + rC s * rE t with hx
    set y := √2 * (rE t * rS s) + rE s * rC t with hy
    set z := 2 * (rS s * rS t) - rC s * rC t with hz
    have ex : (0 + 1 * √2) * (rE s * rS t) + rC s * rE t = x := by rw [hx]; ring
    have ey : (0 + 1 * √2) * (rE t * rS s) + rE s * rC t = y := by rw [hy]; ring
    have ez : (2 + 0 * √2) * (rS s * rS t) + (-1 + 0 * √2) * (rC s * rC t) = z := by rw [hz]; ring
    rw [ex, ey, ez] at hN
    have exy : y - x = (4 + 2 * √2) * (√2 - 1 + s) * (√2 - 1 + t) * (s - t) := by
      rw [hx, hy]; unfold rE rC rS
      linear_combination (√2 * (-2 * s + 2 * t) - 2 * s ^ 2 + 2 * t ^ 2) * h
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have y0 : 0 ≤ y := by rw [hy]; positivity
    have ut' : 0 < √2 - 1 + t := by
      rcases ut.lt_or_eq with h' | h'
      · exact h'
      exfalso
      have Es' : 0 < rE s := by
        have e : rE s = (√2 + 1) * (√2 - 1 + s) * (1 - (√2 - 1) * s) := by
          unfold rE; linear_combination (√2 * s + s ^ 2 - s - 1) * q2
        rw [e]; exact mul_pos (mul_pos (by linarith) us) (by nlinarith)
      have Ct' : 0 < rC t := by
        have e : rC t = (√2 - 1 - t) * (t + √2 + 1) := by unfold rC; linear_combination (-1 : ℝ) * q2
        rw [e]; exact mul_pos (by linarith) (by linarith)
      have y1 : 0 < y := by rw [hy]; positivity
      have Q0 : 0 < rQ x y z := by
        unfold rQ
        have := mul_pos (show 0 < 5 - 2 * √2 by linarith) (mul_pos y1 y1)
        linarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
      have : 0 < fP kR s t * (rY s * (rY t * rQ x y z)) := by positivity
      have e : (-1 + 1 * √2 + t) = 0 := by linarith
      rw [e] at hN; linarith
    have su : s < √2 - 1 := by
      refine h3.lt_of_ne fun e => ?_
      have : A = 2 * rS (√2 - 1) * (1 + √2) * (t * t - (√2 - 1) * (√2 - 1)) := by
        rw [hAd, e]; unfold rE rC rS
        linear_combination (2 * √2 ^ 3 - 6 * √2 ^ 2 + √2 * (-3 * t ^ 2 + 2 * t + 7) + 4 * t ^ 2 - 4 * t - 4) * h
      have k : t * t - (√2 - 1) * (√2 - 1) < 0 := by nlinarith
      have k2 : 0 < 2 * rS (√2 - 1) * (1 + √2) := by have := rS_pos (√2 - 1); positivity
      rw [this] at hA; nlinarith
    refine ⟨by linarith, su, x, y, z, x0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : 0 < y - x := by
        rw [exy]; exact mul_pos (mul_pos (mul_pos (by linarith) us) ut') (by linarith)
      linarith
    · rw [hz]
      have a1 : rC s ≤ √2 * rS s := rC_le s
      have a2 : rC t ≤ √2 * rS t := rC_le t
      have := mul_le_mul a1 a2 Ct (by positivity)
      have e : √2 * rS s * (√2 * rS t) = 2 * (rS s * rS t) := by linear_combination (rS s * rS t) * h
      linarith
    · refine le_of_eq (Eq.symm ?_)
      rw [hx, hy, hz]; unfold rE rC rS
      linear_combination (-s ^ 4 * t ^ 2 - s ^ 4 + 2 * s ^ 3 * t ^ 2 + 2 * s ^ 3 + 2 * s * t ^ 2 + 2 * s + t ^ 2 + 1) * h
    · have e : √2 * rS s * x - rE s * y + rC s * z = √2 * rS s * A := by
        rw [hx, hy, hz, hAd]; unfold rE rC rS
        linear_combination (-2 * s ^ 4 * t + 2 * s ^ 4 + 2 * s ^ 3 * t ^ 2 + 2 * s ^ 3 - 2 * s ^ 2 * t ^ 2 -
          4 * s ^ 2 * t + 2 * s ^ 2 + 2 * s * t ^ 2 + 2 * s - 2 * t ^ 2 - 2 * t) * h
      rw [e]; positivity
    · have e : √2 * rS s * x + rE s * y - rC s * z = √2 * rS s * (√2 * (rE s * rS t) + rE s * rE t +
          rC s * rE t + √2 * (2 * ((s - t) * (1 + s + t - s * t)))) := by
        rw [hx, hy, hz]; unfold rE rC rS
        linear_combination (2 * s ^ 4 * t - 2 * s ^ 4 - 2 * s ^ 3 * t ^ 2 - 2 * s ^ 3 + 2 * s ^ 2 * t ^ 2 +
          4 * s ^ 2 * t - 2 * s ^ 2 - 2 * s * t ^ 2 - 2 * s + 2 * t ^ 2 + 2 * t) * h
      have k : 0 ≤ 1 + s + t - s * t := by nlinarith [mul_nonneg us.le (show 0 ≤ 1 - t by linarith)]
      have k' : 0 ≤ (s - t) * (1 + s + t - s * t) := mul_nonneg (by linarith) k
      rw [e]; positivity
    · refine le_of_eq (Eq.symm ?_)
      rw [hx, hy, hz]; unfold rE rC rS
      linear_combination (s ^ 2 * t ^ 4 - 2 * s ^ 2 * t ^ 3 - 2 * s ^ 2 * t - s ^ 2 + t ^ 4 - 2 * t ^ 3 - 2 * t - 1) * h
    · have st : 0 ≤ s - t := by linarith
      have := mul_nonneg st hN
      rw [exy]
      have e : 4 * (2 - √2) * (245 - 166 * √2) * (y * ((4 + 2 * √2) * (√2 - 1 + s) * (√2 - 1 + t) * (s - t))) =
          16 * (245 - 166 * √2) * (y * ((√2 - 1 + s) * (√2 - 1 + t) * (s - t))) := by
        linear_combination (-8 * (245 - 166 * √2) * (y * ((√2 - 1 + s) * (√2 - 1 + t) * (s - t)))) * h
      rw [e]; unfold pc; linarith
  · -- the second corner
    simp only [fN2, fA, x2, y2, z2, kE, kC, kS, kY, kQ] at hA hN
    simp only [kR] at hA hN
    push_cast at hA hN
    set A := √2 * (rE s * rS t) + √2 * (rC s * rS t) - √2 * (rC t * rS s) - rE s * rE t + rC s * rE t with hAd
    have hA : A ≤ 0 := by rw [hAd]; linarith
    set x := rE s * rE t - √2 * (rC s * rS t) with hx
    set y := √2 * (rE t * rS s) - rC s * rC t with hy
    set z := 2 * (rS s * rS t) - rE s * rC t with hz
    have ex : rE s * rE t + (0 + -1 * √2) * (rC s * rS t) = x := by rw [hx]; ring
    have ey : (0 + 1 * √2) * (rE t * rS s) + (-1 + 0 * √2) * (rC s * rC t) = y := by rw [hy]; ring
    have ez : (2 + 0 * √2) * (rS s * rS t) + (-1 + 0 * √2) * (rE s * rC t) = z := by rw [hz]; ring
    rw [ex, ey, ez] at hN
    have exy : y - x = 2 * (√2 + 1) * (√2 - 1 + t) * (√2 - 1 - s) * (1 + t - s + s * t) := by
      rw [hx, hy]; unfold rE rC rS
      linear_combination (√2 * (-2 * s * t + 2 * s - 2 * t - 2) + 2 * s ^ 2 * t - 2 * s ^ 2 - 2 * s * t ^ 2 +
        6 * s * t - 2 * t ^ 2 + 2) * h
    have k0 : 0 ≤ 1 + t - s + s * t := by nlinarith [mul_nonneg ut (show 0 ≤ 1 + s by linarith)]
    have yx : 0 ≤ y - x := by
      rw [exy]; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) ut) (by linarith)) k0
    have a1 : rE s ≤ √2 * rS s := rE_le s
    have a2 : rC t ≤ √2 * rS t := rC_le t
    have ess : √2 * rS s * (√2 * rS t) = 2 * (rS s * rS t) := by linear_combination (rS s * rS t) * h
    have z0 : 0 ≤ z := by
      have := mul_le_mul a1 a2 Ct (by positivity)
      rw [hz]; linarith
    have l1 : √2 * rS s * x - rC s * y - rE s * z = √2 * rS s * -A := by
      rw [hx, hy, hz, hAd]; unfold rE rC rS
      linear_combination (2 * s ^ 4 * t - 2 * s ^ 4 + 2 * s ^ 3 * t ^ 2 + 2 * s ^ 3 + 2 * s ^ 2 * t ^ 2 +
        4 * s ^ 2 * t - 2 * s ^ 2 + 2 * s * t ^ 2 + 2 * s + 2 * t ^ 2 + 2 * t) * h
    have l3 : √2 * rS s * x - rE s * y + rC s * z = 0 := by
      rw [hx, hy, hz]; unfold rE rC rS
      linear_combination (s ^ 4 * t ^ 2 + s ^ 4 + 2 * s ^ 3 * t ^ 2 + 2 * s ^ 3 + 2 * s * t ^ 2 + 2 * s - t ^ 2 - 1) * h
    have l1' : 0 ≤ √2 * rS s * -A := mul_nonneg (by positivity) (by linarith)
    have hyx : 0 < y - x := by
      refine yx.lt_of_ne' fun e0 => ?_
      -- `t = - u` or `s = u`; not both
      have P : 0 < rY s * (rY t * rQ x y z) ∨ (s = √2 - 1 ∧ t = -(√2 - 1)) := by
        by_cases hq : 0 < rQ x y z
        · left; positivity
        · right
          have m0 : 0 < 5 - 2 * √2 := by linarith
          have hq : rQ x y z ≤ 0 := not_lt.1 hq
          unfold rQ at hq
          have zz : z * z = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
          have zz : z = 0 := mul_self_eq_zero.1 zz
          rw [hz] at zz
          have b1 : √2 * rS s - rE s = (√2 + 1) * (√2 - 1 - s) ^ 2 := by
            unfold rE rS; linear_combination (-√2 + 2 * s + 1) * h
          have b2 : √2 * rS t - rC t = (√2 + 1) * (√2 - 1 + t) ^ 2 := by
            unfold rC rS; linear_combination (-√2 - 2 * t + 1) * h
          have c1 : 0 ≤ (√2 * rS s - rE s) * (√2 * rS t) := mul_nonneg (by linarith) (by positivity)
          have c2 : 0 ≤ rE s * (√2 * rS t - rC t) := mul_nonneg Es (by linarith)
          have c3 : (√2 * rS s - rE s) * (√2 * rS t) + rE s * (√2 * rS t - rC t) = 0 := by
            have : (√2 * rS s - rE s) * (√2 * rS t) + rE s * (√2 * rS t - rC t) =
              √2 * rS s * (√2 * rS t) - rE s * rC t := by ring
            rw [this, ess]; exact zz
          have d1 : (√2 * rS s - rE s) * (√2 * rS t) = 0 := by linarith
          have d2 : √2 * rS s - rE s = 0 := (mul_eq_zero.1 d1).resolve_right (by positivity)
          have d3 : rE s * (√2 * rS t - rC t) = 0 := by linarith
          have d4 : √2 * rS t - rC t = 0 := (mul_eq_zero.1 d3).resolve_left (by
            have : rE s = √2 * rS s := by linarith
            rw [this]; positivity)
          rw [b1] at d2; rw [b2] at d4
          have w : √2 + 1 ≠ 0 := by positivity
          have d2 := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 d2).resolve_left w)
          have d4 := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 d4).resolve_left w)
          constructor <;> linarith
      rcases P with P | ⟨e1, e2⟩
      · have : 0 < (s - t) * (fP kR s t * (rY s * (rY t * rQ x y z))) :=
          mul_pos (by linarith) (mul_pos hP P)
        have e : y + (-1 + 0 * √2) * x = 0 := by linarith
        have e' : s + (-1 + 0 * √2) * t = s - t := by ring
        rw [e, e'] at hN; linarith
      · exact absurd hP (not_lt.2 (corner_pi e1 e2))
    have ut' : 0 < √2 - 1 + t := by
      refine ut.lt_of_ne fun e => ?_
      rw [exy, ← e] at hyx; simp at hyx
    have su : s < √2 - 1 := by
      refine h3.lt_of_ne fun e => ?_
      rw [exy, e] at hyx; simp at hyx
    -- `√2 S x = C y + E z + …`, with `x ≤ y`
    have x0 : 0 ≤ x := by
      by_contra hx0
      have hx0 : x < 0 := not_le.1 hx0
      -- `l1`, `l3`: `x² + (…)² = y² + z²`; use both forms directly
      have e1 : 0 ≤ √2 * rS s * x - rC s * y - rE s * z := by rw [l1]; exact l1'
      have n1 : √2 * rS s * x < 0 := mul_neg_of_pos_of_neg (by positivity) hx0
      have n2 : 0 ≤ rE s * z := by positivity
      have n3 : rC s * y < 0 := by linarith
      have y0 : y < 0 := by by_contra h'; exact absurd (mul_nonneg Cs (not_lt.1 h')) (not_le.2 n3)
      have n4 : √2 * rS s * x = rE s * y - rC s * z := by linarith
      have a3 : rC s ≤ √2 * rS s := rC_le s
      -- `√2 S x ≥ C y ≥ √2 S y`, so `x ≥ y`
      have n5 : √2 * rS s * y ≤ rC s * y := by nlinarith
      have : √2 * rS s * y ≤ √2 * rS s * x := by linarith
      have : y ≤ x := le_of_mul_le_mul_left this (by positivity)
      linarith
    refine ⟨by linarith, su, x, y, z, x0, by linarith, z0, by rw [l1]; exact l1', l3.ge, ?_, ?_, ?_⟩
    · have : √2 * rS s * x + rE s * y - rC s * z = 2 * (√2 * rS s * x) := by linarith
      rw [this]; positivity
    · refine le_of_eq (Eq.symm ?_)
      rw [hx, hy, hz]; unfold rE rC rS
      linear_combination (s ^ 2 * t ^ 4 - 2 * s ^ 2 * t ^ 3 - 2 * s ^ 2 * t - s ^ 2 + t ^ 4 - 2 * t ^ 3 - 2 * t - 1) * h
    · unfold pc; linarith

end TwoWinners
