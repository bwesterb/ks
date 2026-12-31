import Mathlib

/-! The algebra of the cycle of contacts (056bp43 section 2, 056bp44 sections 1 to 3). -/

namespace SharedRaySix

/-- The possibilities I, II, III for consecutive magnitudes, I weakened to an inequality. -/
def Step (h x y : ℝ) : Prop := h * x ≤ y ∨ h * (x * y) = y ^ 2 + 1 ∨ y * (1 + (1 + h ^ 2) * x ^ 2) = h * x

/-- Type R for opposite magnitudes. -/
def Opp (h x z : ℝ) : Prop := (1 + x ^ 2) * (1 + z ^ 2) = h ^ 2 * (x * z) * (1 - x * z)

/-- Step I: the ratio is `h` or `λ`. -/
def I1 (h x y : ℝ) : Prop := y = h * x ∨ y ^ 2 = h * (x * y) + x ^ 2
def I2 (h x y : ℝ) : Prop := h * (x * y) = y ^ 2 + 1
def I3 (h x y : ℝ) : Prop := y * (1 + (1 + h ^ 2) * x ^ 2) = h * x
def StepE (h x y : ℝ) : Prop := I1 h x y ∨ I2 h x y ∨ I3 h x y

/-- The three types P, Q, R of an opposite pair. -/
def Kind (h x z : ℝ) : Prop := x * z = 1 ∨ (1 + h ^ 2) * (x * z) = 1 ∨ Opp h x z

variable {h x y z w : ℝ}

theorem Opp.symm (o : Opp h x z) : Opp h z x := by unfold Opp at *; linear_combination o

theorem Kind.symm (o : Kind h x z) : Kind h z x := by
  rcases o with o | o | o
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr o.symm)

theorem Opp.lt (hx : 0 < x) (hz : 0 < z) (o : Opp h x z) : x * z < 1 := by
  unfold Opp at o
  by_contra h0
  push Not at h0
  have h1 : 0 < (1 + x ^ 2) * (1 + z ^ 2) := by positivity
  have h2 : 0 ≤ h ^ 2 * (x * z) := by positivity
  nlinarith

/-- After a step III comes a step III. -/
theorem after3 (hx : 0 < x) (hz : 0 < z) (o : Opp h x z)
    (s : y * (1 + (1 + h ^ 2) * x ^ 2) = h * x) (n : Step h y z) :
    z * (1 + (1 + h ^ 2) * y ^ 2) = h * y := by
  unfold Opp at o
  have hK : 0 < 1 + (1 + h ^ 2) * x ^ 2 := by positivity
  have e : (h * (y * z) - z ^ 2) * (1 + (1 + h ^ 2) * x ^ 2) = 1 + x ^ 2 := by
    linear_combination (h * z) * s - o
  have hx2 : 0 < x ^ 2 := by positivity
  rcases n with n | n | n
  · exfalso
    have : h * (y * z) - z ^ 2 ≤ 0 := by nlinarith
    nlinarith
  · exfalso
    have h1 : h * (y * z) - z ^ 2 = 1 := by linarith
    rw [h1] at e
    have h2 : h ^ 2 * x ^ 2 = 0 := by linear_combination e
    have h0 : h = 0 := by
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
      · exact absurd h3 hx2.ne'
    rw [h0] at h1
    nlinarith [sq_nonneg z]
  · exact n

/-- After a step I comes a step III. -/
theorem after1 (hh : 0 < h) (hx : 0 < x) (hz : 0 < z) (o : Opp h x z) (s : h * x ≤ y)
    (n : Step h y z) : z * (1 + (1 + h ^ 2) * y ^ 2) = h * y := by
  unfold Opp at o
  have h1 : h ^ 2 * (x * z) ≤ h * (y * z) := by
    have := mul_le_mul_of_nonneg_left s (mul_pos hh hz).le
    nlinarith
  have h2 : 0 < x ^ 2 * z ^ 2 := by positivity
  have h3 : 0 ≤ h ^ 2 * (x ^ 2 * z ^ 2) := by positivity
  have h5 : 0 < x ^ 2 := by positivity
  have h4 : z ^ 2 + 1 < h * (y * z) := by nlinarith
  rcases n with n | n | n
  · exfalso; nlinarith
  · exfalso; linarith
  · exact n

/-- **Two pairs of type R.** -/
theorem cycle (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (oxz : Opp h x z) (oyw : Opp h y w) (s1 : Step h x y) (s2 : Step h y z) (s3 : Step h z w)
    (s4 : Step h w x) :
    h = 3 ∧ x = y ∧ z = y ∧ w = y ∧ (y ^ 2 = 1 / 2 ∨ y ^ 2 = 1 / 5) := by
  have ozx := oxz.symm
  have owy := oyw.symm
  -- four steps III
  have three : y * (1 + (1 + h ^ 2) * x ^ 2) = h * x →
      h = 3 ∧ x = y ∧ z = y ∧ w = y ∧ (y ^ 2 = 1 / 2 ∨ y ^ 2 = 1 / 5) := by
    intro t1
    have t2 := after3 hx hz oxz t1 s2
    have t3 := after3 hy hw oyw t2 s3
    have t4 := after3 hz hx ozx t3 s4
    have p1 : (y * z - x * w) + (1 + h ^ 2) * (x * z) * (x * y - z * w) = 0 := by
      linear_combination z * t1 - x * t3
    have p2 : (z * w - x * y) + (1 + h ^ 2) * (y * w) * (y * z - x * w) = 0 := by
      linear_combination w * t2 - y * t4
    have p3 : (x * y - z * w) * (1 + (1 + h ^ 2) * (y * w) * ((1 + h ^ 2) * (x * z))) = 0 := by
      linear_combination (1 + h ^ 2) * (y * w) * p1 - p2
    have p4 : 0 < 1 + (1 + h ^ 2) * (y * w) * ((1 + h ^ 2) * (x * z)) := by positivity
    have p5 := (mul_eq_zero.1 p3).resolve_right p4.ne'
    have p6 : y * z - x * w = 0 := by rw [p5, mul_zero, add_zero] at p1; exact p1
    have p7 : (x * z) * ((y - w) * (y + w)) = 0 := by linear_combination (y * z) * p5 + (z * w) * p6
    have hyw : w = y := by
      have := (mul_eq_zero.1 ((mul_eq_zero.1 p7).resolve_left (by positivity))).resolve_right (by positivity)
      linarith
    subst hyw
    have hxz : z = x := by
      have : w * (z - x) = 0 := by linear_combination p6
      linarith [(mul_eq_zero.1 this).resolve_left hw.ne']
    subst hxz
    have hxy : z = w := by
      have : (z - w) * (z + w) = 0 := by linear_combination z * t2 - w * t1
      linarith [(mul_eq_zero.1 this).resolve_right (by positivity)]
    subst hxy
    have q1 : 1 + (1 + h ^ 2) * z ^ 2 = h := by
      have : z * (1 + (1 + h ^ 2) * z ^ 2 - h) = 0 := by linear_combination t1
      linarith [(mul_eq_zero.1 this).resolve_left hz.ne']
    unfold Opp at oxz
    have q2 : z ^ 2 * (h ^ 2 - h - 1) = 1 := by linear_combination -oxz + z ^ 2 * q1
    have q3 : h ^ 2 * (h - 3) = 0 := by linear_combination (h ^ 2 + 1) * q2 - (h ^ 2 - h - 1) * q1
    have h3 : h = 3 := by linarith [(mul_eq_zero.1 q3).resolve_left (by positivity)]
    subst h3
    exact ⟨rfl, rfl, rfl, rfl, Or.inr (by linarith)⟩
  -- one step III anywhere, or one step I anywhere, leads to four steps III
  have from4 : x * (1 + (1 + h ^ 2) * w ^ 2) = h * w → y * (1 + (1 + h ^ 2) * x ^ 2) = h * x :=
    fun t => after3 hw hy owy t s1
  have from3 : w * (1 + (1 + h ^ 2) * z ^ 2) = h * z → y * (1 + (1 + h ^ 2) * x ^ 2) = h * x :=
    fun t => from4 (after3 hz hx ozx t s4)
  have from2 : z * (1 + (1 + h ^ 2) * y ^ 2) = h * y → y * (1 + (1 + h ^ 2) * x ^ 2) = h * x :=
    fun t => from3 (after3 hy hw oyw t s3)
  rcases id s1 with t1 | t1 | t1
  · exact three (from2 (after1 hh hx hz oxz t1 s2))
  swap
  · exact three t1
  rcases id s2 with t2 | t2 | t2
  · exact three (from3 (after1 hh hy hw oyw t2 s3))
  swap
  · exact three (from2 t2)
  rcases id s3 with t3 | t3 | t3
  · exact three (from4 (after1 hh hz hx ozx t3 s4))
  swap
  · exact three (from3 t3)
  rcases id s4 with t4 | t4 | t4
  · exact three (after1 hh hw hy owy t4 s1)
  swap
  · exact three (from4 t4)
  -- four steps II
  have l1 := oxz.lt hx hz
  have l2 := oyw.lt hy hw
  have p1 : h * (y * w) * (x - z) = -(1 - y * w) * (y - w) := by linear_combination w * t1 - y * t3
  have p2 : h * (x * z) * (y - w) = (1 - x * z) * (x - z) := by linear_combination x * t2 - z * t4
  have m1 : h * (y * w) * (x - z) ^ 2 = -(1 - y * w) * ((x - z) * (y - w)) := by
    linear_combination (x - z) * p1
  have m2 : h * (x * z) * (y - w) ^ 2 = (1 - x * z) * ((x - z) * (y - w)) := by
    linear_combination (y - w) * p2
  have m3 : 0 ≤ (x - z) * (y - w) := by
    have : 0 ≤ (1 - x * z) * ((x - z) * (y - w)) := by rw [← m2]; positivity
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have m4 : h * (y * w) * (x - z) ^ 2 ≤ 0 := by rw [m1]; nlinarith
  have hxz : z = x := by
    have c : 0 < h * (y * w) := by positivity
    have : (x - z) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (x - z)]) (sq_nonneg _)
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  subst hxz
  have hyw : w = y := by
    rw [sub_self, mul_zero] at p2
    have := (mul_eq_zero.1 p2).resolve_left (by positivity)
    linarith
  subst hyw
  have hxy : z = w := by
    have : (z - w) * (z + w) = 0 := by linear_combination t1 - t2
    linarith [(mul_eq_zero.1 this).resolve_right (by positivity)]
  subst hxy
  unfold Opp at oxz
  have q1 : (2 * z ^ 2 - 1) * (z ^ 2 + 1) ^ 2 = 0 := by
    linear_combination z ^ 2 * oxz + (h * z ^ 2 + (z ^ 2 + 1)) * (1 - z ^ 2) * t1
  have q2 : z ^ 2 = 1 / 2 := by linarith [(mul_eq_zero.1 q1).resolve_right (by positivity)]
  have h3 : h = 3 := by
    have : h * z ^ 2 = z ^ 2 + 1 := by linear_combination t1
    rw [q2] at this; linarith
  exact ⟨h3, rfl, rfl, rfl, Or.inl q2⟩

theorem I1.le (hx : 0 < x) (hy : 0 < y) (s : I1 h x y) : h * x ≤ y := by
  rcases s with s | s
  · exact s.ge
  · by_contra h0
    push Not at h0
    have : 0 < x ^ 2 := by positivity
    nlinarith

theorem StepE.step (hx : 0 < x) (hy : 0 < y) (s : StepE h x y) : Step h x y := by
  rcases s with s | s | s
  · exact Or.inl (s.le hx hy)
  · exact Or.inr (Or.inl s)
  · exact Or.inr (Or.inr s)

/-- Every ratio is at most `λ`. -/
theorem StepE.ratio (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) (s : StepE h x y) :
    y ^ 2 ≤ h * (x * y) + x ^ 2 := by
  have : 0 < x ^ 2 := by positivity
  have : 0 < h * (x * y) := by positivity
  rcases s with (s | s) | s | s
  · rw [s]; nlinarith
  · exact s.le
  · unfold I2 at s; nlinarith
  · unfold I3 at s
    have : y ≤ h * x := by
      have : 0 ≤ y * ((1 + h ^ 2) * x ^ 2) := by positivity
      nlinarith
    nlinarith

/-- Steps II and III have ratio below `h`. -/
theorem below (hx : 0 < x) (hy : 0 < y) (s : I2 h x y ∨ I3 h x y) : y < h * x := by
  rcases s with s | s
  · unfold I2 at s
    by_contra h0
    push Not at h0
    nlinarith
  · unfold I3 at s
    have : 0 < y * ((1 + h ^ 2) * x ^ 2) := by positivity
    nlinarith

/-- A member of a pair of type P does not start a step III. -/
theorem no3 (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (p : x * z = 1) (s2 : StepE h y z) :
    ¬I3 h x y := by
  intro t
  unfold I3 at t
  have r := s2.ratio hh hy hz
  -- `z² (…)`: with `z = 1/x`
  have e : y * (z ^ 2 + (1 + h ^ 2)) = h * z := by
    linear_combination z ^ 2 * t - (y * (1 + h ^ 2) * (x * z + 1) - h * z) * p
  have hz2 : 0 < z ^ 2 := by positivity
  have k : (1 + h ^ 2) * y < h * z := by nlinarith
  -- `D y < h z` and `z² ≤ h y z + y²`
  have k1 : (1 + h ^ 2) * (y * z) < h * z ^ 2 := by nlinarith
  have k2 : h * z ^ 2 ≤ h ^ 2 * (y * z) + h * y ^ 2 := by nlinarith
  have k3 : y * z < h * y ^ 2 := by nlinarith
  have k4 : z < h * y := by
    by_contra h0
    push Not at h0
    nlinarith
  nlinarith [mul_pos hh hy, sq_nonneg h]

/-- P and Q do not mix. -/
theorem no_PQ (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (p : x * z = 1)
    (q : (1 + h ^ 2) * (y * w) = 1) (s2 : StepE h y z) (s4 : StepE h w x) : False := by
  have e : (1 + h ^ 2) * (y * w) = x * z := by rw [p, q]
  have r2 := s2.ratio hh hy hz
  have r4 := s4.ratio hh hw hx
  have pyw : 0 < y * w := by positivity
  -- a ratio at most `h` and a ratio at most `λ`
  have key : ∀ {a b c d : ℝ}, 0 < a → 0 < b → 0 < c → 0 < d → (1 + h ^ 2) * (a * c) = b * d →
      b ≤ h * a → d ^ 2 ≤ h * (c * d) + c ^ 2 → False := by
    intro a b c d ha hb hc hd e hab hcd
    have h1 : (1 + h ^ 2) * c ≤ h * d := by
      have : (1 + h ^ 2) * (a * c) ≤ h * a * d := by rw [e]; exact mul_le_mul_of_nonneg_right hab hd.le
      by_contra h0
      push Not at h0
      nlinarith
    have h2 : h * d ^ 2 ≤ h ^ 2 * (c * d) + h * c ^ 2 := by nlinarith
    have h3 : (1 + h ^ 2) * (c * d) ≤ h * d ^ 2 := by nlinarith
    have h4 : c * d ≤ h * c ^ 2 := by nlinarith
    have h5 : d ≤ h * c := by
      by_contra h0
      push Not at h0
      nlinarith
    nlinarith [mul_pos hh hc]
  rcases s2 with (s | s) | s
  · exact key hy hz hw hx (by linarith) s.le r4
  swap
  · exact key hy hz hw hx (by linarith) (below hy hz s).le r4
  rcases s4 with (s' | s') | s'
  · exact key hw hx hy hz (by linarith) s'.le r2
  swap
  · exact key hw hx hy hz (by linarith) (below hw hx s').le r2
  -- two ratios `λ`
  have h1 : (x * z) ^ 2 = (h * (y * z) + y ^ 2) * (h * (w * x) + w ^ 2) := by rw [← s, ← s']; ring
  have h2 : 0 < h * (y ^ 2 * (w * x)) + h * (w ^ 2 * (y * z)) := by positivity
  have h3 : (x * z) ^ 2 = h ^ 2 * (y * w) * (x * z) + (h * (y ^ 2 * (w * x)) + h * (w ^ 2 * (y * z))) + (y * w) ^ 2 := by
    rw [h1]; ring
  -- `D² = h² D + 1 + …` in units of `yw`; the remainder is `h z/y·… `; use the ratios once more
  have hz1 : h * y < z := by
    by_contra h0
    push Not at h0
    have : 0 < y ^ 2 := by positivity
    nlinarith
  have hx1 : h * w < x := by
    by_contra h0
    push Not at h0
    have : 0 < w ^ 2 := by positivity
    nlinarith
  have h4 : h ^ 2 * (y * w) ^ 2 < h * (y ^ 2 * (w * x)) := by
    have := mul_lt_mul_of_pos_left hx1 (show 0 < h * (y ^ 2 * w) by positivity)
    nlinarith
  have h5 : 0 < h * (w ^ 2 * (y * z)) := by positivity
  rw [← e] at h3
  nlinarith

/-- P and R do not mix. -/
theorem no_PR (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (p : x * z = 1)
    (o : Opp h y w) (s1 : StepE h x y) (s2 : StepE h y z) (s3 : StepE h z w) (s4 : StepE h w x) : False := by
  have n1 := no3 hh hx hy hz p s2
  have n3 := no3 hh hz hw hx (by linarith) s4
  have lt := o.lt hy hw
  have t2 : I2 h y z := by
    rcases id s2 with s | s | s
    · exact absurd (after1 hh hy hw o (s.le hy hz) (s3.step hz hw)) n3
    · exact s
    · exact absurd (after3 hy hw o s (s3.step hz hw)) n3
  have t4 : I2 h w x := by
    rcases id s4 with s | s | s
    · exact absurd (after1 hh hw hy o.symm (s.le hw hx) (s1.step hx hy)) n1
    · exact s
    · exact absurd (after3 hw hy o.symm s (s1.step hx hy)) n1
  -- the core, for the pair starting the other way round as well
  have core : ∀ {x y z w : ℝ}, 0 < x → 0 < y → 0 < z → 0 < w → x * z = 1 → Opp h y w → I2 h y z → I2 h w x →
      I2 h x y → StepE h z w → ¬I3 h z w → False := by
    intro x y z w hx hy hz hw p o t2 t4 t1 s3 n3
    unfold I2 at t1 t2 t4
    have e1 : h * y = x + z := by
      have : z * (h * y - (x + z)) = 0 := by linear_combination t2 - p
      linarith [(mul_eq_zero.1 this).resolve_left hz.ne']
    have e2 : h * w = x + z := by
      have : x * (h * w - (x + z)) = 0 := by linear_combination t4 - p
      linarith [(mul_eq_zero.1 this).resolve_left hx.ne']
    have hwy : w = y := by
      have : h * (w - y) = 0 := by linear_combination e2 - e1
      linarith [(mul_eq_zero.1 this).resolve_left hh.ne']
    subst hwy
    have hxy : x = w := by
      have : (x - w) * (x + w) = 0 := by linear_combination t1 - t4
      linarith [(mul_eq_zero.1 this).resolve_right (by positivity)]
    subst hxy
    unfold Opp at o
    have q1 : (2 * x ^ 2 - 1) * (x ^ 2 + 1) ^ 2 = 0 := by
      linear_combination x ^ 2 * o + (h * x ^ 2 + (x ^ 2 + 1)) * (1 - x ^ 2) * t1
    have q2 : x ^ 2 = 1 / 2 := by linarith [(mul_eq_zero.1 q1).resolve_right (by positivity)]
    have h3 : h = 3 := by
      have : h * x ^ 2 = x ^ 2 + 1 := by linear_combination t1
      rw [q2] at this; linarith
    subst h3
    have hz2 : z = 2 * x := by linarith
    subst hz2
    rcases s3 with s | s | s
    · have := s.le hz hw; linarith
    · unfold I2 at s; nlinarith
    · exact n3 s
  by_cases t1 : I2 h x y
  · exact core hx hy hz hw p o t2 t4 t1 s3 n3
  by_cases t3 : I2 h z w
  · exact core hz hw hx hy (by linarith) o.symm t4 t2 t3 s1 n1
  have i1 := ((s1.resolve_right (by tauto))).le hx hy
  have i3 := ((s3.resolve_right (by tauto))).le hz hw
  have k1 : h ^ 2 ≤ y * w := by
    have := mul_le_mul i1 i3 (by positivity) hy.le
    calc h ^ 2 = h * x * (h * z) := by linear_combination -h ^ 2 * p
      _ ≤ _ := this
  unfold Opp at o
  have k2 : 0 < y * w := by positivity
  have k3 : 1 < (1 + y ^ 2) * (1 + w ^ 2) := by
    have : 0 < y ^ 2 := by positivity
    have : 0 < w ^ 2 := by positivity
    nlinarith
  have k4 : h ^ 2 * (y * w) * (1 - y * w) ≤ 1 := by
    have a1 : h ^ 2 ≤ 1 := by linarith
    have a2 : h ^ 2 * (y * w) ≤ 1 := by nlinarith [sq_nonneg h]
    have : 0 ≤ h ^ 2 * (y * w) := by positivity
    nlinarith
  linarith

/-- Two opposite steps II. -/
theorem opp2 (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (hh : 0 < h) (p : x * z = 1)
    (p' : y * w = 1) (t1 : I2 h x y) (t3 : I2 h z w) (s2 : I1 h y z ∨ I2 h y z) :
    h = 2 ∧ x = 1 ∧ y = 1 ∧ z = 1 ∧ w = 1 := by
  unfold I2 at t1 t3
  have e1 : h * x = y + w := by
    have : y * (h * x - (y + w)) = 0 := by linear_combination t1 - p'
    linarith [(mul_eq_zero.1 this).resolve_left hy.ne']
  have e3 : h * z = y + w := by
    have : w * (h * z - (y + w)) = 0 := by linear_combination t3 - p'
    linarith [(mul_eq_zero.1 this).resolve_left hw.ne']
  have hxz : z = x := by
    have : h * (z - x) = 0 := by linear_combination e3 - e1
    linarith [(mul_eq_zero.1 this).resolve_left hh.ne']
  subst hxz
  have x1 : z = 1 := by nlinarith
  subst x1
  rcases s2 with s | s
  · have := s.le hy hz
    nlinarith
  · unfold I2 at s
    have : (y - 1) * (y + 1) = 0 := by linear_combination s - t1
    have y1 : y = 1 := by linarith [(mul_eq_zero.1 this).resolve_right (by positivity)]
    subst y1
    exact ⟨by linarith, rfl, rfl, rfl, by linarith⟩

/-- Two adjacent steps II, and a step I after them. -/
theorem adj2 (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (p : x * z = 1)
    (p' : y * w = 1) (t3 : I2 h z w) (t4 : I2 h w x) (s1 : I1 h x y) : False := by
  unfold I2 at t3 t4
  have e3 : h = x * (y + w) := by
    have : w * (h - x * (y + w)) = 0 := by linear_combination x * t3 - h * w * p - x * p'
    linarith [(mul_eq_zero.1 this).resolve_left hw.ne']
  have e4 : h = y * (x + z) := by
    have : x * (h - y * (x + z)) = 0 := by linear_combination y * t4 - h * x * p' - y * p
    linarith [(mul_eq_zero.1 this).resolve_left hx.ne']
  have hxy : x = y := by
    have h1 : x * w = y * z := by linarith
    have : (x - y) * (x + y) = 0 := by linear_combination x * y * h1 - x ^ 2 * p' + y ^ 2 * p
    linarith [(mul_eq_zero.1 this).resolve_right (by positivity)]
  subst hxy
  have := s1.le hx hy
  have : 0 < x ^ 2 := by positivity
  have : h = x ^ 2 + 1 := by linear_combination e3 + p'
  nlinarith

/-- Two steps I with product of ratios one. -/
theorem two1 (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (p : x * z = 1)
    (p' : y * w = 1) (s1 : I1 h x y) (s3 : I1 h z w) :
    h = 1 ∧ y = x ∧ w = z ∨ h ^ 2 = 1 / 2 ∧ (y = h * x ∨ w = h * z) := by
  have l1 := s1.le hx hy
  have l3 := s3.le hz hw
  rcases s1 with s1 | s1 <;> rcases s3 with s3 | s3
  · left
    have : (h - 1) * (h + 1) = 0 := by linear_combination -h ^ 2 * p + p' - w * s1 - h * x * s3
    have h1 : h = 1 := by linarith [(mul_eq_zero.1 this).resolve_right (by positivity)]
    subst h1
    exact ⟨rfl, by linarith, by linarith⟩
  · right
    refine ⟨?_, Or.inl s1⟩
    have e : h * w = z := by
      have : x * (h * w - z) = 0 := by linear_combination p' - w * s1 - p
      linarith [(mul_eq_zero.1 this).resolve_left hx.ne']
    have : w ^ 2 * (2 * h ^ 2 - 1) = 0 := by rw [← e] at s3; linear_combination -s3
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  · right
    refine ⟨?_, Or.inr s3⟩
    have e : h * y = x := by
      have : z * (h * y - x) = 0 := by linear_combination p' - y * s3 - p
      linarith [(mul_eq_zero.1 this).resolve_left hz.ne']
    have : y ^ 2 * (2 * h ^ 2 - 1) = 0 := by rw [← e] at s1; linear_combination -s1
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  · exfalso
    have h1 : (y * w) ^ 2 = (h * (x * y) + x ^ 2) * (h * (z * w) + z ^ 2) := by rw [← s1, ← s3]; ring
    have h2 : 0 < h ^ 2 + h * (x * y * z ^ 2) + h * (x ^ 2 * (z * w)) := by positivity
    have h3 : (h * (x * y) + x ^ 2) * (h * (z * w) + z ^ 2) =
        h ^ 2 * ((x * z) * (y * w)) + h * (x * y * z ^ 2) + h * (x ^ 2 * (z * w)) + (x * z) ^ 2 := by ring
    rw [h1.symm.trans (by rw [p'])] at h3
    rw [p, p'] at h3
    linarith

/-- Exactly one step II. -/
theorem one2 (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (p : x * z = 1)
    (p' : y * w = 1) (s1 : I1 h x y) (s2 : I1 h y z) (t3 : I2 h z w) (s4 : I1 h w x) : False := by
  unfold I2 at t3
  have e3 : h = x * (y + w) := by
    have : w * (h - x * (y + w)) = 0 := by linear_combination x * t3 - h * w * p - x * p'
    linarith [(mul_eq_zero.1 this).resolve_left hw.ne']
  have l1 := s1.le hx hy
  rcases two1 hh hy hz hw hx p' (by linarith) s2 s4 with ⟨rfl, e, e'⟩ | ⟨h2, -⟩
  · subst e e'
    have : 0 < x ^ 2 := by positivity
    have : 0 < x * z := by positivity
    nlinarith
  · rcases s1 with s1 | s1
    · have : h * h = y ^ 2 + 1 := by linear_combination h * e3 - (y + w) * s1 + p'
      nlinarith [sq_nonneg y]
    · -- `y = λ x`, so `h y = x (y² + 1)`
      have e4 : h * y = x * (y ^ 2 + 1) := by linear_combination y * e3 + x * p'
      have e5 : y * (h * y) = x * y ^ 3 + x * y := by linear_combination y * e4
      have e6 : h * y ^ 2 = h ^ 2 * (x * y) + h * x ^ 2 := by linear_combination h * s1
      have e7 : x * y * (1 / 2) + h * x ^ 2 = x * y ^ 3 + x * y := by rw [← h2]; linear_combination e5 - e6
      have e8 : h * x = y ^ 3 + y / 2 := by
        have : x * (h * x - (y ^ 3 + y / 2)) = 0 := by linear_combination e7
        linarith [(mul_eq_zero.1 this).resolve_left hx.ne']
      have e9 : y * (1 / 2) = h * x * (y ^ 2 + 1) := by rw [← h2]; linear_combination h * e4
      rw [e8] at e9
      have : 0 < y ^ 3 := by positivity
      have : 0 < y ^ 5 := by positivity
      nlinarith

/-- Four steps I. -/
theorem all1 (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (p : x * z = 1)
    (p' : y * w = 1) (s1 : I1 h x y) (s2 : I1 h y z) (s3 : I1 h z w) (s4 : I1 h w x) :
    h = 1 ∧ x = 1 ∧ y = 1 ∧ z = 1 ∧ w = 1 ∨ h ^ 2 = 1 / 2 ∧
      (x ^ 2 = 2 ∧ y = 1 ∧ z ^ 2 = 1 / 2 ∧ w = 1 ∨ y ^ 2 = 2 ∧ z = 1 ∧ w ^ 2 = 1 / 2 ∧ x = 1 ∨
        z ^ 2 = 2 ∧ w = 1 ∧ x ^ 2 = 1 / 2 ∧ y = 1 ∨ w ^ 2 = 2 ∧ x = 1 ∧ y ^ 2 = 1 / 2 ∧ z = 1) := by
  -- two consecutive ratios `h`
  have two : ∀ {a b c d : ℝ}, 0 < a → 0 < b → 0 < c → 0 < d → a * c = 1 → b * d = 1 → h ^ 2 = 1 / 2 →
      b = h * a → c = h * b → a ^ 2 = 2 ∧ b = 1 ∧ c ^ 2 = 1 / 2 ∧ d = 1 := by
    intro a b c d ha hb hc hd q q' h2 e1 e2
    have a2 : a ^ 2 = 2 := by
      subst e1 e2
      have : h ^ 2 * a ^ 2 = 1 := by linear_combination q
      rw [h2] at this; linarith
    have b2 : b ^ 2 = 1 := by rw [e1, mul_pow, h2, a2]; norm_num
    have b1 : b = 1 := by
      have : (b - 1) * (b + 1) = 0 := by linear_combination b2
      linarith [(mul_eq_zero.1 this).resolve_right (by positivity)]
    exact ⟨a2, b1, by rw [e2, mul_pow, h2, b2]; norm_num, by rw [b1] at q'; linarith⟩
  have q : z * x = 1 := by linarith
  have q' : w * y = 1 := by linarith
  rcases two1 hh hx hy hz hw p p' s1 s3 with ⟨h1, e1, e3⟩ | ⟨h2, e⟩
  · left
    rcases two1 hh hy hz hw hx p' q s2 s4 with ⟨-, e2, e4⟩ | ⟨h2, -⟩
    · have : x = 1 := by
        have : z = x := by linarith
        rw [this] at p; nlinarith
      exact ⟨h1, this, by linarith, by linarith, by linarith⟩
    · rw [h1] at h2; norm_num at h2
  · right
    refine ⟨h2, ?_⟩
    rcases two1 hh hy hz hw hx p' q s2 s4 with ⟨h1, -⟩ | ⟨-, e'⟩
    · rw [h1] at h2; norm_num at h2
    rcases e with e | e <;> rcases e' with e' | e'
    · exact Or.inl (two hx hy hz hw p p' h2 e e')
    · exact Or.inr (Or.inr (Or.inr (two hw hx hy hz q' p h2 e' e)))
    · exact Or.inr (Or.inl (two hy hz hw hx p' q h2 e' e))
    · exact Or.inr (Or.inr (Or.inl (two hz hw hx hy q q' h2 e e')))

/-- **Two pairs of type P.** -/
theorem two_P (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (p : x * z = 1)
    (p' : y * w = 1) (s1 : StepE h x y) (s2 : StepE h y z) (s3 : StepE h z w) (s4 : StepE h w x) :
    (h = 2 ∨ h = 1) ∧ x = 1 ∧ y = 1 ∧ z = 1 ∧ w = 1 ∨ h ^ 2 = 1 / 2 ∧
      (x ^ 2 = 2 ∧ y = 1 ∧ z ^ 2 = 1 / 2 ∧ w = 1 ∨ y ^ 2 = 2 ∧ z = 1 ∧ w ^ 2 = 1 / 2 ∧ x = 1 ∨
        z ^ 2 = 2 ∧ w = 1 ∧ x ^ 2 = 1 / 2 ∧ y = 1 ∨ w ^ 2 = 2 ∧ x = 1 ∧ y ^ 2 = 1 / 2 ∧ z = 1) := by
  have q : z * x = 1 := by linarith
  have q' : w * y = 1 := by linarith
  have r1 : I1 h x y ∨ I2 h x y := by have := no3 hh hx hy hz p s2; unfold StepE at s1; tauto
  have r2 : I1 h y z ∨ I2 h y z := by have := no3 hh hy hz hw p' s3; unfold StepE at s2; tauto
  have r3 : I1 h z w ∨ I2 h z w := by have := no3 hh hz hw hx q s4; unfold StepE at s3; tauto
  have r4 : I1 h w x ∨ I2 h w x := by have := no3 hh hw hx hy q' s1; unfold StepE at s4; tauto
  by_cases a : I2 h x y ∧ I2 h z w
  · obtain ⟨h2, e⟩ := opp2 hx hy hz hw hh p p' a.1 a.2 r2
    exact Or.inl ⟨Or.inl h2, e⟩
  by_cases b : I2 h y z ∧ I2 h w x
  · obtain ⟨h2, e1, e2, e3, e4⟩ := opp2 hy hz hw hx hh p' q b.1 b.2 r3
    exact Or.inl ⟨Or.inl h2, e4, e1, e2, e3⟩
  rcases r1 with r1 | r1 <;> rcases r3 with r3 | r3 <;> rcases r2 with r2 | r2 <;> rcases r4 with r4 | r4
  · rcases all1 hh hx hy hz hw p p' r1 r2 r3 r4 with ⟨h1, e⟩ | e
    · exact Or.inl ⟨Or.inr h1, e⟩
    · exact Or.inr e
  · exact (one2 hh hy hz hw hx p' q r2 r3 r4 r1).elim
  · exact (one2 hh hw hx hy hz q' p r4 r1 r2 r3).elim
  · exact (b ⟨r2, r4⟩).elim
  · exact (one2 hh hx hy hz hw p p' r1 r2 r3 r4).elim
  · exact (adj2 hx hy hz hw p p' r3 r4 r1).elim
  · exact (adj2 hw hx hy hz q' p r2 r3 r4).elim
  · exact (b ⟨r2, r4⟩).elim
  · exact (one2 hh hz hw hx hy q q' r3 r4 r1 r2).elim
  · exact (adj2 hy hz hw hx p' q r4 r1 r2).elim
  · exact (adj2 hz hw hx hy q q' r1 r2 r3).elim
  · exact (b ⟨r2, r4⟩).elim
  all_goals exact (a ⟨r1, r3⟩).elim

end SharedRaySix
