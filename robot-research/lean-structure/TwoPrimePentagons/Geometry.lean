import TwoPrimePentagons.Labels
import PrimeClearing.Row

/-!
# The position in a pentagon of rational vectors (math-model 110f, section 1, with 110e section 2)
-/

open PrimeClearing PrimeRetraction

namespace TwoPrimePentagons

/-- The cross product. -/
def cr (x y : Q3) : Q3 := ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- The squared cosine, with the squared lengths given. -/
noncomputable def co (y z : Q3) : ℚ := dq y z ^ 2 / (dq y y * dq z z)

theorem dcomm (x y : Q3) : dq x y = dq y x := by unfold dq; ring

theorem dq_zero {y : Q3} (k : dq y y = 0) (i : Fin 3) : y i = 0 := by
  unfold dq at k
  have a0 := mul_self_nonneg (y 0); have a1 := mul_self_nonneg (y 1); have a2 := mul_self_nonneg (y 2)
  have h : y i * y i = 0 := by
    fin_cases i
    · change y 0 * y 0 = 0; linarith
    · change y 1 * y 1 = 0; linarith
    · change y 2 * y 2 = 0; linarith
  exact mul_self_eq_zero.1 h

theorem dq_nonneg (y : Q3) : 0 ≤ dq y y := by unfold dq; nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2)]

theorem cr_sq (y z : Q3) : dq (cr y z) (cr y z) = dq y y * dq z z - dq y z ^ 2 := by simp [cr, dq]; ring

/-- Different lines: no multiple. -/
def Apart (y z : Q3) : Prop := ∀ c : ℚ, y ≠ c • z

theorem cr_ne {y z : Q3} (hz : dq z z ≠ 0) (h : Apart y z) : dq (cr y z) (cr y z) ≠ 0 := fun e => h (dq y z / dq z z) (by
  have g := cr_sq y z
  rw [e] at g
  have v : dq (fun i => y i - dq y z / dq z z * z i) (fun i => y i - dq y z / dq z z * z i) = 0 := by
    have : dq (fun i => y i - dq y z / dq z z * z i) (fun i => y i - dq y z / dq z z * z i) = dq y y - 2 * (dq y z / dq z z) * dq y z + (dq y z / dq z z) ^ 2 * dq z z := by unfold dq; ring
    rw [this]; field_simp; linarith
  ext i; have : y i - dq y z / dq z z * z i = 0 := dq_zero v i
  rw [Pi.smul_apply, smul_eq_mul]; linarith)

/-- **The square class**: the two neighbours of a vector of squared length `d`. -/
theorem square_class {x y z : Q3} {d : ℤ} (d0 : 0 < d) (xx : dq x x = d) (yy : dq y y ≠ 0) (zz : dq z z ≠ 0) (xy : dq x y = 0) (xz : dq x z = 0) : ∃ s : ℚ, co y z * (1 - co y z) = d * s ^ 2 := by
  have dQ : (d : ℚ) ≠ 0 := by exact_mod_cast d0.ne'
  -- the cross product is a multiple of `x`
  have g : dq x (cr y z) ^ 2 = d * dq (cr y z) (cr y z) := by
    have : dq x (cr y z) ^ 2 = dq x x * (dq y y * dq z z - dq y z ^ 2) - dq x y * (dq x y * dq z z - dq y z * dq x z) + dq x z * (dq x y * dq y z - dq y y * dq x z) := by simp [cr, dq]; ring
    rw [this, xy, xz, xx, cr_sq]; ring
  refine ⟨dq y z * dq x (cr y z) / (d * (dq y y * dq z z)), ?_⟩
  rw [cr_sq] at g
  unfold co
  field_simp
  linear_combination (-dq y z ^ 2) * g

/-- Two vectors at a right angle to two vectors on different lines are parallel: here, a fourth right angle would make two rays equal. -/
theorem no_four {a b u v : Q3} (aa : dq a a ≠ 0) (uv : dq (cr u v) (cr u v) ≠ 0) (au : dq a u = 0) (av : dq a v = 0) (bu : dq b u = 0) (bv : dq b v = 0) : ∃ c : ℚ, b = c • a := by
  refine ⟨dq b a / dq a a, ?_⟩
  have key : dq (cr b a) (cr b a) * dq (cr u v) (cr u v) = 0 := by
    have : dq (cr b a) (cr u v) = dq b u * dq a v - dq b v * dq a u := by simp [cr, dq]; ring
    -- both cross products; all of `b × a` is at a right angle to `u × v`, and `b`, `a` are multiples of `u × v`
    have t : dq (cr b a) (cr b a) * dq (cr u v) (cr u v) = dq (cr b a) (cr u v) ^ 2 + dq (cr (cr b a) (cr u v)) (cr (cr b a) (cr u v)) := by rw [cr_sq (cr b a) (cr u v)]; ring
    have w : dq (cr (cr b a) (cr u v)) (cr (cr b a) (cr u v)) = 0 := by
      have w : ∀ i, cr (cr b a) (cr u v) i = dq b (cr u v) * a i - dq a (cr u v) * b i := fun i => by fin_cases i <;> simp [cr, dq] <;> ring
      have ba : ∀ i, dq b (cr u v) * a i - dq a (cr u v) * b i = 0 := fun i => by
        have : (dq b (cr u v) * a i - dq a (cr u v) * b i) = -((dq b u * (cr v a) i + dq b v * (cr a u) i) + (- dq a u * (cr v b) i - dq a v * (cr b u) i)) := by fin_cases i <;> simp [cr, dq] <;> ring
        rw [this, au, av, bu, bv]; ring
      unfold dq; rw [w, w, w, ba, ba, ba]; ring
    rw [t, this, w, au, av]; ring
  have z := (mul_eq_zero.1 key).resolve_right uv
  by_contra n
  exact cr_ne (y := b) aa (fun c e => by
    have : dq b a / dq a a = c := by
      rw [e]; have : dq (c • a) a = c * dq a a := by unfold dq; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this]; field_simp
    exact n (by rw [this]; exact e)) z

/-- **The recurrence** of a pentagon `x, z, v, u, y`. -/
theorem recurrence {y z u v : Q3} (hy : dq y y ≠ 0) (hz : dq z z ≠ 0) (hu : dq u u ≠ 0) (hv : dq v v ≠ 0) (yu : dq y u = 0) (zv : dq z v = 0) (uv : dq u v = 0) :
    co y z = (1 - co v y) * (1 - co z u) := by
  have vu : dq v u = 0 := by rw [dcomm]; exact uv
  have uy : dq u y = 0 := by rw [dcomm]; exact yu
  have vz : dq v z = 0 := by rw [dcomm]; exact zv
  have y1 : dq y (cr u v) ^ 2 = dq u u * (dq v v * dq y y - dq v y ^ 2) := by
    have : dq y (cr u v) ^ 2 = dq y y * (dq u u * dq v v - dq u v ^ 2) - dq y u * (dq y u * dq v v - dq u v * dq y v) + dq y v * (dq y u * dq u v - dq u u * dq y v) := by simp [cr, dq]; ring
    rw [this, yu, uv, dcomm v y]; ring
  have z1 : dq z (cr u v) ^ 2 = dq v v * (dq u u * dq z z - dq z u ^ 2) := by
    have : dq z (cr u v) ^ 2 = dq z z * (dq u u * dq v v - dq u v ^ 2) - dq z u * (dq z u * dq v v - dq u v * dq z v) + dq z v * (dq z u * dq u v - dq u u * dq z v) := by simp [cr, dq]; ring
    rw [this, zv, uv]; ring
  have yz : dq y z * (dq u u * dq v v) = dq y (cr u v) * dq z (cr u v) := by
    have : dq y (cr u v) * dq z (cr u v) = dq u u * (dq v v * dq y z - dq v z * dq y v) - dq u v * (dq v u * dq y z - dq v z * dq y u) + dq u z * (dq v u * dq y v - dq v v * dq y u) := by simp [cr, dq]; ring
    rw [this, vz, uv, yu, vu]; ring
  have sq : dq y z ^ 2 * (dq u u * dq v v) ^ 2 = dq u u * (dq v v * dq y y - dq v y ^ 2) * (dq v v * (dq u u * dq z z - dq z u ^ 2)) := by rw [← mul_pow, yz, mul_pow, y1, z1]
  unfold co
  field_simp
  have uuvv : dq u u * dq v v ≠ 0 := mul_ne_zero hu hv
  refine mul_left_cancel₀ uuvv ?_
  linear_combination sq

/-- Two singular vectors at a right angle reduce to one line: every vector at a right angle to one has a dot product with the other that is divisible by `q`. -/
theorem sing_dot {q : ℕ} (hq : q.Prime) {x y z : Q3} {d e : ℤ} (hx : AtV q x) (hy : AtV q y) (hz : AtV q z) (xx : dq x x = d) (yy : dq y y = e) (qd : (q : ℤ) ∣ d) (qd2 : ¬(q : ℤ) ^ 2 ∣ d) (qe : (q : ℤ) ∣ e)
    (xy : dq x y = 0) (xz : dq x z = 0) : ∃ b : ℚ, At q b ∧ dq y z = q * b := by
  have hp := Nat.prime_iff_prime_int.1 hq
  have qQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  obtain ⟨N, hN, w, hw, -⟩ := integral_model hq ![x, y, z]
  have l0 : ∀ {a : Q3}, AtV q a → lev q a = 0 := fun h => (lev_zero hq).2 h
  have w0 : ∀ k, (w 0 k : ℚ) = N * x k := fun k => by rw [hw]; change (N : ℚ) * ((q : ℚ) ^ lev q x * x k) = _; rw [l0 hx]; ring
  have w1 : ∀ k, (w 1 k : ℚ) = N * y k := fun k => by rw [hw]; change (N : ℚ) * ((q : ℚ) ^ lev q y * y k) = _; rw [l0 hy]; ring
  have w2 : ∀ k, (w 2 k : ℚ) = N * z k := fun k => by rw [hw]; change (N : ℚ) * ((q : ℚ) ^ lev q z * z k) = _; rw [l0 hz]; ring
  have dd : ∀ {i j : Fin 3} {a b : Q3}, (∀ k, (w i k : ℚ) = N * a k) → (∀ k, (w j k : ℚ) = N * b k) → ((dot (w i) (w j) : ℤ) : ℚ) = N * N * dq a b := fun ha hb => by
    unfold dot dq; push_cast; rw [ha, ha, ha, hb, hb, hb]; ring
  have e00 : dot (w 0) (w 0) = N * N * d := by have := dd w0 w0; rw [xx] at this; exact_mod_cast this
  have e11 : dot (w 1) (w 1) = N * N * e := by have := dd w1 w1; rw [yy] at this; exact_mod_cast this
  have e01 : dot (w 0) (w 1) = 0 := by have := dd w0 w1; rw [xy, mul_zero] at this; exact_mod_cast this
  have e02 : dot (w 0) (w 2) = 0 := by have := dd w0 w2; rw [xz, mul_zero] at this; exact_mod_cast this
  have cN : ∀ {m : ℤ}, (q : ℤ) ^ 2 ∣ N * m → (q : ℤ) ^ 2 ∣ m := fun h => (((hp.coprime_iff_not_dvd.2 hN).pow_left)).dvd_of_dvd_mul_left h
  have nv : ¬Dvd q (w 0) := fun h => qd2 (by
    obtain ⟨a, ha⟩ := h 0; obtain ⟨b, hb⟩ := h 1; obtain ⟨c, hc⟩ := h 2
    refine cN (cN ?_)
    rw [← mul_assoc, ← e00]; unfold dot; rw [ha, hb, hc]; exact ⟨a * a + b * b + c * c, by ring⟩)
  obtain ⟨l, hl⟩ := same_line hp nv (by rw [e00]; exact qd.mul_left _) (by rw [e11]; exact qe.mul_left _) (by rw [e01]; exact dvd_zero _)
  choose u hu using hl
  have k : dot (w 1) (w 2) = q * dot u (w 2) := by
    have e : ∀ i, w 1 i = l * w 0 i + q * u i := fun i => by linarith [hu i]
    have : dot (w 1) (w 2) = l * dot (w 0) (w 2) + q * dot u (w 2) := by unfold dot; rw [e, e, e]; ring
    rw [this, e02]; ring
  refine ⟨dq y z / q, ?_, by field_simp⟩
  have h := dd w1 w2
  rw [k] at h; push_cast at h
  refine at_cancel hq hN (at_cancel hq hN ?_)
  have : (N : ℚ) * (N * (dq y z / q)) = (dot u (w 2) : ℤ) := by field_simp; linarith
  rw [this]; exact at_int hq _

/-- **Denominators**: with `x` nonsplit or singular at `q`, the squared cosine of two neighbours of `x` is integral at `q`. -/
theorem cos_at {q : ℕ} (hq : q.Prime) {x y z : Q3} {d e g : ℤ} (xx : dq x x = d) (yy : dq y y = e) (zz : dq z z = g) (c : Nonsplit q d ∨ (q : ℤ) ∣ d ∧ ¬(q : ℤ) ^ 2 ∣ d) (e2 : ¬(q : ℤ) ^ 2 ∣ e) (g2 : ¬(q : ℤ) ^ 2 ∣ g)
    (xy : dq x y = 0) (xz : dq x z = 0) : At q (co y z) := by
  have hp := Nat.prime_iff_prime_int.1 hq
  have qQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have z0 : At q 0 := by simpa using at_int hq 0
  obtain ⟨R, t, hx⟩ := clear_vector hq x (by rw [xx]; exact at_int hq d)
  have D := dq_turn t.orth
  have pas : ∀ {y : Q3} {e : ℤ}, dq y y = e → dq x y = 0 → AtV q (R.mulVec y) := fun {y e} yy xy => by
    rcases c with c | c
    · exact nonsplit_row hq hx (by rw [D, xx]) c (by rw [D, yy]; exact at_int hq _) (by rw [D, xy]; exact z0)
    · exact singular_row hq hx (by rw [D, xx]) c.1 c.2 (by rw [D, yy]; exact at_int hq _) (by rw [D, xy])
  have hy := pas yy xy; have hz := pas zz xz
  have yz : At q (dq y z) := by rw [← D]; exact at_dq hq hy hz
  have e0 : e ≠ 0 := fun h => e2 (h ▸ dvd_zero _); have g0 : g ≠ 0 := fun h => g2 (h ▸ dvd_zero _)
  have eQ : (e : ℚ) ≠ 0 := by exact_mod_cast e0
  have gQ : (g : ℚ) ≠ 0 := by exact_mod_cast g0
  have unit : ∀ {m : ℤ} {a : ℚ}, ¬(q : ℤ) ∣ m → At q a → At q (a / m) := fun {m a} hm ha => by
    have m0 : (m : ℚ) ≠ 0 := by exact_mod_cast fun h : m = 0 => hm (h ▸ dvd_zero _)
    exact at_cancel hq hm (by rwa [mul_div_cancel₀ _ m0])
  unfold co; rw [yy, zz]
  by_cases qe : (q : ℤ) ∣ e
  swap
  · by_cases qg : (q : ℤ) ∣ g
    swap
    · rw [← div_div]; exact unit qg (unit qe (at_pow hq yz 2))
    -- `z` singular: exchange
    rcases c with c | c
    · exact (no_nonsplit_singular hq hx hz (by rw [D, xx]) (by rw [D, zz]) c qg g2 (by rw [D, xz])).elim
    · obtain ⟨g', hg'⟩ := qg
      have gu : ¬(q : ℤ) ∣ g' := fun ⟨j, hj⟩ => g2 ⟨j, by rw [hg', hj]; ring⟩
      obtain ⟨b, hb, eb⟩ := sing_dot hq hx hz hy (by rw [D, xx]) (by rw [D, zz]) c.1 c.2 (by rw [hg']; exact dvd_mul_right _ _) (by rw [D, xz]) (by rw [D, xy])
      rw [D, dcomm] at eb
      have g'Q : (g' : ℚ) ≠ 0 := by rintro h; exact gu (by rw [show g' = 0 by exact_mod_cast h]; exact dvd_zero _)
      have : dq y z ^ 2 / ((e : ℚ) * g) = q * b ^ 2 / e / g' := by rw [eb, hg']; push_cast; field_simp
      rw [this]; exact unit gu (unit qe (at_mul hq (at_nat hq q) (at_pow hq hb 2)))
  · rcases c with c | c
    · exact (no_nonsplit_singular hq hx hy (by rw [D, xx]) (by rw [D, yy]) c qe e2 (by rw [D, xy])).elim
    obtain ⟨b, hb, eb⟩ := sing_dot hq hx hy hz (by rw [D, xx]) (by rw [D, yy]) c.1 c.2 qe (by rw [D, xy]) (by rw [D, xz])
    rw [D] at eb
    obtain ⟨e', he'⟩ := qe
    have eu : ¬(q : ℤ) ∣ e' := fun ⟨j, hj⟩ => e2 ⟨j, by rw [he', hj]; ring⟩
    have e'Q : (e' : ℚ) ≠ 0 := by rintro h; exact eu (by rw [show e' = 0 by exact_mod_cast h]; exact dvd_zero _)
    by_cases qg : (q : ℤ) ∣ g
    · obtain ⟨g', hg'⟩ := qg
      have gu : ¬(q : ℤ) ∣ g' := fun ⟨j, hj⟩ => g2 ⟨j, by rw [hg', hj]; ring⟩
      have g'Q : (g' : ℚ) ≠ 0 := by rintro h; exact gu (by rw [show g' = 0 by exact_mod_cast h]; exact dvd_zero _)
      have : dq y z ^ 2 / ((e : ℚ) * g) = b ^ 2 / e' / g' := by rw [eb, he', hg']; push_cast; field_simp
      rw [this]; exact unit gu (unit eu (at_pow hq hb 2))
    · have : dq y z ^ 2 / ((e : ℚ) * g) = q * b ^ 2 / e' / g := by rw [eb, he']; push_cast; field_simp
      rw [this]; exact unit qg (unit eu (at_mul hq (at_nat hq q) (at_pow hq hb 2)))
end TwoPrimePentagons
