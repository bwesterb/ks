import LowOverlap.Sector
import LowOverlap.Checks

/-!
# The prices of a ray in one base, from the inequalities for one angle

`local1`: `10⁷ P + 18000 ∑ pen + 3000 ∑ j`; `local2`: the same with twice the penalties and harmonic terms.  Both for all positions of `m` blockers.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace LowOverlap

open TriangleRules (E)
open Polygon Mates
open NoFourfold (Win)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg)
open WeightedWinners (WLoss)
open TurnsHarmonic (F2 jc)

lemma ev_F7 (t : ℝ) : ev F7 t = 10 ^ 7 * ev Fu t := by unfold F7; rw [ev_smul]; push_cast; ring

lemma F7_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1.6) : 10 ^ 7 * F t ≤ ev F7 t := by rw [ev_F7]; have := F_le h0 h1; linarith

lemma of_below {c p : List ℚ} {a h : ℚ} {n : ℕ} (H : pos (below c p) a h n = true) {x : ℝ} (h1 : (a : ℝ) ≤ x) (h2 : x ≤ a + n * h) : ev p x ≤ ev c x := by
  have := pos_sound H h1 h2
  unfold below at this; rw [ev_add, ev_smul] at this; push_cast at this; linarith

lemma ev_two (a b : ℚ) (x : ℝ) : ev [a, b] x = a + b * x := by simp [ev]; ring

/-- An outer gap and its blocker, a middle gap. -/
lemma outer1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 4) : 10 ^ 7 * F t + cc t ≤ 38200 + 2172194 * t := by
  have p := pi_hi
  have a := of_below o1 (x := t) (by simpa using h0) (by push_cast; linarith)
  have b := of_below o1' (x := t) (by simpa using h0) (by push_cast; linarith)
  rw [ev_add, ev_two] at a b
  push_cast at a b
  have f := F7_ge h0 (by linarith)
  have := cc_le h0 h1 (B := 38200 + 2172194 * t - ev F7 t) (by linarith) (by linarith)
  linarith

lemma outer2 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 4) : 10 ^ 7 * F t + 2 * cc t ≤ 66000 + 2132754 * t := by
  have p := pi_hi
  have a := of_below o2 (x := t) (by simpa using h0) (by push_cast; linarith)
  have b := of_below o2' (x := t) (by simpa using h0) (by push_cast; linarith)
  rw [ev_add, ev_two, ev_smul] at a b
  push_cast at a b
  have f := F7_ge h0 (by linarith)
  have := cc_le h0 h1 (B := (66000 + 2132754 * t - ev F7 t) / 2) (by linarith) (by linarith)
  linarith

lemma mid1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : 10 ^ 7 * F t ≤ 39000 + 2172194 * t := by
  have p := pi_hi
  have a := of_below m1 (x := t) (by simpa using h0) (by push_cast; linarith)
  rw [ev_two] at a; push_cast at a
  exact (F7_ge h0 (by linarith)).trans a

lemma mid2 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : 10 ^ 7 * F t ≤ 71500 + 2132754 * t := by
  have p := pi_hi
  have a := of_below m2 (x := t) (by simpa using h0) (by push_cast; linarith)
  rw [ev_two] at a; push_cast at a
  exact (F7_ge h0 (by linarith)).trans a

/-- One blocker at `π/4 ± w`: the measure and twice the additions. -/
lemma gapsw {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π / 4) : 10 ^ 7 * (F (π / 4 + w) + F (π / 4 - w) - 1 / 3) ≤ ev G2 w := by
  have p := pi_hi
  have q := pi_lo
  have a := F_mono (s := π / 4 + w) (t := 0.785398165 + w) (by linarith) (by linarith) (by linarith)
  have b := F_mono (s := π / 4 - w) (t := 0.785398165 - w) (by linarith) (by linarith) (by linarith)
  have a' := F7_ge (t := 0.785398165 + w) (by linarith) (by linarith)
  have b' := F7_ge (t := 0.785398165 - w) (by linarith) (by linarith)
  unfold G2; rw [ev_add, ev_add, ev_comp, ev_comp, ev_two, ev_two]
  simp only [ev]; push_cast
  rw [show (0.785398165 : ℝ) + -1 * w = 0.785398165 - w by ring, one_mul]
  linarith

lemma ccw {w B : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ π / 4) (b1 : ev Jw w ≤ B) (b2 : ev (add Jw Dw) w ≤ B) : cc (π / 4 - w) ≤ B := by
  have p := pen_le (β := π / 4 - w) (by linarith) (by linarith)
  have q := pi_lo
  have c := c6_le_cos (x := 4 * w) (by linarith)
  have j := jc_mono (X := F2 (π / 4 - w)) (Y := ev (smul (1 / 2) (below [1] (comp c6 [0, 4]))) w) (sq_nonneg _) (by
    rw [F2_eq, show 4 * (π / 4 - w) = π - 4 * w by ring, cos_pi_sub]; unfold below; rw [ev_smul, ev_add, ev_smul, ev_comp]
    have : ev [0, 4] w = 4 * w := by simp [ev]; ring
    rw [this]; simp only [ev]; push_cast; linarith)
  rw [← ev_comp] at j
  have d : ev Dq (π / 4 - w) ≤ ev Dw w := by
    unfold Dw; rw [ev_comp, ev_two]; push_cast
    set u := π / 4 - w
    set v := (0.7853981625 : ℝ) + -1 * w
    have uv : v ≤ u := by simp only [u, v]; linarith
    have t3 : v ^ 3 ≤ u ^ 3 := (Odd.strictMono_pow (by decide)).monotone uv
    have t5' : v ^ 5 ≤ u ^ 5 := (Odd.strictMono_pow (by decide)).monotone uv
    have e : ∀ y, ev Dq y = 18000 - 18000 * 1.41421356 * (y + y ^ 3 / 3 + 13 / 100 * y ^ 5) := fun y => by
      unfold Dq; rw [ev_add, ev_smul]; simp only [ev, t5]; push_cast; ring
    rw [e, e]; linarith
  rw [ev_add] at b2
  unfold cc
  rcases max_cases 0 (ev Dq (π / 4 - w)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at p <;> unfold Jw at b1 b2 <;> linarith

/-- `P₁ + 2 cc` for one blocker. -/
noncomputable def one2 (t : ℝ) : ℝ := 10 ^ 7 * (F t + F (π / 2 - t) - 1 / 3) + 2 * cc t

lemma one2_eq (t : ℝ) : one2 t = 10 ^ 7 * (F (π / 4 + |π / 4 - t|) + F (π / 4 - |π / 4 - t|) - 1 / 3) + 2 * cc (π / 4 - |π / 4 - t|) := by
  unfold one2
  rcases le_total 0 (π / 4 - t) with h | h
  · rw [abs_of_nonneg h, show π / 4 + (π / 4 - t) = π / 2 - t by ring, show π / 4 - (π / 4 - t) = t by ring]; ring
  · rw [abs_of_nonpos h, show π / 4 + -(π / 4 - t) = t by ring, show π / 4 - -(π / 4 - t) = π / 2 - t by ring, cc_flip]

lemma one2_near {t : ℝ} (h : |π / 4 - t| ≤ 0.17) : one2 t ≤ 148330 - 150000 * (π / 4 - t) ^ 2 := by
  have p := pi_lo
  have w0 := abs_nonneg (π / 4 - t)
  rw [one2_eq, ← sq_abs (π / 4 - t)]
  set w := |π / 4 - t|
  have a := of_below q1 (x := w) (by simpa using w0) (by push_cast; linarith)
  have b := of_below q1' (x := w) (by simpa using w0) (by push_cast; linarith)
  rw [ev_add, ev_smul] at a b
  have e : ev [148330, 0, -150000] w = 148330 - 150000 * w ^ 2 := by simp only [ev]; push_cast; ring
  rw [e] at a b; push_cast at a b
  have g := gapsw w0 (by linarith)
  have := ccw w0 (by linarith) (B := (148330 - 150000 * w ^ 2 - ev G2 w) / 2) (by linarith) (by linarith)
  linarith

lemma one2_far {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) (h : 0.17 ≤ |π / 4 - t|) : one2 t ≤ 145900 := by
  have p := pi_hi
  have w0 := abs_nonneg (π / 4 - t)
  have w1 : |π / 4 - t| ≤ π / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [one2_eq]
  set w := |π / 4 - t|
  have a := of_below q2 (x := w) (by push_cast; linarith) (by push_cast; linarith)
  have b := of_below q2' (x := w) (by push_cast; linarith) (by push_cast; linarith)
  rw [ev_add, ev_smul] at a b
  simp only [ev] at a b; push_cast at a b
  have g := gapsw w0 w1
  have := ccw w0 w1 (B := (145900 - ev G2 w) / 2) (by linarith) (by linarith)
  linarith

lemma one2_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : one2 t ≤ 148330 := by
  rcases le_total (|π / 4 - t|) 0.17 with h | h
  · exact (one2_near h).trans (by nlinarith [sq_nonneg (π / 4 - t)])
  · exact (one2_far h0 h1 h).trans (by norm_num)

/-- **Two blockers in different quarters**: together less than twice the largest value, by the turn. -/
theorem two_apart {t v : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ π / 2) (v0 : 0 ≤ v) (v1 : v ≤ π / 2) :
    one2 t + one2 v - max 0 (13200 - 72000 * |sin (t - v)|) ≤ 294230 := by
  have a := one2_le t0 t1
  have b := one2_le v0 v1
  have z := le_max_left 0 (13200 - 72000 * |sin (t - v)|)
  rcases le_total 0.17 (|π / 4 - t|) with h | h
  · have := one2_far t0 t1 h; linarith
  rcases le_total 0.17 (|π / 4 - v|) with h' | h'
  · have := one2_far v0 v1 h'; linarith
  have c := one2_near h
  have d := one2_near h'
  set δ := |t - v|
  have e : δ ^ 2 ≤ 2 * ((π / 4 - t) ^ 2 + (π / 4 - v) ^ 2) := by
    rw [sq_abs]; nlinarith [sq_nonneg ((π / 4 - t) + (π / 4 - v))]
  have s : |sin (t - v)| ≤ δ := abs_sin_le_abs
  have d0 : 0 ≤ δ := abs_nonneg _
  rcases le_total δ (11 / 60) with k | k
  · have m := le_max_right 0 (13200 - 72000 * |sin (t - v)|)
    nlinarith
  · nlinarith

lemma raw_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : 10 ^ 7 * (F t + F (π / 2 - t) - 1 / 3) ≤ 155560 := by
  have p := pi_hi
  have key : ∀ w, 0 ≤ w → w ≤ π / 4 → 10 ^ 7 * (F (π / 4 + w) + F (π / 4 - w) - 1 / 3) ≤ 155560 := fun w a b => by
    have := of_below raw1 (x := w) (by simpa using a) (by push_cast; linarith)
    refine (gapsw a b).trans (this.trans ?_); simp [ev]
  rcases le_total t (π / 4) with h | h
  · have := key (π / 4 - t) (by linarith) (by linarith)
    rw [show π / 4 + (π / 4 - t) = π / 2 - t by ring, show π / 4 - (π / 4 - t) = t by ring] at this; linarith
  · have := key (t - π / 4) (by linarith) (by linarith)
    rwa [show π / 4 + (t - π / 4) = t by ring, show π / 4 - (t - π / 4) = π / 2 - t by ring] at this

/-- Near a mate. -/
lemma raw_near {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 0.3) : 10 ^ 7 * (F β + F (π / 2 - β) - 1 / 3) ≤ 100 + 430000 * β := by
  have p := pi_hi
  have q := pi_lo
  have a := of_below r1 (x := β) (by simpa using h0) (by push_cast; linarith)
  unfold R1 at a
  rw [ev_add, ev_add, ev_comp, ev_two, ev_two] at a
  simp only [ev] at a; push_cast at a
  have b := F_mono (s := π / 2 - β) (t := 1.57079633 - β) (by linarith) (by linarith) (by linarith)
  have c := F7_ge (t := 1.57079633 - β) (by linarith) (by linarith)
  have d := F7_ge h0 (by linarith)
  rw [show (1.57079633 : ℝ) + -1 * β = 1.57079633 - β by ring] at a
  linarith

lemma inc1 {t g : ℝ} (h0 : 0 ≤ t) (hg : 0 ≤ g) (h : t + g ≤ π / 4) : 10 ^ 7 * (F t + F g - F (t + g)) + cc t ≤ 33000 := by
  have p := pi_hi
  have q := pi_lo
  have c := F_concave (s := g) (t := π / 4 - t) (u := t) hg (by linarith) h0 (by linarith)
  rw [show π / 4 - t + t = π / 4 by ring, add_comm g t] at c
  have a := of_below i1 (x := t) (by simpa using h0) (by push_cast; linarith)
  have b := of_below i1' (x := t) (by simpa using h0) (by push_cast; linarith)
  unfold I1 at a b
  rw [ev_add, ev_add, ev_add, ev_comp, ev_comp, ev_two, ev_smul] at a b
  simp only [show ev [(0.7853981625 : ℚ)] t = 0.7853981625 by simp only [ev]; push_cast; ring, show ev [(33000 : ℚ)] t = 33000 by simp only [ev]; push_cast; ring] at a b
  push_cast at a b
  rw [show (0.785398165 : ℝ) + -1 * t = 0.785398165 - t by ring] at a b
  have f1 := F7_ge h0 (by linarith)
  have f2 := F_mono (s := π / 4 - t) (t := 0.785398165 - t) (by linarith) (by linarith) (by linarith)
  have f3 := F7_ge (t := 0.785398165 - t) (by linarith) (by linarith)
  have f4 := le_F (t := 0.7853981625) (by norm_num) (by norm_num)
  have f5 := F_mono (s := 0.7853981625) (t := π / 4) (by norm_num) (by linarith) (by linarith)
  have := cc_le h0 (by linarith) (B := 33000 + 10 ^ 7 * F (π / 4) - ev F7 t - ev F7 (0.785398165 - t)) (by linarith) (by linarith)
  linarith

theorem pr1 : Pr 1 151945 195400 33000 where
  one t h0 h1 := by have a := raw_le h0 h1; have b := one2_le h0 h1; unfold one2 at b; linarith
  two t r h0 h1 r0 r1 := by
    have := outer1 h0 h1; have := outer1 r0 r1; have := mid1 (t := π / 2 - r - t) (by linarith) (by linarith); have := pi_hi; linarith
  inc t g h0 hg h := by rw [one_mul]; exact inc1 h0 hg h
  le := by norm_num

theorem pr2 : Pr 2 148330 224900 58875 where
  one _ h0 h1 := one2_le h0 h1
  two t r h0 h1 r0 r1 := by
    have := outer2 h0 h1; have := outer2 r0 r1; have := mid2 (t := π / 2 - r - t) (by linarith) (by linarith); have := pi_hi; linarith
  inc t g h0 hg h := by have := inc1 h0 hg h; have := cc_le_max t; linarith
  le := by norm_num

end LowOverlap
