import Islands.Slice
import OddCycleMean.Sphere
import TurnsHarmonic.Tables

/-!
# 055d, section 2: one third of the octant, cut into strips of constant height

`Frame a b c`; heights `t = ⟪p, a⟫ / ‖p‖`, azimuth `η` about `a`, measured from `b`.  The third is `Third a b c`: positive coordinates, the first
one largest.  `y = cos φ • b + sin φ • c` is a winner at a right angle to `a`.  At a height in `[j/500, (j+1)/500]` the azimuth lies in an interval;
its length, in units `π/384`, is bounded in three ways (`W₁`, `W₂`, `W₃` of the text) by comparing squares of cosines with a table.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace ThreeForced

open TriangleRules (E)
open StarBases Polygon CapRule Mates
open Independent (ht an)
open OddCycleMean (pt_eq)
open TurnsHarmonic (cosL cosL_len cosL_ok hh384)
open WeightedWinners (hh)

variable {a b c : E}

/-- A box in height and azimuth. -/
theorem sh_box (h : Frame a b c) {A : Set E} {s l u L W : ℝ} (L0 : 0 ≤ L) (W0 : 0 ≤ W) (hu : u - l ≤ W)
    (hA : ∀ p ∈ A, 0 < ⟪p, a⟫_ℝ ∧ ht a p ∈ Icc s (s + L) ∧ an b c p ∈ Icc l u) : sh A ≤ L * W / (4 * Real.pi) := by
  have h1 := Islands.sh_slices h (A := A) (P := Icc s (s + L) ×ˢ Icc l u) (measurableSet_Icc.prod measurableSet_Icc)
    (w := fun _ => W) (s := s) (t := s + L) (by linarith) continuousOn_const (fun _ _ => W0) (fun q hq => hq.1) (fun y hy => by
      have : Prod.mk y ⁻¹' (Icc s (s + L) ×ˢ Icc l u) = Icc l u := by
        ext z; simp only [mem_preimage, mem_prod]; exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
      rw [this, Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal hu) (fun p hp => ⟨(hA p hp).1, (hA p hp).2.1, (hA p hp).2.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-! ### Angles and the table of cosines -/

/-- The unit of angle. -/
noncomputable def st : ℝ := Real.pi / 384

/-- The enclosures of `10¹⁵ cos (k π/384)`. -/
def cl (k : ℕ) : ℕ := (cosL.getD k (0, 0, 0, 0)).1
def ch (k : ℕ) : ℕ := (cosL.getD k (0, 0, 0, 0)).2.1

theorem cl_le {k : ℕ} (hk : k ≤ 192) : (cl k : ℝ) ≤ 10 ^ 15 * Real.cos (k * st) := by
  have hl : k < cosL.length := by rw [cosL_len]; omega
  have := (cosL_ok k hl).cl
  rw [hh384] at this
  unfold cl st
  rw [List.getD_eq_getElem _ _ hl]
  exact_mod_cast this

theorem ch_ge {k : ℕ} (hk : k ≤ 192) : 10 ^ 15 * Real.cos (k * st) ≤ (ch k : ℝ) := by
  have hl : k < cosL.length := by rw [cosL_len]; omega
  have := (cosL_ok k hl).ch
  rw [hh384] at this
  unfold ch st
  rw [List.getD_eq_getElem _ _ hl]
  exact_mod_cast this

/-- `cos² ω ≥ Y/X` gives `ω ≤ k π/384`. -/
theorem angle_le {k : ℕ} (hk : k ≤ 192) {ω X Y : ℝ} (h1 : ω ≤ Real.pi) (hc : 0 ≤ Real.cos ω) (X0 : 0 < X)
    (h : Y ≤ X * Real.cos ω ^ 2) (ht : (ch k : ℝ) ^ 2 * X ≤ Y * 10 ^ 30) : ω ≤ k * st := by
  by_contra hn
  push Not at hn
  have hπ := Real.pi_pos
  have s0 : 0 ≤ (k : ℝ) * st := by unfold st; positivity
  have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi s0 h1 hn
  have h3 := ch_ge hk
  have h4 : (ch k : ℝ) ≤ 10 ^ 15 * Real.cos ω := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 : (ch k : ℝ) ^ 2 * X ≤ (10 ^ 15 * Real.cos ω) ^ 2 * X := by nlinarith
    exact le_of_mul_le_mul_right h5 X0
  linarith

/-- `cos² ω ≤ Y/X` gives `ω ≥ k π/384`. -/
theorem le_angle {k : ℕ} (hk : k ≤ 192) {ω X Y : ℝ} (h1 : 0 ≤ ω) (X0 : 0 < X)
    (h : X * Real.cos ω ^ 2 ≤ Y) (ht : Y * 10 ^ 30 ≤ (cl k : ℝ) ^ 2 * X) : k * st ≤ ω := by
  by_contra hn
  push Not at hn
  have hπ := Real.pi_pos
  have hk' : (k : ℝ) ≤ 192 := by exact_mod_cast hk
  have s1 : (k : ℝ) * st ≤ Real.pi := by unfold st; nlinarith
  have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi h1 s1 hn
  have h3 := cl_le hk
  have h4 : 10 ^ 15 * Real.cos ω ≤ (cl k : ℝ) := by
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    have h5 : (10 ^ 15 * Real.cos ω) ^ 2 * X ≤ (cl k : ℝ) ^ 2 * X := by nlinarith
    exact le_of_mul_le_mul_right h5 X0
  linarith

/-! ### The third of the octant -/

/-- Positive coordinates, the first one largest. -/
structure Third (a b c p : E) : Prop where
  a0 : 0 < ⟪p, a⟫_ℝ
  b0 : 0 < ⟪p, b⟫_ℝ
  c0 : 0 < ⟪p, c⟫_ℝ
  ba : ⟪p, b⟫_ℝ ≤ ⟪p, a⟫_ℝ
  ca : ⟪p, c⟫_ℝ ≤ ⟪p, a⟫_ℝ

/-- The height `t` and the azimuth `η`, with `ρ² = 1 - t²`. -/
structure Coord (a b c p : E) (t ρ η : ℝ) : Prop where
  t0 : 0 < t
  ρ0 : 0 < ρ
  sq : ρ ^ 2 = 1 - t ^ 2
  η0 : 0 ≤ η
  η1 : η ≤ Real.pi / 2
  ha : ⟪p, a⟫_ℝ = ‖p‖ * t
  hb : ⟪p, b⟫_ℝ = ‖p‖ * (ρ * Real.cos η)
  hc : ⟪p, c⟫_ℝ = ‖p‖ * (ρ * Real.sin η)
  np : 0 < ‖p‖

theorem Third.coord (h : Frame a b c) {p : E} (hp : Third a b c p) : Coord a b c p (ht a p) (√(1 - ht a p ^ 2)) (an b c p) := by
  have hπ := Real.pi_pos
  have p0 : p ≠ 0 := by rintro rfl; simpa using hp.a0
  have np := norm_pos_iff.2 p0
  obtain ⟨e1, e2, e3⟩ := pt_eq h p0
  have n0 : 0 ≤ √(1 - ht a p ^ 2) := Real.sqrt_nonneg _
  have r0 : 0 < √(1 - ht a p ^ 2) := by
    refine lt_of_le_of_ne n0 fun h0 => ?_
    have := hp.b0
    rw [e2, ← h0] at this; simp at this
  have hs : 0 < 1 - ht a p ^ 2 := Real.sqrt_pos.1 r0
  have cη : 0 < Real.cos (an b c p) := by
    have := hp.b0; rw [e2] at this
    exact (mul_pos_iff_of_pos_left r0).1 ((mul_pos_iff_of_pos_left np).1 this)
  have sη : 0 < Real.sin (an b c p) := by
    have := hp.c0; rw [e3] at this
    exact (mul_pos_iff_of_pos_left r0).1 ((mul_pos_iff_of_pos_left np).1 this)
  refine ⟨div_pos hp.a0 np, r0, Real.sq_sqrt hs.le, ?_, ?_, e1, e2, e3, np⟩
  · by_contra hn
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_le.1 hn).le (Complex.neg_pi_lt_arg _).le
    linarith
  · by_contra hn
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_le.1 hn).le (by
      linarith [Complex.arg_le_pi (⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ : ℂ),
        show an b c p = Complex.arg (⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ : ℂ) from rfl])
    linarith

end ThreeForced
