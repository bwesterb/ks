import LensEstimate.Free
import ThirtyFiveContacts.Slice

/-!
# Section 4: the missed part of a cap, in one quarter

`Radii ρ H r s`: what is needed of the three functions of the height `t`: the window `[H, π/2 - H]` and the two radii.  Every such
choice gives a bound, so also functions that are constant on intervals (the tables of `lens.cpp`).
`quarter_cap`: inequality (6), integrated, for one quarter with any marks.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal
open TriangleRules

namespace LensEstimate
open Polygon (Frame)
open PatternRule (dir)
open ThirtyFiveContacts (pnt pnt_inner mean_dir measurable_pnt)
open Mates (at')

/-- The conditions on the window and the radii, for each height `t`. -/
structure Radii (ρ : ℝ) (H r s : ℝ → ℝ) : Prop where
  rs : ∀ t, 0 < t → t < 1 → r t ≤ s t
  win : ∀ t, 0 < t → t < 1 → ∀ θ, 0 < θ → θ < π / 2 → √(1 - t ^ 2) * cos θ < t → √(1 - t ^ 2) * sin θ < t →
    3 * (1 - ρ ^ 2) < (t + √(1 - t ^ 2) * (cos θ + sin θ)) ^ 2 → H t ≤ θ ∧ θ ≤ π / 2 - H t
  auto : ∀ t, 0 < t → t < 1 → ∀ u, 0 ≤ u → u < r t → 1 / 2 < (1 - t ^ 2) * cos u ^ 2
  good : ∀ t, 0 < t → t < 1 → ∀ u, 0 ≤ u → u < s t → t < √(1 - t ^ 2) * cos u ∧ t < √(1 - t ^ 2) * (√2 * cos u - sin u)

/-- `(6)` without the factor `1/2`: the free lengths with the radius `r` at all marks, and with `s`. -/
noncomputable def six (H r s : ℝ → ℝ) (xs : List ℝ) (t : ℝ) : ℝ :=
  free (H t) (π / 2 - H t) (fun _ => r t) (fun _ => r t) (H t) xs + free (H t) (π / 2 - H t) (fun _ => s t) (fun _ => s t) (H t) xs

/-- In the first quarter (or the opposite one): `p` in `K`, `a` wins against `b`, `c`, and no mark at an angle of `xs` both beats `a` and wins
its own base (with the mates `n₁`, `n₂`). -/
def EvQ (ρ : ℝ) (a b c : E) (n₁ n₂ : ℝ → E) (xs : List ℝ) : Set E :=
  {p | 0 < ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ ∧ ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
    3 * (1 - ρ ^ 2) * ‖p‖ ^ 2 < (|⟪p, a⟫_ℝ| + |⟪p, b⟫_ℝ| + |⟪p, c⟫_ℝ|) ^ 2 ∧
    ∀ x ∈ xs, ¬(⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c x⟫_ℝ ^ 2 ∧ ⟪p, n₁ x⟫_ℝ ^ 2 < ⟪p, at' b c x⟫_ℝ ^ 2 ∧ ⟪p, n₂ x⟫_ℝ ^ 2 < ⟪p, at' b c x⟫_ℝ ^ 2)}

/-- "For one choice of sign of `p·x`": the two mates of the mark. -/
lemma mates_weak {c S v w u : ℝ} (n : c ^ 2 + S ^ 2 = 1) (hK : (c ^ 2 - S ^ 2) * (c * S) * (v * w) ≤ 0) (h1 : v ^ 2 < u ^ 2)
    (h2 : w ^ 2 ≤ v ^ 2) (h3 : (|v| + |w|) ^ 2 / 2 < u ^ 2) : (v * c + w * S) ^ 2 < u ^ 2 ∧ (w * c - v * S) ^ 2 < u ^ 2 := by
  have q : (|v| + |w|) ^ 2 = v ^ 2 + w ^ 2 + 2 * |v * w| := by rw [abs_mul, add_sq, sq_abs, sq_abs]; ring
  have cS : 2 * |c * S| ≤ 1 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|c| - |S|), sq_abs c, sq_abs S]
  have m : 2 * |c * S * (v * w)| ≤ |v * w| := by
    rw [abs_mul]; nlinarith [abs_nonneg (v * w)]
  have a1 := le_abs_self (c * S * (v * w)); have a2 := neg_abs_le (c * S * (v * w))
  have S1 := sq_nonneg S; have c1 := sq_nonneg c
  constructor
  · rcases le_or_gt (c * S * (v * w)) 0 with h | h
    · nlinarith [mul_nonneg S1 (sub_nonneg.2 h2)]
    · have k : c ^ 2 - S ^ 2 ≤ 0 := by
        by_contra k; push Not at k
        have := mul_pos k h
        linarith [this, (by ring : (c ^ 2 - S ^ 2) * (c * S) * (v * w) = (c ^ 2 - S ^ 2) * (c * S * (v * w)))]
      nlinarith [mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 h2)]
  · rcases le_or_gt 0 (c * S * (v * w)) with h | h
    · nlinarith [mul_nonneg c1 (sub_nonneg.2 h2)]
    · have k : 0 ≤ c ^ 2 - S ^ 2 := by
        by_contra k; push Not at k
        have := mul_pos_of_neg_of_neg k h
        linarith [this, (by ring : (c ^ 2 - S ^ 2) * (c * S) * (v * w) = (c ^ 2 - S ^ 2) * (c * S * (v * w)))]
      nlinarith [mul_nonneg k (sub_nonneg.2 h2)]

/-- `4 cos β sin β cos 2β` decides which sheet has the large radius on which side. -/
noncomputable def turnSign (a : E) (n : E) (y' : E) : ℝ := (⟪n, a⟫_ℝ ^ 2 - ⟪n, y'⟫_ℝ ^ 2) * (⟪n, a⟫_ℝ * ⟪n, y'⟫_ℝ)

lemma fr_inner {a b c : E} (F : Frame a b c) (p q : E) : ⟪p, q⟫_ℝ = ⟪p, a⟫_ℝ * ⟪q, a⟫_ℝ + ⟪p, b⟫_ℝ * ⟪q, b⟫_ℝ + ⟪p, c⟫_ℝ * ⟪q, c⟫_ℝ :=
  StarBases.norm_sq_frame F.na F.nb F.nc F.ab F.ac F.bc p q

lemma fr_sq {a b c : E} (F : Frame a b c) (p : E) : ‖p‖ ^ 2 = ⟪p, a⟫_ℝ ^ 2 + ⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fr_inner F p p]; ring

/-- The numbers of a direction at a mark. -/
lemma mark_numbers {a b c : E} (F : Frame a b c) {x : ℝ} {n₁ n₂ : E} (N : Frame (at' b c x) n₁ n₂) (p : E) :
    ⟪n₁, a⟫_ℝ ^ 2 + ⟪n₁, at' b c (x + π / 2)⟫_ℝ ^ 2 = 1 ∧
    ⟪p, n₁⟫_ℝ ^ 2 = (⟪p, a⟫_ℝ * ⟪n₁, a⟫_ℝ + ⟪p, at' b c (x + π / 2)⟫_ℝ * ⟪n₁, at' b c (x + π / 2)⟫_ℝ) ^ 2 ∧
    ⟪p, n₂⟫_ℝ ^ 2 = (⟪p, at' b c (x + π / 2)⟫_ℝ * ⟪n₁, a⟫_ℝ - ⟪p, a⟫_ℝ * ⟪n₁, at' b c (x + π / 2)⟫_ℝ) ^ 2 := by
  have F' := F.turn x
  have e := fr_inner F' p n₁
  have e1 := fr_inner F' n₁ n₁
  have k := fr_sq F' p
  have k' := fr_sq N p
  have z : ⟪n₁, at' b c x⟫_ℝ = 0 := by rw [real_inner_comm]; exact N.ab
  have o := Polygon.inner_self_one N.nb
  rw [z] at e e1
  have n : ⟪n₁, a⟫_ℝ ^ 2 + ⟪n₁, at' b c (x + π / 2)⟫_ℝ ^ 2 = 1 := by linarith
  refine ⟨n, by rw [e]; ring, ?_⟩
  have e2 : ⟪p, n₁⟫_ℝ ^ 2 = (⟪p, a⟫_ℝ * ⟪n₁, a⟫_ℝ + ⟪p, at' b c (x + π / 2)⟫_ℝ * ⟪n₁, at' b c (x + π / 2)⟫_ℝ) ^ 2 := by rw [e]; ring
  linear_combination k - k' - e2 - (⟪p, a⟫_ℝ ^ 2 + ⟪p, at' b c (x + π / 2)⟫_ℝ ^ 2) * n

lemma pnt_mark {a b c : E} (F : Frame a b c) (t θ x : ℝ) :
    ⟪pnt a b c t θ, at' b c x⟫_ℝ = √(1 - t ^ 2) * cos (θ - x) ∧ ⟪pnt a b c t θ, at' b c (x + π / 2)⟫_ℝ = √(1 - t ^ 2) * sin (θ - x) := by
  obtain ⟨-, h2, h3⟩ := pnt_inner F t θ
  unfold at'
  simp only [inner_add_right, real_inner_smul_right, h2, h3, cos_add_pi_div_two, sin_add_pi_div_two, cos_sub, sin_sub]
  constructor <;> ring

variable {ρ : ℝ} {H r s : ℝ → ℝ}

/-- A direction in the event, near a mark: it is outside the radius `r`, and outside `s` on the side with the good sign. -/
lemma outside (R : Radii ρ H r s) {a b c : E} (F : Frame a b c) {x : ℝ} {n₁ n₂ : E} (N : Frame (at' b c x) n₁ n₂) {t : ℝ} (t0 : 0 < t)
    (t1 : t < 1) (t3 : 1 ≤ 3 * t ^ 2) {φ δ : ℝ} (d0 : 0 ≤ δ) (hc : cos (φ - x) ^ 2 = cos δ ^ 2) (hs : sin (φ - x) ^ 2 = sin δ ^ 2)
    (hn : ¬(⟪pnt a b c t φ, a⟫_ℝ ^ 2 < ⟪pnt a b c t φ, at' b c x⟫_ℝ ^ 2 ∧ ⟪pnt a b c t φ, n₁⟫_ℝ ^ 2 < ⟪pnt a b c t φ, at' b c x⟫_ℝ ^ 2 ∧
      ⟪pnt a b c t φ, n₂⟫_ℝ ^ 2 < ⟪pnt a b c t φ, at' b c x⟫_ℝ ^ 2)) :
    r t ≤ δ ∧ (turnSign a n₁ (at' b c (x + π / 2)) * sin (φ - x) ≤ 0 → 0 ≤ sin δ → s t ≤ δ) := by
  obtain ⟨m1, m2, m3⟩ := mark_numbers F N (pnt a b c t φ)
  obtain ⟨p1, -, -⟩ := pnt_inner F t φ
  obtain ⟨p2, p3⟩ := pnt_mark F t φ x
  rw [m2, m3, p1, p2, p3] at hn
  have w0 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have w2 := Real.sq_sqrt w0
  have wn := Real.sqrt_nonneg (1 - t ^ 2)
  have cs := sin_sq_add_cos_sq δ
  have u2 : (√(1 - t ^ 2) * cos (φ - x)) ^ 2 = (1 - t ^ 2) * cos δ ^ 2 := by rw [mul_pow, w2, hc]
  have v2 : (√(1 - t ^ 2) * sin (φ - x)) ^ 2 = (1 - t ^ 2) * sin δ ^ 2 := by rw [mul_pow, w2, hs]
  set K1 := ⟪n₁, a⟫_ℝ; set K2 := ⟪n₁, at' b c (x + π / 2)⟫_ℝ
  set u := √(1 - t ^ 2) * cos (φ - x); set w := √(1 - t ^ 2) * sin (φ - x) with hw
  constructor
  · by_contra h; push Not at h
    have a1 := R.auto t t0 t1 δ d0 h
    rw [← u2] at a1
    have tot : t ^ 2 + w ^ 2 = 1 - u ^ 2 := by rw [v2, u2]; linear_combination (1 - t ^ 2) * cs
    have su : (t * K1 + w * K2) ^ 2 + (w * K1 - t * K2) ^ 2 = t ^ 2 + w ^ 2 := by linear_combination (t ^ 2 + w ^ 2) * m1
    have x1 := sq_nonneg (t * K1 + w * K2); have x2 := sq_nonneg (w * K1 - t * K2); have x3 := sq_nonneg w
    exact hn ⟨by linarith, by linarith, by linarith⟩
  · intro hK hsin
    by_contra h; push Not at h
    obtain ⟨g1, g2⟩ := R.good t t0 t1 δ d0 h
    have cp : 0 < √(1 - t ^ 2) * cos δ := t0.trans g1
    have u3 : u ^ 2 = (√(1 - t ^ 2) * cos δ) ^ 2 := by rw [u2, mul_pow, w2]
    have w3 : |w| = √(1 - t ^ 2) * sin δ := by
      rw [← abs_of_nonneg (mul_nonneg wn hsin), ← sq_eq_sq_iff_abs_eq_abs, v2, mul_pow, w2]
    have h1 : t ^ 2 < u ^ 2 := by rw [u3]; exact pow_lt_pow_left₀ g1 t0.le two_ne_zero
    have h2 : w ^ 2 ≤ t ^ 2 := by
      have : w ^ 2 = 1 - t ^ 2 - u ^ 2 := by rw [v2, u2]; linear_combination (1 - t ^ 2) * cs
      linarith
    have h3 : (|t| + |w|) ^ 2 / 2 < u ^ 2 := by
      rw [abs_of_pos t0, w3, u3]
      have g : t + √(1 - t ^ 2) * sin δ < √2 * (√(1 - t ^ 2) * cos δ) := by linarith [g2, (by ring : √(1 - t ^ 2) * (√2 * cos δ - sin δ) =
        √2 * (√(1 - t ^ 2) * cos δ) - √(1 - t ^ 2) * sin δ)]
      have := pow_lt_pow_left₀ g (add_nonneg t0.le (mul_nonneg wn hsin)) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at this
      linarith
    have := mates_weak (c := K1) (S := K2) (v := t) (w := w) (u := u) m1 (by
      have := mul_nonneg t0.le wn
      have k : turnSign a n₁ (at' b c (x + π / 2)) * sin (φ - x) * (t * √(1 - t ^ 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK this
      unfold turnSign at k
      calc _ = _ := by rw [hw]; ring
        _ ≤ 0 := k) h1 h2 h3
    exact hn ⟨h1, this.1, this.2⟩

lemma measurable_EvQ (a b c : E) (n₁ n₂ : ℝ → E) (xs : List ℝ) : MeasurableSet (EvQ ρ a b c n₁ n₂ xs) := by
  have e : EvQ ρ a b c n₁ n₂ xs = {p | 0 < ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ} ∩ {p | ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} ∩ {p | ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} ∩
      {p | 3 * (1 - ρ ^ 2) * ‖p‖ ^ 2 < (|⟪p, a⟫_ℝ| + |⟪p, b⟫_ℝ| + |⟪p, c⟫_ℝ|) ^ 2} ∩
      ⋂ x ∈ xs.toFinset, ({p | ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c x⟫_ℝ ^ 2} ∩ {p | ⟪p, n₁ x⟫_ℝ ^ 2 < ⟪p, at' b c x⟫_ℝ ^ 2} ∩
        {p | ⟪p, n₂ x⟫_ℝ ^ 2 < ⟪p, at' b c x⟫_ℝ ^ 2})ᶜ := by
    ext p; simp [EvQ, and_assoc]
  rw [e]
  refine ((((measurableSet_lt measurable_const (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))).inter (measurableSet_lt (by fun_prop) (by fun_prop))).inter ?_
  exact Finset.measurableSet_biInter _ fun x _ => (((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))).inter (measurableSet_lt (by fun_prop) (by fun_prop))).compl

lemma EvQ_smul (a b c : E) (n₁ n₂ : ℝ → E) (xs : List ℝ) (k : ℝ) (p : E) (hk : k ≠ 0) :
    k • p ∈ EvQ ρ a b c n₁ n₂ xs ↔ p ∈ EvQ ρ a b c n₁ n₂ xs := by
  have k2 : 0 < k ^ 2 := by positivity
  have k3 : 0 < |k| ^ 2 := by positivity
  simp only [EvQ, mem_setOf_eq, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_mul, mul_pow, mul_lt_mul_iff_right₀ k2]
  rw [show k * ⟪p, b⟫_ℝ * (k * ⟪p, c⟫_ℝ) = k ^ 2 * (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) by ring, mul_pos_iff_of_pos_left k2,
    show 3 * (1 - ρ ^ 2) * (|k| ^ 2 * ‖p‖ ^ 2) = |k| ^ 2 * (3 * (1 - ρ ^ 2) * ‖p‖ ^ 2) by ring,
    show (|k| * |⟪p, a⟫_ℝ| + |k| * |⟪p, b⟫_ℝ| + |k| * |⟪p, c⟫_ℝ|) ^ 2 = |k| ^ 2 * (|⟪p, a⟫_ℝ| + |⟪p, b⟫_ℝ| + |⟪p, c⟫_ℝ|) ^ 2 by ring,
    mul_lt_mul_iff_right₀ k3]

/-- The azimuths at one height. -/
lemma slice (R : Radii ρ H r s) {a b c : E} (F : Frame a b c) {n₁ n₂ : ℝ → E} {xs : List ℝ} (hx : ∀ x ∈ xs, 0 < x ∧ x < π / 2)
    (N : ∀ x ∈ xs, Frame (at' b c x) (n₁ x) (n₂ x)) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    volume {φ | φ ∈ Ioo (-π) π ∧ pnt a b c t φ ∈ EvQ ρ a b c n₁ n₂ xs} ≤ ENNReal.ofReal (six H r s xs t) := by
  have hπ := pi_pos
  let o : ℝ → Bool := fun x => decide (turnSign a (n₁ x) (at' b c (x + π / 2)) ≤ 0)
  let S1 := {θ : ℝ | H t ≤ θ ∧ H t ≤ θ ∧ θ ≤ π / 2 - H t ∧ ∀ x ∈ xs, (θ ≤ x → θ ≤ x - if o x then r t else s t) ∧
    (x ≤ θ → (x + if o x then s t else r t) ≤ θ)}
  let S2 := {θ : ℝ | H t ≤ θ ∧ H t ≤ θ ∧ θ ≤ π / 2 - H t ∧ ∀ x ∈ xs, (θ ≤ x → θ ≤ x - if o x then s t else r t) ∧
    (x ≤ θ → (x + if o x then r t else s t) ≤ θ)}
  have w0 : 0 < 1 - t ^ 2 := by nlinarith
  have wp := Real.sqrt_pos.2 w0
  have w2 := Real.sq_sqrt w0.le
  -- what holds at an angle `θ` of the quarter, for the azimuth `φ = θ` or `θ - π`
  have base : ∀ φ θ : ℝ, 0 < θ → θ < π / 2 → |cos φ| = cos θ → |sin φ| = sin θ → pnt a b c t φ ∈ EvQ ρ a b c n₁ n₂ xs →
      (H t ≤ θ ∧ θ ≤ π / 2 - H t) ∧ 1 ≤ 3 * t ^ 2 := by
    intro φ θ h0 h1 hc hs h
    obtain ⟨-, h2, h3, h4, -⟩ := h
    have nn := fr_sq F (pnt a b c t φ)
    obtain ⟨p1, p2, p3⟩ := pnt_inner F t φ
    rw [p1, p2, p3] at h4 nn
    rw [p1, p2] at h2; rw [p1, p3] at h3
    have n1 : ‖pnt a b c t φ‖ ^ 2 = 1 := by rw [nn]; linear_combination (1:ℝ) * w2 + √(1 - t ^ 2) ^ 2 * sin_sq_add_cos_sq φ
    rw [n1, mul_one, abs_mul, abs_mul, abs_of_pos wp, abs_of_pos t0, hc, hs] at h4
    have c1 : √(1 - t ^ 2) * cos θ < t := by
      rw [← hc]; refine lt_of_pow_lt_pow_left₀ 2 t0.le ?_; rw [mul_pow, sq_abs, ← mul_pow]; exact h2
    have s1 : √(1 - t ^ 2) * sin θ < t := by
      rw [← hs]; refine lt_of_pow_lt_pow_left₀ 2 t0.le ?_; rw [mul_pow, sq_abs, ← mul_pow]; exact h3
    refine ⟨R.win t t0 t1 θ h0 h1 c1 s1 (by convert h4 using 2; ring), ?_⟩
    rw [mul_pow, w2] at h2 h3
    nlinarith [sin_sq_add_cos_sq φ]
  have sub : {φ | φ ∈ Ioo (-π) π ∧ pnt a b c t φ ∈ EvQ ρ a b c n₁ n₂ xs} ⊆ S1 ∪ (fun φ => φ + π) ⁻¹' S2 := by
    rintro φ ⟨⟨h1, h2⟩, h⟩
    have pq := h.1
    obtain ⟨-, p2, p3⟩ := pnt_inner F t φ
    rw [p2, p3] at pq
    have pq' : 0 < sin (2 * φ) := by
      rw [sin_two_mul]
      have : √(1 - t ^ 2) * cos φ * (√(1 - t ^ 2) * sin φ) = (1 - t ^ 2) * (sin φ * cos φ) := by linear_combination (sin φ * cos φ) * w2
      rw [this] at pq
      have := (mul_pos_iff_of_pos_left w0).1 pq
      linarith
    by_cases hp : 0 < φ
    · left
      have q2 : φ < π / 2 := by
        by_contra k; push Not at k
        have := sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * φ - 2 * π) (by linarith) (by linarith)
        rw [sin_sub_two_pi] at this; linarith
      obtain ⟨⟨b1, b2⟩, t3⟩ := base φ φ hp q2 (abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) q2.le))
        (abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hp.le (by linarith))) h
      refine ⟨b1, b1, b2, fun x hxs => ?_⟩
      obtain ⟨x0, x1⟩ := hx x hxs
      have hn := h.2.2.2.2 x hxs
      constructor
      · intro le
        have O := outside R F (N x hxs) t0 t1 t3 (δ := x - φ) (by linarith) (by rw [← cos_neg (φ - x), neg_sub]) (by
          rw [← neg_sub x φ, sin_neg, neg_sq]) hn
        have sp := sin_nonneg_of_nonneg_of_le_pi (x := x - φ) (by linarith) (by linarith)
        by_cases ho : o x = true
        · rw [ite_eq_left ho]; linarith [O.1]
        · rw [ite_eq_right ho]
          have hk : 0 < turnSign a (n₁ x) (at' b c (x + π / 2)) := by simpa [o] using ho
          have := O.2 (by rw [← neg_sub x φ, sin_neg]; nlinarith) sp
          linarith
      · intro le
        have O := outside R F (N x hxs) t0 t1 t3 (δ := φ - x) (by linarith) rfl rfl hn
        have sp := sin_nonneg_of_nonneg_of_le_pi (x := φ - x) (by linarith) (by linarith)
        by_cases ho : o x = true
        · rw [ite_eq_left ho]
          have hk : turnSign a (n₁ x) (at' b c (x + π / 2)) ≤ 0 := by simpa [o] using ho
          have := O.2 (mul_nonpos_of_nonpos_of_nonneg hk sp) sp
          linarith
        · rw [ite_eq_right ho]; linarith [O.1]
    · right
      push Not at hp
      show φ + π ∈ S2
      have q1 : φ < -(π / 2) := by
        by_contra k; push Not at k
        have := sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * φ) (by linarith) (by linarith)
        linarith
      set θ := φ + π with hθ
      have e : φ = θ - π := by rw [hθ]; ring
      have c' : cos φ = -cos θ := by rw [e, cos_sub_pi]
      have s' : sin φ = -sin θ := by rw [e, sin_sub_pi]
      obtain ⟨⟨b1, b2⟩, t3⟩ := base φ θ (by linarith) (by linarith)
        (by rw [c', abs_neg]; exact abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)))
        (by rw [s', abs_neg]; exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) h
      refine ⟨b1, b1, b2, fun x hxs => ?_⟩
      obtain ⟨x0, x1⟩ := hx x hxs
      have hn := h.2.2.2.2 x hxs
      have cx : cos (φ - x) = -cos (θ - x) := by rw [e, show θ - π - x = θ - x - π by ring, cos_sub_pi]
      have sx : sin (φ - x) = -sin (θ - x) := by rw [e, show θ - π - x = θ - x - π by ring, sin_sub_pi]
      constructor
      · intro le
        have O := outside R F (N x hxs) t0 t1 t3 (δ := x - θ) (by linarith) (by rw [cx, neg_sq, ← cos_neg (θ - x), neg_sub]) (by
          rw [sx, neg_sq, ← neg_sub x θ, sin_neg, neg_sq]) hn
        have sp := sin_nonneg_of_nonneg_of_le_pi (x := x - θ) (by linarith) (by linarith)
        by_cases ho : o x = true
        · rw [ite_eq_left ho]
          have hk : turnSign a (n₁ x) (at' b c (x + π / 2)) ≤ 0 := by simpa [o] using ho
          have := O.2 (by rw [sx, ← neg_sub x θ, sin_neg, neg_neg]; exact mul_nonpos_of_nonpos_of_nonneg hk sp) sp
          linarith
        · rw [ite_eq_right ho]; linarith [O.1]
      · intro le
        have O := outside R F (N x hxs) t0 t1 t3 (δ := θ - x) (by linarith) (by rw [cx, neg_sq]) (by rw [sx, neg_sq]) hn
        have sp := sin_nonneg_of_nonneg_of_le_pi (x := θ - x) (by linarith) (by linarith)
        by_cases ho : o x = true
        · rw [ite_eq_left ho]; linarith [O.1]
        · rw [ite_eq_right ho]
          have hk : 0 < turnSign a (n₁ x) (at' b c (x + π / 2)) := by simpa [o] using ho
          have := O.2 (by rw [sx]; nlinarith) sp
          linarith
  have T := two_sheets (lo := H t) (hi := π / 2 - H t) (R.rs t t0 t1) o xs (H t) (H t)
  rw [min_self, max_self] at T
  calc _ ≤ volume S1 + volume ((fun φ => φ + π) ⁻¹' S2) := (measure_mono sub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (free (H t) (π / 2 - H t) (fun x => if o x then r t else s t) (fun x => if o x then s t else r t) (H t) xs) +
        ENNReal.ofReal (free (H t) (π / 2 - H t) (fun x => if o x then s t else r t) (fun x => if o x then r t else s t) (H t) xs) := by
      rw [measure_preimage_add_right]
      exact add_le_add (volume_free _ _ xs (H t)) (volume_free _ _ xs (H t))
    _ ≤ ENNReal.ofReal (six H r s xs t) := by
      rw [← ENNReal.ofReal_add (free_nonneg _ _ _ _) (free_nonneg _ _ _ _)]
      exact ENNReal.ofReal_le_ofReal T

/-- **Inequality (6), integrated**, for one quarter with any marks (in any order) and any valid window and radii. -/
theorem quarter_cap (R : Radii ρ H r s) {a b c : E} (F : Frame a b c) {n₁ n₂ : ℝ → E} {xs : List ℝ} (hx : ∀ x ∈ xs, 0 < x ∧ x < π / 2)
    (N : ∀ x ∈ xs, Frame (at' b c x) (n₁ x) (n₂ x)) :
    dir (EvQ ρ a b c n₁ n₂ xs) ≤ ENNReal.ofReal (1 / (2 * π)) * ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (six H r s xs t) := by
  have mS := measurable_EvQ (ρ := ρ) a b c n₁ n₂ xs
  let g : E → ℝ≥0∞ := (EvQ ρ a b c n₁ n₂ xs).indicator fun _ => 1
  have mg : Measurable g := measurable_const.indicator mS
  have hg : ∀ (k : ℝ) p, k ≠ 0 → g (k • p) = g p := fun k q hk => by
    by_cases hq : q ∈ EvQ ρ a b c n₁ n₂ xs
    · simp only [g]; rw [indicator_of_mem hq, indicator_of_mem ((EvQ_smul a b c n₁ n₂ xs k q hk).2 hq)]
    · simp only [g]; rw [indicator_of_notMem hq, indicator_of_notMem fun h => hq ((EvQ_smul a b c n₁ n₂ xs k q hk).1 h)]
  have e := mean_dir F mg hg
  rw [ThirtyFiveContacts.lintegral_one _ mS] at e
  rw [e]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) _
  have mK : MeasurableSet {φ : ℝ | pnt a b c t φ ∈ EvQ ρ a b c n₁ n₂ xs} :=
    mS.preimage ((measurable_pnt a b c).comp (measurable_const.prodMk measurable_id))
  refine le_trans (le_of_eq ?_) (slice R F hx N ht.1 ht.2)
  change ∫⁻ φ in Ioo (-π) π, {φ : ℝ | pnt a b c t φ ∈ EvQ ρ a b c n₁ n₂ xs}.indicator (fun _ => (1:ℝ≥0∞)) φ = _
  rw [ThirtyFiveContacts.lintegral_one _ mK, Measure.restrict_apply mK]
  congr 1; ext φ; exact and_comm

end LensEstimate
