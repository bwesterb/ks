import OddCycleMean.Basis

/-!
# Near an orthonormal basis (section 2)

`near`: the bound holds if `a² + b² + (d² + f²)/2 ≤ c·max(|d|,|f|)/3`.  This is the inequality `G ≥ Q t²` with the gain estimate of the
text's first case.
-/

open MeasureTheory Set TriangleRules
open Polygon StarBases PatternRule
open scoped InnerProductSpace ENNReal

namespace OddCycleMean
variable {a b c : E}

/-- Measurable, at most a multiple of `‖p‖²`. -/
def Quad (q : E → ℝ) : Prop := Measurable q ∧ ∃ C, ∀ p, |q p| ≤ C * ‖p‖ ^ 2

lemma Quad.add {q r : E → ℝ} (hq : Quad q) (hr : Quad r) : Quad fun p => q p + r p := by
  obtain ⟨m, C, h⟩ := hq
  obtain ⟨m', C', h'⟩ := hr
  exact ⟨m.add m', C + C', fun p => (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h p) (h' p))⟩

lemma Quad.smul {q : E → ℝ} (hq : Quad q) (s : ℝ) : Quad fun p => s * q p := by
  obtain ⟨m, C, h⟩ := hq
  exact ⟨m.const_mul s, |s| * C, fun p => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h p) (abs_nonneg s)⟩

lemma quad_mul (v w : E) : Quad fun p => ⟪p, v⟫_ℝ * ⟪p, w⟫_ℝ := by
  refine ⟨by fun_prop, ‖v‖ * ‖w‖, fun p => ?_⟩
  rw [abs_mul]
  calc _ ≤ (‖p‖ * ‖v‖) * (‖p‖ * ‖w‖) := mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma quad_abs (v w : E) : Quad fun p => |⟪p, v⟫_ℝ| * |⟪p, w⟫_ℝ| := by
  obtain ⟨m, C, h⟩ := quad_mul v w
  exact ⟨by fun_prop, C, fun p => by show |(|⟪p, v⟫_ℝ| * |⟪p, w⟫_ℝ|)| ≤ _; rw [← abs_mul, abs_abs]; exact h p⟩

lemma quad_sq (v : E) : Quad fun p => ⟪p, v⟫_ℝ ^ 2 := by simpa only [sq] using quad_mul v v

lemma Quad.min {q r : E → ℝ} (hq : Quad q) (hr : Quad r) : Quad fun p => min (q p) (r p) := by
  obtain ⟨m, C, h⟩ := hq
  obtain ⟨m', C', h'⟩ := hr
  refine ⟨m.min m', max C C', fun p => ?_⟩
  have s : 0 ≤ ‖p‖ ^ 2 := by positivity
  show |Min.min (q p) (r p)| ≤ _
  rcases min_choice (q p) (r p) with e | e <;> rw [e]
  · exact (h p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) s)
  · exact (h' p).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) s)

lemma Quad.bound {q : E → ℝ} (hq : Quad q) : Integrable (fun p => q p / ‖p‖ ^ 2) dir := by
  obtain ⟨m, C, h⟩ := hq
  refine Integrable.of_bound (m.div (by fun_prop)).aestronglyMeasurable C ?_
  filter_upwards [dir_ne] with p hp
  have := norm_pos_iff.2 hp
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖p‖ ^ 2), div_le_iff₀ (by positivity)]; exact h p

lemma Quad.int {q : E → ℝ} (hq : Quad q) : Integrable ((D a b c).indicator fun p => q p / ‖p‖ ^ 2) dir := hq.bound.indicator measurableSet_D

/-- The integral of `q` (of degree 2) over the directions in `D`. -/
noncomputable def M (a b c : E) (q : E → ℝ) : ℝ := ∫ p, (D a b c).indicator (fun p => q p / ‖p‖ ^ 2) p ∂dir

lemma M_add {q r : E → ℝ} (hq : Quad q) (hr : Quad r) : M a b c (fun p => q p + r p) = M a b c q + M a b c r := by
  unfold M; rw [← integral_add hq.int hr.int]; congr 1; ext p
  by_cases h : p ∈ D a b c <;> simp [h, add_div]

lemma M_smul (q : E → ℝ) (s : ℝ) : M a b c (fun p => s * q p) = s * M a b c q := by
  unfold M; rw [← integral_const_mul]; congr 1; ext p
  by_cases h : p ∈ D a b c <;> simp [h, mul_div_assoc]

lemma M_mono {q r : E → ℝ} (hq : Quad q) (hr : Quad r) (h : ∀ p, q p ≤ r p) : M a b c q ≤ M a b c r :=
  integral_mono hq.int hr.int fun p => indicator_le_indicator (div_le_div_of_nonneg_right (h p) (by positivity))

/-- Invariance under an isometry that keeps `D`. -/
lemma M_iso (R : E ≃ₗᵢ[ℝ] E) (hR : ∀ p, R p ∈ D a b c ↔ p ∈ D a b c) {q : E → ℝ} (_ : Quad q) : M a b c (fun p => q (R p)) = M a b c q := by
  unfold M
  conv_rhs => rw [← (dir_preserving R).integral_comp' (f := R.toHomeomorph.toMeasurableEquiv)]
  congr 1; ext p
  have n : ‖R p‖ = ‖p‖ := LinearIsometryEquiv.norm_map _ _
  show _ = (D a b c).indicator (fun p => q p / ‖p‖ ^ 2) (R p)
  by_cases h : p ∈ D a b c
  · rw [indicator_of_mem h, indicator_of_mem ((hR p).2 h), n]
  · rw [indicator_of_notMem h, indicator_of_notMem fun k => h ((hR p).1 k)]

/-! ### Reflections -/

lemma refl_inner (e p v : E) : ⟪StarBases.refl e p, v⟫_ℝ = ⟪p, StarBases.refl e v⟫_ℝ := by
  have h := (StarBases.refl e).inner_map_map p (StarBases.refl e v)
  have : StarBases.refl e (StarBases.refl e v) = v := by unfold StarBases.refl; simp
  rwa [this] at h

lemma refl_refl (e v : E) : StarBases.refl e (StarBases.refl e v) = v := by unfold StarBases.refl; simp

lemma refl_self (e : E) : StarBases.refl e e = -e := by unfold StarBases.refl; exact Submodule.reflection_orthogonalComplement_singleton_eq_neg e
lemma refl_perp {e v : E} (h : ⟪e, v⟫_ℝ = 0) : StarBases.refl e v = v := by
  unfold StarBases.refl
  exact (Submodule.reflection_eq_self_iff v).2 (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h)
lemma refl_swap {v w : E} (h : ‖v‖ = ‖w‖) : StarBases.refl (v - w) v = w := by unfold StarBases.refl; exact Submodule.reflection_sub h

variable (h : Frame a b c)
include h

lemma frame_swap : Frame a c b := ⟨h.na, h.nc, h.nb, h.ac, h.ab, by rw [real_inner_comm]; exact h.bc⟩

lemma swaps (p : E) : ⟪StarBases.refl (b - c) p, a⟫_ℝ = ⟪p, a⟫_ℝ ∧ ⟪StarBases.refl (b - c) p, b⟫_ℝ = ⟪p, c⟫_ℝ ∧ ⟪StarBases.refl (b - c) p, c⟫_ℝ = ⟪p, b⟫_ℝ := by
  have e : StarBases.refl (b - c) b = c := refl_swap (by rw [h.nb, h.nc])
  have e' : StarBases.refl (b - c) c = b := by have := refl_refl (b - c) b; rwa [e] at this
  refine ⟨?_, by rw [refl_inner, e], by rw [refl_inner, e']⟩
  rw [refl_inner, refl_perp]
  rw [inner_sub_left, real_inner_comm, h.ab, real_inner_comm, h.ac, sub_zero]

lemma flips (p : E) : (⟪StarBases.refl a p, a⟫_ℝ = -⟪p, a⟫_ℝ ∧ ⟪StarBases.refl a p, b⟫_ℝ = ⟪p, b⟫_ℝ ∧ ⟪StarBases.refl a p, c⟫_ℝ = ⟪p, c⟫_ℝ) ∧
    (⟪StarBases.refl c p, a⟫_ℝ = ⟪p, a⟫_ℝ ∧ ⟪StarBases.refl c p, b⟫_ℝ = ⟪p, b⟫_ℝ ∧ ⟪StarBases.refl c p, c⟫_ℝ = -⟪p, c⟫_ℝ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rw [refl_inner]
  · rw [refl_self, inner_neg_right]
  · rw [refl_perp h.ab]
  · rw [refl_perp h.ac]
  · rw [refl_perp (by rw [real_inner_comm]; exact h.ac)]
  · rw [refl_perp (by rw [real_inner_comm]; exact h.bc)]
  · rw [refl_self, inner_neg_right]

lemma D_swap (p : E) : StarBases.refl (b - c) p ∈ D a b c ↔ p ∈ D a b c := by
  obtain ⟨e1, e2, e3⟩ := swaps h p
  simp only [D, mem_ofPred_eq, e1, e2, e3]; exact and_comm

lemma D_flip (p : E) : (StarBases.refl a p ∈ D a b c ↔ p ∈ D a b c) ∧ (StarBases.refl c p ∈ D a b c ↔ p ∈ D a b c) := by
  obtain ⟨⟨e1, e2, e3⟩, e4, e5, e6⟩ := flips h p
  simp only [D, mem_ofPred_eq, e1, e2, e3, e4, e5, e6, neg_sq, and_self]

/-! ### Moments -/

lemma M_aa : M a b c (fun p => ⟪p, a⟫_ℝ ^ 2) = basisMean / 3 := mean_sq h

lemma M_swap {q : E → ℝ} (hq : Quad q) : M a b c (fun p => q (StarBases.refl (b - c) p)) = M a b c q := M_iso _ (D_swap h) hq

lemma M_ab : M a b c (fun p => |⟪p, a⟫_ℝ| * |⟪p, b⟫_ℝ|) = Q / 3 ∧ M a b c (fun p => |⟪p, a⟫_ℝ| * |⟪p, c⟫_ℝ|) = Q / 3 := by
  have s := M_swap h (quad_abs a b)
  simp only [(swaps h _).1, (swaps h _).2.1] at s
  have t := M_add (a := a) (b := b) (c := c) (quad_abs a b) (quad_abs a c)
  have m := mean_mix h
  simp only [← mul_add] at t
  rw [show 2 * Q / 3 = 2 * (Q / 3) by ring] at m
  unfold M at s t ⊢
  constructor <;> linarith

lemma M_bb : M a b c (fun p => ⟪p, b⟫_ℝ ^ 2) = basisMean / 3 + Q ∧ M a b c (fun p => ⟪p, c⟫_ℝ ^ 2) = basisMean / 3 + Q := by
  have s := M_swap h (quad_sq b)
  simp only [(swaps h _).2.1] at s
  have t := M_add (a := a) (b := b) (c := c) (quad_sq b) (quad_sq c)
  have t' := M_add (a := a) (b := b) (c := c) (quad_sq a) ((quad_sq b).add (quad_sq c))
  have one : M a b c (fun p => ⟪p, a⟫_ℝ ^ 2 + (⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2)) = 1 / 3 := by
    rw [← mean_one h]; unfold M
    refine integral_congr_ae ?_
    filter_upwards [dir_ne] with p hp
    have := norm_ne_zero_iff.2 hp
    have e := h.norm_sq p
    by_cases k : p ∈ D a b c
    · rw [indicator_of_mem k, indicator_of_mem k, ← add_assoc, ← e]; field_simp
    · rw [indicator_of_notMem k, indicator_of_notMem k]
  have al := M_aa h
  have := basisMean_eq
  constructor <;> linarith

lemma M_cross : M a b c (fun p => ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ) = 0 ∧ M a b c (fun p => ⟪p, a⟫_ℝ * ⟪p, c⟫_ℝ) = 0 ∧ M a b c (fun p => ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) = 0 := by
  have s1 := M_iso (StarBases.refl a) (fun p => (D_flip h p).1) (quad_mul a b)
  have s2 := M_iso (StarBases.refl a) (fun p => (D_flip h p).1) (quad_mul a c)
  have s3 := M_iso (StarBases.refl c) (fun p => (D_flip h p).2) (quad_mul b c)
  simp only [(flips h _).1.1, (flips h _).1.2.1, (flips h _).1.2.2, (flips h _).2.2.1, (flips h _).2.2.2, neg_mul, mul_neg] at s1 s2 s3
  have n := fun q => M_smul (a := a) (b := b) (c := c) q (-1)
  simp only [neg_mul, one_mul] at n
  rw [n] at s1 s2 s3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A square of a linear form. -/
lemma M_form (x y z : ℝ) : M a b c (fun p => (x * ⟪p, a⟫_ℝ + (y * ⟪p, b⟫_ℝ + z * ⟪p, c⟫_ℝ)) ^ 2) =
    x ^ 2 * (basisMean / 3) + (y ^ 2 + z ^ 2) * (basisMean / 3 + Q) := by
  obtain ⟨c1, c2, c3⟩ := M_cross h
  obtain ⟨b1, b2⟩ := M_bb h
  have e : (fun p : E => (x * ⟪p, a⟫_ℝ + (y * ⟪p, b⟫_ℝ + z * ⟪p, c⟫_ℝ)) ^ 2) = fun p => x ^ 2 * ⟪p, a⟫_ℝ ^ 2 + (y ^ 2 * ⟪p, b⟫_ℝ ^ 2 +
      (z ^ 2 * ⟪p, c⟫_ℝ ^ 2 + (2 * x * y * (⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ) + (2 * x * z * (⟪p, a⟫_ℝ * ⟪p, c⟫_ℝ) + 2 * y * z * (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ))))) := by
    ext p; ring
  have q1 := (quad_mul a b).smul (2 * x * y)
  have q2 := (quad_mul a c).smul (2 * x * z)
  have q3 := (quad_mul b c).smul (2 * y * z)
  have q4 := (quad_sq c).smul (z ^ 2)
  have q5 := (quad_sq b).smul (y ^ 2)
  rw [e, M_add ((quad_sq a).smul _) (q5.add (q4.add (q1.add (q2.add q3)))), M_add q5 (q4.add (q1.add (q2.add q3))), M_add q4 (q1.add (q2.add q3)),
    M_add q1 (q2.add q3), M_add q2 q3, M_smul, M_smul, M_smul, M_smul, M_smul, M_smul, c1, c2, c3, b1, b2, M_aa h]
  ring

omit h in
lemma quad_form {a b c : E} (x y z : ℝ) : Quad fun p => (x * ⟪p, a⟫_ℝ + (y * ⟪p, b⟫_ℝ + z * ⟪p, c⟫_ℝ)) ^ 2 := by
  have := quad_sq (x • a + (y • b + z • c))
  simpa only [inner_add_right, real_inner_smul_right] using this

/-- **The gain on `D`**: the better of `a` and `W = c'a + db + fc`. -/
lemma M_better {c' d f : ℝ} (hc : 0 ≤ c') (n : c' ^ 2 + d ^ 2 + f ^ 2 = 1) :
    M a b c (fun p => min (⟪p, a⟫_ℝ ^ 2) ((c' * ⟪p, a⟫_ℝ + (d * ⟪p, b⟫_ℝ + f * ⟪p, c⟫_ℝ)) ^ 2)) ≤
      basisMean / 3 + (d ^ 2 + f ^ 2) / 2 * Q - c' * |d| * Q / 3 := by
  let m : E → ℝ := fun p => min (⟪p, a⟫_ℝ ^ 2) ((c' * ⟪p, a⟫_ℝ + (d * ⟪p, b⟫_ℝ + f * ⟪p, c⟫_ℝ)) ^ 2)
  let T : E → ℝ := fun p => |⟪p, a⟫_ℝ| * |0 * ⟪p, a⟫_ℝ + (d * ⟪p, b⟫_ℝ + f * ⟪p, c⟫_ℝ)|
  have qm : Quad m := (quad_sq a).min (quad_form c' d f)
  have qT : Quad T := by
    have := quad_abs a ((0:ℝ) • a + (d • b + f • c))
    simp only [inner_add_right, real_inner_smul_right] at this; exact this
  have iso : ∀ (R : E ≃ₗᵢ[ℝ] E) {q : E → ℝ}, Quad q → Quad fun p => q (R p) := by
    rintro R q ⟨m, C, k⟩
    exact ⟨m.comp R.continuous.measurable, C, fun p => by have := k (R p); rwa [LinearIsometryEquiv.norm_map] at this⟩
  -- the sign of the first coordinate
  have s1 := M_iso (StarBases.refl a) (fun p => (D_flip h p).1) qm
  have pt1 : ∀ p, m p + m (StarBases.refl a p) ≤ (1 + c' ^ 2) * ⟪p, a⟫_ℝ ^ 2 + ((0 * ⟪p, a⟫_ℝ + (d * ⟪p, b⟫_ℝ + f * ⟪p, c⟫_ℝ)) ^ 2 + (-(2 * c')) * T p) := by
    intro p
    obtain ⟨⟨e1, e2, e3⟩, -⟩ := flips h p
    simp only [m, T, e1, e2, e3, zero_mul, zero_add]
    set u := ⟪p, a⟫_ℝ
    set t := d * ⟪p, b⟫_ℝ + f * ⟪p, c⟫_ℝ
    rw [← abs_mul]
    rcases abs_cases (u * t) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · have k1 := min_le_left (u ^ 2) ((c' * u + t) ^ 2)
      have k2 := min_le_right ((-u) ^ 2) ((c' * -u + t) ^ 2)
      nlinarith
    · have k1 := min_le_right (u ^ 2) ((c' * u + t) ^ 2)
      have k2 := min_le_left ((-u) ^ 2) ((c' * -u + t) ^ 2)
      nlinarith
  have q1 := (quad_sq a).smul (1 + c' ^ 2)
  have q2 := quad_form (a := a) (b := b) (c := c) 0 d f
  have q3 := qT.smul (-(2 * c'))
  have b1 := M_mono (a := a) (b := b) (c := c) (qm.add (iso (StarBases.refl a) qm)) (q1.add (q2.add q3)) pt1
  rw [M_add qm (iso _ qm), s1, M_add q1 (q2.add q3), M_add q2 q3, M_smul, M_smul, M_form h, M_aa h] at b1
  -- the sign of the third coordinate
  have s2 := M_iso (StarBases.refl c) (fun p => (D_flip h p).2) qT
  have pt2 : ∀ p, 2 * |d| * (|⟪p, a⟫_ℝ| * |⟪p, b⟫_ℝ|) ≤ T p + T (StarBases.refl c p) := by
    intro p
    obtain ⟨-, e1, e2, e3⟩ := flips h p
    simp only [T, e1, e2, e3, zero_mul, zero_add]
    have := abs_add_le (d * ⟪p, b⟫_ℝ + f * ⟪p, c⟫_ℝ) (d * ⟪p, b⟫_ℝ + f * -⟪p, c⟫_ℝ)
    rw [show d * ⟪p, b⟫_ℝ + f * ⟪p, c⟫_ℝ + (d * ⟪p, b⟫_ℝ + f * -⟪p, c⟫_ℝ) = 2 * (d * ⟪p, b⟫_ℝ) by ring, abs_mul, abs_mul, abs_two] at this
    have := mul_le_mul_of_nonneg_left this (abs_nonneg ⟪p, a⟫_ℝ)
    linarith
  have b2 := M_mono (a := a) (b := b) (c := c) ((quad_abs a b).smul (2 * |d|)) (qT.add (iso (StarBases.refl c) qT)) pt2
  rw [M_add qT (iso _ qT), s2, M_smul, (M_ab h).1] at b2
  have b3 := mul_le_mul_of_nonneg_left b2 hc
  show M a b c m ≤ _
  have e : c' ^ 2 = 1 - d ^ 2 - f ^ 2 := by linarith
  rw [e] at b1
  linarith

omit h
lemma Q_pos : 0 < Q := by
  unfold Q
  have : 1 < √3 := by rw [Real.lt_sqrt] <;> norm_num
  have := Real.pi_pos
  have : 1 / √3 < 1 := by rwa [div_lt_one (by positivity)]
  exact div_pos (by linarith) (by assumption)

/-- **Near an orthonormal basis.** -/
theorem near {a b g c d f m : ℝ} (hc : 0 ≤ c) (nZ : a ^ 2 + b ^ 2 + g ^ 2 = 1) (nW : c ^ 2 + d ^ 2 + f ^ 2 = 1) (hm : m = |d| ∨ m = |f|)
    (hs : a ^ 2 + b ^ 2 + (d ^ 2 + f ^ 2) / 2 ≤ c * m / 3) : Bound a b g c d f := by
  intro X Y K h
  have hx : Frame X Y K := ⟨h.nb, h.nc, h.na, h.bc, by rw [real_inner_comm]; exact h.ab, by rw [real_inner_comm]; exact h.ac⟩
  have hy : Frame Y X K := ⟨h.nc, h.nb, h.na, by rw [real_inner_comm]; exact h.bc, by rw [real_inner_comm]; exact h.ac, by rw [real_inner_comm]; exact h.ab⟩
  have hQ := Q_pos
  let q1 : E → ℝ := fun p => min (⟪p, X⟫_ℝ ^ 2) ((c * ⟪p, X⟫_ℝ + (d * ⟪p, Y⟫_ℝ + f * ⟪p, K⟫_ℝ)) ^ 2)
  let q3 : E → ℝ := fun p => (g * ⟪p, K⟫_ℝ + (a * ⟪p, X⟫_ℝ + b * ⟪p, Y⟫_ℝ)) ^ 2
  have Q1 : Quad q1 := (quad_sq X).min (quad_form c d f)
  have Q3 : Quad q3 := quad_form g a b
  have B1 : M X Y K q1 ≤ basisMean / 3 + (d ^ 2 + f ^ 2) / 2 * Q - c * m * Q / 3 := by
    rcases hm with rfl | rfl
    · exact M_better hx hc nW
    · have := M_better (frame_swap hx) hc (d := f) (f := d) (by linarith)
      have e : D X K Y = D X Y K := by ext p; exact and_comm
      unfold M at this ⊢
      rw [e] at this
      simp only [q1]
      simp only [add_comm (f * _) (d * _)] at this
      linarith
  have B2 := M_aa hy
  have B3 := M_form h g a b
  have le : ∀ p, low4 X Y (a • X + b • Y + g • K) (c • X + d • Y + f • K) p ≤ (D X Y K).indicator (fun p => q1 p / ‖p‖ ^ 2) p +
      ((D Y X K).indicator (fun p => ⟪p, Y⟫_ℝ ^ 2 / ‖p‖ ^ 2) p + (D K X Y).indicator (fun p => q3 p / ‖p‖ ^ 2) p) := by
    intro p
    have i1 : 0 ≤ (D X Y K).indicator (fun p => q1 p / ‖p‖ ^ 2) p := indicator_nonneg (fun p _ => by positivity) p
    have i2 : 0 ≤ (D Y X K).indicator (fun p => ⟪p, Y⟫_ℝ ^ 2 / ‖p‖ ^ 2) p := indicator_nonneg (fun p _ => by positivity) p
    have i3 : 0 ≤ (D K X Y).indicator (fun p => q3 p / ‖p‖ ^ 2) p := indicator_nonneg (fun p _ => by positivity) p
    have cov : p ∈ D X Y K ∨ p ∈ D Y X K ∨ p ∈ D K X Y := by
      simp only [D, mem_ofPred_eq]
      rcases le_total (⟪p, X⟫_ℝ ^ 2) (⟪p, Y⟫_ℝ ^ 2) with h1 | h1 <;> rcases le_total (⟪p, X⟫_ℝ ^ 2) (⟪p, K⟫_ℝ ^ 2) with h2 | h2 <;>
        rcases le_total (⟪p, Y⟫_ℝ ^ 2) (⟪p, K⟫_ℝ ^ 2) with h3 | h3 <;> simp only [*, true_and, and_true, true_or, or_true]
      · right; right; linarith
      · left; linarith
    have eZ : ⟪p, a • X + b • Y + g • K⟫_ℝ ^ 2 = q3 p := by simp only [inner_add_right, real_inner_smul_right, q3]; ring
    have eW : ⟪p, c • X + d • Y + f • K⟫_ℝ ^ 2 = (c * ⟪p, X⟫_ℝ + (d * ⟪p, Y⟫_ℝ + f * ⟪p, K⟫_ℝ)) ^ 2 := by
      simp only [inner_add_right, real_inner_smul_right]; ring
    unfold low4
    rw [eZ, eW]
    have s : 0 ≤ ‖p‖ ^ 2 := by positivity
    rcases cov with k | k | k
    · rw [indicator_of_mem k]
      have : min (min (⟪p, X⟫_ℝ ^ 2) (⟪p, Y⟫_ℝ ^ 2)) (min (q3 p) ((c * ⟪p, X⟫_ℝ + (d * ⟪p, Y⟫_ℝ + f * ⟪p, K⟫_ℝ)) ^ 2)) ≤ q1 p :=
        le_min ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
      linarith [div_le_div_of_nonneg_right this s]
    · rw [indicator_of_mem k]
      linarith [div_le_div_of_nonneg_right ((min_le_left (min (⟪p, X⟫_ℝ ^ 2) (⟪p, Y⟫_ℝ ^ 2))
        (min (q3 p) ((c * ⟪p, X⟫_ℝ + (d * ⟪p, Y⟫_ℝ + f * ⟪p, K⟫_ℝ)) ^ 2))).trans (min_le_right _ _)) s]
    · rw [indicator_of_mem k]
      linarith [div_le_div_of_nonneg_right ((min_le_right (min (⟪p, X⟫_ℝ ^ 2) (⟪p, Y⟫_ℝ ^ 2))
        (min (q3 p) ((c * ⟪p, X⟫_ℝ + (d * ⟪p, Y⟫_ℝ + f * ⟪p, K⟫_ℝ)) ^ 2))).trans (min_le_left _ _)) s]
  have I2 : Integrable ((D Y X K).indicator fun p => ⟪p, Y⟫_ℝ ^ 2 / ‖p‖ ^ 2) dir := (quad_sq Y).int
  have I : Integrable (low4 X Y (a • X + b • Y + g • K) (c • X + d • Y + f • K)) dir :=
    (((quad_sq _).min (quad_sq _)).min ((quad_sq _).min (quad_sq _))).bound
  refine (integral_mono I (Q1.int.add (I2.add Q3.int)) le).trans ?_
  have s1 := integral_add (Q1.int (a := X) (b := Y) (c := K)) (I2.add (Q3.int (a := K) (b := X) (c := Y)))
  have s2 := integral_add I2 (Q3.int (a := K) (b := X) (c := Y))
  simp only [Pi.add_apply] at s1 s2 ⊢
  rw [s1, s2]
  have B2' : ∫ p, (D Y X K).indicator (fun p => ⟪p, Y⟫_ℝ ^ 2 / ‖p‖ ^ 2) p ∂dir = basisMean / 3 := B2
  have B3' : ∫ p, (D K X Y).indicator (fun p => q3 p / ‖p‖ ^ 2) p ∂dir = _ := B3
  have B1' : ∫ p, (D X Y K).indicator (fun p => q1 p / ‖p‖ ^ 2) p ∂dir ≤ _ := B1
  rw [B2', B3']
  have g2 : g ^ 2 = 1 - a ^ 2 - b ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_right hs hQ.le
  rw [g2]; linarith

end OddCycleMean
