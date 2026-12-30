import NoFourfold.Numbers
import TwoStarsOut.Orbit

/-!
# What a leaf saves (math-model 023, last section)

`a` a unit vector, `b`, `c` its two mates, `u j` further unit vectors orthogonal to `a`.  The lines `b`, `c`
cut the plane orthogonal to `a` into two quadrants (`b c > 0` and `b c < 0`).  Each quadrant with `n`
lines `u j` in it contributes at least `Mates.s n` to the share of the directions nearer to `a` than to `b`, `c`
and all `u j` (`side_ge`); a quadrant with exactly one line, at `cos² = 1/6` from `b`, contributes `hh`, which
is `0.0032…` more than `s 1` (`side_one`, `hh_ge`).
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace TwoStarsOut

open TriangleRules (E)
open StarBases PatternRule Polygon Mates

/-! ### Numbers -/

lemma cos_d : 0.1476346818497036 - 1 / 10 ^ 9 < Real.cos 1.42262 := by
  have h0 : 0.9999999396846394 ≤ Real.cos (142262 / 100000 / 2 ^ 12) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos; norm_num
  have h1 := Polygon.le_dbl (d := 0.9999997587385648) h0 (by norm_num) (by norm_num)
  have h2 := Polygon.le_dbl (d := 0.9999990349543756) h1 (by norm_num) (by norm_num)
  have h3 := Polygon.le_dbl (d := 0.9999961398193650) h2 (by norm_num) (by norm_num)
  have h4 := Polygon.le_dbl (d := 0.9999845593072619) h3 (by norm_num) (by norm_num)
  have h5 := Polygon.le_dbl (d := 0.9999382377058775) h4 (by norm_num) (by norm_num)
  have h6 := Polygon.le_dbl (d := 0.9997529584526719) h5 (by norm_num) (by norm_num)
  have h7 := Polygon.le_dbl (d := 0.9990119558697398) h6 (by norm_num) (by norm_num)
  have h8 := Polygon.le_dbl (d := 0.9960497759413658) h7 (by norm_num) (by norm_num)
  have h9 := Polygon.le_dbl (d := 0.9842303123056900) h8 (by norm_num) (by norm_num)
  have h10 := Polygon.le_dbl (d := 0.9374186153227121) h9 (by norm_num) (by norm_num)
  have h11 := Polygon.le_dbl (d := 0.7575073207071017) h10 (by norm_num) (by norm_num)
  have h12 := Polygon.le_dbl (d := 0.1476346818497036) h11 (by norm_num) (by norm_num)
  norm_num at h12 ⊢; linarith

lemma cos_e : 0.3846663393782869 - 1 / 10 ^ 9 < Real.cos 1.17595 := by
  have h0 : 0.9999999587876080 ≤ Real.cos (117595 / 100000 / 2 ^ 12) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos; norm_num
  have h1 := Polygon.le_dbl (d := 0.9999998351504353) h0 (by norm_num) (by norm_num)
  have h2 := Polygon.le_dbl (d := 0.9999993406017955) h1 (by norm_num) (by norm_num)
  have h3 := Polygon.le_dbl (d := 0.9999973624080516) h2 (by norm_num) (by norm_num)
  have h4 := Polygon.le_dbl (d := 0.9999894496461201) h3 (by norm_num) (by norm_num)
  have h5 := Polygon.le_dbl (d := 0.9999577988071003) h4 (by norm_num) (by norm_num)
  have h6 := Polygon.le_dbl (d := 0.9998311987902825) h5 (by norm_num) (by norm_num)
  have h7 := Polygon.le_dbl (d := 0.9993248521488268) h6 (by norm_num) (by norm_num)
  have h8 := Polygon.le_dbl (d := 0.9973003202445490) h7 (by norm_num) (by norm_num)
  have h9 := Polygon.le_dbl (d := 0.9892158575197599) h8 (by norm_num) (by norm_num)
  have h10 := Polygon.le_dbl (d := 0.9570960255371078) h9 (by norm_num) (by norm_num)
  have h11 := Polygon.le_dbl (d := 0.8320656041978562) h10 (by norm_num) (by norm_num)
  have h12 := Polygon.le_dbl (d := 0.3846663393782869) h11 (by norm_num) (by norm_num)
  norm_num at h12 ⊢; linarith


/-- The angle from `b`: `cos² = 1/6`. -/
noncomputable def t0 : ℝ := Real.arccos (1 / √6)

lemma six : (1 / √6 : ℝ) ^ 2 = 1 / 6 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma cos_t0 : Real.cos t0 = 1 / √6 := by
  have h : (0:ℝ) < 1 / √6 := by positivity
  exact Real.cos_arccos (by linarith) (by nlinarith [six])

lemma t0_pos : 0 < t0 := Real.arccos_pos.2 (by
  have h : (0:ℝ) < 1 / √6 := by positivity
  nlinarith [six])
lemma t0_lt : t0 < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 (by positivity)

lemma sin_t0 : 0 < Real.sin t0 := Real.sin_pos_of_pos_of_lt_pi t0_pos (by linarith [t0_lt, Real.pi_pos])
lemma sin_t0_sq : Real.sin t0 ^ 2 = 5 / 6 := by rw [Real.sin_sq, cos_t0, six]; norm_num

/-- The share of a quadrant that contains one line at `cos² = 1/6`. -/
noncomputable def hh : ℝ := f t0 + f (Real.pi / 2 - t0)

/-- True value `0.154358…`; `s 1 = 0.151114…`. -/
lemma hh_ge : 0.15422 ≤ hh := by
  have hπ := Real.pi_pos
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have c0 : (0.408248:ℝ) ≤ Real.cos t0 := by
    rw [cos_t0]; refine le_of_sq_le_sq ?_ (by positivity); rw [six]; norm_num
  have s0 : (0.912870:ℝ) ≤ Real.sin t0 := by
    refine le_of_sq_le_sq ?_ sin_t0.le; rw [sin_t0_sq]; norm_num
  have e1 : Real.sin (t0 / 2) ^ 2 = (1 - Real.cos t0) / 2 := by
    have := Real.cos_two_mul (t0 / 2)
    rw [show 2 * (t0 / 2) = t0 by ring] at this
    rw [Real.sin_sq]; linarith
  have e2 : Real.sin ((Real.pi / 2 - t0) / 2) ^ 2 = (1 - Real.sin t0) / 2 := by
    have := Real.cos_two_mul ((Real.pi / 2 - t0) / 2)
    rw [show 2 * ((Real.pi / 2 - t0) / 2) = Real.pi / 2 - t0 by ring, Real.cos_pi_div_two_sub] at this
    rw [Real.sin_sq]; linarith
  have f1 := NoFourfold.f_ge (w := t0 / 2) (θ := 1.17595) (NoFourfold.arccos_ge (by norm_num) (by linarith)
    (q := 0.38463) (by norm_num) (by rw [e1]; norm_num; linarith) (by linarith [cos_e]))
  have f2 := NoFourfold.f_ge (w := (Real.pi / 2 - t0) / 2) (θ := 1.42262)
    (NoFourfold.arccos_ge (by norm_num) (by linarith)
    (q := 0.1476) (by norm_num) (by rw [e2]; norm_num; linarith) (by linarith [cos_d]))
  rw [show 2 * (t0 / 2) = t0 by ring] at f1
  rw [show 2 * ((Real.pi / 2 - t0) / 2) = Real.pi / 2 - t0 by ring] at f2
  have k : t0 / Real.pi + (Real.pi / 2 - t0) / Real.pi = 1 / 2 := by field_simp; ring
  have m : (1.65422:ℝ) ≤ 2 / Real.pi * 1.17595 + 2 / Real.pi * 1.42262 := by
    rw [← mul_add, div_mul_eq_mul_div, le_div_iff₀ hπ]; norm_num; linarith
  unfold hh; linarith

lemma s1_ge : 0.1511 < s 1 := by rw [s_one]; linarith [number.2]

/-! ### One quadrant -/

/-- The part of the event "`a` nearer than `b`, `c` and `u j`, `j ∈ J`" on the side `b c > 0`. -/
def Side {ι : Type} [Countable ι] (a b c : E) (u : ι → E) (J : Finset ι) : Set E :=
  {p | 0 < ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ ∧ (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
    ∀ j ∈ J, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}

lemma measurable_Side {ι : Type} [Countable ι] (a b c : E) (u : ι → E) (J : Finset ι) :
    MeasurableSet (Side a b c u J) := by
  have : MeasurableSet {p : E | ∀ j ∈ J, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop)
  unfold Side
  simp only [ofPred_and]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))).inter this)

/-- A quadrant with the lines `J` in it: at least `s |J|`. -/
theorem side_ge {ι : Type} [Countable ι] {a b c : E} (h : Frame a b c) {u : ι → E} {J : Finset ι}
    (nu : ∀ j ∈ J, ‖u j‖ = 1) (au : ∀ j ∈ J, ⟪a, u j⟫_ℝ = 0)
    (hJ : ∀ j ∈ J, 0 ≤ ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) : s J.card ≤ sh (Side a b c u J) := by
  have nm : ∀ (t : Bool) (v : E), ‖v‖ = 1 → ‖sg t • v‖ = 1 := by
    intro t v hv; rw [norm_smul, hv]; cases t <;> norm_num [sg]
  let T : Bool × Bool → Set E := fun e => Quad (sg e.1 • a) (sg e.2 • b) (sg e.2 • c) u J
  have fr : ∀ e : Bool × Bool, Frame (sg e.1 • a) (sg e.2 • b) (sg e.2 • c) := by
    intro e
    refine ⟨nm _ _ h.na, nm _ _ h.nb, nm _ _ h.nc, ?_, ?_, ?_⟩ <;>
      simp [inner_smul_left, inner_smul_right, h.ab, h.ac, h.bc]
  have sqs : ∀ (t : Bool) (x : ℝ), (sg t * x) ^ 2 = x ^ 2 := fun t x => by
    linear_combination x ^ 2 * sg_sq t
  have low : ∀ e, s J.card / 4 ≤ sh (T e) := by
    intro e
    refine quad_ge (fr e) nu (fun j hj => by simp [inner_smul_left, au j hj]) ?_
    intro j hj
    simp only [inner_smul_right]
    have := hJ j hj
    linear_combination this - (⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) * sg_sq e.2
  have mT : ∀ e, MeasurableSet (T e) := by
    intro e
    have : MeasurableSet {p : E | ∀ j ∈ J, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, sg e.1 • a⟫_ℝ ^ 2} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (by fun_prop) (by fun_prop)
    simp only [T, Quad]
    simp only [ofPred_and]
    exact ((measurable_side _).inter ((measurable_side _).inter (measurable_side _))).inter
      (((measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))).inter this)
  have sgn : ∀ (s t : Bool) (x : ℝ), 0 < sg s * x → 0 < sg t * x → s = t := by
    intro s t x h1 h2
    cases s <;> cases t <;> simp only [sg] at h1 h2 ⊢ <;> norm_num at h1 h2 <;> linarith
  have dT : Pairwise (Function.onFun Disjoint T) := by
    intro e e' hne
    refine disjoint_left.2 fun p h1 h2 => hne ?_
    obtain ⟨⟨a1, a2, -⟩, -⟩ := h1
    obtain ⟨⟨b1, b2, -⟩, -⟩ := h2
    simp only [inner_smul_right] at a1 a2 b1 b2
    exact Prod.ext (sgn _ _ _ a1 b1) (sgn _ _ _ a2 b2)
  have sub : (⋃ e, T e) ⊆ Side a b c u J := by
    intro p hp
    obtain ⟨e, ⟨-, a2, a3⟩, ⟨b1, b2⟩, hj⟩ := mem_iUnion.1 hp
    simp only [inner_smul_right, sqs] at a2 a3 b1 b2 hj
    refine ⟨?_, ⟨b1, b2⟩, hj⟩
    have := mul_pos a2 a3
    linear_combination this + (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) * sg_sq e.2
  refine le_trans ?_ (sh_mono sub)
  have hsum : sh (⋃ e, T e) = ∑ e, sh (T e) := by
    unfold sh
    rw [measureReal_iUnion_fintype dT mT, Finset.sum_div]
  rw [hsum]
  refine le_trans ?_ (Finset.sum_le_sum fun e _ => low e)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  push_cast; linarith

/-- A quadrant with one line, at `cos² = 1/6` from `b`: at least `hh`. -/
theorem side_one {ι : Type} [Countable ι] {a b c : E} (h : Frame a b c) {u : ι → E} {j : ι} (nu : ‖u j‖ = 1)
    (au : ⟪a, u j⟫_ℝ = 0) (hj : 0 ≤ ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) (h6 : ⟪u j, b⟫_ℝ ^ 2 = 1 / 6) :
    hh ≤ sh (Side a b c u {j}) := by
  have hπ := Real.pi_pos
  have l0 := t0_pos; have l1 := t0_lt
  have co := cos_t0; have co2 := six; rw [← co] at co2
  have si := sin_t0; have si2 := sin_t0_sq
  have cp : 0 < Real.cos t0 := by rw [co]; positivity
  have ua : ⟪u j, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact au
  have n1 : ⟪u j, c⟫_ℝ ^ 2 = 5 / 6 := by
    have := h.norm_sq (u j)
    rw [nu, ua, h6] at this; linarith
  have pr : ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ = Real.cos t0 * Real.sin t0 := by
    refine (pow_left_inj₀ hj (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, h6, n1, co2, si2]
  have line : ∀ p : E, ⟪p, u j⟫_ℝ ^ 2 = ⟪p, at' b c t0⟫_ℝ ^ 2 := fun p => by
    rw [norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p (u j), ua, inner_at]
    linear_combination ⟪p, b⟫_ℝ ^ 2 * (h6 - co2) + ⟪p, c⟫_ℝ ^ 2 * (n1 - si2) +
      2 * ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ * pr
  have a0 : ∀ p : E, ⟪p, at' b c 0⟫_ℝ = ⟪p, b⟫_ℝ := fun p => by rw [inner_at]; simp
  have a1 : ∀ p : E, ⟪p, at' b c (Real.pi / 2)⟫_ℝ = ⟪p, c⟫_ℝ := fun p => by rw [inner_at]; simp
  have a2 : ∀ p : E, ⟪p, at' b c Real.pi⟫_ℝ ^ 2 = ⟪p, b⟫_ℝ ^ 2 := fun p => by rw [inner_at]; simp
  have b0 : ∀ p : E, p ∈ Between b c 0 t0 →
      ⟪p, c⟫_ℝ * (-(Real.sin t0 * ⟪p, b⟫_ℝ) + Real.cos t0 * ⟪p, c⟫_ℝ) < 0 := fun p hp => by
    have := hp
    simp only [Between, mem_ofPred_eq] at this
    rw [zero_add, a1, inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at this
    linarith
  have b1 : ∀ p : E, p ∈ Between b c t0 (Real.pi / 2) →
      0 < ⟪p, b⟫_ℝ * (-(Real.sin t0 * ⟪p, b⟫_ℝ) + Real.cos t0 * ⟪p, c⟫_ℝ) := fun p hp => by
    have := hp
    simp only [Between, mem_ofPred_eq] at this
    rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, inner_at, inner_at,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi, Real.sin_pi] at this
    linarith
  have sub : Mates.Part a b c 0 t0 ∪ Mates.Part a b c t0 (Real.pi / 2) ⊆ Side a b c u {j} := by
    rintro p (⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩)
    · have far := far_line (v := Real.pi / 2) l0 (by linarith) l1.le (by linarith) hb h1 h2
      rw [a1] at far; rw [a0] at h1
      refine ⟨?_, ⟨h1, far⟩, fun i hi => by rw [Finset.mem_singleton.1 hi, line]; exact h2⟩
      have := b0 p hb
      by_contra hn
      nlinarith [mul_nonneg cp.le (sq_nonneg ⟪p, c⟫_ℝ), mul_nonneg si.le (neg_nonneg.2 (not_lt.1 hn))]
    · have far := far_line (v := Real.pi) l1 (by linarith) (by linarith) (by linarith) hb h1 h2
      rw [a2] at far; rw [a1] at h2
      refine ⟨?_, ⟨far, h2⟩, fun i hi => by rw [Finset.mem_singleton.1 hi, line]; exact h1⟩
      have := b1 p hb
      by_contra hn
      nlinarith [mul_nonneg si.le (sq_nonneg ⟪p, b⟫_ℝ), mul_nonneg cp.le (neg_nonneg.2 (not_lt.1 hn))]
  have mP : MeasurableSet (Mates.Part a b c t0 (Real.pi / 2)) := by
    unfold Mates.Part
    rw [ofPred_and, ofPred_and]
    exact (measurable_Between _ _ _ _).inter ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop)))
  have dis : Disjoint (Mates.Part a b c 0 t0) (Mates.Part a b c t0 (Real.pi / 2)) := by
    refine disjoint_left.2 fun p h1 h2 => ?_
    have q1 := b0 p h1.1; have q2 := b1 p h2.1
    have q3 := (sub (Or.inl h1)).1
    generalize -(Real.sin t0 * ⟪p, b⟫_ℝ) + Real.cos t0 * ⟪p, c⟫_ℝ = X at *
    have := mul_neg_of_neg_of_pos q1 q2
    nlinarith [mul_nonneg q3.le (sq_nonneg X)]
  have := sh_mono sub
  rw [sh_union dis mP, sh_part h l0 (by linarith), sh_part h l1 (by linarith), sub_zero] at this
  exact this

/-- A line of the other quadrant is not needed. -/
lemma other {a b c p u : E} (h : Frame a b c) (nu : ‖u‖ = 1) (au : ⟪a, u⟫_ℝ = 0)
    (hp : 0 < ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) (hu : ⟪u, b⟫_ℝ * ⟪u, c⟫_ℝ ≤ 0)
    (b1 : ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) (b2 : ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) :
    ⟪p, u⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 := by
  have ua : ⟪u, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact au
  have n1 : ⟪u, b⟫_ℝ ^ 2 + ⟪u, c⟫_ℝ ^ 2 = 1 := by
    have := h.norm_sq u
    rw [nu, ua] at this; linarith
  rw [norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p u, ua]
  have x := mul_nonpos_of_nonneg_of_nonpos hp.le hu
  generalize ⟪p, a⟫_ℝ = X at *
  generalize ⟪p, b⟫_ℝ = Y at *
  generalize ⟪p, c⟫_ℝ = Z at *
  generalize ⟪u, b⟫_ℝ = β at *
  generalize ⟪u, c⟫_ℝ = γ at *
  have k1 : (X * 0 + Y * β + Z * γ) ^ 2 ≤ Y ^ 2 * β ^ 2 + Z ^ 2 * γ ^ 2 := by nlinarith
  by_cases hβ : β = 0
  · subst hβ; have : γ ^ 2 = 1 := by linarith
    rw [this] at k1; linarith
  · have : 0 < β ^ 2 := by positivity
    nlinarith [mul_pos this (sub_pos.2 b1), mul_nonneg (sq_nonneg γ) (sub_pos.2 b2).le]

/-- **The two quadrants**: `J` the lines on the side `b c ≥ 0`, `K` the others. -/
theorem two_sides {ι : Type} [Countable ι] {a b c : E} (h : Frame a b c) {u : ι → E} {N J K : Finset ι}
    (nu : ∀ j ∈ N, ‖u j‖ = 1) (au : ∀ j ∈ N, ⟪a, u j⟫_ℝ = 0) (hN : ∀ j ∈ N, j ∈ J ∨ j ∈ K)
    (hJ : ∀ j ∈ J, 0 ≤ ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ) (hK : ∀ j ∈ K, ⟪u j, b⟫_ℝ * ⟪u j, c⟫_ℝ ≤ 0) :
    sh (Side a b c u J) + sh (Side a b (-c) u K) ≤
      sh {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
        ∀ j ∈ N, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
  rw [← sh_union ?_ (measurable_Side _ _ _ _ _)]
  · refine sh_mono ?_
    have h' : Frame a b (-c) := ⟨h.na, h.nb, by rw [norm_neg]; exact h.nc, h.ab,
      by rw [inner_neg_right, h.ac, neg_zero], by rw [inner_neg_right, h.bc, neg_zero]⟩
    rintro p (⟨h1, ⟨h2, h3⟩, h4⟩ | ⟨h1, ⟨h2, h3⟩, h4⟩)
    · refine ⟨⟨h2, h3⟩, fun j hj => ?_⟩
      rcases hN j hj with hj' | hj'
      · exact h4 j hj'
      · exact other h (nu j hj) (au j hj) h1 (hK j hj') h2 h3
    · refine ⟨⟨h2, by rw [inner_neg_right, neg_sq] at h3; exact h3⟩, fun j hj => ?_⟩
      rcases hN j hj with hj' | hj'
      · exact other h' (nu j hj) (au j hj) h1 (by rw [inner_neg_right]; linarith [hJ j hj']) h2 h3
      · exact h4 j hj'
  · refine disjoint_left.2 fun p h1 h2 => ?_
    have := h1.1; have := h2.1
    rw [inner_neg_right] at this; linarith

end TwoStarsOut
