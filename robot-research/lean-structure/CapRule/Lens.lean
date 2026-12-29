import CapRule.Areas
import Polygon.Sector

/-!
# The share near two rays

`sh_tri_le`: the other half of Girard's theorem.  `segment`: what a great circle cuts off from a cap =
sector of the cap minus a triangle.  `lens`: two such segments, and the opposite ones.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace CapRule

open TriangleRules (E)
open StarBases PatternRule Polygon

lemma measurable_and {α : Type*} [MeasurableSpace α] {f f' g g' : α → ℝ} (h1 : Measurable f)
    (h2 : Measurable f') (h3 : Measurable g) (h4 : Measurable g') :
    MeasurableSet {x | f x < f' x ∧ g x < g' x} := by
  rw [ofPred_and]; exact (measurableSet_lt h1 h2).inter (measurableSet_lt h3 h4)

lemma sh_half (v : E) : sh {p | 0 < ⟪p, v⟫_ℝ} ≤ 1 / 2 := by
  have e : sh {p | ⟪p, v⟫_ℝ < 0} = sh {p | 0 < ⟪p, v⟫_ℝ} := by
    rw [← sh_neg {p | 0 < ⟪p, v⟫_ℝ}]; congr 1; ext p; simp
  have h := sh_mono (subset_univ ({p : E | 0 < ⟪p, v⟫_ℝ} ∪ {p | ⟪p, v⟫_ℝ < 0}))
  have d : Disjoint {p : E | 0 < ⟪p, v⟫_ℝ} {p | ⟪p, v⟫_ℝ < 0} :=
    disjoint_left.2 fun p h h' => lt_asymm (show 0 < ⟪p, v⟫_ℝ from h) h'
  rw [sh_univ, sh_union d (measurable_side' v), e] at h
  linarith

/-- A lune with a third condition on both sides: `{+,+}` and the lune `{+,-}` fit into a half. -/
lemma lune_add {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (uv : |⟪u, v⟫_ℝ| < 1) {A B : Set E}
    (hB : MeasurableSet B) (hd : Disjoint A B) (hA : ∀ p ∈ A, 0 < ⟪p, u⟫_ℝ ∧ 0 < ⟪p, v⟫_ℝ)
    (hB' : ∀ p ∈ B, 0 < ⟪p, u⟫_ℝ ∧ 0 < ⟪p, v⟫_ℝ) :
    sh A + sh B + Real.arccos ⟪u, v⟫_ℝ / (2 * Real.pi) ≤ 1 / 2 := by
  have m : MeasurableSet {p : E | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0} :=
    measurable_and (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  rw [← sh_lune hu hv (abs_lt.1 uv).1 (abs_lt.1 uv).2, ← sh_union hd hB, ← sh_union _ m]
  · refine (sh_mono ?_).trans (sh_half u)
    rintro p ((h | h) | h)
    exacts [(hA p h).1, (hB' p h).1, h.1]
  · refine disjoint_left.2 fun p h h' => ?_
    rcases h with h | h
    exacts [lt_asymm (hA p h).2 h'.2, lt_asymm (hB' p h).2 h'.2]

/-- **Girard, the other half**: the triangle has at most the share `1/2 - (sum of the angles)/(4π)`. -/
lemma sh_tri_le {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (uv : |⟪u, v⟫_ℝ| < 1) (uw : |⟪u, w⟫_ℝ| < 1) (vw : |⟪v, w⟫_ℝ| < 1) :
    sh {p | 0 < ⟪p, u⟫_ℝ ∧ 0 < ⟪p, v⟫_ℝ ∧ 0 < ⟪p, w⟫_ℝ} ≤
      1 / 2 - (Real.arccos ⟪u, v⟫_ℝ + Real.arccos ⟪u, w⟫_ℝ + Real.arccos ⟪v, w⟫_ℝ) / (4 * Real.pi) := by
  have n0 : ∀ v : E, ‖v‖ = 1 → v ≠ 0 := fun v h => by rintro rfl; simp at h
  have hp := sh_pos (n0 u hu)
  set A := {p : E | 0 < ⟪p, u⟫_ℝ ∧ 0 < ⟪p, v⟫_ℝ ∧ 0 < ⟪p, w⟫_ℝ}
  set M1 := {p : E | 0 < ⟪p, u⟫_ℝ ∧ 0 < ⟪p, v⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0}
  set M2 := {p : E | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0 ∧ 0 < ⟪p, w⟫_ℝ}
  set M3 := {p : E | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0 ∧ ⟪p, w⟫_ℝ < 0} with hM3
  set M4 := {p : E | ⟪p, u⟫_ℝ < 0 ∧ 0 < ⟪p, v⟫_ℝ ∧ 0 < ⟪p, w⟫_ℝ} with hM4
  have m1 : MeasurableSet M1 := (measurable_side u).inter ((measurable_side v).inter (measurable_side' w))
  have m2 : MeasurableSet M2 := (measurable_side u).inter ((measurable_side' v).inter (measurable_side w))
  have m4 : MeasurableSet M4 := (measurable_side' u).inter ((measurable_side v).inter (measurable_side w))
  have e : sh M3 = sh M4 := by
    rw [← sh_neg M4]; congr 1; ext p; simp [hM3, hM4]
  have cover : {p : E | 0 < ⟪p, u⟫_ℝ} ⊆
      ((((A ∪ M1) ∪ M2) ∪ M3) ∪ {p | ⟪p, v⟫_ℝ = 0}) ∪ {p | ⟪p, w⟫_ℝ = 0} := by
    intro p hp
    have hp : 0 < ⟪p, u⟫_ℝ := hp
    rcases lt_trichotomy ⟪p, v⟫_ℝ 0 with h | h | h
    · rcases lt_trichotomy ⟪p, w⟫_ℝ 0 with h' | h' | h'
      · exact Or.inl (Or.inl (Or.inr ⟨hp, h, h'⟩))
      · exact Or.inr h'
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h, h'⟩)))
    · exact Or.inl (Or.inr h)
    · rcases lt_trichotomy ⟪p, w⟫_ℝ 0 with h' | h' | h'
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h, h'⟩))))
      · exact Or.inr h'
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, h, h'⟩))))
  have c0 := sh_mono cover
  have c1 := sh_union_le ((((A ∪ M1) ∪ M2) ∪ M3) ∪ {p | ⟪p, v⟫_ℝ = 0}) {p | ⟪p, w⟫_ℝ = 0}
  have c2 := sh_union_le (((A ∪ M1) ∪ M2) ∪ M3) {p | ⟪p, v⟫_ℝ = 0}
  have c3 := sh_union_le ((A ∪ M1) ∪ M2) M3
  have c4 := sh_union_le (A ∪ M1) M2
  have c5 := sh_union_le A M1
  rw [sh_plane (n0 w hw)] at c1
  rw [sh_plane (n0 v hv)] at c2
  have l1 := lune_add hu hv uv (A := A) m1 (disjoint_left.2 fun p h h' => lt_asymm h.2.2 h'.2.2)
    (fun p h => ⟨h.1, h.2.1⟩) fun p h => ⟨h.1, h.2.1⟩
  have l2 := lune_add hu hw uw (A := A) m2 (disjoint_left.2 fun p h h' => lt_asymm h.2.1 h'.2.1)
    (fun p h => ⟨h.1, h.2.2⟩) fun p h => ⟨h.1, h.2.2⟩
  have l3 := lune_add hv hw vw (A := A) m4 (disjoint_left.2 fun p h h' => lt_asymm h.1 h'.1)
    (fun p h => ⟨h.2.1, h.2.2⟩) fun p h => ⟨h.2.1, h.2.2⟩
  have e' : (Real.arccos ⟪u, v⟫_ℝ + Real.arccos ⟪u, w⟫_ℝ + Real.arccos ⟪v, w⟫_ℝ) / (4 * Real.pi)
      = (Real.arccos ⟪u, v⟫_ℝ / (2 * Real.pi) + Real.arccos ⟪u, w⟫_ℝ / (2 * Real.pi)
        + Real.arccos ⟪v, w⟫_ℝ / (2 * Real.pi)) / 2 := by ring
  rw [e']; linarith

/-- One side of the cap of `a`. -/
def Side (a : E) : Set E := {p | 0 < ⟪p, a⟫_ℝ ∧ 1 / 2 * ‖p‖ ^ 2 < ⟪p, a⟫_ℝ ^ 2}

lemma measurable_Side (a : E) : MeasurableSet (Side a) :=
  measurable_and (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

lemma sh_Side {a : E} (ha : ‖a‖ = 1) : sh (Side a) = (1 - c45) / 2 := by
  have n0 : a ≠ 0 := by rintro rfl; simp at ha
  have m : MeasurableSet {p : E | -p ∈ Side a} := measurable_neg (measurable_Side a)
  have e : cap a = Side a ∪ {p | -p ∈ Side a} := by
    ext p
    rw [cap_unit ha]
    simp only [Side, mem_union, mem_ofPred_eq, inner_neg_left, norm_neg, neg_sq, neg_pos]
    constructor
    · intro h
      rcases lt_trichotomy ⟪p, a⟫_ℝ 0 with h' | h' | h'
      · exact Or.inr ⟨h', h⟩
      · rw [h'] at h; nlinarith [sq_nonneg ‖p‖]
      · exact Or.inl ⟨h', h⟩
    · rintro (h | h) <;> exact h.2
  have h := sh_cap n0
  rw [e, sh_union _ m, sh_neg] at h
  · linarith
  · refine disjoint_left.2 fun p h h' => ?_
    have := h'.1; rw [inner_neg_left] at this; linarith [h.1]

/-- The triangle between the pole `a` of a cap and the great circle `p_b = t p_a`. -/
lemma triangle {a b d : E} (h : Frame a b d) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    sh {p | ⟪p, b⟫_ℝ < t * ⟪p, a⟫_ℝ ∧ |⟪p, d⟫_ℝ| * t < ⟪p, b⟫_ℝ * √(1 - t ^ 2)} =
      -1 / 4 + Real.arccos (√(1 - t ^ 2) / √(1 + t ^ 2)) / (2 * Real.pi) +
        Real.arccos t / (2 * Real.pi) := by
  have hπ := Real.pi_pos
  have aa := inner_self_one h.na
  have bb := inner_self_one h.nb
  have dd := inner_self_one h.nc
  have ab := h.ab
  have ad := h.ac
  have bd := h.bc
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have db : ⟪d, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bd
  have t2 : 0 < 1 - t ^ 2 := by nlinarith
  have s2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt t2.le
  have s0 : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 t2
  have r2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have r0 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  set s := √(1 - t ^ 2)
  set R := √(1 + t ^ 2)
  have q0 : 0 < R⁻¹ := by positivity
  have q2 : R⁻¹ ^ 2 * (1 + t ^ 2) = 1 := by rw [← r2]; field_simp
  have i1 : ⟪R⁻¹ • (t • a - b), s • b + t • d⟫_ℝ = -(s / R) := by
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right, bb, ab, ad,
      bd, conj_trivial, div_eq_mul_inv]; ring
  have i2 : ⟪R⁻¹ • (t • a - b), s • b - t • d⟫_ℝ = -(s / R) := by
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, bb, ab, ad,
      bd, conj_trivial, div_eq_mul_inv]; ring
  have i3 : ⟪s • b + t • d, s • b - t • d⟫_ℝ = -Real.cos (2 * Real.arccos t) := by
    rw [Real.cos_two_mul, Real.cos_arccos (by linarith) t1.le]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, bb, dd, bd, db,
      conj_trivial]; linear_combination s2
  have a0 : 0 < Real.arccos t := Real.arccos_pos.2 t1
  have a1 : Real.arccos t < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 t0
  have a2 : Real.arccos (-Real.cos (2 * Real.arccos t)) = Real.pi - 2 * Real.arccos t := by
    rw [Real.arccos_neg, Real.arccos_cos (by linarith) (by linarith)]
  have b1 : |-(s / R)| < 1 := by
    rw [abs_neg, abs_of_pos (by positivity), div_lt_one r0]; nlinarith
  have b3 : |-Real.cos (2 * Real.arccos t)| < 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos (by linarith) t1.le, abs_lt]; constructor <;> nlinarith
  have n1 : ‖R⁻¹ • (t • a - b)‖ = 1 := norm_one (by
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, aa, bb, ab,
      ba, conj_trivial]; linear_combination q2)
  have n2 : ‖s • b + t • d‖ = 1 := norm_one (by
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, bb, dd, bd,
      db, conj_trivial]; linear_combination s2)
  have n3 : ‖s • b - t • d‖ = 1 := norm_one (by
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, bb, dd, bd,
      db, conj_trivial]; linear_combination s2)
  have l := sh_tri n1 n2 n3 (by rw [i1]; exact b1) (by rw [i2]; exact b1) (by rw [i3]; exact b3)
  have u := sh_tri_le n1 n2 n3 (by rw [i1]; exact b1) (by rw [i2]; exact b1) (by rw [i3]; exact b3)
  have k := le_antisymm u l
  rw [i1, i2, i3, a2, Real.arccos_neg] at k
  have e : {p : E | ⟪p, b⟫_ℝ < t * ⟪p, a⟫_ℝ ∧ |⟪p, d⟫_ℝ| * t < ⟪p, b⟫_ℝ * s} =
      {p | 0 < ⟪p, R⁻¹ • (t • a - b)⟫_ℝ ∧ 0 < ⟪p, s • b + t • d⟫_ℝ ∧ 0 < ⟪p, s • b - t • d⟫_ℝ} := by
    ext p
    simp only [mem_ofPred_eq, inner_smul_right, inner_sub_right, inner_add_right]
    rw [mul_pos_iff_of_pos_left q0, show |⟪p, d⟫_ℝ| * t = |⟪p, d⟫_ℝ * t| by
      rw [abs_mul, abs_of_pos t0], abs_lt]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  rw [e, k]; field_simp; ring

/-- **A segment of a cap**: the part of one side of the cap of `a` beyond the great circle
`p_b = t p_a`. -/
lemma segment {a b d : E} (h : Frame a b d) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    sh {p | p ∈ Side a ∧ t * ⟪p, a⟫_ℝ < ⟪p, b⟫_ℝ} =
      1 / 4 - c45 * Real.arccos t / (2 * Real.pi)
        - Real.arccos (√(1 - t ^ 2) / √(1 + t ^ 2)) / (2 * Real.pi) := by
  have hπ := Real.pi_pos
  have t2 : 0 < 1 - t ^ 2 := by nlinarith
  have s2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt t2.le
  have s0 : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 t2
  have tri := triangle h t0 t1
  have sec := sh_sector h (D := {x | 0 < x.1 ∧ x.2 ^ 2 < x.1 ^ 2})
    (measurable_and (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (Real.arccos_nonneg t) (Real.arccos_le_pi_div_two.2 t0.le)
  rw [Real.cos_arccos (by linarith) t1.le, Real.sin_arccos] at sec
  set s := √(1 - t ^ 2)
  have eS : ∀ p : E, p ∈ Side a ↔ 0 < ⟪p, a⟫_ℝ ∧ ⟪p, b⟫_ℝ ^ 2 + ⟪p, d⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 := by
    intro p
    simp only [Side, mem_ofPred_eq, h.norm_sq p]
    refine and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith
  have e : ∀ p : E, ((⟪p, a⟫_ℝ, √(⟪p, b⟫_ℝ ^ 2 + ⟪p, d⟫_ℝ ^ 2)) : ℝ × ℝ) ∈
      {x : ℝ × ℝ | 0 < x.1 ∧ x.2 ^ 2 < x.1 ^ 2} ↔ p ∈ Side a := by
    intro p
    simp only [mem_ofPred_eq]
    rw [Real.sq_sqrt (by positivity), eS]
  simp only [e, ofPred_mem_eq, sh_Side h.na] at sec
  set S := {p : E | p ∈ Side a ∧ t * ⟪p, a⟫_ℝ < ⟪p, b⟫_ℝ}
  set T := {p : E | ⟪p, b⟫_ℝ < t * ⟪p, a⟫_ℝ ∧ |⟪p, d⟫_ℝ| * t < ⟪p, b⟫_ℝ * s}
  set W := {p : E | p ∈ Side a ∧ |⟪p, d⟫_ℝ| * t < ⟪p, b⟫_ℝ * s}
  have mT : MeasurableSet T := 
    measurable_and (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have d1 : Disjoint S T := disjoint_left.2 fun p h h' => lt_asymm h.2 h'.1
  have sub : S ∪ T ⊆ W := by
    rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨h1, ?_⟩
      obtain ⟨h3, h4⟩ := (eS p).1 h1
      have h5 : 0 < t * ⟪p, a⟫_ℝ := mul_pos t0 h3
      have h6 : (t * ⟪p, a⟫_ℝ) ^ 2 < ⟪p, b⟫_ℝ ^ 2 := by nlinarith
      have h7 := mul_lt_mul_of_pos_left h4 (pow_pos t0 2)
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (h5.trans h2).le s0.le) ?_
      rw [mul_pow, mul_pow, sq_abs, s2]; nlinarith
    · refine ⟨(eS p).2 ?_, h2⟩
      have h3 : 0 < ⟪p, b⟫_ℝ := by
        have : 0 < ⟪p, b⟫_ℝ * s := lt_of_le_of_lt (by positivity) h2
        exact (pos_iff_pos_of_mul_pos this).2 s0
      have h4 : 0 < ⟪p, a⟫_ℝ := by
        by_contra h; push Not at h; nlinarith
      refine ⟨h4, ?_⟩
      have h5 : ⟪p, b⟫_ℝ ^ 2 < (t * ⟪p, a⟫_ℝ) ^ 2 := by nlinarith
      have h6 : (|⟪p, d⟫_ℝ| * t) ^ 2 < (⟪p, b⟫_ℝ * s) ^ 2 :=
        pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
      rw [mul_pow, mul_pow, sq_abs, s2] at h6
      refine lt_of_mul_lt_mul_left (a := t ^ 2) ?_ (sq_nonneg t)
      nlinarith
  have n : b - t • a ≠ 0 := by
    intro h0
    have := congrArg (fun z => ⟪b, z⟫_ℝ) h0
    have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
    simp only [inner_sub_right, inner_smul_right, ba, inner_self_one h.nb, inner_zero_right] at this
    norm_num at this
  have cov : W ⊆ (S ∪ T) ∪ {p | ⟪p, b - t • a⟫_ℝ = 0} := by
    rintro p ⟨h1, h2⟩
    rcases lt_trichotomy (t * ⟪p, a⟫_ℝ) ⟪p, b⟫_ℝ with h | h | h
    · exact Or.inl (Or.inl ⟨h1, h⟩)
    · exact Or.inr (by simp only [mem_ofPred_eq, inner_sub_right, inner_smul_right]; linarith)
    · exact Or.inl (Or.inr ⟨h, h2⟩)
  have c1 := sh_mono sub
  have c2 := (sh_mono cov).trans (sh_union_le _ _)
  rw [sh_union d1 mT] at c1 c2
  rw [sh_plane n] at c2
  have : sh S = sh W - sh T := by linarith
  rw [this, sec, tri]; field_simp; ring

/-- The segment in terms of two unit vectors at the angle `θ`. -/
lemma segment_angle {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < Real.pi / 2) (hvw : ⟪v, w⟫_ℝ = Real.cos θ) :
    sh {p | p ∈ Side w ∧ ⟪p, w⟫_ℝ < ⟪p, v⟫_ℝ} = q θ / 4 := by
  have hπ := Real.pi_pos
  have vv := inner_self_one hv
  have ww := inner_self_one hw
  have wv : ⟪w, v⟫_ℝ = Real.cos θ := by rw [real_inner_comm]; exact hvw
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have sq := Real.sin_sq_add_cos_sq θ
  have hsi : (Real.sin θ)⁻¹ * Real.sin θ = 1 := by field_simp
  set b := (Real.sin θ)⁻¹ • (v - Real.cos θ • w) with hb
  have nb : ‖b‖ = 1 := norm_one (by
    rw [hb]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, vv, ww, hvw, wv,
      conj_trivial]
    linear_combination ((Real.sin θ)⁻¹ * Real.sin θ + 1) * hsi - (Real.sin θ)⁻¹ ^ 2 * sq)
  have wb : ⟪w, b⟫_ℝ = 0 := by
    rw [hb]; simp only [inner_smul_right, inner_sub_right, ww, wv]; ring
  obtain ⟨d, fr⟩ := exists_third hw nb wb
  have fr' : Frame w b d := ⟨hw, nb, fr.na, wb, by rw [real_inner_comm]; exact fr.ab,
    by rw [real_inner_comm]; exact fr.ac⟩
  have S0 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have C0 : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have SC := Real.sin_sq_add_cos_sq (θ / 2)
  have e1 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have e2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, mul_div_cancel_left₀ _ two_ne_zero]; linarith
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have t0 : 0 < Real.tan (θ / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have t1 : Real.tan (θ / 2) < 1 := by
    rw [Real.tan_eq_sin_div_cos, div_lt_one C0]; nlinarith
  have key := segment fr' t0 t1
  have es : {p : E | p ∈ Side w ∧ ⟪p, w⟫_ℝ < ⟪p, v⟫_ℝ} =
      {p | p ∈ Side w ∧ Real.tan (θ / 2) * ⟪p, w⟫_ℝ < ⟪p, b⟫_ℝ} := by
    ext p
    refine and_congr_right fun _ => ?_
    have ev : ⟪p, v⟫_ℝ = Real.cos θ * ⟪p, w⟫_ℝ + Real.sin θ * ⟪p, b⟫_ℝ := by
      rw [hb]; simp only [inner_smul_right, inner_sub_right]
      linear_combination (-(⟪p, v⟫_ℝ - Real.cos θ * ⟪p, w⟫_ℝ)) * hsi
    rw [ev, Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, div_lt_iff₀ C0, e1, e2]
    refine Iff.trans ?_ (mul_lt_mul_iff_right₀ (show 0 < 2 * Real.sin (θ / 2) by positivity))
    constructor <;> intro h <;> linarith
  have ey : √(1 - Real.tan (θ / 2) ^ 2) / √(1 + Real.tan (θ / 2) ^ 2) =
      Real.cos (Real.arcsin (√2 * Real.sin (θ / 2))) := by
    rw [Real.cos_arcsin, ← Real.sqrt_div' _ (by positivity)]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination (2 * Real.sin (θ / 2) ^ 2) * SC
  rw [es, key, ey, Real.arccos_cos (Real.arcsin_nonneg.2 (by positivity))
    ((Real.arcsin_le_pi_div_two _).trans (by linarith))]
  have e3 : c45 = √2 / 2 := by
    unfold c45; rw [Real.sqrt_div (by norm_num), Real.sqrt_one, div_eq_div_iff (by positivity) two_ne_zero,
      Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [e3]; unfold q; field_simp; ring

/-- The lens, for unit vectors at an angle strictly between 0 and 90 degrees. -/
lemma lens_unit {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < Real.pi / 2) (hvw : ⟪v, w⟫_ℝ = Real.cos θ) : sh (cap v ∩ cap w) = q θ := by
  have wv : ⟪w, v⟫_ℝ = Real.cos θ := by rw [real_inner_comm]; exact hvw
  have s1 := segment_angle hv hw h0 h1 hvw
  have s2 := segment_angle hw hv h0 h1 wv
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have c1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1.le h0
  set S1 := {p : E | p ∈ Side w ∧ ⟪p, w⟫_ℝ < ⟪p, v⟫_ℝ}
  set S2 := {p : E | p ∈ Side v ∧ ⟪p, v⟫_ℝ < ⟪p, w⟫_ℝ}
  have m2 : MeasurableSet S2 :=
    (measurable_Side v).inter (measurableSet_lt (by fun_prop) (by fun_prop) : MeasurableSet {p : E | ⟪p, v⟫_ℝ < ⟪p, w⟫_ℝ})
  have mX : MeasurableSet (Side v ∩ Side w) := (measurable_Side v).inter (measurable_Side w)
  have n : v - w ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h, inner_self_one hw] at hvw; linarith
  have X : sh (Side v ∩ Side w) = q θ / 2 := by
    have d : Disjoint S1 S2 := disjoint_left.2 fun p h h' => lt_asymm h.2 h'.2
    have sub : S1 ∪ S2 ⊆ Side v ∩ Side w := by
      rintro p (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1.trans h3, h2.trans (by nlinarith)⟩, h1, h2⟩
      · exact ⟨⟨h1, h2⟩, h1.trans h3, h2.trans (by nlinarith)⟩
    have cov : Side v ∩ Side w ⊆ (S1 ∪ S2) ∪ {p | ⟪p, v - w⟫_ℝ = 0} := by
      rintro p ⟨h1, h2⟩
      rcases lt_trichotomy ⟪p, w⟫_ℝ ⟪p, v⟫_ℝ with h | h | h
      · exact Or.inl (Or.inl ⟨h2, h⟩)
      · exact Or.inr (by simp only [mem_ofPred_eq, inner_sub_right]; linarith)
      · exact Or.inl (Or.inr ⟨h1, h⟩)
    have c1 := sh_mono sub
    have c2 := (sh_mono cov).trans (sh_union_le _ _)
    rw [sh_union d m2] at c1 c2
    rw [sh_plane n] at c2
    linarith
  have e : cap v ∩ cap w = (Side v ∩ Side w) ∪ {p | -p ∈ Side v ∩ Side w} := by
    ext p
    rw [cap_unit hv, cap_unit hw]
    simp only [Side, mem_union, mem_inter_iff, mem_ofPred_eq, inner_neg_left, norm_neg, neg_sq,
      neg_pos]
    constructor
    · rintro ⟨hx, hy⟩
      have hb := real_inner_self_nonneg (x := p - ⟪p, v⟫_ℝ • v - ⟪p, w⟫_ℝ • w)
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
        inner_self_one hv, inner_self_one hw, hvw, wv, real_inner_comm p v, real_inner_comm p w] at hb
      rw [real_inner_self_eq_norm_sq] at hb
      have hxy : 0 < ⟪p, v⟫_ℝ * ⟪p, w⟫_ℝ := by
        by_contra h; push Not at h
        nlinarith [mul_nonneg c0.le (neg_nonneg.2 h)]
      rcases mul_pos_iff.1 hxy with h | h
      · exact Or.inl ⟨⟨h.1, hx⟩, h.2, hy⟩
      · exact Or.inr ⟨⟨h.1, hx⟩, h.2, hy⟩
    · rintro (h | h) <;> exact ⟨h.1.2, h.2.2⟩
  have mX' : MeasurableSet {p : E | -p ∈ Side v ∩ Side w} := measurable_neg mX
  rw [e, sh_union _ mX', sh_neg, X]
  · ring
  · refine disjoint_left.2 fun p h h' => ?_
    have := h'.1.1; rw [inner_neg_left] at this; linarith [h.1.1]

lemma q_zero : q 0 = c := by
  unfold q c
  simp only [zero_div, Real.sin_zero, mul_zero, Real.arcsin_zero, Real.tan_zero, Real.arccos_zero]
  have := Real.pi_pos
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp; nlinarith

lemma sqrt_two_sin : √2 * Real.sin (Real.pi / 2 / 2) = 1 := by
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, ← mul_div_assoc,
    Real.mul_self_sqrt (by norm_num)]; norm_num

lemma q_right : q (Real.pi / 2) = 0 := by
  unfold q
  rw [sqrt_two_sin, Real.arcsin_one, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.tan_pi_div_four, Real.arccos_one]
  field_simp; ring

/-- **The share of the directions near both of two rays.** -/
theorem lens : LensTheorem := by
  intro v w hv hw
  have hπ := Real.pi_pos
  have e : |⟪v, w⟫_ℝ| / (‖v‖ * ‖w‖) = |⟪un v, un w⟫_ℝ| := by
    have := norm_pos_iff.2 hv
    have := norm_pos_iff.2 hw
    simp only [un, inner_smul_left, inner_smul_right, conj_trivial, abs_mul, abs_inv, abs_norm]
    field_simp
  rw [e, ← cap_un hv, ← cap_un hw]
  have nv := norm_un hv
  have nw := norm_un hw
  -- turn `w` so that the product is not negative
  obtain ⟨w', nw', ew, hi⟩ : ∃ w' : E, ‖w'‖ = 1 ∧ cap w' = cap (un w) ∧
      ⟪un v, w'⟫_ℝ = |⟪un v, un w⟫_ℝ| := by
    rcases abs_cases ⟪un v, un w⟫_ℝ with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨un w, nw, rfl, h.symm⟩
    · exact ⟨-un w, by rw [norm_neg]; exact nw, by ext p; exact near_neg p _, by
        rw [inner_neg_right, h]⟩
  rw [← ew, ← hi]
  have x0 : 0 ≤ ⟪un v, w'⟫_ℝ := by rw [hi]; exact abs_nonneg _
  have x1 : ⟪un v, w'⟫_ℝ ≤ 1 := by
    have := real_inner_le_norm (un v) w'; rwa [nv, nw', one_mul] at this
  rcases x0.eq_or_lt with h | h
  · rw [← h, Real.arccos_zero, q_right]
    have n0 : ∀ v : E, ‖v‖ = 1 → v ≠ 0 := fun v h => by rintro rfl; simp at h
    rw [disjoint_iff_inter_eq_empty.1 (disjoint_cap (n0 _ nv) (n0 _ nw') h.symm)]
    simp [sh]
  rcases x1.eq_or_lt with h' | h'
  · rw [h', Real.arccos_one, q_zero, (inner_eq_one_iff_of_norm_eq_one nv nw').1 h', inter_self,
      c_eq]
    exact sh_cap (by rintro rfl; simp at nw')
  · exact lens_unit nv nw' (Real.arccos_pos.2 h') (Real.arccos_lt_pi_div_two.2 h)
      (Real.cos_arccos (by linarith) x1).symm

end CapRule
