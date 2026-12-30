import Mates.Quadrant

/-!
# The area of a polygon around a ray, exactly (Lemma 3), and the least value (Lemma 4)

`n` lines orthogonal to `a`, at the angles `θ 0 < θ 1 < … < θ (n-1) < θ 0 + π`.  The directions nearer to
`a` than to each of them have exactly the share `∑ f (θ (i+1) - θ i)`.  `f` is convex, so the
regular polygon is the smallest, and `Q*(d)` is attained by the most even division.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Mates

open TriangleRules (E)
open StarBases Polygon

/-! ### 1. A spherical triangle, exactly -/

lemma sh_pos_le (v : E) : sh {p | 0 < ⟪p, v⟫_ℝ} ≤ 1 / 2 := by
  have h1 : sh {p | ⟪p, v⟫_ℝ < 0} = sh {p | 0 < ⟪p, v⟫_ℝ} := by
    rw [← sh_neg {p | 0 < ⟪p, v⟫_ℝ}]; congr 1; ext p; simp
  have h2 := sh_union (A := {p | 0 < ⟪p, v⟫_ℝ}) (B := {p | ⟪p, v⟫_ℝ < 0})
    (disjoint_left.2 fun p (h : 0 < ⟪p, v⟫_ℝ) (h' : ⟪p, v⟫_ℝ < 0) => lt_asymm h h') (measurable_side' v)
  have h3 := sh_mono (subset_univ ({p | 0 < ⟪p, v⟫_ℝ} ∪ {p | ⟪p, v⟫_ℝ < 0}))
  rw [sh_univ] at h3
  linarith

lemma ne_zero_of_one {v : E} (h : ‖v‖ = 1) : v ≠ 0 := by rintro rfl; simp at h

/-- A set is at most the sum of its parts on the two sides of a plane. -/
lemma sh_split {v : E} (hv : v ≠ 0) (A : Set E) :
    sh A ≤ sh {p | p ∈ A ∧ 0 < ⟪p, v⟫_ℝ} + sh {p | p ∈ A ∧ ⟪p, v⟫_ℝ < 0} := by
  have h := sh_mono (A := A) (B := ({p | p ∈ A ∧ 0 < ⟪p, v⟫_ℝ} ∪ {p | p ∈ A ∧ ⟪p, v⟫_ℝ < 0}) ∪
      {p | ⟪p, v⟫_ℝ = 0}) fun p hp => by
    rcases lt_trichotomy ⟪p, v⟫_ℝ 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hp, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨hp, h⟩)
  have h1 := sh_union_le ({p | p ∈ A ∧ 0 < ⟪p, v⟫_ℝ} ∪ {p | p ∈ A ∧ ⟪p, v⟫_ℝ < 0})
    {p | ⟪p, v⟫_ℝ = 0}
  have h2 := sh_union_le {p | p ∈ A ∧ 0 < ⟪p, v⟫_ℝ} {p | p ∈ A ∧ ⟪p, v⟫_ℝ < 0}
  rw [sh_plane hv] at h1
  linarith

/-- **Girard's theorem**, as an equality. -/
theorem sh_tri_eq {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (uv : |⟪u, v⟫_ℝ| < 1) (uw : |⟪u, w⟫_ℝ| < 1) (vw : |⟪v, w⟫_ℝ| < 1) :
    sh {p | 0 < ⟪p, u⟫_ℝ ∧ 0 < ⟪p, v⟫_ℝ ∧ 0 < ⟪p, w⟫_ℝ} =
      1 / 2 - (Real.arccos ⟪u, v⟫_ℝ + Real.arccos ⟪u, w⟫_ℝ + Real.arccos ⟪v, w⟫_ℝ) /
        (4 * Real.pi) := by
  refine le_antisymm ?_ (sh_tri hu hv hw uv uw vw)
  have l1 := sh_lune hu hv (abs_lt.1 uv).1 (abs_lt.1 uv).2
  have l2 := sh_lune hu hw (abs_lt.1 uw).1 (abs_lt.1 uw).2
  have l3 := sh_lune hv hw (abs_lt.1 vw).1 (abs_lt.1 vw).2
  have s1 := sh_split (ne_zero_of_one hw) {p | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0}
  have s2 := sh_split (ne_zero_of_one hv) {p | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0}
  have s3 := sh_split (ne_zero_of_one hu) {p | 0 < ⟪p, v⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0}
  rw [l1] at s1; rw [l2] at s2; rw [l3] at s3
  set A := {p : E | 0 < ⟪p, u⟫_ℝ ∧ 0 < ⟪p, v⟫_ℝ ∧ 0 < ⟪p, w⟫_ℝ}
  set M1 := {p : E | 0 < ⟪p, u⟫_ℝ ∧ 0 < ⟪p, v⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0}
  set M2 := {p : E | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0 ∧ 0 < ⟪p, w⟫_ℝ}
  set M3 := {p : E | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0 ∧ ⟪p, w⟫_ℝ < 0}
  have e1 : sh {p | p ∈ {p | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0} ∧ 0 < ⟪p, w⟫_ℝ} = sh M2 := by
    congr 1; ext p; simp only [M2, mem_ofPred_eq]; tauto
  have e2 : sh {p | p ∈ {p | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, v⟫_ℝ < 0} ∧ ⟪p, w⟫_ℝ < 0} = sh M3 := by
    congr 1; ext p; simp only [M3, mem_ofPred_eq]; tauto
  have e3 : sh {p | p ∈ {p | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0} ∧ 0 < ⟪p, v⟫_ℝ} = sh M1 := by
    congr 1; ext p; simp only [M1, mem_ofPred_eq]; tauto
  have e4 : sh {p | p ∈ {p | 0 < ⟪p, u⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0} ∧ ⟪p, v⟫_ℝ < 0} = sh M3 := by
    congr 1; ext p; simp only [M3, mem_ofPred_eq]; tauto
  have e5 : sh {p | p ∈ {p | 0 < ⟪p, v⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0} ∧ 0 < ⟪p, u⟫_ℝ} = sh M1 := by
    congr 1; ext p; simp only [M1, mem_ofPred_eq]; tauto
  have e6 : sh {p | p ∈ {p | 0 < ⟪p, v⟫_ℝ ∧ ⟪p, w⟫_ℝ < 0} ∧ ⟪p, u⟫_ℝ < 0} = sh M2 := by
    rw [← sh_neg M2]; congr 1; ext p
    simp only [M2, mem_ofPred_eq, inner_neg_left, Left.neg_pos_iff, Left.neg_neg_iff]; tauto
  rw [e1, e2] at s1; rw [e3, e4] at s2; rw [e5, e6] at s3
  have m1 : MeasurableSet M1 :=
    (measurable_side u).inter ((measurable_side v).inter (measurable_side' w))
  have m2 : MeasurableSet M2 :=
    (measurable_side u).inter ((measurable_side' v).inter (measurable_side w))
  have m3 : MeasurableSet M3 :=
    (measurable_side u).inter ((measurable_side' v).inter (measurable_side' w))
  have d1 : Disjoint A M1 := disjoint_left.2 fun p h h' => lt_asymm h.2.2 h'.2.2
  have d2 : Disjoint (A ∪ M1) M2 := disjoint_left.2 fun p h h' => by
    rcases h with h | h <;> exact lt_asymm h.2.1 h'.2.1
  have d3 : Disjoint ((A ∪ M1) ∪ M2) M3 := disjoint_left.2 fun p h h' => by
    rcases h with (h | h) | h
    exacts [lt_asymm h.2.1 h'.2.1, lt_asymm h.2.1 h'.2.1, lt_asymm h.2.2 h'.2.2]
  have t := sh_mono (A := ((A ∪ M1) ∪ M2) ∪ M3) (B := {p | 0 < ⟪p, u⟫_ℝ}) (by
    rintro p (((h | h) | h) | h) <;> exact h.1)
  rw [sh_union d3 m3, sh_union d2 m2, sh_union d1 m1] at t
  have t2 := sh_pos_le u
  have e : (Real.arccos ⟪u, v⟫_ℝ + Real.arccos ⟪u, w⟫_ℝ + Real.arccos ⟪v, w⟫_ℝ) / (4 * Real.pi)
      = (Real.arccos ⟪u, v⟫_ℝ / (2 * Real.pi) + Real.arccos ⟪u, w⟫_ℝ / (2 * Real.pi)
        + Real.arccos ⟪v, w⟫_ℝ / (2 * Real.pi)) / 2 := by ring
  rw [e]; linarith

/-! ### 2. The part between two neighbouring lines -/

/-- One eighth of the part of the polygon between two lines at the angles `± w` from `m`. -/
lemma sh_eighth {a m n : E} (h : Frame a m n) {w : ℝ} (w0 : 0 < w) (w1 : w < Real.pi / 2) :
    sh {p | ⟪p, m⟫_ℝ * Real.cos w + ⟪p, n⟫_ℝ * Real.sin w < ⟪p, a⟫_ℝ ∧ 0 < ⟪p, n⟫_ℝ ∧
      ⟪p, n⟫_ℝ * Real.cos w < ⟪p, m⟫_ℝ * Real.sin w} = f (2 * w) / 8 := by
  have hπ := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi w0 (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, w1⟩
  have sq := Real.sin_sq_add_cos_sq w
  have aa := inner_self_one h.na
  have mm := inner_self_one h.nb
  have nn := inner_self_one h.nc
  have am := h.ab
  have an := h.ac
  have mn := h.bc
  have ma : ⟪m, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact am
  have na : ⟪n, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact an
  have nm : ⟪n, m⟫_ℝ = 0 := by rw [real_inner_comm]; exact mn
  have r0 : (0:ℝ) < (√2)⁻¹ := by positivity
  have r2 : (√2)⁻¹ * (√2)⁻¹ = (1:ℝ) / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have r1 : (√2)⁻¹ < (1:ℝ) := by nlinarith
  have aw : Real.arccos (Real.cos w) = w := Real.arccos_cos w0.le (by linarith)
  have hf : f (2 * w) = 2 * w / Real.pi - 1 + 2 / Real.pi * Real.arccos (Real.sin w / √2) := by
    unfold f; rw [show 2 * w / 2 = w by ring]
  rw [hf]
  set s := Real.sin w
  set k := Real.cos w
  set r := (√2)⁻¹ with hr
  have i1 : ⟪r • (a - (k • m + s • n)), n⟫_ℝ = -(s / √2) := by
    simp only [inner_smul_left, inner_sub_left, inner_add_left, an, mn, nn, conj_trivial,
      div_eq_mul_inv, ← hr]; ring
  have i2 : ⟪r • (a - (k • m + s • n)), s • m - k • n⟫_ℝ = 0 := by
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_add_left,
      am, an, mm, mn, nm, nn, conj_trivial]; ring
  have i3 : ⟪n, s • m - k • n⟫_ℝ = -k := by
    simp only [inner_smul_right, inner_sub_right, nm, nn]; ring
  have t := sh_tri_eq (u := r • (a - (k • m + s • n))) (v := n) (w := s • m - k • n)
    (norm_one (by
      simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_add_left,
        inner_add_right, aa, am, an, ma, na, mm, mn, nm, nn, conj_trivial]
      linear_combination 2 * r2 + r * r * sq)) h.nc
    (norm_one (by
      simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, mm, mn, nm, nn,
        conj_trivial]; linear_combination sq))
    (by rw [i1, abs_neg, abs_of_pos (by positivity), div_eq_mul_inv, ← hr]; nlinarith)
    (by rw [i2]; norm_num) (by rw [i3, abs_neg, abs_of_pos hc]; nlinarith)
  rw [i1, i2, i3, Real.arccos_neg, Real.arccos_neg, Real.arccos_zero, aw] at t
  rw [show 1 / 2 - (Real.pi - Real.arccos (s / √2) + Real.pi / 2 + (Real.pi - w)) / (4 * Real.pi)
    = (2 * w / Real.pi - 1 + 2 / Real.pi * Real.arccos (s / √2)) / 8 by field_simp; ring] at t
  rw [← t]
  congr 1; ext p
  simp only [mem_ofPred_eq, inner_smul_right, inner_sub_right, inner_add_right,
    mul_pos_iff_of_pos_left r0]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h2, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h2, by linarith⟩

/-- The unit vector at the angle `t` in the plane of `b` and `c`. -/
noncomputable def at' (b c : E) (t : ℝ) : E := Real.cos t • b + Real.sin t • c

lemma _root_.Polygon.Frame.turn {a b c : E} (h : Frame a b c) (t : ℝ) :
    Frame a (at' b c t) (at' b c (t + Real.pi / 2)) := by
  have bb := inner_self_one h.nb
  have cc := inner_self_one h.nc
  have bc := h.bc
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  have sq := Real.sin_sq_add_cos_sq t
  unfold at'
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  refine ⟨h.na, norm_one ?_, norm_one ?_, ?_, ?_, ?_⟩ <;>
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, bb, cc, bc, cb,
      h.ab, h.ac, conj_trivial]
  · linear_combination sq
  · linear_combination sq
  · ring
  · ring
  · ring

lemma inner_at (b c p : E) (t : ℝ) :
    ⟪p, at' b c t⟫_ℝ = Real.cos t * ⟪p, b⟫_ℝ + Real.sin t * ⟪p, c⟫_ℝ := by
  simp only [at', inner_add_right, inner_smul_right]

/-- The directions between the lines at `t` and `t'`: the two sides `sin` have opposite signs. -/
def Between (b c : E) (t t' : ℝ) : Set E :=
  {p | ⟪p, at' b c (t + Real.pi / 2)⟫_ℝ * ⟪p, at' b c (t' + Real.pi / 2)⟫_ℝ < 0}

lemma measurable_Between (b c : E) (t t' : ℝ) : MeasurableSet (Between b c t t') :=
  measurableSet_lt (by fun_prop) (by fun_prop)

lemma sh_between {a b c : E} (h : Frame a b c) {t t' : ℝ} (h1 : t < t') (h2 : t' < t + Real.pi) :
    sh (Between b c t t') = (t' - t) / Real.pi := by
  have hπ := Real.pi_pos
  have n1 := (h.turn t).nc
  have n2 := (h.turn t').nc
  have hi : ⟪at' b c (t + Real.pi / 2), at' b c (t' + Real.pi / 2)⟫_ℝ = Real.cos (t' - t) := by
    have bb := inner_self_one h.nb
    have cc := inner_self_one h.nc
    have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
    simp only [at', inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, bb, cc, h.bc,
      cb, conj_trivial, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub]; ring
  have c1 : -1 < Real.cos (t' - t) := by
    rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl (by linarith)
  have c2 : Real.cos (t' - t) < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have l := sh_lune n1 n2 (by rw [hi]; exact c1) (by rw [hi]; exact c2)
  rw [hi, Real.arccos_cos (by linarith) (by linarith)] at l
  set v := at' b c (t + Real.pi / 2)
  set v' := at' b c (t' + Real.pi / 2)
  have l' : sh {p | ⟪p, v⟫_ℝ < 0 ∧ 0 < ⟪p, v'⟫_ℝ} = (t' - t) / (2 * Real.pi) := by
    rw [← l, ← sh_neg {p | 0 < ⟪p, v⟫_ℝ ∧ ⟪p, v'⟫_ℝ < 0}]; congr 1; ext p; simp
  have e : Between b c t t' = {p | 0 < ⟪p, v⟫_ℝ ∧ ⟪p, v'⟫_ℝ < 0} ∪
      {p | ⟪p, v⟫_ℝ < 0 ∧ 0 < ⟪p, v'⟫_ℝ} := by
    ext p; simp only [Between, mem_union, mem_ofPred_eq]; exact mul_neg_iff
  have mR : MeasurableSet {p : E | ⟪p, v⟫_ℝ < 0 ∧ 0 < ⟪p, v'⟫_ℝ} :=
    (measurable_side' v).inter (measurable_side v')
  have dis : Disjoint {p : E | 0 < ⟪p, v⟫_ℝ ∧ ⟪p, v'⟫_ℝ < 0} {p : E | ⟪p, v⟫_ℝ < 0 ∧ 0 < ⟪p, v'⟫_ℝ} :=
    disjoint_left.2 fun p h h' => lt_asymm h.1 h'.1
  rw [e, sh_union dis mR, l, l']
  field_simp; ring

/-- The part of the polygon between two neighbouring lines. -/
def Part (a b c : E) (t t' : ℝ) : Set E :=
  {p | p ∈ Between b c t t' ∧ ⟪p, at' b c t⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
    ⟪p, at' b c t'⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}

/-- What `Part` means in the frame of the middle line, for given signs. -/
lemma part_real {X M N s k : ℝ} (hs : 0 < s) (hk : 0 < k) (hN : N ≠ 0) :
    ((N * k + M * s) * (N * k - M * s) < 0 ∧ (M * k - N * s) ^ 2 < X ^ 2 ∧
      (M * k + N * s) ^ 2 < X ^ 2) ↔
    (|M| * k + |N| * s < |X| ∧ |N| * k < |M| * s) := by
  have hN' : 0 < |N| := abs_pos.2 hN
  have e1 : (N * k + M * s) * (N * k - M * s) < 0 ↔ |N| * k < |M| * s := by
    rw [show (N * k + M * s) * (N * k - M * s) = (|N| * k) ^ 2 - (|M| * s) ^ 2 by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring, sub_neg]
    exact pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero
  have mx : max |M * k - N * s| |M * k + N * s| = |M| * k + |N| * s := by
    rw [show |M| * k = |M * k| by rw [abs_mul, abs_of_pos hk],
      show |N| * s = |N * s| by rw [abs_mul, abs_of_pos hs]]
    generalize M * k = A
    generalize N * s = B
    refine le_antisymm (max_le (abs_sub A B) (abs_add_le A B)) ?_
    rw [le_max_iff]
    rcases abs_cases A with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases abs_cases B with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
      rw [h1, h2]
    · exact Or.inr (le_abs_self _)
    · exact Or.inl ((le_abs_self _).trans' (by linarith))
    · exact Or.inl ((neg_le_abs _).trans' (by linarith))
    · exact Or.inr ((neg_le_abs _).trans' (by linarith))
  rw [e1, sq_lt_sq, sq_lt_sq, ← max_lt_iff, mx]
  exact and_comm

theorem sh_part {a b c : E} (h : Frame a b c) {t t' : ℝ} (h1 : t < t') (h2 : t' < t + Real.pi) :
    sh (Part a b c t t') = f (t' - t) := by
  have hπ := Real.pi_pos
  set w := (t' - t) / 2 with hw
  have w0 : 0 < w := by rw [hw]; linarith
  have w1 : w < Real.pi / 2 := by rw [hw]; linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi w0 (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, w1⟩
  have fr := h.turn (t + w)
  set m := at' b c (t + w) with hm
  set n := at' b c (t + w + Real.pi / 2) with hn
  -- the four vectors in the frame of the middle line
  have E1 : ∀ p : E, ⟪p, at' b c t⟫_ℝ = ⟪p, m⟫_ℝ * Real.cos w - ⟪p, n⟫_ℝ * Real.sin w := by
    intro p
    rw [hm, hn, inner_at, inner_at, inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      show Real.cos t = Real.cos (t + w - w) by ring_nf, show Real.sin t = Real.sin (t + w - w) by ring_nf,
      Real.cos_sub, Real.sin_sub]; ring
  have E2 : ∀ p : E, ⟪p, at' b c t'⟫_ℝ = ⟪p, m⟫_ℝ * Real.cos w + ⟪p, n⟫_ℝ * Real.sin w := by
    intro p
    rw [hm, hn, inner_at, inner_at, inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      show t' = t + w + w by rw [hw]; ring, Real.cos_add (t + w) w, Real.sin_add (t + w) w]; ring
  have E3 : ∀ p : E, ⟪p, at' b c (t + Real.pi / 2)⟫_ℝ
      = ⟪p, n⟫_ℝ * Real.cos w + ⟪p, m⟫_ℝ * Real.sin w := by
    intro p
    rw [hm, hn, inner_at, inner_at, inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      show Real.cos t = Real.cos (t + w - w) by ring_nf, show Real.sin t = Real.sin (t + w - w) by ring_nf,
      Real.cos_sub, Real.sin_sub]; ring
  have E4 : ∀ p : E, ⟪p, at' b c (t' + Real.pi / 2)⟫_ℝ
      = ⟪p, n⟫_ℝ * Real.cos w - ⟪p, m⟫_ℝ * Real.sin w := by
    intro p
    rw [hm, hn, inner_at, inner_at, inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      show t' = t + w + w by rw [hw]; ring, Real.cos_add (t + w) w, Real.sin_add (t + w) w]; ring
  have mem : ∀ p : E, ⟪p, n⟫_ℝ ≠ 0 → (p ∈ Part a b c t t' ↔
      |⟪p, m⟫_ℝ| * Real.cos w + |⟪p, n⟫_ℝ| * Real.sin w < |⟪p, a⟫_ℝ| ∧
        |⟪p, n⟫_ℝ| * Real.cos w < |⟪p, m⟫_ℝ| * Real.sin w) := by
    intro p hp
    simp only [Part, Between, mem_ofPred_eq, E1, E2, E3, E4]
    exact part_real hs hc hp
  -- the eight parts
  let G : E → E → E → Set E := fun a m n =>
    {p | ⟪p, m⟫_ℝ * Real.cos w + ⟪p, n⟫_ℝ * Real.sin w < ⟪p, a⟫_ℝ ∧ 0 < ⟪p, n⟫_ℝ ∧
      ⟪p, n⟫_ℝ * Real.cos w < ⟪p, m⟫_ℝ * Real.sin w}
  have Gpos : ∀ a m n p, p ∈ G a m n → 0 < ⟪p, a⟫_ℝ ∧ 0 < ⟪p, m⟫_ℝ ∧ 0 < ⟪p, n⟫_ℝ := by
    rintro a m n p ⟨g1, g2, g3⟩
    have : 0 < ⟪p, m⟫_ℝ * Real.sin w := lt_trans (by positivity) g3
    have hm : 0 < ⟪p, m⟫_ℝ := (pos_iff_pos_of_mul_pos this).2 hs
    exact ⟨lt_trans (by positivity) g1, hm, g2⟩
  let T : Bool × Bool × Bool → Set E := fun e => G (sg e.1 • a) (sg e.2.1 • m) (sg e.2.2 • n)
  have nm : ∀ (t : Bool) (v : E), ‖v‖ = 1 → ‖sg t • v‖ = 1 := by
    intro t v hv; rw [norm_smul, hv]; cases t <;> norm_num [sg]
  have ab : ∀ (t : Bool) (x : ℝ), 0 < sg t * x → sg t * x = |x| := by
    intro t x hx
    rw [← abs_of_pos hx, abs_mul]; cases t <;> simp [sg]
  have val : ∀ e, sh (T e) = f (t' - t) / 8 := by
    intro e
    have := sh_eighth (a := sg e.1 • a) (m := sg e.2.1 • m) (n := sg e.2.2 • n)
      ⟨nm _ _ fr.na, nm _ _ fr.nb, nm _ _ fr.nc, by simp [inner_smul_left, inner_smul_right, fr.ab],
        by simp [inner_smul_left, inner_smul_right, fr.ac],
        by simp [inner_smul_left, inner_smul_right, fr.bc]⟩ w0 w1
    rw [show 2 * w = t' - t by rw [hw]; ring] at this
    exact this
  have mT : ∀ e, MeasurableSet (T e) := by
    intro e
    simp only [T, G, ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurable_side _).inter (measurableSet_lt (by fun_prop) (by fun_prop)))
  have sgn : ∀ (s t : Bool) (x : ℝ), 0 < sg s * x → 0 < sg t * x → s = t := by
    intro s t x h1 h2
    cases s <;> cases t <;> simp only [sg] at h1 h2 ⊢ <;> norm_num at h1 h2 <;> linarith
  have dT : Pairwise (Function.onFun Disjoint T) := by
    intro e e' hne
    refine disjoint_left.2 fun p h1 h2 => hne ?_
    obtain ⟨a1, a2, a3⟩ := Gpos _ _ _ _ h1
    obtain ⟨b1, b2, b3⟩ := Gpos _ _ _ _ h2
    simp only [inner_smul_right] at a1 a2 a3 b1 b2 b3
    exact Prod.ext (sgn _ _ _ a1 b1) (Prod.ext (sgn _ _ _ a2 b2) (sgn _ _ _ a3 b3))
  have hsum : sh (⋃ e, T e) = f (t' - t) := by
    have : sh (⋃ e, T e) = ∑ e, sh (T e) := by
      unfold sh
      rw [measureReal_iUnion_fintype dT mT, Finset.sum_div]
    rw [this, Finset.sum_congr rfl fun e _ => val e]
    simp; ring
  have ex : ∀ x : ℝ, x ≠ 0 → ∃ t, 0 < sg t * x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨false, by simp only [sg]; norm_num; exact h⟩
    · exact ⟨true, by simpa [sg] using h⟩
  apply le_antisymm
  · have sub : Part a b c t t' ⊆ (⋃ e, T e) ∪ {p | ⟪p, n⟫_ℝ = 0} := by
      intro p hp
      by_cases h0 : ⟪p, n⟫_ℝ = 0
      · exact Or.inr h0
      obtain ⟨g1, g2⟩ := (mem p h0).1 hp
      have hn0 := abs_pos.2 h0
      have hm0 : 0 < |⟪p, m⟫_ℝ| :=
        (pos_iff_pos_of_mul_pos (lt_trans (by positivity) g2)).2 hs
      have ha0 : 0 < |⟪p, a⟫_ℝ| := lt_trans (by positivity) g1
      obtain ⟨t1, k1⟩ := ex _ (abs_pos.1 ha0)
      obtain ⟨t2, k2⟩ := ex _ (abs_pos.1 hm0)
      obtain ⟨t3, k3⟩ := ex _ h0
      refine Or.inl (mem_iUnion.2 ⟨(t1, t2, t3), ?_⟩)
      simp only [T, G, mem_ofPred_eq, inner_smul_right, ab _ _ k1, ab _ _ k2, ab _ _ k3]
      exact ⟨g1, hn0, g2⟩
    refine (sh_mono sub).trans ((sh_union_le _ _).trans ?_)
    rw [sh_plane (ne_zero_of_one fr.nc), hsum, add_zero]
  · rw [← hsum]
    refine sh_mono fun p hp => ?_
    obtain ⟨e, he⟩ := mem_iUnion.1 hp
    obtain ⟨a1, a2, a3⟩ := Gpos _ _ _ _ he
    obtain ⟨g1, g2, g3⟩ := he
    simp only [inner_smul_right] at a1 a2 a3 g1 g2 g3
    rw [ab _ _ a1, ab _ _ a2, ab _ _ a3] at g1
    rw [ab _ _ a2, ab _ _ a3] at g3
    exact (mem p (fun h0 => by rw [h0, mul_zero] at a3; exact lt_irrefl _ a3)).2 ⟨g1, g3⟩

/-! ### 3. The whole polygon -/

/-- Between two lines, a line outside that interval is not the nearest. -/
lemma far_line {b c p : E} {t t' v : ℝ} (h1 : t < t') (h2 : t' < t + Real.pi) (v1 : t' ≤ v)
    (v2 : v ≤ t + Real.pi) (hp : p ∈ Between b c t t') {X : ℝ}
    (a1 : ⟪p, at' b c t⟫_ℝ ^ 2 < X) (a2 : ⟪p, at' b c t'⟫_ℝ ^ 2 < X) : ⟪p, at' b c v⟫_ℝ ^ 2 < X := by
  have hπ := Real.pi_pos
  set Y := ⟪p, b⟫_ℝ
  set Z := ⟪p, c⟫_ℝ
  let S : ℝ → ℝ := fun t => -Real.sin t * Y + Real.cos t * Z
  have hS : ∀ t, ⟪p, at' b c (t + Real.pi / 2)⟫_ℝ = S t := fun t => by
    rw [inner_at, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have tot : ∀ t, ⟪p, at' b c t⟫_ℝ ^ 2 = Y ^ 2 + Z ^ 2 - S t ^ 2 := by
    intro t
    rw [inner_at]; simp only [S]
    linear_combination (Y ^ 2 + Z ^ 2) * Real.sin_sq_add_cos_sq t
  have hp : S t * S t' < 0 := by
    have := hp
    simp only [Between, mem_ofPred_eq, hS] at this; exact this
  rw [tot] at a1 a2 ⊢
  have g0 : 0 < Real.sin (t' - t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have A0 : 0 ≤ Real.sin (v - t') := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have B0 : 0 ≤ Real.sin (v - t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have tri : Real.sin (t' - t) ≤ Real.sin (v - t') + Real.sin (v - t) := by
    rw [show t' - t = (v - t) - (v - t') by ring, Real.sin_sub]
    nlinarith [Real.cos_le_one (v - t'), Real.neg_one_le_cos (v - t)]
  have lin : Real.sin (t' - t) * S v = -Real.sin (v - t') * S t + Real.sin (v - t) * S t' := by
    simp only [S, Real.sin_sub]
    ring
  have ab : Real.sin (t' - t) * |S v| = Real.sin (v - t') * |S t| + Real.sin (v - t) * |S t'| := by
    rw [show Real.sin (t' - t) * |S v| = |Real.sin (t' - t) * S v| by
      rw [abs_mul, abs_of_pos g0], lin]
    rcases mul_neg_iff.1 hp with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · rw [abs_of_pos q1, abs_of_neg q2, abs_of_nonpos (by nlinarith)]; ring
    · rw [abs_of_neg q1, abs_of_pos q2, abs_of_nonneg (by nlinarith)]; ring
  have low : min |S t| |S t'| ≤ |S v| := by
    by_contra hlt
    have hlt := not_le.1 hlt
    have m0 : 0 ≤ min |S t| |S t'| := le_min (abs_nonneg _) (abs_nonneg _)
    nlinarith [min_le_left |S t| |S t'|, min_le_right |S t| |S t'|,
      mul_le_mul_of_nonneg_left (min_le_left |S t| |S t'|) A0,
      mul_le_mul_of_nonneg_left (min_le_right |S t| |S t'|) B0,
      mul_lt_mul_of_pos_left hlt g0, mul_le_mul_of_nonneg_right tri m0]
  rcases min_le_iff.1 low with h | h
  · have := sq_le_sq.2 h; linarith
  · have := sq_le_sq.2 h; linarith

/-- **Lemma 3: the area, exactly.**  `a, b, c` orthonormal; lines orthogonal to `a` at the angles
`θ 0 < θ 1 < … < θ n = θ 0 + π` in the plane of `b, c` (the line at `θ n` is the one at `θ 0`), `n ≥ 2`.
The directions nearer to `a` than to all of them have the share `∑ f (gap)`. -/
theorem polygon_eq {a b c : E} (h : Frame a b c) {n : ℕ} (n2 : 2 ≤ n) {θ : ℕ → ℝ}
    (mono : StrictMono θ) (last : θ n = θ 0 + Real.pi) :
    sh (Poly a fun i : Fin n => at' b c (θ i)) = ∑ i ∈ Finset.range n, f (θ (i + 1) - θ i) := by
  have hπ := Real.pi_pos
  have g1 : ∀ i, θ i < θ (i + 1) := fun i => mono (Nat.lt_succ_self i)
  have g2 : ∀ i < n, θ (i + 1) < θ i + Real.pi := by
    intro i hi
    have a1 := mono.monotone (show i + 1 ≤ n by omega)
    have a2 := mono.monotone (Nat.zero_le i)
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · have := mono (show 0 + 1 < n by omega); linarith
    · have := mono h0; linarith
  let P := Poly a fun i : Fin n => at' b c (θ i)
  let W : ℕ → Set E := fun i => Between b c (θ i) (θ (i + 1))
  let N : Set E := ⋃ i ∈ Finset.range (n + 1), {p | ⟪p, at' b c (θ i + Real.pi / 2)⟫_ℝ = 0}
  have hN : sh N ≤ 0 := by
    refine (sh_biUnion_le _ _).trans (le_of_eq (Finset.sum_eq_zero fun i _ => ?_))
    exact sh_plane (ne_zero_of_one (h.turn (θ i)).nc)
  -- some two neighbouring signs differ
  have cover : ∀ p : E, p ∉ N → ∃ i ∈ Finset.range n, p ∈ W i := by
    intro p hp
    by_contra hno
    push Not at hno
    let S : ℕ → ℝ := fun i => ⟪p, at' b c (θ i + Real.pi / 2)⟫_ℝ
    have ne : ∀ i ≤ n, S i ≠ 0 := fun i hi h0 =>
      hp (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) h0)
    have same : ∀ i ≤ n, 0 < S 0 * S i := by
      intro i
      induction i with
      | zero => intro _; exact mul_self_pos.2 (ne 0 (Nat.zero_le _))
      | succ i ih =>
        intro hi
        have k1 := ih (by omega)
        have k2 : 0 ≤ S i * S (i + 1) := not_lt.1 (hno i (Finset.mem_range.2 (by omega)))
        have k3 := lt_of_le_of_ne k2 (mul_ne_zero (ne i (by omega)) (ne _ hi)).symm
        have k4 := mul_pos k1 k3
        have k5 : 0 < S i ^ 2 := by have := ne i (by omega); positivity
        rw [show S 0 * S i * (S i * S (i + 1)) = S i ^ 2 * (S 0 * S (i + 1)) by ring] at k4
        exact (mul_pos_iff_of_pos_left k5).1 k4
    have opp : S n = -S 0 := by
      simp only [S, inner_at, last]
      rw [show θ 0 + Real.pi + Real.pi / 2 = θ 0 + Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.sin_add_pi]; ring
    have := same n le_rfl
    rw [opp] at this
    nlinarith [mul_self_nonneg (S 0)]
  -- between two neighbouring lines only these two matter
  have near : ∀ i < n, ∀ p ∈ Part a b c (θ i) (θ (i + 1)), p ∈ P := by
    rintro i hi p ⟨hW, a1, a2⟩ j
    rcases Nat.lt_or_ge i j.1 with hij | hij
    · refine far_line (g1 i) (g2 i hi) (mono.monotone hij) ?_ hW a1 a2
      have := mono.monotone j.2.le; have := mono.monotone (Nat.zero_le i); linarith
    · have := far_line (v := θ j + Real.pi) (g1 i) (g2 i hi) ?_ ?_ hW a1 a2
      · rw [inner_at, Real.cos_add_pi, Real.sin_add_pi] at this
        change ⟪p, at' b c (θ j)⟫_ℝ ^ 2 < _
        rw [inner_at]; linarith
      · have := mono.monotone (show i + 1 ≤ n by omega)
        have := mono.monotone (Nat.zero_le j.1); linarith
      · have := mono.monotone hij; linarith
  have part_sub : ∀ i < n, ∀ p ∈ P, p ∈ W i → p ∈ Part a b c (θ i) (θ (i + 1)) := by
    intro i hi p hp hW
    refine ⟨hW, hp ⟨i, hi⟩, ?_⟩
    rcases Nat.lt_or_ge (i + 1) n with h' | h'
    · exact hp ⟨i + 1, h'⟩
    · have := hp ⟨0, by omega⟩
      change ⟪p, at' b c (θ 0)⟫_ℝ ^ 2 < _ at this
      rw [show i + 1 = n by omega, last, inner_at, Real.cos_add_pi, Real.sin_add_pi]
      rw [inner_at] at this; linarith
  apply le_antisymm
  · have sub : P ⊆ (⋃ i ∈ Finset.range n, Part a b c (θ i) (θ (i + 1))) ∪ N := by
      intro p hp
      by_cases h0 : p ∈ N
      · exact Or.inr h0
      · obtain ⟨i, hi, hW⟩ := cover p h0
        exact Or.inl (mem_biUnion (Finset.mem_coe.2 hi) (part_sub i (Finset.mem_range.1 hi) p hp hW))
    have k1 := sh_mono sub
    have k2 := sh_union_le (⋃ i ∈ Finset.range n, Part a b c (θ i) (θ (i + 1))) N
    have k3 := sh_biUnion_le (Finset.range n) fun i => Part a b c (θ i) (θ (i + 1))
    rw [Finset.sum_congr rfl fun i hi => sh_part h (g1 i) (g2 i (Finset.mem_range.1 hi))] at k3
    change sh P ≤ _
    linarith
  · have mP : MeasurableSet P := measurable_Poly _ _
    have sub : Pᶜ ⊆ (⋃ i ∈ Finset.range n, (W i \ Part a b c (θ i) (θ (i + 1)))) ∪ N := by
      intro p hp
      by_cases h0 : p ∈ N
      · exact Or.inr h0
      · obtain ⟨i, hi, hW⟩ := cover p h0
        exact Or.inl (mem_biUnion (Finset.mem_coe.2 hi)
          ⟨hW, fun hh => hp (near i (Finset.mem_range.1 hi) p hh)⟩)
    have mPart : ∀ i, MeasurableSet (Part a b c (θ i) (θ (i + 1))) := by
      intro i
      unfold Part
      rw [ofPred_and, ofPred_and]
      exact (measurable_Between _ _ _ _).inter ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop)))
    have dif : ∀ i ∈ Finset.range n, sh (W i \ Part a b c (θ i) (θ (i + 1)))
        = (θ (i + 1) - θ i) / Real.pi - f (θ (i + 1) - θ i) := by
      intro i hi
      have k := sh_union (A := W i \ Part a b c (θ i) (θ (i + 1))) disjoint_sdiff_left (mPart i)
      rw [sdiff_union_of_subset fun p hp => hp.1, sh_part h (g1 i) (g2 i (Finset.mem_range.1 hi)),
        sh_between h (g1 i) (g2 i (Finset.mem_range.1 hi))] at k
      linarith
    have k1 := sh_mono sub
    have k2 := sh_union_le (⋃ i ∈ Finset.range n, (W i \ Part a b c (θ i) (θ (i + 1)))) N
    have k3 := sh_biUnion_le (Finset.range n) fun i => W i \ Part a b c (θ i) (θ (i + 1))
    rw [Finset.sum_congr rfl dif, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_range_sub θ n,
      last, add_sub_cancel_left, div_self hπ.ne'] at k3
    rw [sh_compl mP] at k1
    change _ ≤ sh P
    linarith

/-! ### 4. `f` is convex -/

lemma f_deriv {x : ℝ} : HasDerivAt f
    ((1 - Real.sin (Real.arctan (Real.cos (x / 2)))) / Real.pi) x := by
  have hπ := Real.pi_pos
  have h2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have p2 : (0:ℝ) < √2 := by positivity
  have sq := Real.sin_sq_add_cos_sq (x / 2)
  have b : (Real.sin (x / 2) / √2) ^ 2 = Real.sin (x / 2) ^ 2 / 2 := by
    rw [div_pow, pow_two √2, h2]
  have lt : (Real.sin (x / 2) / √2) ^ 2 < 1 := by rw [b]; nlinarith [sq_nonneg (Real.cos (x / 2))]
  have hh := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 lt)
  have d1 : HasDerivAt (fun x : ℝ => Real.sin (x / 2) / √2) (Real.cos (x / 2) * (1 / 2) / √2) x :=
    (((hasDerivAt_id x).div_const 2).sin).div_const _
  have d2 := (Real.hasDerivAt_arccos hh.1.ne' hh.2.ne).comp x d1
  have d3 := (((hasDerivAt_id x).div_const Real.pi).sub_const 1).add (d2.const_mul (2 / Real.pi))
  convert! d3 using 1
  rw [Real.sin_arctan, b]
  have r : √(1 + Real.cos (x / 2) ^ 2) = √2 * √(1 - Real.sin (x / 2) ^ 2 / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; linarith
  have r0 : 0 < √(1 - Real.sin (x / 2) ^ 2 / 2) :=
    Real.sqrt_pos.2 (by nlinarith [sq_nonneg (Real.cos (x / 2))])
  rw [r]
  field_simp
  ring

theorem f_convex : ConvexOn ℝ (Icc 0 Real.pi) f := by
  have hπ := Real.pi_pos
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun x _ => f_deriv.continuousAt.continuousWithinAt)
    (fun x _ => f_deriv.differentiableAt.differentiableWithinAt) ?_
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [f_deriv.deriv, f_deriv.deriv]
  apply div_le_div_of_nonneg_right _ hπ.le
  apply sub_le_sub_left
  apply Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_lt_arctan _).le
    (Real.arctan_lt_pi_div_two _).le
  apply Real.arctan_strictMono.monotone
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hy.2]) (by linarith)

/-- Two terms of the kind `k f(K/k)` are least together when joined. -/
lemma joint {k l K L : ℝ} (hk : 0 < k) (hl : 0 < l) (hK : 0 ≤ K) (hL : 0 ≤ L) (h1 : K ≤ k * Real.pi)
    (h2 : L ≤ l * Real.pi) : (k + l) * f ((K + L) / (k + l)) ≤ k * f (K / k) + l * f (L / l) := by
  have c := f_convex.2
    (⟨by positivity, by rw [div_le_iff₀ hk]; linarith⟩ : K / k ∈ Icc 0 Real.pi)
    (⟨by positivity, by rw [div_le_iff₀ hl]; linarith⟩ : L / l ∈ Icc 0 Real.pi)
    (by positivity : 0 ≤ k / (k + l)) (by positivity : 0 ≤ l / (k + l)) (by field_simp)
  simp only [smul_eq_mul] at c
  rw [show k / (k + l) * (K / k) + l / (k + l) * (L / l) = (K + L) / (k + l) by field_simp] at c
  have := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ k + l)
  refine this.trans (le_of_eq ?_)
  field_simp

lemma s_eq (a : ℕ) : s a = ((a:ℝ) + 1) * f (Real.pi / 2 / (a + 1)) := by
  unfold s; rw [div_div]

lemma q_eq (n : ℕ) (hn : n ≠ 0) : q n = n * f (Real.pi / n) := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hπ := Real.pi_pos
  unfold q f
  rw [show Real.pi / n / 2 = Real.pi / (2 * n) by rw [div_div, mul_comm]]
  field_simp

/-- The least value is at least that of the regular polygon with the same number of sides … -/
theorem q_le_Qstar (d : ℕ) : q (d + 2) ≤ Qstar d := by
  have hπ := Real.pi_pos
  refine Finset.le_inf' _ _ fun a ha => ?_
  have had : a ≤ d := by simp at ha; omega
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le had
  rw [Nat.add_sub_cancel_left, s_eq, s_eq, q_eq _ (by omega)]
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have := joint (k := (a:ℝ) + 1) (l := (b:ℝ) + 1) (K := Real.pi / 2) (L := Real.pi / 2)
    (by linarith) (by linarith) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
  rw [show (a:ℝ) + 1 + (b + 1) = ((a + b + 2 : ℕ) : ℝ) by push_cast; ring, add_halves] at this
  exact this

/-- … with equality for an even number of neighbours. -/
theorem Qstar_even (k : ℕ) : Qstar (2 * k) = q (2 * k + 2) := by
  refine le_antisymm ((Qstar_le (show k + k = 2 * k by omega)).trans (le_of_eq ?_)) (q_le_Qstar _)
  have hπ := Real.pi_pos
  rw [s_eq, q_eq _ (by omega)]
  push_cast
  rw [show Real.pi / 2 / ((k:ℝ) + 1) = Real.pi / (2 * k + 2) by rw [div_div]; congr 1; ring]
  ring

lemma s_diff (a : ℕ) : s (a + 1) - s a ≤ s (a + 2) - s (a + 1) := by
  have hπ := Real.pi_pos
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have := joint (k := (a:ℝ) + 1) (l := (a:ℝ) + 3) (K := Real.pi / 2) (L := Real.pi / 2)
    (by linarith) (by linarith) (by positivity) (by positivity) (by nlinarith) (by nlinarith)
  rw [s_eq, s_eq, s_eq]
  push_cast
  rw [show Real.pi / 2 / ((a:ℝ) + 1 + 1) = (Real.pi / 2 + Real.pi / 2) / (a + 1 + (a + 3)) by
      field_simp; ring, show (a:ℝ) + 2 + 1 = a + 3 by ring]
  linarith

/-- **`Q*(d)` is the most even division**, for every `d`. -/
theorem Qstar_eq (d : ℕ) : Qstar d = s (d / 2) + s (d - d / 2) := by
  refine le_antisymm (Qstar_le (by omega)) (Finset.le_inf' _ _ fun a ha => ?_)
  have had : a ≤ d := by simp at ha; omega
  have mono : Monotone fun n => s (n + 1) - s n := monotone_nat_of_le_succ s_diff
  have key : ∀ m a b : ℕ, a + 2 * m ≤ b → s (a + m) + s (b - m) ≤ s a + s b := by
    intro m
    induction m with
    | zero => intro a b _; simp
    | succ m ih =>
      intro a b hab
      have h1 := ih a b (by omega)
      have h2 := mono (show a + m ≤ b - (m + 1) by omega)
      simp only at h2
      rw [show b - (m + 1) + 1 = b - m by omega] at h2
      rw [show a + (m + 1) = a + m + 1 by omega]
      linarith
  rcases le_total a (d / 2) with h | h
  · have := key (d / 2 - a) a (d - a) (by omega)
    rwa [show a + (d / 2 - a) = d / 2 by omega, show d - a - (d / 2 - a) = d - d / 2 by omega] at this
  · rcases Nat.lt_or_ge a (d - d / 2) with h' | h'
    · rw [show a = d / 2 by omega]
    · have := key (d / 2 - (d - a)) (d - a) a (by omega)
      rw [show d - a + (d / 2 - (d - a)) = d / 2 by omega,
        show a - (d / 2 - (d - a)) = d - d / 2 by omega] at this
      linarith

end Mates
