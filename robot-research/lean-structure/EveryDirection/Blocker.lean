import EveryDirection.Statement

/-!
# A cap at a right angle

`blocker`: `S` unit vectors, `K` the directions less than 45 degrees from all of them (on their side), `a` a unit vector
such that no direction of `K` is within 45 degrees of `a`.  Then some vector `u` orthogonal to `a` is within 45 degrees of
all directions of `K`.  In math-model 038 such a `u` is a ray of the family; this needs that the family has no colouring.
Here `u` is a point of the convex hull of `S`, corrected; so the area of an island is bounded if no *cap* hits all bases.
-/

open Set
open scoped InnerProductSpace
open TriangleRules (E)
open Exchange (Near)

namespace EveryDirection

open StarBases (c45 c45_sq c45_gt c45_lt)

lemma hull_facts {S : Finset E} (hS : ∀ u ∈ S, ‖u‖ = 1) {v : E} (hv : v ∈ convexHull ℝ (S : Set E)) : ‖v‖ ≤ 1 ∧
    ∀ q : E, (∀ u ∈ S, c45 * ‖q‖ < ⟪q, u⟫_ℝ) → c45 * ‖q‖ < ⟪q, v⟫_ℝ := by
  constructor
  · have : convexHull ℝ (S : Set E) ⊆ Metric.closedBall 0 1 :=
      convexHull_min (fun u hu => by simp [hS u hu]) (convex_closedBall 0 1)
    simpa using this hv
  · intro q hq
    have : convexHull ℝ (S : Set E) ⊆ {v | c45 * ‖q‖ < ⟪q, v⟫_ℝ} :=
      convexHull_min (fun u hu => hq u hu) (convex_halfSpace_gt (innerSL ℝ q).isBoundedLinearMap.toIsLinearMap _)
    exact this hv

/-- A point of the hull that is short in the direction of `a`. -/
lemma short_point {S : Finset E} {a : E} (ha : ‖a‖ = 1)
    (H : ∀ q : E, q ≠ 0 → (∀ u ∈ S, c45 * ‖q‖ < ⟪q, u⟫_ℝ) → ¬Near q a) :
    ∃ v ∈ convexHull ℝ (S : Set E), ‖v‖ ^ 2 - ⟪v, a⟫_ℝ ^ 2 ≤ (1 - ⟪v, a⟫_ℝ) ^ 2 := by
  have c0 : 0 < c45 := by linarith [c45_gt]
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  have na : Near a a := by unfold Near; rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have ne : (S : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    exact H a a0 (fun u hu => by have : u ∈ (S : Set E) := hu; rw [h] at this; exact this.elim) na
  let C := convexHull ℝ (insert a (S : Set E))
  have fin : (insert a (S : Set E)).Finite := S.finite_toSet.insert a
  have cC : Convex ℝ C := convex_convexHull ℝ _
  obtain ⟨w, hw, e⟩ := exists_norm_eq_iInf_of_complete_convex (K := C) ⟨a, subset_convexHull ℝ _ (mem_insert _ _)⟩
    (fin.isCompact_convexHull (𝕜 := ℝ)).isComplete cC 0
  have k := (norm_eq_iInf_iff_real_inner_le_zero cC hw).1 e
  have k' : ∀ y ∈ insert a (S : Set E), ‖w‖ ^ 2 ≤ ⟪w, y⟫_ℝ := by
    intro y hy
    have := k y (subset_convexHull ℝ _ hy)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at this; linarith
  have short : ‖w‖ ≤ c45 := by
    by_contra hn
    push Not at hn
    have w0 : 0 < ‖w‖ := c0.trans hn
    have lt : ∀ y ∈ insert a (S : Set E), c45 * ‖w‖ < ⟪w, y⟫_ℝ := fun y hy =>
      lt_of_lt_of_le (by nlinarith) (k' y hy)
    refine H w (norm_pos_iff.1 w0) (fun u hu => lt u (mem_insert_of_mem _ hu)) ?_
    have h1 := lt a (mem_insert _ _)
    have h2 : (c45 * ‖w‖) ^ 2 < ⟪w, a⟫_ℝ ^ 2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    unfold Near; rw [ha]; rw [mul_pow, c45_sq] at h2; linarith
  have hw' : w ∈ convexHull ℝ (insert a (S : Set E)) := hw
  rw [convexHull_insert ne, mem_convexJoin] at hw'
  obtain ⟨a', ha', v, hv, l, m, l0, m0, lm, rfl⟩ := hw'
  rw [mem_singleton_iff] at ha'; subst ha'
  refine ⟨v, hv, ?_⟩
  have n : ‖l • a' + m • v‖ ^ 2 = l ^ 2 + 2 * (l * m * ⟪v, a'⟫_ℝ) + m ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, real_inner_comm, mul_pow, mul_pow, ha,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; simp; ring
  have s : ‖l • a' + m • v‖ ^ 2 ≤ 1 / 2 := by rw [← c45_sq]; exact pow_le_pow_left₀ (norm_nonneg _) short 2
  rw [n] at s
  set δ := ⟪v, a'⟫_ℝ
  have m1 : m ≠ 0 := by rintro rfl; have : l = 1 := by linarith
                        rw [this] at s; norm_num at s
  have l1 : l = 1 - m := by linarith
  subst l1
  have : m ^ 2 * (‖v‖ ^ 2 - (1 - 2 * δ + 2 * δ ^ 2)) ≤ 0 := by nlinarith [sq_nonneg ((1 - m) - m * (1 - 2 * δ))]
  have := nonpos_of_mul_nonpos_right this (by positivity)
  linarith

/-- **A cap at a right angle.** -/
theorem blocker {S : Finset E} (hS : ∀ u ∈ S, ‖u‖ = 1) {a : E} (ha : ‖a‖ = 1)
    {q0 : E} (hq0 : ∀ u ∈ S, c45 * ‖q0‖ < ⟪q0, u⟫_ℝ)
    (H : ∀ q : E, q ≠ 0 → (∀ u ∈ S, c45 * ‖q‖ < ⟪q, u⟫_ℝ) → ¬Near q a) :
    ∃ u : E, u ≠ 0 ∧ ⟪u, a⟫_ℝ = 0 ∧ ∀ q : E, (∀ u ∈ S, c45 * ‖q‖ < ⟪q, u⟫_ℝ) → Near q u := by
  have c0 : 0 < c45 := by linarith [c45_gt]
  have ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    exact H a (by rintro rfl; simp at ha) (by simp) (by unfold Near; rw [real_inner_self_eq_norm_sq, ha]; norm_num)
  have nz : ∀ q : E, (∀ u ∈ S, c45 * ‖q‖ < ⟪q, u⟫_ℝ) → q ≠ 0 := by
    rintro q hq rfl; obtain ⟨u, hu⟩ := ne; have := hq u hu; simp at this
  -- one side
  have side : ∀ a : E, ‖a‖ = 1 → (∀ q : E, q ≠ 0 → (∀ u ∈ S, c45 * ‖q‖ < ⟪q, u⟫_ℝ) → ¬Near q a) →
      ∀ v ∈ convexHull ℝ (S : Set E), ‖v‖ ^ 2 - ⟪v, a⟫_ℝ ^ 2 ≤ (1 - ⟪v, a⟫_ℝ) ^ 2 → 0 ≤ ⟪v, a⟫_ℝ →
      ∃ u : E, u ≠ 0 ∧ ⟪u, a⟫_ℝ = 0 ∧ ∀ q : E, (∀ u ∈ S, c45 * ‖q‖ < ⟪q, u⟫_ℝ) → Near q u := by
    intro a ha H v hv h1 h2
    obtain ⟨n1, f⟩ := hull_facts hS hv
    set δ := ⟪v, a⟫_ℝ with hδ
    have δ1 : δ ≤ 1 := by
      have := real_inner_le_norm v a
      rw [ha, mul_one] at this; linarith
    have near : ∀ q : E, (∀ u ∈ S, c45 * ‖q‖ < ⟪q, u⟫_ℝ) → 0 < ⟪q, v - δ • a⟫_ℝ ∧ Near q (v - δ • a) := by
      intro q hq
      have q1 := f q hq
      have q2 := H q (nz q hq) hq
      have np := norm_pos_iff.2 (nz q hq)
      have q3 : |⟪q, a⟫_ℝ| ≤ c45 * ‖q‖ := by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        unfold Near at q2; rw [ha] at q2; rw [mul_pow, c45_sq]; linarith [not_lt.1 q2]
      have e : ⟪q, v - δ • a⟫_ℝ = ⟪q, v⟫_ℝ - δ * ⟪q, a⟫_ℝ := by rw [inner_sub_right, inner_smul_right]
      have q4 : c45 * ‖q‖ * (1 - δ) < ⟪q, v - δ • a⟫_ℝ := by
        rw [e]; nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 q3).2 h2]
      have nn : ‖v - δ • a‖ ^ 2 = ‖v‖ ^ 2 - δ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, ha, ← hδ, mul_one, Real.norm_eq_abs, sq_abs]; ring
      have p0 : 0 ≤ c45 * ‖q‖ * (1 - δ) := mul_nonneg (by positivity) (by linarith)
      refine ⟨p0.trans_lt q4, ?_⟩
      have := pow_lt_pow_left₀ q4 p0 two_ne_zero
      unfold Near; rw [nn]
      rw [mul_pow, mul_pow, c45_sq] at this
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖q‖)]
    refine ⟨v - δ • a, ?_, ?_, fun q hq => (near q hq).2⟩
    · intro h; have := (near q0 hq0).1; rw [h] at this; simp at this
    · rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, ha, ← hδ]; simp
  obtain ⟨v1, hv1, k1⟩ := short_point ha H
  rcases le_or_gt 0 ⟪v1, a⟫_ℝ with h1 | h1
  · exact side a ha H v1 hv1 k1 h1
  have H' : ∀ q : E, q ≠ 0 → (∀ u ∈ S, c45 * ‖q‖ < ⟪q, u⟫_ℝ) → ¬Near q (-a) := fun q h0 hq hn =>
    H q h0 hq (by unfold Near at hn ⊢; simpa using hn)
  have ha' : ‖-a‖ = 1 := by rw [norm_neg, ha]
  obtain ⟨v2, hv2, k2⟩ := short_point ha' H'
  rcases le_or_gt 0 ⟪v2, -a⟫_ℝ with h2 | h2
  · obtain ⟨u, u0, ua, hu⟩ := side (-a) ha' H' v2 hv2 k2 h2
    exact ⟨u, u0, by simpa using ua, hu⟩
  -- a point of the segment is orthogonal to `a`
  rw [inner_neg_right, neg_lt_zero] at h2
  set α := ⟪v1, a⟫_ℝ
  set β := ⟪v2, a⟫_ℝ
  have d : 0 < β - α := by linarith
  let v := (β / (β - α)) • v1 + (-α / (β - α)) • v2
  have hv : v ∈ convexHull ℝ (S : Set E) := (convex_convexHull ℝ _) hv1 hv2 (by positivity)
    (div_nonneg (by linarith) d.le) (by field_simp; ring)
  obtain ⟨n1, f⟩ := hull_facts hS hv
  have near : ∀ q : E, (∀ u ∈ S, c45 * ‖q‖ < ⟪q, u⟫_ℝ) → 0 < ⟪q, v⟫_ℝ ∧ Near q v := by
    intro q hq
    have q1 := f q hq
    have p0 : 0 ≤ c45 * ‖q‖ := by positivity
    refine ⟨p0.trans_lt q1, ?_⟩
    have := pow_lt_pow_left₀ q1 p0 two_ne_zero
    rw [mul_pow, c45_sq] at this
    unfold Near
    have : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) n1
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖q‖)]
  refine ⟨v, ?_, ?_, fun q hq => (near q hq).2⟩
  · intro h; have := (near q0 hq0).1; rw [h] at this; simp at this
  · show ⟪(β / (β - α)) • v1 + (-α / (β - α)) • v2, a⟫_ℝ = 0
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    show β / (β - α) * α + -α / (β - α) * β = 0
    field_simp; ring

end EveryDirection
