import RealEmbeddings.Single
import RealEmbeddings.Metric
import Smallest.System
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! # The extra restriction at minimum size (049d, section 5) -/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace RealEmbeddings

variable {V : Type} {x : V → E}

/-- An assignment of nonzero vectors that keeps the right angles of `x`.  Different labels may get the same
line, and new right angles may appear. -/
structure Assignment (x y : V → E) : Prop where
  ne_zero : ∀ v, y v ≠ 0
  orth : ∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0

/-- The image of an uncolourable set is uncolourable; so in a system of minimum size no two labels can
fall together. -/
theorem Assignment.injective [Fintype V] (h : IsSmallestKS x) {y : V → E} (hy : Assignment x y) {v w : V}
    (hvw : v ≠ w) (r : ℝ) : y w ≠ r • y v := by
  classical
  intro e
  -- the classes of labels with the same line
  let S : Setoid V :=
    { r := fun a b => ∃ s : ℝ, y b = s • y a
      iseqv := ⟨fun a => ⟨1, by simp⟩, fun {a b} ⟨s, hs⟩ => by
          have : s ≠ 0 := by rintro rfl; exact hy.ne_zero b (by rw [hs, zero_smul])
          exact ⟨s⁻¹, by rw [hs, smul_smul, inv_mul_cancel₀ this, one_smul]⟩,
        fun {a b c} ⟨s, hs⟩ ⟨t, ht⟩ => ⟨t * s, by rw [ht, hs, smul_smul]⟩⟩ }
  have rep : ∀ a, ∃ s : ℝ, s ≠ 0 ∧ y (Quotient.mk S a).out = s • y a := fun a => by
    obtain ⟨s, hs⟩ : ∃ s : ℝ, y (Quotient.mk S a).out = s • y a := Setoid.symm (Quotient.mk_out (s := S) a)
    exact ⟨s, by rintro rfl; exact hy.ne_zero _ (by rw [hs, zero_smul]), hs⟩
  have orth : ∀ a b, ⟪y (Quotient.mk S a).out, y (Quotient.mk S b).out⟫_ℝ = 0 ↔ ⟪y a, y b⟫_ℝ = 0 := fun a b => by
    obtain ⟨s, s0, hs⟩ := rep a
    obtain ⟨t, t0, ht⟩ := rep b
    rw [hs, ht, real_inner_smul_left, real_inner_smul_right]
    simp [s0, t0]
  have diff : ∀ a b, ⟪y a, y b⟫_ℝ = 0 → Quotient.mk S a ≠ Quotient.mk S b := fun a b o h => by
    have := (orth a b).2 o
    rw [h, inner_self_eq_zero] at this
    exact hy.ne_zero _ this
  have ks : IsKS fun q : Quotient S => y q.out :=
    { ne_zero := fun q => hy.ne_zero _
      not_parallel := fun p q hpq s hs => hpq (by
        rw [← p.out_eq, ← q.out_eq]; exact Quotient.sound ⟨s, hs⟩)
      uncolourable := fun c hc => by
        obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.ks.uncolourable {a | Quotient.mk S a ∈ c}
          fun a ha b hb hab o => by
            have o' := hy.orth a b hab o
            exact hc _ ha _ hb (diff a b o') ((orth a b).2 o')
        have o1 := hy.orth _ _ h1 h4
        have o2 := hy.orth _ _ h2 h5
        have o3 := hy.orth _ _ h3 h6
        exact ⟨_, _, _, diff _ _ o1, diff _ _ o2, diff _ _ o3, (orth _ _).2 o1, (orth _ _).2 o2, (orth _ _).2 o3,
          h7, h8, h9⟩ }
  have lt : Fintype.card (Quotient S) < Fintype.card V :=
    Fintype.card_lt_of_surjective_not_injective (Quotient.mk S) Quotient.mk_surjective
      fun i => hvw (i (Quotient.sound ⟨r, e⟩))
  exact h.least _ lt ⟨Quotient S, inferInstance, _, rfl, ks⟩

/-- Compactness: a strict bound for all assignments is uniform.  `P` is a closed condition on unit vectors. -/
theorem uniform_bound [Fintype V] (f : (V → E) → ℝ) (hf : Continuous f) (m : ℝ)
    (h : ∀ y : V → E, (∀ v, ‖y v‖ = 1) → Assignment x y → f y < m) :
    ∃ δ > 0, ∀ y : V → E, (∀ v, ‖y v‖ = 1) → Assignment x y → f y ≤ m - δ := by
  let K : Set (V → E) := {y | (∀ v, ‖y v‖ = 1) ∧ ∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0}
  have cl : IsClosed K := by
    have e : K = (⋂ v, {y : V → E | ‖y v‖ = 1}) ∩
        ⋂ v, ⋂ w, ⋂ (_ : v ≠ w), ⋂ (_ : ⟪x v, x w⟫_ℝ = 0), {y : V → E | ⟪y v, y w⟫_ℝ = 0} := by
      ext y; simp [K]
    rw [e]
    refine (isClosed_iInter fun v => isClosed_eq (continuous_apply v).norm continuous_const).inter
      (isClosed_iInter fun v => isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply v).inner (continuous_apply w)) continuous_const)
  have co : IsCompact K := (isCompact_univ_pi fun _ : V => isCompact_sphere (0 : E) 1).of_isClosed_subset cl
    fun y hy v _ => by rw [mem_sphere_zero_iff_norm]; exact hy.1 v
  have as : ∀ y ∈ K, Assignment x y := fun y hy => ⟨fun v e => by
    have := hy.1 v; rw [e, norm_zero] at this; exact zero_ne_one this, hy.2⟩
  by_cases ne : K.Nonempty
  · obtain ⟨y, hy, my⟩ := co.exists_isMaxOn ne hf.continuousOn
    refine ⟨m - f y, sub_pos.2 (h y hy.1 (as y hy)), fun z z1 z2 => ?_⟩
    have := my (show z ∈ K from ⟨z1, z2.orth⟩)
    simp only [Set.mem_ofPred_eq] at this
    linarith
  · exact ⟨1, one_pos, fun z z1 z2 => (ne ⟨z, z1, z2.orth⟩).elim⟩

theorem exists_uniform {ι : Type*} [Finite ι] {P : ι → ℝ → Prop} (mono : ∀ i a b, a ≤ b → P i b → P i a)
    (h : ∀ i, ∃ δ > 0, P i δ) : ∃ δ > 0, ∀ i, P i δ := by
  choose d d0 hd using h
  by_cases ne : Nonempty ι
  · obtain ⟨i, hi⟩ := Finite.exists_min d
    exact ⟨d i, d0 i, fun j => mono j _ _ (hi j) (hd j)⟩
  · exact ⟨1, one_pos, fun i => (ne ⟨i⟩).elim⟩

/-- The unit vectors of an assignment. -/
theorem Assignment.unit {y : V → E} (hy : Assignment x y) : Assignment x (fun v => ‖y v‖⁻¹ • y v) ∧
    (∀ v, ‖‖y v‖⁻¹ • y v‖ = 1) ∧ ∀ v w, ⟪‖y v‖⁻¹ • y v, ‖y w‖⁻¹ • y w⟫_ℝ ^ 2 = cosSq (y v) (y w) := by
  have n : ∀ v, ‖y v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (hy.ne_zero v)
  refine ⟨⟨fun v => smul_ne_zero (inv_ne_zero (n v)) (hy.ne_zero v), fun v w hvw o => ?_⟩, fun v => ?_, fun v w => ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, hy.orth v w hvw o]; ring
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (n v)]
  · have := n v; have := n w
    rw [real_inner_smul_left, real_inner_smul_right, cosSq]; field_simp

/-- **Minimum size: the squared cosines of different labels stay uniformly below 1**, over all assignments
that keep the right angles. -/
theorem uniform_gap [Fintype V] (h : IsSmallestKS x) : ∃ δ > 0, ∀ y : V → E, Assignment x y →
    ∀ v w, v ≠ w → cosSq (y v) (y w) ≤ 1 - δ := by
  obtain ⟨δ, δ0, hδ⟩ := exists_uniform (ι := V × V)
    (P := fun q δ => ∀ y : V → E, Assignment x y → q.1 ≠ q.2 → cosSq (y q.1) (y q.2) ≤ 1 - δ)
    (fun q a b hab hb y hy hq => by linarith [hb y hy hq]) (fun q => by
      by_cases hq : q.1 = q.2
      · exact ⟨1, one_pos, fun _ _ h => (h hq).elim⟩
      obtain ⟨δ, δ0, hδ⟩ := uniform_bound (x := x) (fun y => ⟪y q.1, y q.2⟫_ℝ ^ 2)
        (((continuous_apply q.1).inner (continuous_apply q.2)).pow 2) 1 fun y y1 hy => by
          have b := hy.injective h hq
          have c : cosSq (y q.1) (y q.2) = ⟪y q.1, y q.2⟫_ℝ ^ 2 := by rw [cosSq, y1, y1]; norm_num
          have le : ⟪y q.1, y q.2⟫_ℝ ^ 2 ≤ 1 := by
            have := abs_real_inner_le_norm (y q.1) (y q.2)
            rw [y1, y1, mul_one] at this
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
          refine lt_of_le_of_ne le fun e => ?_
          rw [← c, cosSq_eq_one (hy.ne_zero _) (hy.ne_zero _)] at e
          obtain ⟨r, hr⟩ := e
          exact b r hr
      refine ⟨δ, δ0, fun y hy _ => ?_⟩
      obtain ⟨u1, u2, u3⟩ := hy.unit
      rw [← u3]; exact hδ _ u2 u1)
  exact ⟨δ, δ0, fun y hy v w hvw => hδ (v, w) y hy hvw⟩

theorem SameGraph.assignment {y : V → E} (h : SameGraph x y) : Assignment x y :=
  ⟨h.ne_zero, fun v w _ o => (h.orth v w).2 o⟩

/-- **Over all real embeddings of `F`** the images of the squared cosines of different rays stay below `1 - δ`. -/
theorem uniform_gap_embeddings [Fintype V] (h : IsSmallestKS x) : ∃ δ > 0, ∀ σ : cosField x →+* ℝ,
    ∀ v w, v ≠ w → σ (cosF x v w) ≤ 1 - δ := by
  obtain ⟨δ, δ0, hδ⟩ := uniform_gap h
  refine ⟨δ, δ0, fun σ v w hvw => ?_⟩
  obtain ⟨x', s, i⟩ := exists_image h.ks σ
  rw [← i]; exact hδ x' s.assignment v w hvw

/-- **If moreover the number of right angles is maximal** (no assignment to the labels of a minimum system has a new
right angle), the squared cosines of non-orthogonal rays stay uniformly positive. -/
theorem uniform_positive [Fintype V] (hmax : ∀ y : V → E, Assignment x y → ∀ v w, ⟪y v, y w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0) :
    ∃ δ > 0, ∀ y : V → E, Assignment x y → ∀ v w, ⟪x v, x w⟫_ℝ ≠ 0 → δ ≤ cosSq (y v) (y w) := by
  obtain ⟨δ, δ0, hδ⟩ := exists_uniform (ι := V × V)
    (P := fun q δ => ∀ y : V → E, Assignment x y → ⟪x q.1, x q.2⟫_ℝ ≠ 0 → δ ≤ cosSq (y q.1) (y q.2))
    (fun q a b hab hb y hy hq => hab.trans (hb y hy hq)) (fun q => by
      by_cases hq : ⟪x q.1, x q.2⟫_ℝ = 0
      · exact ⟨1, one_pos, fun _ _ h => (h hq).elim⟩
      obtain ⟨δ, δ0, hδ⟩ := uniform_bound (x := x) (fun y => -⟪y q.1, y q.2⟫_ℝ ^ 2)
        (((continuous_apply q.1).inner (continuous_apply q.2)).pow 2).neg 0 fun y _ hy => by
          have : ⟪y q.1, y q.2⟫_ℝ ≠ 0 := fun e => hq (hmax y hy _ _ e)
          have := pow_pos (abs_pos.2 this) 2
          rw [sq_abs] at this; linarith
      refine ⟨δ, δ0, fun y hy _ => ?_⟩
      obtain ⟨u1, u2, u3⟩ := hy.unit
      rw [← u3]; linarith [hδ _ u2 u1])
  exact ⟨δ, δ0, fun y hy v w hvw => hδ (v, w) y hy hvw⟩

/-- A minimum system with the largest number of right angles meets the hypothesis of `uniform_positive`. -/
theorem max_edges [Fintype V] [DecidableEq V] (h : IsSmallestKS x)
    (hm : ∀ y : V → E, IsKS y → {q : V × V | ⟪y q.1, y q.2⟫_ℝ = 0}.ncard ≤ {q : V × V | ⟪x q.1, x q.2⟫_ℝ = 0}.ncard)
    {y : V → E} (hy : Assignment x y) (v w : V) (o : ⟪y v, y w⟫_ℝ = 0) : ⟪x v, x w⟫_ℝ = 0 := by
  have sub : {q : V × V | ⟪x q.1, x q.2⟫_ℝ = 0} ⊆ {q : V × V | ⟪y q.1, y q.2⟫_ℝ = 0} := fun q hq =>
    hy.orth _ _ (fun e => by
      have : ⟪x q.1, x q.2⟫_ℝ = 0 := hq
      rw [e, inner_self_eq_zero] at this; exact h.ks.ne_zero _ this) hq
  have ks : IsKS y :=
    { ne_zero := hy.ne_zero
      not_parallel := fun v w hvw r => hy.injective h hvw r
      uncolourable := fun c hc => by
        obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7⟩ := h.ks.uncolourable c
          fun a ha b hb hab o => hc a ha b hb hab (hy.orth a b hab o)
        exact ⟨u, v, w, h1, h2, h3, hy.orth _ _ h1 h4, hy.orth _ _ h2 h5, hy.orth _ _ h3 h6, h7⟩ }
  have e := Set.eq_of_subset_of_ncard_le sub (hm y ks) (Set.toFinite _)
  have : (v, w) ∈ {q : V × V | ⟪x q.1, x q.2⟫_ℝ = 0} := by rw [e]; exact o
  exact this

/-! ### Cross ratios -/

/-- For vectors orthogonal to `n`: `det(n,p,r)² = |n|² |p|² |r|² (1 - c(p,r))`. -/
theorem det3_sq {n p r : E} (hp : ⟪p, n⟫_ℝ = 0) (hr : ⟪r, n⟫_ℝ = 0) (p0 : p ≠ 0) (r0 : r ≠ 0) :
    det3 n p r ^ 2 = ‖n‖ ^ 2 * ‖p‖ ^ 2 * ‖r‖ ^ 2 * (1 - cosSq p r) := by
  have np := norm_ne_zero_iff.2 p0; have nr := norm_ne_zero_iff.2 r0
  have e : ‖n‖ ^ 2 * ‖p‖ ^ 2 * ‖r‖ ^ 2 * (1 - cosSq p r) = ‖n‖ ^ 2 * (‖p‖ ^ 2 * ‖r‖ ^ 2 - ⟪p, r⟫_ℝ ^ 2) := by
    rw [cosSq]; field_simp
  rw [e, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have id : det3 n p r ^ 2 = ⟪n, n⟫_ℝ * (⟪p, p⟫_ℝ * ⟪r, r⟫_ℝ - ⟪p, r⟫_ℝ ^ 2) - ⟪p, n⟫_ℝ * (⟪p, n⟫_ℝ * ⟪r, r⟫_ℝ - ⟪p, r⟫_ℝ * ⟪r, n⟫_ℝ) +
      ⟪r, n⟫_ℝ * (⟪p, n⟫_ℝ * ⟪p, r⟫_ℝ - ⟪p, p⟫_ℝ * ⟪r, n⟫_ℝ) := by
    simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  rw [id, hp, hr]; ring

/-- The square of the cross ratio of four coplanar rays in terms of squared cosines, and that of `1 - CR`. -/
theorem cross_sq {n p q r s : E} (n0 : n ≠ 0) (hp : ⟪p, n⟫_ℝ = 0) (hq : ⟪q, n⟫_ℝ = 0) (hr : ⟪r, n⟫_ℝ = 0)
    (hs : ⟪s, n⟫_ℝ = 0) (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (s0 : s ≠ 0) (ps : cosSq p s ≠ 1) (qr : cosSq q r ≠ 1) :
    crossRatio n p q r s ^ 2 = (1 - cosSq p r) * (1 - cosSq q s) / ((1 - cosSq p s) * (1 - cosSq q r)) ∧
    (1 - crossRatio n p q r s) ^ 2 = (1 - cosSq p q) * (1 - cosSq r s) / ((1 - cosSq p s) * (1 - cosSq q r)) := by
  have nn := norm_ne_zero_iff.2 n0; have np := norm_ne_zero_iff.2 p0; have nq := norm_ne_zero_iff.2 q0
  have nr := norm_ne_zero_iff.2 r0; have ns := norm_ne_zero_iff.2 s0
  have a := sub_ne_zero.2 ps.symm; have b := sub_ne_zero.2 qr.symm
  have d1 : det3 n p s ≠ 0 := fun h => by
    have := det3_sq hp hs p0 s0
    rw [h] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 nn) (pow_ne_zero 2 np)) (pow_ne_zero 2 ns)) a
      (by rw [← this]; ring)
  have d2 : det3 n q r ≠ 0 := fun h => by
    have := det3_sq hq hr q0 r0
    rw [h] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 nn) (pow_ne_zero 2 nq)) (pow_ne_zero 2 nr)) b
      (by rw [← this]; ring)
  -- Plücker relation
  have pl : det3 n p s * det3 n q r - det3 n p r * det3 n q s = -(det3 n p q * det3 n r s) := by
    simp only [det3]; ring
  have one : 1 - crossRatio n p q r s = -(det3 n p q * det3 n r s) / (det3 n p s * det3 n q r) := by
    rw [crossRatio, ← pl]; field_simp
  constructor
  · rw [crossRatio, div_pow, mul_pow, mul_pow, det3_sq hp hr p0 r0, det3_sq hq hs q0 s0, det3_sq hp hs p0 s0,
      det3_sq hq hr q0 r0]
    field_simp
  · rw [one, div_pow, neg_sq, mul_pow, mul_pow, det3_sq hp hq p0 q0, det3_sq hr hs r0 s0, det3_sq hp hs p0 s0,
      det3_sq hq hr q0 r0]
    field_simp

/-- A cross ratio of rays of `x`, as an element of `F`. -/
noncomputable def crossF (hx : IsKS x) (z p q r s : V) : cosField x :=
  ⟨crossRatio (x z) (x p) (x q) (x r) (x s), by
    rw [← crossField_eq hx]; exact Subfield.subset_closure ⟨z, p, q, r, s, rfl⟩⟩

theorem quotient_bounds {δ a b c d : ℝ} (δ0 : 0 < δ) (a1 : δ ≤ a) (b1 : δ ≤ b) (c1 : 0 < c) (d1 : 0 < d) (c2 : c ≤ 1)
    (d2 : d ≤ 1) {t : ℝ} (h : t ^ 2 = a * b / (c * d)) : δ ≤ |t| := by
  have cd : 0 < c * d := mul_pos c1 d1
  have : δ ^ 2 ≤ |t| ^ 2 := by
    rw [sq_abs, h, le_div_iff₀ cd]
    have h1 : c * d ≤ 1 := mul_le_one₀ c2 d1.le d2
    have h2 : δ * δ ≤ a * b := mul_le_mul a1 b1 δ0.le (δ0.le.trans a1)
    have h3 : δ ^ 2 * (c * d) ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    nlinarith
  exact le_of_sq_le_sq this (abs_nonneg t) 

/-- **Minimum size: a cross ratio of four different rays in one plane stays away from 0, 1 and infinity under all
real embeddings of `F`**; `z` is a ray of `x` outside the plane (its choice does not matter: `cross_plane`). -/
theorem uniform_cross [Fintype V] (h : IsSmallestKS x) : ∃ δ > 0, ∀ (σ : cosField x →+* ℝ) (n : E) (z p q r s : V),
    ⟪x p, n⟫_ℝ = 0 → ⟪x q, n⟫_ℝ = 0 → ⟪x r, n⟫_ℝ = 0 → ⟪x s, n⟫_ℝ = 0 → ⟪x z, n⟫_ℝ ≠ 0 →
    p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
    δ ≤ |σ (crossF h.ks z p q r s)| ∧ |σ (crossF h.ks z p q r s)| ≤ δ⁻¹ ∧ δ ≤ |1 - σ (crossF h.ks z p q r s)| := by
  obtain ⟨δ, δ0, hδ⟩ := uniform_gap_embeddings h
  have hx := h.ks
  refine ⟨δ, δ0, fun σ n z p q r s hp hq hr hs hz pq pr ps qr qs rs => ?_⟩
  have n0 : n ≠ 0 := by rintro rfl; exact hz (inner_zero_right _)
  have c1 : ∀ v w, v ≠ w → cosSq (x v) (x w) ≠ 1 := fun v w hvw e => by
    obtain ⟨t, ht⟩ := (cosSq_eq_one (hx.ne_zero v) (hx.ne_zero w)).1 e
    exact hx.not_parallel v w hvw t ht
  obtain ⟨e1, e2⟩ := cross_sq n0 hp hq hr hs (hx.ne_zero p) (hx.ne_zero q) (hx.ne_zero r) (hx.ne_zero s) (c1 p s ps) (c1 q r qr)
  rw [← cross_plane hp hq hr hs hz] at e1 e2
  set C := crossF h.ks z p q r s
  have f1 : C ^ 2 = (1 - cosF x p r) * (1 - cosF x q s) / ((1 - cosF x p s) * (1 - cosF x q r)) := Subtype.ext e1
  have f2 : (1 - C) ^ 2 = (1 - cosF x p q) * (1 - cosF x r s) / ((1 - cosF x p s) * (1 - cosF x q r)) := Subtype.ext e2
  have g1 := congrArg σ f1
  have g2 := congrArg σ f2
  simp only [map_pow, map_div₀, map_mul, map_sub, map_one] at g1 g2
  have lo : ∀ v w, v ≠ w → δ ≤ 1 - σ (cosF x v w) := fun v w hvw => by linarith [hδ σ v w hvw]
  have up : ∀ v w, 1 - σ (cosF x v w) ≤ 1 := fun v w => by linarith [(image_bounds hx σ v w).1]
  have po : ∀ v w, v ≠ w → 0 < 1 - σ (cosF x v w) := fun v w hvw => δ0.trans_le (lo v w hvw)
  refine ⟨quotient_bounds δ0 (lo p r pr) (lo q s qs) (po p s ps) (po q r qr) (up p s) (up q r) g1, ?_,
    quotient_bounds δ0 (lo p q pq) (lo r s rs) (po p s ps) (po q r qr) (up p s) (up q r) g2⟩
  have inv : (σ C)⁻¹ ^ 2 = (1 - σ (cosF x p s)) * (1 - σ (cosF x q r)) / ((1 - σ (cosF x p r)) * (1 - σ (cosF x q s))) := by
    rw [inv_pow, g1, inv_div]
  have b := quotient_bounds δ0 (lo p s ps) (lo q r qr) (po p r pr) (po q s qs) (up p r) (up q s) inv
  rw [abs_inv] at b
  have pos : 0 < |σ C| := by
    rcases (abs_nonneg (σ C)).lt_or_eq with h | h
    · exact h
    · rw [← h, inv_zero] at b; linarith
  exact (le_inv_comm₀ δ0 pos).1 b

/-- A number of `F` whose images under the real embeddings of `F` are bounded, and a subfield `K₀` with real
embeddings that take it to arbitrarily large values: `[F : K₀]` is even, or infinite. -/
theorem even_of_unbounded {F K₀ : Subfield ℝ} (le : K₀ ≤ F) {t : ℝ} (ht : t ∈ K₀) {B : ℝ}
    (hB : ∀ σ : F →+* ℝ, |σ ⟨t, le ht⟩| ≤ B) (h : ∃ τ : K₀ →+* ℝ, B < |τ ⟨t, ht⟩|) : Even (K₀.relfinrank F) := by
  by_contra odd
  rw [Nat.not_even_iff_odd] at odd
  obtain ⟨τ, hτ⟩ := h
  letI : Algebra K₀ F := (Subfield.inclusion le).toAlgebra
  rw [relfinrank_incl le] at odd
  obtain ⟨σ, hσ⟩ := extends_of_odd odd τ
  have e : σ ⟨t, le ht⟩ = τ ⟨t, ht⟩ := by rw [← hσ]; rfl
  have := hB σ
  rw [e] at this
  exact absurd hτ (not_lt.2 this)

/-- Two families of independent elements: the fields they generate are isomorphic. -/
theorem independent_hom {k L ι : Type*} [Field k] [Field L] [Algebra k L] {T T' : ι → L} (hT : AlgebraicIndependent k T)
    (hT' : AlgebraicIndependent k T') : ∃ φ : IntermediateField.adjoin k (Set.range T) →ₐ[k] L,
      ∀ i, φ ⟨T i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ = T' i := by
  refine ⟨(IntermediateField.adjoin k (Set.range T')).val.comp
    ((hT.aevalEquivField).symm.trans hT'.aevalEquivField).toAlgHom, fun i => ?_⟩
  have h1 : hT.aevalEquivField (algebraMap (MvPolynomial ι k) _ (MvPolynomial.X i)) =
      ⟨T i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ := Subtype.ext (by simp)
  have h2 : ((hT'.aevalEquivField (algebraMap (MvPolynomial ι k) _ (MvPolynomial.X i)) :
      IntermediateField.adjoin k (Set.range T')) : L) = T' i := by simp
  rw [← h2, ← h1]
  show ((hT'.aevalEquivField (hT.aevalEquivField.symm (hT.aevalEquivField _)) :
    IntermediateField.adjoin k (Set.range T')) : L) = _
  rw [AlgEquiv.symm_apply_apply]

/-- One of several algebraically independent numbers can be made large by a real embedding of their field. -/
theorem large_embedding {ι : Type*} {T : ι → ℝ} (hT : AlgebraicIndependent ℚ T) (i : ι) (B : ℝ) :
    ∃ τ : Subfield.closure (Set.range T) →+* ℝ, B < |τ ⟨T i, Subfield.subset_closure ⟨i, rfl⟩⟩| := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (B - T i)
  let T' : ι → ℝ := fun j => if j = i then T i + m else T j
  -- a shift of one variable
  have inj : AlgebraicIndependent ℚ T' := by
    let up : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
      MvPolynomial.aeval fun j => if j = i then MvPolynomial.X i + MvPolynomial.C (m : ℚ) else MvPolynomial.X j
    let dn : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
      MvPolynomial.aeval fun j => if j = i then MvPolynomial.X i - MvPolynomial.C (m : ℚ) else MvPolynomial.X j
    have ud : dn.comp up = AlgHom.id ℚ _ := by
      ext1 j
      by_cases h : j = i <;> simp [up, dn, h]
    have ui : Function.Injective up := Function.LeftInverse.injective (g := dn) fun p => DFunLike.congr_fun ud p
    have e : (MvPolynomial.aeval T' : MvPolynomial ι ℚ →ₐ[ℚ] ℝ) = (MvPolynomial.aeval T).comp up := by
      ext1 j
      by_cases h : j = i <;> simp [up, T', h]
    show Function.Injective (MvPolynomial.aeval T' : MvPolynomial ι ℚ →ₐ[ℚ] ℝ)
    rw [e]; exact fun a b h => ui (hT h)
  obtain ⟨φ, hφ⟩ := independent_hom hT inj
  have le : Subfield.closure (Set.range T) ≤ (IntermediateField.adjoin ℚ (Set.range T)).toSubfield :=
    Subfield.closure_le.2 (IntermediateField.subset_adjoin ℚ _)
  refine ⟨φ.toRingHom.comp (Subfield.inclusion le), ?_⟩
  show B < |φ ⟨T i, _⟩|
  rw [hφ]
  have : T' i = T i + m := by simp [T']
  rw [this]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- **Minimum size: algebraically independent numbers `T` of `F`, one of which is a cross ratio of four rays in one
plane: `[F : ℚ(T)]` is even (or infinite).**  In particular `F` is not `ℚ(T)`. -/
theorem even_of_cross_ratio [Fintype V] (h : IsSmallestKS x) {n : E} {z p q r s : V}
    (hp : ⟪x p, n⟫_ℝ = 0) (hq : ⟪x q, n⟫_ℝ = 0) (hr : ⟪x r, n⟫_ℝ = 0) (hs : ⟪x s, n⟫_ℝ = 0) (hz : ⟪x z, n⟫_ℝ ≠ 0)
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s)
    {ι : Type*} {T : ι → ℝ} (hT : AlgebraicIndependent ℚ T) (hF : ∀ j, T j ∈ cosField x) (i : ι)
    (hi : T i = crossRatio (x z) (x p) (x q) (x r) (x s)) :
    Even ((Subfield.closure (Set.range T)).relfinrank (cosField x)) ∧ Subfield.closure (Set.range T) ≠ cosField x := by
  obtain ⟨δ, δ0, hδ⟩ := uniform_cross h
  have le : Subfield.closure (Set.range T) ≤ cosField x := Subfield.closure_le.2 (by rintro _ ⟨j, rfl⟩; exact hF j)
  have ev : Even ((Subfield.closure (Set.range T)).relfinrank (cosField x)) := by
    refine even_of_unbounded le (Subfield.subset_closure ⟨i, rfl⟩) (B := δ⁻¹) (fun σ => ?_) (large_embedding hT i _)
    have := (hδ σ n z p q r s hp hq hr hs hz pq pr ps qr qs rs).2.1
    have e : (⟨T i, le (Subfield.subset_closure ⟨i, rfl⟩)⟩ : cosField x) = crossF h.ks z p q r s := Subtype.ext hi
    rwa [e]
  refine ⟨ev, fun e => ?_⟩
  rw [e, Subfield.relfinrank_self] at ev
  exact absurd ev (by decide)

/-- **Any Kochen-Specker system**, not only of minimum size: algebraically independent numbers `T` of `F`, one of which
is a squared cosine of two rays: `[F : ℚ(T)]` is even (or infinite).  With `F = ℚ(s)`, `s` transcendental, and `T` one
nonconstant squared cosine this is the last remark of section 5: as a rational function of `s` it has even degree. -/
theorem even_of_transcendental_cosine (hx : IsKS x) {ι : Type*} {T : ι → ℝ} (hT : AlgebraicIndependent ℚ T)
    (hF : ∀ j, T j ∈ cosField x) (i : ι) {v w : V} (hi : T i = cosSq (x v) (x w)) :
    Even ((Subfield.closure (Set.range T)).relfinrank (cosField x)) ∧ Subfield.closure (Set.range T) ≠ cosField x := by
  have le : Subfield.closure (Set.range T) ≤ cosField x := Subfield.closure_le.2 (by rintro _ ⟨j, rfl⟩; exact hF j)
  have ev : Even ((Subfield.closure (Set.range T)).relfinrank (cosField x)) := by
    refine even_of_unbounded le (Subfield.subset_closure ⟨i, rfl⟩) (B := 1) (fun σ => ?_) (large_embedding hT i _)
    have b := image_bounds hx σ v w
    have e : (⟨T i, le (Subfield.subset_closure ⟨i, rfl⟩)⟩ : cosField x) = cosF x v w := Subtype.ext hi
    rw [e, abs_of_nonneg b.1]; exact b.2.1
  refine ⟨ev, fun e => ?_⟩
  rw [e, Subfield.relfinrank_self] at ev
  exact absurd ev (by decide)

end RealEmbeddings
