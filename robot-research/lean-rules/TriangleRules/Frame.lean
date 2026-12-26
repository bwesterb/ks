import TriangleRules.Coord

/-! The frame lemma (theorem F of the hand proof). -/

open scoped InnerProductSpace

namespace TriangleRules

theorem inner_eq (x y : E) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- Coordinates in a frame. -/
theorem IsFrame.repr {a b c : E} (h : IsFrame a b c) (u : E) :
    u = ⟪u, a⟫_ℝ • a + ⟪u, b⟫_ℝ • b + ⟪u, c⟫_ℝ • c := by
  obtain ⟨na, nb, nc, ab, ac, bc⟩ := h
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  have hv : Orthonormal ℝ ![a, b, c] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [na, nb, nc]
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [ab, ac, bc, ba, ca, cb]
  let B0 := basisOfOrthonormalOfCardEqFinrank hv (by simp)
  have hB0 : Orthonormal ℝ B0 := by
    rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hv
  let B := B0.toOrthonormalBasis hB0
  have hB : ∀ i, B i = ![a, b, c] i := by intro i; simp [B, B0]
  have := B.sum_repr u
  simp only [Fin.sum_univ_three, hB, B.repr_apply_apply] at this
  simpa [real_inner_comm] using this.symm

theorem IsFrame.inner {a b c : E} (h : IsFrame a b c) (u w : E) :
    ⟪u, w⟫_ℝ = ⟪u, a⟫_ℝ * ⟪w, a⟫_ℝ + ⟪u, b⟫_ℝ * ⟪w, b⟫_ℝ + ⟪u, c⟫_ℝ * ⟪w, c⟫_ℝ := by
  conv_lhs => rw [h.repr u]
  simp only [inner_add_left, real_inner_smul_left]
  rw [real_inner_comm w a, real_inner_comm w b, real_inner_comm w c]

theorem IsFrame.ne {a b c : E} (h : IsFrame a b c) {u : E} (hu : u ≠ 0) :
    ¬(⟪u, a⟫_ℝ = 0 ∧ ⟪u, b⟫_ℝ = 0 ∧ ⟪u, c⟫_ℝ = 0) := by
  rintro ⟨h1, h2, h3⟩
  apply hu; rw [h.repr u, h1, h2, h3]; simp

section triple
variable {a b c u v w : E} (h : IsFrame a b c)
include h

/-- Lemma 1. -/
theorem class_not_orth {k : Fin 4} (hu : InClass a b c k u) (hv : InClass a b c k v) :
    ⟪u, v⟫_ℝ ≠ 0 := by
  have := pos_not_orth hu hv
  rw [h.inner]
  intro h0; apply this
  linear_combination h0 + (⟪u, a⟫_ℝ * ⟪v, a⟫_ℝ) * sg_sq k 0 + (⟪u, b⟫_ℝ * ⟪v, b⟫_ℝ) * sg_sq k 1
    + (⟪u, c⟫_ℝ * ⟪v, c⟫_ℝ) * sg_sq k 2

/-- Lemma 2: a base without a member in class `k` is the frame or off the planes. -/
theorem base_miss (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (uv : ⟪u, v⟫_ℝ = 0)
    (uw : ⟪u, w⟫_ℝ = 0) (vw : ⟪v, w⟫_ℝ = 0) {k : Fin 4} (nu : ¬InClass a b c k u)
    (nv : ¬InClass a b c k v) (nw : ¬InClass a b c k w)
    (hF : ¬(OnAxis a b c u ∧ OnAxis a b c v ∧ OnAxis a b c w)) : OffPlanes a b c u := by
  have s0 := sg_ne k 0; have s1 := sg_ne k 1; have s2 := sg_ne k 2
  have e : ∀ {p q : E}, ⟪p, q⟫_ℝ = 0 → sg k 0 * ⟪p, a⟫_ℝ * (sg k 0 * ⟪q, a⟫_ℝ)
      + sg k 1 * ⟪p, b⟫_ℝ * (sg k 1 * ⟪q, b⟫_ℝ) + sg k 2 * ⟪p, c⟫_ℝ * (sg k 2 * ⟪q, c⟫_ℝ) = 0 := by
    intro p q hpq
    rw [h.inner] at hpq
    linear_combination hpq + (⟪p, a⟫_ℝ * ⟪q, a⟫_ℝ) * sg_sq k 0 + (⟪p, b⟫_ℝ * ⟪q, b⟫_ℝ) * sg_sq k 1
      + (⟪p, c⟫_ℝ * ⟪q, c⟫_ℝ) * sg_sq k 2
  by_contra hoff
  apply hF
  have := triple_case (p1 := sg k 0 * ⟪u, a⟫_ℝ) (p2 := sg k 1 * ⟪u, b⟫_ℝ) (p3 := sg k 2 * ⟪u, c⟫_ℝ)
    (by simpa [s0, s1, s2] using h.ne hu)
    (by simpa [s0, s1, s2] using h.ne hv) (by simpa [s0, s1, s2] using h.ne hw)
    (e uv) (e uw) (e vw) nu nv nw
    (by simp only [mul_eq_zero, s0, s1, s2, false_or]; unfold OffPlanes at hoff; tauto)
  simpa [Axis, OnAxis, s0, s1, s2] using this

/-- Lemma 2 (c): a base off the planes misses only one class. -/
theorem miss_unique (hu : OffPlanes a b c u) (hv : OffPlanes a b c v) (hw : OffPlanes a b c w)
    (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) (vw : ⟪v, w⟫_ℝ = 0) {k l : Fin 4} (hkl : l ≠ k)
    (nu : ¬InClass a b c k u) (nv : ¬InClass a b c k v) (nw : ¬InClass a b c k w)
    (nu' : ¬InClass a b c l u) (nv' : ¬InClass a b c l v) (nw' : ¬InClass a b c l w) : False := by
  obtain ⟨i, hi⟩ : ∃ i, InClass a b c i u := exists_class hu.1 hu.2.1 hu.2.2
  obtain ⟨j, hj⟩ : ∃ i, InClass a b c i v := exists_class hv.1 hv.2.1 hv.2.2
  obtain ⟨m, hm⟩ : ∃ i, InClass a b c i w := exists_class hw.1 hw.2.1 hw.2.2
  have ij : i ≠ j := by rintro rfl; exact class_not_orth h hi hj uv
  have im : i ≠ m := by rintro rfl; exact class_not_orth h hi hm uw
  have jm : j ≠ m := by rintro rfl; exact class_not_orth h hj hm vw
  have : i ≠ k := by rintro rfl; exact nu hi
  have : j ≠ k := by rintro rfl; exact nv hj
  have : m ≠ k := by rintro rfl; exact nw hm
  have : i ≠ l := by rintro rfl; exact nu' hi
  have : j ≠ l := by rintro rfl; exact nv' hj
  have : m ≠ l := by rintro rfl; exact nw' hm
  omega

end triple

theorem frameLemma : FrameLemma := by
  intro V x T a b c hT hU h hF
  have key : ∀ k : Fin 4, ∃ t ∈ T, (∀ v ∈ t, OffPlanes a b c (x v)) ∧
      (∀ v ∈ t, ¬InClass a b c k (x v)) ∧ ∀ l ≠ k, ∃ v ∈ t, InClass a b c l (x v) := by
    classical
    intro k
    obtain ⟨t, ht, hm⟩ := hU {v | InClass a b c k (x v)}
      (fun v hv w hw _ => class_not_orth h hv hw)
    obtain ⟨h3, h0, ho⟩ := hT t ht
    obtain ⟨v0, hv0, hax⟩ := hF t ht
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 h3
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq] at hm h0
    have uv := ho u (by simp) v (by simp) huv
    have uw := ho u (by simp) w (by simp) huw
    have vw := ho v (by simp) w (by simp) hvw
    have vu : ⟪x v, x u⟫_ℝ = 0 := by rw [real_inner_comm]; exact uv
    have wu : ⟪x w, x u⟫_ℝ = 0 := by rw [real_inner_comm]; exact uw
    have wv : ⟪x w, x v⟫_ℝ = 0 := by rw [real_inner_comm]; exact vw
    have hax' : ¬(OnAxis a b c (x u) ∧ OnAxis a b c (x v) ∧ OnAxis a b c (x w)) := by
      rintro ⟨a1, a2, a3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv0
      rcases hv0 with rfl | rfl | rfl <;> exact hax ‹_›
    have ou := base_miss h h0.1 h0.2.1 h0.2.2 uv uw vw hm.1 hm.2.1 hm.2.2 hax'
    have ov := base_miss h h0.2.1 h0.1 h0.2.2 vu vw uw hm.2.1 hm.1 hm.2.2 (by tauto)
    have ow := base_miss h h0.2.2 h0.1 h0.2.1 wu wv uv hm.2.2 hm.1 hm.2.1 (by tauto)
    refine ⟨_, ht, by simp [ou, ov, ow], by simp [hm], ?_⟩
    intro l hl
    by_contra hc
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      not_or] at hc
    exact miss_unique h ou ov ow uv uw vw hl hm.1 hm.2.1 hm.2.2 hc.1 hc.2.1 hc.2.2
  choose t ht ho hm hc using key
  refine ⟨t, ?_, fun k => ⟨ht k, ho k, hm k, hc k⟩⟩
  intro k l hkl
  by_contra hne
  obtain ⟨v, hv, hv'⟩ := hc k l (Ne.symm hne)
  exact hm l v (hkl ▸ hv) hv'

end TriangleRules
