import ThreePoles.Classes

/-! # Three perpendicular poles, each missing one base (math-model 085, section 1) -/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake
open TouchingIslands (used mult sel)

namespace ThreePoles
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {p : Fin 3 → E}

/-- **At most one pole of a frame selects a ray.** -/
theorem one_label (hp : Orthonormal ℝ p) {i j : Fin 3} {v : V} (hi : v ∈ labels x T p i) (hj : v ∈ labels x T p j) : i = j := by
  by_contra ij
  exact cap_not_orth le_rfl (p := x v) (u := p i) (v := p j) (by
      have := near_iff_cap.1 hi.2; unfold Cap at this ⊢; rw [real_inner_comm]; linarith) (by
      have := near_iff_cap.1 hj.2; unfold Cap at this ⊢; rw [real_inner_comm]; linarith) (hp.2 ij)

/-- **A frame of good poles gives three classes.**  No colouring hypothesis. -/
theorem GoodFrame.classes (h : GoodFrame x T p) : ThreeClasses (orthGraph x) T (labels x T p) where
  sub _ _ hv := hv.1
  indep i := TouchingIslands.sel_indep (p i)
  disjoint _ _ _ hi hj := one_label h.orthonormal hi hj
  one i := by rw [labels, TouchingIslands.failing_sel]; exact h.good i

/-- **Positive inner products inside a class**: the rays can be oriented, all at once, towards their poles. -/
theorem exists_orientation (hp : Orthonormal ℝ p) : ∃ s, Oriented x T p s := by
  let s : V → ℝ := fun v => if ∃ i, v ∈ labels x T p i ∧ ⟪p i, x v⟫_ℝ < 0 then -1 else 1
  have hs : ∀ v, s v = 1 ∨ s v = -1 := fun v => by simp only [s]; split_ifs <;> simp
  have pos : ∀ i, ∀ v ∈ labels x T p i, 0 < ⟪p i, s v • x v⟫_ℝ := by
    intro i v hv
    have ne := cap_ne (by norm_num) (near_iff_cap.1 hv.2)
    rw [real_inner_smul_right]
    by_cases e : ∃ j, v ∈ labels x T p j ∧ ⟪p j, x v⟫_ℝ < 0
    · have : s v = -1 := ite_eq_left e
      obtain ⟨j, hj, k⟩ := e
      obtain rfl := one_label hp hj hv
      rw [this]; linarith
    · have : s v = 1 := ite_eq_right e
      push Not at e
      rw [this, one_mul]
      exact lt_of_le_of_ne (e i hv) ne.symm
  refine ⟨s, hs, pos, fun i v hv w hw => ?_⟩
  have key := cap_sign le_rfl (near_iff_cap.1 hv.2) (near_iff_cap.1 hw.2)
  have a := pos i v hv
  have b := pos i w hw
  rw [real_inner_smul_right] at a b
  rw [real_inner_smul_left, real_inner_smul_right]
  have m := mul_pos a b
  have e : s v ^ 2 = 1 := by rcases hs v with k | k <;> rw [k] <;> norm_num
  have e' : s w ^ 2 = 1 := by rcases hs w with k | k <;> rw [k] <;> norm_num
  refine (mul_pos_iff_of_pos_left m).1 (key.trans_eq ?_)
  linear_combination (-(⟪p i, x v⟫_ℝ * ⟪p i, x w⟫_ℝ * ⟪x v, x w⟫_ℝ)) * (s w ^ 2 * e + e')

/-- **Section 1 of 085, any number of bases**: a frame of good poles, no colouring hypothesis. -/
theorem frame_pattern (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (h : GoodFrame x T p) :
    Pattern (orthGraph x) T (labels x T p) ∧ ∃ s, Oriented x T p s :=
  ⟨pattern hT h.classes, exists_orientation h.orthonormal⟩

/-- **Section 1 of 085, uncolourable lists**: every unlabelled ray has neighbours with all three labels, and every ray of a missed base has a
blocker in a base disjoint from it. -/
theorem frame_uncolourable (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hU : GraphUncolourable (orthGraph x) T)
    (h : GoodFrame x T p) : SeesAll (orthGraph x) T (labels x T p) ∧ DisjointBlockers (orthGraph x) T (labels x T p) :=
  ⟨sees_all hT h.classes hU, disjoint_blockers hT h.classes hU
    (TouchingIslands.RaySystem.sys ⟨hx, fun v => hx.ne_zero v, hT, hU⟩).noRing⟩

/-- **The flat case**: if no ray is in more than two bases, the unlabelled rays are one ray in two bases and one in a single base, or three
rays in a single base each. -/
theorem frame_flat (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (h : GoodFrame x T p) (hf : ∀ v, mult T v ≤ 2) :
    (∃ a b, a ≠ b ∧ unlabelled T (labels x T p) = {a, b} ∧ mult T a = 2 ∧ mult T b = 1) ∨
      ((unlabelled T (labels x T p)).card = 3 ∧ ∀ v ∈ unlabelled T (labels x T p), mult T v = 1) := by
  rcases (pattern hT h.classes).kinds with ⟨a, -, k⟩ | k
  · have := hf a; omega
  · exact k

/-- **Twelve bases on at most 32 rays without a colouring**, under the one hypothesis `FrameOfGoodPoles` (the averaging part of 085): such a frame
exists, with everything above; each class has weight 11 and at least nine bases show all three labels. -/
theorem twelve_bases (H : FrameOfGoodPoles) [Fintype V] (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t)
    (hU : GraphUncolourable (orthGraph x) T) (h12 : T.card = 12) (hn : (covered T).card ≤ 32) :
    ∃ p, GoodFrame x T p ∧ Pattern (orthGraph x) T (labels x T p) ∧ (∃ s, Oriented x T p s) ∧
      SeesAll (orthGraph x) T (labels x T p) ∧ DisjointBlockers (orthGraph x) T (labels x T p) ∧
      (∀ i, weight T {v ∈ covered T | v ∈ labels x T p i} = 11) ∧ 9 ≤ {t ∈ T | ∀ i, ∃ v ∈ t, v ∈ labels x T p i}.card := by
  obtain ⟨p, hp⟩ := H x T hx hT h12 hn fun p _ => failing_nonempty hU (cap_indep x p)
  obtain ⟨a, b⟩ := frame_pattern hT hp
  obtain ⟨c, d⟩ := frame_uncolourable hx hT hU hp
  refine ⟨p, hp, a, b, c, d, fun i => ?_, ?_⟩
  · have := a.class_weight i; omega
  · have := a.full; omega

/-- **The graph-level consequence**, the form that can be tested without coordinates: at most three covered rays can be deleted so that the rest is
properly three-coloured, and each deleted ray keeps neighbours of all three colours. -/
theorem twelve_bases_graph (H : FrameOfGoodPoles) [Fintype V] (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t)
    (hU : GraphUncolourable (orthGraph x) T) (h12 : T.card = 12) (hn : (covered T).card ≤ 32) :
    ∃ (D : Finset V) (f : V → Fin 3), D ⊆ covered T ∧ weight T D = 3 ∧
      (∀ v ∈ covered T \ D, ∀ w ∈ covered T \ D, (orthGraph x).Adj v w → f v ≠ f w) ∧
      ∀ v ∈ D, ∀ i, ∃ w ∈ covered T \ D, (orthGraph x).Adj v w ∧ f w = i := by
  obtain ⟨p, hp, a, -, b, -⟩ := twelve_bases H hx hT hU h12 hn
  obtain ⟨f, hf, hf'⟩ := a.colouring
  refine ⟨unlabelled T (labels x T p), f, Finset.filter_subset _ _, a.rest_weight, fun v hv w hw => ?_, fun v hv i => ?_⟩
  · rw [Finset.mem_sdiff] at hv hw
    exact hf' v hv.1 w hw.1 hv.2 hw.2
  · obtain ⟨w, hw, k⟩ := b v hv i
    exact ⟨w, Finset.mem_sdiff.2 ⟨mem_covered.2 hw.1, fun k => (mem_unlabelled.1 k).2 i hw⟩, k, hf i w hw⟩

end ThreePoles
