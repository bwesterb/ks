import Exchange.Statement

/-! Proofs.  The theorems to read are in `Main.lean`. -/

open scoped InnerProductSpace symmDiff
open TriangleRules

namespace Exchange

/-! ### 1. Loose bases -/

section Loose
variable {V : Type*} [DecidableEq V]

theorem loose_count (T : Finset (Finset V)) (h3 : ∀ t ∈ T, t.card ≤ 3) :
    2 * (T.biUnion id).card ≤ 5 * T.card + (loose T).card := by
  classical
  set U := T.biUnion id with hU
  let k : V → ℕ := fun v => (T.filter fun t => v ∈ t).card
  have hsum : ∑ v ∈ U, k v = ∑ t ∈ T, t.card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := T)
      (fun v t => v ∈ t)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    rw [show ∑ v ∈ U, k v = ∑ v ∈ U, (T.filter fun t => v ∈ t).card from rfl, this]
    refine Finset.sum_congr rfl fun t ht => ?_
    congr 1
    ext v
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hv => Finset.mem_biUnion.2 ⟨t, ht, hv⟩
  have h3T : ∑ t ∈ T, t.card ≤ 3 * T.card := by
    have := Finset.sum_le_card_nsmul T (fun t => t.card) 3 h3
    simpa [mul_comm] using this
  have hpos : ∀ v ∈ U, 1 ≤ k v := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.1 hv
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hvt⟩⟩
  -- the sets that are not loose
  let N := T.filter fun t => ¬∀ s ∈ T, s ≠ t → Disjoint s t
  have hN : N ⊆ (U.filter fun v => 2 ≤ k v).biUnion fun v => T.filter fun t => v ∈ t := by
    intro t ht
    obtain ⟨htT, hn⟩ := Finset.mem_filter.1 ht
    push Not at hn
    obtain ⟨s, hs, hne, hd⟩ := hn
    obtain ⟨v, hvs, hvt⟩ := Finset.not_disjoint_iff.1 hd
    refine Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, htT, hvt⟩, ?_⟩,
      Finset.mem_filter.2 ⟨htT, hvt⟩⟩
    exact Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨hs, hvs⟩, t, Finset.mem_filter.2 ⟨htT, hvt⟩, hne⟩
  have hNc : N.card + 2 * U.card ≤ 2 * ∑ v ∈ U, k v := by
    have h1 : N.card ≤ ∑ v ∈ U.filter fun v => 2 ≤ k v, k v :=
      (Finset.card_le_card hN).trans Finset.card_biUnion_le
    have h2 : ∑ v ∈ U.filter (fun v => 2 ≤ k v), k v ≤ ∑ v ∈ U, (2 * k v - 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs <;> omega
    have h4 : ∑ v ∈ U, (2 * k v - 2) + 2 * U.card = 2 * ∑ v ∈ U, k v := by
      rw [Finset.mul_sum, mul_comm 2 U.card, ← smul_eq_mul, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have := hpos v hv
      omega
    omega
  have hL : (loose T).card + N.card = T.card := Finset.card_filter_add_card_filter_not _
  omega

end Loose

/-! ### 2. Exchange -/

section Graph
variable {V : Type*} {G : SimpleGraph V} {c d : Set V}

/-- An assignment only matters on the clique. -/
theorem defect_congr {q : Finset V} (h : ∀ v ∈ q, (v ∈ c ↔ v ∈ d)) :
    IsDefect G c q ↔ IsDefect G d q := by
  have h1 : (∀ v ∈ q, v ∈ c) ↔ ∀ v ∈ q, v ∈ d := forall₂_congr h
  have h2 : (∃! v, v ∈ q ∧ v ∈ c) ↔ ∃! v, v ∈ q ∧ v ∈ d :=
    existsUnique_congr fun v => and_congr_right fun hv => h v hv
  unfold IsDefect
  rw [h1, h2]

theorem IsDefect.adj {q : Finset V} (h : IsDefect G c q) {v w : V} (hv : v ∈ q) (hw : w ∈ q)
    (hne : v ≠ w) : G.Adj v w := by
  rcases h with h | h <;> exact h.1.isClique hv hw hne

/-- Joined vertices of `c ∆ d` lie in the same part. -/
theorem Part.closed (C : Part G c d) {v w : V} (hv : v ∈ C.verts) (hw : w ∈ c ∆ d)
    (h : v = w ∨ G.Adj v w) : w ∈ C.verts := by
  obtain ⟨hv', e⟩ := hv
  refine ⟨hw, ?_⟩
  rw [← e]
  rcases h with rfl | h
  · rfl
  · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (by simpa using h.symm))

theorem exchange_iff (𝒞 : Set (Part G c d)) (q : Finset V)
    (hq : ∀ v ∈ q, ∀ w ∈ q, v = w ∨ G.Adj v w) :
    ((Meets q (⋃ C ∈ 𝒞, C.verts)) → ∀ v ∈ q, (v ∈ c ∆ (⋃ C ∈ 𝒞, C.verts) ↔ v ∈ d)) ∧
    ((¬Meets q (⋃ C ∈ 𝒞, C.verts)) → ∀ v ∈ q, (v ∈ c ∆ (⋃ C ∈ 𝒞, C.verts) ↔ v ∈ c)) := by
  constructor
  · rintro ⟨w, hw, hwK⟩ v hv
    simp only [Set.mem_iUnion] at hwK
    obtain ⟨C, hC, hwC⟩ := hwK
    by_cases hD : v ∈ c ∆ d
    · have hK : v ∈ ⋃ C ∈ 𝒞, C.verts := by
        simp only [Set.mem_iUnion]
        exact ⟨C, hC, C.closed hwC hD (hq w hw v hv)⟩
      simp only [Set.mem_symmDiff] at hD ⊢
      tauto
    · have hK : v ∉ ⋃ C ∈ 𝒞, C.verts := by
        simp only [Set.mem_iUnion]
        rintro ⟨C', -, h, -⟩
        exact hD h
      simp only [Set.mem_symmDiff] at hD ⊢
      tauto
  · intro hn v hv
    have hK : v ∉ ⋃ C ∈ 𝒞, C.verts := fun h => hn ⟨v, hv, h⟩
    simp only [Set.mem_symmDiff]
    tauto

theorem exchange_defects (𝒞 : Set (Part G c d)) (q : Finset V) :
    IsDefect G (c ∆ ⋃ C ∈ 𝒞, C.verts) q ↔
      (IsDefect G c q ∧ ¬Meets q (⋃ C ∈ 𝒞, C.verts)) ∨
      (IsDefect G d q ∧ Meets q (⋃ C ∈ 𝒞, C.verts)) := by
  have key : (∀ v ∈ q, ∀ w ∈ q, v = w ∨ G.Adj v w) →
      (IsDefect G (c ∆ ⋃ C ∈ 𝒞, C.verts) q ↔
      (IsDefect G c q ∧ ¬Meets q (⋃ C ∈ 𝒞, C.verts)) ∨
      (IsDefect G d q ∧ Meets q (⋃ C ∈ 𝒞, C.verts))) := by
    intro hq
    obtain ⟨h1, h2⟩ := exchange_iff 𝒞 q hq
    by_cases hm : Meets q (⋃ C ∈ 𝒞, C.verts)
    · rw [defect_congr (h1 hm)]; simp [hm]
    · rw [defect_congr (h2 hm)]; simp [hm]
  have cl : ∀ e : Set V, IsDefect G e q → ∀ v ∈ q, ∀ w ∈ q, v = w ∨ G.Adj v w :=
    fun e h v hv w hw => (eq_or_ne v w).imp_right (h.adj hv hw)
  constructor
  · intro h; exact (key (cl _ h)).1 h
  · intro h
    refine (key ?_).2 h
    rcases h with h | h <;> exact cl _ h.1

theorem common_part (h : NoColouring G) (c d : Set V) :
    (∃ q, IsDefect G c q ∧ IsDefect G d q) ∨
    ∃ C : Part G c d, (∃ q, IsDefect G c q ∧ Meets q C.verts) ∧
      ∃ r, IsDefect G d r ∧ Meets r C.verts := by
  obtain ⟨q, hq⟩ := h (c ∆ ⋃ C ∈ {C : Part G c d | ∃ q, IsDefect G c q ∧ Meets q C.verts}, C.verts)
  rcases (exchange_defects _ q).1 hq with ⟨hc, hn⟩ | ⟨hd, v, hv, hK⟩
  · left
    refine ⟨q, hc, (defect_congr fun v hv => ?_).1 hc⟩
    by_contra hne
    have hD : v ∈ c ∆ d := by simp only [Set.mem_symmDiff]; tauto
    have hvC : v ∈ Part.verts ((G.induce (c ∆ d)).connectedComponentMk ⟨v, hD⟩ : Part G c d) :=
      ⟨hD, rfl⟩
    refine hn ⟨v, hv, ?_⟩
    simp only [Set.mem_iUnion]
    exact ⟨_, ⟨q, hc, v, hv, hvC⟩, hvC⟩
  · right
    simp only [Set.mem_iUnion] at hK
    obtain ⟨C, hC, hvC⟩ := hK
    exact ⟨C, hC, q, hd, v, hv, hvC⟩

/-- Defects and `lean-rules`: a set without a defect is a colouring, and conversely. -/
theorem no_defect_iff : (∀ q, ¬IsDefect G c q) ↔
    (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) ∧ ∀ t, G.IsNClique 3 t → ∃ v ∈ t, v ∈ c := by
  classical
  constructor
  · intro h
    refine ⟨fun v hv w hw hvw => h {v, w} (Or.inl ⟨?_, ?_⟩), fun t ht => ?_⟩
    · rw [SimpleGraph.isNClique_iff]
      refine ⟨?_, Finset.card_pair hvw.ne⟩
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hvw
      · exact hvw.symm
      · exact absurd rfl hab
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro a (rfl | rfl) <;> assumption
    · by_contra hn
      exact h t (Or.inr ⟨ht, fun ⟨v, hv, _⟩ => hn ⟨v, hv⟩⟩)
  · rintro ⟨h1, h2⟩ q (⟨hq, hall⟩ | ⟨hq, hn⟩)
    · obtain ⟨v, w, hne, rfl⟩ := Finset.card_eq_two.1 hq.card_eq
      exact h1 v (hall v (by simp)) w (hall w (by simp)) (hq.isClique (by simp) (by simp) hne)
    · obtain ⟨v, hv, hvc⟩ := h2 q hq
      refine hn ⟨v, ⟨hv, hvc⟩, fun w hw => ?_⟩
      by_contra hne
      exact h1 w hw.2 v hvc (hq.isClique hw.1 hv hne)

theorem noColouring_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    NoColouring G ↔ GraphUncolourable G (G.cliqueFinset 3) := by
  constructor
  · intro h c hc
    by_contra hn
    push Not at hn
    obtain ⟨q, hq⟩ := h c
    exact no_defect_iff.2 ⟨hc, fun t ht => hn t (SimpleGraph.mem_cliqueFinset_iff.2 ht)⟩ q hq
  · intro h c
    by_contra hn
    push Not at hn
    obtain ⟨h1, h2⟩ := no_defect_iff.1 hn
    obtain ⟨t, ht, hnot⟩ := h c h1
    obtain ⟨v, hv, hvc⟩ := h2 t (SimpleGraph.mem_cliqueFinset_iff.1 ht)
    exact hnot v hv hvc

end Graph

/-! ### 3. Linked gaps -/

section Space
variable {V : Type} {x : V → E}

/-- Two orthogonal vectors are not both less than 45 degrees from `p` (Bessel). -/
theorem near_not_orth {p a b : E} (ha : Near p a) (hb : Near p b) : ⟪a, b⟫_ℝ ≠ 0 := by
  intro h
  unfold Near at ha hb
  have ha0 : 0 < ‖a‖ ^ 2 := by
    rcases (sq_nonneg ‖a‖).eq_or_lt with e | e
    · have : a = 0 := by simpa using e.symm
      subst this; simp at ha
    · exact e
  have hb0 : 0 < ‖b‖ ^ 2 := by
    rcases (sq_nonneg ‖b‖).eq_or_lt with e | e
    · have : b = 0 := by simpa using e.symm
      subst this; simp at hb
    · exact e
  -- the square of the part of `p` orthogonal to `a` and `b`
  have key := real_inner_self_nonneg (x := (‖a‖ ^ 2 * ‖b‖ ^ 2) • p - (‖b‖ ^ 2 * ⟪p, a⟫_ℝ) • a
    - (‖a‖ ^ 2 * ⟪p, b⟫_ℝ) • b)
  have h' : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h, h', real_inner_comm p a, real_inner_comm p b] at key
  simp only [real_inner_self_eq_norm_sq] at key
  set A := ‖a‖ ^ 2
  set B := ‖b‖ ^ 2
  set P := ‖p‖ ^ 2
  set s := ⟪p, a⟫_ℝ
  set t := ⟪p, b⟫_ℝ
  have e : 0 ≤ (A * B) * (A * B * P - B * s ^ 2 - A * t ^ 2) := by
    nlinarith [key]
  have hAB := mul_pos ha0 hb0
  have e2 := nonneg_of_mul_nonneg_right e hAB
  nlinarith [mul_lt_mul_of_pos_left ha hb0, mul_lt_mul_of_pos_left hb ha0]

theorem cos_two_angle {p v : E} (hp : p ≠ 0) (hv : v ≠ 0) :
    (Near p v ↔ 0 < Real.cos (2 * InnerProductGeometry.angle p v)) ∧
    (Far p v ↔ Real.cos (2 * InnerProductGeometry.angle p v) < 0) := by
  have hP : 0 < (‖p‖ * ‖v‖) ^ 2 :=
    pow_pos (mul_pos (norm_pos_iff.2 hp) (norm_pos_iff.2 hv)) 2
  have hc : ⟪p, v⟫_ℝ = Real.cos (InnerProductGeometry.angle p v) * (‖p‖ * ‖v‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm p v).symm
  have e : 2 * ⟪p, v⟫_ℝ ^ 2 - ‖p‖ ^ 2 * ‖v‖ ^ 2 =
      (‖p‖ * ‖v‖) ^ 2 * Real.cos (2 * InnerProductGeometry.angle p v) := by
    rw [hc, Real.cos_two_mul]; ring
  constructor
  · unfold Near
    rw [← sub_pos, e]; exact mul_pos_iff_of_pos_left hP
  · unfold Far
    rw [← sub_neg, e]; exact ⟨fun h => by
      by_contra hn; push Not at hn; exact absurd h (not_lt.2 (mul_nonneg hP.le hn)),
      fun h => mul_neg_of_pos_of_neg hP h⟩

theorem near_iff_angle {p v : E} (hp : p ≠ 0) (hv : v ≠ 0) :
    Near p v ↔ InnerProductGeometry.angle p v < Real.pi / 4 ∨
      3 * (Real.pi / 4) < InnerProductGeometry.angle p v := by
  rw [(cos_two_angle hp hv).1]
  have h0 := InnerProductGeometry.angle_nonneg p v
  have h1 := InnerProductGeometry.angle_le_pi p v
  have hpi := Real.pi_pos
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact absurd h (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)))
  · rintro (h | h)
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    · rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem far_iff_angle {p v : E} (hp : p ≠ 0) (hv : v ≠ 0) :
    Far p v ↔ Real.pi / 4 < InnerProductGeometry.angle p v ∧
      InnerProductGeometry.angle p v < 3 * (Real.pi / 4) := by
  rw [(cos_two_angle hp hv).2]
  have h0 := InnerProductGeometry.angle_nonneg p v
  have h1 := InnerProductGeometry.angle_le_pi p v
  have hpi := Real.pi_pos
  constructor
  · intro h
    by_contra hn
    rw [not_and_or, not_lt, not_lt] at hn
    refine absurd h (not_lt.2 ?_)
    rcases hn with h | h
    · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    · rw [← Real.cos_sub_two_pi]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  · rintro ⟨h2, h3⟩
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)

theorem ks_noColouring (h : IsKS x) : NoColouring (orthGraph x) := by
  classical
  intro c
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := no_defect_iff.1 hn
  obtain ⟨a, b, d, ab, ad, bd, oab, oad, obd, ha, hb, hd⟩ :=
    h.uncolourable c fun v hv w hw hne ho => h1 v hv w hw ⟨hne, ho⟩
  obtain ⟨v, hv, hvc⟩ := h2 {a, b, d}
    (SimpleGraph.is3Clique_iff.2 ⟨a, b, d, ⟨ab, oab⟩, ⟨ad, oad⟩, ⟨bd, obd⟩, rfl⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> contradiction

/-- A set of rays without two orthogonal members misses a base completely. -/
theorem ks_miss (h : IsKS x) (c : Set V)
    (hc : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) : ∃ t, IsBase x t ∧ ∀ v ∈ t, v ∉ c := by
  by_contra hn
  push Not at hn
  obtain ⟨q, hq⟩ := ks_noColouring h c
  exact (no_defect_iff (G := orthGraph x)).2 ⟨fun v hv w hw hvw => hc v hv w hw hvw.1 hvw.2, hn⟩ q hq

/-- One more step at the end of a chain. -/
theorem IsChain.snoc {c : Set V} {p : E} {u v : V} {k : ℕ} {a b : ℕ → V}
    (h : IsChain x c p u v k a b) {y z : V} (hy : y ∉ c ∧ Near p (x y))
    (hz : z ∈ c ∧ ¬Near p (x z)) (o1 : ⟪x (a k), x y⟫_ℝ = 0) (o2 : ⟪x y, x z⟫_ℝ = 0) :
    IsChain x c p u v (k + 1) (Function.update a (k + 1) z) (Function.update b k y) := by
  have ea : ∀ i ≤ k, Function.update a (k + 1) z i = a i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  have eb : ∀ i < k, Function.update b k y i = b i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  refine ⟨by rw [ea 0 (Nat.zero_le _)]; exact h.start, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge k i with hk | hk
    · obtain rfl : i = k + 1 := by omega
      rw [Function.update_self]; exact hz
    · rw [ea i hk]; exact h.ones i hk
  · intro i hi
    rcases Nat.lt_or_ge i k with hk | hk
    · rw [eb i hk]; exact h.zeros i hk
    · obtain rfl : i = k := by omega
      rw [Function.update_self]; exact hy
  · intro i hi
    rcases Nat.lt_or_ge i k with hk | hk
    · rw [eb i hk, ea i hk.le, ea (i + 1) hk]; exact h.orth i hk
    · obtain rfl : i = k := by omega
      rw [Function.update_self, Function.update_self, ea i le_rfl]; exact ⟨o1, o2⟩

theorem linked_gap (h : IsKS x) {c : Set V} {u v : V} (hc : WrongOnlyAt x c u v) (p : E) :
    ∃ (k : ℕ) (a b : ℕ → V) (t : Finset V), IsChain x c p u v k a b ∧ IsBase x t ∧ InGap x t p ∧
      a k ∈ t ∧ (¬(u ∈ t ∧ v ∈ t) → ∀ w ∈ t, w ∈ c → w = a k) := by
  classical
  let R : Set V := {z | ∃ k a b, IsChain x c p u v k a b ∧ a k = z}
  have hR : ∀ z ∈ R, z ∈ c ∧ ¬Near p (x z) := by
    rintro z ⟨k, a, b, hch, rfl⟩; exact hch.ones k le_rfl
  have start : ∀ z, z = u ∨ z = v → z ∈ c → ¬Near p (x z) → z ∈ R := fun z hz hzc hn =>
    ⟨0, fun _ => z, fun _ => z, ⟨hz, fun _ _ => ⟨hzc, hn⟩, fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega)⟩, rfl⟩
  have step : ∀ z ∈ R, ∀ y, y ∉ c → Near p (x y) → ⟪x z, x y⟫_ℝ = 0 →
      ∀ w ∈ c, ¬Near p (x w) → ⟪x y, x w⟫_ℝ = 0 → w ∈ R := by
    rintro z ⟨k, a, b, hch, rfl⟩ y hy hyn o1 w hw hwn o2
    exact ⟨_, _, _, hch.snoc ⟨hy, hyn⟩ ⟨hw, hwn⟩ o1 o2, Function.update_self _ _ _⟩
  -- exchange on the linked part
  let c' : Set V := {z | (z ∈ c ∧ z ∉ R) ∨ (z ∉ c ∧ Near p (x z) ∧ ∃ r ∈ R, ⟪x r, x z⟫_ℝ = 0)}
  have mixed : ∀ a b, a ∈ c → a ∉ R → b ∉ c → Near p (x b) → (∃ r ∈ R, ⟪x r, x b⟫_ℝ = 0) →
      ⟪x b, x a⟫_ℝ ≠ 0 := by
    rintro a b ha haR hb hbn ⟨r, hr, o⟩ ho
    by_cases han : Near p (x a)
    · exact near_not_orth hbn han ho
    · exact haR (step r hr b hb hbn o a ha han ho)
  obtain ⟨t, ht, hmiss⟩ := ks_miss h c' (by
    rintro a (⟨ha, haR⟩ | ⟨ha, han, har⟩) b (⟨hb, hbR⟩ | ⟨hb, hbn, hbr⟩) hne ho
    · have hfar : ¬Near p (x a) ∨ ¬Near p (x b) := by
        by_contra hcon
        push Not at hcon
        exact near_not_orth hcon.1 hcon.2 ho
      have hab := hc.other a ha b hb hne ho
      rcases hfar with hf | hf
      · exact haR (start a (by tauto) ha hf)
      · exact hbR (start b (by tauto) hb hf)
    · exact mixed a b ha haR hb hbn hbr (by rw [real_inner_comm]; exact ho)
    · exact mixed b a hb hbR ha han har ho
    · exact near_not_orth han hbn ho)
  -- the missed base has a 1 of `c`; it is linked
  obtain ⟨z, hzt, hzc⟩ := hc.base t ht
  have hzR : z ∈ R := by
    by_contra hn
    exact hmiss z hzt (Or.inl ⟨hzc, hn⟩)
  obtain ⟨k, a, b, hch, rfl⟩ := id hzR
  refine ⟨k, a, b, t, hch, ht, ?_, hzt, ?_⟩
  · intro y hy hyn
    refine hmiss y hy ?_
    by_cases hyc : y ∈ c
    · exact Or.inl ⟨hyc, fun hyR => (hR y hyR).2 hyn⟩
    · have hne : a k ≠ y := by rintro rfl; exact hyc hzc
      exact Or.inr ⟨hyc, hyn, _, hzR, (ht.isClique hzt hy hne).2⟩
  · intro hnot w hw hwc
    by_contra hne
    rcases hc.other w hwc (a k) hzc hne (ht.isClique hw hzt hne).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hnot ⟨e1 ▸ hw, e2 ▸ hzt⟩
    · exact hnot ⟨e2 ▸ hzt, e1 ▸ hw⟩

/-- Two orthogonal rays are both exactly 45 degrees from their bisector. -/
theorem bisector {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (h : ⟪a, b⟫_ℝ = 0) :
    ∃ p : E, p ≠ 0 ∧ 2 * ⟪p, a⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ‖a‖ ^ 2 ∧
      2 * ⟪p, b⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ‖b‖ ^ 2 := by
  have h' : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  have n : ‖‖b‖ • a + ‖a‖ • b‖ ^ 2 = 2 * (‖a‖ ^ 2 * ‖b‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h, h']
    simp only [real_inner_self_eq_norm_sq]
    ring
  have pa : ⟪‖b‖ • a + ‖a‖ • b, a⟫_ℝ = ‖b‖ * ‖a‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h']
    ring
  have pb : ⟪‖b‖ • a + ‖a‖ • b, b⟫_ℝ = ‖a‖ * ‖b‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h]
    ring
  refine ⟨‖b‖ • a + ‖a‖ • b, ?_, ?_, ?_⟩
  · intro e
    rw [e] at n
    simp [ha, hb] at n
  · rw [n, pa]; ring
  · rw [n, pb]; ring

/-! ### 4. Lemma H -/

theorem lemma_H (h : IsKS x) {B : Finset V} {p : E}
    (hgap : InGap x B p) (honly : ∀ t, IsBase x t → InGap x t p → t = B) {b : V} (hb : b ∈ B) :
    ∃ w, w ∉ B ∧ ⟪x b, x w⟫_ℝ = 0 ∧ Near p (x w) := by
  by_contra hn
  push Not at hn
  have hno : ∀ w, Near p (x w) → ⟪x b, x w⟫_ℝ ≠ 0 := fun w hw ho =>
    hn w (fun hwB => hgap w hwB hw) ho hw
  obtain ⟨t, ht, hmiss⟩ := ks_miss h {z | Near p (x z) ∨ z = b} (by
    rintro a (ha | rfl) d (hd | rfl) hne
    · exact near_not_orth ha hd
    · rw [real_inner_comm]; exact hno a ha
    · exact hno d hd
    · exact absurd rfl hne)
  have e := honly t ht fun v hv hvn => hmiss v hv (Or.inl hvn)
  subst e
  exact hmiss b hb (Or.inr rfl)

/-- Coordinates in an orthogonal base. -/
theorem expand {a b d : E} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (ab : ⟪a, b⟫_ℝ = 0)
    (ad : ⟪a, d⟫_ℝ = 0) (bd : ⟪b, d⟫_ℝ = 0) (p w : E) (aw : ⟪w, a⟫_ℝ = 0) :
    ⟪p, w⟫_ℝ * (‖b‖ ^ 2 * ‖d‖ ^ 2) =
      ⟪p, b⟫_ℝ * ⟪w, b⟫_ℝ * ‖d‖ ^ 2 + ⟪p, d⟫_ℝ * ⟪w, d⟫_ℝ * ‖b‖ ^ 2 := by
  have hf : IsFrame ((‖a‖⁻¹ : ℝ) • a) ((‖b‖⁻¹ : ℝ) • b) ((‖d‖⁻¹ : ℝ) • d) := by
    refine ⟨norm_smul_inv_norm (𝕜 := ℝ) ha, norm_smul_inv_norm (𝕜 := ℝ) hb,
      norm_smul_inv_norm (𝕜 := ℝ) hd, ?_, ?_, ?_⟩ <;>
      simp [real_inner_smul_left, real_inner_smul_right, ab, ad, bd]
  have e := hf.inner p w
  simp only [real_inner_smul_right, aw, mul_zero, zero_add] at e
  have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  have hd' : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd
  rw [e]
  field_simp

theorem half_gap {a b d p w : E} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (ab : ⟪a, b⟫_ℝ = 0)
    (ad : ⟪a, d⟫_ℝ = 0) (bd : ⟪b, d⟫_ℝ = 0) (aw : ⟪a, w⟫_ℝ = 0) (hw : Near p w)
    (pb : ¬Near p b) (pd : ¬Near p d) :
    0 < (⟪p, b⟫_ℝ * ⟪p, d⟫_ℝ) * (⟪w, b⟫_ℝ * ⟪w, d⟫_ℝ) := by
  have aw' : ⟪w, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact aw
  have e1 := expand ha hb hd ab ad bd p w aw'
  have e2 := expand ha hb hd ab ad bd w w aw'
  rw [real_inner_self_eq_norm_sq] at e2
  unfold Near at hw pb pd
  rw [not_lt] at pb pd
  have hB : 0 < ‖b‖ ^ 2 := by have := norm_pos_iff.2 hb; positivity
  have hD : 0 < ‖d‖ ^ 2 := by have := norm_pos_iff.2 hd; positivity
  set B := ‖b‖ ^ 2
  set D := ‖d‖ ^ 2
  set P := ‖p‖ ^ 2
  set W := ‖w‖ ^ 2
  set y := ⟪p, b⟫_ℝ
  set z := ⟪p, d⟫_ℝ
  set r := ⟪w, b⟫_ℝ
  set s := ⟪w, d⟫_ℝ
  set m := ⟪p, w⟫_ℝ
  have hBD : 0 < B * D := mul_pos hB hD
  have h1 : P * W * (B * D) ^ 2 < 2 * (m * (B * D)) ^ 2 := by
    have := mul_lt_mul_of_pos_right hw (pow_pos hBD 2)
    nlinarith [this]
  rw [e1] at h1
  have h2 : P * W * (B * D) ^ 2 = P * (r * r * D + s * s * B) * (B * D) := by rw [← e2]; ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_right pb (show 0 ≤ r ^ 2 * D ^ 2 by positivity)
  have h4 := mul_le_mul_of_nonneg_right pd (show 0 ≤ s ^ 2 * B ^ 2 by positivity)
  have h5 : 0 < 4 * (B * D) * ((y * z) * (r * s)) := by nlinarith [h1, h3, h4]
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h5

theorem half_gap_cover [DecidableEq V] (h : IsKS x) {a b d : V} (hB : IsBase x {a, b, d})
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) {σ : ℝ} (hσ : σ ≠ 0)
    (hside : ∀ w, w ∉ ({a, b, d} : Finset V) → ⟪x a, x w⟫_ℝ = 0 →
      0 ≤ σ * (⟪x w, x b⟫_ℝ * ⟪x w, x d⟫_ℝ)) (p : E) :
    (∃ t, IsBase x t ∧ t ≠ {a, b, d} ∧ InGap x t p) ∨
      (InGap x {a, b, d} p ∧ 0 < σ * (⟪p, x b⟫_ℝ * ⟪p, x d⟫_ℝ)) := by
  by_cases ho : ∃ t, IsBase x t ∧ t ≠ {a, b, d} ∧ InGap x t p
  · exact Or.inl ho
  right
  push Not at ho
  have honly : ∀ t, IsBase x t → InGap x t p → t = {a, b, d} := fun t ht hg => by
    by_contra hne; exact ho t ht hne hg
  obtain ⟨t, ht, hm⟩ := ks_miss h {z | Near p (x z)} fun v hv w hw _ => near_not_orth hv hw
  have e := honly t ht hm
  subst e
  have hgap : InGap x {a, b, d} p := hm
  refine ⟨hgap, ?_⟩
  obtain ⟨w, hw, haw, hn⟩ := lemma_H h hgap honly (b := a) (by simp)
  have h1 := half_gap (h.ne_zero a) (h.ne_zero b) (h.ne_zero d)
    (hB.isClique (by simp) (by simp) hab).2 (hB.isClique (by simp) (by simp) had).2
    (hB.isClique (by simp) (by simp) hbd).2 haw hn (hgap b (by simp)) (hgap d (by simp))
  have h2 := hside w hw haw
  set Y := ⟪p, x b⟫_ℝ * ⟪p, x d⟫_ℝ
  set S := ⟪x w, x b⟫_ℝ * ⟪x w, x d⟫_ℝ
  have hS : S ≠ 0 := by rintro e; rw [e, mul_zero] at h1; exact lt_irrefl _ h1
  have h3 : 0 < σ * S := lt_of_le_of_ne h2 (mul_ne_zero hσ hS).symm
  have h4 : 0 < (σ * Y) * S ^ 2 := by nlinarith [mul_pos h1 h3]
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h4

end Space

end Exchange
