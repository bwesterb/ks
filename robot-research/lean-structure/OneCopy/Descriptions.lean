import OneCopy.Matched

/-! # At least one of the two descriptions applies (049zze, section 1) -/

open TriangleRules BowTies BalancedCuts
open scoped Classical

namespace OneCopy

variable {U V : E ≃ₗᵢ[ℝ] E} {X : Finset Ray}

/-- What is needed of `X`: both copies are inside, at most 31 rays, and the eight bodies are covered. -/
structure Setting (U V : E ≃ₗᵢ[ℝ] E) (X : Finset Ray) : Prop where
  left : copy U ⊆ X
  right : copy V ⊆ X
  card : X.card ≤ 31
  coveredLeft : ∀ p ∈ rays U bodyV, Covered rep X p
  coveredRight : ∀ p ∈ rays V bodyV, Covered rep X p

theorem Setting.symm (h : Setting U V X) : Setting V U X := ⟨h.right, h.left, h.card, h.coveredRight, h.coveredLeft⟩

theorem First.symm (h : First U V) : First V U := by
  obtain ⟨a, h1, h2, p, hp, q, hq, o, pa, qa⟩ := h
  exact ⟨a, h2, h1, q, hq, p, hp, orth_symm o, qa, pa⟩

/-- **Counting**: two families of sets with one or two members in `T`, disjoint within each family, that meet across only if both have two members. -/
theorem weights {α β : Type} (I J : Finset α) (D D' : α → Finset β) (T : Finset β) (h1 : ∀ i ∈ I, D i ⊆ T ∧ 1 ≤ (D i).card ∧ (D i).card ≤ 2) (h2 : ∀ i ∈ J, D' i ⊆ T ∧ 1 ≤ (D' i).card ∧ (D' i).card ≤ 2)
    (d1 : ∀ i ∈ I, ∀ j ∈ I, ∀ e, e ∈ D i → e ∈ D j → i = j) (d2 : ∀ i ∈ J, ∀ j ∈ J, ∀ e, e ∈ D' i → e ∈ D' j → i = j)
    (h : ∀ i ∈ I, ∀ j ∈ J, ∀ e, e ∈ D i → e ∈ D' j → (D i).card = 2 ∧ (D' j).card = 2) : I.card + J.card ≤ T.card := by
  have size : ∀ (I : Finset α) (D : α → Finset β), (∀ i ∈ I, D i ⊆ T ∧ 1 ≤ (D i).card ∧ (D i).card ≤ 2) → (∀ i ∈ I, ∀ j ∈ I, ∀ e, e ∈ D i → e ∈ D j → i = j) →
      (I.biUnion D).card = I.card + (I.filter fun i => (D i).card = 2).card ∧ ((I.filter fun i => (D i).card = 2).biUnion D).card = 2 * (I.filter fun i => (D i).card = 2).card := by
    intro I D h1 d1
    constructor
    · rw [Finset.card_biUnion fun i hi j hj ij => Finset.disjoint_left.2 fun e a b => ij (d1 i hi j hj e a b), Finset.card_filter, Finset.card_eq_sum_ones I, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := h1 i hi
      split_ifs <;> omega
    · rw [Finset.card_biUnion fun i hi j hj ij => Finset.disjoint_left.2 fun e a b => ij (d1 i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 e a b), Finset.sum_congr rfl fun i hi => (Finset.mem_filter.1 hi).2]
      simp [mul_comm]
  obtain ⟨a1, a2⟩ := size I D h1 d1
  obtain ⟨b1, b2⟩ := size J D' h2 d2
  have c1 : (I.biUnion D ∩ J.biUnion D').card ≤ ((I.filter fun i => (D i).card = 2).biUnion D).card := by
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨he, hf⟩ := Finset.mem_inter.1 he
    obtain ⟨i, hi, ei⟩ := Finset.mem_biUnion.1 he
    obtain ⟨j, hj, ej⟩ := Finset.mem_biUnion.1 hf
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨hi, (h i hi j hj e ei ej).1⟩, ei⟩
  have c2 : (I.biUnion D ∩ J.biUnion D').card ≤ ((J.filter fun i => (D' i).card = 2).biUnion D').card := by
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨he, hf⟩ := Finset.mem_inter.1 he
    obtain ⟨i, hi, ei⟩ := Finset.mem_biUnion.1 he
    obtain ⟨j, hj, ej⟩ := Finset.mem_biUnion.1 hf
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨hj, (h i hi j hj e ei ej).2⟩, ej⟩
  have c3 : (I.biUnion D ∪ J.biUnion D').card ≤ T.card := Finset.card_le_card (Finset.union_subset (Finset.biUnion_subset.2 fun i hi => (h1 i hi).1) (Finset.biUnion_subset.2 fun i hi => (h2 i hi).1))
  have := Finset.card_union_add_card_inter (I.biUnion D) (J.biUnion D')
  omega

/-- No base of a body lies in its copy. -/
theorem no_base {p u w : Ray} (hp : p ∈ rays U bodyV) (hu : u ∈ copy U) (hw : w ∈ copy U) : ¬Base rep p u w := fun B => (covered_iff (body_copy hp)).1 ⟨u, hu, w, hw, B⟩ hp

/-- Fact 1 with a member of the copy: a ray at a right angle to two bodies. -/
theorem one_body' {p q r : Ray} (hr : r ∉ copy U) (hp : p ∈ rays U bodyV) (hq : q ∈ rays U bodyV) (h1 : Orth rep p r) (h2 : Orth rep q r) : p = q := one_body hr hp hq (orth_symm h1) (orth_symm h2)

/-! ### One coincidence -/

/-- The exterior rays without `a`. -/
noncomputable def outer (U V : E ≃ₗᵢ[ℝ] E) (X : Finset Ray) (a : Ray) : Finset Ray := (X \ (copy U ∪ copy V)).erase a

/-- The bodies of `U` that are not discarded. -/
noncomputable def kept (U : E ≃ₗᵢ[ℝ] E) (a : Ray) : Finset Ray := (rays U bodyV).filter fun y => y ≠ a ∧ ¬(a ∉ copy U ∧ Orth rep y a)

theorem mem_outer {a e : Ray} : e ∈ outer U V X a ↔ e ≠ a ∧ e ∈ X ∧ e ∉ copy U ∧ e ∉ copy V := by simp [outer]

/-- A covering base of a body that is kept: one exterior ray, which is then in `Z`, or two. -/
theorem cover {a y : Ray} (h : Setting U V X) (hF : ¬First U V) (a1 : a ∈ big U) (a2 : a ∈ big V) (hy : y ∈ kept U a) :
    ∃ D : Finset Ray, D ⊆ outer U V X a ∧ 1 ≤ D.card ∧ D.card ≤ 2 ∧ (∀ e ∈ D, Orth rep y e) ∧ (D.card ≠ 2 → ∀ e ∈ D, e ∈ big U) := by
  obtain ⟨hb, ya, hn⟩ := Finset.mem_filter.1 hy
  obtain ⟨u, hu, w, hw, B⟩ := h.coveredLeft y hb
  have key : ∀ u ∈ X, Orth rep y u → u ∈ copy U ∨ u ∈ outer U V X a := by
    intro u hu o
    by_contra hc
    push Not at hc
    by_cases ua : u = a
    · subst ua; exact hn ⟨hc.1, o⟩
    · by_cases uV : u ∈ copy V
      · exact hF ⟨a, a1, a2, y, copy_big (body_copy hb), u, copy_big uV, o, ya, ua⟩
      · exact hc.2 (mem_outer.2 ⟨ua, hu, hc.1, uV⟩)
  rcases key u hu B.1 with ku | ku <;> rcases key w hw B.2.1 with kw | kw
  · exact absurd B (no_base hb ku kw)
  · exact ⟨{w}, by simpa using kw, by simp, by simp, by simpa using B.2.1, fun _ e he => by rw [Finset.mem_singleton.1 he]; exact two_old (body_copy hb) ku (perp_ne B.1) (orth_symm B.2.1) (orth_symm B.2.2)⟩
  · exact ⟨{u}, by simpa using ku, by simp, by simp, by simpa using B.1, fun _ e he => by rw [Finset.mem_singleton.1 he]; exact two_old (body_copy hb) kw (perp_ne B.2.1) (orth_symm B.1) B.2.2⟩
  · have := Finset.card_pair (perp_ne B.2.2)
    refine ⟨{u, w}, Finset.insert_subset ku (by simpa using kw), by omega, by omega, ?_, fun k => absurd this k⟩
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    exacts [B.1, (Finset.mem_singleton.1 he) ▸ B.2.1]

theorem kept_card (U : E ≃ₗᵢ[ℝ] E) (a : Ray) : 3 ≤ (kept U a).card ∧ (a ∉ rays U bodyV → a ∈ copy U → (kept U a).card = 4) := by
  have h4 := card_body (U := U)
  have split := Finset.card_filter_add_card_filter_not (s := rays U bodyV) (p := fun y => y ≠ a ∧ ¬(a ∉ copy U ∧ Orth rep y a))
  constructor
  · have : ((rays U bodyV).filter fun y => ¬(y ≠ a ∧ ¬(a ∉ copy U ∧ Orth rep y a))).card ≤ 1 := by
      refine Finset.card_le_one.2 fun p hp q hq => ?_
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
      by_cases k : a ∈ copy U
      · have e : ∀ r, ¬(r ≠ a ∧ ¬(a ∉ copy U ∧ Orth rep r a)) → r = a := fun r h => by by_contra n; exact h ⟨n, fun m => m.1 k⟩
        rw [e p p2, e q q2]
      · have e : ∀ r ∈ rays U bodyV, ¬(r ≠ a ∧ ¬(a ∉ copy U ∧ Orth rep r a)) → Orth rep r a := fun r hr h => by
          by_contra n; exact h ⟨fun e => k (e ▸ body_copy hr), fun m => n m.2⟩
        exact one_body' k p1 q1 (e p p1 p2) (e q q1 q2)
    show 3 ≤ ((rays U bodyV).filter _).card
    omega
  · intro n k
    rw [kept, Finset.filter_true_of_mem, h4]
    exact fun y hy => ⟨fun e => n (e ▸ hy), fun m => m.1 k⟩

/-- The kept bodies need as many exterior rays. -/
theorem kept_le {a : Ray} (h : Setting U V X) (hF : ¬First U V) (a1 : a ∈ big U) (a2 : a ∈ big V) {T : Finset Ray} (hT : ∀ e ∈ outer U V X a, (∃ y, (y ∈ kept U a ∨ y ∈ kept V a) ∧ Orth rep y e) → e ∈ T) :
    (kept U a).card + (kept V a).card ≤ T.card := by
  have oc : outer V U X a = outer U V X a := by rw [outer, outer, Finset.union_comm]
  have c1 := fun y (hy : y ∈ kept U a) => cover h hF a1 a2 hy
  have c2 := fun y (hy : y ∈ kept V a) => cover h.symm (fun k => hF k.symm) a2 a1 hy
  rw [oc] at c2
  choose! D p1 p2 p3 p4 p5 using c1
  choose! D' q1 q2 q3 q4 q5 using c2
  refine weights _ _ D D' T (fun y hy => ⟨fun e he => hT e (p1 y hy he) ⟨y, Or.inl hy, p4 y hy e he⟩, p2 y hy, p3 y hy⟩) (fun y hy => ⟨fun e he => hT e (q1 y hy he) ⟨y, Or.inr hy, q4 y hy e he⟩, q2 y hy, q3 y hy⟩) ?_ ?_ ?_
  · intro i hi j hj e ei ej
    exact one_body' (mem_outer.1 (p1 i hi ei)).2.2.1 (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hj).1 (p4 i hi e ei) (p4 j hj e ej)
  · intro i hi j hj e ei ej
    exact one_body' (mem_outer.1 (q1 i hi ei)).2.2.2 (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hj).1 (q4 i hi e ei) (q4 j hj e ej)
  · intro i hi j hj e ei ej
    have ea := (mem_outer.1 (p1 i hi ei)).1
    obtain ⟨hi1, hi2, -⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj1, hj2, -⟩ := Finset.mem_filter.1 hj
    constructor
    · by_contra k
      exact hF ⟨a, a1, a2, e, p5 i hi k e ei, j, copy_big (body_copy hj1), orth_symm (q4 j hj e ej), ea, hj2⟩
    · by_contra k
      exact hF ⟨a, a1, a2, i, copy_big (body_copy hi1), e, q5 j hj k e ej, p4 i hi e ei, hi2, ea⟩

theorem outside_card (h : Setting U V X) : (X \ (copy U ∪ copy V)).card ≤ 5 + (copy U ∩ copy V).card := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset h.left h.right)
  have h2 := Finset.card_union_add_card_inter (copy U) (copy V)
  have := h.card
  rw [card_copy, card_copy] at h2
  omega

/-- **With a coincidence the first description applies.** -/
theorem first_of_coincidence (h : Setting U V X) {a : Ray} (a1 : a ∈ big U) (a2 : a ∈ big V) : First U V := by
  by_contra hF
  have uniq : ∀ p ∈ big U, p ∈ big V → p = a := by
    intro p h1 h2
    by_contra pa
    obtain ⟨q, hq, o, qa⟩ := two_neighbours h2 a
    exact hF ⟨a, a1, a2, p, h1, q, hq, o, pa, qa⟩
  have ho := outside_card h
  have k1 := kept_card U a
  have k2 := kept_card V a
  by_cases k : a ∈ copy U ∧ a ∈ copy V
  · have t : (copy U ∩ copy V).card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
      obtain ⟨p1, p2⟩ := Finset.mem_inter.1 hp
      obtain ⟨q1, q2⟩ := Finset.mem_inter.1 hq
      rw [uniq p (copy_big p1) (copy_big p2), uniq q (copy_big q1) (copy_big q2)]
    by_cases b : a ∈ rays U bodyV ∧ a ∈ rays V bodyV
    · -- one exterior ray is reserved for `a`
      obtain ⟨u, hu, w, hw, B⟩ := h.coveredLeft a b.1
      have : ∃ e ∈ X \ (copy U ∪ copy V), Orth rep a e := by
        by_contra hn
        push Not at hn
        have cl : ∀ u ∈ X, Orth rep a u → u ∈ copy U ∨ u ∈ copy V := fun u hu o => by
          by_contra n; push Not at n
          exact hn u (Finset.mem_sdiff.2 ⟨hu, by simpa using n⟩) o
        rcases cl u hu B.1 with x1 | x1 <;> rcases cl w hw B.2.1 with x2 | x2
        · exact no_base b.1 x1 x2 B
        · exact hF ⟨a, a1, a2, u, copy_big x1, w, copy_big x2, B.2.2, (perp_ne B.1).symm, (perp_ne B.2.1).symm⟩
        · exact hF ⟨a, a1, a2, w, copy_big x2, u, copy_big x1, orth_symm B.2.2, (perp_ne B.2.1).symm, (perp_ne B.1).symm⟩
        · exact no_base b.2 x1 x2 B
      obtain ⟨e, he, o⟩ := this
      have := kept_le h hF a1 a2 (T := (X \ (copy U ∪ copy V)).erase e) (by
        rintro f hf ⟨y, hy, oy⟩
        obtain ⟨-, f1, f2, f3⟩ := mem_outer.1 hf
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_sdiff.2 ⟨f1, by simp [f2, f3]⟩⟩
        rintro rfl
        rcases hy with hy | hy
        · exact (Finset.mem_filter.1 hy).2.1 (one_body' f2 (Finset.mem_filter.1 hy).1 b.1 oy o)
        · exact (Finset.mem_filter.1 hy).2.1 (one_body' f3 (Finset.mem_filter.1 hy).1 b.2 oy o))
      rw [Finset.card_erase_of_mem he] at this
      omega
    · have := kept_le h hF a1 a2 (T := X \ (copy U ∪ copy V)) fun f hf _ => Finset.mem_of_mem_erase hf
      have : (kept U a).card = 4 ∨ (kept V a).card = 4 := by
        by_cases b1 : a ∈ rays U bodyV
        · exact Or.inr (k2.2 (fun b2 => b ⟨b1, b2⟩) k.2)
        · exact Or.inl (k1.2 b1 k.1)
      omega
  · have t : (copy U ∩ copy V).card = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun p hp => k (by
      obtain ⟨p1, p2⟩ := Finset.mem_inter.1 hp
      rw [← uniq p (copy_big p1) (copy_big p2)]; exact ⟨p1, p2⟩))
    have := kept_le h hF a1 a2 (T := X \ (copy U ∪ copy V)) fun f hf _ => Finset.mem_of_mem_erase hf
    omega

/-! ### No coincidence -/

/-- The assignment to a body: one exterior ray, or two if one is not possible. -/
def Assigned (W O : Finset Ray) (y : Ray) (D : Finset Ray) : Prop :=
  (∃ e u, D = {e} ∧ Base rep y e u ∧ e ∈ O ∧ u ∈ W) ∨ (¬∃ e u, Base rep y e u ∧ e ∈ O ∧ u ∈ W) ∧ ∃ e f, D = {e, f} ∧ Base rep y e f ∧ e ∈ O ∧ f ∈ O

theorem assigned (h : Setting U V X) (hc : ∀ p ∈ big U, p ∉ big V) {y : Ray} (hy : y ∈ rays U bodyV) : ∃ D, Assigned (copy U ∪ copy V) (X \ (copy U ∪ copy V)) y D := by
  by_cases s : ∃ e u, Base rep y e u ∧ e ∈ X \ (copy U ∪ copy V) ∧ u ∈ copy U ∪ copy V
  · obtain ⟨e, u, B, he, hu⟩ := s
    exact ⟨{e}, Or.inl ⟨e, u, rfl, B, he, hu⟩⟩
  · obtain ⟨u, hu, w, hw, B⟩ := h.coveredLeft y hy
    have ym := body_copy hy
    have two : ¬(u ∈ copy U ∪ copy V ∧ w ∈ copy U ∪ copy V) := by
      rintro ⟨k1, k2⟩
      rcases Finset.mem_union.1 k1 with k1 | k1 <;> rcases Finset.mem_union.1 k2 with k2 | k2
      · exact no_base hy k1 k2 B
      · exact hc w (two_old ym k1 (perp_ne B.1) (orth_symm B.2.1) (orth_symm B.2.2)) (copy_big k2)
      · exact hc u (two_old ym k2 (perp_ne B.2.1) (orth_symm B.1) B.2.2) (copy_big k1)
      · exact hc y (copy_big ym) (two_old k1 k2 (perp_ne B.2.2) B.1 B.2.1)
    by_cases k1 : u ∈ copy U ∪ copy V
    · exact absurd ⟨w, u, B.swap, Finset.mem_sdiff.2 ⟨hw, fun k2 => two ⟨k1, k2⟩⟩, k1⟩ s
    by_cases k2 : w ∈ copy U ∪ copy V
    · exact absurd ⟨u, w, B, Finset.mem_sdiff.2 ⟨hu, k1⟩, k2⟩ s
    exact ⟨{u, w}, Or.inr ⟨s, u, w, rfl, B, Finset.mem_sdiff.2 ⟨hu, k1⟩, Finset.mem_sdiff.2 ⟨hw, k2⟩⟩⟩

theorem Assigned.orth {W O D : Finset Ray} {y e : Ray} (h : Assigned W O y D) (he : e ∈ D) : Orth rep y e ∧ e ∈ O := by
  rcases h with ⟨e', u, rfl, B, h1, -⟩ | ⟨-, e', f, rfl, B, h1, h2⟩
  · rw [Finset.mem_singleton.1 he]; exact ⟨B.1, h1⟩
  · rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨B.1, h1⟩
    · rw [Finset.mem_singleton.1 he]; exact ⟨B.2.1, h2⟩

theorem Assigned.card {W O D : Finset Ray} {y : Ray} (h : Assigned W O y D) : D.card = 1 ∨ D.card = 2 := by
  rcases h with ⟨e', u, rfl, B, h1, -⟩ | ⟨-, e', f, rfl, B, h1, h2⟩
  · exact Or.inl (by simp)
  · exact Or.inr (Finset.card_pair (perp_ne B.2.2))

/-- The first rule: a single assignment at `y` whose exterior ray meets the body `z` of the other copy. -/
theorem single_rule (hc : ∀ p ∈ big U, p ∉ big V) {O D : Finset Ray} (hO : ∀ e ∈ O, e ∉ copy U ∧ e ∉ copy V) {y z e : Ray} (hy : y ∈ rays U bodyV) (hz : z ∈ rays V bodyV) (h : Assigned (copy U ∪ copy V) O y D) (h1 : D.card = 1) (he : e ∈ D)
    (hze : Orth rep z e) : Orth rep y z ∨ e ∈ rays U CV := by
  rcases h with ⟨e', u, rfl, B, he', hu⟩ | ⟨-, e', f, rfl, B, -, -⟩
  · obtain rfl := Finset.mem_singleton.1 he
    obtain ⟨n1, n2⟩ := hO _ he'
    rcases Finset.mem_union.1 hu with hu | hu
    · exact Or.inr (two_old_C n1 (body_copy hy) hu (perp_ne B.2.1) (orth_symm B.1) B.2.2)
    · by_cases uz : u = z
      · exact Or.inl (uz ▸ B.2.1)
      exfalso
      have ec := two_old_C n2 hu (body_copy hz) uz B.2.2 (orth_symm hze)
      obtain ⟨b, hb, f, hf, -, bf, all⟩ := C_two ec
      have uz' : Orth rep u z := by
        rcases (all u hu).1 B.2.2 with rfl | rfl <;> rcases (all z (body_copy hz)).1 (orth_symm hze) with rfl | rfl
        exacts [absurd rfl uz, bf, orth_symm bf, absurd rfl uz]
      have : y = z := normal_eq (perp_ne B.2.2) B.1 B.2.1 hze (orth_symm uz')
      exact hc y (copy_big (body_copy hy)) (copy_big (this ▸ body_copy hz))
  · exact absurd (h1 ▸ Finset.card_pair (perp_ne B.2.2)) (by norm_num)

/-- The second rule: if the other body has a double assignment, the ray is in `C`. -/
theorem double_rule (hc : ∀ p ∈ big U, p ∉ big V) {O D D' : Finset Ray} (hO : ∀ e ∈ O, e ∉ copy U ∧ e ∉ copy V) {y z e : Ray} (hy : y ∈ rays U bodyV) (hz : z ∈ rays V bodyV) (h : Assigned (copy U ∪ copy V) O y D) (h1 : D.card = 1)
    (he : e ∈ D) (h' : Assigned (copy U ∪ copy V) O z D') (h2 : D'.card = 2) (he' : e ∈ D') : e ∈ rays U CV := by
  refine (single_rule hc hO hy hz h h1 he (h'.orth he').1).resolve_left fun o => ?_
  have o' := (h'.orth he').1
  rcases h' with ⟨e', u, rfl, -⟩ | ⟨n, -⟩
  · simp at h2
  · exact n ⟨e, y, ⟨o', orth_symm o, orth_symm (h.orth he).1⟩, (h.orth he).2, Finset.mem_union_left _ (body_copy hy)⟩

/-- The rays of a double assignment. -/
theorem double_rays {W O D : Finset Ray} {y : Ray} (h : Assigned W O y D) (h2 : D.card = 2) {e : Ray} (he : e ∈ D) : ∃ f ∈ D, f ≠ e ∧ Base rep y e f ∧ D = {e, f} := by
  rcases h with ⟨e', u, rfl, -⟩ | ⟨-, e', f, rfl, B, -, -⟩
  · simp at h2
  · rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨f, by simp, (perp_ne B.2.2).symm, B, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 he
      exact ⟨e', by simp, perp_ne B.2.2, B.swap, Finset.pair_comm _ _⟩

/-- Both copies without a double: three matched singles. -/
theorem three_of_card {I J : Finset Ray} {D D' : Ray → Finset Ray} {S : Finset Ray} (hS : 3 ≤ S.card) (hI : ∀ y ∈ I, y ∈ rays U bodyV) (hJ : ∀ y ∈ J, y ∈ rays V bodyV)
    (h : ∀ e ∈ S, ∃ y ∈ I, ∃ z ∈ J, D y = {e} ∧ D' z = {e} ∧ Orth rep y z) : ∃ a ∈ copy U, a ∈ copy V := by
  choose! y hy z hz d1 d2 o using h
  obtain ⟨T, hT, h3⟩ := Finset.exists_subset_card_eq hS
  let f := T.equivFinOfCardEq h3
  have hf : ∀ i, (f.symm i).1 ∈ S := fun i => hT (f.symm i).2
  refine three_matched (y := fun i => y (f.symm i)) (z := fun i => z (f.symm i)) (fun i => hI _ (hy _ (hf i))) (fun i => hJ _ (hz _ (hf i))) (fun i j e => ?_) (fun i j e => ?_) fun i => o _ (hf i)
  · have := (d1 _ (hf i)).symm.trans ((congrArg D e).trans (d1 _ (hf j)))
    exact f.symm.injective (Subtype.ext (Finset.singleton_injective this))
  · have := (d2 _ (hf i)).symm.trans ((congrArg D' e).trans (d2 _ (hf j)))
    exact f.symm.injective (Subtype.ext (Finset.singleton_injective this))

/-- The total size of the assignments of one copy. -/
theorem sizes {I O : Finset Ray} {D : Ray → Finset Ray} (h4 : I.card = 4) (hO : O.card ≤ 5) (sub : ∀ y ∈ I, D y ⊆ O) (dis : ∀ i ∈ I, ∀ j ∈ I, ∀ e, e ∈ D i → e ∈ D j → i = j) (c : ∀ y ∈ I, (D y).card = 1 ∨ (D y).card = 2) :
    ((∀ y ∈ I, (D y).card = 1) ∧ (I.biUnion D).card = 4) ∨ ∃ a ∈ I, (D a).card = 2 ∧ (∀ y ∈ I, y ≠ a → (D y).card = 1) ∧ (I.biUnion D).card = 5 := by
  have hc : (I.biUnion D).card = I.card + (I.filter fun i => (D i).card = 2).card := by
    rw [Finset.card_biUnion fun i hi j hj ij => Finset.disjoint_left.2 fun e a b => ij (dis i hi j hj e a b), Finset.card_filter, Finset.card_eq_sum_ones I, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := c i hi
    split_ifs <;> omega
  have le : (I.biUnion D).card ≤ O.card := Finset.card_le_card (Finset.biUnion_subset.2 sub)
  by_cases k : ∃ a ∈ I, (D a).card = 2
  · obtain ⟨a, ha, h2⟩ := k
    have am : a ∈ I.filter fun i => (D i).card = 2 := Finset.mem_filter.2 ⟨ha, h2⟩
    have : 0 < (I.filter fun i => (D i).card = 2).card := Finset.card_pos.2 ⟨a, am⟩
    refine Or.inr ⟨a, ha, h2, fun y hy ya => (c y hy).resolve_right fun k => ya ?_, by omega⟩
    exact Finset.card_le_one.1 (show (I.filter fun i => (D i).card = 2).card ≤ 1 by omega) y (Finset.mem_filter.2 ⟨hy, k⟩) a am
  · push Not at k
    refine Or.inl ⟨fun y hy => (c y hy).resolve_right (k y hy), ?_⟩
    rw [hc, Finset.filter_false_of_mem k, h4]; rfl

/-- One copy with a double, the other without: three matched singles. -/
theorem mixed_case {O : Finset Ray} (hc : ∀ p ∈ big U, p ∉ big V) (hO : ∀ e ∈ O, e ∉ copy U ∧ e ∉ copy V) (h5 : O.card ≤ 5) {D D' : Ray → Finset Ray} (hD : ∀ y ∈ rays U bodyV, Assigned (copy U ∪ copy V) O y (D y))
    (hD' : ∀ y ∈ rays V bodyV, Assigned (copy U ∪ copy V) O y (D' y)) (s : ∀ y ∈ rays V bodyV, (D' y).card = 1) (c1 : 4 ≤ ((rays U bodyV).biUnion D).card) (c2 : ((rays V bodyV).biUnion D').card = 4)
    (hd : (∀ y ∈ rays U bodyV, (D y).card = 1) ∨ ∃ a ∈ rays U bodyV, (D a).card = 2 ∧ (∀ y ∈ rays U bodyV, y ≠ a → (D y).card = 1) ∧ ((rays U bodyV).biUnion D).card = 5) : ∃ a ∈ copy U, a ∈ copy V := by
  have hc' : ∀ p ∈ big V, p ∉ big U := fun p h1 h2 => hc p h2 h1
  have hO' : ∀ e ∈ O, e ∉ copy V ∧ e ∉ copy U := fun e he => (hO e he).symm
  have cu : ((rays U bodyV).biUnion D ∪ (rays V bodyV).biUnion D').card ≤ 5 := (Finset.card_le_card (Finset.union_subset (Finset.biUnion_subset.2 fun y hy e he => ((hD y hy).orth he).2) (Finset.biUnion_subset.2 fun y hy e he => ((hD' y hy).orth he).2))).trans h5
  have ci := Finset.card_union_add_card_inter ((rays U bodyV).biUnion D) ((rays V bodyV).biUnion D')
  have ss : ∀ y ∈ rays U bodyV, ∀ z ∈ rays V bodyV, (D y).card = 1 → ∀ e, e ∈ D y → e ∈ D' z → D y = {e} ∧ D' z = {e} ∧ Orth rep y z := by
    intro y hy z hz h1 e e1 e2
    have one : ∀ {T : Finset Ray}, T.card = 1 → e ∈ T → T = {e} := fun h m => by obtain ⟨f, rfl⟩ := Finset.card_eq_one.1 h; rw [Finset.mem_singleton.1 m]
    refine ⟨one h1 e1, one (s z hz) e2, ?_⟩
    rcases single_rule hc hO hy hz (hD y hy) h1 e1 ((hD' z hz).orth e2).1 with o | k1
    · exact o
    have h' : Assigned (copy V ∪ copy U) O z (D' z) := by rw [Finset.union_comm]; exact hD' z hz
    rcases single_rule hc' hO' hz hy h' (s z hz) e2 ((hD y hy).orth e1).1 with o | k2
    · exact orth_symm o
    · exact absurd (C_big k2) (hc e (C_big k1))
  rcases hd with s1 | ⟨a, ha, a2, s1, c5⟩
  · refine three_of_card (S := (rays U bodyV).biUnion D ∩ (rays V bodyV).biUnion D') (D := D) (D' := D') (by omega) (fun _ h => h) (fun _ h => h) fun e he => ?_
    obtain ⟨he, hf⟩ := Finset.mem_inter.1 he
    obtain ⟨y, hy, ey⟩ := Finset.mem_biUnion.1 he
    obtain ⟨z, hz, ez⟩ := Finset.mem_biUnion.1 hf
    exact ⟨y, hy, z, hz, ss y hy z hz (s1 y hy) e ey ez⟩
  · have le : (((rays U bodyV).biUnion D ∩ (rays V bodyV).biUnion D') ∩ D a).card ≤ 1 := by
      refine Finset.card_le_one.2 fun e he f hf => ?_
      by_contra ef
      have inC : ∀ e ∈ ((rays U bodyV).biUnion D ∩ (rays V bodyV).biUnion D') ∩ D a, e ∈ rays V CV := by
        intro e he
        obtain ⟨he, h3⟩ := Finset.mem_inter.1 he
        obtain ⟨z, hz, ez⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 he).2
        have h' : ∀ {z D}, Assigned (copy U ∪ copy V) O z D → Assigned (copy V ∪ copy U) O z D := fun h => by rw [Finset.union_comm]; exact h
        exact double_rule hc' hO' hz ha (h' (hD' z hz)) (s z hz) ez (h' (hD a ha)) a2 h3
      obtain ⟨g, hg, -, B, e3⟩ := double_rays (hD a ha) a2 (Finset.mem_inter.1 he).2
      have fg : f = g := by
        have := (Finset.mem_inter.1 hf).2
        rw [e3] at this
        rcases Finset.mem_insert.1 this with k | k
        exacts [absurd k.symm ef, Finset.mem_singleton.1 k]
      exact C_apart (inC e he) (inC f hf) (fg ▸ B.2.2)
    have := Finset.card_sdiff_add_card_inter ((rays U bodyV).biUnion D ∩ (rays V bodyV).biUnion D') (D a)
    refine three_of_card (S := ((rays U bodyV).biUnion D ∩ (rays V bodyV).biUnion D') \ D a) (D := D) (D' := D') (by omega) (fun _ h => h) (fun _ h => h) fun e he => ?_
    obtain ⟨he, na⟩ := Finset.mem_sdiff.1 he
    obtain ⟨he, hf⟩ := Finset.mem_inter.1 he
    obtain ⟨y, hy, ey⟩ := Finset.mem_biUnion.1 he
    obtain ⟨z, hz, ez⟩ := Finset.mem_biUnion.1 hf
    exact ⟨y, hy, z, hz, ss y hy z hz (s1 y hy fun k => na (k ▸ ey)) e ey ez⟩

/-- **Without a coincidence the second description applies.** -/
theorem second_of_none (h : Setting U V X) (hc : ∀ p ∈ big U, p ∉ big V) : Second U V := by
  have hc' : ∀ p ∈ big V, p ∉ big U := fun p h1 h2 => hc p h2 h1
  have sw : ∀ {z D}, Assigned (copy V ∪ copy U) (X \ (copy V ∪ copy U)) z D → Assigned (copy U ∪ copy V) (X \ (copy U ∪ copy V)) z D := fun h => by rw [Finset.union_comm (copy U)]; exact h
  have sw' : ∀ {z D O}, Assigned (copy U ∪ copy V) O z D → Assigned (copy V ∪ copy U) O z D := fun h => by rw [Finset.union_comm (copy V)]; exact h
  have hD : ∀ y ∈ rays U bodyV, ∃ D, Assigned (copy U ∪ copy V) (X \ (copy U ∪ copy V)) y D := fun y hy => assigned h hc hy
  have hD' : ∀ y ∈ rays V bodyV, ∃ D, Assigned (copy U ∪ copy V) (X \ (copy U ∪ copy V)) y D := fun y hy => (assigned h.symm hc' hy).imp fun _ k => sw k
  choose! D hD using hD
  choose! D' hD' using hD'
  have h5 : (X \ (copy U ∪ copy V)).card ≤ 5 := by
    have := outside_card h
    rwa [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun p hp => hc p (copy_big (Finset.mem_inter.1 hp).1) (copy_big (Finset.mem_inter.1 hp).2))] at this
  have hO : ∀ e ∈ X \ (copy U ∪ copy V), e ∉ copy U ∧ e ∉ copy V := fun e he => by simpa using (Finset.mem_sdiff.1 he).2
  have hO' : ∀ e ∈ X \ (copy U ∪ copy V), e ∉ copy V ∧ e ∉ copy U := fun e he => (hO e he).symm
  have sA := sizes card_body h5 (fun y hy e he => ((hD y hy).orth he).2) (fun i hi j hj e ei ej => one_body' (hO e ((hD i hi).orth ei).2).1 hi hj ((hD i hi).orth ei).1 ((hD j hj).orth ej).1) fun y hy => (hD y hy).card
  have sB := sizes card_body h5 (fun y hy e he => ((hD' y hy).orth he).2) (fun i hi j hj e ei ej => one_body' (hO e ((hD' i hi).orth ei).2).2 hi hj ((hD' i hi).orth ei).1 ((hD' j hj).orth ej).1) fun y hy => (hD' y hy).card
  have no : ∀ {P : Prop}, (∃ a ∈ copy U, a ∈ copy V) → P := fun ⟨a, a1, a2⟩ => absurd (copy_big a2) (hc a (copy_big a1))
  rcases sB with ⟨s, c2⟩ | ⟨b, hb, b2, s2, c2⟩
  · refine no (mixed_case hc hO h5 hD hD' s ?_ c2 (sA.imp (fun k => k.1) id))
    rcases sA with k | ⟨a, -, -, -, k⟩ <;> omega
  rcases sA with ⟨s, c1⟩ | ⟨a, ha, a2, s1, c1⟩
  · obtain ⟨a, a1, a2⟩ := mixed_case hc' hO' h5 (fun y hy => sw' (hD' y hy)) (fun y hy => sw' (hD y hy)) s (by omega) c1 (Or.inr ⟨b, hb, b2, s2, c2⟩)
    exact no ⟨a, a2, a1⟩
  -- a double on each side: all exterior rays are used on both sides
  have eA : (rays U bodyV).biUnion D = X \ (copy U ∪ copy V) := Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.2 fun y hy e he => ((hD y hy).orth he).2) (by omega)
  have eB : (rays V bodyV).biUnion D' = X \ (copy U ∪ copy V) := Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.2 fun y hy e he => ((hD' y hy).orth he).2) (by omega)
  have r1 : ∀ e ∈ D a, e ∉ D' b → e ∈ rays V CV := fun e he n => by
    have := ((hD a ha).orth he).2
    rw [← eB] at this
    obtain ⟨z, hz, ez⟩ := Finset.mem_biUnion.1 this
    exact double_rule hc' hO' hz ha (sw' (hD' z hz)) (s2 z hz fun k => n (k ▸ ez)) ez (sw' (hD a ha)) a2 he
  have r2 : ∀ e ∈ D' b, e ∉ D a → e ∈ rays U CV := fun e he n => by
    have := ((hD' b hb).orth he).2
    rw [← eA] at this
    obtain ⟨z, hz, ez⟩ := Finset.mem_biUnion.1 this
    exact double_rule hc hO hz hb (hD z hz) (s1 z hz fun k => n (k ▸ ez)) ez (hD' b hb) b2 he
  obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < (D a).card by omega)
  obtain ⟨f, hf, -, B, -⟩ := double_rays (hD a ha) a2 he
  have : ∃ r ∈ D a, r ∈ D' b := by
    by_contra n
    push Not at n
    exact C_apart (r1 e he (n e he)) (r1 f hf (n f hf)) B.2.2
  obtain ⟨r, ra, rb⟩ := this
  obtain ⟨f, hf, -, B, -⟩ := double_rays (hD a ha) a2 ra
  obtain ⟨g, hg, -, B', -⟩ := double_rays (hD' b hb) b2 rb
  have ab : a ≠ b := fun e => hc a (copy_big (body_copy ha)) (e ▸ copy_big (body_copy hb))
  have nf : f ∉ D' b := fun k => ab (normal_eq (perp_ne B.2.2) B.1 B.2.1 B'.1 ((hD' b hb).orth k).1)
  have ng : g ∉ D a := fun k => ab (normal_eq (perp_ne B'.2.2) B.1 ((hD a ha).orth k).1 B'.1 B'.2.1)
  have fC := r1 f hf nf
  have gC := r2 g hg ng
  have rO := hO r ((hD a ha).orth ra).2
  exact ⟨r, body_C ha gC (orth_symm B.1) B'.2.2 rO.1, body_C hb fC (orth_symm B'.1) B.2.2 rO.2, g, gC, b, hb, orth_symm B'.2.1, orth_symm B'.2.2, B'.1⟩

/-- **At least one of the two descriptions applies.** -/
theorem descriptions (h : Setting U V X) : First U V ∨ Second U V := by
  by_cases k : ∃ a ∈ big U, a ∈ big V
  · obtain ⟨a, a1, a2⟩ := k; exact Or.inl (first_of_coincidence h a1 a2)
  · push Not at k; exact Or.inr (second_of_none h k)

end OneCopy
