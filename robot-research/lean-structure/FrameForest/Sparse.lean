import FlatFits.Eight

/-!
# Graphs without rings of three or four and few edges (for math-model 033b)

`H` is the graph of bases.  `inside H U t`: the number of neighbours of `t` in `U`; `e H U`: the number
of edges inside `U`.  Main result `excess`: with at most ten edges, degree at most three and without
obstruction A, `e U ≤ |U| + 1`; and `e U ≤ |U|` for `|U| ≤ 6`, `e U < |U|` for `1 ≤ |U| ≤ 4`.
-/

open Classical FlatFits Finset
open scoped SimpleGraph
open SimpleGraph (IsContained)

set_option linter.unusedSectionVars false

namespace FrameForest

variable {B : Type*} [Fintype B] (H : SimpleGraph B)

/-- The number of neighbours of `t` in `U`. -/
noncomputable def inside (U : Finset B) (t : B) : ℕ := {s ∈ U | H.Adj t s}.card

/-- The number of edges inside `U`. -/
noncomputable def e (U : Finset B) : ℕ := (H.induce (U : Set B)).edgeFinset.card

variable {H}

lemma inside_eq (U : Finset B) (t : (U : Set B)) : (H.induce (U : Set B)).degree t = inside H U t := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, inside,
    ← card_map (Function.Embedding.subtype (· ∈ (U : Set B)))]
  congr 1; ext s
  simp only [mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
    Subtype.exists, mem_filter]
  constructor
  · rintro ⟨a, ha, h, rfl⟩; exact ⟨ha, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨s, h1, h2, rfl⟩

lemma sum_set (U : Finset B) (f : B → ℕ) : ∑ t : (U : Set B), f t = ∑ t ∈ U, f t := by
  rw [← sum_coe_sort U f]; rfl

lemma sum_inside (U : Finset B) : ∑ t ∈ U, inside H U t = 2 * e H U := by
  rw [e, ← SimpleGraph.sum_degrees_eq_twice_card_edges, ← sum_set]
  exact sum_congr rfl fun t _ => (inside_eq U t).symm

lemma card_set (U : Finset B) : Fintype.card (U : Set B) = U.card := by simp

/-- `H.degree`, split over a set and its complement. -/
lemma degree_split (U : Finset B) (t : B) : H.degree t = inside H U t + inside H Uᶜ t := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, inside, inside,
    ← card_filter_add_card_filter_not (s := H.neighborFinset t) (· ∈ U)]
  congr 1 <;> congr 1 <;> ext s <;> simp [and_comm]

lemma inside_union {U W : Finset B} (h : Disjoint U W) (t : B) :
    inside H (U ∪ W) t = inside H U t + inside H W t := by
  rw [inside, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]; rfl

/-- The edges between two sets, counted from both sides. -/
lemma cross (U W : Finset B) : ∑ t ∈ U, inside H W t = ∑ t ∈ W, inside H U t := by
  simp only [inside, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by simp only [H.adj_comm]

lemma e_union {U W : Finset B} (h : Disjoint U W) :
    e H (U ∪ W) = e H U + e H W + ∑ t ∈ W, inside H U t := by
  have h1 := sum_inside (H := H) (U ∪ W)
  rw [sum_union h, sum_congr rfl fun t _ => inside_union h t, sum_congr rfl fun t _ => inside_union h t,
    sum_add_distrib, sum_add_distrib, sum_inside, sum_inside, cross U W] at h1
  omega

lemma e_univ : e H univ = H.edgeFinset.card := by
  have h1 := sum_inside (H := H) univ
  have h2 := H.sum_degrees_eq_twice_card_edges
  have h3 : ∀ t, inside H univ t = H.degree t := fun t => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, inside]; congr 1; ext s; simp
  simp only [h3] at h1; omega

lemma e_le (U : Finset B) : e H U ≤ H.edgeFinset.card := by
  rw [← e_univ, ← union_compl U, e_union disjoint_compl_right]; omega

/-- A vertex of `U` has at most `e U` neighbours in `U`. -/
lemma inside_le_e {U : Finset B} {t : B} (ht : t ∈ U) : inside H U t ≤ e H U := by
  have h1 : ({t} ∪ U.erase t) = U := by rw [← insert_eq, insert_erase ht]
  have h2 := e_union (H := H) (U := {t}) (W := U.erase t) (by simp)
  rw [h1, ← cross, sum_singleton] at h2
  have h3 : inside H (U.erase t) t = inside H U t := by
    unfold inside; congr 1; ext s
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
  omega

/-- **Pairs at distance one or two**: `10 e ≤ u (u + 5)`. -/
theorem moore (h : NoShortRing H) (U : Finset B) : 10 * e H U ≤ U.card * (U.card + 5) := by
  set K := H.induce (U : Set B)
  have hK := h.induce (U : Set B)
  have h1 : ∑ v, (1 + ∑ u ∈ K.neighborFinset v, K.degree u) ≤ ∑ _v : (U : Set B), U.card :=
    sum_le_sum fun v _ => (ball_card K hK v).trans_eq (card_set U)
  have h2 : ∑ v, ∑ u ∈ K.neighborFinset v, K.degree u = ∑ u, K.degree u * K.degree u := by
    simp only [← K.card_neighborFinset_eq_degree]
    rw [sum_comm' (t' := univ) (s' := fun u => K.neighborFinset u)
      (by intro a c; simp [K.adj_comm])]
    simp [sum_const]
  have h3 := K.sum_degrees_eq_twice_card_edges
  rw [sum_add_distrib, h2, sum_const, sum_const, card_univ, card_set] at h1
  have h4 : ∑ u, 5 * K.degree u ≤ ∑ u, (K.degree u * K.degree u + 6) := sum_le_sum fun u _ => by
    rcases le_or_gt (K.degree u) 2 with hd | hd
    · interval_cases K.degree u <;> omega
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd; rw [hr]; nlinarith
  rw [← mul_sum, h3, sum_add_distrib, sum_const, card_univ, card_set] at h4
  simp only [smul_eq_mul, mul_one] at h1 h4
  change 10 * K.edgeFinset.card ≤ _
  nlinarith

/-- **The excess of a set of bases.** -/
theorem excess (h : NoShortRing H) (hd : ∀ v, H.degree v ≤ 3) (hA : ¬obsA ⊑ H)
    (hw : H.edgeFinset.card ≤ 10) (U : Finset B) :
    e H U ≤ U.card + 1 ∧ (U.card ≤ 6 → e H U ≤ U.card) ∧ (1 ≤ U.card → U.card ≤ 4 → e H U + 1 ≤ U.card) := by
  have h1 := moore h U
  have h2 := e_le (H := H) U
  have h3 : U.card = 8 → e H U ≤ 9 := by
    intro h8
    by_contra hc
    refine hA ((eight_ten (H.induce (U : Set B)) (h.induce _) (fun v => ?_) (by rw [card_set, h8])
      (by unfold e at hc; omega)).trans ⟨SimpleGraph.Copy.induce H _⟩)
    rw [inside_eq]
    have := degree_split (H := H) U v
    have := hd v
    omega
  rcases le_or_gt U.card 8 with h8 | h8
  · generalize U.card = u at *
    interval_cases u <;> omega
  · omega

/-- **Only one core.**  `U` has more edges than members; every member of `U'` has two neighbours in `U'`.
Then `U'` is contained in `U` (at most ten edges, at most thirteen bases). -/
theorem core_unique (h : NoShortRing H) (hd : ∀ v, H.degree v ≤ 3) (hA : ¬obsA ⊑ H)
    (hw : H.edgeFinset.card ≤ 10) (hB : Fintype.card B ≤ 13) {U U' : Finset B}
    (h1 : U.card + 1 ≤ e H U) (h2 : ∀ t ∈ U', 2 ≤ inside H U' t) : U' ⊆ U := by
  by_contra hc
  set Q := U' \ U with hQ
  have q0 : 1 ≤ Q.card := card_pos.2 (sdiff_nonempty.2 hc)
  have dj : Disjoint U Q := disjoint_sdiff
  have e1 := e_union (H := H) dj
  have h3 : ∑ _t ∈ Q, 2 ≤ ∑ t ∈ Q, (inside H U t + inside H Q t) := sum_le_sum fun t ht => by
    refine (h2 t (mem_sdiff.1 ht).1).trans ?_
    rw [← inside_union dj]
    refine card_le_card (filter_subset_filter _ ?_)
    rw [hQ, union_sdiff_self_eq_union]; exact subset_union_right
  rw [sum_const, sum_add_distrib, sum_inside, smul_eq_mul] at h3
  have b1 := excess h hd hA hw U
  have b2 := excess h hd hA hw Q
  have b3 := excess h hd hA hw (U ∪ Q)
  have b4 := e_le (H := H) (U ∪ Q)
  have c1 := card_union_of_disjoint dj
  have c2 := card_le_univ (U ∪ Q)
  omega

/-- Numbers of vertices of degree 1, 2, 3, and what `excess` says about the vertices of degree at
least two. -/
theorem degree_counts (hd : ∀ v, H.degree v ≤ 3) :
    ∃ n₁ n₂ n₃ : ℕ, n₁ = ({v | H.degree v = 1} : Finset B).card ∧
      n₂ = ({v | H.degree v = 2} : Finset B).card ∧ n₃ = ({v | H.degree v = 3} : Finset B).card ∧ n₁ + 2 * n₂ + 3 * n₃ = 2 * H.edgeFinset.card ∧
      ({v | 2 ≤ H.degree v} : Finset B).card = n₂ + n₃ ∧
      2 * n₂ + 3 * n₃ ≤ 2 * e H {v | 2 ≤ H.degree v} + n₁ ∧
      ∑ v, ((H.degree v : ℤ) * H.degree v - 2 * H.degree v) = 3 * n₃ - n₁ := by
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [← H.sum_degrees_eq_twice_card_edges]
    simp only [card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have := hd v
    interval_cases H.degree v <;> simp
  · simp only [card_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have := hd v
    interval_cases H.degree v <;> simp
  · set P : Finset B := {v | 2 ≤ H.degree v}
    have h1 : ∑ v ∈ P, H.degree v = 2 * e H P + ∑ v ∈ Pᶜ, inside H P v := by
      rw [sum_congr rfl fun v _ => degree_split P v, sum_add_distrib, sum_inside, cross]
    have h2 : ∑ v ∈ Pᶜ, inside H P v ≤ ({v | H.degree v = 1} : Finset B).card := by
      rw [card_filter, ← sum_filter_add_sum_filter_not univ (· ∈ Pᶜ)]
      refine le_trans ?_ (Nat.le_add_right _ _)
      rw [filter_mem_eq_inter, univ_inter]
      refine sum_le_sum fun v hv => ?_
      have h3 := degree_split (H := H) P v
      simp only [P, mem_compl, mem_filter, mem_univ, true_and, not_le] at hv
      split_ifs <;> omega
    have h3 : ∑ v ∈ P, H.degree v = 2 * ({v | H.degree v = 2} : Finset B).card +
        3 * ({v | H.degree v = 3} : Finset B).card := by
      simp only [P, sum_filter, card_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := hd v
      interval_cases H.degree v <;> simp
    omega
  · simp only [card_filter, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    have := hd v
    interval_cases H.degree v <;> simp

end FrameForest
