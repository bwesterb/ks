import TwelveOff29.Statement

/-!
# Graphs of maximum degree two: pure combinatorics (087c, section 1; 087d, section 3)

`seventeen`: twelve vertices, seven edges, maximum degree two, no ring of three or four: one of the seventeen patterns.  No hypothesis.
-/

open Classical

namespace TwelveOff29

variable {B : Type} [Fintype B] {H : SimpleGraph B}

theorem mem_comp {C : H.ConnectedComponent} {b : B} : b ∈ Finset.univ.filter (fun b => H.connectedComponentMk b = C) ↔ H.connectedComponentMk b = C := by simp

theorem comp_adj {b c : B} (h : H.Adj b c) : H.connectedComponentMk b = H.connectedComponentMk c := SimpleGraph.ConnectedComponent.sound h.reachable

theorem size_pos (C : H.ConnectedComponent) : 1 ≤ size H C := by
  induction C using SimpleGraph.ConnectedComponent.ind with | _ b
  exact Finset.card_pos.2 ⟨b, mem_comp.2 rfl⟩

/-- **The degrees in a component**: twice its edges, and a connected graph on `n` vertices has at least `n - 1` edges. -/
theorem degrees_comp (C : H.ConnectedComponent) : ∃ m, ∑ b with H.connectedComponentMk b = C, H.degree b = 2 * m ∧ size H C ≤ m + 1 := by
  let K := C.toSimpleGraph
  have hK : K.Connected := C.connected_toSimpleGraph
  have d : ∀ b : C, K.degree b = H.degree b.1 := fun b => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun c _ => c.1) (fun c hc => ?_) (fun c _ c' _ e => Subtype.ext e) fun c hc => ?_
    · rw [SimpleGraph.mem_neighborFinset] at hc ⊢; exact hc
    · rw [SimpleGraph.mem_neighborFinset] at hc
      have m : c ∈ C.supp := (comp_adj hc).symm.trans b.2
      exact ⟨⟨c, m⟩, (K.mem_neighborFinset _ _).2 hc, rfl⟩
  have e : ∑ b with H.connectedComponentMk b = C, H.degree b = ∑ b : C, K.degree b := by
    rw [Finset.sum_congr rfl fun b _ => d b]
    exact Finset.sum_subtype _ (fun b => by rw [mem_comp]; rfl) _
  refine ⟨K.edgeFinset.card, by rw [e, K.sum_degrees_eq_twice_card_edges], ?_⟩
  have h := hK.card_vert_le_card_edgeSet_add_one
  have s : Nat.card C = size H C := by
    unfold size
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ fun b => by rw [mem_comp]; rfl
  rw [s, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h
  exact h

/-- A ring has as many edges as vertices, a path one less. -/
theorem degrees_eq (h2 : ∀ b, H.degree b ≤ 2) (C : H.ConnectedComponent) :
    ∑ b with H.connectedComponentMk b = C, H.degree b + (if Closed H C then 0 else 2) = 2 * size H C := by
  split_ifs with h
  · rw [Finset.sum_congr rfl fun b hb => h b (mem_comp.1 hb), Finset.sum_const, smul_eq_mul]; unfold size; omega
  · obtain ⟨m, e, k⟩ := degrees_comp C
    unfold Closed at h
    push Not at h
    obtain ⟨b, hb, hn⟩ := h
    have : ∑ b with H.connectedComponentMk b = C, H.degree b < ∑ b with H.connectedComponentMk b = C, 2 :=
      Finset.sum_lt_sum (fun b _ => h2 b) ⟨b, mem_comp.2 hb, lt_of_le_of_ne (h2 b) hn⟩
    rw [Finset.sum_const, smul_eq_mul] at this
    change _ < size H C * 2 at this
    omega

theorem two_neighbours {b : B} (h : H.degree b = 2) : ∃ c d, c ≠ d ∧ H.Adj b c ∧ H.Adj b d ∧ ∀ e, H.Adj b e → e = c ∨ e = d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  obtain ⟨c, d, n, e⟩ := Finset.card_eq_two.1 h
  have m : ∀ u, H.Adj b u ↔ u = c ∨ u = d := fun u => by rw [← SimpleGraph.mem_neighborFinset, e]; simp
  exact ⟨c, d, n, (m c).2 (Or.inl rfl), (m d).2 (Or.inr rfl), fun u hu => (m u).1 hu⟩

/-- Another neighbour of a vertex of degree two. -/
theorem other_neighbour {b c : B} (h : H.degree b = 2) (_ : H.Adj b c) : ∃ d, d ≠ c ∧ H.Adj b d := by
  obtain ⟨u, v, n, hu, hv, -⟩ := two_neighbours h
  by_cases e : u = c
  · exact ⟨v, fun k => n (e.trans k.symm), hv⟩
  · exact ⟨u, e, hu⟩

/-- **A ring has at least five vertices.** -/
theorem five_le (S : FlatFits.NoShortRing H) {C : H.ConnectedComponent} (h : Closed H C) : 5 ≤ size H C := by
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (size_pos C)
  rw [mem_comp] at hb
  obtain ⟨c, d, cd, bc, bd, -⟩ := two_neighbours (h b hb)
  have hc := (comp_adj bc).symm.trans hb; have hd := (comp_adj bd).symm.trans hb
  obtain ⟨e, eb, ce⟩ := other_neighbour (h c hc) bc.symm
  obtain ⟨f, fb, df⟩ := other_neighbour (h d hd) bd.symm
  have he := (comp_adj ce).symm.trans hc; have hf := (comp_adj df).symm.trans hd
  have ncd : ¬H.Adj c d := S.three c b d bc.symm bd
  have ec : e ≠ c := ce.ne'
  have ed : e ≠ d := by rintro rfl; exact ncd ce
  have fd : f ≠ d := df.ne'
  have fc : f ≠ c := by rintro rfl; exact ncd df.symm
  have ef : e ≠ f := by rintro rfl; exact cd (S.four b e eb.symm c d bc ce.symm bd df.symm)
  have : ({b, c, d, e, f} : Finset B).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair ef]
    · simp [ed.symm, fd.symm]
    · simp [cd, ec.symm, fc.symm]
    · simp [bc.ne, bd.ne, eb.symm, fb.symm]
  rw [← this]
  refine Finset.card_le_card fun u hu => mem_comp.2 ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem sum_comp (f : B → ℕ) : ∑ b, f b = ∑ C : H.ConnectedComponent, ∑ b with H.connectedComponentMk b = C, f b :=
  (Finset.sum_fiberwise Finset.univ H.connectedComponentMk f).symm

/-- **The counts**: the orders of all components add up to the number of vertices, and the number of paths is vertices minus edges. -/
theorem counts (h2 : ∀ b, H.degree b ≤ 2) : (rings H).sum + (paths H).sum = Fintype.card B ∧ Multiset.card (paths H) + H.edgeFinset.card = Fintype.card B := by
  have a : Fintype.card B = ∑ C : H.ConnectedComponent, size H C := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, sum_comp (H := H)]
    exact Finset.sum_congr rfl fun C _ => by rw [← Finset.card_eq_sum_ones]; rfl
  have b := Finset.sum_filter_add_sum_filter_not Finset.univ (fun C => Closed H C) (size H)
  have c := H.sum_degrees_eq_twice_card_edges
  rw [sum_comp (H := H)] at c
  have d := Finset.sum_congr (rfl : (Finset.univ : Finset H.ConnectedComponent) = Finset.univ) fun C _ => degrees_eq h2 C
  rw [Finset.sum_add_distrib, c, ← Finset.mul_sum, ← a, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul] at d
  refine ⟨?_, ?_⟩
  · rw [a, ← b]; rfl
  · unfold paths; rw [Multiset.card_map, Finset.card_val]; omega

/-- A multiset of five numbers in decreasing order. -/
theorem sorted_five {P : Multiset ℕ} (h : Multiset.card P = 5) : ∃ a b c d e, P = {a, b, c, d, e} ∧ b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d := by
  have hs : (P.sort (· ≥ ·)).length = 5 := by rw [Multiset.length_sort, h]
  have he : ((P.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = P := Multiset.sort_eq P _
  have hp := Multiset.pairwise_sort P (· ≥ ·)
  generalize P.sort (· ≥ ·) = L at hs he hp
  match L, hs with
  | [a, b, c, d, e], _ =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
    exact ⟨a, b, c, d, e, he.symm, hp.1.1, hp.2.1.1, hp.2.2.1.1, hp.2.2.2.1⟩

/-- The partitions behind the seventeen patterns. -/
theorem partitions {R P : Multiset ℕ} (h5 : Multiset.card P = 5) (hs : R.sum + P.sum = 12) (hR : ∀ n ∈ R, 5 ≤ n) (hP : ∀ n ∈ P, 1 ≤ n) : (R, P) ∈ patterns := by
  obtain ⟨a, b, c, d, e, rfl, ab, bc, cd, de⟩ := sorted_five h5
  have e1 : 1 ≤ e := hP e (by simp)
  have s : ({a, b, c, d, e} : Multiset ℕ).sum = a + b + c + d + e := by simp; omega
  rw [s] at hs
  have hr : R = 0 ∨ ∃ r, R = {r} ∧ 5 ≤ r := by
    rcases Multiset.empty_or_exists_mem R with h | ⟨r, hr⟩
    · exact Or.inl h
    · obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem hr
      have r5 := hR r hr
      rcases Multiset.empty_or_exists_mem Q with rfl | ⟨q, hq⟩
      · exact Or.inr ⟨r, rfl, r5⟩
      · have q5 := hR q (Multiset.mem_cons_of_mem hq)
        have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) q hq
        rw [Multiset.sum_cons] at hs; omega
  rcases hr with rfl | ⟨r, rfl, r5⟩
  · rw [Multiset.sum_zero] at hs
    have : a ≤ 8 := by omega
    have : e ≤ 2 := by omega
    have : d ≤ 2 := by omega
    have : c ≤ 3 := by omega
    have : b ≤ 4 := by omega
    obtain rfl : a = 12 - b - c - d - e := by omega
    interval_cases e <;> interval_cases d <;> interval_cases c <;> interval_cases b <;> first | (exfalso; omega) | (simp [patterns])
  · rw [Multiset.sum_singleton] at hs
    have : a ≤ 3 := by omega
    have : e ≤ 1 := by omega
    have : d ≤ 1 := by omega
    have : c ≤ 1 := by omega
    have : b ≤ 2 := by omega
    obtain rfl : r = 12 - a - b - c - d - e := by omega
    interval_cases e; interval_cases d; interval_cases c
    interval_cases b <;> interval_cases a <;> first | (exfalso; omega) | (simp [patterns])

/-- **The seventeen patterns**: a graph with twelve vertices and seven edges, of maximum degree two and without rings of three or four, is a ring of five, six or seven with five paths, or five paths. -/
theorem seventeen (h12 : Fintype.card B = 12) (h7 : H.edgeFinset.card = 7) (h2 : ∀ b, H.degree b ≤ 2) (S : FlatFits.NoShortRing H) : ∃ q ∈ patterns, Pattern H q.1 q.2 := by
  obtain ⟨c1, c2⟩ := counts h2
  refine ⟨(rings H, paths H), partitions (by omega) (by omega) (fun n hn => ?_) fun n hn => ?_, h2, rfl, rfl⟩
  · obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.1 hn
    exact five_le S (Finset.mem_filter.1 hC).2
  · obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.1 hn
    exact size_pos C

/-- With a ring the number of components is six, without one it is five. -/
theorem components (h12 : Fintype.card B = 12) (h7 : H.edgeFinset.card = 7) (h2 : ∀ b, H.degree b ≤ 2) : Multiset.card (paths H) = 5 := by
  have := (counts h2).2; omega

end TwelveOff29
