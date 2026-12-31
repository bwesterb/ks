import SixPaths.Path

/-! # Section 1: what needs space (`NoSquare`), and proper labellings with `n` labels -/

namespace SixPaths

variable {V : Type*} {G : SimpleGraph V} {T : Set (Finset V)} {A B : Set V} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V}

/-! ### Two bases, without rings of four -/

/-- A third point in a set with three points. -/
theorem exists_third {t : Finset V} (h : 3 ≤ t.card) (u w : V) : ∃ z ∈ t, z ≠ u ∧ z ≠ w := by
  classical
  by_contra! hn
  have : t ⊆ {u, w} := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases c : z = u
    · exact Or.inl c
    · exact Or.inr (hn z hz c)
  have := (Finset.card_le_card this).trans Finset.card_le_two
  omega

/-- Two cliques with two common points, one of them with a third point `z`: every point of the other one is in it. -/
theorem NoSquare.sub (hG : NoSquare G) {t t' : Finset V} (h : G.IsClique t) (h' : G.IsClique t') (h3 : 3 ≤ t'.card) {u w : V} (hne : u ≠ w)
    (h1 : u ∈ t) (h2 : w ∈ t) (h1' : u ∈ t') (h2' : w ∈ t') : t ⊆ t' := by
  intro z hz
  by_contra c
  obtain ⟨y, hy, y1, y2⟩ := exists_third h3 u w
  have zu : z ≠ u := by rintro rfl; exact c h1'
  have zw : z ≠ w := by rintro rfl; exact c h2'
  exact hG z u y w (by rintro rfl; exact c hy) hne (h hz h1 zu) (h' h1' hy y1.symm) (h' hy h2' y2) (h h2 hz zw.symm)

/-- **Two different bases have at most one common point.** -/
theorem NoSquare.common (hG : NoSquare G) {t t' : Finset V} (h : G.IsNClique 3 t) (h' : G.IsNClique 3 t') {u w : V} (hne : u ≠ w)
    (h1 : u ∈ t) (h2 : w ∈ t) (h1' : u ∈ t') (h2' : w ∈ t') : t = t' :=
  Finset.eq_of_subset_of_card_le (hG.sub h.isClique h'.isClique h'.card_eq.ge hne h1 h2 h1' h2') (by rw [h.card_eq, h'.card_eq])

/-- **Between two disjoint bases there is at most one right angle.** -/
theorem NoSquare.one_contact (hG : NoSquare G) {t t' : Finset V} (h : G.IsClique t) (h' : G.IsClique t') (h3 : 3 ≤ t.card) (h3' : 3 ≤ t'.card)
    (hd : Disjoint t t') {u u' w w' : V} (hu : u ∈ t) (hu' : u' ∈ t) (hw : w ∈ t') (hw' : w' ∈ t') (o : G.Adj u w) (o' : G.Adj u' w') :
    u = u' ∧ w = w' := by
  have ne : ∀ {p q}, p ∈ t → q ∈ t' → p ≠ q := fun hp hq e => Finset.disjoint_left.1 hd hp (e ▸ hq)
  by_cases c : u = u' <;> by_cases c' : w = w'
  · exact ⟨c, c'⟩
  · subst c
    obtain ⟨z, hz, z1, z2⟩ := exists_third h3' w w'
    exact (hG u w z w' (ne hu hz) c' o (h' hw hz z1.symm) (h' hz hw' z2) o'.symm).elim
  · subst c'
    obtain ⟨z, hz, z1, z2⟩ := exists_third h3 u u'
    exact (hG w u z u' (ne hz hw).symm c o.symm (h hu hz z1.symm) (h hz hu' z2) o').elim
  · exact (hG u w w' u' (ne hu hw') (ne hu' hw).symm o (h' hw hw' c') o'.symm (h hu' hu (Ne.symm c))).elim

/-- **Next bases of a path are disjoint.** -/
theorem IsPath.disjoint (h : IsPath G T A B k a b F) (hG : NoSquare G) (hT : Cliques G T) (h3 : ∀ t ∈ T, 3 ≤ t.card) (hA : Independent G A)
    (hB : Independent G B) {i : ℕ} (hi : i < k) : Disjoint (F i) (F (i + 1)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have a1 : a i ∉ F (i + 1) := fun e => by have := h.uniqA hT hA hi (by omega) e; omega
  have b1 : b i ∉ F i := fun e => by have := h.uniqB hT hB hi (by omega) e; omega
  obtain ⟨y, hy, y1, y2⟩ := exists_third (h3 _ (h.base (i + 1) (by omega))) z (b i)
  have c1 := hT _ (h.base i (by omega))
  have c2 := hT _ (h.base (i + 1) (by omega))
  exact hG (a i) (b i) y z (by rintro e; exact a1 (e ▸ hy)) (by rintro rfl; exact b1 hz) (h.contact i hi) (c2 (h.inB i hi).2 hy y2.symm)
    (c2 hy hz' y1) (c1 hz (h.inA i hi).2 (by rintro rfl; exact a1 hz'))

/-- There is only one right angle between next bases of a path: the contact. -/
theorem IsPath.contact_unique (h : IsPath G T A B k a b F) (hG : NoSquare G) (hT : Cliques G T) (h3 : ∀ t ∈ T, 3 ≤ t.card)
    (hA : Independent G A) (hB : Independent G B) {i : ℕ} (hi : i < k) {u w : V} (hu : u ∈ F i) (hw : w ∈ F (i + 1)) (o : G.Adj u w) :
    u = a i ∧ w = b i :=
  hG.one_contact (hT _ (h.base i (by omega))) (hT _ (h.base _ (by omega))) (h3 _ (h.base i (by omega))) (h3 _ (h.base _ (by omega)))
    (h.disjoint hG hT h3 hA hB hi) hu (h.inA i hi).2 hw (h.inB i hi).2 o (h.contact i hi)

/-! ### Labels -/

section labels
variable {n : ℕ} (l : G.Coloring (Fin n))

theorem cls_independent (i : Fin n) : Independent G (cls l i) := fun u hu w hw o => l.valid o (by rw [show l u = i from hu, show l w = i from hw])

theorem cls_disjoint {i j : Fin n} (h : i ≠ j) : Disjoint (cls l i) (cls l j) :=
  Set.disjoint_left.2 fun u (hu : l u = i) (hw : l u = j) => h (hu.symm.trans hw)

variable {l}

/-- Two classes of `n` meet every clique with at least `n - 1` points. -/
theorem two_classes {t : Finset V} (ht : G.IsClique t) (hc : n ≤ t.card + 1) {i j : Fin n} (h : i ≠ j) : ∃ u ∈ t, u ∈ cls l i ∨ u ∈ cls l j := by
  classical
  by_contra! hn
  have h1 : (t.image l).card = t.card := Finset.card_image_of_injOn fun u hu w hw e => by
    by_contra q; exact l.valid (ht hu hw q) e
  have h2 : t.image l ⊆ (Finset.univ.erase i).erase j := fun q hq => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_erase.2 ⟨(hn u hu).2, Finset.mem_erase.2 ⟨(hn u hu).1, Finset.mem_univ _⟩⟩
  have h3 := Finset.card_le_card h2
  rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at h3
  have := i.2; have := j.2
  have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
  omega

/-- **A path for each pair of labels**, for a proper labelling with `n` labels and bases with at least `n - 1` points. -/
theorem exists_path_labels (hu : Uncolourable G T) (hT : Cliques G T) (hc : ∀ t ∈ T, n ≤ t.card + 1) {i j : Fin n} (h : i ≠ j) :
    ∃ k a b F, IsPath G T (cls l i) (cls l j) k a b F :=
  exists_path (cls_independent l i) (cls_independent l j) (fun t ht => two_classes (hT t ht) (hc t ht) h) fun c _ ic => hu c ic

/-- Every edge of the path is an edge of the graph, with the two labels of the path. -/
theorem IsPath.edge_labels {i j : Fin n} (h : IsPath G T (cls l i) (cls l j) k a b F) (hT : Cliques G T) (hij : i ≠ j) {e : Sym2 V}
    (he : e ∈ pathEdges k a b) : e ∈ G.edgeSet ∧ e.map l = s(i, j) := by
  rcases he with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact ⟨h.contact m hm, by rw [Sym2.map_mk, show l (a m) = i from (h.inA m hm).1, show l (b m) = j from (h.inB m hm).1]⟩
  · have h1 : l (b m) = j := (h.inB m (by omega)).1
    have h2 : l (a (m + 1)) = i := (h.inA _ hm).1
    exact ⟨hT _ (h.base (m + 1) (by omega)) (h.inB m (by omega)).2 (h.inA _ hm).2 fun e => hij (by rw [← h1, ← h2, e]),
      by rw [Sym2.map_mk, h1, h2, Sym2.eq_swap]⟩

/-- **Paths for different pairs of labels have no common edge.** -/
theorem edges_disjoint {i j i' j' : Fin n} (hT : Cliques G T) (hij : i ≠ j) (hij' : i' ≠ j') (hne : s(i, j) ≠ s(i', j')) {k' : ℕ} {a' b' : ℕ → V}
    {F' : ℕ → Finset V} (h : IsPath G T (cls l i) (cls l j) k a b F) (h' : IsPath G T (cls l i') (cls l j') k' a' b' F') :
    Disjoint (pathEdges k a b) (pathEdges k' a' b') :=
  Set.disjoint_left.2 fun _ h1 h2 => hne ((h.edge_labels hT hij h1).2.symm.trans (h'.edge_labels hT hij' h2).2)

/-- **The contacts of paths for different pairs of labels are different even as pairs of bases** (this needs space). -/
theorem jumps_disjoint {i j i' j' : Fin n} (hG : NoSquare G) (hT : Cliques G T) (h3 : ∀ t ∈ T, 3 ≤ t.card) (hne : s(i, j) ≠ s(i', j')) {k' : ℕ}
    {a' b' : ℕ → V} {F' : ℕ → Finset V} (h : IsPath G T (cls l i) (cls l j) k a b F) (h' : IsPath G T (cls l i') (cls l j') k' a' b' F') :
    Disjoint (pathJumps k F) (pathJumps k' F') := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨m, hm, rfl⟩ ⟨m', hm', e⟩
  have u := fun {p q} => h.contact_unique hG hT h3 (cls_independent l i) (cls_independent l j) hm (u := p) (w := q)
  have l1 : l (a m) = i := (h.inA m hm).1
  have l2 : l (b m) = j := (h.inB m hm).1
  have l1' : l (a' m') = i' := (h'.inA m' hm').1
  have l2' : l (b' m') = j' := (h'.inB m' hm').1
  rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨q1, q2⟩ := u (e1 ▸ (h'.inA m' hm').2) (e2 ▸ (h'.inB m' hm').2) (h'.contact m' hm')
    exact hne (by rw [← l1, ← l2, ← l1', ← l2', q1, q2])
  · obtain ⟨q1, q2⟩ := u (e1 ▸ (h'.inB m' hm').2) (e2 ▸ (h'.inA m' hm').2) (h'.contact m' hm').symm
    exact hne (by rw [← l1, ← l2, ← l1', ← l2', q1, q2, Sym2.eq_swap])

/-- **If just one base `t` misses the label `i`, each of its points makes a right angle with a point of label `i` in a disjoint base.** -/
theorem slot_contacts (hG : NoSquare G) (hu : Uncolourable G T) (hT : Cliques G T) (hc : ∀ t ∈ T, n ≤ t.card + 1) (h3 : ∀ t ∈ T, 3 ≤ t.card)
    {i : Fin n} {t : Finset V} (ht : ∀ u ∈ t, l u ≠ i) (one : ∀ t' ∈ T, (∀ u ∈ t', l u ≠ i) → t' = t) {u : V} (hut : u ∈ t) :
    ∃ w, l w = i ∧ G.Adj u w ∧ ∃ t' ∈ T, w ∈ t' ∧ Disjoint t t' := by
  obtain ⟨k, a, b, F, h⟩ := exists_path_labels (l := l) hu hT hc (ht u hut)
  have p := h.pos
  have e : F 0 = t := one _ (h.base 0 (by omega)) h.first
  have hd := h.disjoint hG hT h3 (cls_independent l _) (cls_independent l _) p
  have q : a 0 = u := by
    by_contra q
    exact l.valid (hT _ (h.base 0 (by omega)) (h.inA 0 p).2 (e ▸ hut) q) (h.inA 0 p).1
  exact ⟨b 0, (h.inB 0 p).1, q ▸ h.contact 0 p, F 1, h.base 1 p, (h.inB 0 p).2, e ▸ hd⟩

/-! ### The lengths -/

/-- The two halves of a path are `k` different members of each class. -/
theorem IsPath.length_le [Fintype V] {i j : Fin n} (h : IsPath G T (cls l i) (cls l j) k a b F) :
    k ≤ (Finset.univ.filter fun u => l u = i).card ∧ k ≤ (Finset.univ.filter fun u => l u = j).card := by
  constructor
  · have := Finset.card_le_card_of_injOn (s := Finset.range k) (t := Finset.univ.filter fun u => l u = i) a
      (fun m hm => by simpa [cls] using (h.inA m (by simpa using hm)).1) fun m hm m' hm' e => h.a_inj m (by simpa using hm) m' (by simpa using hm') e
    simpa using this
  · have := Finset.card_le_card_of_injOn (s := Finset.range k) (t := Finset.univ.filter fun u => l u = j) b
      (fun m hm => by simpa [cls] using (h.inB m (by simpa using hm)).1) fun m hm m' hm' e => h.b_inj m (by simpa using hm) m' (by simpa using hm') e
    simpa using this

theorem sum_pairs (f : Fin n → ℕ) : ∑ p : Fin n × Fin n with p.1 < p.2, (f p.1 + f p.2) = (n - 1) * ∑ i, f i := by
  have h1 : ∑ p : Fin n × Fin n with p.1 < p.2, f p.2 = ∑ p : Fin n × Fin n with p.2 < p.1, f p.1 :=
    Finset.sum_equiv (Equiv.prodComm _ _) (by simp) (by simp)
  rw [Finset.sum_add_distrib, h1, ← Finset.sum_union (by
    rw [Finset.disjoint_filter]; intro p _ h h'; exact absurd h (not_lt.2 h'.le))]
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) =
      Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 := by
    ext p; simp [lt_or_lt_iff_ne]
  rw [h2, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  dsimp only
  rw [Finset.sum_const, Finset.filter_ne, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-- **The total length** of paths for all pairs of labels: twice the number of contacts is at most `n - 1` times the number of points. -/
theorem sum_length_le [Fintype V] {k : Fin n → Fin n → ℕ} (h : ∀ i j, i < j → ∃ a b F, IsPath G T (cls l i) (cls l j) (k i j) a b F) :
    2 * ∑ p : Fin n × Fin n with p.1 < p.2, k p.1 p.2 ≤ (n - 1) * Fintype.card V := by
  have e : ∑ i : Fin n, (Finset.univ.filter fun u => l u = i).card = Fintype.card V := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := l) (t := Finset.univ) (by simp)]
  rw [← e, ← sum_pairs, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨a, b, F, h⟩ := h p.1 p.2 (by simpa using hp)
  have := h.length_le
  omega

end labels

end SixPaths
