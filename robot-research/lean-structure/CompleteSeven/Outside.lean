import CompleteSeven.Fixed

/-!
# 056bp37, section 2: bases that use outside rays

READ THIS.  Nothing is assumed.  `card_newBases`: number of bases with an outside ray = anchors + mixed edges + outside triangles.  `degree_bound`: a vertex of least degree `d` in a graph without a four-cycle
on `n` vertices has `d (d - 1) ≤ n - 1`.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree ThirtyContacts Finset

namespace CompleteSeven

/-! ### Any graph without a four-cycle -/

section
variable {V : Type} {G : SimpleGraph V} {old : Fin 21 → V}

open Classical in
/-- **The least degree**: the sets of further neighbours of the neighbours of `v` are disjoint. -/
theorem degree_bound [Fintype V] (sq : NoSquare G) (v : V) {d : ℕ} (hv : (univ.filter fun u => G.Adj v u).card = d) (least : ∀ u, d ≤ (univ.filter fun w => G.Adj u w).card) :
    d * (d - 1) ≤ Fintype.card V - 1 := by
  have dis : ∀ u ∈ univ.filter (fun u => G.Adj v u), ∀ u' ∈ univ.filter (fun u => G.Adj v u), u ≠ u' → Disjoint ((univ.filter fun w => G.Adj u w).erase v) ((univ.filter fun w => G.Adj u' w).erase v) := by
    intro u hu u' hu' ne
    rw [disjoint_left]
    intro w hw hw'
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hu hu' hw hw'
    exact hw.1 (sq u u' w v ne hw.2 hw'.2 hu.symm hu'.symm)
  have a := card_biUnion dis
  have b : ∀ u ∈ univ.filter (fun u => G.Adj v u), d - 1 ≤ ((univ.filter fun w => G.Adj u w).erase v).card := fun u hu => by
    rw [card_erase_of_mem (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.symm⟩)]; exact Nat.sub_le_sub_right (by convert least u) 1
  have c := card_nsmul_le_sum _ _ _ b
  rw [hv, smul_eq_mul, ← a] at c
  refine c.trans ?_
  rw [← card_univ, ← card_erase_of_mem (mem_univ v)]
  refine card_le_card fun w hw => ?_
  obtain ⟨u, -, hw⟩ := mem_biUnion.1 hw
  exact mem_erase.2 ⟨(mem_erase.1 hw).1, mem_univ _⟩

/-- So the generator may stop at degree three, for at most ten vertices. -/
theorem degree_three {n d : ℕ} (hn : n ≤ 10) (h : d * (d - 1) ≤ n - 1) : d ≤ 3 := by
  by_contra k
  have h1 : 4 ≤ d := by omega
  have h2 : 4 * 3 ≤ d * (d - 1) := Nat.mul_le_mul h1 (by omega)
  omega

theorem Mixed.symm {u v : V} (h : Mixed G old u v) : Mixed G old v u := ⟨h.2.1, h.1, h.2.2.1.symm, by obtain ⟨i, a, b⟩ := h.2.2.2; exact ⟨i, b, a⟩⟩

theorem mem_sup' {v : V} {i : Fin 21} : i ∈ sup G old v ↔ G.Adj v (old i) := by simp [sup]

/-- **An anchor touches no mixed edge**, if it has only its two old supporters. -/
theorem anchor_mixed (sq : NoSquare G) {v : V} (a : Anchor G old v) (two : (sup G old v).card = 2) (u : V) : ¬Mixed G old v u := by
  rintro ⟨-, ou, vu, k, k1, k2⟩
  obtain ⟨-, i, j, hi, hj, ij⟩ := a
  have ne : i ≠ j := fun e => ij.ne (by rw [e])
  have : ({i, j} : Finset (Fin 21)) = sup G old v := eq_of_subset_of_card_le (by simp [insert_subset_iff, hi, hj]) (by rw [two, card_pair ne])
  rw [← this] at k1
  rw [mem_sup'] at hi hj k2
  rcases mem_insert.1 k1 with rfl | k1
  · exact ou j (sq v (old k) u (old j) hi.ne vu k2.symm hj ij)
  · rw [mem_singleton] at k1; subst k1
    exact ou i (sq v (old k) u (old i) hj.ne vu k2.symm hi ij.symm)

/-- **A mixed edge is in no outside triangle.** -/
theorem mixed_triangle (sq : NoSquare G) {u v : V} (m : Mixed G old u v) {w : V} (ow : Outside old w) (uw : G.Adj u w) : ¬G.Adj v w := fun vw => by
  obtain ⟨-, -, uv, i, i1, i2⟩ := m
  exact ow i (sq u v w (old i) uv.ne uw vw (mem_sup'.1 i1) (mem_sup'.1 i2))

open Classical in
/-- **Different mixed edges at a vertex need different old supporters.** -/
theorem mixed_le [Fintype V] (sq : NoSquare G) (v : V) : mixedDeg G old v ≤ (sup G old v).card := by
  unfold mixedDeg
  have ch : ∀ u, ∃ i, Mixed G old v u → i ∈ sup G old v ∧ i ∈ sup G old u := fun u => by
    by_cases m : Mixed G old v u
    · obtain ⟨i, hi⟩ := m.2.2.2; exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun k => absurd k m⟩
  choose f hf using ch
  refine card_le_card_of_injOn f (fun u hu => (hf u (mem_filter.1 hu).2).1) fun u hu w hw e => ?_
  have mu := (mem_filter.1 (mem_coe.1 hu)).2; have mw := (mem_filter.1 (mem_coe.1 hw)).2
  obtain ⟨a, b⟩ := hf u mu
  obtain ⟨-, b'⟩ := hf w mw
  have e : f u = f w := e
  rw [← e] at b'
  rw [mem_sup'] at a b b'
  exact sq v (old (f u)) u w a.ne mu.2.2.1 b.symm mw.2.2.1 b'.symm

open Classical in
/-- **The bases that use outside rays** are the anchors, the mixed edges and the outside triangles. -/
theorem card_newBases [Fintype V] (sq : NoSquare G) (two : ∀ v, Anchor G old v → (sup G old v).card = 2) :
    (newBases G old).card = (anchors G old).card + (mixedEdges G old).card + (triangles G old).card := by
  let f : Finset V → Finset V := fun B => B.filter (Outside old)
  have oldOf : ∀ {v}, ¬Outside old v → ∃ i, v = old i := fun k => by unfold Outside at k; push Not at k; exact k
  -- the three kinds
  have kinds : ∀ B ∈ newBases G old, (∃ v i j, B = {v, old i, old j} ∧ Outside old v ∧ G.Adj v (old i) ∧ G.Adj v (old j) ∧ G.Adj (old i) (old j)) ∨
      (∃ u v i, B = {u, v, old i} ∧ Outside old u ∧ Outside old v ∧ G.Adj u v ∧ G.Adj u (old i) ∧ G.Adj v (old i)) ∨ (G.IsNClique 3 B ∧ ∀ v ∈ B, Outside old v) := by
    intro B hB
    obtain ⟨cl, z, hz, oz⟩ := (mem_filter.1 hB).2
    obtain ⟨p, q, T⟩ := three_of cl hz
    have eB : B = {z, p, q} := by ext w; rw [T.mem]; simp
    by_cases op : Outside old p <;> by_cases oq : Outside old q
    · exact Or.inr (Or.inr ⟨cl, fun w hw => by rcases (T.mem w).1 hw with rfl | rfl | rfl <;> assumption⟩)
    · obtain ⟨i, rfl⟩ := oldOf oq; exact Or.inr (Or.inl ⟨z, p, i, eB, oz, op, T.pq, T.pr, T.qr⟩)
    · obtain ⟨i, rfl⟩ := oldOf op
      exact Or.inr (Or.inl ⟨z, q, i, by rw [eB]; ext w; simp only [mem_insert, mem_singleton]; tauto, oz, oq, T.pr, T.pq, T.qr.symm⟩)
    · obtain ⟨i, rfl⟩ := oldOf op; obtain ⟨j, rfl⟩ := oldOf oq
      exact Or.inl ⟨z, i, j, eB, oz, T.pq, T.pr, T.qr⟩
  have no : ∀ i, ¬Outside old (old i) := fun i k => k i rfl
  have f1 : ∀ {v i j}, Outside old v → f {v, old i, old j} = {v} := fun {v i j} o => by
    ext w; simp only [f, mem_filter, mem_insert, mem_singleton]
    refine ⟨fun ⟨a, b⟩ => ?_, fun a => ⟨Or.inl a, a ▸ o⟩⟩
    rcases a with a | rfl | rfl
    exacts [a, absurd b (no i), absurd b (no j)]
  have f2 : ∀ {u v i}, Outside old u → Outside old v → f {u, v, old i} = {u, v} := fun {u v i} o o' => by
    ext w; simp only [f, mem_filter, mem_insert, mem_singleton]
    refine ⟨fun ⟨a, b⟩ => ?_, fun a => ?_⟩
    · rcases a with a | a | rfl
      exacts [Or.inl a, Or.inr a, absurd b (no i)]
    · rcases a with rfl | rfl
      exacts [⟨Or.inl rfl, o⟩, ⟨Or.inr (Or.inl rfl), o'⟩]
  have f3 : ∀ {B : Finset V}, (∀ v ∈ B, Outside old v) → f B = B := fun k => filter_true_of_mem k
  have card1 : ∀ {v}, ({v} : Finset V).card = 1 := card_singleton _
  have inj : Set.InjOn f (newBases G old) := by
    intro B hB B' hB' e
    have e : f B = f B' := e
    rcases kinds B hB with ⟨v, i, j, rfl, o, h1, h2, h3⟩ | ⟨u, v, i, rfl, o, o', h1, h2, h3⟩ | ⟨cl, k⟩ <;>
      rcases kinds B' hB' with ⟨v', i', j', rfl, p, k1, k2, k3⟩ | ⟨u', v', i', rfl, p, p', k1, k2, k3⟩ | ⟨cl', k'⟩
    · rw [f1 o, f1 p, singleton_inj] at e; subst e
      have s : ∀ {i j : Fin 21}, G.Adj v (old i) → G.Adj v (old j) → G.Adj (old i) (old j) → sup G old v = {i, j} := fun {i j} a b c =>
        (eq_of_subset_of_card_le (by simp [insert_subset_iff, mem_sup', a, b]) (by rw [two v ⟨o, i, j, mem_sup'.2 a, mem_sup'.2 b, c⟩, card_pair fun e => c.ne (by rw [e])])).symm
      have := congrArg (image old) ((s h1 h2 h3).symm.trans (s k1 k2 k3))
      rw [image_insert, image_singleton, image_insert, image_singleton] at this; rw [this]
    · rw [f1 o, f2 p p'] at e; have := congrArg card e; rw [card_singleton, card_pair k1.ne] at this; omega
    · rw [f1 o, f3 k'] at e; rw [← e] at cl'; have := cl'.card_eq; rw [card_singleton] at this; omega
    · rw [f1 p, f2 o o'] at e; have := congrArg card e; rw [card_singleton, card_pair h1.ne] at this; omega
    · rw [f2 o o', f2 p p'] at e
      have a : G.Adj u (old i') ∧ G.Adj v (old i') := by
        have hu : u ∈ ({u', v'} : Finset V) := e ▸ mem_insert_self _ _
        have hv : v ∈ ({u', v'} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hu hv
        exact ⟨by rcases hu with rfl | rfl <;> assumption, by rcases hv with rfl | rfl <;> assumption⟩
      have q := sq u v (old i) (old i') h1.ne h2 h3 a.1 a.2
      have r := congrArg (insert (old i)) e
      rw [q] at r ⊢
      calc ({u, v, old i'} : Finset V) = insert (old i') {u, v} := by ext w; simp only [mem_insert, mem_singleton]; tauto
        _ = insert (old i') {u', v'} := r
        _ = _ := by ext w; simp only [mem_insert, mem_singleton]; tauto
    · rw [f2 o o', f3 k'] at e; rw [← e] at cl'; have := cl'.card_eq; rw [card_pair h1.ne] at this; omega
    · rw [f1 p, f3 k] at e; rw [e] at cl; have := cl.card_eq; rw [card_singleton] at this; omega
    · rw [f2 p p', f3 k] at e; rw [e] at cl; have := cl.card_eq; rw [card_pair k1.ne] at this; omega
    · rw [f3 k, f3 k'] at e; exact e
  have im : (newBases G old).image f = (anchors G old).image (fun v => {v}) ∪ mixedEdges G old ∪ triangles G old := by
    ext D
    simp only [mem_union, mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      rcases kinds B hB with ⟨v, i, j, rfl, o, h1, h2, h3⟩ | ⟨u, v, i, rfl, o, o', h1, h2, h3⟩ | ⟨cl, k⟩
      · exact Or.inl (Or.inl ⟨v, mem_filter.2 ⟨mem_univ _, o, i, j, mem_sup'.2 h1, mem_sup'.2 h2, h3⟩, (f1 o).symm⟩)
      · exact Or.inl (Or.inr (mem_filter.2 ⟨mem_univ _, u, v, f2 o o', o, o', h1, i, mem_sup'.2 h2, mem_sup'.2 h3⟩))
      · exact Or.inr (mem_filter.2 ⟨mem_univ _, by rw [f3 k]; exact ⟨cl, k⟩⟩)
    · rintro ((⟨v, hv, rfl⟩ | hD) | hD)
      · obtain ⟨o, i, j, hi, hj, ij⟩ := (mem_filter.1 hv).2
        rw [mem_sup'] at hi hj
        exact ⟨{v, old i, old j}, mem_filter.2 ⟨mem_univ _, SimpleGraph.is3Clique_iff.2 ⟨_, _, _, hi, hj, ij, rfl⟩, v, by simp, o⟩, f1 o⟩
      · obtain ⟨u, v, rfl, o, o', uv, i, h1, h2⟩ := (mem_filter.1 hD).2
        rw [mem_sup'] at h1 h2
        exact ⟨{u, v, old i}, mem_filter.2 ⟨mem_univ _, SimpleGraph.is3Clique_iff.2 ⟨_, _, _, uv, h1, h2, rfl⟩, u, by simp, o⟩, f2 o o'⟩
      · obtain ⟨cl, k⟩ := (mem_filter.1 hD).2
        have : D.Nonempty := card_pos.1 (by rw [cl.card_eq]; norm_num)
        obtain ⟨v, hv⟩ := this
        exact ⟨D, mem_filter.2 ⟨mem_univ _, cl, v, hv, k v hv⟩, f3 k⟩
  have m2 : ∀ D ∈ mixedEdges G old, D.card = 2 := fun D hD => by
    obtain ⟨u, v, rfl, m⟩ := (mem_filter.1 hD).2; exact card_pair m.2.2.1.ne
  have d1 : Disjoint ((anchors G old).image fun v => ({v} : Finset V)) (mixedEdges G old) := disjoint_left.2 fun D h1 h2 => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 h1; have := m2 _ h2; rw [card_singleton] at this; omega
  have d2 : Disjoint ((anchors G old).image (fun v => ({v} : Finset V)) ∪ mixedEdges G old) (triangles G old) := disjoint_left.2 fun D h1 h2 => by
    have c := (mem_filter.1 h2).2.1.card_eq
    rcases mem_union.1 h1 with h1 | h1
    · obtain ⟨v, -, rfl⟩ := mem_image.1 h1; rw [card_singleton] at c; omega
    · have := m2 _ h1; omega
  rw [← card_image_of_injOn inj, im, card_union_of_disjoint d2, card_union_of_disjoint d1, card_image_of_injective _ singleton_injective]

end

end CompleteSeven
