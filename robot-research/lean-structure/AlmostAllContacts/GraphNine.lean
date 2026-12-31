import AlmostAllContacts.Graph

/-!
# The counting arguments for nine vertices
-/

namespace AlmostAllContacts
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- What the search for nine bases excludes. -/
structure Ex9 (G : SimpleGraph V) : Prop extends Ex8' G where
  d : ¬Has G 9 fourOfNine
  e : ¬Has G 9 path3Three
  f : ¬Has G 9 path4Two
  g : ¬Has G 9 triangleTwo

/-- `Ed` in the other direction. -/
lemma Ed.symm {S : Finset V} {u v : V} (h : Ed G S u v) : Ed G S v u := ⟨h.2.1, h.1, h.2.2.symm⟩

lemma Ed.mono {S T : Finset V} (hST : S ⊆ T) {u v : V} (h : Ed G S u v) : Ed G T u v := ⟨hST h.1, hST h.2.1, h.2.2⟩

/-- Some edge exists as soon as `m` is larger than the number of listed edges. -/
lemma exists_edge {S : Finset V} (l : List (V × V)) (h : l.length < m G S) :
    ∃ u v, Ed G S u v ∧ ∀ p ∈ l, s(p.1, p.2) ≠ s(u, v) := by
  classical
  by_contra hn
  push Not at hn
  have : (S.sym2.filter fun z => z ∈ G.edgeSet) ⊆ (l.map fun p => s(p.1, p.2)).toFinset := by
    intro z
    induction z using Sym2.ind with
    | _ u v =>
      intro hz
      simp at hz
      obtain ⟨p, hp, e⟩ := hn u v ⟨hz.1.1, hz.1.2, hz.2⟩
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, e⟩)
  have h1 := (card_le_card this).trans (List.toFinset_card_le _)
  rw [List.length_map] at h1
  unfold m at h; omega

/-- Three edges without common ends on eight vertices that miss at least three edges. -/
lemma three_edges {S : Finset V} (h3 : 3 ≤ m G S) (hd : ∀ a b c, a ≠ c → Ed G S a b → Ed G S c b → False) :
    ∃ a a' b b' c c', Ed G S a a' ∧ Ed G S b b' ∧ Ed G S c c' ∧ [a, a', b, b', c, c'].Nodup := by
  obtain ⟨a, a', ha, -⟩ := exists_edge (G := G) (S := S) [] (by simp; omega)
  obtain ⟨b, b', hb, h1⟩ := exists_edge (G := G) (S := S) [(a, a')] (by simp; omega)
  obtain ⟨c, c', hc, h2⟩ := exists_edge (G := G) (S := S) [(a, a'), (b, b')] (by simp; omega)
  refine ⟨a, a', b, b', c, c', ha, hb, hc, ?_⟩
  have key : ∀ {x x' y y' : V}, Ed G S x x' → Ed G S y y' → s(x, x') ≠ s(y, y') → x ≠ y ∧ x ≠ y' ∧ x' ≠ y ∧ x' ≠ y' := by
    intro x x' y y' hx hy hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      exact hd x' x y' (fun h => hne (by rw [h])) hx.symm hy.symm
    · rintro rfl
      exact hd x' x y (fun h => hne (by rw [h, Sym2.eq_swap])) hx.symm hy
    · rintro rfl
      exact hd x x' y' (fun h => hne (by rw [h, Sym2.eq_swap])) hx hy.symm
    · rintro rfl
      exact hd x x' y (fun h => hne (by rw [h])) hx hy
  have k1 := key ha hb (h1 (a, a') (by simp))
  have k2 := key ha hc (h2 (a, a') (by simp))
  have k3 := key hb hc (h2 (b, b') (by simp))
  have n1 := ha.2.2.ne
  have n2 := hb.2.2.ne
  have n3 := hc.2.2.ne
  simp; grind

/-- An edge and three more edges without common ends. -/
lemma nine_matching (h : Ex9 G) (hV : Fintype.card V = 9) (hm : m G univ ≤ 4)
    (hd : ∀ a b c : V, a ≠ c → G.Adj a b → G.Adj c b → False) : False := by
  have hu : (univ : Finset V).card = 9 := by rw [card_univ, hV]
  have ge : ∀ v : V, 3 ≤ m G (univ.erase v) := fun v => eight_ge h.toEx8 (by rw [card_erase_of_mem (mem_univ v), hu])
  obtain ⟨v0, -⟩ : (univ : Finset V).Nonempty := by rw [← card_pos, hu]; norm_num
  obtain ⟨u, v, huv, -⟩ := exists_edge (G := G) (S := univ.erase v0) [] (by have := ge v0; simp; omega)
  obtain ⟨a, a', b, b', c, c', ha, hb, hc, hn⟩ := three_edges (ge v) fun a b c hac h1 h2 => hd a b c hac h1.2.2 h2.2.2
  have ne : ∀ {x y : V}, Ed G (univ.erase v) x y → x ≠ v ∧ y ≠ v ∧ x ≠ u ∧ y ≠ u := by
    intro x y hxy
    have h1 := ne_of_mem_erase hxy.1
    have h2 := ne_of_mem_erase hxy.2.1
    refine ⟨h1, h2, ?_, ?_⟩
    · rintro rfl; exact hd y x v h2 hxy.2.2.symm huv.2.2.symm
    · rintro rfl; exact hd x y v h1 hxy.2.2 huv.2.2.symm
  have na := ne ha
  have nb := ne hb
  have nc := ne hc
  have nuv := huv.2.2.ne
  have sub := erase_subset v (univ : Finset V)
  have huv' : Ed G univ u v := ⟨mem_univ _, mem_univ _, huv.2.2⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true] at hn
  have h2 := (le_m (G := G) (S := univ) [(u, v), (a, a'), (b, b'), (c, c')]
    (by simp [huv', ha.mono sub, hb.mono sub, hc.mono sub]) (by simp; grind)).2 (by simpa using hm)
  refine h.d (has_of hu [u, v, a, a', b, b', c, c'] (by simp; grind) (by simp) _ ?_ ?_)
  · simp [fourOfNine, huv.2.2, ha.2.2, hb.2.2, hc.2.2]
  · intro p q hpq
    have := h2 p q hpq
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at this
    rcases this with e | e | e | e
    · exact ⟨(0, 1), by simp [fourOfNine], u, v, by simp, by simp, e⟩
    · exact ⟨(2, 3), by simp [fourOfNine], a, a', by simp, by simp, e⟩
    · exact ⟨(4, 5), by simp [fourOfNine], b, b', by simp, by simp, e⟩
    · exact ⟨(6, 7), by simp [fourOfNine], c, c', by simp, by simp, e⟩

set_option maxHeartbeats 2000000 in
/-- **Nine bases miss at least six contacts.** -/
theorem nine_ge (h : Ex9 G) (hV : Fintype.card V = 9) : 6 ≤ m G univ := by
  by_contra hlt
  have hu : (univ : Finset V).card = 9 := by rw [card_univ, hV]
  have hc : ∀ v : V, (univ.erase v).card = 8 := fun v => by rw [card_erase_of_mem (mem_univ v), hu]
  have ge : ∀ v : V, 3 ≤ m G (univ.erase v) := fun v => eight_ge h.toEx8 (hc v)
  by_cases hd : ∃ v a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b
  · obtain ⟨v, x, y, hxy, hx, hy⟩ := hd
    have h1 := m_erase (G := G) (mem_univ v) [x, y] (by simp [hx, hy]) (by simpa using hxy)
    simp only [List.length_cons, List.length_nil] at h1
    have h3 := ge v
    have hmat : ∀ a b c, a ≠ c → Ed G (univ.erase v) a b → Ed G (univ.erase v) c b → False := fun a b c hac h1' h2' =>
      eight_matching h.toEx8' (hc v) (by omega) hac h1' h2'
    obtain ⟨a, a', b, b', c, c', ha, hb, hc', hn⟩ := three_edges h3 hmat
    have sub := erase_subset v (univ : Finset V)
    have ne : ∀ {p q : V}, Ed G (univ.erase v) p q → p ≠ v ∧ q ≠ v := fun e => ⟨ne_of_mem_erase e.1, ne_of_mem_erase e.2.1⟩
    -- no two edges in the rest have a common end, so `x` and `y` are not both ends of different edges
    have two : ∀ {p p' q q' r r' : V}, Ed G (univ.erase v) p p' → Ed G (univ.erase v) q q' → Ed G (univ.erase v) r r' →
        [p, p', q, q', r, r'].Nodup → G.Adj v p → G.Adj v q → False := by
      intro p p' q q' r r' hp hq hr hn' vp vq
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true] at hn'
      have np := ne hp
      have nq := ne hq
      have nr := ne hr
      have h5 := m_erase (G := G) (mem_univ p) [v, p'] (by simp [vp.symm, hp.2.2]) (by simp; exact fun e => np.2 e.symm)
      simp only [List.length_cons, List.length_nil] at h5
      refine eight_matching h.toEx8' (hc p) (by omega) (a := v) (b := q) (c := q') (fun e => nq.2 e.symm) ?_ ?_
      · exact ⟨by simp; exact fun e => np.1 e.symm, by simp; tauto, vq⟩
      · exact ⟨by simp; tauto, by simp; tauto, hq.2.2.symm⟩
    have hvx : Ed G univ v x := ⟨mem_univ _, mem_univ _, hx⟩
    have hvy : Ed G univ v y := ⟨mem_univ _, mem_univ _, hy⟩
    have ga := ne ha
    have gb := ne hb
    have gc := ne hc'
    have nx := hx.ne
    have ny := hy.ne
    have hn1 := hn
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true] at hn1
    have all : ∀ p q, Ed G univ p q → s(v, x) = s(p, q) ∨ s(v, y) = s(p, q) ∨ s(a, a') = s(p, q) ∨ s(b, b') = s(p, q) ∨
        s(c, c') = s(p, q) := by
      intro p q hpq
      have h2 := (le_m (G := G) (S := univ) [(v, x), (v, y), (a, a'), (b, b'), (c, c')]
        (by simp [hvx, hvy, ha.mono sub, hb.mono sub, hc'.mono sub]) (by simp; grind)).2 (by simp; omega)
      simpa using h2 p q hpq
    -- the three shapes
    have tri : ∀ {a a' b b' c c' : V}, [a, a', b, b', c, c'].Nodup → Ed G (univ.erase v) a a' → Ed G (univ.erase v) b b' →
        Ed G (univ.erase v) c c' → G.Adj v a → G.Adj v a' →
        (∀ p q, Ed G univ p q → s(v, a) = s(p, q) ∨ s(v, a') = s(p, q) ∨ s(a, a') = s(p, q) ∨ s(b, b') = s(p, q) ∨
          s(c, c') = s(p, q)) → False := by
      intro a a' b b' c c' hn ha hb hc va va' all
      have ga := ne ha
      have gb := ne hb
      have gc := ne hc
      refine h.g (has_of hu [a, v, a', b, b', c, c'] (by simp at hn ⊢; grind) (by simp) _ ?_ ?_)
      · simp [triangleTwo, va.symm, va', ha.2.2, hb.2.2, hc.2.2]
      · intro p q hpq
        rcases all p q hpq with e | e | e | e | e
        · exact ⟨(0, 1), by simp [triangleTwo], a, v, by simp, by simp, by rw [Sym2.eq_swap]; exact e⟩
        · exact ⟨(1, 2), by simp [triangleTwo], v, a', by simp, by simp, e⟩
        · exact ⟨(0, 2), by simp [triangleTwo], a, a', by simp, by simp, e⟩
        · exact ⟨(3, 4), by simp [triangleTwo], b, b', by simp, by simp, e⟩
        · exact ⟨(5, 6), by simp [triangleTwo], c, c', by simp, by simp, e⟩
    have pth : ∀ {a a' b b' c c' y : V}, [a, a', b, b', c, c'].Nodup → y ∉ [a, a', b, b', c, c'] → Ed G (univ.erase v) a a' →
        Ed G (univ.erase v) b b' → Ed G (univ.erase v) c c' → G.Adj v a → G.Adj v y →
        (∀ p q, Ed G univ p q → s(v, a) = s(p, q) ∨ s(v, y) = s(p, q) ∨ s(a, a') = s(p, q) ∨ s(b, b') = s(p, q) ∨
          s(c, c') = s(p, q)) → False := by
      intro a a' b b' c c' y hn hy' ha hb hc va vy all
      have ga := ne ha
      have gb := ne hb
      have gc := ne hc
      have ny := vy.ne
      refine h.f (has_of hu [y, v, a, a', b, b', c, c'] (by simp at hn hy' ⊢; grind) (by simp) _ ?_ ?_)
      · simp [path4Two, va, vy.symm, ha.2.2, hb.2.2, hc.2.2]
      · intro p q hpq
        rcases all p q hpq with e | e | e | e | e
        · exact ⟨(1, 2), by simp [path4Two], v, a, by simp, by simp, e⟩
        · exact ⟨(0, 1), by simp [path4Two], y, v, by simp, by simp, by rw [Sym2.eq_swap]; exact e⟩
        · exact ⟨(2, 3), by simp [path4Two], a, a', by simp, by simp, e⟩
        · exact ⟨(4, 5), by simp [path4Two], b, b', by simp, by simp, e⟩
        · exact ⟨(6, 7), by simp [path4Two], c, c', by simp, by simp, e⟩
    -- one of the two neighbours is `z`; the edge at `z` can be taken first and in the direction from `z`
    have front : ∀ {z w : V}, z ≠ w → G.Adj v z → G.Adj v w → z ∈ [a, a', b, b', c, c'] →
        (∀ p q, Ed G univ p q → s(v, z) = s(p, q) ∨ s(v, w) = s(p, q) ∨ s(a, a') = s(p, q) ∨ s(b, b') = s(p, q) ∨
          s(c, c') = s(p, q)) → False := by
      intro z w hzw hz hw hmem all
      have go : ∀ {a a' b b' c c' : V}, [a, a', b, b', c, c'].Nodup → Ed G (univ.erase v) a a' → Ed G (univ.erase v) b b' →
          Ed G (univ.erase v) c c' → z = a →
          (∀ p q, Ed G univ p q → s(v, z) = s(p, q) ∨ s(v, w) = s(p, q) ∨ s(a, a') = s(p, q) ∨ s(b, b') = s(p, q) ∨
            s(c, c') = s(p, q)) → False := by
        intro a a' b b' c c' hn ha hb hc hza all
        subst hza
        by_cases hw' : w ∈ [z, a', b, b', c, c']
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
          rcases hw' with e | e | e | e | e | e
          · exact hzw e.symm
          · subst e; exact tri hn ha hb hc hz hw all
          · subst e; exact two ha hb hc hn hz hw
          · subst e; exact two ha hb.symm hc (by simp at hn ⊢; grind) hz hw
          · subst e; exact two ha hc hb (by simp at hn ⊢; grind) hz hw
          · subst e; exact two ha hc.symm hb (by simp at hn ⊢; grind) hz hw
        · exact pth hn hw' ha hb hc hz hw all
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with e | e | e | e | e | e
      · exact go hn ha hb hc' e all
      · exact go (by simp at hn ⊢; grind) ha.symm hb hc' e (fun p q hpq => by rw [Sym2.eq_swap (a := a')]; exact all p q hpq)
      · exact go (a := b) (a' := b') (b := a) (b' := a') (by simp at hn ⊢; grind) hb ha hc' e (fun p q hpq => by have := all p q hpq; tauto)
      · exact go (a := b') (a' := b) (b := a) (b' := a') (by simp at hn ⊢; grind) hb.symm ha hc' e
          (fun p q hpq => by rw [Sym2.eq_swap (a := b')]; have := all p q hpq; tauto)
      · exact go (a := c) (a' := c') (b := a) (b' := a') (c := b) (c' := b') (by simp at hn ⊢; grind) hc' ha hb e
          (fun p q hpq => by have := all p q hpq; tauto)
      · exact go (a := c') (a' := c) (b := a) (b' := a') (c := b) (c' := b') (by simp at hn ⊢; grind) hc'.symm ha hb e
          (fun p q hpq => by rw [Sym2.eq_swap (a := c')]; have := all p q hpq; tauto)
    by_cases hx' : x ∈ [a, a', b, b', c, c']
    · exact front hxy hx hy hx' all
    by_cases hy' : y ∈ [a, a', b, b', c, c']
    · exact front hxy.symm hy hx hy' (fun p q hpq => by have := all p q hpq; tauto)
    refine h.e (has_of hu [x, v, y, a, a', b, b', c, c'] (by simp at hn hx' hy' ⊢; grind) (by simp) _ ?_ ?_)
    · simp [path3Three, hx.symm, hy, ha.2.2, hb.2.2, hc'.2.2]
    · intro p q hpq
      rcases all p q hpq with e | e | e | e | e
      · exact ⟨(0, 1), by simp [path3Three], x, v, by simp, by simp, by rw [Sym2.eq_swap]; exact e⟩
      · exact ⟨(1, 2), by simp [path3Three], v, y, by simp, by simp, e⟩
      · exact ⟨(3, 4), by simp [path3Three], a, a', by simp, by simp, e⟩
      · exact ⟨(5, 6), by simp [path3Three], b, b', by simp, by simp, e⟩
      · exact ⟨(7, 8), by simp [path3Three], c, c', by simp, by simp, e⟩
  · push Not at hd
    have hd' : ∀ a b c : V, a ≠ c → G.Adj a b → G.Adj c b → False := fun a b c hac h1 h2 => hd b a c hac h1.symm h2.symm
    by_cases h4 : m G univ ≤ 4
    · exact nine_matching h hV h4 hd'
    -- five edges without common ends need ten vertices
    push Not at h4
    obtain ⟨u, v, huv, -⟩ := exists_edge (G := G) (S := univ) [] (by simp; omega)
    obtain ⟨a, a', b, b', c, c', ha, hb, hc', hn⟩ := three_edges (ge v) fun a b c hac h1 h2 => hd' a b c hac h1.2.2 h2.2.2
    obtain ⟨p, q, hpq, h5⟩ := exists_edge (G := G) (S := univ) [(u, v), (a, a'), (b, b'), (c, c')] (by simp; omega)
    have key : ∀ {x x' y y' : V}, G.Adj x x' → G.Adj y y' → s(x, x') ≠ s(y, y') → x ≠ y ∧ x ≠ y' ∧ x' ≠ y ∧ x' ≠ y' := by
      intro x x' y y' hx hy hne
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl; exact hd' x' x y' (fun h => hne (by rw [h])) hx.symm hy.symm
      · rintro rfl; exact hd' x' x y (fun h => hne (by rw [h, Sym2.eq_swap])) hx.symm hy
      · rintro rfl; exact hd' x x' y' (fun h => hne (by rw [h, Sym2.eq_swap])) hx hy.symm
      · rintro rfl; exact hd' x x' y (fun h => hne (by rw [h])) hx hy
    have ne : ∀ {x y : V}, Ed G (univ.erase v) x y → s(u, v) ≠ s(x, y) := by
      intro x y hxy e
      rcases Sym2.eq_iff.1 e with ⟨-, e⟩ | ⟨-, e⟩
      · exact ne_of_mem_erase hxy.2.1 e.symm
      · exact ne_of_mem_erase hxy.1 e.symm
    have k1 := key huv.2.2 ha.2.2 (ne ha)
    have k2 := key huv.2.2 hb.2.2 (ne hb)
    have k3 := key huv.2.2 hc'.2.2 (ne hc')
    have k4 := key huv.2.2 hpq.2.2 (h5 (u, v) (by simp))
    have k5 := key ha.2.2 hpq.2.2 (h5 (a, a') (by simp))
    have k6 := key hb.2.2 hpq.2.2 (h5 (b, b') (by simp))
    have k7 := key hc'.2.2 hpq.2.2 (h5 (c, c') (by simp))
    have n1 := huv.2.2.ne
    have n2 := hpq.2.2.ne
    have : ([u, v, p, q, a, a', b, b', c, c'] : List V).Nodup := by simp at hn ⊢; grind
    have := (List.toFinset_card_of_nodup this) ▸ card_le_univ ([u, v, p, q, a, a', b, b', c, c'] : List V).toFinset
    rw [hV] at this
    simp at this

/-- **At most four missing contacts between nine bases**: then they are exactly four, with eight different ends. -/
theorem nine_four (h : Ex8' G) (hV : Fintype.card V = 9) :
    4 ≤ m G univ ∧ (m G univ ≤ 4 → ∀ a b c : V, a ≠ c → G.Adj a b → G.Adj c b → False) := by
  have hu : (univ : Finset V).card = 9 := by rw [card_univ, hV]
  have hc : ∀ v : V, (univ.erase v).card = 8 := fun v => by rw [card_erase_of_mem (mem_univ v), hu]
  have ge : ∀ v : V, 3 ≤ m G (univ.erase v) := fun v => eight_ge h.toEx8 (hc v)
  constructor
  · obtain ⟨v0, -⟩ : (univ : Finset V).Nonempty := by rw [← card_pos, hu]; norm_num
    obtain ⟨u, v, huv, -⟩ := exists_edge (G := G) (S := univ.erase v0) [] (by have := ge v0; simp; omega)
    have := m_erase (G := G) (mem_univ v) [u] (by simp [huv.2.2.symm]) (by simp)
    have := ge v
    simp at *; omega
  · intro hm a b c hac hab hcb
    have := m_erase (G := G) (mem_univ b) [a, c] (by simp [hab.symm, hcb.symm]) (by simpa using hac)
    have := ge b
    simp at *; omega

end AlmostAllContacts
