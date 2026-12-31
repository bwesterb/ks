import PathsGenerate.Criterion

/-! # Section 1: the test for the six cycles through a deleted point -/

namespace PathsGenerate

open SixPaths SevenStarts

variable {V : Type*} {G : SimpleGraph V} {v : V} {l : V → Fin 3} {i j : Fin 3}

/-- The path problem P inside `C`. -/
theorem exists_P_inside (hl : ProperOff G v l) (hij : i ≠ j) {C : Set V}
    (hu : ∀ c ⊆ C, (∀ u ∈ c, u ≠ v ∧ (l u = i ∨ l u = j)) → Independent G c → ∃ t ∈ inside (allBases G) C, ∀ u ∈ t, u ∉ c) :
    ∃ k a b F, IsPath G (inside (allBases G) C) (clsOff v l i) (clsOff v l j) k a b F := by
  refine exists_path (hl.indep i) (hl.indep j) (fun t ht => ?_) fun c hc ic => ?_
  · by_cases hv : v ∈ t
    · obtain ⟨p, q, hp, hq, h1, h2, h3, -⟩ := hl.mates ht.1 hv
      rcases fin3 hij h3 with e | e | e | e
      exacts [⟨p, hp, Or.inl ⟨h1, e⟩⟩, ⟨p, hp, Or.inr ⟨h1, e⟩⟩, ⟨q, hq, Or.inl ⟨h2, e⟩⟩, ⟨q, hq, Or.inr ⟨h2, e⟩⟩]
    · obtain ⟨u, hu, e⟩ := hl.all_labels ht.1 hv i
      exact ⟨u, hu, Or.inl ⟨fun q => hv (q ▸ hu), e⟩⟩
  · obtain ⟨t, ht, h⟩ := hu (c ∩ C) Set.inter_subset_right (fun u hu => (hc hu.1).elim (fun h => ⟨h.1, Or.inl h.2⟩) fun h => ⟨h.1, Or.inr h.2⟩)
      fun p hp q hq => ic p hp.1 q hq.1
    exact ⟨t, ht, fun u hu uc => h u hu ⟨uc, ht.2 u hu⟩⟩

/-- The path problem Q inside `C`, with its two horizontals. -/
theorem exists_Q_inside (hG : NoSquare G) (hl : ProperOff G v l) (hij : i ≠ j) {C : Set V} (hv : v ∈ C)
    (hu : ∀ c ⊆ C, (∀ u ∈ c, u ≠ v → l u = i ∨ l u = j) → Independent G c → ∃ t ∈ inside (allBases G) C, ∀ u ∈ t, u ∉ c) :
    ∃ k a b F h h', PathQ G v l i j k a b F h h' ∧ support k F ⊆ C := by
  obtain ⟨k, a, b, F, h⟩ : ∃ k a b F, IsPath G (inside (basesOff G v) C) (clsFar G v l j) (clsFar G v l i) k a b F := by
    refine exists_path (hl.indepFar j) (hl.indepFar i) (fun t ht => ?_) fun c hc ic => ?_
    · obtain ⟨p, hp, ep⟩ := hl.all_labels ht.1.1 ht.1.2 i
      obtain ⟨q, hq, eq⟩ := hl.all_labels ht.1.1 ht.1.2 j
      have hpv : p ≠ v := fun e => ht.1.2 (e ▸ hp)
      have hqv : q ≠ v := fun e => ht.1.2 (e ▸ hq)
      by_cases c : G.Adj v p
      · by_cases c' : G.Adj v q
        · exact (hij (by rw [← ep, ← eq, hG.one_horizontal ht.1 hp hq c c'])).elim
        · exact ⟨q, hq, Or.inl ⟨hqv, c', eq⟩⟩
      · exact ⟨p, hp, Or.inr ⟨hpv, c, ep⟩⟩
    · have nv : ∀ u ∈ c, ¬G.Adj v u := fun u hu => (hc hu).elim (fun h => h.2.1) fun h => h.2.1
      obtain ⟨t, ht, h⟩ := hu (insert v (c ∩ C)) (Set.insert_subset hv Set.inter_subset_right) (by
        rintro u (rfl | hu) huv
        · exact (huv rfl).elim
        · exact (hc hu.1).elim (fun h => Or.inr h.2.2) fun h => Or.inl h.2.2) (by
        rintro p (rfl | hp) q (rfl | hq) o
        · exact G.loopless.irrefl _ o
        · exact nv q hq.1 o
        · exact nv p hp.1 o.symm
        · exact ic p hp.1 q hq.1 o)
      exact ⟨t, ⟨⟨ht.1, fun hv => h v hv (Or.inl rfl)⟩, ht.2⟩, fun u hu hc => h u hu (Or.inr ⟨hc, ht.2 u hu⟩)⟩
  have h0 := h.base 0 (by omega)
  have hk := h.base k le_rfl
  obtain ⟨p, hp, ep⟩ := hl.all_labels h0.1.1 h0.1.2 i
  obtain ⟨q, hq, eq⟩ := hl.all_labels hk.1.1 hk.1.2 j
  refine ⟨k, a, b, F, p, q, ⟨isPath_mono (fun t ht => ht.1) h, ⟨?_, ep, hp⟩, ⟨?_, eq, hq⟩⟩, support_inside h⟩
  · by_contra c; exact h.first p hp ⟨fun e => h0.1.2 (e ▸ hp), c, ep⟩
  · by_contra c; exact h.last q hq ⟨fun e => hk.1.2 (e ▸ hq), c, eq⟩

/-- Closed sets contain the bases of a path whose points they contain, given one more point in each end base. -/
theorem support_closed {T : Set (Finset V)} (hT : Cliques G T) {A B : Set V} (hAB : Disjoint A B) {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V}
    (h : IsPath G T A B k a b F) {C : Set V} (hC : Closed G C) (hp : pathPoints k a b ⊆ C) {e e' : V} (h0 : e ∈ F 0 ∧ e ≠ a 0)
    (h1 : e' ∈ F k ∧ e' ≠ b (k - 1)) (he : e ∈ C) (he' : e' ∈ C) : support k F ⊆ C := fun _ hu =>
  hC.built subset_rfl (support_built hT hAB h (fun _ hu => .known (hp hu)) h0 h1 (.known he) (.known he') hu)

theorem pathPoints_support {T : Set (Finset V)} {A B : Set V} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V} (h : IsPath G T A B k a b F) :
    pathPoints k a b ⊆ support k F := by
  rintro u ⟨i, hi, rfl | rfl⟩
  · exact ⟨i, hi.le, (h.inA i hi).2⟩
  · exact ⟨i + 1, hi, (h.inB i hi).2⟩

theorem off_disjoint (hij : i ≠ j) : Disjoint (clsOff v l i) (clsOff v l j) := Set.disjoint_left.2 fun _ h h' => hij (h.2.symm.trans h'.2)

theorem far_disjoint (hij : i ≠ j) : Disjoint (clsFar G v l i) (clsFar G v l j) := Set.disjoint_left.2 fun _ h h' => hij (h.2.2.symm.trans h'.2.2)

/-- **All six cycles inside a closed set.** -/
theorem cycles_inside (hG : NoSquare G) (hl : ProperOff G v l) {C : Set V} (hC : Closed G C) (hv : v ∈ C) :
    ¬TwoLabelsOff G v l C ↔ ∃ k a b F k' a' b' F' h h', Cycles G v l k a b F k' a' b' F' h h' ∧ pivots v k a b k' a' b' h h' ⊆ C := by
  constructor
  · intro H
    have H' : ∀ i j, ∀ c ⊆ C, (∀ u ∈ c, u ≠ v → l u = i ∨ l u = j) → Independent G c →
        ∃ t ∈ inside (allBases G) C, ∀ u ∈ t, u ∉ c := by
      intro i j c hc h1 h2
      by_contra! h3
      exact H ⟨i, j, c, hc, h1, h2, h3⟩
    choose k a b F hP using fun p : Pairs 3 => exists_P_inside hl p.2.ne fun c hc h => H' p.1.1 p.1.2 c hc fun u hu _ => (h u hu).2
    choose k' a' b' F' h h' hQ using fun p : Pairs 3 => exists_Q_inside hG hl p.2.ne hv (H' p.1.1 p.1.2)
    refine ⟨k, a, b, F, k', a', b', F', h, h', ⟨fun p => isPath_mono (fun t ht => ht.1) (hP p), fun p => (hQ p).1⟩, ?_⟩
    rintro u (rfl | ⟨p, hu | hu | rfl | rfl⟩)
    · exact hv
    · exact support_inside (hP p) (pathPoints_support (hP p) hu)
    · exact (hQ p).2 (pathPoints_support (hQ p).1.path hu)
    · exact (hQ p).2 ⟨0, by omega, (hQ p).1.start.2.2⟩
    · exact (hQ p).2 ⟨_, le_rfl, (hQ p).1.stop.2.2⟩
  · rintro ⟨k, a, b, F, k', a', b', F', h, h', H, hS⟩ ⟨i, j, c, hc, h1, h2, h3⟩
    -- two different labels in increasing order
    obtain ⟨p, hp⟩ : ∃ p : Pairs 3, ∀ u ∈ c, u ≠ v → l u = p.1.1 ∨ l u = p.1.2 := by
      have : ∀ i j : Fin 3, ∃ p : Pairs 3, ∀ x, x = i ∨ x = j → x = p.1.1 ∨ x = p.1.2 := by decide
      obtain ⟨p, hp⟩ := this i j
      exact ⟨p, fun u hu huv => hp _ (h1 u hu huv)⟩
    have inP : ∀ u ∈ pathPoints (k p) (a p) (b p), u ∈ C := fun u hu => hS (Or.inr ⟨p, Or.inl hu⟩)
    have inQ : ∀ u ∈ pathPoints (k' p) (a' p) (b' p), u ∈ C := fun u hu => hS (Or.inr ⟨p, Or.inr (Or.inl hu)⟩)
    by_cases vc : v ∈ c
    · have q := H.Q p
      have pos := q.path.pos
      have hb := q.path.inB (k' p - 1) (by omega)
      have sup := support_closed cliques_off (far_disjoint p.2.ne') q.path hC inQ (e := h p) (e' := h' p)
        ⟨q.start.2.2, fun e => (q.path.inA 0 pos).1.2.1 (e ▸ q.start.1)⟩ ⟨q.stop.2.2, fun e => hb.1.2.1 (e ▸ q.stop.1)⟩
        (hS (Or.inr ⟨p, Or.inr (Or.inr (Or.inl rfl))⟩)) (hS (Or.inr ⟨p, Or.inr (Or.inr (Or.inr rfl))⟩))
      have P := isPath_inside q.path sup
      obtain ⟨m, hm, h4⟩ := P.toIsWalk.missed (c := c \ {v}) (inside_cliques cliques_off C) (hl.indepFar _) (hl.indepFar _) (fun u hu =>
        have far : ¬G.Adj v u := h2 v vc u hu.1
        (hp u hu.1 hu.2).elim (fun e => Or.inr ⟨hu.2, far, e⟩) fun e => Or.inl ⟨hu.2, far, e⟩) fun x hx y hy => h2 x hx.1 y hy.1
      have B := P.base m hm
      obtain ⟨u, hu, uc⟩ := h3 _ ⟨B.1.1, B.2⟩
      exact h4 u hu ⟨uc, fun e => B.1.2 (e ▸ hu)⟩
    · have q := H.P p
      have pos := q.pos
      have hb := q.inB (k p - 1) (by omega)
      have hvC : v ∈ C := hv
      have sup := support_closed cliques_all (off_disjoint p.2.ne) q hC inP (e := v) (e' := v)
        ⟨q.start_mem hl, fun e => (q.inA 0 pos).1.1 e.symm⟩ ⟨q.stop_mem hl, fun e => hb.1.1 e.symm⟩ hvC hvC
      have P := isPath_inside q sup
      obtain ⟨m, hm, h4⟩ := P.toIsWalk.missed (c := c) (inside_cliques cliques_all C) (hl.indep _) (hl.indep _) (fun u hu =>
        have uv : u ≠ v := fun e => vc (e ▸ hu)
        (hp u hu uv).elim (fun e => Or.inl ⟨uv, e⟩) fun e => Or.inr ⟨uv, e⟩) h2
      obtain ⟨u, hu, uc⟩ := h3 _ (P.base m hm)
      exact h4 u hu uc

theorem criterion_off_with (hG : NoSquare G) (hl : ProperOff G v l) (S : Set V) :
    (∀ k a b F k' a' b' F' h h', Cycles G v l k a b F k' a' b' F' h h' → Generates G (S ∪ pivots v k a b k' a' b' h h')) ↔
      ∀ C, Closed G C → C ≠ Set.univ → S ⊆ C → v ∈ C → TwoLabelsOff G v l C := by
  constructor
  · intro H C h1 h2 h3 h4
    by_contra h5
    obtain ⟨k, a, b, F, k', a', b', F', h, h', K, hS⟩ := (cycles_inside hG hl h1 h4).1 h5
    exact h2 (generates_iff.1 (H k a b F k' a' b' F' h h' K) C h1 (Set.union_subset h3 hS))
  · intro H k a b F k' a' b' F' h h' K
    refine generates_iff.2 fun C h1 h2 => ?_
    by_contra h3
    have hv : v ∈ C := h2 (Or.inr (Or.inl rfl))
    exact (cycles_inside hG hl h1 hv).2 ⟨k, a, b, F, k', a', b', F', h, h', K, fun u hu => h2 (Or.inr hu)⟩ (H C h1 h3 (fun u hu => h2 (Or.inl hu)) hv)

end PathsGenerate
