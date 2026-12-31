import PathsGenerate.Statement

/-! # Section 1: the exact test (any graph) -/

namespace PathsGenerate

open SixPaths SevenStarts

variable {V : Type*} {G : SimpleGraph V} {T : Set (Finset V)} {n : ℕ}

/-! ### Closed sets and forts -/

theorem Closed.built {C S : Set V} (h : Closed G C) (hS : S ⊆ C) {v : V} (hv : Built G S v) : v ∈ C := by
  induction hv with
  | known h' => exact hS h'
  | step _ _ ab va vb iha ihb => exact h _ _ _ iha ihb ab va vb

theorem closed_built (S : Set V) : Closed G {v | Built G S v} := fun _ _ _ ha hb ab va vb => Built.step ha hb ab va vb

/-- **A set generates if and only if no proper closed set contains it.** -/
theorem generates_iff {S : Set V} : Generates G S ↔ ∀ C, Closed G C → S ⊆ C → C = Set.univ :=
  ⟨fun h _ hC hS => Set.eq_univ_of_forall fun v => hC.built hS (h v), fun h v => by
    have : v ∈ {v | Built G S v} := by rw [h _ (closed_built S) fun _ => .known]; trivial
    exact this⟩

/-- **The complement of a proper closed set is a fort, and conversely.** -/
theorem fort_iff {C : Set V} : IsFort G Cᶜ ↔ Closed G C ∧ C ≠ Set.univ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v a b ha hb ab va vb => ?_, fun e => by simp [e] at h1⟩
    by_contra hv
    exact ab (h2 v hv a b (fun h => h ha) (fun h => h hb) va vb)
  · rintro ⟨h1, h2⟩
    refine ⟨Set.nonempty_compl.2 h2, fun v hv a b ha hb va vb => ?_⟩
    by_contra ab
    exact hv (h1 v a b (not_not.1 ha) (not_not.1 hb) ab va vb)

/-! ### Paths inside a subset -/

theorem isPath_mono {T' : Set (Finset V)} (h : T' ⊆ T) {A B : Set V} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V} (p : IsPath G T' A B k a b F) :
    IsPath G T A B k a b F := { p with base := fun i hi => h (p.base i hi) }

theorem isPath_inside {C : Set V} {A B : Set V} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V} (p : IsPath G T A B k a b F) (h : support k F ⊆ C) :
    IsPath G (inside T C) A B k a b F := { p with base := fun i hi => ⟨p.base i hi, fun _ hu => h ⟨i, hi, hu⟩⟩ }

theorem support_inside {C : Set V} {A B : Set V} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V} (p : IsPath G (inside T C) A B k a b F) :
    support k F ⊆ C := by rintro u ⟨i, hi, hu⟩; exact (p.base i hi).2 u hu

theorem inside_cliques (hT : Cliques G T) (C : Set V) : Cliques G (inside T C) := fun t ht => hT t ht.1

theorem exists_ne (hn : 2 ≤ n) (i : Fin n) : ∃ j, i ≠ j := by
  by_cases h : i.1 = 0
  · exact ⟨⟨1, hn⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e)⟩

/-- Two different labels can be asked for, in increasing order. -/
theorem TwoLabels.pair {l : V → Fin n} {C : Set V} (hn : 2 ≤ n) (h : TwoLabels G T l C) :
    ∃ p : Pairs n, ∃ c ⊆ C, c ⊆ cls l p.1.1 ∪ cls l p.1.2 ∧ Independent G c ∧ ∀ t ∈ inside T C, ∃ u ∈ t, u ∈ c := by
  obtain ⟨i, j, c, hc, h1, h2, h3⟩ := h
  have key : ∀ i j : Fin n, i ≠ j → (∀ u ∈ c, l u = i ∨ l u = j) → ∃ p : Pairs n, c ⊆ cls l p.1.1 ∪ cls l p.1.2 := by
    intro i j hij h
    rcases lt_or_gt_of_ne hij with q | q
    · exact ⟨⟨(i, j), q⟩, h⟩
    · exact ⟨⟨(j, i), q⟩, fun u hu => (h u hu).symm⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨j, hj⟩ := exists_ne hn i
    obtain ⟨p, hp⟩ := key i j hj fun u hu => Or.inl ((h1 u hu).elim id id)
    exact ⟨p, c, hc, hp, h2, h3⟩
  · obtain ⟨p, hp⟩ := key i j hij h1
    exact ⟨p, c, hc, hp, h2, h3⟩

/-- **All paths inside a set**: `C` has no colouring with at most two labels if and only if there is a choice of paths with all supporting bases in `C`. -/
theorem choice_inside (hT : Cliques G T) (hn : 2 ≤ n) (hc : ∀ t ∈ T, n ≤ t.card + 1) (l : G.Coloring (Fin n)) (C : Set V) :
    ¬TwoLabels G T l C ↔ ∃ k a b F, Choice G T l k a b F ∧ supports k F ⊆ C := by
  constructor
  · intro h
    have : ∀ p : Pairs n, ∃ k a b F, IsPath G (inside T C) (cls l p.1.1) (cls l p.1.2) k a b F := fun p => by
      refine exists_path (cls_independent l _) (cls_independent l _) (fun t ht => two_classes (hT t ht.1) (hc t ht.1) p.2.ne) fun c hc' ic => ?_
      by_contra! hn
      refine h ⟨p.1.1, p.1.2, c ∩ C, Set.inter_subset_right, fun u hu => hc' hu.1, fun u hu w hw => ic u hu.1 w hw.1, fun t ht => ?_⟩
      obtain ⟨u, hu, uc⟩ := hn t ht
      exact ⟨u, hu, uc, ht.2 u hu⟩
    choose k a b F H using this
    exact ⟨k, a, b, F, fun p => isPath_mono (fun t ht => ht.1) (H p), fun u ⟨p, hu⟩ => support_inside (H p) hu⟩
  · rintro ⟨k, a, b, F, H, hS⟩ h
    obtain ⟨p, c, -, h1, h2, h3⟩ := h.pair hn
    have P := isPath_inside (H p) fun u hu => hS ⟨p, hu⟩
    obtain ⟨i, hi, h4⟩ := P.toIsWalk.missed (inside_cliques hT C) (cls_independent l _) (cls_independent l _) h1 h2
    obtain ⟨u, hu, uc⟩ := h3 _ (P.base i hi)
    exact h4 u hu uc

/-- The criterion with additional starting rays `S`. -/
theorem criterion_with (hT : Cliques G T) (hn : 2 ≤ n) (hc : ∀ t ∈ T, n ≤ t.card + 1) (l : G.Coloring (Fin n)) (S : Set V) :
    (∀ k a b F, Choice G T l k a b F → Generates G (S ∪ supports k F)) ↔
      ∀ C, Closed G C → C ≠ Set.univ → S ⊆ C → TwoLabels G T l C := by
  constructor
  · intro h C h1 h2 h3
    by_contra h4
    obtain ⟨k, a, b, F, H, hS⟩ := (choice_inside hT hn hc l C).1 h4
    exact h2 (generates_iff.1 (h k a b F H) C h1 (Set.union_subset h3 hS))
  · intro h k a b F H
    refine generates_iff.2 fun C h1 h2 => ?_
    by_contra h3
    exact (choice_inside hT hn hc l C).2 ⟨k, a, b, F, H, fun u hu => h2 (Or.inr hu)⟩ (h C h1 h3 fun u hu => h2 (Or.inl hu))

/-- A colouring with at most two labels restricts to every subset. -/
theorem TwoLabels.subset {l : V → Fin n} {C C' : Set V} (h : TwoLabels G T l C) (hs : C' ⊆ C) : TwoLabels G T l C' := by
  obtain ⟨i, j, c, -, h1, h2, h3⟩ := h
  refine ⟨i, j, c ∩ C', Set.inter_subset_right, fun u hu => h1 u hu.1, fun u hu w hw => h2 u hu.1 w hw.1, fun t ht => ?_⟩
  obtain ⟨u, hu, uc⟩ := h3 t ⟨ht.1, fun u hu => hs (ht.2 u hu)⟩
  exact ⟨u, hu, uc, ht.2 u hu⟩

/-! ### Fewer starting rays -/

/-- In a clique, two known points give all. -/
theorem clique_built {S : Set V} {t : Finset V} (ht : G.IsClique t) {p q : V} (hp : p ∈ t) (hq : q ∈ t) (ne : p ≠ q) (h1 : Built G S p)
    (h2 : Built G S q) {u : V} (hu : u ∈ t) : Built G S u := by
  by_cases e1 : u = p
  · exact e1 ▸ h1
  by_cases e2 : u = q
  · exact e2 ▸ h2
  exact .step h1 h2 ne (ht hu hp e1) (ht hu hq e2)

/-- **The points of a path and one more ray in each of its two end bases** give all rays of the supporting bases. -/
theorem support_built (hT : Cliques G T) {A B : Set V} (hAB : Disjoint A B) {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V} (h : IsPath G T A B k a b F)
    {S : Set V} (hp : ∀ u ∈ pathPoints k a b, Built G S u) {e e' : V} (h0 : e ∈ F 0 ∧ e ≠ a 0) (h1 : e' ∈ F k ∧ e' ≠ b (k - 1))
    (he : Built G S e) (he' : Built G S e') {u : V} (hu : u ∈ support k F) : Built G S u := by
  have pos := h.pos
  obtain ⟨i, hi, hu⟩ := hu
  have cl := hT _ (h.base i hi)
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact clique_built cl (h.inA 0 pos).2 h0.1 h0.2.symm (hp _ ⟨0, pos, Or.inl rfl⟩) he hu
  have q := h.inB (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at q
  by_cases c : i = k
  · subst c
    exact clique_built cl q.2 h1.1 h1.2.symm (hp _ ⟨i - 1, by omega, Or.inr rfl⟩) he' hu
  · have r := h.inA i (by omega)
    exact clique_built cl q.2 r.2 (fun e => Set.disjoint_left.1 hAB r.1 (e ▸ q.1)) (hp _ ⟨i - 1, by omega, Or.inr rfl⟩)
      (hp _ ⟨i, by omega, Or.inl rfl⟩) hu

/-! ### Bases and pivots that cannot be avoided -/

section necessary
variable {A B : Set V}

theorem necessary_base (hT : Cliques G T) (hA : Independent G A) (hB : Independent G B) (hm : ∀ t ∈ T, ∃ u ∈ t, u ∈ A ∨ u ∈ B) (t : Finset V) :
    (∀ k a b F, IsPath G T A B k a b F → ∃ i ≤ k, F i = t) ↔ ∃ c ⊆ A ∪ B, Independent G c ∧ ∀ t' ∈ T, t' ≠ t → ∃ u ∈ t', u ∈ c := by
  have key := path_iff (T := {t' | t' ∈ T ∧ t' ≠ t}) (fun t ht => hT t ht.1) hA hB fun t ht => hm t ht.1
  constructor
  · intro h
    by_contra! hn
    obtain ⟨k, a, b, F, H⟩ := key.2 fun c hc ic => by
      obtain ⟨t', h1, h2, h3⟩ := hn c hc ic; exact ⟨t', ⟨h1, h2⟩, h3⟩
    obtain ⟨i, hi, e⟩ := h k a b F (isPath_mono (fun t ht => ht.1) H)
    exact (H.base i hi).2 e
  · rintro ⟨c, hc, ic, h⟩ k a b F H
    by_contra! hn
    obtain ⟨t', h1, h2⟩ := key.1 ⟨k, a, b, F, { H with base := fun i hi => ⟨H.base i hi, hn i hi⟩ }⟩ c hc ic
    obtain ⟨u, hu, uc⟩ := h t' h1.1 h1.2
    exact h2 u hu uc

/-- A path that has the candidate `u` in one of its bases has it as one of its points. -/
theorem pivot_of_base (hT : Cliques G T) (hA : Independent G A) (hB : Independent G B) {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V}
    (H : IsPath G T A B k a b F) {u : V} (hu : u ∈ A ∪ B) {i : ℕ} (hi : i ≤ k) (h : u ∈ F i) : u ∈ pathPoints k a b := by
  have cl := hT _ (H.base i hi)
  rcases hu with hu | hu
  · have c : i < k := by
      rcases hi.lt_or_eq with c | rfl
      · exact c
      · exact (H.last u h hu).elim
    refine ⟨i, c, Or.inl ?_⟩
    by_contra ne
    exact hA u hu _ (H.inA i c).1 (cl h (H.inA i c).2 ne)
  · have c : i ≠ 0 := by rintro rfl; exact H.first u h hu
    have q := H.inB (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at q
    refine ⟨i - 1, by omega, Or.inr ?_⟩
    by_contra ne
    exact hB u hu _ q.1 (cl h q.2 ne)

theorem necessary_pivot (hT : Cliques G T) (hA : Independent G A) (hB : Independent G B) (hm : ∀ t ∈ T, ∃ u ∈ t, u ∈ A ∨ u ∈ B) {u : V}
    (hu : u ∈ A ∪ B) :
    (∀ k a b F, IsPath G T A B k a b F → u ∈ pathPoints k a b) ↔
      ∃ c ⊆ (A ∪ B) \ {u}, Independent G c ∧ ∀ t ∈ T, u ∉ t → ∃ w ∈ t, w ∈ c := by
  have key := path_iff (T := {t | t ∈ T ∧ u ∉ t}) (fun t ht => hT t ht.1) hA hB fun t ht => hm t ht.1
  constructor
  · intro h
    by_contra! hn
    obtain ⟨k, a, b, F, H⟩ := key.2 fun c hc ic => by
      obtain ⟨t, h1, h2, h3⟩ := hn (c \ {u}) (fun w hw => ⟨hc hw.1, hw.2⟩) fun p hp q hq => ic p hp.1 q hq.1
      exact ⟨t, ⟨h1, h2⟩, fun w hw wc => h3 w hw ⟨wc, fun e => h2 (e ▸ hw)⟩⟩
    obtain ⟨i, hi, e | e⟩ := h k a b F (isPath_mono (fun t ht => ht.1) H)
    · exact (H.base i hi.le).2 (e ▸ (H.inA i hi).2)
    · exact (H.base (i + 1) hi).2 (e ▸ (H.inB i hi).2)
  · rintro ⟨c, hc, ic, h⟩ k a b F H
    by_contra hn
    obtain ⟨t, h1, h2⟩ := key.1 ⟨k, a, b, F, { H with base := fun i hi => ⟨H.base i hi, fun h => hn (pivot_of_base hT hA hB H hu hi h)⟩ }⟩ c
      (fun w hw => (hc hw).1) ic
    obtain ⟨w, hw, wc⟩ := h t h1.1 h1.2
    exact h2 w hw wc

end necessary

end PathsGenerate
