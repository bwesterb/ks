import PathsGenerate.Deletion
import PathsGenerate.Order
import SevenStarts.Main

/-!
# When do the six paths generate the whole system?  Main theorems (math-model 060i, sections 1 and 2)

No theorem has a hypothesis that is not in the text.  The criterion is a statement about a graph `G`, a list `T` of cliques and a proper labelling;
space enters in `cycles_criterion` (only through `NoSquare`: no ring of four right angles), in the count of contacts (the same) and in the order test
(real rays, octants of a generic frame).
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings SixPaths SevenStarts

namespace PathsGenerate

section graph
variable {V : Type*} {G : SimpleGraph V} {T : Set (Finset V)} {n : ℕ}

/-! ### Section 1: the exact test -/

/-- **Criterion.**  `T` a list of cliques with at least `n - 1` points (rays: triples, `n = 4`), `l` a proper labelling with `n ≥ 2` labels.
(a) Every choice of the paths for all pairs of labels, with their supporting bases, generates everything if AND ONLY IF each proper closed set has a
colouring using at most two labels.
(b) With a prescribed set `S` of additional starting rays: if and only if `S` meets each fort `R` for which the rest has no such colouring. -/
theorem criterion (hT : Cliques G T) (hn : 2 ≤ n) (hc : ∀ t ∈ T, n ≤ t.card + 1) (l : G.Coloring (Fin n)) :
    ((∀ k a b F, Choice G T l k a b F → Generates G (supports k F)) ↔ ∀ C, Closed G C → C ≠ Set.univ → TwoLabels G T l C) ∧
    ∀ S : Set V, (∀ k a b F, Choice G T l k a b F → Generates G (S ∪ supports k F)) ↔
      ∀ R, IsFort G R → ¬TwoLabels G T l Rᶜ → (S ∩ R).Nonempty := by
  constructor
  · have := criterion_with hT hn hc l ∅
    simpa using this
  · intro S
    rw [criterion_with hT hn hc l S]
    constructor
    · intro h R hR hR'
      by_contra he
      obtain ⟨h1, h2⟩ := fort_iff.1 (show IsFort G Rᶜᶜ by rwa [compl_compl])
      exact hR' (h _ h1 h2 fun u hu hu' => he ⟨u, hu, hu'⟩)
    · intro h C h1 h2 h3
      by_contra h4
      obtain ⟨u, hu, hu'⟩ := h Cᶜ (fort_iff.2 ⟨h1, h2⟩) (by rwa [compl_compl])
      exact hu' (h3 hu)

/-- **Maximal proper closed sets are enough** (finitely many points). -/
theorem criterion_maximal [Finite V] (hT : Cliques G T) (hn : 2 ≤ n) (hc : ∀ t ∈ T, n ≤ t.card + 1) (l : G.Coloring (Fin n)) :
    (∀ k a b F, Choice G T l k a b F → Generates G (supports k F)) ↔
      ∀ C, Maximal (fun C => Closed G C ∧ C ≠ Set.univ) C → TwoLabels G T l C := by
  rw [(criterion hT hn hc l).1]
  refine ⟨fun h C hC => h C hC.prop.1 hC.prop.2, fun h C h1 h2 => ?_⟩
  obtain ⟨D, hCD, hD⟩ := (Set.toFinite {C : Set V | Closed G C ∧ C ≠ Set.univ}).exists_le_maximal (a := C) ⟨h1, h2⟩
  exact (h D hD).subset hCD

/-- **Inside one set** (not in the text in this form): paths for all pairs of labels with all supporting bases in `C` exist if and only if `C` has no
colouring using at most two labels.  `C` need not be closed. -/
theorem paths_inside (hT : Cliques G T) (hn : 2 ≤ n) (hc : ∀ t ∈ T, n ≤ t.card + 1) (l : G.Coloring (Fin n)) (C : Set V) :
    (∃ k a b F, Choice G T l k a b F ∧ supports k F ⊆ C) ↔ ¬TwoLabels G T l C := (choice_inside hT hn hc l C).symm

/-- **A selection that misses few bases** (not in the text): `c` an independent selection with at most two labels.  Then a set `C` has a colouring using at
most two labels, or it contains one of the bases that `c` misses.  So to prove the criterion no list of all closed sets is needed: start with the empty
set, take a selection, and go on with the closure for each of the bases it misses (`Moving.every_choice`: three selections are enough). -/
theorem branch {l : V → Fin n} {i j : Fin n} {c : Set V} (h1 : ∀ u ∈ c, l u = i ∨ l u = j) (h2 : Independent G c) (C : Set V) :
    TwoLabels G T l C ∨ ∃ t ∈ T, (∀ u ∈ t, u ∉ c) ∧ ∀ u ∈ t, u ∈ C := by
  by_contra! h
  refine h.1 ⟨i, j, c ∩ C, Set.inter_subset_right, fun u hu => h1 u hu.1, fun u hu w hw => h2 u hu.1 w hw.1, fun t ht => ?_⟩
  by_contra! h3
  obtain ⟨u, hu, hu'⟩ := h.2 t ht.1 fun u hu uc => h3 u hu ⟨uc, ht.2 u hu⟩
  exact hu' (ht.2 u hu)

/-- **Fewer starting rays**: the points of the paths together with ANY one more ray in each end base (`e p ∈ F 0`, `e' p ∈ F k`) generate the
same as all rays of the supporting bases. -/
theorem fewer_starts (hT : Cliques G T) {l : V → Fin n} {k : Pairs n → ℕ} {a b : Pairs n → ℕ → V} {F : Pairs n → ℕ → Finset V}
    (H : Choice G T l k a b F) {e e' : Pairs n → V} (h0 : ∀ p, e p ∈ F p 0 ∧ e p ≠ a p 0) (h1 : ∀ p, e' p ∈ F p (k p) ∧ e' p ≠ b p (k p - 1)) (v : V) :
    Built G {u | ∃ p, u ∈ pathPoints (k p) (a p) (b p) ∨ u = e p ∨ u = e' p} v ↔ Built G (supports k F) v := by
  constructor
  · refine fun h => (closed_built (supports k F)).built ?_ h
    rintro u ⟨p, hu | rfl | rfl⟩
    · exact .known ⟨p, pathPoints_support (H p) hu⟩
    · exact .known ⟨p, 0, by omega, (h0 p).1⟩
    · exact .known ⟨p, _, le_rfl, (h1 p).1⟩
  · refine fun h => (closed_built {u | ∃ p, u ∈ pathPoints (k p) (a p) (b p) ∨ u = e p ∨ u = e' p}).built ?_ h
    rintro u ⟨p, hu⟩
    exact support_built (S := {u | ∃ p, u ∈ pathPoints (k p) (a p) (b p) ∨ u = e p ∨ u = e' p}) hT (Set.disjoint_left.2 fun _ h h' => p.2.ne (h.symm.trans h')) (H p) (fun _ hu => .known ⟨p, Or.inl hu⟩) (h0 p) (h1 p)
      (.known ⟨p, Or.inr (Or.inl rfl)⟩) (.known ⟨p, Or.inr (Or.inr rfl)⟩) hu

/-- **Bases and rays that no path can avoid**, for one path test `A`, `B`.
(a) The basis `t` is a supporting basis of every path if and only if, without the requirement `t`, there is a selection from the two classes.
(b) The candidate `u` is a point of every path if and only if there is a selection from the two classes after deleting `u` and all bases through it.
(c) A path with the candidate `u` in one of its supporting bases has `u` as one of its points. -/
theorem necessary (hT : Cliques G T) {A B : Set V} (hA : Independent G A) (hB : Independent G B) (hm : ∀ t ∈ T, ∃ u ∈ t, u ∈ A ∨ u ∈ B) :
    (∀ t, (∀ k a b F, IsPath G T A B k a b F → ∃ i ≤ k, F i = t) ↔ ∃ c ⊆ A ∪ B, Independent G c ∧ ∀ t' ∈ T, t' ≠ t → ∃ u ∈ t', u ∈ c) ∧
    (∀ u ∈ A ∪ B, (∀ k a b F, IsPath G T A B k a b F → u ∈ pathPoints k a b) ↔
      ∃ c ⊆ (A ∪ B) \ {u}, Independent G c ∧ ∀ t ∈ T, u ∉ t → ∃ w ∈ t, w ∈ c) ∧
    ∀ u ∈ A ∪ B, ∀ k a b F, IsPath G T A B k a b F → ∀ i ≤ k, u ∈ F i → u ∈ pathPoints k a b :=
  ⟨necessary_base hT hA hB hm, fun _ hu => necessary_pivot hT hA hB hm hu, fun _ hu _ _ _ _ H _ hi h => pivot_of_base hT hA hB H hu hi h⟩

/-- **Deletion version.**  `G` without rings of four, all its triangles as bases, `l` a proper labelling with three labels of all points but `v`.
(a) The points of the six cycles (no further rays of the bases) generate everything for every choice of the cycles if AND ONLY IF each proper closed set
that contains `v` has a colouring using at most two labels away from `v`.
(b) The same with additional starting rays `S`: only the closed sets containing `S` count.
(c) In one closed set `C` with `v`: six cycles with all their points in `C` exist if and only if `C` has no such colouring. -/
theorem cycles_criterion (hG : NoSquare G) {v : V} {l : V → Fin 3} (hl : ProperOff G v l) :
    ((∀ k a b F k' a' b' F' h h', Cycles G v l k a b F k' a' b' F' h h' → Generates G (pivots v k a b k' a' b' h h')) ↔
      ∀ C, Closed G C → C ≠ Set.univ → v ∈ C → TwoLabelsOff G v l C) ∧
    (∀ S : Set V, (∀ k a b F k' a' b' F' h h', Cycles G v l k a b F k' a' b' F' h h' → Generates G (S ∪ pivots v k a b k' a' b' h h')) ↔
      ∀ C, Closed G C → C ≠ Set.univ → S ⊆ C → v ∈ C → TwoLabelsOff G v l C) ∧
    ∀ C, Closed G C → v ∈ C → ((∃ k a b F k' a' b' F' h h', Cycles G v l k a b F k' a' b' F' h h' ∧ pivots v k a b k' a' b' h h' ⊆ C) ↔
      ¬TwoLabelsOff G v l C) := by
  refine ⟨?_, criterion_off_with hG hl, fun C hC hv => (cycles_inside hG hl hC hv).symm⟩
  simpa using criterion_off_with hG hl ∅

/-! ### Section 2: two filters -/

/-- **Counting** (first filter): if a set `C` contains paths for all pairs of `n` labels (`T` a list of cliques with at least `n - 1` and at least three
points, no ring of four), then every label is missing in some base inside `C`, at least `n` bases are inside `C`, and at least `n (n - 1) / 2` different
pairs of `C` supply contacts between disjoint bases inside `C`.  `C` need not be closed. -/
theorem counts [Finite V] (hG : NoSquare G) (hT : Cliques G T) (hn : 2 ≤ n) (hc : ∀ t ∈ T, n ≤ t.card + 1) (h3 : ∀ t ∈ T, 3 ≤ t.card)
    (l : G.Coloring (Fin n)) {C : Set V} (h : ¬TwoLabels G T l C) :
    (∀ i, ∃ t ∈ inside T C, ∀ u ∈ t, l u ≠ i) ∧ n ≤ (inside T C).ncard ∧ Fintype.card (Pairs n) ≤ (contactPairs G (inside T C)).ncard := by
  classical
  obtain ⟨k, a, b, F, H, hS⟩ := (choice_inside hT hn hc l C).1 h
  have H' := fun p => isPath_inside (H p) fun u hu => hS ⟨p, hu⟩
  have miss : ∀ i, ∃ t ∈ inside T C, ∀ u ∈ t, l u ≠ i := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne hn i
    rcases lt_or_gt_of_ne hj with q | q
    · exact ⟨_, (H' ⟨(i, j), q⟩).base _ le_rfl, fun u hu e => (H' ⟨(i, j), q⟩).last u hu e⟩
    · exact ⟨_, (H' ⟨(j, i), q⟩).base 0 (by omega), fun u hu e => (H' ⟨(j, i), q⟩).first u hu e⟩
  refine ⟨miss, ?_, ?_⟩
  · choose t ht h1 using miss
    have inj : Function.Injective t := fun i j e => by
      by_contra ne
      obtain ⟨u, hu, q | q⟩ := two_classes (l := l) (hT _ (ht i).1) (hc _ (ht i).1) ne
      · exact h1 i u hu q
      · exact h1 j u (e ▸ hu) q
    have := Set.ncard_le_ncard (Set.range_subset_iff.2 ht) (Set.toFinite _)
    rwa [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  · let e : Pairs n → Sym2 V := fun p => s(a p 0, b p 0)
    have lab : ∀ p, (e p).map l = s(p.1.1, p.1.2) := fun p => by
      rw [Sym2.map_mk, show l (a p 0) = _ from (H p |>.inA 0 (H p).pos).1, show l (b p 0) = _ from (H p |>.inB 0 (H p).pos).1]
    have inj : Function.Injective e := fun p q h => by
      by_contra ne
      exact pairs_ne ne (by rw [← lab p, ← lab q, h])
    have sub : Set.range e ⊆ contactPairs G (inside T C) := by
      rintro _ ⟨p, rfl⟩
      have pos := (H' p).pos
      exact ⟨_, (H' p).base 0 (by omega), _, (H' p).base 1 pos,
        (next_disjoint hG (inside_cliques hT C) (fun t ht => h3 t ht.1) (cls_independent l _) (cls_independent l _) (H' p) pos).1,
        _, ((H' p).inA 0 pos).2, _, ((H' p).inB 0 pos).2, (H' p).contact 0 pos, rfl⟩
    have := Set.ncard_le_ncard sub (Set.toFinite _)
    rwa [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card] at this

end graph

/-! ### Real rays -/

variable {V : Type} {x : V → E}

/-- **The criterion for rays.**  `x` finitely many different real rays, `T` a list of bases without a selection, `l` any proper labelling with four labels
(for instance the octants of a generic frame, `SixPaths.six_paths`).  There is a choice of six paths; and every choice, with its supporting bases,
generates the system if and only if each proper closed set has a colouring using at most two labels.  For a closed set without such a colouring at least
four bases and at least six pairs supplying contacts lie inside. -/
theorem criterion_rays [Finite V] (hx : IsRays x) {T : Set (Finset V)} (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hu : Uncolourable (orthGraph x) T)
    (l : (orthGraph x).Coloring (Fin 4)) :
    (∃ k a b F, Choice (orthGraph x) T l k a b F) ∧
    ((∀ k a b F, Choice (orthGraph x) T l k a b F → Generates (orthGraph x) (supports k F)) ↔
      ∀ C, Closed (orthGraph x) C → C ≠ Set.univ → TwoLabels (orthGraph x) T l C) ∧
    ∀ C, ¬TwoLabels (orthGraph x) T l C → 4 ≤ (inside T C).ncard ∧ 6 ≤ (contactPairs (orthGraph x) (inside T C)).ncard := by
  have cl : Cliques (orthGraph x) T := fun t ht => (hT t ht).isClique
  have hc : ∀ t ∈ T, 4 ≤ t.card + 1 := fun t ht => by rw [(hT t ht).card_eq]
  refine ⟨?_, (criterion cl (by norm_num) hc l).1, fun C hC => ?_⟩
  · choose k a b F H using fun p : Pairs 4 => exists_path_labels (l := l) hu cl hc p.2.ne
    exact ⟨k, a, b, F, H⟩
  · have := counts (noSquare hx) cl (by norm_num) hc (fun t ht => (hT t ht).card_eq.ge) l hC
    exact ⟨this.2.1, le_trans (by decide) this.2.2⟩

/-- **What generation means in space**: if a set `S` generates the system `x`, then a system `y` with the same names and at least the right angles of
`x` that agrees with `x` (as lines) on `S` agrees with `x` everywhere.  The graph has to be known: it says which pairs to use. -/
theorem generated_determines {y : V → E} (hx : IsRays x) (hy : IsRays y) (h : orthGraph x ≤ orthGraph y) {S : Set V} (hS : Generates (orthGraph x) S)
    (agree : ∀ v ∈ S, ∃ r : ℝ, y v = r • x v) : ∀ v, ∃ r : ℝ, y v = r • x v := determined x y hx hy h S hS agree

/-- **The order test** (second filter).  `f` a frame, no ray of the walk with a zero coordinate, `d` any order of the four octants (up to sign).
(a) No closed walk of right angles `x 0, x 1, ..., x m = x 0`, `m ≥ 1`, goes through the octants `d 0, d 1, d 2, d 3, d 0, ...` in this cyclic order, however
often.  The vectors need not be different.
(b) So in every nonempty finite set of vectors one has no neighbour of the set in the next octant: removing such vectors repeatedly leaves nothing. -/
theorem order_test {f : Fin 3 → E} (hf : IsAxes f) {d : Fin 4 → Fin 4} (hd : Function.Injective d) :
    (∀ m, 0 < m → ∀ (x : ℕ → E) (o : ℕ → Fin 4), (∀ i, Off f (x i) ∧ octant f (x i) = d (o i)) → (∀ i, o (i + 1) = o i + 1) →
      (∀ i < m, ⟪x i, x (i + 1)⟫_ℝ = 0) → x m ≠ x 0) ∧
    ∀ S : Finset E, S.Nonempty → (∀ u ∈ S, Off f u) → ∃ u ∈ S, ∀ w ∈ S, ⟪u, w⟫_ℝ = 0 → ∀ i, octant f u = d i → octant f w ≠ d (i + 1) := by
  refine ⟨fun m hm x o h0 h1 h2 h3 => no_cyclic hf hd hm x o h0 h1 h2 h3, fun S hS h => ?_⟩
  have sur := Finite.injective_iff_surjective.1 hd
  choose o ho using sur
  obtain ⟨u, hu, h'⟩ := exists_last hf hd hS id (fun u => o (octant f u)) fun u hu => ⟨h u hu, (ho _).symm⟩
  refine ⟨u, hu, fun w hw ouw i e1 e2 => h' w hw ouw ?_⟩
  have a1 : o (octant f u) = i := hd (by rw [ho, e1])
  have a2 : o (octant f w) = i + 1 := hd (by rw [ho, e2])
  show o (octant f w) = o (octant f u) + 1
  rw [a1, a2]

end PathsGenerate
