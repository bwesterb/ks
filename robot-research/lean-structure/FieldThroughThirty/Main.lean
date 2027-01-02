import FieldThroughThirty.Statement

/-!
# The field of any selection missing one base, through thirty rays (math-model 107r): main theorem

READ THIS.  Hypotheses: `Cited` (064g, 107n, 097b, 048f, 056x, 047f, 095e, and the bounds of section 2) and `Run`, the seven rows of the table.  The bounds are used only as part of the inputs.
-/

open TriangleRules OneFailure FieldRecovered
open MissingSignPaths
open scoped Classical InnerProductSpace
open TwoThreefold (bases mul)

namespace FieldThroughThirty

variable {V : Type} [Fintype V] {x : V → E} {S : Set V} {F : Fin 3 → V}

/-- **The inputs of section 1** follow from a missing sign. -/
theorem input_of_loss (C : Cited) (h : Loss x S F) (h30 : Fintype.card V ≤ 30) : ∃ T, 12 ≤ T ∧ T ≤ 18 ∧ Input T x S F := by
  obtain ⟨f, b, hf, af, T, mov⟩ := exists_two h.crit h.fail h.generates h.fields
  have pl : ∀ s ∈ S, ∃ i, co f x s i = 0 := fun s hs => (h.planes s hs).imp fun i k => T.A.zero_of k
  obtain ⟨b', P⟩ := exists_pl T (FourSignPaths.kept_of_planes T pl) mov pl (covered h.crit)
  obtain ⟨Q, c, four, -⟩ := FourSignPaths.theorem107q V x S F h
  have t12 := C.twelve V x h.crit.ks h30
  have n0 : ∀ v, x v ≠ 0 := h.crit.ks.ne_zero
  have zero : ∀ v i, co f x v i = 0 ↔ ⟪f i, x v⟫_ℝ = 0 := fun v i => by
    show _ / _ = _ ↔ _
    rw [div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.2 (n0 v))]
  -- at least seven
  have s7 : 7 ≤ S.ncard := by
    have six : 6 ≤ S.ncard := by
      have two : ∀ i, 2 ≤ (S.toFinset.filter fun s => co f x s i = 0).card := fun i => by
        obtain ⟨s, hs, t, ht, st, h1, h2⟩ := T.two i
        exact Finset.one_lt_card.2 ⟨s, by simp [hs, T.A.zero_of h1], t, by simp [ht, T.A.zero_of h2], st⟩
      have dis : ∀ i j, i ≠ j → Disjoint (S.toFinset.filter fun s => co f x s i = 0) (S.toFinset.filter fun s => co f x s j = 0) := fun i j ij => by
        rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_filter, Set.mem_toFinset] at h1 h2
        exact T.side h1.1 ij h1.2 h2.2
      have sub : ((S.toFinset.filter fun s => co f x s 0 = 0) ∪ (S.toFinset.filter fun s => co f x s 1 = 0)) ∪ (S.toFinset.filter fun s => co f x s 2 = 0) ⊆ S.toFinset :=
        Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
      have k := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨dis 0 2 (by decide), dis 1 2 (by decide)⟩), Finset.card_union_of_disjoint (dis 0 1 (by decide)), ← Set.ncard_eq_toFinset_card'] at k
      have := two 0; have := two 1; have := two 2; omega
    by_contra k
    have e6 : S.ncard = 6 := by omega
    obtain ⟨s, hs, hi⟩ := C.six V x h.crit.ks h30 S.toFinset (frameSet F) ⟨by rw [← Set.ncard_eq_toFinset_card', e6], P.frame_mem, fun v hv w hw => h.fail.indep v (Set.mem_toFinset.1 hv) w (Set.mem_toFinset.1 hw), fun t ht n => by
      by_cases ex : ∃ i, F i ∈ t
      · obtain ⟨l, s, hs, z, -, -, -, -, e⟩ := P.old_rule (Finset.mem_filter.2 ⟨ht, n, ex⟩)
        exact ⟨s, Set.mem_toFinset.2 hs, by rw [e]; simp⟩
      · push Not at ex
        obtain ⟨s, hs, l, -, y, z, -, -, -, e⟩ := P.side_rule (Finset.mem_filter.2 ⟨ht, ex⟩)
        exact ⟨s, Set.mem_toFinset.2 hs, by rw [e]; simp⟩, fun v hv hF => by
      obtain ⟨i, -, e⟩ := Finset.mem_image.1 hF
      exact h.fail.out i (e ▸ Set.mem_toFinset.1 hv)⟩
    obtain ⟨i, k⟩ := h.planes s (Set.mem_toFinset.1 hs)
    exact hi (F i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) k
  -- at least sixteen interiors
  have same : ∀ v, Interior x F v ↔ FrameForest.Interior ℝ f (x v) := fun v => forall_congr' fun i => by
    obtain ⟨r, r0, e⟩ := af i
    rw [e, real_inner_smul_left]; simp [r0]
  have i16 : 16 ≤ Fintype.card {v // Interior x F v} := by
    have e : Fintype.card {v // Interior x F v} = (FifteenForests.interiors x f).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp only [FifteenForests.interiors, Finset.mem_filter, Finset.mem_univ, true_and]; exact same v
    rw [e]
    refine (FifteenForests.sixteen_or_base C.fifteen C.forests h.crit.ks h30 hf).resolve_right fun ⟨_, t, ht, all⟩ => ?_
    obtain ⟨p, q, r, hb, rfl⟩ := mem_bases.1 ht
    have no : ∀ v ∈ ({p, q, r} : Finset V), v ∉ S ∧ ∀ i, F i ≠ v := fun v hv => by
      have hi := all v hv
      refine ⟨fun hs => ?_, fun i e => ?_⟩
      · obtain ⟨i, hi'⟩ := pl v hs; exact hi i ((zero v i).1 hi')
      · obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := ⟨i + 1, (by decide : ∀ i : Fin 3, i + 1 ≠ i) i⟩
        exact hi j ((zero v j).1 (e ▸ T.A.ax i j hj))
    rcases h.fail.met p q r hb with k | k | k | k
    · exact (no p (by simp)).1 k
    · exact (no q (by simp)).1 k
    · exact (no r (by simp)).1 k
    · rcases k 0 with k | k | k
      exacts [(no p (by simp)).2 0 k, (no q (by simp)).2 0 k, (no r (by simp)).2 0 k]
  exact ⟨_, t12, by omega, h, ⟨C.least V x h.crit.ks, h30⟩, rfl, s7, i16, Q, c, by omega, Or.inl four, C.bounds V x h.crit h30⟩

/-- **Generation gives the whole field.** -/
theorem field_of_generating (C : Cited) (R : Run) (hc : OneCut.RayCritical x) (h30 : Fintype.card V ≤ 30) (h : IsOneFailure (orthGraph x) S F) (hr : SevenPairs.reached x S = Set.univ) :
    CosineField.cosField x = LinearRelations.partField x S := by
  by_contra ne
  have pl : ∀ s ∈ S, ∃ i, (orthGraph x).Adj (F i) s := fun s hs => by
    by_contra no
    push Not at no
    refine ne (C.interior V x hc (by omega) S F h hr ⟨s, hs, fun i e => no i ?_⟩)
    rw [orthGraph_adj]
    exact ⟨fun e => h.out i (e ▸ hs), e⟩
  obtain ⟨T, h1, h2, hi⟩ := input_of_loss C ⟨hc, h, hr, pl, ne⟩ h30
  exact R T h1 h2 V x S F hi

/-- **The theorem of 107r.** -/
theorem theorem107r (C : Cited) (R : Run) : Theorem107r := by
  intro V _ x hc h30 S F h
  have gen := C.gen V x hc (by omega) S F h 0
  have tri_mem : ∀ {L : Subfield ℝ}, SignField.signField L x S = L → ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, SignField.tri (x i) (x j) (x k) ∈ L := fun {L} e i hi j hj k hk => by
    have : SignField.tri (x i) (x j) (x k) ∈ SignField.signField L x S := Subfield.subset_closure (Or.inr ⟨i, hi, j, hj, k, hk, rfl⟩)
    rwa [e] at this
  refine ⟨?_, field_of_generating C R hc h30 h⟩
  rcases SignField.exact_test hc.ks h gen with ⟨hr, e⟩ | ⟨-, -, e⟩
  · exact tri_mem (e.symm.trans (field_of_generating C R hc h30 h hr))
  · exact tri_mem e

/-- **Two blockers at one axis suffice.** -/
theorem field_of_two_blockers (C : Cited) (R : Run) (hc : OneCut.RayCritical x) (h30 : Fintype.card V ≤ 30) (h : IsOneFailure (orthGraph x) S F) {i : Fin 3} {s t : V} (hs : s ∈ S) (ht : t ∈ S) (st : s ≠ t)
    (h1 : (orthGraph x).Adj (F i) s) (h2 : (orthGraph x).Adj (F i) t) : CosineField.cosField x = LinearRelations.partField x S :=
  field_of_generating C R hc h30 h (SignField.reached_of_two_blockers hc.ks h (C.gen V x hc (by omega) S F h 0) (j := i) ⟨hs, h1⟩ ⟨ht, h2⟩ st)

end FieldThroughThirty
