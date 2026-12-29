import OneMistake.Statement

/-! Proofs about one mistake in a graph.  The theorems to read are in `Main.lean`. -/

open scoped symmDiff
open Classical TriangleRules

namespace OneMistake

variable {V : Type*} {G : SimpleGraph V} {T : Finset (Finset V)} {D I J : Set V} {A B : Finset V}

theorem mem_failing {t : Finset V} : t ∈ failing T D ↔ t ∈ T ∧ ∀ v ∈ t, v ∉ D := by
  simp [failing]

theorem mem_through {t : Finset V} {v : V} : t ∈ through T v ↔ t ∈ T ∧ v ∈ t := by
  simp [through]

theorem failing_nonempty (h : GraphUncolourable G T) (hD : Indep G D) : (failing T D).Nonempty := by
  obtain ⟨t, ht, hm⟩ := h D hD
  exact ⟨t, mem_failing.2 ⟨ht, hm⟩⟩

theorem oneMistake_iff (h : GraphUncolourable G T) (hI : Indep G I) :
    OneMistakeAt G T I A ↔ ∀ t ∈ T, t ≠ A → ∃ v ∈ t, v ∈ I := by
  constructor
  · intro hA t ht hne
    by_contra hn
    push Not at hn
    have := mem_failing.2 ⟨ht, hn⟩
    rw [hA.fails, Finset.mem_singleton] at this
    exact hne this
  · intro hm
    refine ⟨hI, (Finset.eq_singleton_iff_nonempty_unique_mem).2 ⟨failing_nonempty h hI, ?_⟩⟩
    intro t ht
    obtain ⟨h1, h2⟩ := mem_failing.1 ht
    by_contra hne
    obtain ⟨v, hv, hvI⟩ := hm t h1 hne
    exact h2 v hv hvI

theorem OneMistakeAt.mem (h : OneMistakeAt G T I A) : A ∈ T ∧ ∀ v ∈ A, v ∉ I :=
  mem_failing.1 (by rw [h.fails]; simp)

theorem OneMistakeAt.other (h : OneMistakeAt G T I A) {t : Finset V} (ht : t ∈ T) (hne : t ≠ A) :
    ∃ v ∈ t, v ∈ I := by
  by_contra hn
  push Not at hn
  have := mem_failing.2 ⟨ht, hn⟩
  rw [h.fails, Finset.mem_singleton] at this
  exact hne this

/-- A set `K` where `I` and `J` differ, closed under "a 1 of `J` pushes out the 1s of `I` next to
it" and "a base other than `B` that loses its 1 of `I` gets its 1 of `J`", can be exchanged. -/
theorem swap_closed (h : GraphUncolourable G T) (hI : OneMistakeAt G T I A)
    (hJ : OneMistakeAt G T J B) {K : Set V} (hK : K ⊆ I ∆ J)
    (h0 : A ≠ B → ∃ j ∈ A, j ∈ J ∧ j ∈ K)
    (hout : ∀ j ∈ K, j ∈ J → ∀ i ∈ I, G.Adj j i → i ∈ K)
    (hin : ∀ i ∈ K, i ∈ I → ∀ t ∈ T, t ≠ B → i ∈ t → ∃ j ∈ t, j ∈ J ∧ j ∈ K) :
    OneMistakeAt G T (I ∆ K) B := by
  have inK : ∀ v ∈ K, (v ∈ I ∆ K ↔ v ∈ J) := by
    intro v hv
    have := hK hv
    rw [Set.mem_symmDiff] at this ⊢
    tauto
  have offK : ∀ v, v ∉ K → (v ∈ I ∆ K ↔ v ∈ I) := by
    intro v hv
    rw [Set.mem_symmDiff]; tauto
  have mixed : ∀ v ∈ K, ∀ w, w ∉ K → v ∈ J → w ∈ I → ¬G.Adj v w :=
    fun v hv w hw hvJ hwI e => hw (hout v hv hvJ w hwI e)
  refine (oneMistake_iff h ?_).2 ?_
  · intro v hv w hw e
    by_cases hvK : v ∈ K <;> by_cases hwK : w ∈ K
    · exact hJ.indep v ((inK v hvK).1 hv) w ((inK w hwK).1 hw) e
    · exact mixed v hvK w hwK ((inK v hvK).1 hv) ((offK w hwK).1 hw) e
    · exact mixed w hwK v hvK ((inK w hwK).1 hw) ((offK v hvK).1 hv) e.symm
    · exact hI.indep v ((offK v hvK).1 hv) w ((offK w hwK).1 hw) e
  · intro t ht hne
    by_cases htA : t = A
    · subst htA
      obtain ⟨j, hj, hjJ, hjK⟩ := h0 hne
      exact ⟨j, hj, (inK j hjK).2 hjJ⟩
    · obtain ⟨i, hi, hiI⟩ := hI.other ht htA
      by_cases hiK : i ∈ K
      · obtain ⟨j, hj, hjJ, hjK⟩ := hin i hiK hiI t ht hne hi
        exact ⟨j, hj, (inK j hjK).2 hjJ⟩
      · exact ⟨i, hi, (offK i hiK).2 hiI⟩

theorem joinedTo_sub {a : V} (ha : a ∈ I ∆ J) : joinedTo G I J a ⊆ I ∆ J := by
  intro v hv
  rcases Relation.ReflTransGen.cases_tail hv with e | ⟨u, -, e⟩
  · rwa [e]
  · exact e.2.2

theorem joinedTo_closed {a v w : V} (hv : v ∈ joinedTo G I J a) (hv' : v ∈ I ∆ J) (hw : w ∈ I ∆ J)
    (e : G.Adj v w) : w ∈ joinedTo G I J a := Relation.ReflTransGen.tail hv ⟨e, hv', hw⟩

/-- Exchanging everything joined to the 1 of `J` in `A`. -/
theorem swap_joined (h : GraphUncolourable G T) (hT : Cliques G T) (hI : OneMistakeAt G T I A)
    (hJ : OneMistakeAt G T J B) {j : V} (hj : j ∈ A) (hjJ : j ∈ J) :
    OneMistakeAt G T (I ∆ joinedTo G I J j) B := by
  have hjD : j ∈ I ∆ J := by
    have := hI.mem.2 j hj
    rw [Set.mem_symmDiff]; tauto
  have sub := joinedTo_sub (G := G) hjD
  refine swap_closed h hI hJ sub (fun _ => ⟨j, hj, hjJ, Relation.ReflTransGen.refl⟩) ?_ ?_
  · intro v hv hvJ i hi e
    refine joinedTo_closed hv (sub hv) ?_ e
    have : i ∉ J := fun hiJ => hJ.indep v hvJ i hiJ e
    rw [Set.mem_symmDiff]; tauto
  · intro i hi hiI t ht hne hit
    obtain ⟨v, hv, hvJ⟩ := hJ.other ht hne
    have hiJ : i ∉ J := by
      have := sub hi
      rw [Set.mem_symmDiff] at this; tauto
    have e : G.Adj i v := hT t ht i hit v hv (by rintro rfl; exact hiJ hvJ)
    refine ⟨v, hv, hvJ, joinedTo_closed hi (sub hi) ?_ e⟩
    have : v ∉ I := fun hvI => hI.indep i hiI v hvI e
    rw [Set.mem_symmDiff]; tauto

/-- From "joined" to a sequence. -/
theorem chain_of_joined (hI : Indep G I) (hJ : Indep G J) {j : V} (hj : j ∈ J) (hj' : j ∉ I) {v : V}
    (hv : v ∈ joinedTo G I J j) :
    (v ∈ J → v ∉ I → ∃ (k : ℕ) (a b : ℕ → V), a 0 = j ∧ a k = v ∧ (∀ i ≤ k, a i ∈ J ∧ a i ∉ I) ∧
      ∀ i < k, (b i ∈ I ∧ b i ∉ J) ∧ G.Adj (a i) (b i) ∧ G.Adj (b i) (a (i + 1))) ∧
    (v ∈ I → v ∉ J → ∃ (k : ℕ) (a b : ℕ → V), a 0 = j ∧ G.Adj (a k) v ∧ (∀ i ≤ k, a i ∈ J ∧ a i ∉ I) ∧
      ∀ i < k, (b i ∈ I ∧ b i ∉ J) ∧ G.Adj (a i) (b i) ∧ G.Adj (b i) (a (i + 1))) := by
  change Relation.ReflTransGen _ j v at hv
  induction hv with
  | refl => exact ⟨fun _ _ => ⟨0, fun _ => j, fun _ => j, rfl, rfl, fun _ _ => ⟨hj, hj'⟩,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩, fun h => absurd h hj'⟩
  | @tail u w _ e ih =>
    obtain ⟨e, hu, hw⟩ := e
    rw [Set.mem_symmDiff] at hu hw
    constructor
    · intro hwJ hwI
      have huJ : u ∉ J := fun h => hJ u h w hwJ e
      have huI : u ∈ I := by tauto
      obtain ⟨k, a, b, h0, h1, h2, h3⟩ := ih.2 huI huJ
      refine ⟨k + 1, fun i => if i ≤ k then a i else w, fun i => if i < k then b i else u,
        by simp [h0], by simp, ?_, ?_⟩
      · intro i _
        by_cases hik : i ≤ k
        · simp only [hik, ite_true]; exact h2 i hik
        · simp only [hik, ite_false]; exact ⟨hwJ, hwI⟩
      · intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.1 hi
        rcases hik.lt_or_eq with hlt | rfl
        · simp only [hik, hlt, ite_true, show i + 1 ≤ k from hlt]; exact h3 i hlt
        · simp only [le_refl, lt_irrefl, ite_true, ite_false, show ¬i + 1 ≤ i by omega]
          exact ⟨⟨huI, huJ⟩, h1, e⟩
    · intro hwI hwJ
      have huI : u ∉ I := fun h => hI u h w hwI e
      have huJ : u ∈ J := by tauto
      obtain ⟨k, a, b, h0, h1, h2, h3⟩ := ih.1 huJ huI
      exact ⟨k, a, b, h0, by rw [h1]; exact e, h2, h3⟩

theorem move (h : GraphUncolourable G T) (hT : Cliques G T) (hI : OneMistakeAt G T I A)
    (hJ : OneMistakeAt G T J B) (hAB : A ≠ B) :
    ∃ (k : ℕ) (a b : ℕ → V), IsChain G I J A B k a b ∧
      OneMistakeAt G T (I ∆ joinedTo G I J (a 0)) B ∧
      ∀ i ≤ k, a i ∈ joinedTo G I J (a 0) ∧ b i ∈ joinedTo G I J (a 0) := by
  obtain ⟨j, hj, hjJ⟩ := hJ.other hI.mem.1 hAB
  have hjI := hI.mem.2 j hj
  have hs := swap_joined h hT hI hJ hj hjJ
  obtain ⟨i, hi, hiI⟩ := hI.other hJ.mem.1 hAB.symm
  have hiJ := hJ.mem.2 i hi
  have hiK : i ∈ joinedTo G I J j := by
    by_contra hn
    exact hs.mem.2 i hi (by rw [Set.mem_symmDiff]; tauto)
  obtain ⟨k, a, b, h0, h1, h2, h3⟩ := (chain_of_joined hI.indep hJ.indep hjJ hjI hiK).2 hiI hiJ
  have hch : IsChain G I J A B k a (fun m => if m < k then b m else i) := by
    refine ⟨by rwa [h0], by simpa using hi, h2, ?_, ?_, ?_⟩
    · intro m hm
      rcases hm.lt_or_eq with hlt | rfl
      · simp only [hlt, ite_true]; exact (h3 m hlt).1
      · simp only [lt_irrefl, ite_false]; exact ⟨hiI, hiJ⟩
    · intro m hm
      rcases hm.lt_or_eq with hlt | rfl
      · simp only [hlt, ite_true]; exact (h3 m hlt).2.1
      · simp only [lt_irrefl, ite_false]; exact h1
    · intro m hm
      simp only [hm, ite_true]; exact (h3 m hm).2.2
  refine ⟨k, a, _, hch, by rwa [h0], ?_⟩
  have hd : ∀ m ≤ k, a m ∈ I ∆ J := fun m hm => by
    have := h2 m hm; rw [Set.mem_symmDiff]; tauto
  have hd' := fun m (hm : m ≤ k) => hch.ones_I m hm
  intro m
  induction m with
  | zero =>
    intro hm
    have ha : a 0 ∈ joinedTo G I J (a 0) := Relation.ReflTransGen.refl
    exact ⟨ha, joinedTo_closed ha (hd 0 hm) (by have := hd' 0 hm; rw [Set.mem_symmDiff]; tauto)
      (hch.joined 0 hm)⟩
  | succ m ih =>
    intro hm
    have hb := (ih (by omega)).2
    have ha := joinedTo_closed hb (by have := hd' m (by omega); rw [Set.mem_symmDiff]; tauto)
      (hd _ hm) (hch.next m (by omega))
    exact ⟨ha, joinedTo_closed ha (hd _ hm) (by have := hd' _ hm; rw [Set.mem_symmDiff]; tauto)
      (hch.joined _ hm)⟩

/-! ### Existence -/

theorem needed_iff (h : GraphUncolourable G T) :
    (∃ I, OneMistakeAt G T I B) ↔ NeededBase G T B :=
  ⟨fun ⟨I, hI⟩ => ⟨I, hI.indep, fun _ ht hne => hI.other ht hne⟩,
    fun ⟨I, h1, h2⟩ => ⟨I, (oneMistake_iff h h1).2 h2⟩⟩

theorem minimal_family (h : GraphUncolourable G T) :
    ∃ T' ⊆ T, GraphUncolourable G T' ∧ ∀ B ∈ T', ∃ I, OneMistakeAt G T' I B := by
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hB : ∀ B ∈ T, ∃ I, OneMistakeAt G T I B
    · exact ⟨T, subset_rfl, h, hB⟩
    · push Not at hB
      obtain ⟨B, hBT, hno⟩ := hB
      have h' : GraphUncolourable G (T.erase B) := by
        intro c hc
        by_contra hn
        push Not at hn
        exact hno c ((oneMistake_iff h hc).2 fun t ht hne => hn t (Finset.mem_erase.2 ⟨hne, ht⟩))
      obtain ⟨T', h1, h2⟩ := ih _ (Finset.erase_ssubset hBT) h'
      exact ⟨T', h1.trans (Finset.erase_subset _ _), h2⟩

/-! ### Free rays and failing bases -/

/-- A set `F` of free rays: all bases that meet `F` fail; if `F` has no right angle, they fail on
top of those that fail for `D ∪ F`. -/
theorem failing_split (hT : Cliques G T) {F : Set V} (hF : ∀ v ∈ F, Free G D v) :
    failing T D = failing T (D ∪ F) ∪ {t ∈ T | ∃ v ∈ t, v ∈ F} ∧
      Disjoint (failing T (D ∪ F)) {t ∈ T | ∃ v ∈ t, v ∈ F} := by
  constructor
  · ext t
    simp only [Finset.mem_union, mem_failing, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hm : ∃ v ∈ t, v ∈ F
      · exact Or.inr ⟨h1, hm⟩
      · push Not at hm
        exact Or.inl ⟨h1, fun v hv hvD => hvD.elim (h2 v hv) (hm v hv)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, v, hv, hvF⟩)
      · exact ⟨h1, fun v hv hvD => h2 v hv (Or.inl hvD)⟩
      · refine ⟨h1, fun w hw hwD => ?_⟩
        by_cases hvw : v = w
        · exact (hF v hvF).1 (hvw ▸ hwD)
        · exact (hF v hvF).2 w hwD (hT t h1 v hv w hw hvw)
  · rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨-, v, hv, hvF⟩ := Finset.mem_filter.1 ht'
    exact (mem_failing.1 ht).2 v hv (Or.inr hvF)

theorem indep_union {F : Set V} (hD : Indep G D) (hF : ∀ v ∈ F, Free G D v) (hF' : Indep G F) :
    Indep G (D ∪ F) := by
  rintro v (hv | hv) w (hw | hw) e
  · exact hD v hv w hw e
  · exact (hF w hw).2 v hv e.symm
  · exact (hF v hv).2 w hw e
  · exact hF' v hv w hw e

/-- `j` more bases fail than those that meet `F`, if every assignment has at least `j` failures. -/
theorem free_count (hT : Cliques G T) {j : ℕ} (hj : ∀ I, Indep G I → j ≤ (failing T I).card)
    (hD : Indep G D) {F : Set V} (hF : ∀ v ∈ F, Free G D v) (hF' : Indep G F) :
    j + {t ∈ T | ∃ v ∈ t, v ∈ F}.card ≤ (failing T D).card := by
  obtain ⟨h1, h2⟩ := failing_split hT hF
  rw [h1, Finset.card_union_of_disjoint h2]
  exact Nat.add_le_add_right (hj _ (indep_union hD hF hF')) _

theorem free_ray_count (h : GraphUncolourable G T) (hT : Cliques G T) (hD : Indep G D) {v : V}
    (hv : Free G D v) : (through T v).card + 1 ≤ (failing T D).card := by
  have := free_count (F := {v}) hT (j := 1)
    (fun I hI => Finset.card_pos.2 (failing_nonempty h hI)) hD (by rintro w rfl; exact hv)
    (by rintro w rfl u rfl; exact G.loopless.irrefl _)
  rw [add_comm] at this
  convert this using 3
  ext t; simp [through]

/-- Same 1s: `I'` contains the 1s of `I` in bases and fails at least as often. -/
theorem same_ones (hT : Cliques G T) {I I' : Set V} (hI' : Indep G I')
    (hsub : ∀ v ∈ I, (∃ t ∈ T, v ∈ t) → v ∈ I') (hle : (failing T I).card ≤ (failing T I').card) :
    failing T I' = failing T I ∧ ∀ v ∈ I', (∃ t ∈ T, v ∈ t) → v ∈ I := by
  have hs : failing T I' ⊆ failing T I := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_failing.1 ht
    exact mem_failing.2 ⟨h1, fun v hv hvI => h2 v hv (hsub v hvI ⟨t, h1, hv⟩)⟩
  have he := Finset.eq_of_subset_of_card_le hs hle
  refine ⟨he, ?_⟩
  rintro v hv ⟨t, ht, hvt⟩
  have : t ∉ failing T I := by
    rw [← he, mem_failing]; exact fun h => h.2 v hvt hv
  rw [mem_failing] at this
  push Not at this
  obtain ⟨w, hw, hwI⟩ := this ht
  by_cases hvw : v = w
  · rwa [hvw]
  · exact absurd (hT t ht v hvt w hw hvw) (hI' v hv w (hsub w hwI ⟨t, ht, hw⟩))

end OneMistake
