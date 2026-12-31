import StrongLinks.Statement
import SevenAndThree.Repair
import TwoWinners.Select

/-!
# 056bp26, section 1: from the winners to a colouring

READ THIS.  `restore`: any number of further bases, common rays allowed.  Each base either has a ray of the old selection `c`, or its strongest ray (its winner) is available; and winners of disjoint bases of
the second kind are not at a right angle.  Then `c` and some of the winners form a selection without right angles with a ray in every further base.  Only a graph without four-cycles is used.
Nothing is assumed.
-/

open SevenAndThree

namespace StrongLinks

variable {V : Type}

theorem restore {ι : Type*} [Finite ι] {G : SimpleGraph V} (sq : NoSquare G) {F : ι → Finset V} (hF : ∀ i, G.IsNClique 3 (F i)) {c : Set V} (hc : Independent G c) (f : V → ℝ) {w : ι → V}
    (mem : ∀ i, w i ∈ F i) (win : ∀ i, ∀ a ∈ F i, a ≠ w i → f a < f (w i)) (free : ∀ i, (∃ a ∈ F i, a ∈ c) ∨ Available G c (w i)) (tie : ∀ i j, G.Adj (w i) (w j) → f (w i) ≠ f (w j))
    (apart : ∀ i j, (¬∃ a ∈ F i, a ∈ c) → (¬∃ a ∈ F j, a ∈ c) → Disjoint (F i) (F j) → ¬G.Adj (w i) (w j)) :
    ∃ S : Set V, c ⊆ S ∧ S ⊆ c ∪ Set.range w ∧ Independent G S ∧ ∀ i, ∃ v ∈ F i, v ∈ S := by
  classical
  have := Fintype.ofFinite ι
  -- the winners of the bases without an old selected ray
  let P : V → Prop := fun v => ∃ i, (¬∃ a ∈ F i, a ∈ c) ∧ w i = v
  let R : Finset V := Finset.univ.image w
  have wf : WellFounded fun u v => P u ∧ G.Adj u v ∧ f u < f v := by
    refine (InvImage.wf (fun v => (R.filter fun u => f u < f v).card) Nat.lt_wfRel.wf).mono fun u v ⟨⟨i, _, hi⟩, _, lt⟩ => ?_
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨u, ?_, ?_⟩)
    · rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans lt⟩
    · rw [Finset.mem_filter]; exact ⟨hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i), lt⟩
    · rw [Finset.mem_filter]; exact fun h => lt_irrefl _ h.2
  obtain ⟨D, hD⟩ := TwoWinners.exists_greedy _ wf P
  have av : ∀ v ∈ D, Available G c v := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := ((hD v).1 hv).1
    exact (free i).resolve_left hi
  refine ⟨c ∪ D, Set.subset_union_left, Set.union_subset_union_right _ fun v hv => ?_, ?_, fun i => ?_⟩
  · obtain ⟨i, -, rfl⟩ := ((hD v).1 hv).1; exact ⟨i, rfl⟩
  · rintro v (hv | hv) u (hu | hu) a
    · exact hc v hv u hu a
    · exact av u hu v hv a.symm
    · exact av v hv u hu a
    · obtain ⟨i, -, ei⟩ := ((hD v).1 hv).1
      obtain ⟨j, -, ej⟩ := ((hD u).1 hu).1
      have t := tie i j (by rw [ei, ej]; exact a)
      rw [ei, ej] at t
      rcases lt_or_gt_of_ne t with h | h
      · exact ((hD u).1 hu).2 v ⟨((hD v).1 hv).1, a, h⟩ hv
      · exact ((hD v).1 hv).2 u ⟨((hD u).1 hu).1, a.symm, h⟩ hu
  · by_cases h : ∃ a ∈ F i, a ∈ c
    · obtain ⟨a, h1, h2⟩ := h; exact ⟨a, h1, Or.inl h2⟩
    by_cases k : w i ∈ D
    · exact ⟨w i, mem i, Or.inr k⟩
    -- the winner of `i` was refused because of a weaker winner `x` of a base `j`
    have := mt (hD (w i)).2 k
    push Not at this
    obtain ⟨x, ⟨⟨j, hj, rfl⟩, a, lt⟩, hx⟩ := this ⟨i, h, rfl⟩
    refine ⟨w j, ?_, Or.inr hx⟩
    have nd : ¬Disjoint (F j) (F i) := fun d => apart j i hj h d a
    obtain ⟨z, zj, zi⟩ := Finset.not_disjoint_iff.1 nd
    by_cases e : z = w j
    · exact e ▸ zi
    by_cases e' : z = w i
    · exact absurd (win j z zj e) (by rw [e']; exact lt.le.not_gt)
    -- `w i` is at right angles to `z` and `w j`, so it is the third ray of the base `j`
    have m := third sq (hF j) zj (mem j) e ((hF i).isClique zi (mem i) e') a
    exact absurd (win j _ m a.ne') lt.le.not_gt

end StrongLinks
