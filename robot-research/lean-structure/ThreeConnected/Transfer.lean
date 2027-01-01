import CompletedPairs.Match

/-! # From a cut in the graph of frames to a cut in the graph of rays (math-model 108c, sections 3 and 4) -/

open scoped Classical
open Finset CompletedPairs

namespace ThreeConnected

/-- **A cut**: after deleting `D` the rest falls into two nonempty groups without an edge between them. -/
structure Sep {W : Type} (K : SimpleGraph W) (D A B : Finset W) : Prop where
  cover : ∀ w, w ∈ D ∨ w ∈ A ∨ w ∈ B
  da : Disjoint D A
  db : Disjoint D B
  ab : Disjoint A B
  edge : ∀ a ∈ A, ∀ b ∈ B, ¬K.Adj a b
  na : A.Nonempty
  nb : B.Nonempty

theorem Sep.symm {W : Type} {K : SimpleGraph W} {D A B : Finset W} (h : Sep K D A B) : Sep K D B A :=
  ⟨fun w => (h.cover w).imp_right Or.symm, h.db, h.da, h.ab.symm, fun a ha b hb k => h.edge b hb a ha k.symm, h.nb, h.na⟩

/-- **3-vertex-connected**: at least four vertices, and no cut by at most two. -/
def Three {W : Type} [Fintype W] (K : SimpleGraph W) : Prop := 4 ≤ Fintype.card W ∧ ∀ D A B, #D ≤ 2 → ¬Sep K D A B

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)}

/-- The frames at `r` with a ray in `A`. -/
noncomputable def into (G : SimpleGraph V) (B : Finset (Finset V)) (r : V) (A : Finset V) : Finset (Frame G B) := (star G B r).filter fun f => ∃ a ∈ f.1, a ∈ A

/-- **What section 3 gives for the graph of rays**: a cut by at most two rays occurs only with 31 rays, and is by two rays not at a right angle, each in at least two frames on each side. -/
def CutRule (G : SimpleGraph V) (B : Finset (Finset V)) : Prop :=
  ∀ D A A' : Finset V, #D ≤ 2 → Sep G D A A' → Fintype.card V = 31 ∧ ∃ p q, p ≠ q ∧ D = {p, q} ∧ ¬G.Adj p q ∧ ∀ r ∈ D, 2 ≤ #(into G B r A) ∧ 2 ≤ #(into G B r A')

/-- A removed ray would be in two deleted frames, and then at a right angle to the other one. -/
theorem no_removed (S : Sys G B) {R0 A A' D : Finset V} {F : Finset (Frame G B)} (c : #R0 + #F ≤ 2) (dis : Disjoint A A')
    (cross : ∀ a ∈ A, ∀ b ∈ A', G.Adj a b → ∃ f ∈ F, a ∈ f.1 ∧ b ∈ f.1)
    (D2 : #D = 2) (hD : ∀ s ∈ D, s ∈ R0 ∨ ∃ f ∈ F, s ∈ f.1) (ind : ∀ a ∈ D, ∀ b ∈ D, ¬G.Adj a b) {r : V} (rD : r ∈ D) (rA : r ∈ A) {X : Finset V} (hX : X ⊆ A')
    (two : 2 ≤ #(into G B r X)) : False := by
  have sub : into G B r X ⊆ F := fun g hg => by
    obtain ⟨g1, b, b1, b2⟩ := mem_filter.1 hg
    have rg := mem_star.1 g1
    have e : r ≠ b := fun e => disjoint_left.1 dis rA (e ▸ hX b2)
    obtain ⟨f, hf, rf, bf⟩ := cross r rA b (hX b2) (S.frame_adj g e rg b1)
    by_cases fg : f = g
    · exact fg ▸ hf
    · exact absurd (S.once fg rf rg bf b1) e
  have c2 := card_le_card sub
  have eF : into G B r X = F := eq_of_subset_of_card_le sub (by omega)
  have R : R0 = ∅ := card_eq_zero.1 (by omega)
  obtain ⟨s, hs, sr⟩ := exists_mem_ne (by omega : 1 < #D) r
  rcases hD s hs with k | ⟨f, hf, sf⟩
  · rw [R] at k; exact notMem_empty _ k
  · have rf := mem_star.1 (mem_filter.1 (eF ▸ hf)).1
    exact ind r rD s hs (S.frame_adj f sr.symm rf sf)

theorem frame_card (S : Sys G B) (f : Frame G B) : 2 ≤ #f.1 ∧ #f.1 ≤ 3 := by
  rcases mem_union.1 f.2 with q | q
  · rw [(S.clique _ q).1]; norm_num
  · rw [added_card q]; norm_num

/-- **The transfer of section 4.**  Rays `R0` and frames `F` are deleted, at most two together; the other rays form two groups, and every right angle between the groups is in a deleted
frame.  If both groups have more rays than frames are deleted, then no frame is deleted, and `R0` is a cut of two rays at order 31. -/
theorem transfer (S : Sys G B) (C : CutRule G B) {R0 A A' : Finset V} {F : Finset (Frame G B)} (c : #R0 + #F ≤ 2) (cover : ∀ w, w ∈ R0 ∨ w ∈ A ∨ w ∈ A') (da : Disjoint R0 A)
    (db : Disjoint R0 A') (ab : Disjoint A A') (cross : ∀ a ∈ A, ∀ b ∈ A', G.Adj a b → ∃ f ∈ F, a ∈ f.1 ∧ b ∈ f.1) (ca : #F < #A) (cb : #F < #A') :
    Fintype.card V = 31 ∧ F = ∅ ∧ ∃ p q, p ≠ q ∧ R0 = {p, q} ∧ ¬G.Adj p q := by
  -- the singleton side of a frame between the groups
  let X : Frame G B → Prop := fun f => (∃ a ∈ f.1, a ∈ A) ∧ ∃ b ∈ f.1, b ∈ A'
  have ex : ∀ f : Frame G B, ∃ r : V, X f → r ∈ f.1 ∧ ((r ∈ A ∧ ∀ s ∈ f.1, s ∈ A → s = r) ∨ (r ∈ A' ∧ ∀ s ∈ f.1, s ∈ A' → s = r)) := fun f => by
    by_cases h : X f
    · obtain ⟨⟨a, a1, a2⟩, b, b1, b2⟩ := h
      by_cases k : #(f.1 ∩ A) ≤ 1
      · exact ⟨a, fun _ => ⟨a1, Or.inl ⟨a2, fun s hs sA => card_le_one.1 k s (mem_inter.2 ⟨hs, sA⟩) a (mem_inter.2 ⟨a1, a2⟩)⟩⟩⟩
      · have k' : #(f.1 ∩ A') ≤ 1 := by
          have d : Disjoint (f.1 ∩ A) (f.1 ∩ A') := ab.mono inter_subset_right inter_subset_right
          have u := card_le_card (union_subset (inter_subset_left : f.1 ∩ A ⊆ f.1) (inter_subset_left : f.1 ∩ A' ⊆ f.1))
          rw [card_union_of_disjoint d] at u
          have := (frame_card S f).2
          omega
        exact ⟨b, fun _ => ⟨b1, Or.inr ⟨b2, fun s hs sA => card_le_one.1 k' s (mem_inter.2 ⟨hs, sA⟩) b (mem_inter.2 ⟨b1, b2⟩)⟩⟩⟩
    · obtain ⟨r, -⟩ := card_pos.1 (by have := (frame_card S f).1; omega : 0 < #f.1)
      exact ⟨r, fun k => absurd k h⟩
  choose σ hσ using ex
  let R := (F.filter X).image σ
  have cR : #R ≤ #F := card_image_le.trans (card_filter_le _ _)
  have sep : Sep G (R0 ∪ R) (A \ R) (A' \ R) := by
    refine ⟨fun w => ?_, ?_, ?_, ab.mono sdiff_subset sdiff_subset, fun a ha b hb k => ?_, ?_, ?_⟩
    · by_cases w1 : w ∈ R
      · exact Or.inl (mem_union_right _ w1)
      · rcases cover w with h | h | h
        exacts [Or.inl (mem_union_left _ h), Or.inr (Or.inl (mem_sdiff.2 ⟨h, w1⟩)), Or.inr (Or.inr (mem_sdiff.2 ⟨h, w1⟩))]
    · exact disjoint_union_left.2 ⟨da.mono_right sdiff_subset, disjoint_sdiff⟩
    · exact disjoint_union_left.2 ⟨db.mono_right sdiff_subset, disjoint_sdiff⟩
    · obtain ⟨a1, a2⟩ := mem_sdiff.1 ha
      obtain ⟨b1, b2⟩ := mem_sdiff.1 hb
      obtain ⟨f, hf, af, bf⟩ := cross a a1 b b1 k
      have x : X f := ⟨⟨a, af, a1⟩, b, bf, b1⟩
      have m : σ f ∈ R := mem_image_of_mem _ (mem_filter.2 ⟨hf, x⟩)
      rcases (hσ f x).2 with ⟨-, h⟩ | ⟨-, h⟩
      · exact a2 (h a af a1 ▸ m)
      · exact b2 (h b bf b1 ▸ m)
    · exact sdiff_nonempty.2 fun k => by have := card_le_card k; omega
    · exact sdiff_nonempty.2 fun k => by have := card_le_card k; omega
  obtain ⟨n31, p, q, pq, e, npq, two⟩ := C _ _ _ ((card_union_le _ _).trans (by omega)) sep
  have D2 : #(R0 ∪ R) = 2 := by rw [e, card_pair pq]
  have ind : ∀ a ∈ R0 ∪ R, ∀ b ∈ R0 ∪ R, ¬G.Adj a b := by
    rw [e]
    intro a ha b hb k
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [k.ne rfl, npq k, npq k.symm, k.ne rfl]
  have hD : ∀ s ∈ R0 ∪ R, s ∈ R0 ∨ ∃ f ∈ F, s ∈ f.1 := fun s hs => by
    rcases mem_union.1 hs with h | h
    · exact Or.inl h
    · obtain ⟨f, hf, rfl⟩ := mem_image.1 h
      obtain ⟨f1, f2⟩ := mem_filter.1 hf
      exact Or.inr ⟨f, f1, (hσ f f2).1⟩
  have R1 : R = ∅ := by
    by_contra k
    obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.2 k
    have rD := mem_union_right R0 hr
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hr
    obtain ⟨f1, f2⟩ := mem_filter.1 hf
    rcases (hσ f f2).2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact no_removed S c ab cross D2 hD ind rD h sdiff_subset (two _ rD).2
    · exact no_removed S c ab.symm (fun a ha b hb k => (cross b hb a ha k.symm).imp fun f h => ⟨h.1, h.2.2, h.2.1⟩) D2 hD ind rD h sdiff_subset (two _ rD).1
  rw [R1, union_empty] at e D2
  exact ⟨n31, card_eq_zero.1 (by omega), p, q, pq, e, npq⟩

end ThreeConnected
