import PolePair.Statement
import TwoThreefold.Count

/-!
# Two tools without vectors

* `four_triples`: **the frame lemma** in terms of places: if an uncolourable list of bases does not contain the frame, then every
  octant is missed by an interior triple of the list; so at least four are interior triples.  (No axis is needed as a 1, because
  the frame need not be met.)
* `Ext G p G'`: `G'` has one more vertex `none`, joined to exactly `p 0` and `p 1` (the missing third axis, if no ray lies in the
  third plane).  Then the bases of `G'` are those of `G` and the frame, and all numbers are transferred.
-/

open Classical
open SixResidual (times pos)
open TwoThreefold

namespace PolePair

open Place

/-! ### The frame lemma -/

section
variable {W : Type} [Fintype W] {G : SimpleGraph W} {place : W → Place} {p : Fin 3 → W} {l : Fin 3 → W → ℝ}

theorem missed_octant (P : Placed G place p l) {B : Finset (Finset W)} (hB : B ⊆ bases G) (hF : Finset.univ.image p ∉ B)
    (hU : TriangleRules.GraphUncolourable G B) (q : Fin 4) : ∃ t ∈ B, ∀ v ∈ t, ∃ q', place v = inner q' ∧ q' ≠ q := by
  obtain ⟨t, htB, miss⟩ := hU {v | place v = inner q ∨ ∃ j, place v = plane j (!pos q j)} (by
    have np : ∀ {v w : W} {j : Fin 3}, place v = inner q → place w = plane j (!pos q j) → ¬G.Adj w v := fun hv hw a => by
      have := P.normal_adj _ _ _ _ _ a hw hv; simp at this
    rintro v hv w hw a
    rcases hv with hv | ⟨j, hv⟩ <;> rcases hw with hw | ⟨k, hw⟩
    · exact P.inner_adj v w q q a hv hw rfl
    · exact np hv hw a.symm
    · exact np hw hv a
    · obtain ⟨rfl, h⟩ := P.plane_adj v w j k _ _ a hv hw; exact h rfl)
  have ht := hB htB
  by_cases hax : ∃ j, p j ∈ t
  · exfalso
    obtain ⟨j, hj⟩ := hax
    have tB : t ≠ Finset.univ.image p := by rintro rfl; exact hF htB
    obtain ⟨v, hv, v1, -⟩ := third ht (p j) (p j)
    obtain ⟨w, hw, w1, w2⟩ := third ht (p j) v
    obtain ⟨s, hs⟩ := P.wing ht tB hj hv v1
    obtain ⟨s', hs'⟩ := P.wing ht tB hj hw w1
    have ss := (P.plane_adj v w j j s s' ((mem_bases.1 ht).1 v hv w hw w2.symm) hs hs').2
    have : s = !pos q j ∨ s' = !pos q j := by clear * - ss; revert ss; cases s <;> cases s' <;> cases pos q j <;> simp
    rcases this with rfl | rfl
    exacts [miss v hv (Or.inr ⟨j, hs⟩), miss w hw (Or.inr ⟨j, hs'⟩)]
  push Not at hax
  by_cases hin : ∀ v ∈ t, ∃ q', place v = inner q'
  · refine ⟨t, htB, fun v hv => ?_⟩
    obtain ⟨q', hq⟩ := hin v hv
    exact ⟨q', hq, by rintro rfl; exact miss v hv (Or.inl hq)⟩
  exfalso
  push Not at hin
  obtain ⟨h, hh, hn⟩ := hin
  rcases hp : place h with j | ⟨j, s⟩ | q'
  · exact hax j ((P.axis_iff j h).1 hp ▸ hh)
  · have ts : t ∈ sides G place p j := Finset.mem_filter.2 ⟨ht, hax, h, hh, s, hp⟩
    by_cases hs : pos q j = s
    · obtain ⟨v, hv, h⟩ := (P.side_words ts hh hp q).2 hs; exact miss v hv (Or.inl h)
    · exact miss h hh (Or.inr ⟨j, by rw [hp]; congr 1; revert hs; cases s <;> cases pos q j <;> simp⟩)
  · exact hn q' hp

/-- **At least four bases of the list are interior triples.** -/
theorem four_triples (P : Placed G place p l) {B : Finset (Finset W)} (hB : B ⊆ bases G) (hF : Finset.univ.image p ∉ B)
    (hU : TriangleRules.GraphUncolourable G B) : 4 ≤ (B.filter fun t => ∀ v ∈ t, ∃ q, place v = inner q).card := by
  choose f h1 h2 using missed_octant P hB hF hU
  have : Function.Injective f := fun q q' e => by
    obtain ⟨m, hm⟩ := P.triple_words (hB (h1 q)) fun v hv => (h2 q v hv).imp fun _ h => h.1
    have a : ∀ r, (∀ v ∈ f q, ∃ q', place v = inner q' ∧ q' ≠ r) → r = m := fun r hr => by
      by_contra hne
      obtain ⟨v, hv, hq⟩ := (hm r).2 hne
      obtain ⟨q', e1, e2⟩ := hr v hv
      rw [hq] at e1; cases e1; exact e2 rfl
    exact (a q (h2 q)).trans (a q' (e ▸ h2 q')).symm
  calc 4 = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ this]; rfl
    _ ≤ _ := Finset.card_le_card fun t ht => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_filter.2 ⟨h1 q, fun v hv => (h2 q v hv).imp fun _ h => h.1⟩

end

/-! ### One more vertex -/

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {G' : SimpleGraph (Option V)}

/-- A set of old vertices. -/
def up : Finset V ↪ Finset (Option V) := (Finset.mapEmbedding Function.Embedding.some).toEmbedding

lemma mem_up {t : Finset V} {v : V} : some v ∈ up t ↔ v ∈ t := by simp [up]
lemma none_up {t : Finset V} : none ∉ up t := by simp [up]
lemma up_forall {t : Finset V} {Q : Option V → Prop} : (∀ v ∈ up t, Q v) ↔ ∀ v ∈ t, Q (some v) := by simp [up]
lemma up_exists {t : Finset V} {Q : Option V → Prop} : (∃ v ∈ up t, Q v) ↔ ∃ v ∈ t, Q (some v) := by simp [up]

lemma up_base (hG : ∀ v w, G'.Adj (some v) (some w) ↔ G.Adj v w) {t : Finset V} : up t ∈ bases G' ↔ t ∈ bases G := by
  rw [mem_bases, mem_bases, up_forall]
  simp only [up_forall, hG, ne_eq, Option.some.injEq]
  simp [up]

lemma exists_up (hG : ∀ v w, G'.Adj (some v) (some w) ↔ G.Adj v w) {t : Finset (Option V)} (ht : t ∈ bases G') (hn : none ∉ t) :
    ∃ s ∈ bases G, up s = t := by
  have : up (Finset.univ.filter fun v => some v ∈ t) = t := by
    ext v
    rcases v with _ | v
    · simp [none_up, hn]
    · simp [mem_up]
  exact ⟨_, (up_base hG).1 (this.symm ▸ ht), this⟩

lemma free_up (hG : ∀ v w, G'.Adj (some v) (some w) ↔ G.Adj v w) {a : V} (ha : G'.Adj (some a) none) :
    free G' (some a) = (free G a).map up := by
  ext t
  rw [mem_free, Finset.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs, rfl⟩ := exists_up hG h1 fun h => h2 _ h ha
    exact ⟨s, mem_free.2 ⟨hs, fun v hv => by rw [← hG]; exact h2 _ (mem_up.2 hv)⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2⟩ := mem_free.1 hs
    exact ⟨(up_base hG).2 h1, up_forall.2 fun v hv => by rw [hG]; exact h2 v hv⟩

lemma card_up {A : Finset (Finset V)} {Q : Finset V → Prop} {Q' : Finset (Option V) → Prop} [DecidablePred Q] [DecidablePred Q'] (h : ∀ t, Q' (up t) ↔ Q t) :
    ((A.map up).filter Q').card = (A.filter Q).card := by
  rw [Finset.filter_map, Finset.card_map]; congr 1; ext t; simp [h]

/-- `G'` is `G` with one more vertex, joined to `p 0` and `p 1` only; these two are joined and have no common neighbour. -/
structure Ext (G : SimpleGraph V) (p : Fin 2 → V) (G' : SimpleGraph (Option V)) : Prop where
  old : ∀ v w, G'.Adj (some v) (some w) ↔ G.Adj v w
  new : ∀ v, G'.Adj none (some v) ↔ ∃ i, v = p i
  poles : G.Adj (p 0) (p 1)
  apart : ∀ v, ¬(G.Adj (p 0) v ∧ G.Adj (p 1) v)

/-- The frame. -/
noncomputable def frame (p : Fin 2 → V) : Finset (Option V) := {some (p 0), some (p 1), none}

namespace Ext
variable {p : Fin 2 → V} (H : Ext G p G')
include H

lemma frame_mem : frame p ∈ bases G' :=
  mem_bases.2 (by
    have := mem_bases.1 (triangle ((H.old _ _).2 H.poles) ((H.new _).2 ⟨0, rfl⟩).symm ((H.new _).2 ⟨1, rfl⟩).symm)
    unfold frame; convert this)

lemma of_none {t : Finset (Option V)} (ht : t ∈ bases G') (hn : none ∈ t) : t = frame p := by
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [(mem_bases.1 ht).2, (mem_bases.1 H.frame_mem).2])
  rcases v with _ | v
  · simp [frame]
  · obtain ⟨i, rfl⟩ := (H.new v).1 ((mem_bases.1 ht).1 _ hn _ hv (by simp))
    fin_cases i <;> simp [frame]

lemma bases_eq : bases G' = insert (frame p) ((bases G).map up) := by
  ext t
  rw [Finset.mem_insert, Finset.mem_map]
  constructor
  · intro ht
    by_cases hn : none ∈ t
    · exact Or.inl (H.of_none ht hn)
    · exact Or.inr (exists_up H.old ht hn)
  · rintro (rfl | ⟨s, hs, rfl⟩)
    exacts [H.frame_mem, (up_base H.old).2 hs]

omit H in
lemma frame_not_up {A : Finset (Finset V)} : frame p ∉ A.map up := fun h => by
  obtain ⟨s, -, hs⟩ := Finset.mem_map.1 h
  exact none_up (t := s) (hs ▸ by simp [frame])

/-- Counting bases of `G'`. -/
lemma count {Q : Finset V → Prop} {Q' : Finset (Option V) → Prop} [DecidablePred Q] [DecidablePred Q'] (h : ∀ t, Q' (up t) ↔ Q t) :
    ((bases G').filter Q').card = ((bases G).filter Q).card + if Q' (frame p) then 1 else 0 := by
  rw [H.bases_eq, Finset.filter_insert]
  split_ifs with hf
  · rw [Finset.card_insert_of_notMem fun h => frame_not_up (Finset.mem_filter.1 h).1, card_up h]
  · rw [card_up h, add_zero]

lemma card_bases : (bases G').card = (bases G).card + 1 := by
  rw [H.bases_eq, Finset.card_insert_of_notMem frame_not_up, Finset.card_map]

lemma mul_some (v : V) : mul G' (some v) = mul G v + if ∃ i, v = p i then 1 else 0 := by
  have h := H.count (Q := fun t => v ∈ t) (Q' := fun t => some v ∈ t) fun t => mem_up
  have e : some v ∈ frame p ↔ ∃ i, v = p i := by simp [frame, Fin.exists_fin_two]
  simp only [e] at h
  unfold mul times; convert h

lemma mul_pole (i : Fin 2) : mul G' (some (p i)) = mul G (p i) + 1 := by rw [H.mul_some, if_pos ⟨i, rfl⟩]

lemma mul_other {v : V} (h : ∀ i, v ≠ p i) : mul G' (some v) = mul G v := by
  rw [H.mul_some, if_neg fun ⟨i, hi⟩ => h i hi, add_zero]

lemma mul_none : mul G' none = 1 := by
  have h := H.count (Q := fun _ => False) (Q' := fun t => none ∈ t) fun t => iff_of_false none_up id
  have e : none ∈ frame p ↔ True := by simp [frame]
  simp only [e, Finset.filter_false, Finset.card_empty, if_true, zero_add] at h
  unfold mul times; convert h

lemma together {v w : V} (h : ∀ i, v ≠ p i) : Together G' (some v) (some w) ↔ Together G v w := by
  constructor
  · rintro ⟨t, ht, hv, hw⟩
    obtain ⟨s, hs, rfl⟩ := exists_up H.old ht fun hn => by
      rw [H.of_none ht hn] at hv
      simp only [frame, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, reduceCtorEq, or_false] at hv
      rcases hv with e | e
      exacts [h 0 e, h 1 e]
    exact ⟨s, hs, mem_up.1 hv, mem_up.1 hw⟩
  · rintro ⟨s, hs, hv, hw⟩
    exact ⟨up s, (up_base H.old).2 hs, mem_up.2 hv, mem_up.2 hw⟩

end Ext
end
end PolePair
