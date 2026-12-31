import TwoMoreLines.Types
import AtMost36.Classify

/-!
# The incidence lists: line 3 and line 5 of `flat11.txt`
-/

open Classical TriangleRules

namespace TwoMoreLines

open EndPrices
open SharedWinner (basesAt)

variable {V : Type} [Fintype V] {x : V → E}

/-- A renamed copy of a list of triples of `0, …, 28` on 29 rays: covered, and the centres are those of the list. -/
theorem labelled_of_copy {D : Finset (Finset (Fin 29))} {e : Fin 29 ↪ V} (h : IsKS x) (h29 : Fintype.card V = 29)
    (h11 : D.card = 11) (hD : bases (orthGraph x) = D.map (Finset.mapEmbedding e).toEmbedding) {H : SimpleGraph (Fin 4)}
    (k : Fin 4 → Fin 29) (h0 : ∀ a, ∃ t ∈ D, a ∈ t) (hi : Function.Injective k)
    (h1 : ∀ a, 2 ≤ (D.filter fun t => a ∈ t).card ↔ ∃ i, k i = a)
    (h2 : ∀ i j, H.Adj i j ↔ i ≠ j ∧ ∃ t ∈ D, k i ∈ t ∧ k j ∈ t) : Covered11 x ∧ Labelled x H fun i => e (k i) := by
  have hs : Function.Surjective e := ((Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, by simp [h29]⟩).2
  have mb : ∀ s, s ∈ bases (orthGraph x) ↔ ∃ t ∈ D, t.map e = s := fun s => by
    rw [hD]; simp [Finset.mapEmbedding_apply]
  have me : ∀ (t : Finset (Fin 29)) a, e a ∈ t.map e ↔ a ∈ t := fun t a => by simp
  have sh : ∀ a, IsShared (orthGraph x) (e a) ↔ 2 ≤ (D.filter fun t => a ∈ t).card := fun a => by
    have : basesAt (bases (orthGraph x)) (e a) = (D.filter fun t => a ∈ t).map (Finset.mapEmbedding e).toEmbedding := by
      ext s
      rw [mem_basesAt, mb]
      simp only [Finset.mem_map, Finset.mem_filter, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, ha⟩; exact ⟨t, ⟨ht, (me t a).1 ha⟩, rfl⟩
      · rintro ⟨t, ⟨ht, ha⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, (me t a).2 ha⟩
    show 2 ≤ (basesAt _ _).card ↔ _
    rw [this, Finset.card_map]
  refine ⟨⟨h, fun v => ?_, by rw [hD, Finset.card_map, h11]⟩, fun i j q => hi (e.injective q), fun u => ?_, fun i j => ?_⟩
  · obtain ⟨a, rfl⟩ := hs v
    obtain ⟨t, ht, ha⟩ := h0 a
    exact ⟨_, (mb _).2 ⟨t, ht, rfl⟩, (me t a).2 ha⟩
  · obtain ⟨a, rfl⟩ := hs u
    rw [sh, h1]; simp
  · rw [h2]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨t, ht, a, b⟩; exact ⟨_, (mb _).2 ⟨t, ht, rfl⟩, (me _ _).2 a, (me _ _).2 b⟩
    · rintro ⟨s, hs, a, b⟩
      obtain ⟨t, ht, rfl⟩ := (mb _).1 hs
      exact ⟨t, ht, (me _ _).1 a, (me _ _).1 b⟩

/-- **Line 3**: its centres `3, 0, 1, 5` form a path in this order. -/
theorem labelled_line3 (h : IsKS x) (h29 : Fintype.card V = 29)
    (hc : FlatFits.IsCopyOf (bases (orthGraph x)) 29 (EndpointCaps.lines.getD 2 [])) : Covered11 x ∧ ∃ c, Labelled x path4 c := by
  have key := fun e he => labelled_of_copy (D := FlatFits.triples 29 (EndpointCaps.lines.getD 2 [])) (e := e) (H := path4) h h29 (by decide +kernel) he ![3, 0, 1, 5] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun i j => by rw [path4_adj]; revert i j; decide +kernel)
  obtain ⟨_, e, he⟩ := hc
  exact ⟨(key e he).1, _, (key e he).2⟩

/-- **Line 5**: its centres `0, 1` and `7, 8` form two disjoint edges. -/
theorem labelled_line5 (h : IsKS x) (h29 : Fintype.card V = 29)
    (hc : FlatFits.IsCopyOf (bases (orthGraph x)) 29 (EndpointCaps.lines.getD 4 [])) : Covered11 x ∧ ∃ c, Labelled x twoEdges c := by
  have key := fun e he => labelled_of_copy (D := FlatFits.triples 29 (EndpointCaps.lines.getD 4 [])) (e := e) (H := twoEdges) h h29 (by decide +kernel) he ![0, 1, 7, 8] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun i j => by rw [twoEdges_adj]; revert i j; decide +kernel)
  obtain ⟨_, e, he⟩ := hc
  exact ⟨(key e he).1, _, (key e he).2⟩

end TwoMoreLines
