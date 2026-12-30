import AtMost36.Main
import AtMost36.ExampleData

/-!
# Controls

* `rules_hold`: for each of the seven lines the graph with only the 33 right angles in bases satisfies all rules (and
  so `EndCounts`), so the hypotheses of `FiniteCheck`, `cap38` and `ClassificationTheorem` can be met.
* `check_fails` (`ExampleData.lean`): a certificate with a smaller bound is refused.

No system on 29 rays with 11 bases is known, so `AtMost` has no known instance.
-/

namespace AtMost36

open Classical TriangleRules
open EndPrices
open ThreeLoose (numExtra)

set_option linter.deprecated false

/-- The graph of line `i` without extra pairs. -/
def lineGraph (i : ℕ) (hi : i < 7) : SimpleGraph (Fin 29) where
  Adj a b := adjB i a b = true
  symm := ⟨fun a b h => adjB_symm i hi a b h⟩
  loopless := ⟨fun a h => by simp [adjB] at h⟩

theorem line_bases {i : ℕ} (hi : i < 7) :
    bases (lineGraph i hi) = FlatFits.triples 29 (EndpointCaps.lines.getD i []) := by
  rw [triples_eq hi]
  ext t
  rw [mem_bases, Finset.mem_image]
  constructor
  · intro ht
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    have h := adjB_tri i hi a b ab c ac bc
    simp only [List.any_eq_true, Bool.and_eq_true, List.mem_range, decide_eq_true_eq] at h
    obtain ⟨j, hj, ⟨⟨p, hp, rfl⟩, q, hq, rfl⟩, r, hr, rfl⟩ := h
    refine ⟨j, Finset.mem_range.2 hj, (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact ray_mem i j ‹_›
    · rw [ht.card_eq]; exact Finset.card_le_three
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨h1, h2, h3⟩ := adjB_ray i hi j (Finset.mem_range.1 hj)
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, h1, h2, h3, rfl⟩

theorem line_partner {i : ℕ} (hi : i < 7) (v u : Fin 29) : ¬Partner (lineGraph i hi) v u := by
  intro h
  have ha : adjB i v u = true := h.1
  unfold adjB at ha
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at ha
  obtain ⟨-, a, ha, b, hb, e⟩ := ha
  have p1 := places_mem ha
  have p2 := places_mem hb
  refine (partner_iff.1 h).2 ⟨bs i a.1, ?_, p1.2.2 ▸ ray_mem i a.1 p1.2.1, p2.2.2 ▸ e ▸ ray_mem i b.1 p2.2.1⟩
  rw [line_bases hi, triples_eq hi]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.2 p1.1)

/-- **The hypotheses can be met.** -/
theorem rules_hold {i : ℕ} (hi : i < 7) : ∃ G : SimpleGraph (Fin 29),
    bases G = FlatFits.triples 29 (EndpointCaps.lines.getD i []) ∧ (bases G).card = 11 ∧ EndPrices.Flat G ∧
      Rules G ∧ EndCounts G ∧ numExtra G = 0 := by
  let G := lineGraph i hi
  have hD : bases G = _ := line_bases hi
  have hb := hD.trans (triples_eq hi)
  have hf : EndPrices.Flat G := flat_line hi hD
  have hN : NoSquare G := fun a b c d hab hcd ac ad bc bd => hab (adjB_square hi ac ad hcd bc bd)
  have p0 : ∀ v, partners G v = ∅ := fun v => Finset.filter_eq_empty_iff.2 fun u _ => line_partner hi v u
  have m0 : ∀ v, mm G v = 0 := fun v => by unfold mm; rw [p0]; rfl
  have q0 : ∀ v, qq G v = 0 := fun v => by unfold qq; rw [p0]; rfl
  have k0 : ∀ v, kk G v = zn i v := fun v => by unfold kk; rw [m0, q0, zz_zn hN hf hi hb]; rfl
  have hR : Rules G := by
    refine ⟨hN, fun v _ => ?_, fun v _ => ?_, fun v u h => absurd h (line_partner hi v u), fun v c _ _ h => ?_, fun t ht => ?_⟩
    · have := (zn_small i hi v).2; rw [k0]; omega
    · have := (zn_small i hi v).2; rw [k0]; omega
    · have := (zn_small i hi v).2; rw [k0] at h; split_ifs at h <;> omega
    · rw [hb] at ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
      have hj := Finset.mem_range.1 hj
      rw [sum_bs hi hj, k0, k0, k0, dd_dn hf hi hb hj]
      have h1 := zn_base i hi j hj
      have h2 : need G (bs i j) ≤ 4 := by unfold need; split_ifs <;> norm_num
      omega
  refine ⟨G, hD, by rw [hD]; exact line_card i hi, hf, hR, endCountsTheorem G hf hR, ?_⟩
  have := sum_mm (G := G)
  rw [Finset.sum_congr rfl fun v _ => m0 v, Finset.sum_const_zero] at this
  omega

/-- Such a graph is one of the seven lines, as the classification says. -/
example {i : ℕ} (hi : i < 7) : ∃ i' < 7, FlatFits.IsCopyOf (bases (lineGraph i hi)) 29 (EndpointCaps.lines.getD i' []) :=
  ⟨i, hi, ⟨by norm_num⟩, Function.Embedding.refl _, by rw [line_bases hi]; ext s; simp⟩

end AtMost36
