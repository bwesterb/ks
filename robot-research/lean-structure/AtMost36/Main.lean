import AtMost36.Ends
import AtMost36.Classify
import AtMost36.Seven
import AtMost36.Lines38
import EndpointCaps.MainA
import StrictOrder.Main
import CentreDegrees.Main

/-!
# At most 36 extra right angles: the theorems

`atMost38` has no hypothesis.  For 37 and 36 the finite searches are hypotheses (`Runs38`, `Runs37`, and for line 7 one
of two); everything else is proved.
-/

namespace AtMost36

open Classical TriangleRules
open EndPrices
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### Renaming the rays -/

section
variable {V W : Type} [Fintype V] [Fintype W] {x : V → E}

theorem isKS_comp (h : IsKS x) (e : W ≃ V) : IsKS (x ∘ e) := by
  refine ⟨fun v => h.ne_zero _, fun v w hvw => h.not_parallel _ _ fun h' => hvw (e.injective h'), fun c hc => ?_⟩
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, hu, hv, hw⟩ := h.uncolourable (e.symm ⁻¹' c)
    fun v hv w hw hne => by
      simpa using hc _ hv _ hw fun h' => hne (e.symm.injective h')
  exact ⟨e.symm u, e.symm v, e.symm w, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, hu, hv, hw⟩

theorem bases_comp (e : W ≃ V) {D : Finset (Finset W)}
    (h : bases (orthGraph x) = D.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) :
    bases (orthGraph (x ∘ e)) = D := by
  ext t
  have h1 : t ∈ bases (orthGraph (x ∘ e)) ↔ t.map e.toEmbedding ∈ bases (orthGraph x) := by
    rw [mem_bases, mem_bases, SimpleGraph.isNClique_iff, SimpleGraph.isNClique_iff, Finset.card_map]
    refine and_congr_left fun _ => ⟨fun h a ha b hb hab => ?_, fun h a ha b hb hab => ?_⟩
    · obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
      obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
      exact ⟨hab, (h ha' hb' fun h' => hab (congrArg e h')).2⟩
    · exact ⟨hab, (h (Finset.mem_coe.2 (Finset.mem_map_of_mem _ ha)) (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hb))
        fun h' => hab (e.injective h')).2⟩
  rw [h1, h, Finset.mem_map]
  constructor
  · rintro ⟨s, hs, e'⟩
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.map_inj] at e'
    exact e' ▸ hs
  · exact fun ht => ⟨t, ht, rfl⟩

theorem partner_comp (e : W ≃ V) (v u : W) :
    Partner (orthGraph (x ∘ e)) v u ↔ Partner (orthGraph x) (e v) (e u) := by
  have adj : ∀ a b, (orthGraph (x ∘ e)).Adj a b ↔ (orthGraph x).Adj (e a) (e b) := fun a b =>
    and_congr_left fun _ => e.injective.ne_iff.symm
  unfold Partner
  rw [adj]
  refine and_congr_right fun _ => not_congr ⟨fun ⟨z, h1, h2⟩ => ⟨e z, (adj _ _).1 h1, (adj _ _).1 h2⟩, fun ⟨z, h1, h2⟩ =>
    ⟨e.symm z, (adj _ _).2 (by simpa using h1), (adj _ _).2 (by simpa using h2)⟩⟩

theorem numExtra_comp (e : W ≃ V) : numExtra (orthGraph (x ∘ e)) = numExtra (orthGraph x) := by
  let i : ThreeLoose.extraGraph (orthGraph (x ∘ e)) ≃g ThreeLoose.extraGraph (orthGraph x) :=
    ⟨e, fun {a b} => (partner_comp e a b).symm⟩
  unfold numExtra
  convert i.card_edgeFinset_eq

theorem flat_comp (e : W ≃ V) (h : EndPrices.Flat (orthGraph x)) {D : Finset (Finset W)}
    (hD : bases (orthGraph x) = D.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) :
    EndPrices.Flat (orthGraph (x ∘ e)) := by
  intro v
  have h1 := h (e v)
  have : numBases (orthGraph (x ∘ e)) v = numBases (orthGraph x) (e v) := by
    unfold numBases SharedWinner.basesAt
    rw [bases_comp e hD, hD, Finset.filter_map, Finset.card_map]
    congr 1
    refine Finset.filter_congr fun s _ => ?_
    simp [Finset.mapEmbedding_apply]
  rwa [this]

/-- With 11 bases: 33 right angles in bases and the extra ones. -/
theorem card_edges {G : SimpleGraph V} (hN : NoSquare G) (h11 : (bases G).card = 11) :
    G.edgeFinset.card = numExtra G + 33 := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := sum_numBases (G := G) Finset.univ
  have h3 := sum_mm (G := G)
  rw [Finset.sum_congr rfl fun v _ => degree_eq hN v, Finset.sum_add_distrib, h3, ← Finset.mul_sum, h2,
    Finset.sum_congr rfl fun t ht => (by simp [(mem_bases.1 ht).card_eq] :
      ({u ∈ t | u ∈ (Finset.univ : Finset V)} : Finset V).card = 3), Finset.sum_const, h11] at h1
  simp only [smul_eq_mul] at h1
  omega

end

/-! ### From a system to a graph on `0, …, 28` -/

/-- **The reduction.**  A system is a renamed one on `0, …, 28` whose bases are those of a line, with the same `E`. -/
theorem reduce {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (h29 : Fintype.card V = 29)
    (h11 : (bases (orthGraph x)).card = 11) (hf : EndPrices.Flat (orthGraph x)) :
    ∃ i < 7, ∃ y : Fin 29 → E, IsKS y ∧ EndPrices.Flat (orthGraph y) ∧
      bases (orthGraph y) = FlatFits.triples 29 (EndpointCaps.lines.getD i []) ∧
      numExtra (orthGraph y) = numExtra (orthGraph x) := by
  obtain ⟨i, hi, _, e, he⟩ := classificationTheorem (orthGraph x) (noSquare_of h.embedding) hf h29 h11
  have e29 : Fintype.card (Fin 29) = Fintype.card V := by rw [h29, Fintype.card_fin]
  let e' : Fin 29 ≃ V := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, e29⟩)
  have he' : bases (orthGraph x) = (FlatFits.triples 29 (EndpointCaps.lines.getD i [])).map
      (Finset.mapEmbedding e'.toEmbedding).toEmbedding := he
  exact ⟨i, hi, x ∘ e', isKS_comp h e', flat_comp e' hf he', bases_comp e' he', numExtra_comp e'⟩

/-- One run excludes one line at one `E`. -/
theorem excluded {i N : ℕ} (hF : FiniteCheck i N) {y : Fin 29 → E} (h : IsKS y) (hf : EndPrices.Flat (orthGraph y))
    (h11 : (bases (orthGraph y)).card = 11)
    (hb : bases (orthGraph y) = FlatFits.triples 29 (EndpointCaps.lines.getD i [])) : numExtra (orthGraph y) ≠ N := by
  intro hE
  have R := rulesTheorem y h hf h11
  rcases hF _ hb hE R (endCountsTheorem _ hf R) with hc | ⟨v, u, hc⟩
  · obtain ⟨c, h1, h2⟩ := NoFourTies.colouring_of h.isRays hc
    exact (BowTies.isKS_iff.1 h).2 ⟨c, fun _ _ => trivial, h1, fun T hT _ => h2 T hT⟩
  · exact StrictOrder.noCycle_real _ v u hc ⟨y, h.embedding⟩

theorem line_card : ∀ i < 7, (FlatFits.triples 29 (EndpointCaps.lines.getD i [])).card = 11 := fun i hi => by
  have h := congrArg Multiset.card (line_masks i hi)
  rw [Multiset.card_map, Multiset.coe_card] at h
  rw [← Finset.card_val, h]
  have : ∀ i < 7, (masks i).length = 11 := by decide
  exact this i hi

theorem atMost_of {N : ℕ} (H : ∀ i < 7, ∀ y : Fin 29 → E, IsKS y → EndPrices.Flat (orthGraph y) →
    (bases (orthGraph y)).card = 11 → bases (orthGraph y) = FlatFits.triples 29 (EndpointCaps.lines.getD i []) →
    numExtra (orthGraph y) ≤ N) : AtMost N := by
  intro V _ x h h29 h11 hf
  obtain ⟨i, hi, y, hy, hfy, hb, hE⟩ := reduce h h29 h11 hf
  have := H i hi y hy hfy (by rw [hb]; exact line_card i hi) hb
  have e := card_edges (noSquare_of h.embedding) h11
  have : numExtra (orthGraph x) ≤ N := hE ▸ this
  exact ⟨this, by rw [e]; omega⟩

/-- **At most 38, without any hypothesis on searches.** -/
theorem atMost38 : AtMost 38 :=
  atMost_of fun _ hi y h hf h11 hb => cap38 hf hi hb (rulesTheorem y h hf h11)

/-- Line by line. -/
theorem line_le_37 (hF : Runs38) {i : ℕ} (hi : i < 7) {y : Fin 29 → E} (h : IsKS y)
    (hf : EndPrices.Flat (orthGraph y)) (h11 : (bases (orthGraph y)).card = 11)
    (hb : bases (orthGraph y) = FlatFits.triples 29 (EndpointCaps.lines.getD i [])) : numExtra (orthGraph y) ≤ 37 := by
  have h38 := cap38 hf hi hb (rulesTheorem y h hf h11)
  by_cases h6 : i = 6
  · subst h6
    exact AtMost37.atMost37Theorem y h _ _ (seven_pieces h.isRays hb)
  · have := excluded (hF i (by omega)) h hf h11 hb
    omega

/-- **math-model 031c**: at most 37, from the six runs at 38. -/
theorem atMost37 (hF : Runs38) : AtMost 37 :=
  atMost_of fun _ hi _ h hf h11 hb => line_le_37 hF hi h hf h11 hb

/-- **math-model 031f**: at most 36, from the twelve runs at 38 and 37 and the finite statement of 026g (line 7). -/
theorem atMost36 (hF : Runs38) (hF' : Runs37) (h7 : NoFourTies.FiniteCheckOn CentreDegrees.ProgramRows) :
    AtMost 36 := by
  refine atMost_of fun i hi y h hf h11 hb => ?_
  have h37 := line_le_37 hF hi h hf h11 hb
  by_cases h6 : i = 6
  · subst h6
    obtain ⟨c, h1, h2⟩ := CentreDegrees.alwaysColouring h7 y h.isRays _ _ (seven_pieces h.isRays hb)
    exact ((BowTies.isKS_iff.1 h).2 ⟨c, fun _ _ => trivial, h1, fun T hT _ => h2 T hT⟩).elim
  · have := excluded (hF' i (by omega)) h hf h11 hb
    omega

/-- **One finite hypothesis**: the program `upper` for all seven lines (line 7 at 37 is not in the text). -/
theorem atMost36_one (hF : FiniteSearch) : AtMost 36 := by
  refine atMost_of fun i hi y h hf h11 hb => ?_
  have h37 := line_le_37 (fun i hi => hF i 38 (.inl ⟨rfl, hi⟩)) hi h hf h11 hb
  have := excluded (hF i 37 (.inr ⟨rfl, hi⟩)) h hf h11 hb
  omega

end AtMost36
