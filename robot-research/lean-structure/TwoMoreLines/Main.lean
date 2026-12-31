import TwoMoreLines.Rest
import TwoMoreLines.High

/-!
# The main theorems

Source: math-model 056i (all of it) and 056h, section 1 with its short proof; by another model.

* `noTwoPairs (H : ContactBound 9 32) : NoTwoPairs`: 056i.  The hypothesis is 057f, section 4.
* `noPath (H : ContactBound 9 30) : NoPath`: 056h.  The hypothesis is 057i.
* `noLines (H : ContactBound 9 30) : NoLines`: lines 3 and 5 of `flat11.txt`.
* `five_lines`: what remains of the seven lines.
* `extra_le_32`: 057i gives `E ≤ 32` for both types (the last remark of 056i), `extra_le_34`: 057f gives `E ≤ 34`.
-/

open Classical TriangleRules

namespace TwoMoreLines

open EndPrices
open ThreeLoose (numExtra)

theorem ContactBound.mono {k N M : ℕ} (h : ContactBound k N) (hN : N ≤ M) : ContactBound k M := fun e he => (h e he).trans hN

/-- **056i.**  Eleven bases that cover an uncolourable system: the graph of the centres is not two disjoint edges.  `H`: nine disjoint
bases without an external triangle have at most 32 contacts (057f). -/
theorem noTwoPairs (H : ContactBound 9 32) : NoTwoPairs := fun _ S => ⟨fun φ => twoEdges_false H S (labelled_of_iso φ)⟩

/-- **056h.**  Eleven bases that cover an uncolourable system: the graph of the centres is not a path of length three.  `H`: nine
disjoint bases without an external triangle have at most 30 contacts (057i). -/
theorem noPath (H : ContactBound 9 30) : NoPath := fun _ S => ⟨fun φ => path4_false_of privateRest H S (labelled_of_iso φ)⟩

/-- **No Kochen-Specker system of 29 rays has the bases of line 3 or of line 5.** -/
theorem noLines (H : ContactBound 9 30) : NoLines := fun x h h29 =>
  ⟨fun hc => by obtain ⟨S, _, L⟩ := labelled_line3 h h29 hc; exact path4_false_of privateRest H S L,
    fun hc => by obtain ⟨S, _, L⟩ := labelled_line5 h h29 hc; exact twoEdges_false (H.mono (by norm_num)) S L⟩

/-- **What remains**: the bases of an uncolourable system of 29 rays covered by exactly eleven bases are a copy of line 1, 2, 4, 6 or 7. -/
theorem five_lines (H : ContactBound 9 30) {V : Type} [Fintype V] (x : V → E) (S : Covered11 x) (h29 : Fintype.card V = 29) :
    ∃ i ∈ ({0, 1, 3, 5, 6} : Finset ℕ), FlatFits.IsCopyOf (bases (orthGraph x)) 29 (EndpointCaps.lines.getD i []) := by
  obtain ⟨i, hi, hc⟩ := AtMost36.classificationTheorem (orthGraph x) S.square S.flat h29 S.eleven
  obtain ⟨h1, h2⟩ := noLines H x S.ks h29
  refine ⟨i, ?_, hc⟩
  interval_cases i
  exacts [by decide, by decide, absurd hc h1, by decide, absurd hc h2, by decide, by decide]

/-- 057f gives `E ≤ 34` for both types. -/
theorem extra_le_34 (H : ContactBound 9 32) {V : Type} [Fintype V] (x : V → E) (S : Covered11 x)
    (h : Nonempty (centreGraph x ≃g twoEdges) ∨ Nonempty (centreGraph x ≃g path4)) : numExtra (orthGraph x) ≤ 34 := by
  rcases h with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  exacts [(labelled_of_iso φ).extra_le outer_twoEdges S H, (labelled_of_iso φ).extra_le outer_path4 S H]

/-- 057i gives `E ≤ 32` for both types. -/
theorem extra_le_32 (H : ContactBound 9 30) {V : Type} [Fintype V] (x : V → E) (S : Covered11 x)
    (h : Nonempty (centreGraph x ≃g twoEdges) ∨ Nonempty (centreGraph x ≃g path4)) : numExtra (orthGraph x) ≤ 32 := by
  rcases h with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  exacts [(labelled_of_iso φ).extra_le outer_twoEdges S H, (labelled_of_iso φ).extra_le outer_path4 S H]

end TwoMoreLines
