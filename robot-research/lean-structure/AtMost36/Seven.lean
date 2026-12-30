import AtMost36.Search
import EndPrices.Count
import AtMost37.Main

/-!
# Line 7 is "three loose bases and four bow-ties"

So `AtMost37` (math-model 026b) and `NoFourTies`, `CentreDegrees` (026g, 026e) apply to it.
-/

namespace AtMost36

open TriangleRules

def L7 : Fin 3 → Fin 3 → Fin 29 := ![![20, 21, 22], ![23, 24, 25], ![26, 27, 28]]
def W7 : Fin 4 → Fin 5 → Fin 29 := ![![0, 1, 2, 3, 4], ![5, 6, 7, 8, 9], ![10, 11, 12, 13, 14], ![15, 16, 17, 18, 19]]

theorem seven_bases : (∀ j, ({L7 j 0, L7 j 1, L7 j 2} : Finset (Fin 29)) ∈ FlatFits.triples 29 (EndpointCaps.lines.getD 6 [])) ∧
    (∀ i, ({W7 i 0, W7 i 1, W7 i 2} : Finset (Fin 29)) ∈ FlatFits.triples 29 (EndpointCaps.lines.getD 6 [])) ∧
    ∀ i, ({W7 i 0, W7 i 3, W7 i 4} : Finset (Fin 29)) ∈ FlatFits.triples 29 (EndpointCaps.lines.getD 6 []) := by
  decide +kernel

theorem seven_list : ∀ s ∈ EndpointCaps.lines.getD 6 [],
    (∃ j, ∀ v, v = Fin.ofNat 29 s.1 ∨ v = Fin.ofNat 29 s.2.1 ∨ v = Fin.ofNat 29 s.2.2 → ∃ a, v = L7 j a) ∨
    ∃ i h, ∀ v, v = Fin.ofNat 29 s.1 ∨ v = Fin.ofNat 29 s.2.1 ∨ v = Fin.ofNat 29 s.2.2 →
      ∃ a, BowTies.InHalf h a ∧ v = W7 i a := by
  decide +kernel

theorem seven_only : ∀ t ∈ FlatFits.triples 29 (EndpointCaps.lines.getD 6 []), (∃ j, ∀ v ∈ t, ∃ a, v = L7 j a) ∨
    ∃ i h, ∀ v ∈ t, ∃ a, BowTies.InHalf h a ∧ v = W7 i a := by
  intro t ht
  unfold FlatFits.triples at ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
  simpa only [Finset.mem_insert, Finset.mem_singleton] using seven_list s hs

theorem seven_apart : (∀ j k, j ≠ k → ∀ a b, L7 j a ≠ L7 k b) ∧ (∀ j i a b, L7 j a ≠ W7 i b) ∧
    (∀ i k, i ≠ k → ∀ a b, W7 i a ≠ W7 k b) ∧ (∀ i a b, W7 i a = W7 i b → a = b) ∧
    (∀ j a b, L7 j a = L7 j b → a = b) ∧ ∀ v, (∃ j a, v = L7 j a) ∨ ∃ i a, v = W7 i a := by
  decide +kernel

theorem isBase_of {V : Type} [Fintype V] {y : V → E} {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : ∃ t ∈ EndPrices.bases (orthGraph y), a ∈ t ∧ b ∈ t ∧ c ∈ t) : BowTies.IsBase y ![a, b, c] := by
  obtain ⟨t, ht, ha, hb, hc⟩ := h
  have o1 : BowTies.Orth y a b := (EndPrices.adj_of ht ha hb ab).2
  have o2 : BowTies.Orth y a c := (EndPrices.adj_of ht ha hc ac).2
  have o3 : BowTies.Orth y b c := (EndPrices.adj_of ht hb hc bc).2
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij | assumption | exact o1.symm | exact o2.symm | exact o3.symm

theorem seven_pieces {y : Fin 29 → E} (hy : BowTies.IsRays y)
    (hb : EndPrices.bases (orthGraph y) = FlatFits.triples 29 (EndpointCaps.lines.getD 6 [])) :
    ThreeLoose.Pieces y L7 W7 := by
  obtain ⟨b1, b2, b3⟩ := seven_bases
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := seven_apart
  have W : ∀ i a b, a ≠ b → W7 i a ≠ W7 i b := fun i a b h e => h (a4 i a b e)
  have L : ∀ i a b, a ≠ b → L7 i a ≠ L7 i b := fun i a b h e => h (a5 i a b e)
  refine ⟨fun j => ?_, fun i => ⟨fun a b e => a4 i a b e, ?_, ?_⟩, a1, a2, a3, a6, fun T hT => ?_⟩
  · have : L7 j = ![L7 j 0, L7 j 1, L7 j 2] := by funext a; fin_cases a <;> rfl
    rw [this]
    exact isBase_of (L _ _ _ (by decide)) (L _ _ _ (by decide)) (L _ _ _ (by decide)) ⟨_, hb ▸ b1 j, by simp, by simp, by simp⟩
  · exact isBase_of (W _ _ _ (by decide)) (W _ _ _ (by decide)) (W _ _ _ (by decide)) ⟨_, hb ▸ b2 i, by simp, by simp, by simp⟩
  · exact isBase_of (W _ _ _ (by decide)) (W _ _ _ (by decide)) (W _ _ _ (by decide)) ⟨_, hb ▸ b3 i, by simp, by simp, by simp⟩
  · have adj : ∀ i j, i ≠ j → (orthGraph y).Adj (T i) (T j) := fun i j hij =>
      ⟨fun e => hij (BowTies.IsBase.inj hy hT e), hT i j hij⟩
    have ht := EndPrices.base_of (adj 0 1 (by decide)) (adj 0 2 (by decide)) (adj 1 2 (by decide))
    have hm : ∀ a, T a ∈ ({T 0, T 1, T 2} : Finset (Fin 29)) := fun a => by fin_cases a <;> simp
    have : ({T 0, T 1, T 2} : Finset (Fin 29)) ∈ FlatFits.triples 29 (EndpointCaps.lines.getD 6 []) := by
      rw [← hb]; convert ht
    exact (seven_only _ this).imp (fun ⟨j, h⟩ => ⟨j, fun a => h _ (hm a)⟩)
      fun ⟨i, h, h'⟩ => ⟨i, h, fun a => h' _ (hm a)⟩

end AtMost36
