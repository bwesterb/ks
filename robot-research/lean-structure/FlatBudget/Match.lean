import Mathlib

/-!
# Ten vertices of degree three (math-model 015, "A remaining cubic component")

Eleven vertices, no triangle, no ring of four, one vertex `r` of degree three, and neighbours of
vertices of degree three have degree three.  Then exactly ten vertices have degree three and they can be
matched along edges.  (The ten form the Petersen graph; only the matching is needed.)

Proof of the text: `r`, its three neighbours `S`, their six further neighbours `U`; the eleventh vertex
has another degree, by parity; the graph on `U` is a ring of six.  Two neighbours `a, b` in `U` are
matched to their parents, the third parent to `r`, the remaining four along the ring.
-/

namespace FlatBudget

open Classical

variable {W : Type*} [Fintype W] {H : SimpleGraph W}

theorem matching (hc : Fintype.card W = 11)
    (h3 : ∀ a b, H.Adj a b → H.degree a = 3 → H.degree b = 3)
    (tri : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj c a → False)
    (sq : ∀ a b c d, H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → a = c ∨ b = d)
    {r : W} (hr : H.degree r = 3) :
    ∃ p q : Fin 5 → W, (∀ i, H.Adj (p i) (q i)) ∧
      (∀ s, H.degree s = 3 ↔ ∃ i, s = p i ∨ s = q i) ∧
      (∀ i j, p i = p j ∨ q i = q j ∨ p i = q j → i = j) ∧
      ∃ o, H.degree o ≠ 3 ∧ ∀ s, H.degree s ≠ 3 → s = o := by
  set S := H.neighborFinset r with hS
  have mS : ∀ t, t ∈ S ↔ H.Adj r t := fun t => by simp [hS]
  have cS : S.card = 3 := hr
  set U := S.biUnion fun t => (H.neighborFinset t).erase r with hU
  have mU : ∀ u, u ∈ U ↔ ∃ t, H.Adj r t ∧ u ≠ r ∧ H.Adj t u := fun u => by simp [hU, mS]
  have dS : ∀ t, H.Adj r t → H.degree t = 3 := fun t h => h3 r t h hr
  have dU : ∀ u ∈ U, H.degree u = 3 := fun u hu => by
    obtain ⟨t, h1, -, h2⟩ := (mU u).1 hu; exact h3 t u h2 (dS t h1)
  have cU : U.card = 6 := by
    rw [hU, Finset.card_biUnion]
    · refine (Finset.sum_congr rfl (g := fun _ => 2) fun t ht => ?_).trans (by simp [cS])
      have ht := (mS t).1 ht
      rw [Finset.card_erase_of_mem (by simpa using ht.symm), H.card_neighborFinset_eq_degree, dS t ht]
    · intro s hs t ht hst
      refine Finset.disjoint_left.2 fun u h1 h2 => ?_
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at h1 h2
      rcases sq r s u t ((mS s).1 hs) h1.2 h2.2.symm ((mS t).1 ht).symm with h | h
      · exact h1.1 h.symm
      · exact hst h
  have SU : Disjoint S U := Finset.disjoint_left.2 fun u h1 h2 => by
    obtain ⟨t, h3, -, h4⟩ := (mU u).1 h2
    exact tri r t u h3 h4 ((mS u).1 h1).symm
  set Ten := insert r (S ∪ U) with hTen
  have rS : r ∉ S ∪ U := by
    rw [Finset.mem_union, mS, mU]
    rintro (h | ⟨t, -, h, -⟩)
    · exact H.irrefl h
    · exact h rfl
  have cT : Ten.card = 10 := by
    rw [hTen, Finset.card_insert_of_notMem rS, Finset.card_union_of_disjoint SU, cS, cU]
  have dT : ∀ s ∈ Ten, H.degree s = 3 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hr
    · rcases Finset.mem_union.1 hs with h | h
      · exact dS s ((mS s).1 h)
      · exact dU s h
  -- the eleventh vertex
  obtain ⟨o, ho⟩ := Finset.card_eq_one.1 (show Tenᶜ.card = 1 by rw [Finset.card_compl, hc, cT])
  have mo : ∀ s, s ∉ Ten ↔ s = o := fun s => by rw [← Finset.mem_compl, ho, Finset.mem_singleton]
  have do' : H.degree o ≠ 3 := by
    intro h
    have all : ∀ s, H.degree s = 3 := fun s => by
      by_cases hs : s ∈ Ten
      · exact dT s hs
      · rw [(mo s).1 hs]; exact h
    have := H.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl fun s _ => all s, Finset.sum_const, Finset.card_univ, hc] at this
    simp only [smul_eq_mul] at this; omega
  have deg3 : ∀ s, H.degree s = 3 ↔ s ∈ Ten :=
    fun s => ⟨fun h => by by_contra hs; exact do' ((mo s).1 hs ▸ h), dT s⟩
  -- inside `U` every vertex has two neighbours
  have two : ∀ u ∈ U, ∃ t y z, H.Adj r t ∧ H.Adj t u ∧ y ≠ z ∧ y ∈ U ∧ z ∈ U ∧ H.Adj u y ∧ H.Adj u z ∧
      ∀ w ∈ U, H.Adj u w → w = y ∨ w = z := by
    intro u hu
    obtain ⟨t, h1, h2, h4⟩ := (mU u).1 hu
    obtain ⟨y, z, hyz, h5⟩ := Finset.card_eq_two.1 (show ((H.neighborFinset u).erase t).card = 2 by
      rw [Finset.card_erase_of_mem (by simpa using h4.symm), H.card_neighborFinset_eq_degree, dU u hu])
    have m : ∀ w, w = y ∨ w = z ↔ w ≠ t ∧ H.Adj u w := fun w => by
      rw [← SimpleGraph.mem_neighborFinset, ← Finset.mem_erase, h5]; simp
    have inU : ∀ w, w ≠ t → H.Adj u w → w ∈ U := by
      intro w hwt huw
      have h6 := (deg3 w).1 (h3 u w huw (dU u hu))
      rcases Finset.mem_insert.1 h6 with rfl | h6
      · exact (tri w t u h1 h4 huw).elim
      · rcases Finset.mem_union.1 h6 with h6 | h6
        · rcases sq r t u w h1 h4 huw ((mS w).1 h6).symm with h | h
          · exact (h2 h.symm).elim
          · exact (hwt h.symm).elim
        · exact h6
    obtain ⟨y1, y2⟩ := (m y).1 (Or.inl rfl)
    obtain ⟨z1, z2⟩ := (m z).1 (Or.inr rfl)
    refine ⟨t, y, z, h1, h4, hyz, inU y y1 y2, inU z z1 z2, y2, z2, fun w hw huw => (m w).2 ⟨?_, huw⟩⟩
    rintro rfl
    exact Finset.disjoint_left.1 SU ((mS w).2 h1) hw
  have other : ∀ u ∈ U, ∀ y ∈ U, H.Adj u y → ∃ z, z ≠ y ∧ z ∈ U ∧ H.Adj u z ∧
      ∀ w ∈ U, H.Adj u w → w = y ∨ w = z := by
    intro u hu y hy huy
    obtain ⟨-, a, b, -, -, hab, ha, hb, h1, h2, h⟩ := two u hu
    rcases h y hy huy with rfl | rfl
    · exact ⟨b, hab.symm, hb, h2, h⟩
    · exact ⟨a, hab, ha, h1, fun w hw h' => (h w hw h').symm⟩
  -- the ring of six
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  obtain ⟨ta, b, g, rta, ata, hbg, hb, hg, ab, ag, Na⟩ := two a ha
  obtain ⟨tb, -, -, rtb, btb, -⟩ := two b hb
  obtain ⟨c, hca, hcU, bc, Nb⟩ := other b hb a ha ab.symm
  obtain ⟨e, hea, heU, ge, Ng⟩ := other g hg a ha ag.symm
  have cg : c ≠ g := by rintro rfl; exact tri a b c ab bc ag.symm
  have eb : e ≠ b := by rintro rfl; exact tri a g e ag ge ab.symm
  have ce : c ≠ e := by
    rintro rfl
    rcases sq a b c g ab bc ge.symm ag.symm with h | h
    · exact hca h.symm
    · exact hbg h
  have c5 : ({a, b, g, c, e} : Finset W).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair ce]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨cg.symm, ge.ne⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbg, bc.ne, eb.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ab.ne, ag.ne, hca.symm, hea.symm⟩
  have s5 : ({a, b, g, c, e} : Finset W) ⊆ U := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨f, hf⟩ := Finset.card_eq_one.1 (show (U \ {a, b, g, c, e}).card = 1 by
    rw [Finset.card_sdiff_of_subset s5, cU, c5])
  have mf : ∀ w, w ∈ U ∧ ¬(w = a ∨ w = b ∨ w = g ∨ w = c ∨ w = e) ↔ w = f := fun w => by
    have : w ∈ U \ {a, b, g, c, e} ↔ w ∈ ({f} : Finset W) := by rw [hf]
    simpa using this
  obtain ⟨fU, nf⟩ := (mf f).2 rfl
  push Not at nf
  obtain ⟨fa, fb, fg, fc, fe⟩ := nf
  obtain ⟨-, y, z, -, -, hyz, hy, hz, fy, fz, -⟩ := two f fU
  have in2 : ∀ w ∈ U, H.Adj f w → w = c ∨ w = e := by
    intro w hw h
    by_contra hn
    push Not at hn
    rcases eq_or_ne w a with rfl | h1
    · rcases Na f fU h.symm with h | h
      · exact fb h
      · exact fg h
    rcases eq_or_ne w b with rfl | h2
    · rcases Nb f fU h.symm with h | h
      · exact fa h
      · exact fc h
    rcases eq_or_ne w g with rfl | h4
    · rcases Ng f fU h.symm with h | h
      · exact fa h
      · exact fe h
    exact h.ne ((mf w).1 ⟨hw, by tauto⟩).symm
  have cf : H.Adj c f := by
    rcases in2 y hy fy with rfl | rfl
    · exact fy.symm
    · rcases in2 z hz fz with rfl | rfl
      · exact fz.symm
      · exact (hyz rfl).elim
  -- the third parent
  have tab : ta ≠ tb := by rintro rfl; exact tri ta a b ata ab btb.symm
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (show ((S.erase ta).erase tb).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨tab.symm, (mS tb).2 rtb⟩),
      Finset.card_erase_of_mem ((mS ta).2 rta), cS])
  have mt : ∀ w, w ≠ tb ∧ w ≠ ta ∧ H.Adj r w ↔ w = t := fun w => by
    have : w ∈ (S.erase ta).erase tb ↔ w ∈ ({t} : Finset W) := by rw [ht]
    simpa [mS] using this
  have rt := ((mt t).2 rfl).2.2
  let p : Fin 5 → W := ![r, ta, tb, c, g]
  let q : Fin 5 → W := ![t, a, b, f, e]
  have sur : ∀ s ∈ Ten, ∃ i, s = p i ∨ s = q i := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ⟨0, Or.inl rfl⟩
    rcases Finset.mem_union.1 hs with h | h
    · by_cases h1 : s = ta
      · exact ⟨1, Or.inl h1⟩
      by_cases h2 : s = tb
      · exact ⟨2, Or.inl h2⟩
      exact ⟨0, Or.inr ((mt s).1 ⟨h2, h1, (mS s).1 h⟩)⟩
    · by_cases h1 : s = a ∨ s = b ∨ s = g ∨ s = c ∨ s = e
      · rcases h1 with h | h | h | h | h
        · exact ⟨1, Or.inr h⟩
        · exact ⟨2, Or.inr h⟩
        · exact ⟨4, Or.inl h⟩
        · exact ⟨3, Or.inl h⟩
        · exact ⟨4, Or.inr h⟩
      · exact ⟨3, Or.inr ((mf s).1 ⟨h, h1⟩)⟩
  have adj : ∀ i, H.Adj (p i) (q i) := by
    intro i; fin_cases i
    · exact rt
    · exact ata
    · exact btb
    · exact cf
    · exact ge
  have dp : H.degree (p 0) = 3 ∧ H.degree (p 1) = 3 ∧ H.degree (p 2) = 3 ∧ H.degree (p 3) = 3 ∧
      H.degree (p 4) = 3 := ⟨hr, dS _ rta, dS _ rtb, dU _ hcU, dU _ hg⟩
  have dpi : ∀ i, H.degree (p i) = 3 := by
    obtain ⟨h0, h1, h2, h4, h5⟩ := dp
    intro i; fin_cases i <;> assumption
  have inj : Function.Injective (Sum.elim p q) := by
    have h1 : Ten ⊆ Finset.univ.image (Sum.elim p q) := by
      intro s hs
      obtain ⟨i, h | h⟩ := sur s hs
      · exact Finset.mem_image.2 ⟨Sum.inl i, Finset.mem_univ _, h.symm⟩
      · exact Finset.mem_image.2 ⟨Sum.inr i, Finset.mem_univ _, h.symm⟩
    have h2 := Finset.card_le_card h1
    have h4 : (Finset.univ.image (Sum.elim p q)).card = (Finset.univ : Finset (Fin 5 ⊕ Fin 5)).card := by
      refine le_antisymm Finset.card_image_le ?_
      rw [cT] at h2; simpa using h2
    exact fun i j h => Finset.card_image_iff.1 h4 (Finset.mem_coe.2 (Finset.mem_univ i))
      (Finset.mem_coe.2 (Finset.mem_univ j)) h
  refine ⟨p, q, adj, fun s => ⟨fun h => sur s ((deg3 s).1 h), ?_⟩, ?_, o, do', fun s hs => ?_⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact dpi i
    · exact h3 _ _ (adj i) (dpi i)
  · rintro i j (h | h | h)
    · exact Sum.inl_injective (inj (a₁ := Sum.inl i) (a₂ := Sum.inl j) h)
    · exact Sum.inr_injective (inj (a₁ := Sum.inr i) (a₂ := Sum.inr j) h)
    · exact (Sum.inl_ne_inr (inj (a₁ := Sum.inl i) (a₂ := Sum.inr j) h)).elim
  · exact (mo s).1 fun h => hs (dT s h)

end FlatBudget
