import TenDetermine.Statement

/-! # The first generator reaches every graph without triangle and ring of four (any number of vertices) -/

open OneCut EightPairs

namespace TenDetermine

variable {W : Type} {G : SimpleGraph W}

/-- **`d` neighbours everywhere need `d² + 1` vertices** (no triangle, no ring of four): `1 + d + d (d - 1)`. -/
theorem two_steps [Fintype W] [Nonempty W] (sq : NoSquare G) (tr : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) {d : ℕ}
    (h4 : ∀ v, d ≤ {w | G.Adj v w}.ncard) : d ^ 2 + 1 ≤ Fintype.card W := by
  classical
  obtain ⟨v⟩ := ‹Nonempty W›
  let N : W → Finset W := fun v => Finset.univ.filter fun w => G.Adj v w
  have mN : ∀ {v w}, w ∈ N v ↔ G.Adj v w := fun {v w} => by simp [N]
  have cN : ∀ v, d ≤ (N v).card := fun v => by
    have := h4 v
    rwa [show {w | G.Adj v w} = (N v : Set W) by ext w; simp [N], Set.ncard_coe_finset] at this
  obtain ⟨A, hA, cA⟩ := Finset.exists_subset_card_eq (cN v)
  have dis : (A : Set W).PairwiseDisjoint fun a => (N a).erase v := fun a ha b hb hab => by
    refine Finset.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨z1, z2⟩ := Finset.mem_erase.1 hz
    exact sq a z b v hab z1 (mN.1 z2) (mN.1 (Finset.mem_erase.1 hz').2).symm (mN.1 (hA hb)).symm (mN.1 (hA ha))
  have c1 : d * (d - 1) ≤ (A.biUnion fun a => (N a).erase v).card := by
    rw [Finset.card_biUnion dis]
    have := Finset.card_nsmul_le_sum A (fun a => ((N a).erase v).card) (d - 1) fun a ha => by
      have := cN a
      rw [Finset.card_erase_of_mem (mN.2 (mN.1 (hA ha)).symm)]; omega
    rwa [cA, smul_eq_mul] at this
  have hv : v ∉ A := fun h => G.loopless.irrefl v (mN.1 (hA h))
  have d2 : Disjoint (insert v A) (A.biUnion fun a => (N a).erase v) := by
    refine Finset.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨a, ha, h'⟩ := Finset.mem_biUnion.1 hz'
    obtain ⟨z1, z2⟩ := Finset.mem_erase.1 h'
    exact tr v a z (mN.1 (hA ha)) (mN.1 z2) (mN.1 (hA ((Finset.mem_insert.1 hz).resolve_left z1))).symm
  have := Finset.card_le_univ (insert v A ∪ A.biUnion fun a => (N a).erase v)
  rw [Finset.card_union_of_disjoint d2, Finset.card_insert_of_notMem hv, cA] at this
  have e : d * (d - 1) + d = d ^ 2 := by
    rcases d with _ | d
    · rfl
    · simp only [Nat.add_sub_cancel]; ring
  omega

/-- **The list of outside graphs is complete**: any such graph can be labelled in the order of the first generator. -/
theorem exists_inOrder : ∀ (k : ℕ) (W : Type) [Fintype W] (G : SimpleGraph W), Fintype.card W = k → NoSquare G →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) → ∃ f : Fin k ≃ W, InOrder (G.comap f) := by
  intro k
  induction k with
  | zero => exact fun W _ G hW _ _ => ⟨(Fintype.equivFinOfCardEq hW).symm, fun i => i.elim0⟩
  | succ k ih =>
    intro W _ G hW sq tr
    classical
    have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨v, hv⟩ := Finite.exists_min fun v => {w | G.Adj v w}.ncard
    have h3 : {w | G.Adj v w}.ncard ^ 2 ≤ k := by
      have := two_steps sq tr hv
      omega
    obtain ⟨f, hf⟩ := ih {w // w ≠ v} (G.comap Subtype.val) (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hW]; rfl)
      (fun a b c d h1 h2 => sq a b c d (fun e => h1 (Subtype.ext e)) fun e => h2 (Subtype.ext e)) fun a b c => tr a b c
    let F : Fin (k + 1) ≃ W := finSuccEquivLast.trans ((Equiv.optionCongr f).trans (Equiv.optionSubtypeNe v))
    have Fl : F (Fin.last k) = v := by simp [F]
    have Fc : ∀ i : Fin k, F i.castSucc = f i := fun i => by simp [F]
    have all : ∀ j, {u | u ≤ Fin.last k ∧ (G.comap F).Adj j u}.ncard = {w | G.Adj (F j) w}.ncard := fun j => by
      rw [← Set.ncard_image_of_injective _ F.injective]
      congr 1; ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.le_last, true_and, SimpleGraph.comap_adj]
      exact ⟨by rintro ⟨u, h, rfl⟩; exact h, fun h => ⟨F.symm w, by simpa using h, by simp⟩⟩
    have old : ∀ i j : Fin k, {u | u ≤ i.castSucc ∧ (G.comap F).Adj j.castSucc u}.ncard =
        {u | u ≤ i ∧ ((G.comap Subtype.val).comap f).Adj j u}.ncard := fun i j => by
      rw [← Set.ncard_image_of_injective {u | u ≤ i ∧ _} (Fin.castSucc_injective k)]
      congr 1; ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (lt_of_le_of_lt h1 (Fin.castSucc_lt_last i)))
        exact ⟨u, ⟨Fin.castSucc_le_castSucc_iff.1 h1, by rwa [Fc, Fc] at h2⟩, rfl⟩
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
        exact ⟨Fin.castSucc_le_castSucc_iff.2 h1, by rwa [Fc, Fc]⟩
    refine ⟨F, fun i => ?_⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · refine ⟨by rw [old]; exact (hf i).1, fun j hj => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (lt_of_le_of_lt hj (Fin.castSucc_lt_last i)))
      rw [old, old]; exact (hf i).2 j (Fin.castSucc_le_castSucc_iff.1 hj)
    · rw [all, Fl]
      exact ⟨h3, fun j _ => by rw [all]; exact hv _⟩

end TenDetermine
