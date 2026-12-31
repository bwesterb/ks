import TenDetermine.Main
import TenDetermine.CaseData
import EightPairs.Examples

/-! # A case of the search, refuted here: the hypothesis `NineSearch` is not empty talk -/

open OneCut EightPairs EightPairs.Examples

namespace TenDetermine.CaseExample

/-- Number of known rays in the example. -/
abbrev n : ℕ := 9

abbrev R : SimpleGraph (Fin n) := gr tX n 0
abbrev G : SimpleGraph (Fin (2 * 9)) := gr tX (2 * 9) n
abbrev mu : Fin (2 * 9) → Fin (2 * 9) := fn tM (2 * 9) (2 * 9)
abbrev h : Fin (2 * 9) → Fin n := fn tH n (2 * 9)

/-- The pairs with their normals: one of the three is 1. -/
def pairs3 : List (List ℕ) := (List.range (2 * 9)).map fun v => [n + v, n + tM.getD v 0, tH.getD v 0]

/-- Number of a vertex in the table. -/
def ix : Fin n ⊕ Fin (2 * 9) → ℕ
  | .inl a => a
  | .inr v => n + v

theorem rows : (∀ a b : Fin n, (tX.getD a 0).testBit b = true → R.Adj a b) ∧
    (∀ (a : Fin n) (v : Fin (2 * 9)), (tX.getD a 0).testBit (n + v) = true → h v = a) ∧
    (∀ (v : Fin (2 * 9)) (a : Fin n), (tX.getD (n + v) 0).testBit a = true → h v = a) ∧
    (∀ v w : Fin (2 * 9), (tX.getD (n + v) 0).testBit (n + w) = true → G.Adj v w) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem small : (∀ v : Fin (2 * 9), tM.getD v 0 = mu v ∧ tH.getD v 0 = h v) ∧
    ∀ l ∈ tris tX n, ∃ a b c : Fin n, l = [a.1, b.1, c.1] ∧ R.Adj a b ∧ R.Adj a c ∧ R.Adj b c := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem none_left : noHit (fun a => tX.getD a 0) (tris tX n ++ pairs3) 0 = true := by decide +kernel

/-- The whole graph has no colouring. -/
theorem blocked (c : Set (Fin n)) (hc : Colours R c) : ¬Represented G mu h c := by
  rintro ⟨T, iT, hT⟩
  obtain ⟨r1, r2, r3, r4⟩ := rows
  refine noHit_sound (T := {a | (∃ i ∈ c, a = i.1) ∨ ∃ v ∈ T, h v ∉ c ∧ a = n + v.1}) ?_ _ _ none_left (fun _ _ => Nat.zero_testBit _) fun l hl => ?_
  · rintro _ (⟨i, hi, rfl⟩ | ⟨v, hv, h1, rfl⟩) _ (⟨j, hj, rfl⟩ | ⟨w, hw, h2, rfl⟩) <;> refine Bool.eq_false_iff.2 fun e => ?_
    · exact hc.indep _ hi _ hj (r1 _ _ e)
    · exact h2 (r2 _ _ e ▸ hi)
    · exact h1 (r3 _ _ e ▸ hj)
    · exact iT _ hv _ hw (r4 _ _ e)
  · rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨a, b, d, rfl, h1, h2, h3⟩ := small.2 l hl
      rcases hc.hits a b d h1 h2 h3 with h | h | h
      exacts [⟨a, by simp, Or.inl ⟨a, h, rfl⟩⟩, ⟨b, by simp, Or.inl ⟨b, h, rfl⟩⟩, ⟨d, by simp, Or.inl ⟨d, h, rfl⟩⟩]
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
      have hv := List.mem_range.1 hv
      obtain ⟨e1, e2⟩ := small.1 ⟨v, hv⟩
      have nm : ∀ v : Fin (2 * 9), h (mu v) = h v := by decide +kernel
      by_cases hn : h ⟨v, hv⟩ ∈ c
      · exact ⟨tH.getD v 0, by simp, Or.inl ⟨_, hn, e2⟩⟩
      · rcases hT ⟨v, hv⟩ hn with ht | ht
        · exact ⟨n + v, by simp, Or.inr ⟨_, ht, hn, rfl⟩⟩
        · exact ⟨n + tM.getD v 0, by simp, Or.inr ⟨_, ht, by rw [nm]; exact hn, by rw [e1]⟩⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
theorem square' : ∀ a b, (joined R G h).Adj a b → ∀ c, (joined R G h).Adj b c → a ≠ c → ∀ d, (joined R G h).Adj c d → b ≠ d →
    ¬(joined R G h).Adj d a := by decide +kernel

theorem degree' : ∀ p, 3 ≤ (Finset.univ.filter fun q => (joined R G h).Adj p q).card := by decide +kernel

theorem ones : ∀ a : Fin n, tab tC a a = true ∧ (∀ b : Fin n, tab tC a b = true → ∀ c : Fin n, tab tC a c = true → ¬R.Adj b c) ∧
    ∀ b c : Fin n, R.Adj b c → ∀ d : Fin n, R.Adj b d → R.Adj c d → tab tC a b = true ∨ tab tC a c = true ∨ tab tC a d = true := by decide +kernel

theorem bases' : 2 ≤ (((tris tX n).take 2).map fun l => (l.map (Fin.ofNat n)).toFinset).toFinset.card ∧
    ∀ l ∈ (tris tX n).take 2, ∃ a b c : Fin n, R.Adj a b ∧ R.Adj a c ∧ R.Adj b c ∧ (l.map (Fin.ofNat n)).toFinset = {a, b, c} := by decide +kernel

theorem order' : ∀ i : Fin (2 * 9), (Finset.univ.filter fun u => u ≤ i ∧ G.Adj i u).card ^ 2 ≤ i.val ∧ ∀ j ≤ i,
    (Finset.univ.filter fun u => u ≤ i ∧ G.Adj i u).card ≤ (Finset.univ.filter fun u => u ≤ i ∧ G.Adj j u).card := by decide +kernel

theorem case : Case 9 R G mu h where
  tri := by decide +kernel
  adj := by decide +kernel
  inv := by decide +kernel
  normal := by decide +kernel
  square := fun a b c d h1 h2 h3 h4 h5 => square' a b h3 c h4 h1 d h5 h2
  degree := fun p => by rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]; exact degree' p
  bases := by
    refine Nat.add_le_add_left (n := 2) (bases'.1.trans ?_) 9
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun t ht => ?_) (Set.toFinite _)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 ht))
    obtain ⟨a, b, c, h1, h2, h3, e⟩ := bases'.2 l hl
    exact SimpleGraph.is3Clique_iff.2 ⟨a, b, c, h1, h2, h3, e⟩
  terminal := by
    have : ∀ a, (∃ b, R.Adj a b ∧ ∃ c, R.Adj a c ∧ R.Adj b c) ∨ ∃ v, h v = a := by decide +kernel
    exact fun a => (this a).imp_left fun ⟨b, h1, c, h2, h3⟩ => ⟨b, c, h1, h2, h3⟩
  one := fun a => ⟨{b | tab tC a b = true}, ⟨fun b hb c hc => (ones a).2.1 b hb c hc, fun b c d h1 h2 h3 => (ones a).2.2 b c h1 d h2 h3⟩, (ones a).1⟩
  blocked := blocked

/-- **The search has cases**: nine known rays and eighteen outside (one of the 86 candidates with 27 rays in the table of section 5). -/
theorem case_exists : InOrder G ∧ Built (core R) ∧ Case 9 R G mu h :=
  ⟨fun i => by simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]; exact order' i, built_core case.known_part.1, case⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
/-- **This case is refuted by 5 equations between signs.** -/
theorem case_refuted : ¬SignsFit (joined R G h) := by
  rintro ⟨s, sy, H⟩
  have e0 := (H (.inr 13) (.inl 7) (.inr 14) (.inr 3) (.inl 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e1 := (H (.inr 8) (.inl 7) (.inr 5) (.inr 4) (.inl 6) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e2 := (H (.inr 13) (.inl 7) (.inr 14) (.inr 3) (.inr 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e3 := (((H (.inr 8) (.inr 5) (.inl 7) (.inr 13) (.inr 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).1 (by decide +kernel)).2 (by decide +kernel)).2
  have e4 := (((H (.inl 6) (.inr 6) (.inr 7) (.inr 8) (.inr 13) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).1 (by decide +kernel)).2 (by decide +kernel)).2
  rw [sy (.inr 13) (.inr 4)] at e3
  rw [sy (.inr 8) (.inl 6)] at e4
  rw [sy (.inr 13) (.inl 6)] at e4
  rw [sy (.inr 8) (.inr 13)] at e4
  revert e0 e1 e2 e3 e4
  generalize s (.inr 3) (.inr 13) = b0
  generalize s (.inl 6) (.inr 13) = b1
  generalize s (.inr 3) (.inl 7) = b2
  generalize s (.inl 6) (.inl 7) = b3
  generalize s (.inr 4) (.inr 8) = b4
  generalize s (.inl 6) (.inr 8) = b5
  generalize s (.inr 4) (.inl 7) = b6
  generalize s (.inr 4) (.inr 13) = b7
  generalize s (.inr 13) (.inr 8) = b8
  revert b0 b1 b2 b3 b4 b5 b6 b7 b8
  decide +kernel

end TenDetermine.CaseExample
