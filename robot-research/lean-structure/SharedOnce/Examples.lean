import SharedOnce.Main
import FlatBudget.Examples
import OddCycles.Examples

/-!
# Controls

* `charge_met`: the hypotheses of `ChargeTheorem` can be met, and the sum of the charges can be exactly 1.
* `odd_needed`: without the condition on odd cycles `ChargeTheorem` is false (three bases in a ring, all rays candidates, charge 0).
* `winner_met`: the hypotheses of (2), in the form `winner_position`, can be met (rays of Conway and Kochen, some of them twice).
* `thirtySix_uncolourable_needed`, `thirtyFive_uncolourable_needed`: false without "no colouring" (empty list).

No list of different rays that meets all hypotheses of the contact theorems is known to this file.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (Covered Shared through)

namespace SharedOnce.Examples

/-! ### The charge -/

/-- Two bases with one ray each, joined. -/
def T2 : Finset (Finset (Fin 2)) := {{0}, {1}}

lemma mem_T2 {A : Finset (Fin 2)} : A ∈ T2 ↔ ∃ v, A = {v} := by
  simp only [T2, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (h | h) <;> exact ⟨_, h⟩, by rintro ⟨v, rfl⟩; fin_cases v <;> simp⟩

lemma only_T2 {A : Finset (Fin 2)} (hA : A ∈ T2) {v : Fin 2} (h : v ∈ A) : A = {v} := by
  obtain ⟨u, rfl⟩ := mem_T2.1 hA; rw [Finset.mem_singleton.1 h]

/-- **The bound 1 for the sum of the charges is reached**; all hypotheses of the charge theorem hold. -/
theorem charge_met : (∀ t ∈ T2, (⊤ : SimpleGraph (Fin 2)).IsClique (t : Set (Fin 2))) ∧ FlatBudget.Linear T2 ∧ FlatBudget.Flat T2 ∧
    (∀ t ∈ T2, (t ∩ Finset.univ).card = 1 ∨ (t ∩ Finset.univ).card = 2) ∧
    (∀ k B v, OddCycles.IsOddCycle T2 k B v → ∃ i, v i ∉ (Finset.univ : Finset (Fin 2))) ∧ GraphUncolourable (⊤ : SimpleGraph (Fin 2)) T2 ∧
    ∑ v ∈ Finset.univ with Covered T2 v, twiceCharge (⊤ : SimpleGraph (Fin 2)) T2 Finset.univ v = 2 := by
  have cov : ∀ v, Covered T2 v := fun v => ⟨{v}, mem_T2.2 ⟨v, rfl⟩, by simp⟩
  have ns : ∀ v, ¬Shared T2 v := by
    rintro v ⟨s, hs, t, ht, n, vs, vt⟩; exact n ((only_T2 hs vs).trans (only_T2 ht vt).symm)
  refine ⟨fun t _ => fun _ _ _ _ h => h, (FlatBudget.flat_of_disjoint ns).1, (FlatBudget.flat_of_disjoint ns).2, fun t ht => ?_, fun k B v h => ?_,
    fun c hc => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := mem_T2.1 ht; left; simp
  · have h1 := only_T2 (h.mem 0) (h.left 0)
    have h2 := h.right 0
    rw [h1, Finset.mem_singleton] at h2
    have h3 := h.rays_inj h2
    have := h.one_lt
    have : Fact (1 < k) := ⟨this⟩
    simp at h3
  · by_cases h : (0 : Fin 2) ∈ c
    · refine ⟨{1}, mem_T2.2 ⟨1, rfl⟩, fun v hv h' => hc 0 h v h' ?_⟩
      rw [Finset.mem_singleton.1 hv]; simp
    · exact ⟨{0}, mem_T2.2 ⟨0, rfl⟩, fun v hv => by rwa [Finset.mem_singleton.1 hv]⟩
  · have one : ∀ v : Fin 2, twiceCharge (⊤ : SimpleGraph (Fin 2)) T2 Finset.univ v = 1 := by
      intro v
      have m : Marked T2 Finset.univ v := ⟨{v}, mem_T2.2 ⟨v, rfl⟩, by simp, fun w hw _ => Finset.mem_singleton.1 hw⟩
      unfold twiceCharge rivals
      rw [ite_eq_right (ns v), ite_eq_left m]
      have : (Finset.univ.filter fun w => (FlatBudget.extraGraph (⊤ : SimpleGraph (Fin 2)) T2).Adj v w) = Finset.univ.erase v := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        refine ⟨fun h => h.1.1.ne', fun h => ⟨⟨h.symm, fun A hA vA wA => h ?_⟩, cov v, cov w⟩⟩
        rw [only_T2 hA vA] at wA; exact Finset.mem_singleton.1 wA
      rw [this]; simp
    rw [Finset.filter_true_of_mem fun v _ => cov v, Finset.sum_congr rfl fun v _ => one v]; simp

lemma inter_two {α : Type} {d : DecidableEq α} {s t : Finset α} (h : ¬(s ∩ t).card ≤ 1) :
    ∃ a b, a ≠ b ∧ a ∈ s ∧ a ∈ t ∧ b ∈ s ∧ b ∈ t := by
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 (not_le.1 h)
  exact ⟨a, b, ab, (Finset.mem_inter.1 ha).1, (Finset.mem_inter.1 ha).2, (Finset.mem_inter.1 hb).1, (Finset.mem_inter.1 hb).2⟩

/-- Three bases of two rays in a ring. -/
def T3 : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {2, 0}}

/-- **The condition on odd cycles is needed**: three bases in a ring, all three rays candidates, charge 0. -/
theorem odd_needed : (∀ t ∈ T3, (⊤ : SimpleGraph (Fin 3)).IsClique (t : Set (Fin 3))) ∧ FlatBudget.Linear T3 ∧ FlatBudget.Flat T3 ∧
    (∀ t ∈ T3, (t ∩ Finset.univ).card = 1 ∨ (t ∩ Finset.univ).card = 2) ∧ GraphUncolourable (⊤ : SimpleGraph (Fin 3)) T3 ∧
    ∑ v ∈ Finset.univ with Covered T3 v, twiceCharge (⊤ : SimpleGraph (Fin 3)) T3 Finset.univ v = 0 := by
  have mem : ∀ {A}, A ∈ T3 ↔ A = {0, 1} ∨ A = {1, 2} ∨ A = {2, 0} := by simp [T3]
  have pair : ∀ v w : Fin 3, ∃ A ∈ T3, v ∈ A ∧ w ∈ A := by
    intro v w
    fin_cases v <;> fin_cases w <;> first
      | (refine ⟨{0, 1}, mem.2 (Or.inl rfl), ?_, ?_⟩ <;> decide)
      | (refine ⟨{1, 2}, mem.2 (Or.inr (Or.inl rfl)), ?_, ?_⟩ <;> decide)
      | (refine ⟨{2, 0}, mem.2 (Or.inr (Or.inr rfl)), ?_, ?_⟩ <;> decide)
  have c2 : ∀ A ∈ T3, A.card = 2 := by
    intro A hA; rcases mem.1 hA with rfl | rfl | rfl <;> exact Finset.card_pair (by decide)
  refine ⟨fun t _ => fun _ _ _ _ h => h, ?_, ?_, fun t ht => Or.inr (by rw [Finset.inter_univ]; exact c2 t ht), fun c hc => ?_, ?_⟩
  · intro s hs t ht n
    by_contra h
    obtain ⟨a, b, ab, as, at', bs, bt⟩ := inter_two h
    have e : ∀ {r : Finset (Fin 3)}, r ∈ T3 → a ∈ r → b ∈ r → ({a, b} : Finset (Fin 3)) = r := fun hr h1 h2 =>
      Finset.eq_of_subset_of_card_le (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2)) (by rw [c2 _ hr, Finset.card_pair ab])
    exact n ((e hs as bs).symm.trans (e ht at' bt))
  · intro v
    have : through T3 v ⊆ T3.erase {v + 1, v + 2} := by
      intro A hA
      obtain ⟨hA, vA⟩ := FlatBudget.mem_through.1 hA
      refine Finset.mem_erase.2 ⟨fun e => ?_, hA⟩
      rw [e] at vA; revert vA; fin_cases v <;> decide
    refine (Finset.card_le_card this).trans ?_
    have h : ({v + 1, v + 2} : Finset (Fin 3)) ∈ T3 := by
      fin_cases v
      · exact mem.2 (Or.inr (Or.inl (by decide)))
      · exact mem.2 (Or.inr (Or.inr (by decide)))
      · exact mem.2 (Or.inl (by decide))
    rw [Finset.card_erase_of_mem h]
    have := Finset.card_le_three (a := ({0, 1} : Finset (Fin 3))) (b := {1, 2}) (c := {2, 0})
    change T3.card - 1 ≤ 2
    have : T3.card ≤ 3 := this
    omega
  · have one : ∀ v w, v ∈ c → w ∈ c → v = w := fun v w hv hw => by
      by_contra n; exact hc v hv w hw n
    by_cases h0 : (0 : Fin 3) ∈ c
    · refine ⟨{1, 2}, mem.2 (Or.inr (Or.inl rfl)), fun v hv h => ?_⟩
      rw [← one 0 v h0 h] at hv; revert hv; decide
    by_cases h1 : (1 : Fin 3) ∈ c
    · refine ⟨{2, 0}, mem.2 (Or.inr (Or.inr rfl)), fun v hv h => ?_⟩
      rw [← one 1 v h1 h] at hv; revert hv; decide
    · refine ⟨{0, 1}, mem.2 (Or.inl rfl), fun v hv h => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact h0 h
      · exact h1 h
  · refine Finset.sum_eq_zero fun v _ => ?_
    have nm : ¬Marked T3 Finset.univ v := by
      rintro ⟨A, hA, vA, h⟩
      have : A ⊆ {v} := fun w hw => Finset.mem_singleton.2 (h w hw (Finset.mem_univ _))
      have := Finset.card_le_card this
      rw [c2 A hA] at this; simp at this
    have r : rivals (⊤ : SimpleGraph (Fin 3)) T3 Finset.univ v = 0 := by
      unfold rivals
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ h
      obtain ⟨A, hA, vA, wA⟩ := pair v w
      exact h.1.2 A hA vA wA
    unfold twiceCharge
    simp [r, nm]

/-! ### The inequality of the winners -/

theorem winner_met : ∃ (V : Type) (_ : Fintype V) (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), TakeOver.Position G x ∧
    (∀ t ∈ T, G.IsNClique 3 t) ∧ FlatBudget.Linear T ∧ FlatBudget.Flat T ∧ GraphUncolourable G T ∧ 10 ^ 7 + 129284 * crowd G T ≤
      311048 * (FlatBudget.numExtra G T + FlatBudget.numPairs T) + 79420 * min (numEnds G T) (room T) := by
  obtain ⟨V, i, x, G, T, h1, h2, h3, h4, h5, -⟩ := FlatBudget.Examples.budget_met
  exact ⟨V, i, x, G, T, h1, h2, h3, h4, h5, winner_position h1 h2 h3 h4 h5⟩

/-! ### The contacts -/

/-- **"No colouring" is needed**: the empty list. -/
theorem thirtySix_uncolourable_needed : ¬∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x →
    (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → FlatBudget.Flat T → (T.biUnion id).card ≤ 30 → OneException.Bipartite T →
    36 ≤ TwoAverages.numContacts x T := by
  intro h
  let x : Empty → E := fun v => v.elim
  have := h x ∅ ⟨fun v => v.elim, fun v => v.elim⟩ (OddCycles.Examples.bases_empty x) (fun v => v.elim) (Nat.zero_le _)
    ⟨fun _ => true, fun A hA => absurd hA (Finset.notMem_empty A)⟩
  rw [OddCycles.Examples.no_contacts] at this
  omega

/-- The same for the bound 35. -/
theorem thirtyFive_uncolourable_needed : ¬∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x →
    (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → FlatBudget.Flat T → (T.biUnion id).card ≤ 31 → 3 * T.card ≤ (T.biUnion id).card + 13 →
    35 ≤ TwoAverages.numContacts x T := by
  intro h
  let x : Empty → E := fun v => v.elim
  have := h x ∅ ⟨fun v => v.elim, fun v => v.elim⟩ (OddCycles.Examples.bases_empty x) (fun v => v.elim) (Nat.zero_le _) (Nat.zero_le _)
  rw [OddCycles.Examples.no_contacts] at this
  omega

end SharedOnce.Examples
