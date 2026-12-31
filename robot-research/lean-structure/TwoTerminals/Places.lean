import TwoTerminals.Dag

/-!
# Fifteen places for five triangles
-/

open SevenApart (NoSquare)

namespace TwoTerminals

open Classical in
/-- Five different triangles, each with two available points, numbered such that those with exactly two come first. -/
theorem exists_places {W : Type} {G : SimpleGraph W} (hG : NoSquare G) (F : Finset (Finset W)) (hF : ∀ t ∈ F, G.IsNClique 3 t) (h5 : F.card = 5)
    (A : Set W) (hA : ∀ t ∈ F, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a ∈ A ∧ b ∈ A) :
    ∃ (P : ℕ → W) (t : ℕ → Finset W), Five G A {t ∈ F | ∃ a ∈ t, a ∉ A}.card P ∧ {t ∈ F | ∃ a ∈ t, a ∉ A}.card ≤ 5 ∧ (∀ i < 5, t i ∈ F) ∧
      (∀ s ∈ F, ∃ i < 5, t i = s) ∧ (∀ i < 5, ∀ j < 5, t i = t j → i = j) ∧ ∀ i < 5, ∀ w, w ∈ t i ↔ ∃ p < 15, p / 3 = i ∧ P p = w := by
  set F₁ := {t ∈ F | ∃ a ∈ t, a ∉ A} with hF₁
  set F₂ := {t ∈ F | ¬∃ a ∈ t, a ∉ A} with hF₂
  have card : F₁.card + F₂.card = 5 := by rw [hF₁, hF₂, Finset.card_filter_add_card_filter_not, h5]
  let L := F₁.toList ++ F₂.toList
  have Ll : L.length = 5 := by simp [L, card]
  have nd : L.Nodup := List.nodup_append'.2 ⟨F₁.nodup_toList, F₂.nodup_toList, fun a h1 h2 => by
    rw [Finset.mem_toList] at h1 h2
    exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2⟩
  have mL : ∀ s, s ∈ L ↔ s ∈ F := fun s => by
    simp only [L, List.mem_append, Finset.mem_toList, hF₁, hF₂, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun h => h.1) fun h => h.1, fun h => (Classical.em _).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩⟩
  let t : ℕ → Finset W := fun i => L.getD i ∅
  have tg : ∀ i (hi : i < 5), t i = L[i]'(by omega) := fun i hi => List.getD_eq_getElem _ _ (by omega)
  have tF : ∀ i < 5, t i ∈ F := fun i hi => by rw [tg i hi, ← mL]; exact List.getElem_mem _
  have ti : ∀ i < 5, ∀ j < 5, t i = t j → i = j := fun i hi j hj e => by
    rw [tg i hi, tg j hj] at e; exact (List.Nodup.getElem_inj_iff nd).1 e
  have ty : ∀ i < 5, (i < F₁.card ↔ ∃ a ∈ t i, a ∉ A) := fun i hi => by
    rw [tg i hi]
    constructor
    · intro h
      have : L[i]'(by omega) = F₁.toList[i]'(by simpa using h) := List.getElem_append_left _
      rw [this]
      have k : F₁.toList[i]'(by simpa using h) ∈ F₁ := Finset.mem_toList.1 (List.getElem_mem _)
      exact (Finset.mem_filter.1 k).2
    · intro h
      by_contra hn
      have : L[i]'(by omega) = F₂.toList[i - F₁.toList.length]'(by simp; omega) := List.getElem_append_right (by simp; omega)
      rw [this] at h
      have k : F₂.toList[i - F₁.toList.length]'(by simp; omega) ∈ F₂ := Finset.mem_toList.1 (List.getElem_mem _)
      exact (Finset.mem_filter.1 k).2 h
  have pts : ∀ i, ∃ a b c, i < 5 → a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t i = {a, b, c} ∧ a ∈ A ∧ b ∈ A := by
    intro i
    by_cases hi : i < 5
    · obtain ⟨a, ha, b, hb, hab, aA, bA⟩ := hA _ (tF i hi)
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show (((t i).erase a).erase b).card = 1 by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha, (hF _ (tF i hi)).card_eq])
      have hm : c ∈ ((t i).erase a).erase b := by rw [hc]; exact Finset.mem_singleton_self c
      simp only [Finset.mem_erase] at hm
      refine ⟨a, b, c, fun _ => ⟨hab, hm.2.1.symm, hm.1.symm, ?_, aA, bA⟩⟩
      rw [← hc, Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.insert_erase ha]
    · obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
      obtain ⟨a, -⟩ := hA s hs
      exact ⟨a, a, a, fun h => absurd h hi⟩
  choose a b c hp using pts
  let P : ℕ → W := fun p => if p % 3 = 0 then a (p / 3) else if p % 3 = 1 then b (p / 3) else c (p / 3)
  have P0 : ∀ i, P (3 * i) = a i := fun i => by simp [P]
  have P1 : ∀ i, P (3 * i + 1) = b i := fun i => by
    simp only [P, show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 1) / 3 = i by omega]; simp
  have P2 : ∀ i, P (3 * i + 2) = c i := fun i => by
    simp only [P, show (3 * i + 2) % 3 = 2 by omega, show (3 * i + 2) / 3 = i by omega]; simp
  have mem : ∀ i < 5, ∀ w, w ∈ t i ↔ ∃ p < 15, p / 3 = i ∧ P p = w := by
    intro i hi w
    obtain ⟨-, -, -, e, -⟩ := hp i hi
    rw [e]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨3 * i, by omega, by omega, P0 i⟩
      · exact ⟨3 * i + 1, by omega, by omega, P1 i⟩
      · exact ⟨3 * i + 2, by omega, by omega, P2 i⟩
    · rintro ⟨p, -, rfl, rfl⟩
      rcases (by omega : p = 3 * (p / 3) ∨ p = 3 * (p / 3) + 1 ∨ p = 3 * (p / 3) + 2) with h | h | h
      · left; rw [← P0, ← h]
      · right; left; rw [← P1, ← h]
      · right; right; rw [← P2, ← h]
  have pinj : ∀ p < 15, ∀ q < 15, p / 3 = q / 3 → p ≠ q → P p ≠ P q := by
    intro p hp' q hq h1 h2
    obtain ⟨n1, n2, n3, -⟩ := hp (p / 3) (by omega)
    rcases (by omega : p = 3 * (p / 3) ∨ p = 3 * (p / 3) + 1 ∨ p = 3 * (p / 3) + 2) with h | h | h <;>
      rcases (by omega : q = 3 * (p / 3) ∨ q = 3 * (p / 3) + 1 ∨ q = 3 * (p / 3) + 2) with h' | h' | h' <;> rw [h, h'] <;>
      simp only [P0, P1, P2]
    · omega
    · exact n1
    · exact n2
    · exact n1.symm
    · omega
    · exact n3
    · exact n2.symm
    · exact n3.symm
    · omega
  refine ⟨P, t, ⟨hG, fun p hp' q hq h1 h2 => ?_, fun p hp' => ?_, fun p hp1 p' hp2 q hq1 q' hq2 h1 h2 h3 h4 h5 h6 => ?_⟩, by omega, tF, ?_, ti, mem⟩
  · exact (hF _ (tF (p / 3) (by omega))).isClique ((mem _ (by omega) _).2 ⟨p, hp', rfl, rfl⟩) ((mem _ (by omega) _).2 ⟨q, hq, h1.symm, rfl⟩)
      (pinj p hp' q hq h1 h2)
  · have hi : p / 3 < 5 := by omega
    obtain ⟨-, -, -, e, aA, bA⟩ := hp (p / 3) hi
    have ty := ty (p / 3) hi
    rw [e] at ty
    rw [isUn, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
    · have : P p = a (p / 3) := by simp [P, h]
      rw [this, h]; simp [aA]
    · have : P p = b (p / 3) := by simp [P, h]
      rw [this, h]; simp [bA]
    · have : P p = c (p / 3) := by simp [P, h]
      rw [this, h, ty]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨w, rfl | rfl | rfl, hw⟩, -⟩
        · exact absurd aA hw
        · exact absurd bA hw
        · exact hw
      · exact fun h => ⟨⟨_, Or.inr (Or.inr rfl), h⟩, trivial⟩
  · refine pinj p hp1 p' hp2 h1 h2 (SevenApart.triangle_share hG (hF _ (tF (p / 3) (by omega))) (hF _ (tF (q / 3) (by omega)))
      (fun e => h4 (ti _ (by omega) _ (by omega) e)) ((mem _ (by omega) _).2 ⟨p, hp1, rfl, rfl⟩) ((mem _ (by omega) _).2 ⟨p', hp2, h1.symm, rfl⟩)
      ((mem _ (by omega) _).2 ⟨q, hq1, rfl, h5.symm⟩) ((mem _ (by omega) _).2 ⟨q', hq2, h3.symm, h6.symm⟩))
  · intro s hs
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((mL s).2 hs)
    exact ⟨i, by omega, by rw [tg i (by omega)]; exact e⟩

end TwoTerminals
