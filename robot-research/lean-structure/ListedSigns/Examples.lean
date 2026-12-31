import ListedSigns.Statement

/-!
# Controls

`example_family`: the bases of the first graph of the list on 30 points are of the kind `HighFamily`,
so the hypothesis `Complete` says something, and `not_complete_nil`: it is false for the empty list.
-/

namespace ListedSigns

open EvenBases

def triples : List (List (Fin 30)) := [[0, 3, 4], [0, 6, 8], [0, 11, 14], [0, 17, 19], [1, 3, 21], [1, 5, 7], [1, 9, 12], [1, 15, 18], [2, 4, 23], [2, 5, 20], [2, 10, 16], [2, 13, 22], [6, 7, 24], [8, 9, 10], [11, 12, 13], [14, 15, 16], [17, 18, 25], [19, 20, 27], [21, 22, 26], [23, 24, 28], [25, 26, 29], [27, 28, 29]]

def family : Finset (Finset (Fin 30)) := (triples.map List.toFinset).toFinset

/-- The same right angles, quick to compute. -/
def near (a b : Fin 30) : Bool := a != b && triples.any fun t => t.contains a && t.contains b

theorem near_iff (a b : Fin 30) : near a b = true ↔ (frameGraph family).Adj a b := by
  simp [near, frameGraph, family]

theorem one_of {l : List (Fin 30)} (h : l.length ≤ 1) {c d : Fin 30} (hc : c ∈ l) (hd : d ∈ l) : c = d := by
  match l, h with
  | [], _ => exact absurd hc List.not_mem_nil
  | [z], _ => rw [List.mem_singleton] at hc hd; rw [hc, hd]
  | _ :: _ :: _, h => simp at h

theorem square_near : ∀ a b : Fin 30, a ≠ b → ∀ c d : Fin 30, near a c = true → near b c = true → near a d = true → near b d = true → c = d := by
  have h : ∀ a b : Fin 30, a ≠ b → ((List.finRange 30).filter fun c => near a c && near b c).length ≤ 1 := by decide +kernel
  intro a b ab c d h1 h2 h3 h4
  have hc : c ∈ (List.finRange 30).filter fun c => near a c && near b c := by simp [h1, h2]
  have hd : d ∈ (List.finRange 30).filter fun c => near a c && near b c := by simp [h3, h4]
  exact one_of (h a b ab) hc hd

theorem mult_eq : ∀ v, mult family v = if v.val < 3 then 4 else 2 := by decide +kernel

theorem mem_family {t : Finset (Fin 30)} (h : t ∈ family) : ∃ l ∈ triples, l.toFinset = t := by
  unfold family at h
  rw [List.mem_toFinset, List.mem_map] at h; exact h

theorem apart_low : ∀ t ∈ family, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → ¬(v.val < 3 ∧ w.val < 3) := by
  have h : ∀ l ∈ triples, ∀ v ∈ l, ∀ w ∈ l, v ≠ w → ¬(v.val < 3 ∧ w.val < 3) := by decide +kernel
  intro t ht v hv w hw
  obtain ⟨l, hl, rfl⟩ := mem_family ht
  exact h l hl v (List.mem_toFinset.1 hv) w (List.mem_toFinset.1 hw)

theorem mult_four {v : Fin 30} : mult family v = 4 ↔ v.val < 3 := by rw [mult_eq]; split_ifs with h <;> simp [h]

theorem four_eq : numFour family = 3 := by
  unfold numFour
  rw [Finset.filter_congr fun v _ => mult_four]; decide +kernel

theorem example_family : HighFamily 30 3 family where
  three t ht := by
    have h : ∀ l ∈ triples, l.toFinset.card = 3 := by decide +kernel
    obtain ⟨l, hl, rfl⟩ := mem_family ht
    exact h l hl
  card := by decide +kernel
  points := by decide +kernel
  mult v _ := by rw [mult_eq]; split_ifs <;> simp
  four := four_eq
  apart t ht v hv w hw vw h := apart_low t ht v hv w hw vw ⟨mult_four.1 h.1, mult_four.1 h.2⟩
  square a b c d ab cd h := cd (square_near a b ab c d ((near_iff _ _).2 h.1) ((near_iff _ _).2 h.2.1) ((near_iff _ _).2 h.2.2.1) ((near_iff _ _).2 h.2.2.2))

/-- **The empty list is not complete.** -/
theorem not_complete_nil : ¬Complete 30 3 73 [] := fun h => by
  obtain ⟨l, hl, _⟩ := h (Fin 30) family example_family
  exact List.not_mem_nil hl

end ListedSigns
