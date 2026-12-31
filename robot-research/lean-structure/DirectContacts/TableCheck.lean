import DirectContacts.Table

/-! # The kernel computation of the table -/

namespace DirectContacts.Table

set_option maxRecDepth 100000

/-- **The table of the text.** -/
theorem table1 : row [0, 0, 1, 1, 2, 3] = (288, 72, 0) := by decide +kernel

theorem table2 : row [0, 0, 0, 1, 2, 3] = (108, 18, 0) := by decide +kernel

/-! The same for every other order of the missing labels in `types`. -/

theorem table3 : row [0, 1, 1, 1, 2, 3] = (108, 18, 0) := by decide +kernel
theorem table4 : row [0, 1, 2, 2, 2, 3] = (108, 18, 0) := by decide +kernel
theorem table5 : row [0, 1, 2, 3, 3, 3] = (108, 18, 0) := by decide +kernel
theorem table6 : row [0, 0, 1, 2, 2, 3] = (288, 72, 0) := by decide +kernel
theorem table7 : row [0, 0, 1, 2, 3, 3] = (288, 72, 0) := by decide +kernel
theorem table8 : row [0, 1, 1, 2, 2, 3] = (288, 72, 0) := by decide +kernel
theorem table9 : row [0, 1, 1, 2, 3, 3] = (288, 72, 0) := by decide +kernel
theorem table10 : row [0, 1, 2, 2, 3, 3] = (288, 72, 0) := by decide +kernel

/-- For every order of the missing labels in `types` nothing passes. -/
theorem table_all {ms : List ℕ} (h : ms ∈ types) : (row ms).2.2 = 0 := by
  simp only [types, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [table2]
  · rw [table3]
  · rw [table4]
  · rw [table5]
  · rw [table1]
  · rw [table6]
  · rw [table7]
  · rw [table8]
  · rw [table9]
  · rw [table10]

/-- Every pattern has a cycle of direct contacts or a set of slots that turns for ever. -/
theorem refuted {ms : List ℕ} (h : ms ∈ types) {p0 : ℕ × ℕ} (hp : p0 ∈ pairsL) {D E : List Edge} (hq : (D, E) ∈ all ms p0) :
    cyclic D = true ∨ ∃ o < 3, turning ms (D ++ E) o = true := by
  by_contra! hn
  have h1 := table_all h
  have m : (D, E) ∈ ((pairsL.flatMap (all ms)).filter fun q => !cyclic q.1).filter fun q => !(List.range 3).any (turning ms (q.1 ++ q.2)) := by
    refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨p0, hp, hq⟩, by simpa using hn.1⟩, ?_⟩
    simpa using fun o ho => hn.2 o ho
  have := List.length_pos_of_mem m
  exact absurd (show _ = 0 from h1) (by unfold row; exact this.ne')

theorem types_complete : ∀ a b : Fin 4, a ≤ b → ∀ c, b ≤ c → ∀ d, c ≤ d → ∀ e, d ≤ e → ∀ g, e ≤ g →
    (∀ m : Fin 4, m = a ∨ m = b ∨ m = c ∨ m = d ∨ m = e ∨ m = g) → [a.1, b.1, c.1, d.1, e.1, g.1] ∈ types := by decide +kernel

/-! ### Every actual choice of the paths is in the list of patterns -/

/-- The contacts of the entry `q`, for given paths. -/
def edges (c1 : ℕ → ℕ → Edge) (c2 : ℕ → ℕ → Edge × Edge) (q : ℕ × ℕ × Bool) : List Edge := if q.2.2 then [(c2 q.1 q.2.1).1, (c2 q.1 q.2.1).2] else [c1 q.1 q.2.1]

theorem mem_patterns {ms : List ℕ} {c1 : ℕ → ℕ → Edge} {c2 : ℕ → ℕ → Edge × Edge} : ∀ (r : List (ℕ × ℕ × Bool)) (D E : List Edge),
    (∀ q ∈ r, if q.2.2 then c2 q.1 q.2.1 ∈ rows2 ms q.1 q.2.1 else c1 q.1 q.2.1 ∈ rows ms q.1 q.2.1) →
    r.Pairwise (fun q q' => ∀ e ∈ edges c1 c2 q, ∀ e' ∈ edges c1 c2 q', clash e' e = false) →
    (∀ q ∈ r, ∀ e ∈ edges c1 c2 q, ∀ e' ∈ D ++ E, clash e e' = false) →
    ∃ D' E', (D', E') ∈ patterns ms r D E ∧ (∀ e ∈ D', e ∈ D ∨ ∃ q ∈ r, q.2.2 = false ∧ e ∈ edges c1 c2 q) ∧
      ∀ e ∈ E', e ∈ E ∨ ∃ q ∈ r, e ∈ edges c1 c2 q := by
  intro r
  induction r with
  | nil => intro D E _ _ _; exact ⟨D, E, by simp [patterns], fun e h => Or.inl h, fun e h => Or.inl h⟩
  | cons q r ih =>
    obtain ⟨a, b, fl⟩ := q
    intro D E h1 h2 h3
    rw [List.pairwise_cons] at h2
    have m1 := h1 _ List.mem_cons_self
    have m3 := h3 _ List.mem_cons_self
    have h1' := fun q hq => h1 q (List.mem_cons_of_mem _ hq)
    cases fl with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at m1
      have ed : edges c1 c2 (a, b, false) = [c1 a b] := rfl
      obtain ⟨D', E', g1, g2, g3⟩ := ih (c1 a b :: D) E h1' h2.2 (fun q hq e he e' he' => by
        rcases List.mem_cons.1 (List.cons_append ▸ he') with rfl | he'
        · exact h2.1 q hq _ (by rw [ed]; simp) e he
        · exact h3 q (List.mem_cons_of_mem _ hq) e he e' he')
      refine ⟨D', E', ?_, fun e he => ?_, fun e he => ?_⟩
      · rw [patterns, List.mem_flatMap]
        refine ⟨_, m1, ?_⟩
        rw [ite_eq_right]
        · exact g1
        · rw [List.any_eq_true]; rintro ⟨e', he', c⟩
          rw [m3 _ (by rw [ed]; simp) e' he'] at c; exact absurd c (by decide)
      · rcases g2 e he with h | ⟨q, hq, h⟩
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr ⟨_, List.mem_cons_self, rfl, by rw [ed]; simp⟩
          · exact Or.inl h
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩
      · rcases g3 e he with h | ⟨q, hq, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩
    | true =>
      simp only [ite_true] at m1
      have ed : edges c1 c2 (a, b, true) = [(c2 a b).1, (c2 a b).2] := rfl
      obtain ⟨D', E', g1, g2, g3⟩ := ih D ((c2 a b).1 :: (c2 a b).2 :: E) h1' h2.2 (fun q hq e he e' he' => by
        have : e' ∈ D ++ E ∨ e' ∈ edges c1 c2 (a, b, true) := by
          rw [ed]; simp only [List.mem_append, List.mem_cons] at he' ⊢; tauto
        rcases this with h | h
        · exact h3 q (List.mem_cons_of_mem _ hq) e he e' h
        · exact h2.1 q hq _ h e he)
      refine ⟨D', E', ?_, fun e he => ?_, fun e he => ?_⟩
      · rw [patterns, List.mem_flatMap]
        refine ⟨_, m1, ?_⟩
        rw [ite_eq_right]
        · exact g1
        · rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
          rintro (⟨e', he', c⟩ | ⟨e', he', c⟩) <;> rw [m3 _ (by rw [ed]; simp) e' he'] at c <;> exact absurd c (by decide)
      · rcases g2 e he with h | ⟨q, hq, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩
      · rcases g3 e he with h | ⟨q, hq, h⟩
        · simp only [List.mem_cons] at h
          rcases h with rfl | rfl | h
          · exact Or.inr ⟨_, List.mem_cons_self, by rw [ed]; simp⟩
          · exact Or.inr ⟨_, List.mem_cons_self, by rw [ed]; simp⟩
          · exact Or.inl h
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩

end DirectContacts.Table
