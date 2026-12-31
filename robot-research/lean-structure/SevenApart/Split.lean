import SevenApart.Residual

/-! # Splitting the search with six forced rays into 56 parts (the first four rows) -/

namespace SevenApart

/-- All pairs (earlier, later) as new states. -/
def extP (st : List Row) : List Row → List (List Row)
  | [] => []
  | b :: l => l.map (fun a => row2 (st.length + 1) a b :: st) ++ extP st l

/-- All states with one more row. -/
def ext (st : List Row) : List (List Row) :=
  (row0 (st.length + 1) :: st) :: (st.map (fun a => row1 (st.length + 1) a :: st) ++ extP st st)

def level : ℕ → List (List Row)
  | 0 => [[]]
  | n + 1 => (level n).flatMap ext

theorem go_ext {P : Par} {n : ℕ} {st : List Row} (h : ∀ st' ∈ ext st, go P n st' = true) : go P (n + 1) st = true := by
  have pairs : ∀ l : List Row, (∀ st' ∈ extP st l, go P n st' = true) → allP (fun a b => go P n (row2 (st.length + 1) a b :: st)) l = true := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      intro h
      rw [allP, Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun a ha => h _ ?_, ih fun st' h' => h st' ?_⟩
      · rw [extP, List.mem_append]; exact Or.inl (List.mem_map.2 ⟨a, ha, rfl⟩)
      · rw [extP, List.mem_append]; exact Or.inr h'
  rw [go, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨h _ List.mem_cons_self, fun a ha => h _ ?_⟩, pairs st fun st' h' => h st' ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨a, ha, rfl⟩)))
  · exact List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr h'))

theorem go_level {P : Par} (d n : ℕ) (h : ∀ st ∈ level d, go P n st = true) : go P (n + d) [] = true := by
  induction d generalizing n with
  | zero => exact h _ (by simp [level])
  | succ d ih =>
    rw [show n + (d + 1) = n + 1 + d by omega]
    refine ih (n + 1) fun st hst => go_ext fun st' h' => h st' ?_
    rw [level, List.mem_flatMap]; exact ⟨st, hst, h'⟩

theorem level_length : (level 4).length = 56 := by decide +kernel

def part (i : ℕ) : Bool := go (par 6) 2 ((level 4).getD i [])

end SevenApart
