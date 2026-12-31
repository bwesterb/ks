import SplitSlots.Main

/-! # Finite graphs given by a table: how the controls are checked by the kernel -/

namespace SplitSlots.Check

open NoFourfold (NoSquare)

variable {n m : ℕ}

/-- The graph of a table of pairs. -/
def gr (l : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a, b) ∈ l ∨ (b, a) ∈ l)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (l : List (Fin n × Fin n)) : DecidableRel (gr l).Adj := fun a b => by unfold gr; infer_instance

/-- No choice of one member per listed set, pairwise not joined, extends `one`. -/
def stuck {V : Type} (adj : V → V → Bool) : List (List V) → List V → Bool
  | [], _ => false
  | t :: ts, one => t.all fun a => (one.any fun b => adj b a) || stuck adj ts (a :: one)

theorem stuck_sound {V : Type} {adj : V → V → Bool} {S : Set V} (hS : ∀ a ∈ S, ∀ b ∈ S, adj a b = false) (ts : List (List V)) :
    ∀ one : List V, stuck adj ts one = true → (∀ a ∈ one, a ∈ S) → ∃ t ∈ ts, ∀ a ∈ t, a ∉ S := by
  induction ts with
  | nil => intro one h; simp [stuck] at h
  | cons t ts ih =>
    intro one h ho
    by_cases ht : ∀ a ∈ t, a ∉ S
    · exact ⟨t, List.mem_cons_self, ht⟩
    · push Not at ht
      obtain ⟨a, at', aS⟩ := ht
      simp only [stuck, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at h
      rcases h a at' with ⟨b, hb, e⟩ | e
      · rw [hS b (ho b hb) a aS] at e; exact absurd e (by simp)
      · obtain ⟨t', h1, h2⟩ := ih (a :: one) e (by
          intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact aS
          · exact ho b hb)
        exact ⟨t', List.mem_cons_of_mem _ h1, h2⟩

/-- No colouring with `x` at one. -/
theorem no_colouring {ι V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {T : ι → Finset V} {x : V} (ts : List (List V))
    (hts : ∀ t ∈ ts, ∃ i, ∀ a ∈ T i, a ∈ t) (h : stuck (fun a b => decide (G.Adj a b)) ts [x] = true) : ¬∃ S, ColouringAt G T x S := by
  rintro ⟨S, S1, S2, S3⟩
  obtain ⟨t, ht, hno⟩ := stuck_sound (S := S) (fun a ha b hb => by simpa using S1 a ha b hb) ts [x] h (by simpa using S2)
  obtain ⟨i, hi⟩ := hts t ht
  obtain ⟨a, ha, -⟩ := S3 i
  exact hno a (hi a ha.1) ha.2

end SplitSlots.Check
