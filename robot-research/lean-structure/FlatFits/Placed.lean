import FlatFits.Runs

/-!
# Which listed systems have a placement?  Results of the kernel computations in `Runs.lean`
-/

open TriangleRules SimpleGraph

namespace FlatFits

/-- **All listed flat systems on 29 rays with 11, 12 or 13 bases except line 92 have a faithful
placement** (math-model 022): 7 + 53 + 425 systems. -/
theorem placed_29 : ∀ ts ∈ flat11 ++ flat12 ++ flat13a ++ flat13b,
    Flat (triples 29 ts) ∧ ∃ x : Fin 29 → E, Faithful x (triples 29 ts) := by
  intro ts h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact checkAll_sound run11 ts h
  · exact checkAll_pieces 20 3 (by norm_num) (by decide +kernel) run12 ts h
  · exact checkAll_pieces 20 5 (by norm_num) (by decide +kernel) run13a ts h
  · exact checkAll_pieces 20 17 (by norm_num) (by decide +kernel) run13b ts h

/-- **Line 92 of `flat13.txt` has no placement** (math-model 022), further right angles allowed. -/
theorem line92 : Flat (triples 29 flat13line92) ∧
    ∀ x : Fin 29 → E, ¬Places x (triples 29 flat13line92) := checkObs_sound run92

/-- **21 flat systems with 14 bases on 29 rays have no placement.** -/
theorem bad14_29 : bad29.length = 21 ∧ ∀ ts ∈ bad29,
    Flat (triples 29 ts) ∧ ∀ x : Fin 29 → E, ¬Places x (triples 29 ts) :=
  ⟨by decide +kernel, checkObsAll_sound runBad29⟩

/-- **7 flat systems with 14 bases on 30 rays have no placement.** -/
theorem bad14_30 : bad30.length = 7 ∧ ∀ ts ∈ bad30,
    Flat (triples 30 ts) ∧ ∀ x : Fin 30 → E, ¬Places x (triples 30 ts) :=
  ⟨by decide +kernel, checkObsAll_sound runBad30⟩

/-- **97 cores have a faithful placement in whole numbers** (math-model 022). -/
theorem placed_cores : cores.length = 97 ∧ ∀ c ∈ cores, ∃ _ : NeZero c.1,
    Flat (triples c.1 c.2.1) ∧ ∃ x : Fin c.1 → E, Faithful x (triples c.1 c.2.1) := by
  refine ⟨by decide +kernel, fun c hc => ?_⟩
  have run := List.all_eq_true.1 runCores c hc
  rw [Bool.and_eq_true, Nat.ble_eq] at run
  have : NeZero c.1 := ⟨by omega⟩
  exact ⟨inferInstance, checkOne_sound run.2⟩

/-- **The last core**, `K₄` with every edge subdivided: faithful placement over `ℚ(√11)`. -/
theorem placed_root : Flat (triples 18 rootCore) ∧
    ∃ x : Fin 18 → E, Faithful x (triples 18 rootCore) := by
  have h := runRoot
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hn, hf, hc⟩ := h
  have ht : checkTriples 18 rootCore = true := by
    rw [← hn]; simp only [check, Bool.and_eq_true] at hc; exact hc.1.2
  refine ⟨checkFlat_sound ht hf, ?_⟩
  have key : ∀ {n : ℕ} [NeZero n], rootPos.length = n →
      ∃ x : Fin n → E, Faithful x (triples n rootCore) := by
    intro n _ e; subst e; exact ⟨_, check_sound rootReads hc⟩
  exact key hn

/-- One system for each `w = 1, …, 13`. -/
theorem placed_columns : ∀ c ∈ columns, ∃ _ : NeZero c.1,
    Flat (triples c.1 c.2.1) ∧ ∃ x : Fin c.1 → E, Faithful x (triples c.1 c.2.1) := by
  intro c hc
  have run := List.all_eq_true.1 runColumns c hc
  rw [Bool.and_eq_true, Nat.ble_eq] at run
  have : NeZero c.1 := ⟨by omega⟩
  exact ⟨inferInstance, checkOne_sound run.2⟩

end FlatFits
