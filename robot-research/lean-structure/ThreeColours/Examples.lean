import ThreeColours.Main

/-! Controls. -/

open TriangleRules
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

/-- **Coverage is needed**: thirteen real rays without a proper three-colouring. -/
theorem coverage_needed : ∃ x : Fin 13 → E, RealRays x ∧ ¬(orthGraph x).Colorable 3 := by
  obtain ⟨h, _⟩ := polesFail
  refine ⟨_, realRays_rv (by decide +kernel) (by decide +kernel), h⟩

/-- **16 is sharp**: the statement for 17 is false. -/
theorem sixteen_sharp : ¬∀ (V : Type) [Fintype V] (x : V → E), RealRays x → Covered (orthGraph x) → Fintype.card V ≤ 17 → (orthGraph x).Colorable 3 := fun h => by
  obtain ⟨h1, h2, h3, _⟩ := allChoices ![0, 0, 0, 0]
  exact h3 (h _ _ h1 h2 (by simp))

/-- A real family is an instance of what the searches list: a list that forgets it is refuted. -/
theorem survivor_of {n : ℕ} {L : List (List ℕ)} (h : Survivors n L) {x : Fin n → E} (hx : RealRays x) (hc : Covered (orthGraph x)) (h3 : ¬(orthGraph x).Colorable 3) : L ≠ [] := by
  rintro rfl
  obtain ⟨g, hg, _⟩ := h _ (noSquare hx) hc h3 ⟨_, cosSystem hx⟩
  simp at hg

/-- **The hypotheses for 17 and 18 say something**: with the empty list they are false. -/
theorem lists_needed : ¬Survivors 17 [] ∧ ¬Survivors 18 [] := by
  obtain ⟨h1, h2, h3, _⟩ := allChoices ![0, 0, 0, 0]
  refine ⟨fun h => survivor_of h h1 h2 h3 rfl, fun h => ?_⟩
  obtain ⟨x, hx, e⟩ := thirtyFive.2.2.2 0 (by decide)
  obtain ⟨k1, k2⟩ := kept_fail 0 (by decide)
  exact survivor_of h hx (e ▸ covered_of k1) (e ▸ not_colorable k2) rfl

/-- **The hypothesis has true instances**: through three vertices it holds. -/
theorem survivors_small : ∀ n ≤ 3, Survivors n [] := fun n hn G _ _ h3 _ => (h3 ((SimpleGraph.colorable_of_fintype G).mono (by simpa using hn))).elim

/-- **The searches print more than the real families** and do not decide everything: row 72 is printed, but no real family has this graph. -/
theorem row72_only_equations : ¬∃ x : Fin 18 → E, RealRays x ∧ orthGraph x = maskGraph 18 (row 72) := by
  rintro ⟨x, hx, e⟩
  exact no_row72 hx (e ▸ SimpleGraph.Iso.refl)

/-- **The exception is real**: on the special system every KS colouring selects two of the five marks. -/
theorem exception_real : RealRays special ∧ Exception special badMarks ∧ ∀ c, IsColouring (orthGraph special) c → 2 ≤ badMarks.countP (· ∈ c) :=
  ⟨shape_real _, ⟨id, LinearIsometryEquiv.refl ℝ E, Function.injective_id, fun i => ⟨1, by simp⟩, by simp⟩, fun _ hc => special_blocks hc⟩

/-- **3/8 is not enough** for the special system. -/
theorem special_not_three_eighths : ¬Spread (orthGraph special) (3 / 8) := fun h => by have := sharp _ h; norm_num at this

end ThreeColours
