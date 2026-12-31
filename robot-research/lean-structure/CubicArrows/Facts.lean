import CubicArrows.Kernel

/-! # Kernel computations for `Examples.lean`, in a file without classical decidability -/

namespace CubicArrows.Examples

/-- The three bases of the tree. -/
def A₁ : Finset (Fin 41) := {8, 20, 36}
def B₁ : Finset (Fin 41) := {9, 0, 40}
def C₁ : Finset (Fin 41) := {39, 4, 10}
/-- The base above the target 32. -/
def D₁ : Finset (Fin 41) := {21, 3, 35}

theorem fact_card : (sets s41_tris).card = 22 := by decide +kernel
theorem fact_A : A₁ ∈ sets s41_tris := by decide +kernel
theorem fact_20 : ∃ t ∈ sets s41_tris, t ≠ A₁ ∧ t ≠ B₁ ∧ t ≠ C₁ ∧ 20 ∈ t := by decide +kernel
/-- The bases as a list of sets. -/
def listed (T : List (Fin 41 × Fin 41 × Fin 41)) : List (Finset (Fin 41)) := T.map fun t => {t.1, t.2.1, t.2.2}
theorem mem_listed {s : Finset (Fin 41)} : s ∈ sets s41_tris ↔ s ∈ listed s41_tris := by unfold sets listed; rw [List.mem_toFinset]

theorem comp_35 : ((listed s41_tris).all fun t => !decide (35 ∈ t) || decide (t = D₁)) = true := by decide +kernel
theorem fact_35 : ∀ t ∈ sets s41_tris, 35 ∈ t → t = D₁ := fun t ht h => by
  have := List.all_eq_true.1 comp_35 t (mem_listed.1 ht)
  simpa [h] using this

theorem comp_two : ((listed s41_tris).any (fun t => decide (20 ∈ t) && !decide (t = A₁)) &&
    (listed s41_tris).any fun t => decide (36 ∈ t) && !decide (t = A₁)) = true := by decide +kernel
theorem fact_two : ∀ a ∈ A₁, a ≠ 8 → ∃ t ∈ sets s41_tris, a ∈ t ∧ t ≠ A₁ := fun a ha h8 => by
  have h := comp_two
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨t, h1, h2, h3⟩, s, k1, k2, k3⟩ := h
  simp only [A₁, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  exacts [absurd rfl h8, ⟨t, mem_listed.2 h1, h2, h3⟩, ⟨s, mem_listed.2 k1, k2, k3⟩]

end CubicArrows.Examples
