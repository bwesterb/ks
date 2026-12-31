import SharedPair.Main

/-!
# Controls

No uncolourable list on at most 30 rays is known, so the hypotheses of `NoSharedPair` cannot be met by an example.
* `only_pair_met`: ten rays and four bases meet all of them except "uncolourable": two bases through `h`, two through `g`, `h` orthogonal
  to `g`, and no other extra end.  So `OnlyPair` can be met, and the statement is false without "uncolourable".
  (The 31 rays of Conway and Kochen, one ray too many, have three extra ends: `ThreeExtraEnds.Examples.ck_ends`.)
-/

open Classical
open TriangleRules Exchange Cutting TwoExtraEnds
open scoped InnerProductSpace

namespace SharedPair.Examples

/-- Ten integer vectors: `0` = h, `5` = g. -/
def q : Fin 10 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 3, 4], ![0, -4, 3], ![0, 5, 12], ![0, -12, 5],
  ![0, 1, 0], ![3, 0, 4], ![-4, 0, 3], ![5, 0, 12], ![-12, 0, 5]]

/-- The same as rays. -/
noncomputable def y (i : Fin 10) : E := WithLp.toLp 2 fun k => (q i k : ℝ)

/-- The four bases. -/
def four : Finset (Finset (Fin 10)) := {{0, 1, 2}, {0, 3, 4}, {5, 6, 7}, {5, 8, 9}}

theorem inner_y (i j : Fin 10) : ⟪y i, y j⟫_ℝ = ((∑ k, q i k * q j k : ℤ) : ℝ) := by
  simp [y, PiLp.inner_apply, mul_comm]

theorem orth_iff (i j : Fin 10) : ⟪y i, y j⟫_ℝ = 0 ↔ ∑ k, q i k * q j k = 0 := by rw [inner_y]; exact_mod_cast Iff.rfl

theorem rays : IsRays y where
  ne_zero := fun v e => by
    have h : ⟪y v, y v⟫_ℝ = 0 := by rw [e, inner_zero_left]
    rw [orth_iff] at h
    clear e; revert v; decide
  not_parallel := fun v w n r e => by
    have h : ∀ k, (q w k : ℝ) = r * q v k := fun k => by
      have := congrArg (fun z : E => z k) e
      simpa [y] using this
    have h2 : ∀ k l, q w k * q v l = q w l * q v k := fun k l => by
      have : (q w k : ℝ) * q v l = q w l * q v k := by rw [h k, h l]; ring
      exact_mod_cast this
    clear h e
    revert v w; decide

theorem bases : ∀ t ∈ four, IsBase y t := by
  intro t ht
  have : ∀ t ∈ four, t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ∑ k, q a k * q b k = 0 := by decide +kernel
  obtain ⟨h1, h2⟩ := this t ht
  exact ⟨fun a ha b hb n => ⟨n, (orth_iff a b).2 (h2 a ha b hb n)⟩, h1⟩

theorem isEnd_iff (v w : Fin 10) : IsEnd y four v w ↔ ∃ A ∈ four, ∃ B ∈ four, A ≠ B ∧ v ∈ A ∧ v ∈ B ∧ (∃ C ∈ four, w ∈ C) ∧ ∑ k, q v k * q w k = 0 ∧ w ∉ A ∧ w ∉ B := by
  unfold IsEnd; simp only [orth_iff]

/-- **All hypotheses except "uncolourable" can be met.** -/
theorem only_pair_met : IsRays y ∧ (∀ t ∈ four, IsBase y t) ∧ (Partial.raysOf four).card ≤ 30 ∧ OnlyPair y four 0 5 := by
  refine ⟨rays, bases, (Finset.card_le_univ _).trans (by simp), by decide, ?_, ?_, fun a b => ?_⟩
  · unfold ThreeExtraEnds.Shared; decide
  · unfold ThreeExtraEnds.Shared; decide
  · rw [isEnd_iff]; revert a b; decide +kernel

/-- **"Uncolourable" is needed** in `NoSharedPair`. -/
theorem needs_uncolourable : ¬SevenCaps.Uncolourable y four := fun h => by
  obtain ⟨e1, e2, e3, e4⟩ := only_pair_met
  obtain ⟨t, ht, h2⟩ := h {1, 3, 5} fun a ha b hb n e => by
    rw [orth_iff] at e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> revert n e <;> decide
  simp only [four, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact h2 1 (by decide) (by simp)
  · exact h2 3 (by decide) (by simp)
  · exact h2 5 (by decide) (by simp)
  · exact h2 5 (by decide) (by simp)

end SharedPair.Examples
