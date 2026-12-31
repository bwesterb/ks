import EightPattern.Reduction

/-!
# From the finite hypothesis to the theorem

`excluded_of`: if every full table except `shown8` has a certificate, then no family of bases has such a table.
-/

namespace EightPattern
open AlmostAllContacts

/-- A number with given digits in base 8. -/
lemma digits (n : ℕ) : ∀ f : ℕ → ℕ, (∀ k, f k < 8) → ∃ t < 8 ^ n, ∀ k < n, t / 8 ^ k % 8 = f k := by
  induction n with
  | zero => exact fun f _ => ⟨0, by norm_num, fun k hk => by omega⟩
  | succ n ih =>
    intro f hf
    obtain ⟨t, ht, h⟩ := ih (fun k => f (k + 1)) fun k => hf _
    have h0 := hf 0
    refine ⟨f 0 + 8 * t, by rw [pow_succ]; omega, fun k hk => ?_⟩
    cases k with
    | zero => simp only [pow_zero, Nat.div_one]; omega
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, show (f 0 + 8 * t) / 8 = t by omega]
      exact h k (by omega)

lemma dg_eq (t i j : ℕ) : dg t i j = t / 8 ^ (9 * i + j) % 8 := by
  show Nat.shiftRight t (3 * (9 * i + j)) % 8 = _
  have : Nat.shiftRight t (3 * (9 * i + j)) = t >>> (3 * (9 * i + j)) := rfl
  rw [this, Nat.shiftRight_eq_div_pow, pow_mul]; norm_num

/-- A number for every table. -/
lemma table (f : ℕ → ℕ → ℕ) (hf : ∀ i j, f i j < 8) : ∃ t < 8 ^ 72, ∀ i j, i < 8 → j < 8 → dg t i j = f i j := by
  obtain ⟨t, ht, h⟩ := digits 72 (fun k => f (k / 9) (k % 9)) fun k => hf _ _
  refine ⟨t, ht, fun i j hi hj => ?_⟩
  rw [dg_eq, h _ (by omega), show (9 * i + j) / 9 = i by omega, show (9 * i + j) % 9 = j by omega]

lemma hz_two : ∀ i j : Fin 8, dg (hz 2) i j = 0 ∨ dg (hz 2) i j = 4 := by decide +kernel

/-- **The finite hypothesis excludes the table with only the three missing contacts.** -/
theorem excluded_of (H : EveryTableClosed) : Excluded := by
  intro sl hx hM hE
  obtain ⟨t, ht, h⟩ := table (fun i j => if sl i j ≤ 3 then sl i j + 1 else 1) fun i j => by split_ifs <;> omega
  have le : ∀ i j : Fin 8, i ≠ j → sl i j ≤ 3 := fun i j hij => hx.1.le i.2 j.2 fun e => hij (Fin.ext e)
  have h' : ∀ i j : Fin 8, i ≠ j → dg t i j = sl i j + 1 := fun i j hij => by rw [h i j i.2 j.2, if_pos (le i j hij)]
  have hF : FullTable t := by
    intro i j hij
    have h1 := le i j hij
    rw [h' i j hij]
    refine ⟨by omega, by omega, fun h2 => hM i j i.2 j.2 (fun e => hij (Fin.ext e)) (by omega), fun h2 => ?_⟩
    rcases hE i j i.2 j.2 (fun e => hij (Fin.ext e)) with h3 | h3
    · have h4 : dg (hz 2) i j = 0 := h3
      omega
    · have h4 : dg (hz 2) i j = sl i j + 1 := h3
      omega
  have hS : ¬IsShown (fun i j => dg t i j - 1) := by
    rintro ⟨σ, τ, h1, h2, h3⟩
    refine hx.2.2 ⟨σ, τ, h1, h2, fun i j hij => ?_⟩
    rw [← h3 i j hij]
    have := h' ⟨σ i, h1 i i.2⟩ ⟨σ j, h1 j j.2⟩ fun e => hij (Fin.ext (h2 i j i.2 j.2 (congrArg Fin.val e)))
    simp only at this
    simp only [rel, this, Nat.add_sub_cancel]
  have hE' : Ext 8 t sl := fun i j hi hj hij => Or.inr (h' ⟨i, hi⟩ ⟨j, hj⟩ fun e => hij (congrArg Fin.val e))
  obtain ⟨w, hw⟩ := H t ht hF hS
  obtain ⟨G, W⟩ := world_of_real hx.1
  rcases hw with hw | hw
  · exact certOK_sound (by norm_num) W hE' hw
  · exact strictOK_sound (by norm_num) W hE' hw

end EightPattern
