import TwoPrimePentagons.Main

/-!
# Each of the twelve rows occurs (math-model 110f, section 4)
-/

open PrimeClearing

namespace TwoPrimePentagons

/-- Representatives, in the order of `rows`. -/
def models : List (List (ℚ × ℚ × ℚ)) := [
  [(0, 0, 1), (0, 1, 0), (-2, 0, 1), (-1/3, -2/3, -2/3), (-2, 1, 0)],
  [(0, 0, 1), (1, -2, 0), (2, 1, 1), (-1/5, 7/5, -1), (7/5, 1/5, 0)],
  [(0, 0, 1), (1, -1, 0), (2/3, 2/3, 1/3), (-1/3, 2/3, -2/3), (2, 1, 0)],
  [(0, 0, 1), (1, -1, 0), (5/3, 5/3, 2/3), (-6/5, 8/5, -1), (4/5, 3/5, 0)],
  [(0, 1, -2), (1, 0, 0), (0, -3/5, -4/5), (-1, -4/5, 3/5), (1, -2, -1)],
  [(0, 1, -2), (1, 0, 0), (0, -1, -1), (-4/3, -1/3, 1/3), (1/9, -8/9, -4/9)],
  [(0, 1, -1), (1, 0, 0), (0, -1, -2), (-5/3, -4/3, 2/3), (2/3, -5/3, -5/3)],
  [(0, 1, -1), (0, 1, 1), (2, 1, -1), (1, -2, 0), (2, 1, 1)],
  [(0, 1, -1), (1, -1, -1), (-1, 0, -1), (-1, 0, 1), (-1, -1, -1)],
  [(1, -2, -1), (0, 1, -2), (1, 0, 0), (0, 0, 1), (2, 1, 0)],
  [(1, -2, -1), (1, 0, 1), (-4/9, -7/9, 4/9), (-19/15, 8/15, -1/3), (-3/5, -4/5, 1)],
  [(1, -1, -1), (0, 1, -1), (1, 0, 0), (0, 0, 1), (1, 1, 0)]]

/-- The vector with the given coordinates. -/
def vec (l : List (ℚ × ℚ × ℚ)) (i : Fin 5) : Q3 := ![(l.getD i 0).1, (l.getD i 0).2.1, (l.getD i 0).2.2]
/-- The label at a position of a row. -/
def lab (r : List (ℤ × ℚ)) (i : Fin 5) : ℤ := (r.getD i 0).1

/-- Everything to be checked for one row. -/
def Fits (r : List (ℤ × ℚ)) (l : List (ℚ × ℚ × ℚ)) : Prop :=
  (∀ i, dq (vec l i) (vec l i) = lab r i) ∧ (∀ i, lab r i = 1 ∨ lab r i = 2 ∨ lab r i = 3 ∨ lab r i = 5 ∨ lab r i = 6) ∧ (∀ i k, (vec l i k).den ∣ 15 ^ 4) ∧ (∀ i, dq (vec l i) (vec l (i + 1)) = 0) ∧
    (∀ i j, i ≠ j → dq (vec l i) (vec l j) ^ 2 ≠ dq (vec l i) (vec l i) * dq (vec l j) (vec l j)) ∧
    ∀ i : Fin 5, dq (vec l (i + 4)) (vec l (i + 1)) ^ 2 = (r.getD i 0).2 * (dq (vec l (i + 4)) (vec l (i + 4)) * dq (vec l (i + 1)) (vec l (i + 1)))
instance (r : List (ℤ × ℚ)) (l : List (ℚ × ℚ × ℚ)) : Decidable (Fits r l) := by unfold Fits; infer_instance

theorem fits : ∀ p ∈ rows.zip models, Fits p.1 p.2 := by decide +kernel
theorem same_length : rows.length = models.length := by decide

/-- **Each row occurs.** -/
theorem occurs : ∀ r ∈ rows, ∃ (x : Fin 5 → Q3) (L : Fin 5 → ℤ), Pentagon x L ∧ ∀ i : Fin 5, (L i, tt x i) = r.getD i 0 := by
  intro r hr
  obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.1 hr
  have hz : n < (rows.zip models).length := by rw [List.length_zip, ← same_length]; omega
  have h := fits _ (List.getElem_mem hz)
  rw [List.getElem_zip] at h
  simp only [e] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨_, _, ⟨h1, h2, fun q hq q3 q5 i k d => ?_, h4, fun i j ij c e => h5 i j ij ?_⟩, fun i => Prod.ext rfl ?_⟩
  · have := hq.dvd_of_dvd_pow (d.trans (h3 i k))
    rw [show 15 = 3 * 5 by norm_num] at this
    rcases hq.dvd_mul.1 this with a | a
    exacts [q3 ((Nat.prime_dvd_prime_iff_eq hq p3).1 a), q5 ((Nat.prime_dvd_prime_iff_eq hq p5).1 a)]
  · rw [e]; unfold dq; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · have pos : ∀ i, dq (vec _ i) (vec _ i) ≠ 0 := fun i => by rw [h1]; have := h2 i; exact_mod_cast (by omega : lab r i ≠ 0)
    change dq _ _ ^ 2 / _ = _
    rw [div_eq_iff (mul_ne_zero (pos _) (pos _))]; exact h6 i
end TwoPrimePentagons
