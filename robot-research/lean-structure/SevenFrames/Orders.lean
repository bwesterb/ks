import SevenFrames.Tables
import Mathlib.GroupTheory.Perm.Fin

/-!
# Orders of the bases and of the slots: finite combinatorics
-/

namespace SevenFrames

/-! ### Reordering -/

/-- How often `f` has the value `a`. -/
def cnt {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n → α) (a : α) : ℕ := (Finset.univ.filter fun k => f k = a).card

/-- Two families with the same numbers of values differ by a permutation. -/
theorem perm_of_cnt {n : ℕ} {α : Type*} [DecidableEq α] (f h : Fin n → α) (e : ∀ a, cnt f a = cnt h a) :
    ∃ π : Equiv.Perm (Fin n), ∀ k, f (π k) = h k := by
  have e' : ∀ a, Nonempty ({k // h k = a} ≃ {k // f k = a}) := fun a => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    have := (e a).symm
    unfold cnt at this
    convert this
  let E := fun a => (e' a).some
  refine ⟨(Equiv.sigmaFiberEquiv h).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv f)), fun k => ?_⟩
  exact (E (h k) ⟨k, rfl⟩).2

/-- The slots of a row can be numbered in the order of first use. -/
theorem first_use (f : ℕ → Fin 3) (i : ℕ) : ∃ τ : Equiv.Perm (Fin 3), τ.symm (f (if i = 0 then 1 else 0)) = 0 ∧
    ∀ j, j < 7 → j ≠ i → τ.symm (f j) = 2 → ∃ h < j, h ≠ i ∧ τ.symm (f h) = 1 := by
  classical
  have h3 : ∀ a b : Fin 3, a ≠ b → ∃ τ : Equiv.Perm (Fin 3), τ 0 = a ∧ τ 1 = b := by decide
  set a := f (if i = 0 then 1 else 0) with ha
  by_cases h : ∃ j, j ≠ i ∧ f j ≠ a
  · obtain ⟨h1, h2⟩ := Nat.find_spec h
    obtain ⟨τ, t0, t1⟩ := h3 a (f (Nat.find h)) (Ne.symm h2)
    refine ⟨τ, by rw [Equiv.symm_apply_eq, t0], fun j _ hj hj2 => ⟨Nat.find h, ?_, h1, by rw [Equiv.symm_apply_eq, t1]⟩⟩
    rw [Equiv.symm_apply_eq] at hj2
    have n0 : f j ≠ a := by rw [hj2, ← t0]; exact fun h => by simpa using τ.injective h
    have n1 : f j ≠ f (Nat.find h) := by rw [hj2, ← t1]; exact fun h => by simpa using τ.injective h
    exact lt_of_le_of_ne (Nat.find_min' h ⟨hj, n0⟩) (fun e => n1 (by rw [← e]))
  · push Not at h
    obtain ⟨b, hb⟩ : ∃ b : Fin 3, a ≠ b := (by decide : ∀ a : Fin 3, ∃ b, a ≠ b) a
    obtain ⟨τ, t0, -⟩ := h3 a b hb
    refine ⟨τ, by rw [Equiv.symm_apply_eq, t0], fun j _ hj hj2 => ?_⟩
    rw [h j hj, ← t0, Equiv.symm_apply_apply] at hj2
    exact absurd hj2 (by decide)

/-- The six rows for base 0 with their cases. -/
def rowsA : List (Pat × (Fin 6 → Fin 3)) :=
  [(A0, ![0, 0, 0, 0, 0, 0]), (A1, ![0, 0, 0, 0, 0, 1]), (A2, ![0, 0, 0, 0, 1, 1]), (A3, ![0, 0, 0, 0, 1, 2]),
    (A4, ![0, 0, 0, 1, 1, 1]), (A5, ![0, 0, 1, 1, 2, 2])]
def rowB : Fin 6 → Fin 3 := ![0, 0, 0, 1, 1, 2]
lemma cnt_perm {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n → α) (g : α ≃ α) (a : α) : cnt (fun k => g (f k)) (g a) = cnt f a := by
  unfold cnt; congr 1; ext k; simp

/-- A permutation from two tables. -/
def mk (n : ℕ) (f g : Fin n → Fin n) (h : ∀ k, g (f k) = k) (h' : ∀ k, f (g k) = k) : Equiv.Perm (Fin n) := ⟨f, g, h, h'⟩

/-- The six orders of the slots. -/
def perms3 : Fin 6 → Equiv.Perm (Fin 3) :=
  ![mk 3 ![0, 1, 2] ![0, 1, 2] (by decide) (by decide), mk 3 ![1, 0, 2] ![1, 0, 2] (by decide) (by decide),
    mk 3 ![2, 1, 0] ![2, 1, 0] (by decide) (by decide), mk 3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide),
    mk 3 ![1, 2, 0] ![2, 0, 1] (by decide) (by decide), mk 3 ![2, 0, 1] ![1, 2, 0] (by decide) (by decide)]

/-- The seven rows. -/
def rows7 : Fin 7 → Fin 6 → Fin 3 :=
  ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 2], ![0, 0, 0, 1, 1, 1], ![0, 0, 1, 1, 2, 2], rowB]

/-- Six contacts of a base: some order of the bases and the slots gives one of the seven rows. -/
theorem row_exists (f : Fin 6 → Fin 3) : ∃ (π : Equiv.Perm (Fin 6)) (ρ : Equiv.Perm (Fin 3)),
    ∃ r ∈ rowB :: rowsA.map Prod.snd, ∀ k, f (π k) = ρ (r k) := by
  have key1 : ∀ n0 < 7, ∀ n1 < 7 - n0, ∃ w ∈ tableA, w.1 = (n0, n1) := by decide +kernel
  have key2 : ∀ w ∈ tableA, ∀ a : Fin 3, ![w.1.1, w.1.2, 6 - w.1.1 - w.1.2] a = cnt (fun k => perms3 w.2.2 (rows7 w.2.1 k)) a := by
    decide +kernel
  have hs : cnt f 0 + cnt f 1 + cnt f 2 = 6 := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => by simp)
    rw [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  obtain ⟨w, hw, e⟩ := key1 (cnt f 0) (by omega) (cnt f 1) (by omega)
  have h := key2 w hw
  rw [e] at h
  obtain ⟨π, hπ⟩ := perm_of_cnt f (fun k => perms3 w.2.2 (rows7 w.2.1 k)) (fun a => by
    rw [← h a]; fin_cases a
    · rfl
    · rfl
    · show cnt f 2 = 6 - cnt f 0 - cnt f 1
      omega)
  refine ⟨π, perms3 w.2.2, rows7 w.2.1, ?_, hπ⟩
  generalize w.2.1 = i
  fin_cases i <;> simp [rows7, rowsA]

/-- The twelve orders of the bases that keep `rowB`. -/
def permsB : Fin 12 → Equiv.Perm (Fin 7) :=
  ![mk 7 ![0, 1, 2, 3, 4, 5, 6] ![0, 1, 2, 3, 4, 5, 6] (by decide) (by decide),
    mk 7 ![0, 1, 2, 3, 5, 4, 6] ![0, 1, 2, 3, 5, 4, 6] (by decide) (by decide),
    mk 7 ![0, 1, 3, 2, 4, 5, 6] ![0, 1, 3, 2, 4, 5, 6] (by decide) (by decide),
    mk 7 ![0, 1, 3, 2, 5, 4, 6] ![0, 1, 3, 2, 5, 4, 6] (by decide) (by decide),
    mk 7 ![0, 2, 1, 3, 4, 5, 6] ![0, 2, 1, 3, 4, 5, 6] (by decide) (by decide),
    mk 7 ![0, 2, 1, 3, 5, 4, 6] ![0, 2, 1, 3, 5, 4, 6] (by decide) (by decide),
    mk 7 ![0, 2, 3, 1, 4, 5, 6] ![0, 3, 1, 2, 4, 5, 6] (by decide) (by decide),
    mk 7 ![0, 2, 3, 1, 5, 4, 6] ![0, 3, 1, 2, 5, 4, 6] (by decide) (by decide),
    mk 7 ![0, 3, 1, 2, 4, 5, 6] ![0, 2, 3, 1, 4, 5, 6] (by decide) (by decide),
    mk 7 ![0, 3, 1, 2, 5, 4, 6] ![0, 2, 3, 1, 5, 4, 6] (by decide) (by decide),
    mk 7 ![0, 3, 2, 1, 4, 5, 6] ![0, 3, 2, 1, 4, 5, 6] (by decide) (by decide),
    mk 7 ![0, 3, 2, 1, 5, 4, 6] ![0, 3, 2, 1, 5, 4, 6] (by decide) (by decide)]

/-- The values of `e` on the bases `1, …, 5` in the case with the numbers `n`, `m`. -/
def flagB (n m : ℕ) (j : Fin 7) : Bool := decide (j.val ≤ n) || (decide (4 ≤ j.val) && decide (j.val ≤ 3 + m))

theorem flags5 : ∀ b1 b2 b3 b4 b5 : Bool, ∃ i : Fin 12, ∃ n : Fin 4, ∃ m : Fin 3, ∀ j : Fin 7, j ≠ 0 → j ≠ 6 →
    (![false, b1, b2, b3, b4, b5, false] : Fin 7 → Bool) (permsB i j) = flagB n m j := by
  decide +kernel

theorem permsB_ne : ∀ i, ∀ j : Fin 7, j ≠ 0 → j ≠ 6 → permsB i j ≠ 0 ∧ permsB i j ≠ 6 := by decide +kernel

theorem permsB_row : ∀ i, permsB i 0 = 0 ∧ permsB i 6 = 6 ∧ ∀ k : Fin 6, ∃ l : Fin 6, permsB i k.succ = l.succ ∧ rowB l = rowB k := by
  decide +kernel

/-- Some of the twelve orders sorts the flags. -/
theorem flags_exist (e : Fin 7 → Bool) : ∃ i : Fin 12, ∃ n : Fin 4, ∃ m : Fin 3, ∀ j : Fin 7, j ≠ 0 → j ≠ 6 →
    e (permsB i j) = flagB n m j := by
  obtain ⟨g, n, m, h⟩ := flags5 (e 1) (e 2) (e 3) (e 4) (e 5)
  refine ⟨g, n, m, fun j h0 h6 => ?_⟩
  rw [← h j h0 h6]
  obtain ⟨n0, n6⟩ := permsB_ne g j h0 h6
  generalize permsB g j = k at *
  fin_cases k <;> first | rfl | exact absurd rfl n0 | exact absurd rfl n6

/-- The two permutations that fix the slot 0. -/
def fix0 : Fin 2 → Equiv.Perm (Fin 3) :=
  ![mk 3 ![0, 1, 2] ![0, 1, 2] (by decide) (by decide), mk 3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)]

/-- The numbers of the five possible pairs of slots. -/
def tabN (n0 n1 n2 n3 n4 : ℕ) (p : Fin 3 × Fin 3) : ℕ :=
  if p = (0, 0) then n0 else if p = (1, 1) then n1 else if p = (1, 2) then n2 else if p = (2, 1) then n3 else
    if p = (2, 2) then n4 else 0

lemma casesC_length : casesC.length = 27 := rfl
/-- Case number `i`. -/
def caseC (i : Fin 27) : Pat × (Fin 5 → Fin 3 × Fin 3) := casesC.get (i.cast casesC_length.symm)

/-- Five contacts of two bases that share the ray in slot 0: some order gives one of the 27 cases. -/
theorem rowS_exists (f : Fin 5 → Fin 3 × Fin 3) (hf : ∀ k, (f k).1 = 0 ↔ (f k).2 = 0) :
    ∃ (π : Equiv.Perm (Fin 5)), ∃ c ∈ casesC, ∃ s u : Fin 2,
      (∀ k, f (π k) = (fix0 s (c.2 k).1, fix0 u (c.2 k).2)) ∨ (∀ k, f (π k) = (fix0 s (c.2 k).2, fix0 u (c.2 k).1)) := by
  have key1 : ∀ n0 < 6, ∀ n1 < 6 - n0, ∀ n2 < 6 - n0 - n1, ∀ n3 < 6 - n0 - n1 - n2, ∃ w ∈ tableS, w.1 = (n0, n1, n2, n3) := by
    have : ∀ n0 < 6, ∀ n1 < 6 - n0, ∀ n2 < 6 - n0 - n1, ∀ n3 < 6 - n0 - n1 - n2,
        (tableS.any fun w => decide (w.1 = (n0, n1, n2, n3))) = true := by decide +kernel
    intro n0 h0 n1 h1 n2 h2 n3 h3
    simpa using this n0 h0 n1 h1 n2 h2 n3 h3
  have key2 : ∀ w ∈ tableS, ∀ p, tabN w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 (5 - w.1.1 - w.1.2.1 - w.1.2.2.1 - w.1.2.2.2) p =
      cnt (fun k => bif w.2.2.2.2 then (fix0 w.2.2.1 ((caseC w.2.1).2 k).2, fix0 w.2.2.2.1 ((caseC w.2.1).2 k).1)
        else (fix0 w.2.2.1 ((caseC w.2.1).2 k).1, fix0 w.2.2.2.1 ((caseC w.2.1).2 k).2)) p := by
    decide +kernel
  have hz : ∀ p : Fin 3 × Fin 3, ¬(p.1 = 0 ↔ p.2 = 0) → cnt f p = 0 := by
    intro p hp
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro k _ rfl
    exact hp (hf k)
  have hs : cnt f (0, 0) + cnt f (1, 1) + cnt f (1, 2) + cnt f (2, 1) + cnt f (2, 2) = 5 := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => by simp)
    rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Finset.card_univ, Fintype.card_fin] at this
    change 5 = cnt f (0, 0) + cnt f (0, 1) + cnt f (0, 2) + (cnt f (1, 0) + cnt f (1, 1) + cnt f (1, 2)) +
      (cnt f (2, 0) + cnt f (2, 1) + cnt f (2, 2)) at this
    rw [hz (0, 1) (by decide), hz (0, 2) (by decide), hz (1, 0) (by decide), hz (2, 0) (by decide)] at this
    omega
  have ht : ∀ p, cnt f p = tabN (cnt f (0, 0)) (cnt f (1, 1)) (cnt f (1, 2)) (cnt f (2, 1)) (cnt f (2, 2)) p := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> first | rfl | exact hz _ (by decide)
  obtain ⟨w, hw, e⟩ := key1 (cnt f (0, 0)) (by omega) (cnt f (1, 1)) (by omega) (cnt f (1, 2)) (by omega)
    (cnt f (2, 1)) (by omega)
  have h := key2 w hw
  rw [e] at h
  simp only at h
  rw [show 5 - cnt f (0, 0) - cnt f (1, 1) - cnt f (1, 2) - cnt f (2, 1) = cnt f (2, 2) by omega] at h
  obtain ⟨π, hπ⟩ := perm_of_cnt f _ (fun p => (ht p).trans (h p))
  refine ⟨π, _, List.get_mem casesC (w.2.1.cast casesC_length.symm), w.2.2.1, w.2.2.2.1, ?_⟩
  cases hb : w.2.2.2.2
  · left; intro k; rw [hπ, hb]; rfl
  · right; intro k; rw [hπ, hb]; rfl

end SevenFrames
