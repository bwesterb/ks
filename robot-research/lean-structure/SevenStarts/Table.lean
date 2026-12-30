import SevenStarts.Statement

/-!
# The table of the largest numbers of pairs without a ring of four

Written by `num/table.py`.  `table4`, `table5`, `table6`: kernel computation over all graphs, one Boolean per
pair, cut off as soon as a ring of four appears.  `pairs_le` : the form for a set of vertices.
-/

namespace SevenStarts

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
lemma table4 : ∀ a01 : Bool, ∀ a02 a12 : Bool, ∀ a03 a13 a23 : Bool, (a03 && a02 && a12 && a13) = false ∧ (a03 && a01 && a12 && a23) = false ∧ (a13 && a01 && a02 && a23) = false →
  a01.toNat + a02.toNat + a03.toNat + a12.toNat + a13.toNat + a23.toNat ≤ 4 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
lemma table5 : ∀ a01 : Bool, ∀ a02 a12 : Bool, ∀ a03 a13 a23 : Bool, (a03 && a02 && a12 && a13) = false ∧ (a03 && a01 && a12 && a23) = false ∧ (a13 && a01 && a02 && a23) = false →
  ∀ a04 a14 a24 a34 : Bool, (a04 && a02 && a12 && a14) = false ∧ (a04 && a03 && a13 && a14) = false ∧ (a04 && a01 && a12 && a24) = false ∧ (a04 && a03 && a23 && a24) = false ∧ (a04 && a01 && a13 && a34) = false ∧ (a04 && a02 && a23 && a34) = false ∧ (a14 && a01 && a02 && a24) = false ∧ (a14 && a13 && a23 && a24) = false ∧ (a14 && a01 && a03 && a34) = false ∧ (a14 && a12 && a23 && a34) = false ∧ (a24 && a02 && a03 && a34) = false ∧ (a24 && a12 && a13 && a34) = false →
  a01.toNat + a02.toNat + a03.toNat + a04.toNat + a12.toNat + a13.toNat + a14.toNat + a23.toNat + a24.toNat + a34.toNat ≤ 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
lemma table6 : ∀ a01 : Bool, ∀ a02 a12 : Bool, ∀ a03 a13 a23 : Bool, (a03 && a02 && a12 && a13) = false ∧ (a03 && a01 && a12 && a23) = false ∧ (a13 && a01 && a02 && a23) = false →
  ∀ a04 a14 a24 a34 : Bool, (a04 && a02 && a12 && a14) = false ∧ (a04 && a03 && a13 && a14) = false ∧ (a04 && a01 && a12 && a24) = false ∧ (a04 && a03 && a23 && a24) = false ∧ (a04 && a01 && a13 && a34) = false ∧ (a04 && a02 && a23 && a34) = false ∧ (a14 && a01 && a02 && a24) = false ∧ (a14 && a13 && a23 && a24) = false ∧ (a14 && a01 && a03 && a34) = false ∧ (a14 && a12 && a23 && a34) = false ∧ (a24 && a02 && a03 && a34) = false ∧ (a24 && a12 && a13 && a34) = false →
  ∀ a05 a15 a25 a35 a45 : Bool, (a05 && a02 && a12 && a15) = false ∧ (a05 && a03 && a13 && a15) = false ∧ (a05 && a04 && a14 && a15) = false ∧ (a05 && a01 && a12 && a25) = false ∧ (a05 && a03 && a23 && a25) = false ∧ (a05 && a04 && a24 && a25) = false ∧ (a05 && a01 && a13 && a35) = false ∧ (a05 && a02 && a23 && a35) = false ∧ (a05 && a04 && a34 && a35) = false ∧ (a05 && a01 && a14 && a45) = false ∧ (a05 && a02 && a24 && a45) = false ∧ (a05 && a03 && a34 && a45) = false ∧ (a15 && a01 && a02 && a25) = false ∧ (a15 && a13 && a23 && a25) = false ∧ (a15 && a14 && a24 && a25) = false ∧ (a15 && a01 && a03 && a35) = false ∧ (a15 && a12 && a23 && a35) = false ∧ (a15 && a14 && a34 && a35) = false ∧ (a15 && a01 && a04 && a45) = false ∧ (a15 && a12 && a24 && a45) = false ∧ (a15 && a13 && a34 && a45) = false ∧ (a25 && a02 && a03 && a35) = false ∧ (a25 && a12 && a13 && a35) = false ∧ (a25 && a24 && a34 && a35) = false ∧ (a25 && a02 && a04 && a45) = false ∧ (a25 && a12 && a14 && a45) = false ∧ (a25 && a23 && a34 && a45) = false ∧ (a35 && a03 && a04 && a45) = false ∧ (a35 && a13 && a14 && a45) = false ∧ (a35 && a23 && a24 && a45) = false →
  a01.toNat + a02.toNat + a03.toNat + a04.toNat + a05.toNat + a12.toNat + a13.toNat + a14.toNat + a15.toNat + a23.toNat + a24.toNat + a25.toNat + a34.toNat + a35.toNat + a45.toNat ≤ 7 := by
  decide +kernel

lemma fin4 (A : Fin 4 → Fin 4 → Bool) (hs : ∀ i j, A i j = A j i) (h0 : ∀ i, A i i = false)
    (hN : ∀ a b c d, a ≠ c → b ≠ d → (A a b && A b c && A c d && A a d) = false) :
    ∑ i, ∑ j, (A i j).toNat ≤ 8 := by
  have h := table4
  replace h := h (A 0 1)
  replace h := h (A 0 2) (A 1 2)
  replace h := h (A 0 3) (A 1 3) (A 2 3)
  replace h := h ⟨by simpa only [hs 3 0, hs 2 1, hs 3 1] using hN 3 0 2 1 (by decide) (by decide), by simpa only [hs 3 0, hs 3 2] using hN 3 0 1 2 (by decide) (by decide), by simpa only [hs 3 1, hs 1 0, hs 3 2] using hN 3 1 0 2 (by decide) (by decide)⟩
  simp only [Fin.sum_univ_four, h0, Bool.toNat_false]
  simp only [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  omega

lemma fin5 (A : Fin 5 → Fin 5 → Bool) (hs : ∀ i j, A i j = A j i) (h0 : ∀ i, A i i = false)
    (hN : ∀ a b c d, a ≠ c → b ≠ d → (A a b && A b c && A c d && A a d) = false) :
    ∑ i, ∑ j, (A i j).toNat ≤ 12 := by
  have h := table5
  replace h := h (A 0 1)
  replace h := h (A 0 2) (A 1 2)
  replace h := h (A 0 3) (A 1 3) (A 2 3)
  replace h := h ⟨by simpa only [hs 3 0, hs 2 1, hs 3 1] using hN 3 0 2 1 (by decide) (by decide), by simpa only [hs 3 0, hs 3 2] using hN 3 0 1 2 (by decide) (by decide), by simpa only [hs 3 1, hs 1 0, hs 3 2] using hN 3 1 0 2 (by decide) (by decide)⟩
  replace h := h (A 0 4) (A 1 4) (A 2 4) (A 3 4)
  replace h := h ⟨by simpa only [hs 4 0, hs 2 1, hs 4 1] using hN 4 0 2 1 (by decide) (by decide), by simpa only [hs 4 0, hs 3 1, hs 4 1] using hN 4 0 3 1 (by decide) (by decide), by simpa only [hs 4 0, hs 4 2] using hN 4 0 1 2 (by decide) (by decide), by simpa only [hs 4 0, hs 3 2, hs 4 2] using hN 4 0 3 2 (by decide) (by decide), by simpa only [hs 4 0, hs 4 3] using hN 4 0 1 3 (by decide) (by decide), by simpa only [hs 4 0, hs 4 3] using hN 4 0 2 3 (by decide) (by decide), by simpa only [hs 4 1, hs 1 0, hs 4 2] using hN 4 1 0 2 (by decide) (by decide), by simpa only [hs 4 1, hs 3 2, hs 4 2] using hN 4 1 3 2 (by decide) (by decide), by simpa only [hs 4 1, hs 1 0, hs 4 3] using hN 4 1 0 3 (by decide) (by decide), by simpa only [hs 4 1, hs 4 3] using hN 4 1 2 3 (by decide) (by decide), by simpa only [hs 4 2, hs 2 0, hs 4 3] using hN 4 2 0 3 (by decide) (by decide), by simpa only [hs 4 2, hs 2 1, hs 4 3] using hN 4 2 1 3 (by decide) (by decide)⟩
  simp only [Fin.sum_univ_five, h0, Bool.toNat_false]
  simp only [hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 2 1, hs 3 1, hs 4 1, hs 3 2, hs 4 2, hs 4 3]
  omega

lemma fin6 (A : Fin 6 → Fin 6 → Bool) (hs : ∀ i j, A i j = A j i) (h0 : ∀ i, A i i = false)
    (hN : ∀ a b c d, a ≠ c → b ≠ d → (A a b && A b c && A c d && A a d) = false) :
    ∑ i, ∑ j, (A i j).toNat ≤ 14 := by
  have h := table6
  replace h := h (A 0 1)
  replace h := h (A 0 2) (A 1 2)
  replace h := h (A 0 3) (A 1 3) (A 2 3)
  replace h := h ⟨by simpa only [hs 3 0, hs 2 1, hs 3 1] using hN 3 0 2 1 (by decide) (by decide), by simpa only [hs 3 0, hs 3 2] using hN 3 0 1 2 (by decide) (by decide), by simpa only [hs 3 1, hs 1 0, hs 3 2] using hN 3 1 0 2 (by decide) (by decide)⟩
  replace h := h (A 0 4) (A 1 4) (A 2 4) (A 3 4)
  replace h := h ⟨by simpa only [hs 4 0, hs 2 1, hs 4 1] using hN 4 0 2 1 (by decide) (by decide), by simpa only [hs 4 0, hs 3 1, hs 4 1] using hN 4 0 3 1 (by decide) (by decide), by simpa only [hs 4 0, hs 4 2] using hN 4 0 1 2 (by decide) (by decide), by simpa only [hs 4 0, hs 3 2, hs 4 2] using hN 4 0 3 2 (by decide) (by decide), by simpa only [hs 4 0, hs 4 3] using hN 4 0 1 3 (by decide) (by decide), by simpa only [hs 4 0, hs 4 3] using hN 4 0 2 3 (by decide) (by decide), by simpa only [hs 4 1, hs 1 0, hs 4 2] using hN 4 1 0 2 (by decide) (by decide), by simpa only [hs 4 1, hs 3 2, hs 4 2] using hN 4 1 3 2 (by decide) (by decide), by simpa only [hs 4 1, hs 1 0, hs 4 3] using hN 4 1 0 3 (by decide) (by decide), by simpa only [hs 4 1, hs 4 3] using hN 4 1 2 3 (by decide) (by decide), by simpa only [hs 4 2, hs 2 0, hs 4 3] using hN 4 2 0 3 (by decide) (by decide), by simpa only [hs 4 2, hs 2 1, hs 4 3] using hN 4 2 1 3 (by decide) (by decide)⟩
  replace h := h (A 0 5) (A 1 5) (A 2 5) (A 3 5) (A 4 5)
  replace h := h ⟨by simpa only [hs 5 0, hs 2 1, hs 5 1] using hN 5 0 2 1 (by decide) (by decide), by simpa only [hs 5 0, hs 3 1, hs 5 1] using hN 5 0 3 1 (by decide) (by decide), by simpa only [hs 5 0, hs 4 1, hs 5 1] using hN 5 0 4 1 (by decide) (by decide), by simpa only [hs 5 0, hs 5 2] using hN 5 0 1 2 (by decide) (by decide), by simpa only [hs 5 0, hs 3 2, hs 5 2] using hN 5 0 3 2 (by decide) (by decide), by simpa only [hs 5 0, hs 4 2, hs 5 2] using hN 5 0 4 2 (by decide) (by decide), by simpa only [hs 5 0, hs 5 3] using hN 5 0 1 3 (by decide) (by decide), by simpa only [hs 5 0, hs 5 3] using hN 5 0 2 3 (by decide) (by decide), by simpa only [hs 5 0, hs 4 3, hs 5 3] using hN 5 0 4 3 (by decide) (by decide), by simpa only [hs 5 0, hs 5 4] using hN 5 0 1 4 (by decide) (by decide), by simpa only [hs 5 0, hs 5 4] using hN 5 0 2 4 (by decide) (by decide), by simpa only [hs 5 0, hs 5 4] using hN 5 0 3 4 (by decide) (by decide), by simpa only [hs 5 1, hs 1 0, hs 5 2] using hN 5 1 0 2 (by decide) (by decide), by simpa only [hs 5 1, hs 3 2, hs 5 2] using hN 5 1 3 2 (by decide) (by decide), by simpa only [hs 5 1, hs 4 2, hs 5 2] using hN 5 1 4 2 (by decide) (by decide), by simpa only [hs 5 1, hs 1 0, hs 5 3] using hN 5 1 0 3 (by decide) (by decide), by simpa only [hs 5 1, hs 5 3] using hN 5 1 2 3 (by decide) (by decide), by simpa only [hs 5 1, hs 4 3, hs 5 3] using hN 5 1 4 3 (by decide) (by decide), by simpa only [hs 5 1, hs 1 0, hs 5 4] using hN 5 1 0 4 (by decide) (by decide), by simpa only [hs 5 1, hs 5 4] using hN 5 1 2 4 (by decide) (by decide), by simpa only [hs 5 1, hs 5 4] using hN 5 1 3 4 (by decide) (by decide), by simpa only [hs 5 2, hs 2 0, hs 5 3] using hN 5 2 0 3 (by decide) (by decide), by simpa only [hs 5 2, hs 2 1, hs 5 3] using hN 5 2 1 3 (by decide) (by decide), by simpa only [hs 5 2, hs 4 3, hs 5 3] using hN 5 2 4 3 (by decide) (by decide), by simpa only [hs 5 2, hs 2 0, hs 5 4] using hN 5 2 0 4 (by decide) (by decide), by simpa only [hs 5 2, hs 2 1, hs 5 4] using hN 5 2 1 4 (by decide) (by decide), by simpa only [hs 5 2, hs 5 4] using hN 5 2 3 4 (by decide) (by decide), by simpa only [hs 5 3, hs 3 0, hs 5 4] using hN 5 3 0 4 (by decide) (by decide), by simpa only [hs 5 3, hs 3 1, hs 5 4] using hN 5 3 1 4 (by decide) (by decide), by simpa only [hs 5 3, hs 3 2, hs 5 4] using hN 5 3 2 4 (by decide) (by decide)⟩
  simp only [Fin.sum_univ_six, h0, Bool.toNat_false]
  simp only [hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 5 0, hs 2 1, hs 3 1, hs 4 1, hs 5 1, hs 3 2, hs 4 2, hs 5 2, hs 4 3, hs 5 3, hs 5 4]
  omega

open Classical

/-- The table `f(d)` of math-model 034 (for `d ≤ 6`). -/
def tbl : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 6 | _ => 7

/-- The number of ordered pairs `(a, b)` of joined vertices with `a ∈ P`, `b ∈ Q`. -/
noncomputable def pairs {V : Type} (G : SimpleGraph V) (P Q : Finset V) : ℕ :=
  ∑ a ∈ P, ∑ b ∈ Q, if G.Adj a b then 1 else 0

lemma pairs_fin {V : Type} (G : SimpleGraph V) {U : Finset V} {d : ℕ} (hd : U.card = d) :
    ∃ A : Fin d → Fin d → Bool, (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false) ∧
      (NoFourfold.NoSquare G → ∀ a b c d, a ≠ c → b ≠ d →
        (A a b && A b c && A c d && A a d) = false) ∧
      pairs G U U = ∑ i, ∑ j, (A i j).toNat := by
  let e : Fin d ≃ U := (Finset.equivFinOfCardEq hd).symm
  refine ⟨fun i j => decide (G.Adj (e i) (e j)), fun i j => ?_, fun i => by simp, ?_, ?_⟩
  · simp [G.adj_comm]
  · intro hN a b c d ac bd
    by_contra h
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases hN _ _ _ _ h.1.1.1 h.1.1.2 h.1.2 h.2.symm with h1 | h1
    · exact ac (e.injective (Subtype.ext h1))
    · exact bd (e.injective (Subtype.ext h1))
  · have s : ∀ g : V → ℕ, ∑ a ∈ U, g a = ∑ i, g (e i) := fun g => by
      rw [← Finset.sum_coe_sort U g]
      exact (Equiv.sum_comp e fun a : U => g a).symm
    unfold pairs
    rw [s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [s]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : G.Adj (e i) (e j) <;> simp [h]

/-- **The table**: at most `f(d)` pairs in a set of `d ≤ 6` vertices without a ring of four. -/
theorem pairs_le {V : Type} {G : SimpleGraph V} (hN : NoFourfold.NoSquare G) {U : Finset V}
    (hU : U.card ≤ 6) : pairs G U U ≤ 2 * tbl U.card := by
  obtain ⟨A, h1, h2, h3, h4⟩ := pairs_fin G (U := U) rfl
  rw [h4]
  replace h3 := h3 hN
  generalize U.card = d at *
  interval_cases d
  · simp
  · simp [h2]
  · simp only [Fin.sum_univ_two, h2, Bool.toNat_false, tbl]
    have := (A 0 1).toNat_le; have := (A 1 0).toNat_le; omega
  · simp only [Fin.sum_univ_three, h2, Bool.toNat_false, tbl]
    have := (A 0 1).toNat_le; have := (A 1 0).toNat_le; have := (A 0 2).toNat_le
    have := (A 2 0).toNat_le; have := (A 1 2).toNat_le; have := (A 2 1).toNat_le; omega
  · exact fin4 A h1 h2 h3
  · exact fin5 A h1 h2 h3
  · exact fin6 A h1 h2 h3

end SevenStarts
