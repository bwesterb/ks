import FourTrees.Statement

/-! # Section 2, the matrix step, for every valuation ring

The text reads off the first pivot of a path from the column space of the reduced transition matrix.  That line is determined by the first pivot
only where -1 has one square root in the residue field (over 2).  The step below compares two frames with a common ray; it holds everywhere. -/

open Matrix IntegralTurns

namespace FourTrees

variable {K : Type*} [Field K] {V Φ : Type} {Y : System K V Φ} {O : ValuationSubring K}

/-- A chain, backwards. -/
theorem chain_reverse {mem : V → Φ → Prop} {S : Φ → Φ → Prop} (hs : ∀ F G, S F G → S G F) {p q : V} {F G : Φ} (c : Chain mem S p q F G) :
    Chain mem S q p G F := by
  induction c with
  | one a b d => exact .one b a fun k => d (hs _ _ k)
  | snoc _ a b d e ih => exact ih.cons a d b fun k => e (hs _ _ k)

theorem pivot_col {M : M3 K} {s t : Fin 3} (h : IsPivot M s t) (i : Fin 3) : O.valuation (M i t) ≤ 1 := by
  by_cases e : i = s
  · subst e; rcases h.unit with u | u <;> rw [u] <;> simp
  · rw [h.col i e]; simp

theorem pivot_le {M : M3 K} {s t : Fin 3} {h : O.ValueGroup} (hp : IsPivot M s t) (h1 : 1 < h)
    (hh : ∀ i j, i ≠ s → j ≠ t → O.valuation (M i j) = h) (i j : Fin 3) : O.valuation (M i j) ≤ h := by
  by_cases e : j = t
  · subst e; exact (pivot_col hp i).trans h1.le
  · by_cases e' : i = s
    · subst e'; rw [hp.row j e]; simp
    · exact (hh i j e' e).le

/-- A product of two matrices with entries at most `g` and `h` has entries at most `g h`. -/
theorem mul_le {A B : M3 K} {g h : O.ValueGroup} (hA : ∀ i j, O.valuation (A i j) ≤ g) (hB : ∀ i j, O.valuation (B i j) ≤ h) (i j : Fin 3) :
    O.valuation ((A * B) i j) ≤ g * h := by
  rw [mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]; exact mul_le_mul' (hA i l) (hB l j)

/-- **The whole transition matrix of a chain**: for some `g > 1` all entries are at most `g`, those in the column of the last pivot are smaller, and
in some row the other two are equal to `g`. -/
theorem chain_full {p q : V} {F G : Φ} (c : Chain Y.mem (Y.Rel O) p q F G) :
    Y.mem q G ∧ ∃ g : O.ValueGroup, 1 < g ∧ (∀ i j, O.valuation (Y.trans F G i j) ≤ g) ∧ (∀ i, O.valuation (Y.trans F G i (Y.slot G q)) < g) ∧
      ∃ i, Big O (Y.trans F G i) (Y.slot G q) g := by
  induction c with
  | @one F G a b d =>
    obtain ⟨h, h1, hh⟩ := height (Y.trans_orth F G) (Y.pivot a b) d
    obtain ⟨i, hi⟩ := exists_ne (Y.slot F p)
    exact ⟨b, h, h1, pivot_le (Y.pivot a b) h1 hh, fun i => (pivot_col (Y.pivot a b) i).trans_lt h1, i, Big.start (Y.pivot a b) h1 hh hi⟩
  | @snoc q v F G H _ a b d e ih =>
    obtain ⟨m, g, g1, g2, -, i, g4⟩ := ih
    have hp := Y.pivot b d
    obtain ⟨h, h1, hh⟩ := height (Y.trans_orth G H) hp e
    have g0 : 0 < g := lt_of_le_of_lt (zero_le' : (0 : O.ValueGroup) ≤ 1) g1
    refine ⟨d, g * h, one_lt_mul_of_lt_of_le' g1 h1.le, fun i j => ?_, fun i => ?_, i, ?_⟩
    · rw [← Y.trans_mul F G H]; exact mul_le g2 (pivot_le hp h1 hh) i j
    · refine lt_of_le_of_lt ?_ (lt_mul_of_one_lt_right g0 h1)
      rw [← Y.trans_mul F G H, mul_apply]
      refine Valuation.map_sum_le _ fun l _ => ?_
      rw [map_mul]
      calc _ ≤ g * 1 := mul_le_mul' (g2 i l) (pivot_col hp l)
        _ = g := mul_one g
    · rw [← Y.trans_mul F G H, row_mul]
      exact g4.step (fun k => a (Y.inj G v q b m k.symm)) hp h1 hh

theorem chain_first {mem : V → Φ → Prop} {S : Φ → Φ → Prop} {p q : V} {F G : Φ} (c : Chain mem S p q F G) : mem p F := by
  induction c with
  | one a _ _ => exact a
  | snoc _ _ _ _ _ ih => exact ih

/-- **One pair of chains.**  `U`: the transition matrix from `P` to `P'`, a turn about `x`; `r`: the slot of `P` that is neither that of `x` nor that of
the first pivot `y`.  The entry of `U` in the row `r` and the column of the first pivot at `P'` is in the maximal ideal. -/
theorem entry_small {P P' Q Q' : Φ} {x y y' a c : V} (h1 : Y.mem x P) (h2 : Y.mem x P') (hP : Y.Rel O P P') (hQ : Y.Rel O Q Q') (hy : y ≠ x) (hy' : y' ≠ x)
    (k : Chain Y.mem (Y.Rel O) y a P Q) (k' : Chain Y.mem (Y.Rel O) y' c P' Q') {r : Fin 3} (r1 : r ≠ Y.slot P x) (r2 : r ≠ Y.slot P y) :
    O.valuation (Y.trans P P' r (Y.slot P' y')) < 1 := by
  have eqv := Y.rel_equiv (O := O)
  have m := chain_first k
  have m' := chain_first k'
  obtain ⟨-, g, g1, g2, -, i, g3, g4⟩ := chain_full (chain_reverse (fun _ _ => eqv.symm) k)
  obtain ⟨-, g', g1', g2', g3', i', -, g4'⟩ := chain_full (chain_reverse (fun _ _ => eqv.symm) k')
  have g0 : 0 < g := lt_of_le_of_lt (zero_le' : (0 : O.ValueGroup) ≤ 1) g1
  have g0' : 0 < g' := lt_of_le_of_lt (zero_le' : (0 : O.ValueGroup) ≤ 1) g1'
  have int : ∀ {F G}, Y.Rel O F G → ∀ i j, O.valuation (Y.trans F G i j) ≤ 1 := fun h i j => mem_iff.1 (h i j)
  -- the matrix from `Q` to `P'`, in two ways, and the two heights
  have e1 : Y.trans Q P' = Y.trans Q P * Y.trans P P' := (Y.trans_mul _ _ _).symm
  have e2 : Y.trans Q P' = Y.trans Q Q' * Y.trans Q' P' := (Y.trans_mul _ _ _).symm
  have b1 : ∀ i j, O.valuation (Y.trans Q P' i j) ≤ g := fun i j => by
    rw [e1]; simpa using mul_le g2 (int hP) i j
  have b2 : ∀ i j, O.valuation (Y.trans Q P' i j) ≤ g' := fun i j => by
    rw [e2]; simpa using mul_le (int hQ) g2' i j
  have le : g ≤ g' := by
    rw [← g4 r r2, ← Y.trans_mul Q P' P]; simpa using mul_le b2 (int (eqv.symm hP)) i r
  have ge : g' ≤ g := by
    obtain ⟨j, hj⟩ := exists_ne (Y.slot P' y')
    rw [← g4' j hj, ← Y.trans_mul Q' Q P']; simpa using mul_le (int (eqv.symm hQ)) b1 i' j
  obtain rfl : g = g' := le_antisymm le ge
  -- the column of `y'` in it is small
  have small : O.valuation (Y.trans Q P' i (Y.slot P' y')) < g := by
    rw [e2, mul_apply]
    refine Valuation.map_sum_lt _ g0.ne' fun l _ => ?_
    rw [map_mul]
    calc _ ≤ 1 * O.valuation (Y.trans Q' P' l (Y.slot P' y')) := mul_le_mul' (int hQ i l) le_rfl
      _ < g := by rw [one_mul]; exact g3' l
  have ne : Y.slot P y ≠ Y.slot P x := fun e => hy (Y.inj P y x m h1 e)
  have ne' : Y.slot P' y' ≠ Y.slot P' x := fun e => hy' (Y.inj P' y' x m' h2 e)
  rw [e1, mul_apply, sum3 ne.symm r1 r2, (Y.pivot h1 h2).row _ ne', mul_zero, zero_add] at small
  have s1 : O.valuation (Y.trans Q P i (Y.slot P y) * Y.trans P P' (Y.slot P y) (Y.slot P' y')) < g := by
    rw [map_mul]
    calc _ ≤ O.valuation (Y.trans Q P i (Y.slot P y)) * 1 := mul_le_mul' le_rfl (int hP _ _)
      _ < g := by rw [mul_one]; exact g3
  have s2 : O.valuation (Y.trans Q P i r * Y.trans P P' r (Y.slot P' y')) < g := by
    have := Valuation.map_sub_lt _ small s1
    rwa [add_sub_cancel_left] at this
  rw [map_mul, g4 r r2] at s2
  by_contra hn
  exact absurd s2 (not_lt.2 (by simpa using mul_le_mul' (le_refl g) (not_lt.1 hn)))

/-- **Two frames with a common ray in one class start in the same way**, over any field and at any valuation ring. -/
theorem steers (Y : System K V Φ) (O : ValuationSubring K) : Steers Y.mem (Y.Rel O) := by
  intro P P' Q₁ Q₁' Q₂ Q₂' x y y₁ y₂ a b c d h1 h2 hP hQ1 hQ2 hy hy1 hy2 k1 k2 k1' k2'
  by_contra hne
  have m := chain_first k1
  have m1 := chain_first k1'
  have m2 := chain_first k2'
  have ne : Y.slot P x ≠ Y.slot P y := fun e => hy (Y.inj P x y h1 m e).symm
  obtain ⟨r, r1, r2, -⟩ := third _ _ ne
  have a1 := entry_small h1 h2 hP hQ1 hy hy1 k1 k1' r1 r2
  have a2 := entry_small h1 h2 hP hQ2 hy hy2 k2 k2' r1 r2
  have n12 : Y.slot P' y₁ ≠ Y.slot P' y₂ := fun e => hne (Y.inj P' _ _ m1 m2 e)
  have n1 : Y.slot P' x ≠ Y.slot P' y₁ := fun e => hy1 (Y.inj P' _ _ h2 m1 e).symm
  have n2 : Y.slot P' x ≠ Y.slot P' y₂ := fun e => hy2 (Y.inj P' _ _ h2 m2 e).symm
  have o := congrFun (congrFun (Y.trans_orth P P') r) r
  rw [mul_apply, one_apply_eq, sum3 n12 n1 n2] at o
  simp only [transpose_apply] at o
  rw [(Y.pivot h1 h2).col r r1, mul_zero, add_zero] at o
  have lt : O.valuation (1 : K) < 1 := by
    rw [← o]
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact mul_lt_one_of_lt_of_le a1 a1.le
    · exact mul_lt_one_of_lt_of_le a2 a2.le
  rw [map_one] at lt
  exact lt_irrefl _ lt

end FourTrees
