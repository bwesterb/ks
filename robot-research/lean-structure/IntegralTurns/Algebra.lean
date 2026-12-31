import IntegralTurns.Statement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Section 1, the algebra: orthogonal matrices over any field with a valuation ring -/

open Matrix

namespace IntegralTurns

variable {K : Type*} [Field K] (O : ValuationSubring K)

abbrev M3 (K : Type*) := Matrix (Fin 3) (Fin 3) K

/-- `M` is a turn: up to sign it takes axis `s` to axis `t`, and the other axes to combinations of the other axes. -/
structure IsPivot (M : M3 K) (s t : Fin 3) : Prop where
  unit : M s t = 1 ∨ M s t = -1
  row : ∀ j, j ≠ t → M s j = 0
  col : ∀ i, i ≠ s → M i t = 0

/-- All entries are integral. -/
def Int (M : M3 K) : Prop := ∀ i j, M i j ∈ O

theorem third : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide

theorem sum3 {A : Type*} [AddCommMonoid A] {i j k : Fin 3} (h1 : i ≠ j) (h2 : k ≠ i) (h3 : k ≠ j) (f : Fin 3 → A) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | skip
  all_goals fin_cases k <;> first | exact absurd rfl h2 | exact absurd rfl h3 | skip
  all_goals simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> try abel

variable {O}

theorem mem_iff {t : K} : t ∈ O ↔ O.valuation t ≤ 1 := (O.valuation_le_one_iff t).symm

/-- `a² + b² = 1` and `a` not integral: `b` has the same valuation. -/
theorem val_eq {a b : K} (h : a ^ 2 + b ^ 2 = 1) (ha : 1 < O.valuation a) : O.valuation b = O.valuation a := by
  have e : O.valuation (b ^ 2) = O.valuation (a ^ 2) := by
    have h1 : 1 < O.valuation (a ^ 2) := by rw [map_pow]; exact one_lt_pow₀ ha two_ne_zero
    rw [show b ^ 2 = 1 - a ^ 2 by linear_combination h, Valuation.map_sub_swap]
    exact Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one])
  rw [map_pow, map_pow] at e
  exact (pow_left_inj₀ zero_le' zero_le' two_ne_zero).1 e

/-- **In a turn that is not integral the four entries outside the pivot have the same valuation** (greater than 1 in multiplicative notation). -/
theorem height {M : M3 K} (hM : M * Mᵀ = 1) {s t : Fin 3} (hp : IsPivot M s t) (hn : ¬Int O M) :
    ∃ h, 1 < h ∧ ∀ i j, i ≠ s → j ≠ t → O.valuation (M i j) = h := by
  have hM' : Mᵀ * M = 1 := mul_eq_one_comm.1 hM
  have row : ∀ i j j', i ≠ s → j ≠ t → j' ≠ t → j ≠ j' → M i j ^ 2 + M i j' ^ 2 = 1 := by
    intro i j j' hi hj hj' h
    have := congrFun (congrFun hM i) i
    rw [mul_apply, sum3 h hj.symm hj'.symm, one_apply_eq] at this
    simp only [transpose_apply, hp.col i hi] at this
    linear_combination this
  have col : ∀ i i' j, i ≠ s → i' ≠ s → j ≠ t → i ≠ i' → M i j ^ 2 + M i' j ^ 2 = 1 := by
    intro i i' j hi hi' hj h
    have := congrFun (congrFun hM' j) j
    rw [mul_apply, sum3 h hi.symm hi'.symm, one_apply_eq] at this
    simp only [transpose_apply, hp.row j hj] at this
    linear_combination this
  unfold Int at hn
  push Not at hn
  obtain ⟨i, j, hij⟩ := hn
  have hi : i ≠ s := by
    rintro rfl
    by_cases hj : j = t
    · subst hj
      rcases hp.unit with e | e <;> rw [e] at hij
      exacts [hij O.one_mem, hij (O.neg_mem _ O.one_mem)]
    · rw [hp.row j hj] at hij; exact hij O.zero_mem
  have hj : j ≠ t := by
    rintro rfl; rw [hp.col i hi] at hij; exact hij O.zero_mem
  have h1 : 1 < O.valuation (M i j) := not_le.1 fun h => hij (mem_iff.2 h)
  refine ⟨_, h1, fun i' j' hi' hj' => ?_⟩
  have a : O.valuation (M i j') = O.valuation (M i j) := by
    by_cases e : j = j'
    · rw [e]
    · exact val_eq (row i j j' hi hj hj' e) h1
  by_cases e : i = i'
  · rw [← e, a]
  · rw [← a]; exact val_eq (col i i' j' hi hi' hj' e) (a ▸ h1)

/-- The row `p` has a small entry in slot `t` and entries of valuation `g` in the other two. -/
def Big (O : ValuationSubring K) (p : Fin 3 → K) (t : Fin 3) (g : O.ValueGroup) : Prop :=
  O.valuation (p t) < g ∧ ∀ i, i ≠ t → O.valuation (p i) = g

/-- **The step of section 1**: a change of pivot, then a turn of height `h > 1`.  "The two supports meet in exactly one slot." -/
theorem Big.step {p : Fin 3 → K} {t s s' : Fin 3} {g h : O.ValueGroup} (hp : Big O p t g) (hts : t ≠ s) {M : M3 K} (hM : IsPivot M s s')
    (h1 : 1 < h) (hh : ∀ i j, i ≠ s → j ≠ s' → O.valuation (M i j) = h) : Big O (p ᵥ* M) s' (g * h) := by
  obtain ⟨r, r1, r2, -⟩ := third t s hts
  have g0 : 0 < g := lt_of_le_of_lt (zero_le' : (0 : O.ValueGroup) ≤ _) hp.1
  have h0 : 0 < h := lt_of_le_of_lt (zero_le' : (0 : O.ValueGroup) ≤ 1) h1
  have e : ∀ j, (p ᵥ* M) j = p t * M t j + p s * M s j + p r * M r j := fun j => by
    rw [vecMul, dotProduct, sum3 hts r1 r2]
  constructor
  · rw [e, hM.col t hts, hM.col r r2, mul_zero, mul_zero, zero_add, add_zero, map_mul, hp.2 s hts.symm]
    have : O.valuation (M s s') = 1 := by rcases hM.unit with e | e <;> rw [e] <;> simp
    rw [this, mul_one]; exact lt_mul_of_one_lt_right g0 h1
  · intro j hj
    rw [e, hM.row j hj, mul_zero, add_zero]
    have a : O.valuation (p r * M r j) = g * h := by rw [map_mul, hp.2 r r1, hh r j r2 hj]
    rw [← a]
    refine Valuation.map_add_eq_of_lt_right O.valuation ?_
    rw [a, map_mul, hh t j hts hj]
    exact mul_lt_mul_of_pos_right hp.1 h0

/-- The start: a row of a turn, not the row of the pivot. -/
theorem Big.start {M : M3 K} {s t : Fin 3} {h : O.ValueGroup} (hM : IsPivot M s t) (h1 : 1 < h)
    (hh : ∀ i j, i ≠ s → j ≠ t → O.valuation (M i j) = h) {i : Fin 3} (hi : i ≠ s) : Big O (M i) t h :=
  ⟨by rw [hM.col i hi, map_zero]; exact lt_trans zero_lt_one h1, fun j hj => hh i j hi hj⟩

theorem Big.not_mem {p : Fin 3 → K} {t : Fin 3} {g : O.ValueGroup} (hp : Big O p t g) (h1 : 1 < g) : ∃ j, p j ∉ O := by
  obtain ⟨j, hj⟩ : ∃ j, j ≠ t := exists_ne t
  exact ⟨j, fun h => absurd (mem_iff.1 h) (by rw [hp.2 j hj]; exact not_le.2 h1)⟩

theorem row_mul (P M : M3 K) (i : Fin 3) : (P * M) i = P i ᵥ* M := rfl

/-- **Section 1 for a chain of matrices.**  `n ≥ 1` turns `M 0, ..., M (n - 1)`, the pivot of `M k` in slot `s k` before and `t k` after it; the
pivot changes at every frame; no turn is integral.  Then the product has an entry with the product of the heights as its valuation, and none with
a greater one (additively: the minimum of the valuations of the product is the sum of those of the factors).  So it is not integral. -/
theorem chain_height (n : ℕ) (M : ℕ → M3 K) (s t : ℕ → Fin 3) (h : ℕ → O.ValueGroup) (hM : ∀ k ≤ n, M k * (M k)ᵀ = 1)
    (hp : ∀ k ≤ n, IsPivot (M k) (s k) (t k)) (hc : ∀ k < n, t k ≠ s (k + 1)) (hn : ∀ k ≤ n, ¬Int O (M k))
    (hh : ∀ k ≤ n, (∀ i j, O.valuation (M k i j) ≤ h k) ∧ ∃ i j, O.valuation (M k i j) = h k) :
    let P := ((List.range (n + 1)).map M).prod
    (∀ i j, O.valuation (P i j) ≤ ∏ k ∈ Finset.range (n + 1), h k) ∧ (∃ i j, O.valuation (P i j) = ∏ k ∈ Finset.range (n + 1), h k) ∧
      1 < ∏ k ∈ Finset.range (n + 1), h k ∧ ¬Int O P := by
  have ht : ∀ k ≤ n, 1 < h k ∧ ∀ i j, i ≠ s k → j ≠ t k → O.valuation (M k i j) = h k := by
    intro k hk
    obtain ⟨g, g1, hg⟩ := height (hM k hk) (hp k hk) (hn k hk)
    obtain ⟨h1, i, j, h2⟩ := hh k hk
    obtain ⟨a, ha⟩ := exists_ne (s k)
    obtain ⟨b, hb⟩ := exists_ne (t k)
    have le : g ≤ h k := hg a b ha hb ▸ h1 a b
    have : i ≠ s k ∧ j ≠ t k := by
      by_contra hne
      have : O.valuation (M k i j) ≤ 1 := by
        by_cases e : i = s k
        · rw [e]
          by_cases e' : j = t k
          · rw [e']; rcases (hp k hk).unit with u | u <;> rw [u] <;> simp
          · rw [(hp k hk).row j e']; simp
        · by_cases e' : j = t k
          · rw [e', (hp k hk).col i e]; simp
          · exact absurd ⟨e, e'⟩ hne
      rw [h2] at this
      exact absurd (g1.trans_le le) (not_lt.2 this)
    have e : g = h k := (hg i j this.1 this.2).symm.trans h2
    exact e ▸ ⟨g1, hg⟩
  have key : ∀ m ≤ n, (∀ i j, O.valuation (((List.range (m + 1)).map M).prod i j) ≤ ∏ k ∈ Finset.range (m + 1), h k) ∧
      1 < ∏ k ∈ Finset.range (m + 1), h k ∧
      ∃ i, Big O (((List.range (m + 1)).map M).prod i) (t m) (∏ k ∈ Finset.range (m + 1), h k) := by
    intro m
    induction m with
    | zero =>
      intro hm
      obtain ⟨i, hi⟩ := exists_ne (s 0)
      have e : ((List.range (0 + 1)).map M).prod = M 0 := by simp
      rw [e, zero_add, Finset.prod_range_one]
      exact ⟨(hh 0 hm).1, (ht 0 hm).1, i, Big.start (hp 0 hm) (ht 0 hm).1 (ht 0 hm).2 hi⟩
    | succ m ih =>
      intro hm
      obtain ⟨a, b, i, c⟩ := ih (by omega)
      rw [List.range_succ, List.map_append, List.prod_append, Finset.prod_range_succ]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      refine ⟨fun i j => ?_, one_lt_mul_of_lt_of_le' b (ht _ hm).1.le, i, c.step (hc m (by omega)) (hp _ hm) (ht _ hm).1 (ht _ hm).2⟩
      rw [mul_apply]
      refine Valuation.map_sum_le _ fun l _ => ?_
      rw [map_mul]; exact mul_le_mul' (a i l) ((hh _ hm).1 l j)
  obtain ⟨a, b, i, c⟩ := key n le_rfl
  obtain ⟨j, hj⟩ := exists_ne (t n)
  obtain ⟨j', hj'⟩ := c.not_mem b
  exact ⟨a, ⟨i, j, c.2 j hj⟩, b, fun h => hj' (h i j')⟩

end IntegralTurns
