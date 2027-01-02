import IntegralTurns.General
import IntegralTurns.Forest

/-!
# Heights of transition matrices and their product along a path

`height M`: the largest valuation of an entry (written multiplicatively).  For an orthogonal matrix it is at least one.
-/

open Matrix IntegralTurns

namespace TwoForests

variable {K : Type*} [Field K] {O : ValuationSubring K}

/-- The largest valuation of the nine entries. -/
noncomputable def height (O : ValuationSubring K) (M : M3 K) : O.ValueGroup :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).sup' Finset.univ_nonempty fun p => O.valuation (M p.1 p.2)

theorem le_height (M : M3 K) (i j : Fin 3) : O.valuation (M i j) ≤ height O M :=
  Finset.le_sup' (fun p : Fin 3 × Fin 3 => O.valuation (M p.1 p.2)) (Finset.mem_univ (i, j))

theorem height_le {M : M3 K} {g : O.ValueGroup} (h : ∀ i j, O.valuation (M i j) ≤ g) : height O M ≤ g := Finset.sup'_le _ _ fun p _ => h p.1 p.2

theorem exists_height (M : M3 K) : ∃ i j, O.valuation (M i j) = height O M := by
  obtain ⟨p, -, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin 3 × Fin 3)) fun p => O.valuation (M p.1 p.2)
  exact ⟨p.1, p.2, h.symm⟩

theorem int_iff {M : M3 K} : Int O M ↔ height O M ≤ 1 :=
  ⟨fun h => height_le fun i j => mem_iff.1 (h i j), fun h i j => mem_iff.2 ((le_height M i j).trans h)⟩

theorem one_le {M : M3 K} (hM : M * Mᵀ = 1) : 1 ≤ height O M := by
  by_contra h
  push Not at h
  have e : ∑ l, M 0 l * M 0 l = 1 := by
    have := congrFun (congrFun hM 0) 0
    rwa [mul_apply, one_apply_eq] at this
  have : O.valuation (∑ l, M 0 l * M 0 l) < 1 := Valuation.map_sum_lt _ one_ne_zero fun l _ => by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le ((le_height M 0 l).trans_lt h) ((le_height M 0 l).trans h.le)
  rw [e, map_one] at this; exact lt_irrefl _ this

theorem height_mul (M N : M3 K) : height O (M * N) ≤ height O M * height O N := height_le fun i j => by
  rw [mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]; exact mul_le_mul' (le_height M i l) (le_height N l j)

theorem height_transpose (M : M3 K) : height O Mᵀ = height O M :=
  le_antisymm (height_le fun i j => le_height M j i) (height_le fun i j => le_height Mᵀ j i)

theorem eq_one {M : M3 K} (hM : M * Mᵀ = 1) (h : Int O M) : height O M = 1 := le_antisymm (int_iff.1 h) (one_le hM)

/-- Multiplication by an integral orthogonal matrix on the left keeps the height. -/
theorem height_left {M N : M3 K} (hM : M * Mᵀ = 1) (h : Int O M) : height O (M * N) = height O N := by
  refine le_antisymm ?_ ?_
  · have := height_mul (O := O) M N; rwa [eq_one hM h, one_mul] at this
  · have := height_mul (O := O) Mᵀ (M * N)
    rwa [height_transpose, eq_one hM h, one_mul, ← Matrix.mul_assoc, mul_eq_one_comm.1 hM, Matrix.one_mul] at this

theorem height_right {M N : M3 K} (hN : N * Nᵀ = 1) (h : Int O N) : height O (M * N) = height O M := by
  rw [← height_transpose, transpose_mul, height_left (M := Nᵀ) (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hN) fun i j => h j i, height_transpose]

/-- The entries outside the pivot have the height as their valuation. -/
theorem entry_height {M : M3 K} (hM : M * Mᵀ = 1) {s t : Fin 3} (hp : IsPivot M s t) (hn : ¬Int O M) {i j : Fin 3} (hi : i ≠ s) (hj : j ≠ t) :
    O.valuation (M i j) = height O M ∧ 1 < height O M := by
  obtain ⟨h, h1, hh⟩ := IntegralTurns.height hM hp hn
  have e : height O M = h := by
    refine le_antisymm (height_le fun a b => ?_) (by rw [← hh i j hi hj]; exact le_height M i j)
    by_cases ha : a = s
    · subst ha
      by_cases hb : b = t
      · subst hb; rcases hp.unit with e | e <;> rw [e] <;> simp [h1.le]
      · rw [hp.row b hb, map_zero]; exact zero_le
    · by_cases hb : b = t
      · subst hb; rw [hp.col a ha, map_zero]; exact zero_le
      · exact (hh a b ha hb).le
  rw [e]; exact ⟨hh i j hi hj, h1⟩

/-- A large row gives the height from below. -/
theorem Big.height {M : M3 K} {i t : Fin 3} {g : O.ValueGroup} (h : Big O (M i) t g) (le : height O M ≤ g) : height O M = g := by
  obtain ⟨j, hj⟩ := exists_ne t
  exact le_antisymm le (by rw [← h.2 j hj]; exact le_height M i j)

/-- `a + b = 1 - c` with `a b` ... : two squares whose sum is small compared with one of them have the same valuation. -/
theorem same_val {a b c g : K} (h : a ^ 2 + b ^ 2 = c) (hc : O.valuation c < O.valuation g ^ 2) (ha : O.valuation a = O.valuation g) :
    O.valuation b = O.valuation g := by
  have : O.valuation (b ^ 2) = O.valuation g ^ 2 := by
    rw [show b ^ 2 = c - a ^ 2 by linear_combination h, Valuation.map_sub_eq_of_lt_right _ (by rw [map_pow, ha]; exact hc), map_pow, ha]
  rw [map_pow] at this
  exact (pow_left_inj₀ zero_le zero_le two_ne_zero).1 this

theorem row_one {M : M3 K} (hM : M * Mᵀ = 1) (i : Fin 3) {a b c : Fin 3} (h1 : a ≠ b) (h2 : c ≠ a) (h3 : c ≠ b) : M i a ^ 2 + M i b ^ 2 + M i c ^ 2 = 1 := by
  have := congrFun (congrFun hM i) i
  rw [mul_apply, one_apply_eq, sum3 h1 h2 h3] at this
  simp only [transpose_apply] at this
  linear_combination this

theorem orth_mul {M N : M3 K} (hM : M * Mᵀ = 1) (hN : N * Nᵀ = 1) : M * N * (M * N)ᵀ = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N, hN, Matrix.one_mul, hM]

/-- **An integral matrix and then a nonintegral turn**: some row is large outside the slot of the pivot. -/
theorem big_start {A M : M3 K} (hA : A * Aᵀ = 1) (iA : Int O A) (hM : M * Mᵀ = 1) {s t : Fin 3} (hp : IsPivot M s t) (hn : ¬Int O M) :
    ∃ i, Big O ((A * M) i) t (height O M) := by
  have h1 : 1 < height O M := lt_of_not_ge fun h => hn (int_iff.2 h)
  obtain ⟨i, j, hij⟩ := exists_height (O := O) (A * M)
  rw [height_left hA iA] at hij
  have ct : ∀ i, O.valuation ((A * M) i t) ≤ 1 := fun i => by
    have : (A * M) i t = A i s * M s t := by
      rw [mul_apply, Finset.sum_eq_single s (fun l _ hl => by rw [hp.col l hl, mul_zero]) fun h => absurd (Finset.mem_univ _) h]
    rw [this, map_mul]
    have u : O.valuation (M s t) = 1 := by rcases hp.unit with e | e <;> rw [e] <;> simp
    rw [u, mul_one]; exact mem_iff.1 (iA i s)
  have jt : j ≠ t := by rintro rfl; exact absurd (ct i) (not_le.2 (by rw [hij]; exact h1))
  refine ⟨i, (ct i).trans_lt h1, fun l hl => ?_⟩
  by_cases lj : l = j
  · rw [lj, hij]
  rw [← hij]
  have r := row_one (orth_mul hA hM) i (a := j) (b := l) (c := t) (Ne.symm lj) jt.symm (Ne.symm hl)
  refine same_val (c := 1 - (A * M) i t ^ 2) (by linear_combination r) ?_ rfl
  rw [hij]
  refine lt_of_le_of_lt (Valuation.map_sub_le (v := O.valuation) (g := 1) (by simp) ?_) (one_lt_pow₀ h1 two_ne_zero)
  rw [map_pow]; exact pow_le_one₀ zero_le (ct i)

/-- **Two turns at D with a turn at W between them** (section 2).  `p` is a row, large outside the slot `a` of the last D pivot; `N` is an integral turn at the slot `w`,
`1 - N a r ^ 2` is a unit, where `r` is the slot of the next D pivot; `M` is a nonintegral turn there. -/
theorem across {P N M : M3 K} (hP : P * Pᵀ = 1) (hN : N * Nᵀ = 1) (hM : M * Mᵀ = 1) {a w w' r t : Fin 3} {g : O.ValueGroup} (g1 : 1 < g) {i : Fin 3}
    (b : Big O (P i) a g) (aw : a ≠ w) (rw' : r ≠ w') (pN : IsPivot N w w') (iN : Int O N) (u : O.valuation (1 - N a r ^ 2) = 1)
    (pM : IsPivot M r t) (nM : ¬Int O M) : Big O ((P * N * M) i) t (g * height O M) := by
  obtain ⟨c, c1, c2, -⟩ := third a w aw
  obtain ⟨o, o1, o2, -⟩ := third r w' rw'
  have g0 : 0 < g := lt_trans zero_lt_one g1
  have hs : ∀ j, j ≠ t → O.valuation (M w' j) = height O M ∧ O.valuation (M o j) = height O M := fun j hj =>
    ⟨(entry_height hM pM nM (Ne.symm rw') hj).1, (entry_height hM pM nM o1 hj).1⟩
  have h1 : 1 < height O M := lt_of_not_ge fun h => nM (int_iff.2 h)
  set h := height O M with hh
  have h0 : 0 < h := lt_trans zero_lt_one h1
  have pn : ∀ j, (P * N) i j = P i a * N a j + P i w * N w j + P i c * N c j := fun j => by rw [mul_apply, sum3 aw c1 c2]
  have pw : (P * N) i w' = P i w * N w w' := by rw [pn, pN.col a aw, pN.col c c2]; ring
  have unit : O.valuation (N w w') = 1 := by rcases pN.unit with e | e <;> rw [e] <;> simp
  have vw : O.valuation ((P * N) i w') = g := by rw [pw, map_mul, unit, mul_one, b.2 w aw.symm]
  have iN' : ∀ i j, O.valuation (N i j) ≤ 1 := fun i j => mem_iff.1 (iN i j)
  -- the other two coordinates after `N`, up to the small term of the slot `a`
  have small : ∀ j, O.valuation (P i a * N a j) < g := fun j => by
    rw [map_mul]; exact (mul_le_of_le_one_right' (iN' a j)).trans_lt b.1
  have lin : ∀ j, j ≠ w' → (P * N) i j = P i a * N a j + P i c * N c j := fun j hj => by rw [pn, pN.row j hj]; ring
  -- `N c r ^ 2 = 1 - N a r ^ 2` is a unit
  have colr : N a r ^ 2 + N c r ^ 2 = 1 := by
    have t' := row_one (M := Nᵀ) (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hN) r aw c1 c2
    simp only [transpose_apply] at t'
    rw [pN.row r rw'] at t'; linear_combination t'
  have rowa : N a r ^ 2 + N a o ^ 2 = 1 := by
    have t' := row_one hN a rw' o1 o2; rw [pN.col a aw] at t'; linear_combination t'
  have rowc : N c r ^ 2 + N c o ^ 2 = 1 := by
    have t' := row_one hN c rw' o1 o2; rw [pN.col c c2] at t'; linear_combination t'
  have ur : O.valuation (N c r) = 1 := by
    have : O.valuation (N c r) ^ 2 = 1 ^ 2 := by rw [← map_pow, show N c r ^ 2 = 1 - N a r ^ 2 by linear_combination colr, u, one_pow]
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).1 this
  have vr : O.valuation ((P * N) i r) = g := by
    rw [lin r rw', Valuation.map_add_eq_of_lt_right _ (by rw [map_mul O.valuation (P i c), ur, mul_one, b.2 c c1]; exact small r), map_mul, ur, mul_one, b.2 c c1]
  have vo : O.valuation ((P * N) i o) ≤ g := by
    rw [lin o o2]; exact Valuation.map_add_le _ (small o).le (by rw [map_mul, b.2 c c1]; exact mul_le_of_le_one_right' (iN' c o))
  have pm : ∀ j, (P * N * M) i j = (P * N) i r * M r j + (P * N) i w' * M w' j + (P * N) i o * M o j := fun j => by rw [mul_apply, sum3 rw' o1 o2]
  constructor
  · have : O.valuation (M r t) = 1 := by rcases pM.unit with e | e <;> rw [e] <;> simp
    rw [pm, pM.col w' (Ne.symm rw'), pM.col o o1, mul_zero, mul_zero, add_zero, add_zero, map_mul, this, mul_one, vr]
    exact lt_mul_of_one_lt_right g0 h1
  · intro j hj
    have hw := (hs j hj).1; have ho := (hs j hj).2
    rw [pm, pM.row j hj, mul_zero, zero_add]
    set X := (P * N) i w' * M w' j with hX
    set Z := (P * N) i o * M o j with hZ
    have lX : O.valuation X = g * h := by rw [hX, map_mul, vw, hw]
    have lZ : O.valuation Z ≤ g * h := by rw [hZ, map_mul, ho]; exact mul_le_mul_left vo _
    -- the product of `X + Z` and `X - Z`
    have l1 : O.valuation (X + Z) ≤ g * h := Valuation.map_add_le _ lX.le lZ
    have l2 : O.valuation (X - Z) ≤ g * h := Valuation.map_sub_le (v := O.valuation) lX.le lZ
    have colM : M w' j ^ 2 + M o j ^ 2 = 1 := by
      have t' := row_one (M := Mᵀ) (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hM) j rw' o1 o2
      simp only [transpose_apply] at t'
      rw [pM.row j hj] at t'; linear_combination t'
    have rowP := row_one (orth_mul hP hN) i rw' o1 o2
    -- `X² - Z² = M o j ² (N-row: -(w'² + o²)) + w'²`
    have key : (X + Z) * (X - Z) = (P * N) i w' ^ 2 - M o j ^ 2 * (1 - (P * N) i r ^ 2) := by
      rw [hX, hZ]; linear_combination (P * N) i w' ^ 2 * colM - M o j ^ 2 * rowP
    have v1 : O.valuation ((X + Z) * (X - Z)) = (g * h) ^ 2 := by
      have e : (X + Z) * (X - Z) = (M o j ^ 2 * (P * N) i r ^ 2) + ((P * N) i w' ^ 2 - M o j ^ 2) := by rw [key]; ring
      have a1 : O.valuation (M o j ^ 2 * (P * N) i r ^ 2) = (g * h) ^ 2 := by rw [map_mul, map_pow, map_pow, ho, vr, ← mul_pow, mul_comm]
      have g2 : g ^ 2 < (g * h) ^ 2 := pow_lt_pow_left₀ (lt_mul_of_one_lt_right g0 h1) zero_le two_ne_zero
      have h2 : h ^ 2 < (g * h) ^ 2 := pow_lt_pow_left₀ (lt_mul_of_one_lt_left h0 g1) zero_le two_ne_zero
      rw [e, Valuation.map_add_eq_of_lt_left, a1]
      rw [a1]; exact Valuation.map_sub_lt _ (by rw [map_pow, vw]; exact g2) (by rw [map_pow, ho]; exact h2)
    have gh0 : 0 < g * h := mul_pos g0 h0
    refine le_antisymm l1 ?_
    by_contra lt
    push Not at lt
    rw [map_mul, sq] at v1
    exact absurd v1 (ne_of_lt ((mul_le_mul_right l2 _).trans_lt (mul_lt_mul_of_pos_right lt gh0)))

end TwoForests
