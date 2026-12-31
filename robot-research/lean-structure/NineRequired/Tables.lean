import NineRequired.Checker

/-!
# Tables as lists of natural numbers, and what is checked

`ps`, `es`: weight and activation index of each row; `ws`: for every knot `k = 0, …, 48` the list of the values of all rows there;
`qs`: for `i = 0, …, 24` the list of `Q(i/48, j/48)`, `j = i, …, 48 - i`.
-/

open Real

namespace NineRequired

structure Data where
  ps : List ℕ
  es : List ℕ
  ws : List (List ℕ)
  qs : List (List ℕ)

namespace Data
variable (d : Data)

/-- Number of rows. -/
def m : ℕ := d.ps.length
def p (t : ℕ) : ℕ := d.ps.getD t 0
def e (t : ℕ) : ℕ := d.es.getD t 0
def w (t k : ℕ) : ℕ := (d.ws.getD k []).getD t 0
def q (i j : ℕ) : ℕ := (d.qs.getD (min i j) []).getD (max i j - min i j) 0
/-- `∑ p`. -/
def P : ℕ := d.ps.sum
/-- `U` at a knot. -/
def u (k : ℕ) : ℕ := (d.ws.getD k []).sum

/-- The active rows of the edge `(i, j)`: weight and sum of the widths at its two ends. -/
def active (i j : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | t + 1 => cond (Nat.ble (d.e t) i && Nat.ble (d.e t) j)
      ((d.p t, d.w t i + d.w t j, d.w t i + d.w t (j + 1)) :: active i j t) (active i j t)

/-- All edges with `c = i / 48`. -/
def edgesOK (i : ℕ) (Ts : List Tree) : Bool :=
  (List.range (48 - i)).all fun j => ck (d.active i j d.m) i j (d.q i j) (d.q i (j + 1)) (Ts.getD j (.c 0)) 0 1

/-- The list data have the right lengths, `0 ≤ w ≤ p`, and `w` vanishes up to the activation index. -/
def shapeOK : Bool :=
  Nat.beq d.ws.length 49 && ((List.range 49).all fun k => Nat.beq (d.ws.getD k []).length d.m &&
    (List.range d.m).all fun t => Nat.ble (d.w t k) (d.p t) && (Nat.beq (d.e t) 0 || Nat.blt (d.e t) k || Nat.beq (d.w t k) 0))

/-- The inequalities at the knots. -/
def knotsOK (L B C : ℕ) : Bool :=
  ((List.range 49).all fun i => (List.range (49 - i)).all fun j =>
      Nat.ble (d.q i j) C && Nat.ble (L + (d.q i j + (d.q i (48 - i - j) + d.q j (48 - i - j)))) (d.u i + (d.u j + d.u (48 - i - j)))) &&
    (List.range 49).all fun i => Nat.ble (B + d.q i (48 - i)) (d.u i + d.u (48 - i))

/-- A list that passes the three tests, `Ts` being the certificates for the edges. -/
structure OK (L B C : ℕ) : Prop where
  shape : d.shapeOK = true
  knots : d.knotsOK L B C = true
  edges : ∀ i < 48, ∃ Ts, d.edgesOK i Ts = true

variable {d}

theorem active_sum (i j n : ℕ) (τ δ : ℝ) : lsum (d.active i j n) τ δ =
    ∑ t ∈ Finset.range n, if d.e t ≤ i ∧ d.e t ≤ j then
      ovl (d.p t) (d.w t i + ((1 - τ) * d.w t j + τ * d.w t (j + 1))) δ else 0 := by
  induction n with
  | zero => simp [active, lsum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases h : d.e n ≤ i ∧ d.e n ≤ j
    · rw [ite_eq_left h]
      have : d.active i j (n + 1) = (d.p n, d.w n i + d.w n j, d.w n i + d.w n (j + 1)) :: d.active i j n := by
        simp only [active, Nat.ble_eq_true_of_le h.1, Nat.ble_eq_true_of_le h.2, Bool.and_self, Bool.cond_true]
      rw [this]
      unfold lsum
      rw [List.map_cons, List.sum_cons, add_comm]
      congr 2
      push_cast; ring
    · rw [ite_eq_right h, add_zero]
      have : d.active i j (n + 1) = d.active i j n := by
        have : (Nat.ble (d.e n) i && Nat.ble (d.e n) j) = false := by
          rw [← Bool.not_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact h
        simp only [active, this, Bool.cond_false]
      rw [this]

theorem q_symm (i j : ℕ) : d.q i j = d.q j i := by unfold q; rw [min_comm, max_comm]

theorem sum_getD (l : List ℕ) (n : ℕ) (h : l.length = n) : ∑ t : Fin n, ((l.getD t 0 : ℕ) : ℝ) = (l.sum : ℝ) := by
  subst h
  rw [← Nat.cast_sum]
  congr 1
  rw [← Fin.sum_univ_getElem]
  exact Finset.sum_congr rfl fun t _ => List.getD_eq_getElem _ _ t.2

/-- **A list that passes the tests is a table.** -/
theorem OK.isTable {L B C : ℕ} (h : d.OK L B C) :
    ∃ (w : Fin d.m → ℝ → ℝ), IsTable (fun t : Fin d.m => (d.p t : ℝ)) w L B C := by
  obtain ⟨hs, hk, he⟩ := h
  unfold shapeOK at hs
  rw [Bool.and_eq_true, Nat.beq_eq] at hs
  obtain ⟨h49, hs⟩ := hs
  rw [List.all_eq_true] at hs
  have hs' : ∀ k < 49, (d.ws.getD k []).length = d.m ∧ ∀ t < d.m, d.w t k ≤ d.p t ∧ (d.e t = 0 ∨ d.e t < k ∨ d.w t k = 0) := by
    intro k hk
    have := hs k (List.mem_range.2 hk)
    rw [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at this
    refine ⟨this.1, fun t ht => ?_⟩
    have := this.2 t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at this
    exact ⟨this.1, by tauto⟩
  have w0 : ∀ t k, 49 ≤ k → d.w t k = 0 := by
    intro t k hk
    unfold w; rw [List.getD_eq_default _ _ (by omega : d.ws.length ≤ k)]; rfl
  have hu : ∀ k ≤ 48, ∑ t : Fin d.m, ((d.w t k : ℕ) : ℝ) = (d.u k : ℝ) := fun k hk => sum_getD _ _ (hs' k (by omega)).1
  unfold knotsOK at hk
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hk
  have k1 : ∀ i j, i + j ≤ 48 → d.q i j ≤ C ∧
      L + (d.q i j + (d.q i (48 - i - j) + d.q j (48 - i - j))) ≤ d.u i + (d.u j + d.u (48 - i - j)) := by
    intro i j hij
    have := hk.1 i (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at this
    have := this j (List.mem_range.2 (by omega))
    rwa [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
  refine ⟨wid 48 (fun (t : Fin d.m) k => (d.w t k : ℝ)), IsGrid.isTable (p := fun t : Fin d.m => (d.p t : ℝ)) (e := fun t => d.e t) (Q := fun i j => (d.q i j : ℝ))
    ⟨by norm_num, fun t => Nat.cast_nonneg _, fun t k => Nat.cast_nonneg _, fun t k => ?_, fun t k h1 h2 => ?_,
      fun i j => by rw [q_symm], fun i j hij τ t0 t1 => ?_, fun i j k hijk => ?_, fun i j hij => ?_, fun i j hij => ?_⟩⟩
  · rcases lt_or_ge k 49 with h | h
    · exact_mod_cast ((hs' k h).2 t t.2).1
    · rw [w0 _ _ h, Nat.cast_zero]; exact Nat.cast_nonneg _
  · rcases lt_or_ge k 49 with h | h
    · rcases ((hs' k h).2 t t.2).2 with h | h | h
      · omega
      · omega
      · rw [h]; simp
    · rw [w0 _ _ h]; simp
  · obtain ⟨Ts, hT⟩ := he i (by omega)
    unfold edgesOK at hT
    rw [List.all_eq_true] at hT
    have h := ck_sound hij _ 0 1 (by norm_num) (hT j (List.mem_range.2 (by omega))) τ t0 t1
    rw [active_sum, Finset.sum_range] at h
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, div_one] at h
    exact_mod_cast h
  · have := (k1 i j (by omega)).2
    rw [show 48 - i - j = k by omega] at this
    rw [hu i (by omega), hu j (by omega), hu k (by omega)]
    have : ((L + (d.q i j + (d.q i k + d.q j k)) : ℕ) : ℝ) ≤ ((d.u i + (d.u j + d.u k) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  · have := hk.2 i (List.mem_range.2 (by omega))
    rw [Nat.ble_eq, show 48 - i = j by omega] at this
    rw [hu i (by omega), hu j (by omega)]
    have : ((B + d.q i j : ℕ) : ℝ) ≤ ((d.u i + d.u j : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  · exact_mod_cast (k1 i j hij).1

theorem P_eq : ∑ t : Fin d.m, ((d.p t : ℕ) : ℝ) = (d.P : ℝ) := sum_getD _ _ rfl

end Data

end NineRequired
