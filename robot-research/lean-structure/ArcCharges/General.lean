import ArcCharges.Certificates

/-!
# More charges, and what a full book means

* `wordEntry`: around a ring of ANY length, even or odd, one of the two arcs at each ray, given by a word in A and B.  Price 80 if the word moves
  all three axes, 40 if it moves only two (`word_price`).  `BB...B`: 80 for every length not divisible by 3 (`allB_price`).
* `fanEntry`: a line that is carried by arcs A, about any pivots, to a line at a right angle: price 40 (`fan_price`).  No ring is needed.  H is the
  case of every other ray of an odd ring.
* `counting_le`, `counting_lt` (`Count.lean`) take any such entries, with real weights and a separate capacity for each loop.
* `no_realization`: a book whose prices reach `40 D` times the number of pivots cannot exist in space: a test for graphs.
-/

open scoped InnerProductSpace
open TriangleRules FrameRings BowTies Real

namespace ArcCharges
variable {V : Type*} {x : V → E}

/-! ### Words -/

/-- The arcs of the word `w` around the closed ring `r 0, ..., r (m - 1)`: the letter `w i` is used at the ray `r (i + 1)`. -/
def wordTurns (r : ℕ → V) (w : ℕ → Bool) (m : ℕ) : List (Turn V) := (List.range m).map fun i => ⟨r (i + 1), r i, r (i + 2), w i⟩

/-- 80 if the word moves all axes, 40 if it moves some axis, 0 otherwise. -/
def wordPrice (w : ℕ → Bool) (m : ℕ) : ℕ := if (∀ i, spin w m i ≠ i) then 80 else if (∃ i, spin w m i ≠ i) then 40 else 0

theorem lengths_word (r : ℕ → V) (w : ℕ → Bool) (m : ℕ) : lengths x (wordTurns r w m) = ∑ i ∈ Finset.range m, arcOf (fun i => x (r i)) w i := by
  unfold lengths wordTurns
  rw [List.map_map, sum_map_range]; rfl

/-- **The price of a word**, for a closed ring of any length; rays may be repeated. -/
theorem word_price {r : ℕ → V} {w : ℕ → Bool} {m : ℕ} (hm : 0 < m) (h : Closed m fun i => x (r i)) :
    (wordPrice w m : ℝ) / 40 * (π / 2) ≤ lengths x (wordTurns r w m) := by
  rw [lengths_word]
  unfold wordPrice
  split_ifs with h1 h2
  · have := half_of_moves h (w := w) h1; push_cast; linarith
  · obtain ⟨i, hi⟩ := h2
    have := quarter_of_moves h (w := w) hm hi; push_cast; linarith
  · rw [Nat.cast_zero, zero_div, zero_mul]
    refine Finset.sum_nonneg fun i _ => ?_
    unfold arcOf
    split_ifs
    · have := lineAngle_le (x (r i)) (x (r (i + 2))); linarith
    · exact lineAngle_nonneg _ _

/-- **All arcs B of a ring**: 80 for every length that is not divisible by 3, even or odd. -/
theorem allB_price {m : ℕ} (h3 : ¬3 ∣ m) : wordPrice (fun _ => true) m = 80 := by
  unfold wordPrice; exact ite_eq_left ((spin_B_moves m).2 h3)

/-- For 3, 6, 9, ... the word `BB...B` moves nothing, and this argument gives no price. -/
theorem allB_nothing (n : ℕ) : wordPrice (fun _ => true) (3 * n) = 0 := by
  unfold wordPrice; rw [spin_B]; decide

/-- The words of length 5 and their prices: with one B: 80, with two or four: 40, with three: 80 or 0. -/
theorem words_five : wordPrice (fun i => [true, false, false, false, false].getD i false) 5 = 80 ∧
    wordPrice (fun i => [true, true, false, false, false].getD i false) 5 = 40 ∧ wordPrice (fun i => [true, false, true, false, false].getD i false) 5 = 40 ∧
    wordPrice (fun i => [true, true, true, false, false].getD i false) 5 = 0 ∧ wordPrice (fun i => [true, true, false, true, false].getD i false) 5 = 80 ∧
    wordPrice (fun i => [true, true, true, true, false].getD i false) 5 = 40 ∧ wordPrice (fun _ => true) 5 = 80 := by decide

/-- A word as an entry for the counting theorem. -/
noncomputable def wordEntry (t : ℝ) (r : ℕ → V) (w : ℕ → Bool) (m : ℕ) : Entry V := ⟨t, wordTurns r w m, (wordPrice w m : ℝ) / 40⟩

/-! ### Fans -/

/-- The arcs that carry the line `y 0` to `y 1`, `y 2`, ..., `y k`, about the pivots `p 0`, `p 1`, ... -/
def fanTurns (p y : ℕ → V) (k : ℕ) : List (Turn V) := (List.range k).map fun j => ⟨p j, y j, y (j + 1), false⟩

/-- **The price of a fan**: a line that ends at a right angle to its start: 40. -/
theorem fan_price {p y : ℕ → V} {k : ℕ} (hk : 0 < k) (h : ⟪x (y 0), x (y k)⟫_ℝ = 0) : 1 * (π / 2) ≤ lengths x (fanTurns p y k) := by
  unfold lengths fanTurns
  rw [List.map_map, sum_map_range, one_mul]
  exact fan_le (y := fun j => x (y j)) hk h

/-- **More than 40**, if the first two steps are not 0 and are about different rays. -/
theorem fan_price_lt {p y : ℕ → V} {k : ℕ} (hk : 2 ≤ k) (h : ⟪x (y 0), x (y k)⟫_ℝ = 0) (h1 : x (y 1) ≠ 0) (hp : x (p 0) ≠ 0)
    (o : ∀ j < 2, ⟪x (p j), x (y j)⟫_ℝ = 0 ∧ ⟪x (p j), x (y (j + 1))⟫_ℝ = 0) (hpq : ¬Parallel (x (p 0)) (x (p 1)))
    (h01 : ¬Parallel (x (y 0)) (x (y 1))) (h12 : ¬Parallel (x (y 1)) (x (y 2))) : 1 * (π / 2) < lengths x (fanTurns p y k) := by
  unfold lengths fanTurns
  rw [List.map_map, sum_map_range, one_mul]
  exact fan_lt (y := fun j => x (y j)) hk h h1 hp (o 0 (by norm_num)).1 (o 0 (by norm_num)).2 (o 1 (by norm_num)).1 (o 1 (by norm_num)).2 hpq h01 h12

/-! ### A test for graphs -/

/-- **A graph test.**  If the bit test succeeds for a list `R` of right angles and the prices reach `40 D` times the number of pivots, then no system
of different rays has these right angles. -/
theorem no_realization [DecidableEq V] {R : V → V → Bool} {C : Book V} {P : List V} {D : ℕ} (h : bitCheck R C P D = true) (hP : P.Nodup)
    (hC : 0 < C.length) (hf : 40 * D * P.length ≤ total C) : ¬∃ x : V → E, Rays x ∧ ∀ a b, R a b = true → ⟪x a, x b⟫_ℝ = 0 := by
  rintro ⟨x, hx, hR⟩
  obtain ⟨h1, h2, h3, h4⟩ := bitCheck_load h hx hR
  have := counting_text h1 (exists_pos hC h2) h3 h4
  rw [List.toFinset_card_of_nodup hP] at this
  omega

/-- All conditions of the bit test, with a separate capacity `D v` for each loop. -/
def loopCheck [DecidableEq V] (R : V → V → Bool) (C : Book V) (P : List V) (D : V → ℕ) : Bool :=
  C.all (fun p => validB R p.2 && decide (0 < p.1) && p.2.turns.all fun τ => decide (τ.pivot ∈ P)) &&
    P.all fun v => bitB R (D v) (arcsAt C v) (ends (arcsAt C v))

/-- **The graph test with weights for the loops**: capacities `D v` that may differ from loop to loop, 0 included.  If the bit test succeeds and
the prices reach `40 ∑ D v`, no system of different rays has the right angles `R`.  Stronger than the test with one `D` (`Graph.lean`). -/
theorem no_realization_loops [DecidableEq V] {R : V → V → Bool} {C : Book V} {P : List V} {D : V → ℕ} (h : loopCheck R C P D = true)
    (hP : P.Nodup) (hC : 0 < C.length) (hf : 40 * (P.map D).sum ≤ total C) :
    ¬∃ x : V → E, Rays x ∧ ∀ a b, R a b = true → ⟪x a, x b⟫_ℝ = 0 := by
  rintro ⟨x, hx, hR⟩
  unfold loopCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := first_part hx hR h.1
  have := bit_test (R := fun a b => R a b = true) hR h1 (exists_pos hC h2) h3 (D := D) fun v hv b hb =>
    bitB_sound (List.all_eq_true.1 h.2 v (List.mem_toFinset.1 hv)) b hb
  rw [List.sum_toFinset _ hP] at this
  change total C < 40 * (P.map D).sum at this
  omega

end ArcCharges
