import OddRings.Rotation
import OddRings.Overlap

/-!
# Controls and small lengths
-/

open scoped InnerProductSpace
open TriangleRules (E)
open Real Finset

namespace OddRings

/-! ### Lengths 3 and 5: the product is never negative -/

/-- Length 3: all diagonals are 0 and the total turn is exactly 270 degrees. -/
theorem three_exact {r : ZMod 3 → E} (h : IsRing 3 r) : (∀ i, diag r i = 0) ∧ ∑ i, turn r i = 3 * π / 2 := by
  have d : ∀ i, diag r i = 0 := fun i => by
    have q : ∀ i : ZMod 3, i - 1 = i + 1 + 1 := by decide
    have := h.orth (i + 1)
    rw [diag, real_inner_comm, q i]; exact this
  refine ⟨d, ?_⟩
  simp only [turn, d, abs_zero, arccos_zero, sum_const, card_univ, ZMod.card, nsmul_eq_mul]; push_cast; ring

/-- **Length 5: the product of the signed diagonals is at least 0 in three-space**, so the negative case begins with length 7. -/
theorem five_nonneg {r : ZMod 5 → E} (h : IsRing 5 r) : 0 ≤ ∏ i, diag r i := by
  have o01 := h.orth 0; have o12 := h.orth 1; have o23 := h.orth 2; have o34 := h.orth 3; have o40 := h.orth 4
  rw [show (0:ZMod 5) + 1 = 1 by decide] at o01
  rw [show (1:ZMod 5) + 1 = 2 by decide] at o12
  rw [show (2:ZMod 5) + 1 = 3 by decide] at o23
  rw [show (3:ZMod 5) + 1 = 4 by decide] at o34
  rw [show (4:ZMod 5) + 1 = 0 by decide] at o40
  have c : ∀ u v : E, ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ := fun u v => real_inner_comm v u
  have n : ∀ i, ⟪r i, r i⟫_ℝ = 1 := fun i => self_one (h.unit i)
  have e : ∏ i, diag r i = ⟪r 0, r 2⟫_ℝ * ⟪r 1, r 3⟫_ℝ * ⟪r 2, r 4⟫_ℝ * ⟪r 3, r 0⟫_ℝ * ⟪r 4, r 1⟫_ℝ := by
    have : (univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    rw [this, prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]
    simp only [diag]
    rw [show (0:ZMod 5) - 1 = 4 by decide, show (0:ZMod 5) + 1 = 1 by decide, show (1:ZMod 5) - 1 = 0 by decide, show (1:ZMod 5) + 1 = 2 by decide,
      show (2:ZMod 5) - 1 = 1 by decide, show (2:ZMod 5) + 1 = 3 by decide, show (3:ZMod 5) - 1 = 2 by decide, show (3:ZMod 5) + 1 = 4 by decide,
      show (4:ZMod 5) - 1 = 3 by decide, show (4:ZMod 5) + 1 = 0 by decide]
    ring
  rw [e]
  -- determinants
  have g1 := det_mul (r 0) (r 1) (r 2) (r 0) (r 1) (r 4)
  have g2 := det_mul (r 2) (r 3) (r 4) (r 0) (r 1) (r 2)
  have g3 := det_mul (r 2) (r 3) (r 4) (r 0) (r 1) (r 4)
  have g4 := det_mul (r 0) (r 1) (r 2) (r 0) (r 1) (r 2)
  have g5 := det_mul (r 0) (r 1) (r 4) (r 0) (r 1) (r 4)
  simp only [n, o01, o12, o23, o34, o40, c (r 1) (r 0), c (r 2) (r 1), c (r 3) (r 2), c (r 0) (r 4), c (r 2) (r 0), c (r 3) (r 1), c (r 4) (r 2), c (r 1) (r 4)] at g1 g2 g3 g4 g5
  generalize ⟪r 0, r 2⟫_ℝ = D0 at *
  generalize ⟪r 1, r 3⟫_ℝ = D1 at *
  generalize ⟪r 2, r 4⟫_ℝ = D2 at *
  generalize ⟪r 3, r 0⟫_ℝ = D3 at *
  generalize ⟪r 4, r 1⟫_ℝ = D4 at *
  generalize det3 (r 0) (r 1) (r 2) = x at *
  generalize det3 (r 0) (r 1) (r 4) = y at *
  generalize det3 (r 2) (r 3) (r 4) = z at *
  have h1 : D2 = x * y := by linarith
  have h2 : z * x = D0 * D1 * D2 + D3 * D4 := by linarith
  have h3 : z * y = D0 * D1 + D2 * (D3 * D4) := by linarith
  have h4 : x ^ 2 = 1 - D0 ^ 2 := by linarith
  have h5 : y ^ 2 = 1 - D4 ^ 2 := by linarith
  have a : (1 - D2 ^ 2) * (D0 * D1) = z * y * D0 ^ 2 := by
    rw [show D0 ^ 2 = 1 - x ^ 2 by linarith]; linear_combination -h3 + D2 * h2 - z * x * h1
  have b : (1 - D2 ^ 2) * (D3 * D4) = z * x * D4 ^ 2 := by
    rw [show D4 ^ 2 = 1 - y ^ 2 by linarith]; linear_combination -h2 + D2 * h3 - z * y * h1
  have key : (1 - D2 ^ 2) ^ 2 * (D0 * D1 * D2 * D3 * D4) = (z * y * D0 * D4 * x) ^ 2 := by
    calc _ = ((1 - D2 ^ 2) * (D0 * D1)) * ((1 - D2 ^ 2) * (D3 * D4)) * D2 := by ring
      _ = _ := by rw [a, b, h1]; ring
  by_cases q : 1 - D2 ^ 2 = 0
  · have x1 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg D0]
    have y1 : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg D4]
    have xy : x ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, ← h1]; linarith
    have : D0 ^ 2 = 0 := by nlinarith [sq_nonneg D0, sq_nonneg x, sq_nonneg y]
    have : D0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 this
    rw [this]; simp
  · have p : 0 < (1 - D2 ^ 2) ^ 2 := by positivity
    by_contra k; push Not at k
    have := mul_neg_of_pos_of_neg p k
    rw [key] at this
    exact absurd this (not_lt.2 (sq_nonneg _))

/-! ### A ring of length 7 with negative product -/

/-- `(cos(i f), sin(i f), √c)/√(1+c)` with `f = 4π/7`, `c = cos(3π/7)`. -/
noncomputable def seven (i : ℕ) : E :=
  (√(1 + cos (3 * π / 7)))⁻¹ • !₂[cos (i * (4 * π / 7)), sin (i * (4 * π / 7)), √(cos (3 * π / 7))]

/-- **The negative case occurs**: a ring of length 7 in which all diagonals are negative. -/
theorem negative_exists : ∃ r : ZMod 7 → E, IsRing 7 r ∧ (∀ i, diag r i < 0) ∧ ∏ i, diag r i < 0 := by
  have hp := pi_pos
  have c0 : 0 < cos (3 * π / 7) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c1 : cos (3 * π / 7) < 1 / 2 := by
    rw [← cos_pi_div_three]; exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have ip : ∀ i j : ℕ, ⟪seven i, seven j⟫_ℝ = (1 + cos (3 * π / 7))⁻¹ * (cos ((i:ℝ) * (4 * π / 7) - j * (4 * π / 7)) + cos (3 * π / 7)) := fun i j => by
    have r1 : (√(1 + cos (3 * π / 7)))⁻¹ * (√(1 + cos (3 * π / 7)))⁻¹ = (1 + cos (3 * π / 7))⁻¹ := by rw [← mul_inv, mul_self_sqrt (by linarith)]
    have r2 : √(cos (3 * π / 7)) * √(cos (3 * π / 7)) = cos (3 * π / 7) := mul_self_sqrt c0.le
    rw [seven, seven, real_inner_smul_left, real_inner_smul_right, BowTies.inner_coord, ← r1, cos_sub]
    simp only [Matrix.cons_val]
    linear_combination (√(1 + cos (3 * π / 7)))⁻¹ * (√(1 + cos (3 * π / 7)))⁻¹ * r2
  have e4 : cos (4 * π / 7) = -cos (3 * π / 7) := by rw [show 4 * π / 7 = π - 3 * π / 7 by ring, cos_pi_sub]
  have hs : Seq 7 seven := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have e : ((i + 7 : ℕ) : ℝ) * (4 * π / 7) = i * (4 * π / 7) + (2 : ℕ) * (2 * π) := by push_cast; ring
      simp only [seven]; rw [e, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
    · have := ip i i
      rw [sub_self, cos_zero, inv_mul_cancel₀ (by linarith), real_inner_self_eq_norm_sq] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    · rw [ip, show (i:ℝ) * (4 * π / 7) - (i + 1 : ℕ) * (4 * π / 7) = -(4 * π / 7) by push_cast; ring, cos_neg, e4]; ring
  have hD : ∀ i, D seven i < 0 := fun i => by
    rw [D, ip, show (i:ℝ) * (4 * π / 7) - (i + 2 : ℕ) * (4 * π / 7) = -(2 * (4 * π / 7)) by push_cast; ring, cos_neg, cos_two_mul, e4]
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    nlinarith
  have at' : ∀ n : ℕ, (fun i : ZMod 7 => seven i.val) (n : ZMod 7) = seven n := fun n => by
    simp only [ZMod.val_natCast]; exact (hs.mod n).symm
  have d : ∀ i : ZMod 7, diag (fun i : ZMod 7 => seven i.val) i < 0 := fun i => by
    have := hD (i - 1).val
    rw [D, ← at', ← at'] at this
    push_cast at this
    rw [ZMod.natCast_zmod_val, show i - 1 + 2 = i + 1 by ring] at this
    exact this
  refine ⟨fun i => seven i.val, ⟨by decide, fun i => hs.unit _, fun i => ?_⟩, d, ?_⟩
  · have := hs.orth i.val
    rw [← at', ← at' (i.val + 1)] at this
    push_cast at this
    rwa [ZMod.natCast_zmod_val] at this
  · have : ∏ i, diag (fun i : ZMod 7 => seven i.val) i = -∏ i, -diag (fun i : ZMod 7 => seven i.val) i := by
      rw [prod_neg, card_univ, ZMod.card]; norm_num
    rw [this, neg_lt_zero]
    exact prod_pos fun i _ => by linarith [d i]

/-- The rays `e₁, e₂, e₃` and three midpoints; the first midpoint is `(e₁ - e₃)/√2`. -/
noncomputable def six : Fin 6 → E :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[(√2)⁻¹, 0, -(√2)⁻¹], !₂[(√2)⁻¹, (√2)⁻¹, 0], !₂[0, (√2)⁻¹, (√2)⁻¹]]

/-- The ring of three quarter-turns, each cut into 45, 0, 45 degrees. -/
def nineAt (i : ZMod 9) : Fin 6 := (![1, 3, 1, 2, 4, 2, 0, 5, 0] : Fin 9 → Fin 6) i

/-- **The bound 270 is attained with a negative product**, with turns 0, at length 9. -/
theorem nine_sharp : ∃ (r : ZMod 9 → E) (_ : IsRing 9 r), ∏ i, diag r i < 0 ∧ ∑ i, turn r i = 3 * π / 2 := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := sqrt_two_inv
  have hp : 0 < (√2)⁻¹ := inv_pos.2 s2pos
  have sq1 : ∀ i, ⟪six i, six i⟫_ℝ = 1 := fun i => by
    fin_cases i <;> simp only [six, BowTies.inner_coord, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> linarith
  have hR : IsRing 9 fun i => six (nineAt i) := by
    refine ⟨by decide, fun i => ?_, fun i => ?_⟩
    · have := sq1 (nineAt i)
      rw [real_inner_self_eq_norm_sq] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    · have a : ∀ i : ZMod 9, (nineAt i, nineAt (i + 1)) ∈ ({(1, 3), (3, 1), (1, 2), (2, 4), (4, 2), (2, 0), (0, 5), (5, 0), (0, 1)} : Finset (Fin 6 × Fin 6)) := by decide
      have := a i
      generalize nineAt i = p at *
      generalize nineAt (i + 1) = q at *
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [six, BowTies.inner_coord, Matrix.cons_val] <;> ring
  -- the diagonals
  let w : ZMod 9 → ℝ := fun i => if i.val % 3 = 1 then 1 else if i.val = 2 then -(√2)⁻¹ else (√2)⁻¹
  have d : ∀ i, diag (fun i => six (nineAt i)) i = w i := fun i => by
    have a : ∀ i : ZMod 9, (i.val, nineAt (i - 1), nineAt (i + 1)) ∈
        ({(0, 0, 3), (1, 1, 1), (2, 3, 2), (3, 1, 4), (4, 2, 2), (5, 4, 0), (6, 2, 5), (7, 0, 0), (8, 5, 1)} : Finset (ℕ × Fin 6 × Fin 6)) := by decide
    have := a i
    simp only [diag, w]
    generalize nineAt (i - 1) = p at *
    generalize nineAt (i + 1) = q at *
    generalize i.val = n at *
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at this
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first | (rw [sq1]; norm_num) | simp [six, BowTies.inner_coord]
  have ar : arccos (√2)⁻¹ = π / 4 := by
    rw [← arccos_cos (show 0 ≤ π / 4 by positivity) (by linarith [pi_pos]), cos_pi_div_four]; congr 1; field_simp; rw [s2sq]
  refine ⟨_, hR, ?_, ?_⟩
  · rw [prod_congr rfl fun i _ => d i, prod_zmod]
    simp only [ZMod.val_natCast]
    norm_num [prod_range_succ]
  · have t : ∀ i, turn (fun i => six (nineAt i)) i = if i.val % 3 = 1 then 0 else π / 4 := fun i => by
      rw [turn, d]; simp only [w]; split_ifs <;> simp only [abs_one, arccos_one, abs_neg, abs_of_pos hp, ar]
    rw [sum_congr rfl fun i _ => t i, sum_zmod]
    simp only [ZMod.val_natCast]
    norm_num [sum_range_succ]; ring

/-! ### The hypotheses are needed -/

/-- The three coordinate vectors. -/
noncomputable def cv (i : Fin 3) : E := EuclideanSpace.single i 1

lemma cv_inner (i j : Fin 3) : ⟪cv i, cv j⟫_ℝ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [cv, BowTies.inner_coord]

/-- **Even length**: a ring of length 4 can have total turn 0. -/
theorem even_fails : ∃ r : ZMod 4 → E, (∀ i, ‖r i‖ = 1) ∧ (∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0) ∧ ∑ i, turn r i = 0 := by
  refine ⟨fun i => cv (if i.val % 2 = 0 then 0 else 1), fun i => by simp [cv], fun i => ?_, ?_⟩
  · rw [cv_inner, ite_eq_right]; revert i; decide
  · refine sum_eq_zero fun i _ => ?_
    rw [turn, diag, cv_inner, ite_eq_left (by revert i; decide)]; simp

/-- **A product at least 0 allows less than 270 degrees**: the regular rings from length 5 on. -/
theorem positive_less {m : ℕ} (hm : Odd m) (m5 : 5 ≤ m) : ∃ (r : ZMod m → E) (h : IsRing m r), haveI := h.ne; ∑ i, turn r i < 3 * π / 2 := by
  obtain ⟨r, hr, R⟩ := exists_regular hm (by omega)
  exact ⟨r, R, by have := R.ne; rw [(regular_attains hm (by omega) hr).2.2.1]; exact best_lt (by omega)⟩

/-- The places `0 1 0 1 2`. -/
def place (i : ZMod 5) : Fin 3 := if i.val = 4 then 2 else if i.val % 2 = 0 then 0 else 1

/-- Turns 0 must be excluded in `equality_one`: the ring `e₁ e₂ e₁ e₂ e₃` has equality in (1) and is not regular. -/
theorem zero_turns : ∃ (r : ZMod 5 → E) (_ : IsRing 5 r), ∑ i, half (turn r i) = π ∧ ¬IsRegular r := by
  have hR : IsRing 5 fun i => cv (place i) := ⟨by decide, fun i => by simp [cv], fun i => by
    rw [cv_inner, ite_eq_right]; revert i; decide⟩
  have T : ∀ i, turn (fun i => cv (place i)) i = if place (i - 1) = place (i + 1) then 0 else π / 2 := fun i => by
    rw [turn, diag, cv_inner]; split_ifs <;> simp
  refine ⟨_, hR, ?_, fun k => ?_⟩
  · have u : (univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    simp only [T]
    rw [u, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
      ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide), half_zero, half_right]; ring
  · obtain ⟨-, -, a, -⟩ := regular_attains (by decide : Odd 5) (by norm_num) k
    have b : ∑ i, turn (fun i => cv (place i)) i = 3 * π / 2 := by
      have u : (univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
      simp only [T]
      rw [u, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
        ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; ring
    have c := best_lt (m := 5) (by norm_num)
    rw [← a] at c; linarith

/-- **Section 3 is sharp**: three quarter-turns make a quarter-turn about the third axis. -/
theorem three_quarters : ∃ a : ℕ → ℝ, word false a 3 = quarter 1 ∧ ∑ i ∈ range 3, |a i| = 3 * π / 2 := by
  refine ⟨fun i => if i = 2 then -(π / 2) else π / 2, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [word, axis, rot, quarter, Matrix.mul_apply, Fin.sum_univ_three]
  · have := pi_pos
    have e : |π / 2| = π / 2 := abs_of_pos (by linarith)
    simp only [sum_range_succ, sum_range_zero]
    norm_num [e]; ring

/-- The third axis is needed in section 3: a quarter-turn about the first axis costs 90 degrees. -/
theorem used_axis : word false (fun _ => π / 2) 1 = rot false (π / 2) := by simp [word, axis]

/-- Length 5: the regular turn is `arccos ((√5 - 1)/2)`. -/
theorem best_five : best 5 = arccos ((√5 - 1) / 2) := by
  rw [best]; push_cast; rw [cos_pi_div_five]; congr 1; ring

/-- The overlap theorem with one ring and weight 1 is bound (1). -/
example {m : ℕ} {r : ZMod m → E} (h : IsRing m r) (K : Finset (ZMod m × Sym2 (ZMod m))) (hK : ∀ i, wedge id i ∈ K) :
    π ≤ ∑ κ ∈ K, load {()} (fun _ => 1) (fun _ => m) (fun _ => id) κ * half (wedgeTurn r κ) := by
  simpa using (overlap r {()} (fun _ => 1) (fun _ _ => zero_le_one) (fun _ => m) (fun _ => id) (fun _ _ => h) (fun _ _ => hK)).1

end OddRings
