import FifthNeighbour.Main
import QuadrantSwitches.Examples

/-! Controls.  Whole-number rays, computed in the kernel with the checker of `QuadrantSwitches.Examples`. -/

open scoped InnerProductSpace
open TriangleRules BowTies QuadrantSwitches
open QuadrantSwitches.Examples hiding L6 T6 ok6

namespace FifthNeighbour.Examples

/-- Eighteen rays with the pole `(0,0,1)`, four horizontals and the first shape: the repeated rays `(1,0,1)`, `(-1,-1,1)` lie in
one base. -/
def LT : List Z3 := [(0, 0, 1), (0, 1, 0), (1, 0, 0), (-1, 1, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1), (-1, 0, 1), (0, -1, 1),
  (1, 1, 1), (-1, 1, 1), (-1, -1, 1), (1, -1, 1), (-1, 2, 1), (-1, -2, 1), (2, -1, 1), (1, 2, 1), (-2, 1, 1)]
def TT : List (Fin 18 × Fin 18 × Fin 18) :=
  [(0, 1, 2), (0, 3, 4), (1, 5, 7), (2, 6, 8), (5, 10, 14), (5, 11, 13), (6, 11, 15), (7, 12, 16), (8, 9, 17)]

/-- The second shape: the repeated rays `(1,0,1)`, `(1,-1,1)` lie in no common base. -/
def LA : List Z3 := [(0, 0, 1), (0, 1, 0), (1, 0, 0), (-1, 1, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1), (-1, 0, 1), (0, -1, 1),
  (1, 1, 1), (-1, 1, 1), (-1, -1, 1), (1, -1, 1), (-1, 2, 1), (-1, -2, 1), (-2, -1, 1), (1, 2, 1), (-2, 1, 1)]
def TA : List (Fin 18 × Fin 18 × Fin 18) :=
  [(0, 1, 2), (0, 3, 4), (1, 5, 7), (2, 6, 8), (5, 10, 14), (5, 11, 13), (6, 12, 15), (7, 12, 16), (8, 9, 17)]

/-- `c` is a choice of 1s without `v` that meets all listed bases. -/
def okChoice {n : ℕ} (L : List Z3) (T : List (Fin n × Fin n × Fin n)) (v : Fin n) (c : List (Fin n)) : Bool :=
  !c.contains v && (c.all (fun i => c.all fun j => i == j || !ob L i j) &&
    T.all fun t => c.contains t.1 || (c.contains t.2.1 || c.contains t.2.2))

theorem can_zero {n : ℕ} (L : List Z3) (T : List (Fin n × Fin n × Fin n)) (hg : good L T = true) (hf : full L T = true)
    {v : Fin n} {c : List (Fin n)} (h : okChoice L T v c = true) : ¬CannotBeZero (sys L : Fin n → E) v := by
  intro q
  simp only [okChoice, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, beq_iff_eq, ob, decide_eq_false_iff_not,
    List.contains_iff_mem] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨t, ht, hm⟩ := q {i | i ∈ c} (fun i hi j hj ne e => (h2 i hi j hj).resolve_left ne ((sys_orth L).1 e))
    (fun h => by
      have h : v ∈ c := h
      rw [← List.contains_iff_mem, h1] at h; exact Bool.false_ne_true h)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ((mem_all L T hg hf t).1 ht))
  rcases h3 s hs with h | h | h
  · exact hm _ (by simp) h
  · exact hm _ (by simp) h
  · exact hm _ (by simp) h

theorem neighbours_eq {n : ℕ} (L : List Z3) (v : Fin n) : (neighbours (sys L : Fin n → E) v).card =
    (Finset.univ.filter fun w => v ≠ w ∧ Exchange.Examples.dot (pt L v) (pt L w) = 0).card := by
  congr 1; ext w
  unfold neighbours
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ => sys_orth L

set_option maxRecDepth 100000 in
theorem okT : good LT TT = true ∧ full LT TT = true ∧ raysOK LT 18 = true ∧ okChoice LT TT 0 [1, 4, 8, 11, 14, 16] = true := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem okA : good LA TA = true ∧ full LA TA = true ∧ raysOK LA 18 = true ∧ okChoice LA TA 0 [2, 3, 5, 12, 17] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **"`v` cannot be zero" is needed, first shape**: five bases on thirteen rays, four neighbours; two rays occur twice, in one
common base. -/
theorem first_shape : IsRays (sys LT : Fin 18 → E) ∧
    (untouched (sys LT : Fin 18 → E) (allBases (sys LT)) (sys LT (0 : Fin 18))).card = 5 ∧
    (usedRays (sys LT : Fin 18 → E) (allBases (sys LT)) (sys LT (0 : Fin 18))).card = 13 ∧
    (neighbours (sys LT : Fin 18 → E) 0).card = 4 ∧ ¬CannotBeZero (sys LT : Fin 18 → E) 0 ∧
    mult (sys LT : Fin 18 → E) (allBases (sys LT)) (sys LT (0 : Fin 18)) 5 = 2 ∧
    mult (sys LT : Fin 18 → E) (allBases (sys LT)) (sys LT (0 : Fin 18)) 11 = 2 ∧
    ({5, 11, 13} : Finset (Fin 18)) ∈ untouched (sys LT : Fin 18 → E) (allBases (sys LT)) (sys LT (0 : Fin 18)) := by
  obtain ⟨g, f, r, c⟩ := okT
  refine ⟨isRays LT r, ?_, ?_, ?_, can_zero LT TT g f c, ?_, ?_, ?_⟩
  · rw [free_eq LT TT g f]; decide +kernel
  · rw [used_eq LT TT g f]; decide +kernel
  · rw [neighbours_eq]; decide +kernel
  · rw [mult_eq LT TT g f]; decide +kernel
  · rw [mult_eq LT TT g f]; decide +kernel
  · rw [free_eq LT TT g f]; decide +kernel

set_option maxRecDepth 100000 in
/-- **"`v` cannot be zero" is needed, second shape**: two rays occur twice, in no common base. -/
theorem second_shape : IsRays (sys LA : Fin 18 → E) ∧
    (untouched (sys LA : Fin 18 → E) (allBases (sys LA)) (sys LA (0 : Fin 18))).card = 5 ∧
    (usedRays (sys LA : Fin 18 → E) (allBases (sys LA)) (sys LA (0 : Fin 18))).card = 13 ∧
    (neighbours (sys LA : Fin 18 → E) 0).card = 4 ∧ ¬CannotBeZero (sys LA : Fin 18 → E) 0 ∧
    mult (sys LA : Fin 18 → E) (allBases (sys LA)) (sys LA (0 : Fin 18)) 5 = 2 ∧
    mult (sys LA : Fin 18 → E) (allBases (sys LA)) (sys LA (0 : Fin 18)) 12 = 2 ∧
    ∀ t ∈ untouched (sys LA : Fin 18 → E) (allBases (sys LA)) (sys LA (0 : Fin 18)), ¬((5 : Fin 18) ∈ t ∧ (12 : Fin 18) ∈ t) := by
  obtain ⟨g, f, r, c⟩ := okA
  refine ⟨isRays LA r, ?_, ?_, ?_, can_zero LA TA g f c, ?_, ?_, ?_⟩
  · rw [free_eq LA TA g f]; decide +kernel
  · rw [used_eq LA TA g f]; decide +kernel
  · rw [neighbours_eq]; decide +kernel
  · rw [mult_eq LA TA g f]; decide +kernel
  · rw [mult_eq LA TA g f]; decide +kernel
  · rw [free_eq LA TA g f]; exact Finset.filter_eq_empty_iff.1 (by decide +kernel)

set_option maxRecDepth 100000 in
/-- **The hypotheses of the theorem can be met**: 31 rays, `(0,0,1)` cannot be zero, five untouched bases on thirteen rays; here
`(0,0,1)` has eight neighbours. -/
theorem hypotheses_met : IsRays (sys L5 : Fin 31 → E) ∧ CannotBeZero (sys L5 : Fin 31 → E) 0 ∧
    (untouched (sys L5 : Fin 31 → E) (allBases (sys L5)) (sys L5 (0 : Fin 31))).card = 5 ∧
    (usedRays (sys L5 : Fin 31 → E) (allBases (sys L5)) (sys L5 (0 : Fin 31))).card = 13 ∧
    (neighbours (sys L5 : Fin 31 → E) 0).card = 8 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := sharp_five
  exact ⟨h1, h2, h3, h4, by rw [neighbours_eq]; decide +kernel⟩

/-- 32 rays for which `(0,0,1)` cannot be zero. -/
def L6 : List Z3 := [(0, 0, 1), (1, 1, 0), (-1, 1, 0), (1, 0, 0), (0, 1, 0), (-1, 2, 0), (2, 1, 0), (1, 1, 1), (-1, 1, 1),
  (-1, -1, 1), (1, -1, 1), (0, 1, 1), (-1, 0, 1), (0, -1, 1), (1, 0, 1), (-2, 1, 1), (1, -2, 1), (2, 1, 1), (-1, 2, 1),
  (-2, -1, 1), (-2, 0, 1), (-1, -1, 2), (-1, 0, 2), (-1, 1, 2), (0, -2, 1), (0, -1, 2), (0, 1, 2), (0, 2, 1), (1, -1, 2),
  (1, 0, 2), (1, 1, 2), (2, 0, 1)]
def T6 : List (Fin 32 × Fin 32 × Fin 32) :=
  [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 8, 28), (1, 10, 23), (2, 7, 21), (2, 9, 30), (3, 11, 13), (3, 24, 26), (3, 25, 27),
   (4, 12, 14), (4, 20, 29), (4, 22, 31), (7, 12, 16), (7, 13, 15), (8, 13, 17), (9, 14, 18), (10, 11, 19)]

set_option maxRecDepth 100000 in
theorem ok6 : good L6 T6 = true ∧ full L6 T6 = true ∧ raysOK L6 32 = true ∧ fails L6 0 T6 [] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Six neighbours occur**: 32 rays, `(0,0,1)` cannot be zero, five untouched bases on thirteen rays, exactly six neighbours.  So the
number five in the theorem cannot be raised above six.  (Not a Kochen-Specker system.) -/
theorem six_occur : IsRays (sys L6 : Fin 32 → E) ∧ CannotBeZero (sys L6 : Fin 32 → E) 0 ∧
    (untouched (sys L6 : Fin 32 → E) (allBases (sys L6)) (sys L6 (0 : Fin 32))).card = 5 ∧
    (usedRays (sys L6 : Fin 32 → E) (allBases (sys L6)) (sys L6 (0 : Fin 32))).card = 13 ∧
    (neighbours (sys L6 : Fin 32 → E) 0).card = 6 := by
  obtain ⟨g, f, r, c⟩ := ok6
  refine ⟨isRays L6 r, cannot L6 T6 g f c, ?_, ?_, ?_⟩
  · rw [free_eq L6 T6 g f]; decide +kernel
  · rw [used_eq L6 T6 g f]; decide +kernel
  · rw [neighbours_eq]; decide +kernel

/-! ### The three right angles do not contradict each other -/

/-- The slopes `X₀ … X₃`, `Y₀ … Y₃` and the third members of the text, from the heights `A` and the cotangent `D`. -/
noncomputable def outer (D : ℝ) (A : ℝ) (i : ZMod 4) : ℝ × ℝ := rot i (-A, -((A + 1 / A) / D))
noncomputable def inner' (D : ℝ) (A : ℝ) (i : ZMod 4) : ℝ × ℝ := rot i (-A, D * (A + 1 / A))

/-- **First shape**: with `K⁴ = K² + 1`, `D = 1/K³` and the heights of (4), the three right angles of section 2 hold for every
`A > 0`: a contradiction needs sections 3 and 4. -/
theorem angles_first {K A : ℝ} (_ : 0 < K) (k : K ^ 4 = K ^ 2 + 1) (hA : 0 < A) :
    FifthNeighbour.dot (outer (1 / K ^ 3) (K ^ 3 * A) 1) (outer (1 / K ^ 3) (K ^ 2 * A) 2) = -1 ∧
    FifthNeighbour.dot (outer (1 / K ^ 3) (K ^ 2 * A) 2) (outer (1 / K ^ 3) (K * A) 3) = -1 ∧
    FifthNeighbour.dot (outer (1 / K ^ 3) (K * A) 3) (outer (1 / K ^ 3) A 0) = -1 := by
  unfold outer
  simp only [rot0, rot1, rot2, rot3, FifthNeighbour.dot]
  refine ⟨?_, ?_, ?_⟩
  · field_simp; linear_combination -k
  · field_simp; linear_combination -k
  · field_simp; linear_combination -k

/-- **Second shape**: with `U = K²`, `U³ = 2U² + 1`, `D = (U - 1)/K` and the heights of (5). -/
theorem angles_second {K A : ℝ} (hK : 1 < K) (k : (K ^ 2) ^ 3 = 2 * (K ^ 2) ^ 2 + 1) (hA : 0 < A) :
    FifthNeighbour.dot (outer ((K ^ 2 - 1) / K) (K ^ 2 * A) 2) (outer ((K ^ 2 - 1) / K) (K * A) 3) = -1 ∧
    FifthNeighbour.dot (outer ((K ^ 2 - 1) / K) (K * A) 3) (outer ((K ^ 2 - 1) / K) A 0) = -1 ∧
    FifthNeighbour.dot (inner' ((K ^ 2 - 1) / K) A 0) (inner' ((K ^ 2 - 1) / K) (K ^ 2 * ((K ^ 2 - 1) / K) * A) 1) = -1 := by
  have d : 0 < K ^ 2 - 1 := by nlinarith
  have hK0 : 0 < K := by linarith
  unfold outer inner'
  simp only [rot0, rot1, rot2, rot3, FifthNeighbour.dot]
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; linear_combination -k

/-! ### One selection is not enough -/

/-- The table of `R₃` alone does not exclude every `a`, nor does the table of `R₄`. -/
theorem both_needed {U W : ℝ} (hU : U ^ 3 - 2 * U ^ 2 - 1 = 0) (hW : W = U / (U ^ 2 - U + 1)) :
    (∃ a > 0, ∃ m : ℕ, (U + 1 / a) / (U - 1) * W ^ m = 1) ∧ ∃ a > 0, ∃ n : ℕ, 1 / (U * a) * (1 - W) ^ n = 1 := by
  obtain ⟨b1, b2⟩ := cubic_bounds hU
  have V0 : 0 < U ^ 2 - U + 1 := by nlinarith
  have hW' : W = (U - 1) / 2 := by rw [hW, div_eq_div_iff V0.ne' (by norm_num)]; linear_combination -hU
  have d0 : 0 < U - 1 := by linarith
  have e0 : 0 < 4 / (U - 1) - U := by rw [sub_pos, lt_div_iff₀ d0]; nlinarith
  constructor
  · refine ⟨1 / (4 / (U - 1) - U), by positivity, 2, ?_⟩
    rw [one_div_one_div, hW']; field_simp; norm_num
  · exact ⟨1 / U, by positivity, 0, by field_simp⟩

end FifthNeighbour.Examples
