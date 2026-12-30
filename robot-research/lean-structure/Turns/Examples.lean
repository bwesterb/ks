import Turns.Main

/-!
# Controls

* `nine_equality`: nine rays, two bases without a contact, three turns: all conditions hold, and the theorem on
  turns holds with equality, for every `c`.
* `once_needed`: with every path counted in both directions the statement is false.
* `not_orth_needed`: without the condition that `y`, `z` are not orthogonal the statement is false.
-/

open scoped InnerProductSpace
open TriangleRules Classical

namespace Turns

/-- A vector with whole coordinates. -/
noncomputable def vec (a : Fin 3 → ℤ) : E := !₂[(a 0 : ℝ), (a 1 : ℝ), (a 2 : ℝ)]

/-- The inner product in whole numbers. -/
def dot (a b : Fin 3 → ℤ) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem vec_inner (a b : Fin 3 → ℤ) : ⟪vec a, vec b⟫_ℝ = dot a b := by
  simp [vec, dot, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem vec_rays {n : ℕ} (a : Fin n → Fin 3 → ℤ)
    (h : ∀ i j, i ≠ j → dot (a i) (a j) ^ 2 ≠ dot (a i) (a i) * dot (a j) (a j)) (h0 : ∀ i, dot (a i) (a i) ≠ 0) :
    BowTies.IsRays fun i => vec (a i) := by
  constructor
  · intro i e
    have := vec_inner (a i) (a i)
    rw [e, inner_zero_left] at this
    exact h0 i (by exact_mod_cast this.symm)
  · intro i j hij r e
    have h1 := vec_inner (a i) (a j)
    have h2 := vec_inner (a j) (a j)
    have h3 := vec_inner (a i) (a i)
    rw [e, real_inner_smul_right, h3] at h1
    rw [e, real_inner_smul_left, real_inner_smul_right, h3] at h2
    refine h i j hij ?_
    have : (dot (a i) (a j) : ℝ) ^ 2 = dot (a i) (a i) * dot (a j) (a j) := by rw [← h1, ← h2]; ring
    exact_mod_cast this

theorem vec_cosTwoSq {n : ℕ} (a : Fin n → Fin 3 → ℤ) (i j : Fin n) :
    cosTwoSq (fun i => vec (a i)) i j =
      (1 - 2 * ((dot (a i) (a j) : ℝ) ^ 2 / (dot (a i) (a i) * dot (a j) (a j)))) ^ 2 := by
  rw [cosTwoSq, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, vec_inner, vec_inner, vec_inner]

theorem vec_cosSq {n : ℕ} (a : Fin n → Fin 3 → ℤ) (i j : Fin n) :
    cosSq (fun i => vec (a i)) i j = (dot (a i) (a j) : ℝ) ^ 2 / (dot (a i) (a i) * dot (a j) (a j)) := by
  rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, vec_inner, vec_inner, vec_inner]

theorem vec_base {n : ℕ} (a : Fin n → Fin 3 → ℤ) {B : Finset (Fin n)} (h3 : B.card = 3)
    (h : ∀ i j, i ∈ B ∧ j ∈ B ∧ i ≠ j → dot (a i) (a j) = 0) : (orthGraph fun i => vec (a i)).IsNClique 3 B := by
  refine ⟨fun i hi j hj hij => ⟨hij, ?_⟩, h3⟩
  simp only [vec_inner]; exact_mod_cast h i j ⟨hi, hj, hij⟩

/-- `1,0,0`, ..., the three rays `(-1,2,2)`, `(2,-1,2)`, `(2,2,-1)`, and the three common perpendiculars. -/
def nine : Fin 9 → Fin 3 → ℤ :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![-1,2,2], ![2,-1,2], ![2,2,-1], ![0,1,-1], ![1,0,-1], ![1,-1,0]]

/-- Its two bases. -/
def nineT : Finset (Finset (Fin 9)) := {{0, 1, 2}, {3, 4, 5}}

/-- The three turns. -/
def turn0 : Turn (Fin 9) := ⟨0, 6, 3, {0, 1, 2}, {3, 4, 5}, 1, 4⟩
def turn1 : Turn (Fin 9) := ⟨1, 7, 4, {0, 1, 2}, {3, 4, 5}, 2, 5⟩
def turn2 : Turn (Fin 9) := ⟨2, 8, 5, {0, 1, 2}, {3, 4, 5}, 0, 3⟩

/-- The turn in the other direction. -/
def Turn.rev {V : Type} (p : Turn V) : Turn V := ⟨p.z, p.m, p.y, p.C, p.B, p.w, p.u⟩

theorem nine_rays : BowTies.IsRays fun i => vec (nine i) := vec_rays nine (by decide) (by decide)

theorem nine_bases : Bases (fun i => vec (nine i)) nineT := by
  intro B hB
  simp only [nineT, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl <;> exact vec_base nine (by decide) (by decide)

theorem nine_turn {p : Turn (Fin 9)}
    (h : dot (nine p.m) (nine p.y) = 0 ∧ dot (nine p.m) (nine p.z) = 0 ∧ p.y ≠ p.z ∧
      dot (nine p.y) (nine p.z) ≠ 0 ∧ p.B ∈ nineT ∧ p.C ∈ nineT ∧ p.y ∈ p.B ∧ p.z ∈ p.C ∧ p.m ∉ p.B ∧
      p.m ∉ p.C ∧ p.u ∈ p.B ∧ p.w ∈ p.C ∧ p.u ≠ p.y ∧ p.w ≠ p.z) :
    IsTurn (fun i => vec (nine i)) nineT p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨by simp only [vec_inner]; exact_mod_cast h1, by simp only [vec_inner]; exact_mod_cast h2, h3,
    by simp only [vec_inner]; exact_mod_cast h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem nine_term (c : ℝ) {p : Turn (Fin 9)}
    (h : 9 * dot (nine p.y) (nine p.z) ^ 2 = dot (nine p.y) (nine p.y) * dot (nine p.z) (nine p.z))
    (h1 : 2 * dot (nine p.m) (nine p.w) ^ 2 = dot (nine p.m) (nine p.m) * dot (nine p.w) (nine p.w))
    (h2 : 2 * dot (nine p.m) (nine p.u) ^ 2 = dot (nine p.m) (nine p.m) * dot (nine p.u) (nine p.u)) :
    p.term c (fun i => vec (nine i)) = 1 / 9 := by
  have nz : ∀ i, (dot (nine i) (nine i) : ℝ) ≠ 0 := by
    intro i; exact_mod_cast (by decide : ∀ i, dot (nine i) (nine i) ≠ 0) i
  have e : ∀ i j (k : ℝ), k ≠ 0 → k * (dot (nine i) (nine j) : ℝ) ^ 2 =
      dot (nine i) (nine i) * dot (nine j) (nine j) →
      (dot (nine i) (nine j) : ℝ) ^ 2 / (dot (nine i) (nine i) * dot (nine j) (nine j)) = 1 / k := by
    intro i j k hk h
    rw [div_eq_div_iff (mul_ne_zero (nz i) (nz j)) hk]; linarith
  rw [Turn.term, vec_cosSq, vec_cosTwoSq, vec_cosTwoSq, e _ _ 9 (by norm_num) (by exact_mod_cast h),
    e _ _ 2 (by norm_num) (by exact_mod_cast h1), e _ _ 2 (by norm_num) (by exact_mod_cast h2)]
  norm_num

theorem nine_untouched : untouched (fun i => vec (nine i)) nineT = 1 := by
  apply le_antisymm
  · refine untouched_le.trans ?_
    rw [Finset.card_powersetCard]; decide
  · have := turn_theorem (fun i => vec (nine i)) nineT nine_rays nine_bases {turn0}
      (by simp only [Finset.mem_singleton]; rintro p rfl; exact nine_turn (by decide))
      (by simp only [Finset.mem_singleton]; rintro p rfl q rfl _ _; rfl)
    rw [Finset.sum_singleton, nine_term _ (by decide) (by decide) (by decide)] at this
    by_contra h
    have h0 : untouched (fun i => vec (nine i)) nineT = 0 := by omega
    rw [h0] at this; norm_num at this

/-- **Equality**, with all conditions of the theorem on turns. -/
theorem nine_equality (c : ℝ) :
    BowTies.IsRays (fun i => vec (nine i)) ∧ Bases (fun i => vec (nine i)) nineT ∧
    (∀ p ∈ ({turn0, turn1, turn2} : Finset (Turn (Fin 9))), IsTurn (fun i => vec (nine i)) nineT p) ∧
    (∀ p ∈ ({turn0, turn1, turn2} : Finset (Turn (Fin 9))), ∀ q ∈ ({turn0, turn1, turn2} : Finset (Turn (Fin 9))),
      p.m = q.m → p = q) ∧
    ∑ p ∈ ({turn0, turn1, turn2} : Finset (Turn (Fin 9))), max 0 (p.term c (fun i => vec (nine i))) =
      (untouched (fun i => vec (nine i)) nineT : ℝ) / 3 := by
  have d1 : turn0 ≠ turn1 := fun h => absurd (congrArg Turn.m h) (by decide)
  have d2 : turn0 ≠ turn2 := fun h => absurd (congrArg Turn.m h) (by decide)
  have d3 : turn1 ≠ turn2 := fun h => absurd (congrArg Turn.m h) (by decide)
  refine ⟨nine_rays, nine_bases, ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl | rfl) <;> exact nine_turn (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) h <;> first | rfl | exact absurd h (by decide)
  · rw [Finset.sum_insert (by simp [d1, d2]), Finset.sum_insert (by simp [d3]), Finset.sum_singleton,
      nine_term c (by decide) (by decide) (by decide), nine_term c (by decide) (by decide) (by decide),
      nine_term c (by decide) (by decide) (by decide), nine_untouched]
    norm_num

/-- **Counting every path once is needed**: with both directions of the three turns the sum is `2/3 > U/3`. -/
theorem once_needed : ∃ P : Finset (Turn (Fin 9)), (∀ p ∈ P, IsTurn (fun i => vec (nine i)) nineT p) ∧
    (untouched (fun i => vec (nine i)) nineT : ℝ) / 3 <
      ∑ p ∈ P, max 0 (p.term (209 / 400) (fun i => vec (nine i))) := by
  obtain ⟨-, -, h1, -, h2⟩ := nine_equality (209 / 400)
  have hn : turn0.rev ∉ ({turn0, turn1, turn2} : Finset (Turn (Fin 9))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> exact absurd (congrArg Turn.y h) (by decide)
  refine ⟨insert turn0.rev {turn0, turn1, turn2}, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact nine_turn (by decide)
    · exact h1 p hp
  · rw [Finset.sum_insert hn, h2, nine_term _ (by decide) (by decide) (by decide)]
    norm_num

/-- The rays for `not_orth_needed`. -/
def seven : Fin 7 → Fin 3 → ℤ :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![0,1,1], ![0,1,-1], ![1,0,1], ![1,0,-1]]

/-- **`y`, `z` not orthogonal is needed**: seven rays, the bases `{0,3,4}` and `{1,5,6}`, the path `0 - 2 - 1`; all
other conditions hold, `U = 0`, and the term is `1/3`. -/
theorem not_orth_needed :
    BowTies.IsRays (fun i => vec (seven i)) ∧
    Bases (fun i => vec (seven i)) {{0, 3, 4}, {1, 5, 6}} ∧
    ⟪vec (seven 2), vec (seven 0)⟫_ℝ = 0 ∧ ⟪vec (seven 2), vec (seven 1)⟫_ℝ = 0 ∧
    untouched (fun i => vec (seven i)) {{0, 3, 4}, {1, 5, 6}} = 0 ∧
    Turn.term (209 / 400) (fun i => vec (seven i)) ⟨0, 2, 1, {0, 3, 4}, {1, 5, 6}, 3, 5⟩ = 1 / 3 := by
  refine ⟨vec_rays seven (by decide) (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl <;> exact vec_base seven (by decide) (by decide)
  · rw [vec_inner]; exact_mod_cast (by decide : dot (seven 2) (seven 0) = 0)
  · rw [vec_inner]; exact_mod_cast (by decide : dot (seven 2) (seven 1) = 0)
  · refine untouched_zero fun P hP => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hP
    have hP' : P = {{0, 3, 4}, {1, 5, 6}} := Finset.eq_of_subset_of_card_le h1 (by rw [h2]; decide)
    refine ⟨{0, 3, 4}, by rw [hP']; simp, {1, 5, 6}, by rw [hP']; simp, by decide, 0, by simp, 1, by simp, ?_⟩
    simp only [vec_inner]; exact_mod_cast (by decide : dot (seven 0) (seven 1) = 0)
  · rw [Turn.term, vec_cosSq, vec_cosTwoSq, vec_cosTwoSq]
    norm_num [dot, seven]

end Turns
