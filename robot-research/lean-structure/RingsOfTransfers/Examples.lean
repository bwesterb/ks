import RingsOfTransfers.Main
import TouchingIslands.Examples

/-!
# Controls

* `pentagon_sharp`: the bound for the pentagon is attained by five unit vectors in space with all the properties that the proof uses (consecutive ones
  orthogonal, the other products positive, the inequalities (2) for the ring rays): the turn at 0 is exactly `arccos (1 - ρ²)`.
* `two_steps`: `m ≥ 3` is needed: in the 31 rays of Conway and Kochen the islands of (1,2,0) and (1,4,-1) give a walk there and back with all other
  properties of a closed walk.

There is no example of a `ClosedWalk`: none is known (math-model 038c, section 5: all components in the systems on 31 and 33 rays are paths).
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake TouchingIslands Exchange.Examples TouchingIslands.Examples

namespace RingsOfTransfers.Examples

theorem pentagon_sharp {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) (hr : 3 * ρ + ρ ^ 2 - ρ ^ 3 = 1) : ∃ e : ZMod 5 → E,
    (∀ i, ‖e i‖ = 1) ∧ (∀ i, ⟪e i, e (i + 1)⟫_ℝ = 0) ∧ (∀ i j, j ≠ i + 1 → i ≠ j + 1 → 0 < ⟪e i, e j⟫_ℝ) ∧
    (∀ i, 1 ≤ ⟪e (i + 3), e i + e (i + 1)⟫_ℝ) ∧ turnAt e 0 = Real.arccos (1 - ρ ^ 2) := by
  have s0 : 0 < 1 - ρ ^ 2 := by nlinarith
  obtain ⟨s, sp, s2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 1 - ρ ^ 2 := ⟨√(1 - ρ ^ 2), Real.sqrt_pos.2 s0, Real.sq_sqrt s0.le⟩
  -- the length of the last vector: `s d = 1 - ρ`, `d = 1/√(2 - ρ²)`
  obtain ⟨d, dp, d2, sd⟩ : ∃ d : ℝ, 0 < d ∧ d ^ 2 * (2 - ρ ^ 2) = 1 ∧ s * d = 1 - ρ := by
    refine ⟨(1 - ρ) / s, div_pos (by linarith) sp, ?_, by field_simp⟩
    rw [div_pow, s2, div_mul_eq_mul_div, div_eq_one_iff_eq s0.ne']
    linear_combination (1 - ρ) * -hr
  let v : Fin 5 → E := ![!₂[s * d, s * d, -(ρ * d)], !₂[0, ρ, s], !₂[1, 0, 0], !₂[0, 1, 0], !₂[ρ, 0, s]]
  have half : ρ < 1 / 2 := by
    by_contra c
    nlinarith [mul_pos r0 r0, mul_pos (mul_pos r0 r0) (sub_pos.2 r1)]
  have t : ∀ i j, ⟪v i, v j⟫_ℝ = v i 0 * v j 0 + v i 1 * v j 1 + v i 2 * v j 2 := fun i j => BowTies.inner_coord _ _
  have g00 : ⟪v 0, v 0⟫_ℝ = 1 := by rw [t]; simp [v]; linear_combination 2 * d ^ 2 * s2 + d2
  have g11 : ⟪v 1, v 1⟫_ℝ = 1 := by rw [t]; simp [v]; linear_combination s2
  have g22 : ⟪v 2, v 2⟫_ℝ = 1 := by rw [t]; simp [v]
  have g33 : ⟪v 3, v 3⟫_ℝ = 1 := by rw [t]; simp [v]
  have g44 : ⟪v 4, v 4⟫_ℝ = 1 := by rw [t]; simp [v]; linear_combination s2
  have g01 : ⟪v 0, v 1⟫_ℝ = 0 := by rw [t]; simp [v]; ring
  have g12 : ⟪v 1, v 2⟫_ℝ = 0 := by rw [t]; simp [v]
  have g23 : ⟪v 2, v 3⟫_ℝ = 0 := by rw [t]; simp [v]
  have g34 : ⟪v 3, v 4⟫_ℝ = 0 := by rw [t]; simp [v]
  have g40 : ⟪v 4, v 0⟫_ℝ = 0 := by rw [t]; simp [v]; ring
  have g02 : ⟪v 0, v 2⟫_ℝ = 1 - ρ := by rw [t, ← sd]; simp [v]
  have g03 : ⟪v 0, v 3⟫_ℝ = 1 - ρ := by rw [t, ← sd]; simp [v]
  have g13 : ⟪v 1, v 3⟫_ℝ = ρ := by rw [t]; simp [v]
  have g14 : ⟪v 1, v 4⟫_ℝ = 1 - ρ ^ 2 := by rw [t, ← s2]; simp [v]; ring
  have g24 : ⟪v 2, v 4⟫_ℝ = ρ := by rw [t]; simp [v]
  have sy : ∀ i j, ⟪v i, v j⟫_ℝ = ⟪v j, v i⟫_ℝ := fun i j => real_inner_comm _ _
  have un : ∀ i, ⟪v i, v i⟫_ℝ = 1 → ‖v i‖ = 1 := fun i h => by
    rw [real_inner_self_eq_norm_sq] at h
    rcases sq_eq_one_iff_of_side h with k | k
    · exact k
    · linarith [norm_nonneg (v i)]
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [un 0 g00, un 1 g11, un 2 g22, un 3 g33, un 4 g44]
  · intro i
    fin_cases i
    exacts [g01, g12, g23, g34, g40]
  · have key : ∀ i j : Fin 5, 0 < ⟪v i, v j⟫_ℝ ∨ j = i + 1 ∨ i = j + 1 := by
      intro i j
      fin_cases i <;> fin_cases j <;> first
        | exact .inr (.inl rfl)
        | exact .inr (.inr rfl)
        | (left; first
            | exact g00 ▸ one_pos | exact g11 ▸ one_pos | exact g22 ▸ one_pos | exact g33 ▸ one_pos | exact g44 ▸ one_pos
            | exact lt_of_lt_of_eq (by linarith) g02.symm | exact lt_of_lt_of_eq (by linarith) g03.symm | exact lt_of_lt_of_eq r0 g13.symm
            | exact lt_of_lt_of_eq s0 g14.symm | exact lt_of_lt_of_eq r0 g24.symm
            | exact lt_of_lt_of_eq (by linarith) ((sy _ _).trans g02).symm | exact lt_of_lt_of_eq (by linarith) ((sy _ _).trans g03).symm
            | exact lt_of_lt_of_eq r0 ((sy _ _).trans g13).symm | exact lt_of_lt_of_eq s0 ((sy _ _).trans g14).symm
            | exact lt_of_lt_of_eq r0 ((sy _ _).trans g24).symm)
    intro i j h1 h2
    exact ((key i j).resolve_right fun h => h.elim h1 h2)
  · intro i
    rw [inner_add_right]
    fin_cases i
    · change 1 ≤ ⟪v 3, v 0⟫_ℝ + ⟪v 3, v 1⟫_ℝ; rw [sy 3 0, sy 3 1, g03, g13]; linarith
    · change 1 ≤ ⟪v 4, v 1⟫_ℝ + ⟪v 4, v 2⟫_ℝ; rw [sy 4 1, sy 4 2, g14, g24]; nlinarith
    · change 1 ≤ ⟪v 0, v 2⟫_ℝ + ⟪v 0, v 3⟫_ℝ; rw [g02, g03]; linarith
    · change 1 ≤ ⟪v 1, v 3⟫_ℝ + ⟪v 1, v 4⟫_ℝ; rw [g13, g14]; nlinarith
    · change 1 ≤ ⟪v 2, v 4⟫_ℝ + ⟪v 2, v 0⟫_ℝ; rw [sy 2 0, g24, g02]; linarith
  · change Real.arccos ⟪v 4, v 1⟫_ℝ = _
    rw [sy, g14]

/-- `sel` in whole numbers. -/
lemma sel_iff {p : ℤ × ℤ × ℤ} {i : Fin 31} : i ∈ sel ck (bases ck) (vec p) ↔ nr p i = true := by
  have : i ∈ used (bases ck) := by
    obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := (by decide +kernel : ∀ i : Fin 31, ∃ a b : Fin 31, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧
      dot (z i) (z a) = 0 ∧ dot (z i) (z b) = 0 ∧ dot (z a) (z b) = 0) i
    exact ⟨{i, a, b}, mem_bases.2 (SimpleGraph.is3Clique_iff.2 ⟨i, a, b, ⟨h1, ck_orth.2 h4⟩, ⟨h2, ck_orth.2 h5⟩, ⟨h3, ck_orth.2 h6⟩, rfl⟩), by simp⟩
  exact ⟨fun h => nr_iff.1 h.2, fun h => ⟨this, nr_iff.2 h⟩⟩

theorem two_steps : ∃ (S : ZMod 2 → Set (Fin 31)) (F : ZMod 2 → Finset (Fin 31)),
    (∀ k, SingleFailure (orthGraph ck) (bases ck) (S k) (F k)) ∧ (∀ k, (openCaps ck (S k)).Nonempty) ∧
    (∀ k, ∃ u ∈ S k, ∃ y, y ∉ S k ∧ S (k + 1) = insert y (S k \ {u})) ∧ Function.Injective F := by
  let p : Fin 2 → ℤ × ℤ × ℤ := ![(1, 2, 0), (1, 4, -1)]
  let F : Fin 2 → Finset (Fin 31) := ![{2, 4, 15}, {10, 18, 21}]
  have hF : ∀ k : Fin 2, failing (bases ck) (cap ck (vec (p k))) = {F k} := by intro k; fin_cases k; exacts [fail1, fail2]
  have I := fun k : Fin 2 => (island_at (hF k)).spec ck_system
  refine ⟨fun k => sel ck (bases ck) (vec (p k)), F, fun k => (I k).1, fun k => (I k).2.1 ▸ (I k).2.2, fun k => ?_, ?_⟩
  · have ex : ∀ (a b : ℤ × ℤ × ℤ) (u y : Fin 31), nr a u = true → nr a y = false → (∀ i, nr b i = true ↔ i = y ∨ nr a i = true ∧ i ≠ u) →
        ∃ u ∈ sel ck (bases ck) (vec a), ∃ y, y ∉ sel ck (bases ck) (vec a) ∧ sel ck (bases ck) (vec b) = insert y (sel ck (bases ck) (vec a) \ {u}) := by
      intro a b u y h1 h2 h3
      refine ⟨u, sel_iff.2 h1, y, fun h => by rw [sel_iff, h2] at h; exact absurd h (by decide), ?_⟩
      ext i
      rw [sel_iff, h3, Set.mem_insert_iff, Set.mem_sdiff, sel_iff, Set.mem_singleton_iff]
    fin_cases k
    · exact ex (1, 2, 0) (1, 4, -1) 21 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact ex (1, 4, -1) (1, 2, 0) 2 21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro i j h
    have ne : ({2, 4, 15} : Finset (Fin 31)) ≠ {10, 18, 21} := by decide
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd h ne, absurd h.symm ne, rfl]

end RingsOfTransfers.Examples
