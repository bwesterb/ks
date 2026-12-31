import FiveOnAPlane.StatementSeven

/-! # Two finite facts about the 57 graphs (math-model 053c, section 1), evaluated by the kernel -/

open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive ThreeOnAPlane

namespace FiveOnAPlane

/-- Each set of labels without a right angle that meets all triangles misses both rays of some kept pair. -/
def keptOk (g : Case) : Bool := (enum g.rows 17).all fun O => (List.range g.k).any fun i =>
  !O.testBit (2 * i) && !O.testBit (2 * i + 1)

theorem kept_0 : (((graphs17.drop 0).take 10).all keptOk) = true := by decide +kernel
theorem kept_1 : (((graphs17.drop 10).take 10).all keptOk) = true := by decide +kernel
theorem kept_2 : (((graphs17.drop 20).take 10).all keptOk) = true := by decide +kernel
theorem kept_3 : (((graphs17.drop 30).take 10).all keptOk) = true := by decide +kernel
theorem kept_4 : (((graphs17.drop 40).take 10).all keptOk) = true := by decide +kernel
theorem kept_5 : (((graphs17.drop 50).take 10).all keptOk) = true := by decide +kernel

/-- **The kept pairs with the right angles of the graph are contradictory** in each of the 57 graphs. -/
theorem kept_pairs : ∀ g ∈ graphs17, ∀ O ∈ enum g.rows 17, ∃ i ∈ Finset.range g.k,
    O.testBit (2 * i) = false ∧ O.testBit (2 * i + 1) = false := by
  intro g hg O hO
  have e : graphs17 = (graphs17.drop 0).take 10 ++ ((graphs17.drop 10).take 10 ++ ((graphs17.drop 20).take 10 ++
      ((graphs17.drop 30).take 10 ++ ((graphs17.drop 40).take 10 ++ (graphs17.drop 50).take 10)))) := by rfl
  have h : keptOk g = true := by
    rw [e] at hg
    simp only [List.mem_append] at hg
    rcases hg with h | h | h | h | h | h
    exacts [List.all_eq_true.1 kept_0 g h, List.all_eq_true.1 kept_1 g h, List.all_eq_true.1 kept_2 g h,
      List.all_eq_true.1 kept_3 g h, List.all_eq_true.1 kept_4 g h, List.all_eq_true.1 kept_5 g h]
  have := List.all_eq_true.1 h O hO
  rw [List.any_eq_true] at this
  obtain ⟨i, hi, h⟩ := this
  exact ⟨i, by simpa using hi, by simpa using h⟩

/-- **Exactly one of the 57 graphs has more than six kept pairs**; it has seven, and it is the graph of the text. -/
theorem one_with_seven : (∀ g ∈ graphs17, g.k ≤ 7) ∧ (graphs17.filter fun g => decide (7 ≤ g.k)).length = 1 ∧
    ∀ g ∈ graphs17, 7 ≤ g.k → ∀ i ∈ Finset.range 25, ∀ j ∈ Finset.range 25, bit rows7 i j = true →
      (i < 17 ∧ j < 17 ∧ bit g.rows i j = true) ∨ (17 ≤ i ∧ i < 24 ∧ (j = 2 * (i - 17) ∨ j = 2 * (i - 17) + 1)) ∨
      (17 ≤ j ∧ j < 24 ∧ (i = 2 * (j - 17) ∨ i = 2 * (j - 17) + 1)) ∨ (i = 24 ∧ 17 ≤ j ∧ j < 24) ∨
      (j = 24 ∧ 17 ≤ i ∧ i < 24) := by decide +kernel

end FiveOnAPlane
