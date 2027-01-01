import RestoredHoles.Main

/-!
# Consequences and controls
-/

open Finset TriangleRules SeventyTwo HoleLimits
namespace RestoredHoles

/-- **062h, in particular**: thirty rays in bases for which two holes do not suffice have 70 to 75 right angles. -/
theorem obstruction (T : Tables) {V : Type} [Fintype V] {x : V → E} (hx : Rays x) (h30 : Fintype.card V = 30) (hc : ∀ v, Covered x v)
    (no : ¬HolesSuffice x 2) : 70 ≤ angles x ∧ angles x ≤ 75 := by
  refine ⟨?_, SeventyFive.table.2.2.2.2.1 V x hx h30⟩
  by_contra h
  exact no (sixtyNine T V x hx h30 hc (by omega))

/-- A Kochen-Specker system of thirty rays in bases with at most 69 right angles has two holes, and the bases through them number three at least. -/
theorem ks_thirty (T : Tables) {V : Type} [Fintype V] {x : V → E} (hK : IsKS x) (h30 : Fintype.card V = 30) (hc : ∀ v, Covered x v)
    (h69 : angles x ≤ 69) : ∃ H : Finset V, H.card ≤ 2 ∧ Holes x H ∧ 3 ≤ ∑ v ∈ H, mult x v := by
  obtain ⟨H, h1, h2⟩ := sixtyNine T V x ⟨hK.ne_zero, hK.not_parallel⟩ h30 hc h69
  exact ⟨H, h1, h2, weight_three hK h2⟩

/-- The table of 062h §2: the numbers of the slots in circular order. -/
theorem slots : (List.range 4).map (num 4 2) = [2, 2, 2, 2] ∧ (List.range 5).map (num 5 2) = [1, 2, 1, 0, 0] ∧
    (List.range 6).map (num 6 3) = [0, 0, 0, 0, 0, 0] := by decide

/-- The case `p = 8`, `h = 5` attains 5240 exactly: the smallest saving in the text. -/
theorem tight : let p : ℤ := 8; let h : ℤ := 5; let M := 4 * p + 6 * h - 2 * (DenseStarts.Uhand 13 : ℤ)
    M = 14 ∧ 410 * p + 140 * M + 412 * max 0 (M - 2 * p) = 5240 := by decide

/-- Without restorations the allowance at 69 right angles is above three; with 5240 millionths it is below. -/
theorem allowance_values : 3 < 42 * ka + 18 * kb ∧ 42 * ka + 18 * kb ≤ 3.0050999624 ∧ 42 * ka + 18 * kb - 5240 * mil ≤ 2.999859963 := by
  unfold ka kb mil; norm_num

/-- The pair (0, 1) needs the restorations counted at the zero: alone, a slot numbered one opposite to a zero costs 70. -/
theorem opposite : earn 1 0 = -70 ∧ earn 1 0 + earn 0 1 = 206 ∧ earn 1 2 = 205 + 140 ∧ earn 0 2 = 552 := by decide

end RestoredHoles
