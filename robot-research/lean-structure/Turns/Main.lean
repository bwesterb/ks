import Turns.Sum
import Turns.Sharp

/-!
# Turns through a ray: main theorems (math-model 040)

`209/400` is the coefficient of the text; every theorem also holds for the least possible one, `c*`.
-/

open TriangleRules

namespace Turns

/-! ### The matrix inequality -/

/-- **Fact 1** (math-model 040): the sum of `(1/3 - L)₊` over the nine entries is at most `1/3`. -/
theorem fact_one : FactOne (209 / 400) := factOne admissible_c

/-- **Fact 2** (math-model 040): if an entry is 0, only entries 0 are active. -/
theorem fact_two : FactTwo (209 / 400) := factTwo admissible_c

/-- **Which coefficients.**  Fact 1 holds for `c` exactly if `c ≥ (1/12 - t²)(1+t)²/(1-3t)²` for
`0 ≤ t ≤ 1/√12`. -/
theorem factOne_iff (c : ℝ) : FactOne c ↔ Admissible c := ⟨admissible_of_factOne, factOne⟩

/-- **The least coefficient `c*`** (math-model 040): the polynomial `1 - 3r - 6r² + 9r³` has exactly one root
`r` in `[0, 1/√12]`, `c* = (1/12 - r²)(1+r)²/(1-3r)²` is the least `c` for which Fact 1 holds, and
`0.522413 < c* ≤ 0.522414`. -/
theorem least_coefficient : ∃ r : ℝ, (0 < r ∧ 12 * r ^ 2 < 1 ∧ 1 - 3 * r - 6 * r ^ 2 + 9 * r ^ 3 = 0) ∧
    (∀ s : ℝ, 0 ≤ s → 12 * s ^ 2 ≤ 1 → 1 - 3 * s - 6 * s ^ 2 + 9 * s ^ 3 = 0 → s = r) ∧
    IsLeast {c | FactOne c} ((1 / 12 - r ^ 2) * (1 + r) ^ 2 / (1 - 3 * r) ^ 2) ∧
    522413 / 1000000 < (1 / 12 - r ^ 2) * (1 + r) ^ 2 / (1 - 3 * r) ^ 2 ∧
    (1 / 12 - r ^ 2) * (1 + r) ^ 2 / (1 - 3 * r) ^ 2 ≤ 522414 / 1000000 := by
  obtain ⟨r, h0, h1, h⟩ := cubic_root
  have hl := least_at_root h0.le h1.le h
  refine ⟨r, ⟨h0, h1, h⟩, fun s hs hs1 hs' => cubic_unique hs h0.le hs1 h1.le hs' h, ?_,
    admissible_low hl.1, hl.2 admissible_up⟩
  simpa only [factOne_iff] using hl

/-- **The constant 1/3 is sharp** (math-model 040, with the converse): for an admissible `c`, the sum of
`(κ - L)₊` over the nine entries is at most `κ` for all orthogonal matrices exactly if `0 ≤ κ ≤ 1/3`. -/
theorem constant_sharp {c : ℝ} (hc : Admissible c) (κ : ℝ) :
    (∀ R, Orth R → ∑ i, ∑ j, max 0 (κ - L c R i j) ≤ κ) ↔ 0 ≤ κ ∧ κ ≤ 1 / 3 := by
  constructor
  · intro h
    have h1 := h _ third_orth
    exact ⟨le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _) h1,
      by linarith [third_sum c κ]⟩
  · rintro ⟨h0, h3⟩ R hR; exact factOne_general hc h0 h3 hR

/-- Equality in Fact 1: the matrix with diagonal `-1/3` and `2/3` elsewhere. -/
theorem factOne_equality {c : ℝ} (hc : Admissible c) :
    Orth third ∧ ∑ i, ∑ j, max 0 (1 / 3 - L c third i j) = 1 / 3 :=
  ⟨third_orth, le_antisymm (factOne hc _ third_orth) (by linarith [third_sum c (1 / 3)])⟩

/-! ### Turns -/

/-- **The theorem on turns** (math-model 040). -/
theorem turn_theorem : TurnTheorem (209 / 400) := turnTheorem admissible_c

/-- The same for every admissible coefficient, so also for `c*`. -/
theorem turn_theorem_general {c : ℝ} (hc : FactOne c) : TurnTheorem c :=
  turnTheorem (admissible_of_factOne hc)

/-- **Fewer conditions**: that `y ≠ z` and that `m` is not in `B` and not in `C` is not needed. -/
theorem turn_theorem_weak {c : ℝ} (hc : FactOne c) {V : Type} (x : V → E) (T : Finset (Finset V))
    (hx : BowTies.IsRays x) (hT : Bases x T) (P : Finset (Turn V)) (hP : ∀ p ∈ P, IsWeakTurn x T p)
    (h : ∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q) :
    ∑ p ∈ P, max 0 (p.term c x) ≤ untouched x T / 3 :=
  turns_weak (admissible_of_factOne hc) hx hT P hP h

/-- **Inequality (3)** (math-model 040): one term per ray. -/
theorem ray_sum : RaySum (209 / 400) := raySum admissible_c

theorem ray_sum_general {c : ℝ} (hc : FactOne c) : RaySum c := raySum (admissible_of_factOne hc)

/-- **Low rays**, sharper than math-model 040: `(1 + c) ∑ D(u, v) ≥ (L - U - S)/3`. -/
theorem low_sum : LowSum (209 / 400) := lowSum admissible_c

theorem low_sum_general {c : ℝ} (hc : FactOne c) : LowSum c := lowSum (admissible_of_factOne hc)

open Classical in
/-- **Low rays** as in math-model 040: `(1 + c) ∑ D(u, v) + S ≥ (L - U)/3`. -/
theorem low_sum_text {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (hx : BowTies.IsRays x)
    (hT : ∀ B, B ∈ T ↔ (orthGraph x).IsNClique 3 B) :
    (((lowTurns x T).card : ℝ) - untouched x T) / 3 ≤
      (1 + 209 / 400) * ∑ u with Low x T u, ∑ v ∈ extras x T u, D x T u v + (sameQuarter x T).card := by
  have := low_sum x T hx hT
  have h : (0 : ℝ) ≤ (sameQuarter x T).card := Nat.cast_nonneg _
  linarith

end Turns
