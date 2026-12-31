import OutsideTwoPlanes.Main

/-! # More general forms: both directions present, equal directions, other weights -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies FifteenActive TwoThreefold

namespace OutsideTwoPlanes

variable {V : Type} [Fintype V] {x : V → E} {X Y : E} {A : ℕ}

set_option linter.unusedSectionVars false

/-! ### Both directions may be present -/

/-- An idle leaf: every base through it contains a ray on the line of `X`. -/
theorem mem_idle {l : V} : l ∈ idle x X Y ↔ l ∈ leaves x X Y ∧ ∀ s ∈ bases (orthGraph x), l ∈ s → ∃ w ∈ s, ∃ r : ℝ, x w = r • X := by
  simp only [idle, Finset.mem_filter]
  refine and_congr_right' ⟨fun h s hs ls => ?_, fun h ⟨s, hs, ls, n⟩ => ?_⟩
  · by_contra n
    push Not at n
    exact h ⟨s, hs, ls, n⟩
  · obtain ⟨w, ws, r, e⟩ := h s hs ls
    exact n w ws r e

/-- **`X`, `Y` arbitrary (both may be present)**: `A + e + 2 ≤ 2 |F| + (idle leaves) + [X present]`. -/
theorem both_present (hA : ActiveAtLeast A) (hx : IsKS x) (S : Dirs x X Y) :
    A + (common x X Y).card + 2 ≤ 2 * (off x X Y).card + (idle x X Y).card + if Absent x X then 0 else 1 := by
  have h1 := hA V x hx Y S.Y0
  rw [active_count S] at h1
  have h2 := one_uncovered hx S
  have h3 := leaves_le_idle S
  omega

/-- **`X` present, and every `X`-leaf also in a base without `X`**: `A + e + 2 ≤ 2 |F|`.  With `A = 18`: at least ten, for any order
and any `Y`. -/
theorem present_covered (hA : ActiveAtLeast A) (hx : IsKS x) (S : Dirs x X Y) (hc : Covered x X Y) :
    A + (common x X Y).card + 2 ≤ 2 * (off x X Y).card := by
  have h1 := hA V x hx Y S.Y0
  rw [active_count S] at h1
  have h2 := one hx S hc
  split_ifs at h1 <;> omega

theorem ten_covered (h : Enumeration) (h16 : SeventeenActive.OnlyOne16) (h17 : EighteenActive.SelectionAt17) (hx : IsKS x) (S : Dirs x X Y)
    (hc : Covered x X Y) : 10 ≤ (off x X Y).card := by
  have := present_covered (active18 h h16 h17) hx S hc; omega

/-! ### Equal directions -/

/-- **"Distinct" is not needed for the number**: for `Y` on the line of `X` the count is that of 030c itself. -/
theorem same_direction (hA : ActiveAtLeast A) (hx : IsKS x) (X0 : X ≠ 0) {r : ℝ} (r0 : r ≠ 0) : A ≤ (off x X (r • X)).card := by
  refine (hA V x hx X X0).trans (Finset.card_le_card fun v hv => ?_)
  have hv := (Finset.mem_filter.1 hv).2
  exact mem_off.2 ⟨hv, (scale0 r0 rfl).not.2 hv.1, (scale_par r0 rfl).2 hv.2⟩

/-! ### Other weights -/

/-- **The weight is the only quadratic one that vanishes on both planes**: a bilinear form `B` with `B(v,v) = 0` on `X⊥` and on `Y⊥` satisfies
`B(v,v) = c (X·v)(Y·v)` for one number `c`. -/
theorem weight_unique (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (ne : ∀ r : ℝ, Y ≠ r • X) (hX : ∀ v, ⟪X, v⟫_ℝ = 0 → B v v = 0)
    (hY : ∀ v, ⟪Y, v⟫_ℝ = 0 → B v v = 0) : ∃ c : ℝ, ∀ v, B v v = c * (⟪X, v⟫_ℝ * ⟪Y, v⟫_ℝ) := by
  have par : ∀ {X Y : E}, X ≠ 0 → (∀ r : ℝ, Y ≠ r • X) → ∃ P : E, ⟪X, P⟫_ℝ = 0 ∧ ⟪Y, P⟫_ℝ ≠ 0 := fun {X Y} X0 ne => by
    have x0 : ⟪X, X⟫_ℝ ≠ 0 := inner_self_ne_zero.2 X0
    have o : ⟪X, Y - (⟪X, Y⟫_ℝ / ⟪X, X⟫_ℝ) • X⟫_ℝ = 0 := by rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ x0, sub_self]
    refine ⟨Y - (⟪X, Y⟫_ℝ / ⟪X, X⟫_ℝ) • X, o, fun h => ?_⟩
    have : ⟪Y - (⟪X, Y⟫_ℝ / ⟪X, X⟫_ℝ) • X, Y - (⟪X, Y⟫_ℝ / ⟪X, X⟫_ℝ) • X⟫_ℝ = 0 := by
      conv_lhs => rw [inner_sub_left, real_inner_smul_left, o, h]
      simp
    exact ne _ (sub_eq_zero.1 (inner_self_eq_zero.1 this))
  obtain ⟨P, p1, p2⟩ := par X0 ne
  obtain ⟨Q, q1, q2⟩ := par (X := Y) (Y := X) Y0 fun r e => by
    have r0 : r ≠ 0 := by rintro rfl; exact X0 (by rw [e, zero_smul])
    exact ne r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
  refine ⟨(B Q P + B P Q) / (⟪Y, P⟫_ℝ * ⟪X, Q⟫_ℝ), fun v => ?_⟩
  set b := ⟪X, v⟫_ℝ / ⟪X, Q⟫_ℝ with hb
  set a := ⟪Y, v⟫_ℝ / ⟪Y, P⟫_ℝ with ha
  have eb : b * ⟪X, Q⟫_ℝ = ⟪X, v⟫_ℝ := div_mul_cancel₀ _ q2
  have ea : a * ⟪Y, P⟫_ℝ = ⟪Y, v⟫_ℝ := div_mul_cancel₀ _ p2
  obtain ⟨n, e⟩ : ∃ n, v = b • Q + a • P + n := ⟨v - (b • Q + a • P), by abel⟩
  have n1 : ⟪X, n⟫_ℝ = 0 := by
    have := congrArg (fun w => ⟪X, w⟫_ℝ) e
    simp only [inner_add_right, real_inner_smul_right, p1] at this; linarith
  have n2 : ⟪Y, n⟫_ℝ = 0 := by
    have := congrArg (fun w => ⟪Y, w⟫_ℝ) e
    simp only [inner_add_right, real_inner_smul_right, q1] at this; linarith
  have z1 := hX (a • P + n) (by rw [inner_add_right, real_inner_smul_right, p1, n1]; simp)
  have z2 := hY (b • Q + n) (by rw [inner_add_right, real_inner_smul_right, q1, n2]; simp)
  have z3 := hY Q q1
  have z4 := hX n n1
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at z1 z2
  have goal : B v v = b * a * (B Q P + B P Q) := by
    conv_lhs => rw [e]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [z3, z4] at *
    linear_combination z1 + z2
  rw [goal, ← eb, ← ea]
  field_simp

end OutsideTwoPlanes
