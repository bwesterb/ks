import Independent.Main

/-!
# More general forms, collected

The proofs are in the files named; here they are stated once more in a form that can be read alone.
-/

open scoped InnerProductSpace Classical
open TriangleRules Exchange Cutting Interval

namespace Independent.General

variable {V : Type}

/-- **Any number of untouched bases.**  Untouched bases with a ray of `cos² ≥ 0.883` never matter; of the others one
may have two, or three if all their `cos²` are at most `0.45`.  (Contains the statements on three and four
untouched bases in math-model 007.) -/
theorem few_low {x : V → E} {F : Set (Finset V)} {v : V} (hF : Family x F v) (R : Finset (Finset V))
    (hR : ∀ t ∈ R, IsBase x t ∧ Untouched x v t)
    (hcov : ∀ t ∈ F, Untouched x v t → t ∈ R ∨ ∃ a ∈ t, 0.883 ≤ csq (x a) (x v))
    (h : R.card ≤ 2 ∨ R.card ≤ 3 ∧ ∀ t ∈ R, ∀ a ∈ t, csq (x a) (x v) ≤ 0.45) : ¬Forces x F v :=
  Independent.few_low hF R hR hcov h

/-- **Two untouched bases conflict.**  If at most two bases of the list are untouched and `v` is forced to 0, two
different touched bases have options at a right angle (math-model 007, first bullet, second sentence). -/
theorem conflict {x : V → E} {F : Set (Finset V)} {v : V} (hx : IsRays x) (hm : ∀ t ∈ F, IsBase x t ∧ v ∉ t)
    (h2 : {t ∈ F | Untouched x v t}.encard ≤ 2) (hf : Forces x F v) :
    ∃ t ∈ F, ∃ s ∈ F, t ≠ s ∧ ¬Untouched x v t ∧ ¬Untouched x v s ∧
      ∃ a ∈ t, ∃ b ∈ s, ⟪x a, x v⟫_ℝ ≠ 0 ∧ ⟪x b, x v⟫_ℝ ≠ 0 ∧ ⟪x a, x b⟫_ℝ = 0 := by
  by_contra hn
  refine twoUntouched x F v ⟨hx, hm, fun t ht s hs hne hU hU' a ha b hb h1 h2 h3 => hn ?_⟩ h2 hf
  exact ⟨t, ht, s, hs, hne, hU, hU', a, ha, b, hb, h1, h2, h3⟩

/-- **`h = 0.0223781`** may be used in the cap rule, with the exact `k` (math-model 002). -/
theorem numbers_decimal : CapRule.Numbers CapRule.kx 0.0223781 :=
  ⟨sharpNumbers.one, fun z x y a b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    (sharpNumbers.two z x y a b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).trans sharpValue.le⟩

/-- **The share of any polygon**: `a, b, c` a frame, lines at the angles `ψ 0 ≤ … ≤ ψ n = ψ 0 + π` in the plane of
`b, c`.  Any number of lines, not only two mates and two neighbours. -/
theorem polygon {a b c : E} (h : Polygon.Frame a b c) {n : ℕ} (hn : 0 < n) (ψ : ℕ → ℝ)
    (mono : ∀ j < n, ψ j ≤ ψ (j + 1)) (hψ : ψ n = ψ 0 + Real.pi) :
    1 - ∑ j ∈ Finset.range n, ft (ψ (j + 1) - ψ j) ≤ StarBases.sh
      {p | ∀ k < n, (Real.cos (ψ k) * ⟪p, b⟫_ℝ + Real.sin (ψ k) * ⟪p, c⟫_ℝ) ^ 2 < ⟪p, a⟫_ℝ ^ 2} :=
  sh_polygon h hn ψ mono hψ

end Independent.General
