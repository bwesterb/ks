import TypeCosts.Sharp

/-!
# Implication takes three bases, equality takes six (math-model 057): the minima

The lower bounds are in `Rays.lean`: `row_one`, `forbid_oneZero`, `row_two`, `equality_needs_six`; the examples in `Sharp.lean`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace TypeCosts

theorem least_of {T : Finset (Bool × Bool)} {m n e : ℕ}
    (hlow : ∀ {V : Type} {x : V → E} {F : Finset (Finset V)} {u v : V}, IsRays x → (∀ t ∈ F, IsBase x t) → u ≠ v → ⟪x u, x v⟫_ℝ ≠ 0 →
      HasType (orthGraph x) F u v T → m ≤ F.card)
    (hex : ∃ (x : Fin 17 → E) (F : Finset (Finset (Fin 17))) (u v : Fin 17), IsExample x F u v T m n e) : LeastBases T m := by
  constructor
  · obtain ⟨x, F, u, v, h⟩ := hex
    exact ⟨_, x, F, u, v, h.isRays, h.base, h.ne, h.notOrth, h.type, h.bases⟩
  · rintro _ ⟨V, x, F, u, v, h1, h2, h3, h4, h5, rfl⟩
    exact hlow h1 h2 h3 h4 h5

theorem root_lt : √8 / 3 < 1 := by
  rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num

/-- **First column of the table of 057**: the least numbers of bases are 2, 3, 6. -/
theorem minima : LeastBases {(false, false), (false, true), (true, false)} 2 ∧ LeastBases {(false, false), (false, true), (true, true)} 3 ∧
    LeastBases {(false, false), (true, true)} 6 := by
  refine ⟨least_of (n := 8) (e := 5) (fun hx hF hne ho ht => (row_one hx hF hne ho fun k => ?_).1) ?_,
    least_of (n := 10) (e := 6) (fun hx hF hne _ ht => (row_two hx hF hne fun k => ?_).1) ?_,
    least_of (n := 17) (e := 10) (fun hx hF hne _ ht => equality_needs_six hx hF hne (fun k => ?_) fun k => ?_) ?_⟩
  · exact absurd ((ht _ _).1 k) (by decide)
  · obtain ⟨x, F, u, v, h, -⟩ := sharp_one (p := 1 / 3) (by norm_num) le_rfl; exact ⟨x, F, u, v, h⟩
  · exact absurd ((ht _ _).1 k) (by decide)
  · obtain ⟨x, F, u, v, h, -⟩ := sharp_two (p := √8 / 3) le_rfl root_lt; exact ⟨x, F, u, v, h⟩
  · exact absurd ((ht _ _).1 k) (by decide)
  · exact absurd ((ht _ _).1 k) (by decide)
  · obtain ⟨x, F, u, v, h, -⟩ := sharp_three (p := √8 / 3) le_rfl root_lt; exact ⟨x, F, u, v, h⟩

end TypeCosts
