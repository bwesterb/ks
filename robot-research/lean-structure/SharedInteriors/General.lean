import SharedInteriors.Main

/-!
# How sharp the statements are, for one pair of bases

`chart` and `three_edges` say: a path of length three needs one of the products `P_s Q_s`, `P_t Q_t` to be at most one.
Here the converse (`three_iff`), and: a path of length five is always possible (`five_always`), whatever the contacts.
So no contact between two bases forces more than five, and `L_ij ≥ 5` holds for a pair whatever rays are added exactly
when both products exceed one.  The new rays may lie in coordinate planes, but never on an axis.
-/

open scoped InnerProductSpace
open TriangleRules AlternatingPaths

set_option linter.unusedSectionVars false

namespace SharedInteriors

variable {a b c u v P Q : E} {i j : Fin 4}

/-- `u` is selected in column `i` and not in column `j`. -/
def Only (a b c : E) (i j : Fin 4) (u : E) : Prop := InClass a b c i u ∧ ¬InClass a b c j u

/-- A right angle between rays of the octants `i`, `j`, in absolute values. -/
theorem orth_iff_abs (h : IsFrame a b c) (ij : i ≠ j) (hu : InClass a b c i u) (hv : InClass a b c j v) {q s t : Fin 3}
    (hq : q = col i j) (h1 : s ≠ q) (h2 : t ≠ q) (h3 : s ≠ t) : ⟪u, v⟫_ℝ = 0 ↔
      |cd a b c u q| * |cd a b c v q| = |cd a b c u s| * |cd a b c v s| + |cd a b c u t| * |cd a b c v t| := by
  refine ⟨fun o => edge_abs h ij hu hv o hq h1 h2 h3, fun o => ?_⟩
  obtain ⟨ε, k1, hε⟩ := class_abs hu
  obtain ⟨δ, k2, hδ⟩ := class_abs hv
  obtain ⟨τ, k3, t1, t2⟩ := sg_rel i j ij
  subst hq
  rw [hε, hε, hε, hδ, hδ, hδ, t1, t2 s h1, t2 t h2] at o
  have e0 := sg_sq i (col i j); have e1 := sg_sq i s; have e2 := sg_sq i t
  rw [inner_cd h _ _ h1 h2 h3]
  have ne : ε * δ * τ ≠ 0 := by
    rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl <;> rcases k3 with rfl | rfl <;> norm_num
  apply mul_left_cancel₀ ne
  linear_combination -o - ε * δ * τ * cd a b c u (col i j) * cd a b c v (col i j) * e0
    - ε * δ * τ * cd a b c u s * cd a b c v s * e1 - ε * δ * τ * cd a b c u t * cd a b c v t * e2

/-- The vector in octant `i` with absolute coordinates `y`. -/
noncomputable def mk (a b c : E) (i : Fin 4) (y : Fin 3 → ℝ) : E :=
  (sg i 0 * y 0) • a + (sg i 1 * y 1) • b + (sg i 2 * y 2) • c

theorem cd_mk (h : IsFrame a b c) (y : Fin 3 → ℝ) (r : Fin 3) : cd a b c (mk a b c i y) r = sg i r * y r := by
  obtain ⟨na, nb, nc, ab, ac, bc⟩ := h
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  fin_cases r <;> simp [cd, mk, inner_add_left, real_inner_smul_left, ab, ac, bc, ba, ca, cb, na, nb, nc]

theorem abs_mk (h : IsFrame a b c) {y : Fin 3 → ℝ} (hy : ∀ r, 0 ≤ y r) (r : Fin 3) : |cd a b c (mk a b c i y) r| = y r := by
  rw [cd_mk h, abs_mul, abs_of_nonneg (hy r)]
  have : |sg i r| = 1 := by unfold sg; split_ifs <;> simp
  rw [this, one_mul]

/-- `mk` gives a ray of column `i` that is not in column `j`. -/
theorem mk_only (h : IsFrame a b c) (ij : i ≠ j) {y : Fin 3 → ℝ} (hy : ∀ r, 0 ≤ y r) (hq : 0 < y (col i j)) {s : Fin 3}
    (hs : s ≠ col i j) (ys : 0 < y s) : Only a b c i j (mk a b c i y) := by
  have hi : InClass a b c i (mk a b c i y) := by
    have e0 : ⟪mk a b c i y, a⟫_ℝ = sg i 0 * y 0 := cd_mk h y 0
    have e1 : ⟪mk a b c i y, b⟫_ℝ = sg i 1 * y 1 := cd_mk h y 1
    have e2 : ⟪mk a b c i y, c⟫_ℝ = sg i 2 * y 2 := cd_mk h y 2
    unfold InClass
    rw [e0, e1, e2, ← mul_assoc, ← mul_assoc, ← mul_assoc, sg_sq, sg_sq, sg_sq, one_mul, one_mul, one_mul]
    have h01 := mul_nonneg (hy 0) (hy 1); have h02 := mul_nonneg (hy 0) (hy 2); have h12 := mul_nonneg (hy 1) (hy 2)
    refine ⟨h01, h02, h12, ?_⟩
    have p := mul_pos hq ys
    generalize col i j = q at *
    fin_cases q <;> fin_cases s <;> simp at hs p ⊢ <;> linarith
  refine ⟨hi, fun hj => ?_⟩
  obtain ⟨ε, k1, hε⟩ := class_abs hi
  obtain ⟨δ, k2, hδ⟩ := class_abs hj
  obtain ⟨τ, k3, t1, t2⟩ := sg_rel i j ij
  have key : ∀ r ρ, 0 < y r → sg j r = ρ * sg i r → ε = δ * ρ := by
    intro r ρ yr e
    have e' := (hε r).symm.trans (hδ r)
    rw [e, cd_mk h] at e'
    have e3 := sg_sq i r
    exact mul_right_cancel₀ yr.ne' (by linear_combination e' - (ε * y r - δ * ρ * y r) * e3)
  have r1 := key _ _ hq t1
  have r2 := key _ _ ys (t2 s hs)
  rcases k1 with rfl | rfl <;> linarith

theorem Only.coord (ij : i ≠ j) (hu : Only a b c i j u) : 0 < |cd a b c u (col i j)| :=
  abs_pos.2 (col_coord_ne ij hu.1 hu.2)

/-- Coordinates with 1 at `q`, `α` at `s` and `β` at `t`. -/
def coords (q s : Fin 3) (α β : ℝ) (r : Fin 3) : ℝ := if r = q then 1 else if r = s then α else β

/-- The right angle in ratios. -/
theorem orth_iff_rat (h : IsFrame a b c) (ij : i ≠ j) (hu : Only a b c i j u) (hv : Only a b c j i v) {q s t : Fin 3}
    (hq : q = col i j) (h1 : s ≠ q) (h2 : t ≠ q) (h3 : s ≠ t) :
    ⟪u, v⟫_ℝ = 0 ↔ rat a b c u q s * rat a b c v q s + rat a b c u q t * rat a b c v q t = 1 := by
  rw [orth_iff_abs h ij hu.1 hv.1 hq h1 h2 h3]
  have := hu.coord ij; have := hv.coord ij.symm
  rw [col_symm j i] at this
  subst hq
  unfold rat; field_simp; exact eq_comm

/-- Any ratios `α, β ≥ 0`, not both zero, occur in column `i`. -/
theorem exists_rat (h : IsFrame a b c) (ij : i ≠ j) {q s t : Fin 3} (hq : q = col i j) (h1 : s ≠ q) (h2 : t ≠ q)
    (h3 : s ≠ t) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : 0 < α ∨ 0 < β) :
    ∃ u, Only a b c i j u ∧ rat a b c u q s = α ∧ rat a b c u q t = β := by
  have y0 : ∀ r, 0 ≤ coords q s α β r := by intro r; unfold coords; split_ifs <;> [norm_num; exact hα; exact hβ]
  have yq : coords q s α β q = 1 := by simp [coords]
  have ys : coords q s α β s = α := by simp [coords, h1]
  have yt : coords q s α β t = β := by simp [coords, h2, h3.symm]
  refine ⟨mk a b c i (coords q s α β), ?_, ?_, ?_⟩
  · subst hq
    rcases n with n | n
    · exact mk_only h ij y0 (by rw [yq]; norm_num) h1 (by rw [ys]; exact n)
    · exact mk_only h ij y0 (by rw [yq]; norm_num) h2 (by rw [yt]; exact n)
  · unfold rat; rw [abs_mk h y0, abs_mk h y0, yq, ys, div_one]
  · unfold rat; rw [abs_mk h y0, abs_mk h y0, yq, yt, div_one]

section
variable (h : IsFrame a b c) (ij : i ≠ j) {q s t : Fin 3} (hq : q = col i j) (h1 : s ≠ q) (h2 : t ≠ q) (h3 : s ≠ t)
  (hP : Only a b c j i P) (hQ : Only a b c i j Q)
  (Ps : 0 < rat a b c P q s) (Pt : 0 < rat a b c P q t) (Qs : 0 < rat a b c Q q s) (Qt : 0 < rat a b c Q q t)
include h ij hq h1 h2 h3 hP hQ Ps Pt Qs Qt

/-- **The test for length three is exact**: rays `u, v` that make a path `P, u, v, Q` exist in space if and only if one
of the two products is at most one. -/
theorem three_iff : (∃ u v, Only a b c i j u ∧ Only a b c j i v ∧ ⟪P, u⟫_ℝ = 0 ∧ ⟪u, v⟫_ℝ = 0 ∧ ⟪v, Q⟫_ℝ = 0) ↔
    rat a b c P q s * rat a b c Q q s ≤ 1 ∨ rat a b c P q t * rat a b c Q q t ≤ 1 := by
  have hq' : q = col j i := by rw [col_symm]; exact hq
  constructor
  · rintro ⟨u, v, hu, hv, o1, o2, o3⟩
    exact three_edges (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..) (rat_nonneg ..)
      (rat_nonneg ..) (rat_nonneg ..) ((orth_iff_rat h ij.symm hP hu hq' h1 h2 h3).1 o1)
      ((orth_iff_rat h ij hu hv hq h1 h2 h3).1 o2) ((orth_iff_rat h ij.symm hv hQ hq' h1 h2 h3).1 o3)
  · have key : ∀ {s t : Fin 3}, s ≠ q → t ≠ q → s ≠ t → 0 < rat a b c P q s → 0 < rat a b c P q t → 0 < rat a b c Q q s →
        0 < rat a b c Q q t → rat a b c P q s * rat a b c Q q s ≤ 1 →
        ∃ u v, Only a b c i j u ∧ Only a b c j i v ∧ ⟪P, u⟫_ℝ = 0 ∧ ⟪u, v⟫_ℝ = 0 ∧ ⟪v, Q⟫_ℝ = 0 := by
      intro s t h1 h2 h3 Ps Pt Qs Qt le
      -- `A = (1/P_s, 0)`, `B = (P_s, (1 - P_s Q_s)/Q_t)`
      obtain ⟨u, hu, u1, u2⟩ := exists_rat h ij hq h1 h2 h3 (inv_pos.2 Ps).le le_rfl (Or.inl (inv_pos.2 Ps))
      obtain ⟨v, hv, v1, v2⟩ := exists_rat h ij.symm hq' h1 h2 h3 Ps.le
        (div_nonneg (sub_nonneg.2 le) Qt.le) (Or.inl Ps)
      refine ⟨u, v, hu, hv, (orth_iff_rat h ij.symm hP hu hq' h1 h2 h3).2 ?_, (orth_iff_rat h ij hu hv hq h1 h2 h3).2 ?_,
        (orth_iff_rat h ij.symm hv hQ hq' h1 h2 h3).2 ?_⟩
      · rw [u1, u2]; field_simp; ring
      · rw [u1, u2, v1, v2]; field_simp; ring
      · rw [v1, v2]; field_simp; ring
    rintro (le | le)
    · exact key h1 h2 h3 Ps Pt Qs Qt le
    · exact key h2 h1 h3.symm Pt Ps Qt Qs le

/-- **Length five is always possible**: four rays make a path `P, u₁, u₂, u₃, u₄, Q`, whatever `P` and `Q` are. -/
theorem five_always : ∃ u₁ u₂ u₃ u₄, Only a b c i j u₁ ∧ Only a b c j i u₂ ∧ Only a b c i j u₃ ∧ Only a b c j i u₄ ∧
    ⟪P, u₁⟫_ℝ = 0 ∧ ⟪u₁, u₂⟫_ℝ = 0 ∧ ⟪u₂, u₃⟫_ℝ = 0 ∧ ⟪u₃, u₄⟫_ℝ = 0 ∧ ⟪u₄, Q⟫_ℝ = 0 := by
  have hq' : q = col j i := by rw [col_symm]; exact hq
  obtain ⟨u, hu, u1, u2⟩ := exists_rat h ij hq h1 h2 h3 (inv_pos.2 Ps).le le_rfl (Or.inl (inv_pos.2 Ps))
  obtain ⟨v, hv, v1, v2⟩ := exists_rat h ij.symm hq' h1 h2 h3 Ps.le (inv_pos.2 Qt).le (Or.inl Ps)
  obtain ⟨w, hw, w1, w2⟩ := exists_rat h ij hq h1 h2 h3 le_rfl Qt.le (Or.inr Qt)
  obtain ⟨z, hz, z1, z2⟩ := exists_rat h ij.symm hq' h1 h2 h3 le_rfl (inv_pos.2 Qt).le (Or.inr (inv_pos.2 Qt))
  refine ⟨u, v, w, z, hu, hv, hw, hz, (orth_iff_rat h ij.symm hP hu hq' h1 h2 h3).2 ?_,
    (orth_iff_rat h ij hu hv hq h1 h2 h3).2 ?_, (orth_iff_rat h ij.symm hv hw hq' h1 h2 h3).2 ?_,
    (orth_iff_rat h ij hw hz hq h1 h2 h3).2 ?_, (orth_iff_rat h ij.symm hz hQ hq' h1 h2 h3).2 ?_⟩
  · rw [u1, u2]; field_simp; ring
  · rw [u1, u2, v1, v2]; field_simp; ring
  · rw [v1, v2, w1, w2]; field_simp; ring
  · rw [w1, w2, z1, z2]; field_simp; ring
  · rw [z1, z2]; field_simp; ring

end

end SharedInteriors
