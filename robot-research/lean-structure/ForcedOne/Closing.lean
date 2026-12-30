import ForcedOne.Planar

/-! # The closing direction for the mistakes at a ray `u` -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive

namespace ForcedOne

lemma Closed.of_smul {v z y : E} {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (h : Closed v (r • z) (s • y)) :
    Closed v z y := by
  have key : ∀ {t : ℝ} (w c : E), t ≠ 0 → (⟪c, t • w⟫_ℝ = 0 ↔ ⟪c, w⟫_ℝ = 0) := fun w c ht => by
    rw [real_inner_smul_right]; simp [ht]
  rcases h with h | h | ⟨a, b, ha, hb, h1, h2, h3, h4⟩
  · exact Or.inl (symm0 ((key _ _ hr).1 (symm0 h)))
  · exact Or.inr (Or.inl (symm0 ((key _ _ hs).1 (symm0 h))))
  · exact Or.inr (Or.inr ⟨a, b, ha, hb, (key _ _ hr).1 h1, (key _ _ hs).1 h2, h3, h4⟩)

/-- `z ⟂ a`, `y ⟂ b` for a base `u, a, b`: seen from `u`, the rays `z` and `y` are at a right angle. -/
lemma cross_of_base {u a b z y : E} (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (au : ⟪a, u⟫_ℝ = 0)
    (bu : ⟪b, u⟫_ℝ = 0) (ab : ⟪a, b⟫_ℝ = 0) (az : ⟪a, z⟫_ℝ = 0) (by' : ⟪b, y⟫_ℝ = 0) :
    ⟪u, u⟫_ℝ * ⟪z, y⟫_ℝ = ⟪u, z⟫_ℝ * ⟪u, y⟫_ℝ := by
  obtain ⟨r, s, rfl⟩ := mem_span_pair hu hb ha (symm0 bu) au ab az
  obtain ⟨r', s', rfl⟩ := mem_span_pair hu ha hb (symm0 au) bu (symm0 ab) by'
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, symm0 au, symm0 bu,
    symm0 ab, bu]
  ring

/-- **The closing direction.**  Two to four mistakes `pt k false`, `pt k true` at the ray `u`, with mates
`m k false`, `m k true`: some direction `v` is at right angles to rays of two different mistakes and closes
every mistake. -/
theorem closing_direction {ι : Type} [Fintype ι] (h4 : Fintype.card ι ≤ 4) {i0 i1 : ι} (h01 : i0 ≠ i1)
    {u : E} (hu : u ≠ 0) {pt m : ι → Bool → E} (hpt : ∀ k b, pt k b ≠ 0) (hm : ∀ k b, m k b ≠ 0)
    (mu : ∀ k b, ⟪m k b, u⟫_ℝ = 0) (mm : ∀ k, ⟪m k false, m k true⟫_ℝ = 0)
    (mp : ∀ k b, ⟪m k b, pt k b⟫_ℝ = 0) (pu : ∀ k b, ∀ r : ℝ, pt k b ≠ r • u)
    (pp : ∀ i j, i ≠ j → ∀ b b', ∀ r : ℝ, pt j b' ≠ r • pt i b) :
    ∃ i j, i ≠ j ∧ ∃ b b' v, v ≠ 0 ∧ ⟪pt i b, v⟫_ℝ = 0 ∧ ⟪pt j b', v⟫_ℝ = 0 ∧
      ∀ k, Closed v (pt k false) (pt k true) := by
  classical
  have cross : ∀ k, ⟪u, u⟫_ℝ * ⟪pt k false, pt k true⟫_ℝ = ⟪u, pt k false⟫_ℝ * ⟪u, pt k true⟫_ℝ :=
    fun k => cross_of_base hu (hm k false) (hm k true) (mu k _) (mu k _) (mm k) (mp k _) (mp k _)
  by_cases plane : ∃ i j, i ≠ j ∧ ∃ b b' d, d ≠ 0 ∧ ⟪d, u⟫_ℝ = 0 ∧ ⟪pt i b, d⟫_ℝ = 0 ∧ ⟪pt j b', d⟫_ℝ = 0
  · obtain ⟨i, j, hij, b, b', d, d0, du, h1, h2⟩ := plane
    exact ⟨i, j, hij, b, b', d, d0, h1, h2, fun k =>
      closed_of_axis (hpt _ _) (hpt _ _) hu (symm0 du) (cross k)⟩
  push Not at plane
  by_cases two : ∃ i j, i ≠ j ∧ ⟪pt i false, pt i true⟫_ℝ ≠ 0 ∧ ⟪pt j false, pt j true⟫_ℝ ≠ 0
  · obtain ⟨j0, j1, hj, n0, n1⟩ := two
    let J := {k // ⟪pt k false, pt k true⟫_ℝ ≠ 0}
    have huu : 0 < ⟪u, u⟫_ℝ := real_inner_self_pos.2 hu
    set n := Real.sqrt ⟪u, u⟫_ℝ with hn
    have n0' : 0 < n := Real.sqrt_pos.2 huu
    have nn : n * n = ⟪u, u⟫_ℝ := Real.mul_self_sqrt huu.le
    have up : ∀ (k : J) b, ⟪u, pt k.1 b⟫_ℝ ≠ 0 := by
      intro k b e
      have := cross k.1
      refine mul_ne_zero huu.ne' k.2 (this.trans ?_)
      cases b <;> rw [e] <;> ring
    let s : J → Bool → ℝ := fun k b => n / ⟪u, pt k.1 b⟫_ℝ
    have s0 : ∀ k b, s k b ≠ 0 := fun k b => div_ne_zero n0'.ne' (up k b)
    have hc : Crosses (n⁻¹ • u) fun (k : J) b => s k b • pt k.1 b := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [real_inner_smul_left, real_inner_smul_right, ← nn]; field_simp
      · intro k b
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u]
        have := up k b; simp only [s]; field_simp
      · intro k
        rw [real_inner_smul_left, real_inner_smul_right]
        have h1 := up k false; have h2 := up k true; have h3 := cross k.1
        rw [← nn] at h3
        simp only [s]; field_simp; linear_combination h3
      · intro k b e
        refine pu k.1 b ((s k b)⁻¹ * n⁻¹) ?_
        rw [mul_smul, ← e, inv_smul_smul₀ (s0 k b)]
      · intro i j hij b b' d h1 h2 h3
        by_contra hd
        refine plane i.1 j.1 (fun e => hij (Subtype.ext e)) b b' d hd ?_ ?_ ?_
        · rw [real_inner_smul_right] at h1; exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero n0'.ne')
        · rw [real_inner_smul_left] at h2; exact (mul_eq_zero.1 h2).resolve_left (s0 _ _)
        · rw [real_inner_smul_left] at h3; exact (mul_eq_zero.1 h3).resolve_left (s0 _ _)
    obtain ⟨i, j, hij, b, b', v, hv, h1, h2, h3⟩ := hc.direction ((Fintype.card_subtype_le _).trans h4)
      (i0 := (⟨j0, n0⟩ : J)) (i1 := ⟨j1, n1⟩) (fun e => hj (congrArg Subtype.val e))
    refine ⟨i.1, j.1, fun e => hij (Subtype.ext e), b, b', v, hv, ?_, ?_, fun k => ?_⟩
    · rw [real_inner_smul_left] at h1; exact (mul_eq_zero.1 h1).resolve_left (s0 _ _)
    · rw [real_inner_smul_left] at h2; exact (mul_eq_zero.1 h2).resolve_left (s0 _ _)
    · by_cases hk : ⟪pt k false, pt k true⟫_ℝ = 0
      · exact closed_of_orth hv (hpt _ _) (hpt _ _) hk
      · exact (h3 ⟨k, hk⟩).of_smul (s0 _ _) (s0 _ _)
  · push Not at two
    obtain ⟨i, j, hij, hfree⟩ : ∃ i j, i ≠ j ∧ ∀ k, k ≠ i → ⟪pt k false, pt k true⟫_ℝ = 0 := by
      by_cases h : ∃ i, ⟪pt i false, pt i true⟫_ℝ ≠ 0
      · obtain ⟨i, hi⟩ := h
        obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
          by_cases e : i = i0
          · exact ⟨i1, e ▸ h01⟩
          · exact ⟨i0, e⟩
        exact ⟨i, j, hj, fun k hk => two i k hk.symm hi⟩
      · push Not at h
        exact ⟨i0, i1, h01, fun k _ => h k⟩
    have hv : cr (pt i false) (pt j false) ≠ 0 := fun e => by
      obtain ⟨r, hr⟩ := par_of_cr (hpt i false) e; exact pp i j hij _ _ r hr
    refine ⟨i, j, hij, false, false, _, hv, symm0 (cr_left _ _), symm0 (cr_right _ _), fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; exact Or.inl (symm0 (cr_left _ _))
    · exact closed_of_orth hv (hpt _ _) (hpt _ _) (hfree k hk)

end ForcedOne
