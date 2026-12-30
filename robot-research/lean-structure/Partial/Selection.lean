import Partial.TenList

/-! "At least one choice exists by taking the highs" (012), with the tie at 45 degrees. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace Partial

variable {V : Type}

/-- `a` is at most 45 degrees from `v`. -/
def High (x : V → E) (v a : V) : Prop := ‖x v‖ ^ 2 * ‖x a‖ ^ 2 ≤ 2 * ⟪x v, x a⟫_ℝ ^ 2

/-- A base with a ray `a` orthogonal to `v`, without `v`: one of the two other rays is high. -/
theorem exists_high {x : V → E} (hx : IsRays x) {v a : V} {t : Finset V} (ht : IsBase x t) (ha : a ∈ t)
    (h0 : ⟪x v, x a⟫_ℝ = 0) : ∃ b ∈ t, b ≠ a ∧ High x v b := by
  obtain ⟨b, hb, d, hd, hba, hda, hbd⟩ := exists_mates ht ha
  have o := fun {i j} (hi : i ∈ t) (hj : j ∈ t) => base_orth ht hi hj
  have f := TenBases.frame_inner (x a) (x b) (x d) (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero d)
    (o ha hb hba.symm) (o ha hd hda.symm) (o hb hd hbd) (x v) (x v)
  rw [h0, real_inner_self_eq_norm_sq] at f
  have B : 0 < ‖x b‖ ^ 2 := pow_pos (norm_pos_iff.2 (hx.ne_zero b)) 2
  have D : 0 < ‖x d‖ ^ 2 := pow_pos (norm_pos_iff.2 (hx.ne_zero d)) 2
  by_contra hn
  push Not at hn
  have h1 := hn b hb hba
  have h2 := hn d hd hda
  unfold High at h1 h2
  rw [not_le] at h1 h2
  have h1 : ⟪x v, x b⟫_ℝ * ⟪x v, x b⟫_ℝ / ‖x b‖ ^ 2 < ‖x v‖ ^ 2 / 2 := by rw [div_lt_iff₀ B]; nlinarith
  have h2 : ⟪x v, x d⟫_ℝ * ⟪x v, x d⟫_ℝ / ‖x d‖ ^ 2 < ‖x v‖ ^ 2 / 2 := by rw [div_lt_iff₀ D]; nlinarith
  simp only [zero_mul, zero_div, zero_add] at f
  linarith

/-- Two orthogonal high rays `b`, `c`: everything orthogonal to `v` and `b` is orthogonal to `c`. -/
theorem high_tie {x : V → E} (hx : IsRays x) {v b c a : V} (hb : High x v b) (hc : High x v c)
    (hbc : ⟪x b, x c⟫_ℝ = 0) (hav : ⟪x v, x a⟫_ℝ = 0) (hab : ⟪x a, x b⟫_ℝ = 0) : ⟪x a, x c⟫_ℝ = 0 := by
  -- `r`, the part of `v` orthogonal to `b` and `c`, has length 0
  have B : 0 < ‖x b‖ ^ 2 := pow_pos (norm_pos_iff.2 (hx.ne_zero b)) 2
  have C : 0 < ‖x c‖ ^ 2 := pow_pos (norm_pos_iff.2 (hx.ne_zero c)) 2
  have N : 0 < ‖x v‖ ^ 2 := pow_pos (norm_pos_iff.2 (hx.ne_zero v)) 2
  unfold High at hb hc
  set r := x v - (⟪x v, x b⟫_ℝ / ‖x b‖ ^ 2) • x b - (⟪x v, x c⟫_ℝ / ‖x c‖ ^ 2) • x c with hr
  have hcb : ⟪x c, x b⟫_ℝ = 0 := by rw [real_inner_comm]; exact hbc
  have e : ⟪r, r⟫_ℝ = ‖x v‖ ^ 2 - ⟪x v, x b⟫_ℝ ^ 2 / ‖x b‖ ^ 2 - ⟪x v, x c⟫_ℝ ^ 2 / ‖x c‖ ^ 2 := by
    rw [hr]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hbc, hcb,
      real_inner_comm (x v) (x b), real_inner_comm (x v) (x c), real_inner_self_eq_norm_sq, conj_trivial]
    have := norm_ne_zero_iff.2 (hx.ne_zero b)
    have := norm_ne_zero_iff.2 (hx.ne_zero c)
    field_simp; ring
  have b1 : ‖x v‖ ^ 2 / 2 ≤ ⟪x v, x b⟫_ℝ ^ 2 / ‖x b‖ ^ 2 := by rw [le_div_iff₀ B]; linarith
  have c1 : ‖x v‖ ^ 2 / 2 ≤ ⟪x v, x c⟫_ℝ ^ 2 / ‖x c‖ ^ 2 := by rw [le_div_iff₀ C]; linarith
  have r0 : r = 0 := inner_self_eq_zero.1 (le_antisymm (by rw [e]; linarith) real_inner_self_nonneg)
  have k : ⟪x a, r⟫_ℝ = 0 := by rw [r0, inner_zero_right]
  rw [hr, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hab,
    real_inner_comm, hav] at k
  have cne : ⟪x v, x c⟫_ℝ ≠ 0 := by intro h; rw [h] at hc; nlinarith [mul_pos N C]
  have : ⟪x v, x c⟫_ℝ / ‖x c‖ ^ 2 * ⟪x a, x c⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (div_ne_zero cne C.ne')

theorem selectionExists : SelectionExists := by
  classical
  intro V x v F hx hF
  have H : ∀ t : Finset V, ∃ b, t ∈ F → (∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0) →
      ∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0 ∧ b ∈ t ∧ b ≠ a ∧ High x v b := by
    intro t
    by_cases h : t ∈ F ∧ ∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0
    · obtain ⟨ht, a, ha, h0⟩ := h
      obtain ⟨b, hb, hba, hh⟩ := exists_high hx (hF t ht).1 ha h0
      exact ⟨b, fun _ _ => ⟨a, ha, h0, hb, hba, hh⟩⟩
    · exact ⟨v, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose h hh using H
  have hv : ∀ b, High x v b → ⟪x v, x b⟫_ℝ ≠ 0 := fun b hb h0 => by
    unfold High at hb; rw [h0] at hb
    have := mul_pos (pow_pos (norm_pos_iff.2 (hx.ne_zero v)) 2) (pow_pos (norm_pos_iff.2 (hx.ne_zero b)) 2)
    linarith
  refine ⟨insert v {b | ∃ t ∈ F, (∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0) ∧ b = h t}, Or.inl rfl, ?_,
    fun t ht ha => ?_⟩
  · rintro b (rfl | ⟨t, ht, ha, rfl⟩) c (rfl | ⟨s, hs, hc, rfl⟩) hbc
    · exact absurd rfl hbc
    · obtain ⟨-, -, -, -, -, k⟩ := hh s hs hc; exact hv _ k
    · obtain ⟨-, -, -, -, -, k⟩ := hh t ht ha; rw [real_inner_comm]; exact hv _ k
    · intro h0
      obtain ⟨a, hat, a0, hbt, hba, hb⟩ := hh t ht ha
      obtain ⟨d, hds, d0, hcs, hcd, hc⟩ := hh s hs hc
      -- `h s` is orthogonal to `a` and `h t`, so it is the third ray of `t`
      have k := high_tie hx hb hc h0 a0 (base_orth (hF t ht).1 hat hbt hba.symm)
      obtain ⟨e, he, hea, heb, -⟩ : ∃ e ∈ t, e ≠ a ∧ e ≠ h t ∧ True := by
        obtain ⟨p, hp, q, hq, hpa, hqa, hpq⟩ := exists_mates (hF t ht).1 hat
        by_cases i : p = h t
        · exact ⟨q, hq, hqa, fun j => hpq (i.trans j.symm), trivial⟩
        · exact ⟨p, hp, hpa, i, trivial⟩
      have o := fun {i j} (hi : i ∈ t) (hj : j ∈ t) => base_orth (hF t ht).1 hi hj
      have par := TenBases.frame_third (x a) (x (h t)) (x e) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _)
        (o hat hbt hba.symm) (o hat he hea.symm) (o hbt he heb.symm) (x (h s))
        (by rw [real_inner_comm]; exact k) (by rw [real_inner_comm]; exact h0)
      have es : h s = e := by
        by_contra hne
        exact hx.not_parallel e (h s) (Ne.symm hne) _ par
      -- the same for `d`: `d` and `a` are both orthogonal to `h t` and `h s`
      have k' := high_tie hx hc hb (by rw [real_inner_comm]; exact h0) d0
        (base_orth (hF s hs).1 hds hcs hcd.symm)
      have par' := TenBases.frame_third (x (h t)) (x e) (x a) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _)
        (o hbt he heb.symm) (o hbt hat hba) (o he hat hea) (x d) k'
        (by rw [← es]; exact base_orth (hF s hs).1 hds hcs hcd.symm)
      have da : d = a := by
        by_contra hne
        exact hx.not_parallel a d (Ne.symm hne) _ par'
      have : t = s := base_eq hx (hF s hs).1 (hF t ht).1 (a := d) (b := h s) hcd.symm hds hcs
        (da ▸ hat) (es ▸ he)
      subst this
      exact hbc rfl
  · obtain ⟨-, -, -, k, -, -⟩ := hh t ht ha
    exact ⟨_, k, Or.inr ⟨t, ht, ha, rfl⟩⟩

end Partial
