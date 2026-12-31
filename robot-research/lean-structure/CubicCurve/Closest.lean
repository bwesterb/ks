import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# A combinatorial lemma: the pole next to zero

`D a b` are the coefficients in `u a * u b = (1 - D a b) u a + D a b u b`.  If `u a = c a / (c a - x)`
with poles `c a`, then `D a b = c a / (c a - c b)`: it lies strictly between 0 and 1 if the poles
have different signs, and is at most 0 if they have the same sign and `c a` is nearer to 0.  The
lemma says: the nearest pole on one side is nearest of all, or there is a nearest one on each side.
It is stated without the poles, so that limits need no separate treatment.
-/

namespace CubicCurve

variable {κ : Type*}

/-- The relations between the coefficients of three rays. -/
structure Coherent (S : Finset κ) (D : κ → κ → ℝ) : Prop where
  flip : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → D a b + D b a = 1
  triple : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    1 - (D a b + D b c + D c a) + (D a b * D b c + D b c * D c a + D c a * D a b) = 0

theorem Coherent.trans {S : Finset κ} {D : κ → κ → ℝ} (h : Coherent S D) {a b c : κ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : D a b ≤ 0) (h2 : D b c ≤ 0) : D a c ≤ 0 := by
  have t := h.triple a ha b hb c hc hab hac hbc
  have f := h.flip a ha c hc hac
  have e : D c a = 1 - D a c := by linarith
  rw [e] at t
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 h2, mul_nonneg hn.le (neg_nonneg.2 h1),
    mul_nonneg hn.le (neg_nonneg.2 h2)]

theorem Coherent.mono {S S' : Finset κ} {D : κ → κ → ℝ} (h : Coherent S D) (hs : S' ⊆ S) :
    Coherent S' D :=
  ⟨fun a ha b hb => h.flip a (hs ha) b (hs hb),
    fun a ha b hb c hc => h.triple a (hs ha) b (hs hb) c (hs hc)⟩

theorem Coherent.closest {S : Finset κ} {D : κ → κ → ℝ} (h : Coherent S D) (hS : S.Nonempty) :
    (∃ a ∈ S, ∀ b ∈ S, b ≠ a → D a b ≤ 0) ∨
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ 0 < D a b ∧ D a b < 1 ∧
      ∀ c ∈ S, c ≠ a → c ≠ b → D a c ≤ 0 ∨ D b c ≤ 0 := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => exact Or.inl ⟨a, by simp, fun b hb hne => absurd (Finset.mem_singleton.1 hb) hne⟩
  | cons e S he hS ih =>
    have sub : S ⊆ Finset.cons e S he := Finset.subset_cons he
    have eS : e ∈ Finset.cons e S he := Finset.mem_cons_self e S
    have ne : ∀ a ∈ S, e ≠ a := fun a ha hea => he (hea ▸ ha)
    have fl : ∀ a ∈ S, D e a + D a e = 1 := fun a ha => h.flip e eS a (sub ha) (ne a ha)
    -- a new ray nearer than some `a` is nearer than everything farther than `a`
    have tr : ∀ a ∈ S, D e a ≤ 0 → ∀ c ∈ S, c ≠ a → D a c ≤ 0 → D e c ≤ 0 :=
      fun a ha h1 c hc hca h2 =>
        h.trans eS (sub ha) (sub hc) (ne a ha) (ne c hc) hca.symm h1 h2
    rcases ih (h.mono sub) with ⟨a, ha, hmin⟩ | ⟨a, ha, b, hb, hab, h0, h1, hmin⟩
    · by_cases c1 : D a e ≤ 0
      · refine Or.inl ⟨a, sub ha, fun b hb hba => ?_⟩
        rcases Finset.mem_cons.1 hb with rfl | hb
        · exact c1
        · exact hmin b hb hba
      by_cases c2 : D e a ≤ 0
      · refine Or.inl ⟨e, eS, fun b hb hbe => ?_⟩
        rcases Finset.mem_cons.1 hb with rfl | hb
        · exact absurd rfl hbe
        by_cases hba : b = a
        · rw [hba]; exact c2
        · exact tr a ha c2 b hb hba (hmin b hb hba)
      · refine Or.inr ⟨a, sub ha, e, eS, (ne a ha).symm, not_le.1 c1,
          by linarith [fl a ha, not_le.1 c2], fun c hc hca hce => ?_⟩
        rcases Finset.mem_cons.1 hc with rfl | hc
        · exact absurd rfl hce
        · exact Or.inl (hmin c hc hca)
    · by_cases c1 : D a e ≤ 0 ∨ D b e ≤ 0
      · refine Or.inr ⟨a, sub ha, b, sub hb, hab, h0, h1, fun c hc hca hcb => ?_⟩
        rcases Finset.mem_cons.1 hc with rfl | hc
        · exact c1
        · exact hmin c hc hca hcb
      push Not at c1
      have fab := h.flip a (sub ha) b (sub hb) hab
      by_cases c2 : D e a ≤ 0
      · by_cases c3 : D e b ≤ 0
        · refine Or.inl ⟨e, eS, fun c hc hce => ?_⟩
          rcases Finset.mem_cons.1 hc with rfl | hc
          · exact absurd rfl hce
          by_cases hca : c = a
          · rw [hca]; exact c2
          by_cases hcb : c = b
          · rw [hcb]; exact c3
          rcases hmin c hc hca hcb with q | q
          · exact tr a ha c2 c hc hca q
          · exact tr b hb c3 c hc hcb q
        · -- `e` replaces `a`
          refine Or.inr ⟨e, eS, b, sub hb, ne b hb, not_le.1 c3, by linarith [fl b hb, c1.2],
            fun c hc hce hcb => ?_⟩
          rcases Finset.mem_cons.1 hc with rfl | hc
          · exact absurd rfl hce
          by_cases hca : c = a
          · rw [hca]; exact Or.inl c2
          rcases hmin c hc hca hcb with q | q
          · exact Or.inl (tr a ha c2 c hc hca q)
          · exact Or.inr q
      · by_cases c3 : D e b ≤ 0
        · -- `e` replaces `b`
          refine Or.inr ⟨a, sub ha, e, eS, (ne a ha).symm, c1.1, by linarith [fl a ha, not_le.1 c2],
            fun c hc hca hce => ?_⟩
          rcases Finset.mem_cons.1 hc with rfl | hc
          · exact absurd rfl hce
          by_cases hcb : c = b
          · rw [hcb]; exact Or.inr c3
          rcases hmin c hc hca hcb with q | q
          · exact Or.inl q
          · exact Or.inr (tr b hb c3 c hc hcb q)
        · -- three rays, pairwise on different sides
          exfalso
          have t := h.triple a (sub ha) b (sub hb) e eS hab (ne a ha).symm (ne b hb).symm
          have q1 : D e a < 1 := by linarith [fl a ha, c1.1]
          have q2 : D b e < 1 := by linarith [fl b hb, not_le.1 c3]
          have k1 := mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 q2)) (sub_pos.2 q1)
          have k2 := mul_pos (mul_pos h0 c1.2) (not_le.1 c2)
          nlinarith

end CubicCurve
