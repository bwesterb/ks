import IslandField.Main
import TouchingIslands.Main

/-! # Through thirty rays, and islands (the statements of 064b) -/

open scoped InnerProductSpace
open TriangleRules CosineField LinearRelations OneFailure SevenPairs EightPairs TenDetermine

namespace IslandField

variable {V : Type} {x : V → E} {S : Set V} {F : Fin 3 → V}

/-- **064b through thirty rays**, under the four hypotheses of 059c.  `K = L` or `[K:L] = 2`; `K = L(√D)` for every choice of blockers; `K = L` as soon as one axis has two
blockers or lies in three bases. -/
theorem through_thirty [Fintype V] (hR : ForcedZeroRule) (h7 : NoPlacement) (h8 : NoSigns 14) (h9 : NineSearch) (hx : OneCut.RayCritical x) (hn : Fintype.card V ≤ 30)
    (h : IsOneFailure (orthGraph x) S F) (hp : Positive x S) :
    ((cosField x = partField x S ∧ (partField x S).relfinrank (cosField x) = 1) ∨ (partField x S).relfinrank (cosField x) = 2) ∧
    (∀ u : Fin 3 → V, (∀ i, u i ∈ blockers (orthGraph x) S (F i)) →
      cosField x = rootsField (partField x S) {discOf x (u 0) (u 1) (u 2)} ∧ discOf x (u 0) (u 1) (u 2) ∈ partField x S ∧ 0 ≤ discOf x (u 0) (u 1) (u 2)) ∧
    ((∃ i, (∃ a ∈ blockers (orthGraph x) S (F i), ∃ b ∈ blockers (orthGraph x) S (F i), a ≠ b) ∨ 3 ≤ mult (orthGraph x) (F i)) → cosField x = partField x S) :=
  have r := recover hR h7 h8 h9 hx hn h 0
  ⟨degree hx.ks h hp r, fun _ hu => field_disc hx.ks h hp r hu, fun hc => field_eq hx.ks h hp (alone hR h7 h8 h9 hx hn h hc)⟩

/-- Rays less than 45 degrees from one line: positive inner products after orientation towards it. -/
theorem positive_of_near {p : E} (h : ∀ v ∈ S, StarBases.Near p (x v)) : Positive x S := by
  refine ⟨fun v => ⟪p, x v⟫_ℝ, fun v hv w hw => ?_⟩
  have hv := h v hv; have hw := h w hw
  unfold StarBases.Near at hv hw
  simp only [← real_inner_self_eq_norm_sq] at hv hw
  rw [real_inner_smul_left, real_inner_smul_right]
  set a := ⟪p, x v⟫_ℝ
  set b := ⟪p, x w⟫_ℝ
  have pp : 0 < ⟪p, p⟫_ℝ := by
    rcases (real_inner_self_nonneg (x := p)).eq_or_lt with e | e
    · have p0 : p = 0 := inner_self_eq_zero.1 e.symm
      rw [← e, show a = 0 by simp only [a, p0, inner_zero_left]] at hv; norm_num at hv
    · exact e
  -- the parts at a right angle to `p`
  have cs := real_inner_mul_inner_self_le (⟪p, p⟫_ℝ • x v - a • p) (⟪p, p⟫_ℝ • x w - b • p)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at cs
  have e1 : ⟪x v, p⟫_ℝ = a := real_inner_comm _ _
  have e2 : ⟪x w, p⟫_ℝ = b := real_inner_comm _ _
  have e3 : ⟪x w, x v⟫_ℝ = ⟪x v, x w⟫_ℝ := real_inner_comm _ _
  have e4 : ⟪p, x v⟫_ℝ = a := rfl
  have e5 : ⟪p, x w⟫_ℝ = b := rfl
  simp only [e1, e2, e3, e4, e5] at cs
  set n := ⟪p, p⟫_ℝ
  set c := ⟪x v, x w⟫_ℝ
  set A := ⟪x v, x v⟫_ℝ
  set B := ⟪x w, x w⟫_ℝ
  have cs' : (n * c - a * b) ^ 2 ≤ (n * A - a ^ 2) * (n * B - b ^ 2) := by
    have n2 : 0 < n ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ n2
    linarith
  have a2 : 0 < a ^ 2 := by have : 0 ≤ n * A := mul_nonneg pp.le real_inner_self_nonneg
                            linarith
  have b2 : 0 < b ^ 2 := by have : 0 ≤ n * B := mul_nonneg pp.le real_inner_self_nonneg
                            linarith
  have lt : (n * A - a ^ 2) * (n * B - b ^ 2) < a ^ 2 * b ^ 2 := by
    by_cases s : 0 ≤ n * B - b ^ 2
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) s) (mul_lt_mul_of_pos_left (by linarith) a2)
    · have : 0 ≤ n * A - a ^ 2 := by
        have := real_inner_mul_inner_self_le p (x v)
        change a * a ≤ n * A at this
        nlinarith
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos this (not_le.1 s).le) (by positivity)
  have : 0 < a * b * (n * c) := by nlinarith
  have : 0 < n * (a * (b * c)) := by linarith [show n * (a * (b * c)) = a * b * (n * c) by ring]
  exact (mul_pos_iff_of_pos_left pp).1 this

/-- **Islands**: the rays less than 45 degrees from a direction `p`, if they miss exactly one base, are such a selection. -/
theorem island_selection {p : E} (hF : ∀ i j, i ≠ j → (orthGraph x).Adj (F i) (F j)) (ho : ∀ i, ¬StarBases.Near p (x (F i)))
    (hm : ∀ a b c, Base (orthGraph x) a b c → StarBases.Near p (x a) ∨ StarBases.Near p (x b) ∨ StarBases.Near p (x c) ∨ ∀ i, F i = a ∨ F i = b ∨ F i = c) :
    IsOneFailure (orthGraph x) {v | StarBases.Near p (x v)} F ∧ Positive x {v | StarBases.Near p (x v)} := by
  have pos : Positive x {v | StarBases.Near p (x v)} := positive_of_near fun v hv => hv
  refine ⟨⟨hF, fun v hv w hw a => ?_, ho, hm⟩, pos⟩
  obtain ⟨ε, h⟩ := pos
  have := h v hv w hw
  rw [real_inner_smul_left, real_inner_smul_right, a.2, mul_zero, mul_zero] at this
  exact lt_irrefl _ this

end IslandField
