import EndpointCaps.MainA
import EndpointCaps.Unequal

/-!
# Main theorems

`profile_theorem`, `cap_theorem`, `lineSix_theorem`, `lineFourFive_theorem` (`MainA.lean`): math-model 031.
`unequal_theorem`: math-model 029b.  `two_imbalance`: the division by 2 in the definition of `D` is exact.
-/

namespace EndpointCaps

open Classical TriangleRules

theorem unequal_theorem : UnequalTheorem := unequal

/-- `2 D` is the sum over ordered pairs of bases with a common ray. -/
theorem two_imbalance {V : Type} (T : Finset (Finset V)) :
    2 * imbalance T = ∑ s ∈ T, ∑ t ∈ T, if s ≠ t ∧ (s ∩ t).Nonempty then
      Nat.dist (FlatBudget.sharedIn T s).card (FlatBudget.sharedIn T t).card else 0 := by
  unfold imbalance
  refine Nat.mul_div_cancel' ?_
  rw [← Finset.sum_product', ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨s, t⟩ -
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.inter_comm t s, Nat.dist_comm]
    simp only [ne_comm (a := t) (b := s)]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨s, t⟩ - h he
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
    simp [he.1] at h
  · rintro ⟨s, t⟩ h; simpa [and_comm] using h
  · rintro ⟨s, t⟩ -; rfl

/-- 029b for different rays; the other assumptions on the bases follow. -/
theorem unequal_embedding {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}
    (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : FlatBudget.Flat T)
    (hG : GraphUncolourable G T) :
    10 ^ 7 + 39710 * imbalance T ≤
      311048 * FlatBudget.numExtra G T + 231628 * FlatBudget.numPairs T + 158840 * FlatBudget.numShared T :=
  unequal x G T (FlatBudget.pos_of hx) hT (FlatBudget.linear_of_embedding hx hT) hF hG

/-- The two examples of the text.  29 rays, 12 bases, `W = 3`, `D = 6` (lines 49 and 52 of `flat12.txt`): at
least 28 extra pairs, so pairs - bases - rays `= E + 2T - n ≥ 23`.  30 rays, 13 bases, `W = 9`, `D = 18` (three
stars and a loose base): at least 24. -/
theorem unequal_examples {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}
    (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : FlatBudget.Flat T)
    (hG : GraphUncolourable G T) :
    ((T.biUnion id).card = 29 → T.card = 12 → FlatBudget.numPairs T = 3 → imbalance T = 6 →
      28 ≤ FlatBudget.numExtra G T) ∧
    ((T.biUnion id).card = 30 → T.card = 13 → FlatBudget.numPairs T = 9 → imbalance T = 18 →
      24 ≤ FlatBudget.numExtra G T) := by
  have h := unequal_embedding hx hT hF hG
  have c := FlatBudget.card_union hT hF
  constructor <;> intro h1 h2 h3 h4 <;> rw [h1, h2] at c <;> rw [h3, h4] at h <;> omega

end EndpointCaps
