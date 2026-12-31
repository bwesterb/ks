import ThreeStars.Checked

/-!
# Consequences and room

* `no_stars_caps`: how much larger the two centre costs may be;
* `twofold`: at thirty rays the 36 places leave at least two rays in exactly two bases.
Lemmas that need neither thirty rays nor three centres, for later use (056s): all of `System.lean` (`rule_V`, `rule_B`, `away_count`,
`no_target`, `two_le`), `contacts_at`, `untouched_eq`, `any_marks`, `cost_private`, `centre_angles`, `CheckedBound.all`.
-/

open Classical TriangleRules

namespace ThreeStars

open EndPrices

variable {V : Type} [Fintype V] {x : V → E}

/-- **Room in the centre costs**: `c₂ < 531303.33`, `c₃ ≤ c₂ + 215830` suffice (so 531303 and 747133 instead of 530000 and 715000). -/
theorem no_stars_caps {c₂ c₃ : ℝ} (h2 : CheckedBound 2 c₂) (h3 : CheckedBound 3 c₃) (b2 : 3 * c₂ < 1593910) (b3 : c₃ ≤ c₂ + 215830) :
    ¬Stars x := fun S => S.absurd_caps AngleTables.localBounds.priv h2.all h3.all b2 b3

/-- **At least two rays are in exactly two bases**, for thirty rays and twelve bases. -/
theorem twofold (H : AtMostTwo) (h : TwoThreefold.Twelve x) (h30 : Fintype.card V = 30) :
    2 ≤ (Finset.univ.filter fun v => numBases (orthGraph x) v = 2).card := by
  have h3 := H x h h30
  have one := h.one_le
  have three := h.le_three
  have h12 : (bases (orthGraph x)).card = 12 := h.twelve
  have h36 : ∑ v, numBases (orthGraph x) v = 36 := by
    rw [sum_numBases, Finset.sum_congr rfl (g := fun _ => 3) fun t ht => by
      simp [(mem_bases.1 ht).card_eq], Finset.sum_const, h12]; rfl
  have key : ∀ v, numBases (orthGraph x) v = 1 + (if numBases (orthGraph x) v = 2 then 1 else 0)
      + 2 * if numBases (orthGraph x) v = 3 then 1 else 0 := fun v => by
    have a : 1 ≤ numBases (orthGraph x) v := one v
    have b : numBases (orthGraph x) v ≤ 3 := three v
    split_ifs <;> omega
  rw [Finset.sum_congr rfl fun v _ => key v, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.card_filter, ← Finset.card_filter, Finset.sum_const, Finset.card_univ, h30] at h36
  simp only [smul_eq_mul] at h36
  omega

end ThreeStars
