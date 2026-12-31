/- Copied from the library SwitchCycles (M175, math-model 051m); only the namespace and the imports are changed. -/
import WindingNumber.Switch.Board

/-! Minimum and maximum: the exact dual statement; antichains of zero arrows. -/

open Classical
set_option linter.unusedSectionVars false

namespace WindingNumber

/-- **The minimum cost of a cover is attained and equals the maximum of the dual sums `∑ c z`.** -/
theorem min_eq_max {G A : Type} [Fintype G] [Fintype A] (s t : A → G) (ℓ : A → ℤ) (c : G → ℕ) (hℓ : ∀ a, 0 ≤ ℓ a) :
    ∃ M, IsLeast {r | ∃ L, IsCover (src s) (tgt t) c L ∧ totalCost (price ℓ) L = r} M ∧
      IsGreatest {r | ∃ h z, IsDual s t ℓ h z ∧ ∑ g, (c g : ℤ) * z g = r} M := by
  obtain ⟨L, h, z, h1, h2, h3⟩ := strong s t ℓ c hℓ
  refine ⟨_, ⟨⟨L, h1, rfl⟩, ?_⟩, ⟨⟨h, z, h2, h3.symm⟩, ?_⟩⟩
  · rintro r ⟨L', k, rfl⟩; rw [h3]; exact weak k h2
  · rintro r ⟨h', z', k, rfl⟩; exact weak h1 k

variable {R G : Type} [Fintype R] [Fintype G] {m : ℕ} [NeZero m] {grp : R → G} {adj : R → R → Prop} {k : R → ZMod m}
  {T : Finset (Finset R)}

/-- **The exact dual witness.**  If every cover costs more than `∑ (m - |t|) - m`, there are a dual `h`, `z` and a colour `i`
such that the shifts by `h + extra i` keep the colours proper and have a ray of colour `i` in every base. -/
theorem witness (sym : ∀ u w, adj u w → adj w u) (hT : Cliques adj T) (hk : ProperOn adj k)
    (big : ∀ L : List (List (Arrow grp adj ⊕ G)), IsCover (src from') (tgt to') (demand grp k T) L →
      (m : ℤ) * T.card < totalCost (price (stepCost k)) L + m + ∑ t ∈ T, (t.card : ℤ)) :
    ∃ h z i, IsDual (from' (grp := grp) (adj := adj)) to' (stepCost k) h z ∧
      ProperOn adj (shifted grp k fun g => h g + extra grp (shifted grp k h) T z i g) ∧
      ∀ t ∈ T, ∃ u ∈ t, shifted grp k (fun g => h g + extra grp (shifted grp k h) T z i g) u = i := by
  obtain ⟨L, h, z, h1, h2, h3⟩ := strong (from' (grp := grp) (adj := adj)) to' (stepCost k) (demand grp k T) (stepCost_nonneg hk)
  obtain ⟨i, p, q⟩ := explicit sym hT hk h2 (by rw [← h3]; exact big L h1)
  exact ⟨h, z, i, h2, p, q⟩

/-- `g'` can be reached from `g` by at least one arrow of cost zero, and only such arrows. -/
def ZeroReach (grp : R → G) (adj : R → R → Prop) (k : R → ZMod m) : G → G → Prop :=
  Relation.TransGen fun g g' => ∃ e : Arrow grp adj, stepCost k e = 0 ∧ from' e = g ∧ to' e = g'

/-- **Section 2**: the demands of an antichain `W` of the zero arrows add up to at most `∑ (m - |t|) - m`. -/
theorem antichain (sym : ∀ u w, adj u w → adj w u) (hT : Cliques adj T) (hk : ProperOn adj k) (hS : Stuck grp adj k T)
    (W : Finset G) (hW : ∀ g ∈ W, ∀ g' ∈ W, ¬ZeroReach grp adj k g g') :
    ∑ g ∈ W, (demand grp k T g : ℤ) + m + ∑ t ∈ T, (t.card : ℤ) ≤ m * T.card := by
  have hd : IsDual (from' (grp := grp) (adj := adj)) to' (stepCost k)
      (fun g => if ∃ g' ∈ W, ZeroReach grp adj k g g' then 1 else 0) (fun g => if g ∈ W then 1 else 0) := by
    refine ⟨fun g => by split_ifs <;> norm_num, fun g => by split_ifs <;> norm_num, fun e => ?_⟩
    have n := stepCost_nonneg hk e
    have le : (if ∃ g' ∈ W, ZeroReach grp adj k (to' e) g' then (1 : ℤ) else 0) + (if to' e ∈ W then 1 else 0) ≤ 1 := by
      split_ifs with h1 h2
      · obtain ⟨g', a, b⟩ := h1; exact absurd b (hW _ h2 g' a)
      all_goals norm_num
    have p : (0 : ℤ) ≤ if ∃ g' ∈ W, ZeroReach grp adj k (from' e) g' then (1 : ℤ) else 0 := by split_ifs <;> norm_num
    rcases n.lt_or_eq with h | h
    · linarith
    by_cases q : (∃ g' ∈ W, ZeroReach grp adj k (to' e) g') ∨ to' e ∈ W
    · have : ∃ g' ∈ W, ZeroReach grp adj k (from' e) g' := by
        rcases q with ⟨g', a, b⟩ | a
        · exact ⟨g', a, Relation.TransGen.head ⟨e, h.symm, rfl, rfl⟩ b⟩
        · exact ⟨_, a, Relation.TransGen.single ⟨e, h.symm, rfl, rfl⟩⟩
      rw [ite_eq_left this]; linarith
    · push Not at q
      rw [ite_eq_right (by push Not; exact q.1), ite_eq_right q.2]; linarith
  have := dual_bound sym hT hk hS hd
  simpa [Finset.sum_ite_mem] using this

end WindingNumber
