import LineFifty.Facts

/-!
# Twelve bases on 29 rays, line 50: at least 28 extra right angles

`lineFifty`: from the five named hypotheses.
-/

open Classical TriangleRules

namespace LineFifty

open HigherCounts hiding lo mlists check text proved rows slack Good Codes good acyclic plain proved_sound priced codes privates least24 refute atLeast_of twenty isShared flat12 graph_erase
open EndPrices (IsShared mm)
open ThreeLoose (numExtra)

/-- The pattern. -/
theorem good : Good (line 50) := by
  have h : (line 50).Nodup ∧ (line 50).length = 12 ∧ (∀ v ∈ List.finRange 29, (thr (line 50) v).length = 1 ∨ (thr (line 50) v).length = 2) ∧
      (cen (line 50)).length = 7 ∧ (∀ v ∈ cen (line 50), code (line 50) v ∈ [0, 10, 11, 20, 21]) ∧
      (∀ v ∈ cen (line 50), zl (line 50) v = code (line 50) v / 10 + code (line 50) v % 10) ∧
      ∀ v ∈ cen (line 50), triL (line 50) v = decide (code (line 50) v / 10 = 2) := by decide +kernel
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem acyclic : Acyclic (line 50) := by unfold Acyclic; decide +kernel

set_option maxRecDepth 100000 in
/-- **The enumeration**, with the prices that are theorems. -/
theorem check50 : ∀ E, 24 ≤ E → E ≤ 27 → check ends proved (line 50) E = true := fun E h1 h2 => by
  have h : ∀ E ∈ [24, 25, 26, 27], check ends proved (line 50) E = true := by decide +kernel
  exact h E (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

/-- **The theorem of the text.** -/
theorem lineFifty (N : Named) : TwentyEight := by
  apply atLeast_of good; intro y Y
  by_contra hE
  have hE : numExtra (orthGraph y) ≤ 27 := by omega
  have K := codes good Y N fun v hv h => by
    by_contra h0
    obtain ⟨B, hB, hc, hG⟩ := twenty good Y hv h (by omega)
    have := (N.redundant y (by simp) (flat12 good Y) B (by rw [Y.eq]; exact List.mem_toFinset.2 hB) (fun v hv => (isShared good Y).2 (hc v hv)) (HigherCounts.graph_erase hG)).1
    omega
  refine refute good Y acyclic K (privates good Y N) (check50 _ (least24 good Y N) hE) (ends_holds good Y N.matching K) fun P => ?_
  exact priced (flat12 good Y) highRows proved_sound K P

end LineFifty
