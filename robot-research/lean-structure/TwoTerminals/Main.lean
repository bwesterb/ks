import TwoTerminals.Sharp

/-!
# 027f: two prescribed rays and at most four bases.  Main theorems

`one_base`, `two_bases`, `three_bases`, `four_bases`, `uncolourable_pairs` (in `Four.lean`), `p4`, `p4_low`, `p4_high`, `p4_root`, `root_unique`
(in `Root.lean`) and `sharp_zero`, `sharp_two`, `sharp_three`, `sharp_four` (in `Sharp.lean`).  Here they are put together.
-/

open TriangleRules Exchange Cutting

namespace TwoTerminals

/-- `p` is the exact threshold for `m` bases: `|cos| > p` is enough for every list of at most `m` bases, and `|cos| = p` is not. -/
def Threshold (m : ℕ) (p : ℝ) : Prop :=
  (∀ (V : Type) (x : V → E) (F : Finset (Finset V)) (a b : V), IsRays x → (∀ t ∈ F, IsBase x t) → F.card ≤ m → a ≠ b →
    p < absCos (x a) (x b) → Extends x a b F) ∧ Attained m p

theorem Attained.mono {m n : ℕ} {p : ℝ} (h : Attained m p) (hmn : m ≤ n) : Attained n p := by
  obtain ⟨a, b, F, h1, h2, h3, h4⟩ := h
  exact ⟨a, b, F, h1, h2, h3.trans hmn, h4⟩

/-- **Theorem of 027f**: the thresholds for one, two, three, four bases are `0, 1/3, 1/√5, p₄`, with `0.557875 < p₄ < 0.557876`. -/
theorem thresholds : Threshold 1 0 ∧ Threshold 2 (1 / 3) ∧ Threshold 3 (1 / √5) ∧ Threshold 4 p4 ∧
    557875 / 1000000 < p4 ∧ p4 < 557876 / 1000000 :=
  ⟨⟨fun _ _ _ _ _ hx hF h _ => one_base hx hF h, sharp_zero.mono (by norm_num)⟩, ⟨fun _ _ _ _ _ hx hF h _ => two_bases hx hF h, sharp_two⟩,
    ⟨fun _ _ _ _ _ hx hF h _ => three_bases hx hF h, sharp_three⟩, ⟨fun _ _ _ _ _ hx hF h hab => four_bases hx hF h hab, sharp_four⟩, p4_low, p4_high⟩

end TwoTerminals
