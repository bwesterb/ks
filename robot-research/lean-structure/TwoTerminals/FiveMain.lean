import TwoTerminals.FiveBases
import TwoTerminals.Classified

/-!
# 027g: two prescribed rays and five bases.  Main theorems
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open SevenApart (NoSquare Uncolourable)

namespace TwoTerminals

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {a b : V}

/-- **Theorem of 027g.**  Two different rays with `|cos| ≥ 0.69` can both be 1 over at most five bases, which may overlap in any way and may
contain `a` or `b`. -/
theorem five_bases (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h5 : F.card ≤ 5) (hab : a ≠ b) (h : 69 / 100 ≤ absCos (x a) (x b)) :
    Extends x a b F := five_bases_of classification hx hF h5 hab h

/-- The threshold `1/√2` of note 041d. -/
theorem five_bases_sqrt_two (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h5 : F.card ≤ 5) (hab : a ≠ b) (h : 1 / √2 ≤ absCos (x a) (x b)) :
    Extends x a b F := five_bases hx hF h5 hab <| le_trans (by
  rw [le_div_iff₀ (by positivity)]
  have : √2 ≤ 100 / 69 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith) h

open Classical in
/-- **Uncolourable lists**: two rays missed together by at most five bases have `|cos| < 0.69`. -/
theorem uncolourable_five (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) (hab : a ≠ b)
    (h : {t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 5) : absCos (x a) (x b) < 69 / 100 := uncolourable_five_of classification hx hF hU hab h

open Classical in
/-- The same as an angle: the angle between the two lines, `arccos |cos|`, is more than `arccos 0.69`. -/
theorem uncolourable_five_angle (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) (hab : a ≠ b)
    (h : {t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 5) : Real.arccos (69 / 100) < Real.arccos (absCos (x a) (x b)) :=
  Real.arccos_lt_arccos (by linarith [show 0 ≤ absCos (x a) (x b) from Real.sqrt_nonneg _]) (uncolourable_five hx hF hU hab h) (by norm_num)

/-- **From 0.645 on, every obstruction over at most five bases is one of the 24 patterns.** -/
theorem pattern_start (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h5 : F.card ≤ 5) (hab : a ≠ b) (h : 645 / 1000 ≤ absCos (x a) (x b))
    (hE : ¬Extends x a b F) :
    ∃ t : ℕ → Finset V, (∀ s, s ∈ F ↔ ∃ i < 5, t i = s) ∧ (∀ i < 5, ∀ j < 5, t i = t j → i = j) ∧
      ∃ p ∈ patterns, Occurs (orthGraph x) {y | ⟪x a, x y⟫_ℝ ≠ 0 ∧ ⟪x b, x y⟫_ℝ ≠ 0} t p := pattern_start_of classification hx hF h5 hab h hE

section
variable {W : Type} {G : SimpleGraph W} {A : Set W}

open Classical in
/-- **At most two reduced triples.**  At most five triangles in a graph without 4-cycles, each with at least two available points; at most two of
them have a point that is not available.  Then an independent set of available points meets them all. -/
theorem two_reduced (hG : NoSquare G) (F : Finset (Finset W)) (hF : ∀ t ∈ F, G.IsNClique 3 t) (h5 : F.card ≤ 5)
    (hA : ∀ t ∈ F, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a ∈ A ∧ b ∈ A) (h2 : {t ∈ F | ∃ a ∈ t, a ∉ A}.card ≤ 2) :
    ∃ c : Set W, c ⊆ A ∧ (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := two_reduced_of classification hG F hF h5 hA h2

/-- **24 patterns are necessary for failure.** -/
theorem necessary_patterns (hG : NoSquare G) (F : Finset (Finset W)) (hF : ∀ t ∈ F, G.IsNClique 3 t) (h5 : F.card ≤ 5)
    (hA : ∀ t ∈ F, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a ∈ A ∧ b ∈ A)
    (hno : ¬∃ c : Set W, c ⊆ A ∧ (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c) :
    ∃ t : ℕ → Finset W, (∀ s, s ∈ F ↔ ∃ i < 5, t i = s) ∧ (∀ i < 5, ∀ j < 5, t i = t j → i = j) ∧ ∃ p ∈ patterns, Occurs G A t p :=
  pattern_of classification hG F hF h5 hA hno

end

end TwoTerminals
