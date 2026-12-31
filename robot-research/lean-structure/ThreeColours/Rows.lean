import ThreeColours.Algebra
import ThreeColours.Data5

/-! The rows without the poles: all rays from four of them. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

/-! ### All rays, one after the other -/

/-- Every step `(w, j, k)` finds a new ray `w` joined to two known ones. -/
def chainOk {n : ℕ} (g : List ℕ) : List (Fin n × Fin n × Fin n) → List (Fin n) → Bool
  | [], _ => true
  | (w, j, k) :: S, K => K.contains j && K.contains k && decide (j ≠ k) && decide (w ≠ j) && decide (w ≠ k) && adjb g w j && adjb g w k && chainOk g S (w :: K)

theorem chain {V : Type} {n : ℕ} {g : List ℕ} {z : V → E} (hz : RealRays z) (e : maskGraph n g ≃g orthGraph z) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {U : E ≃ₗᵢ[ℝ] E} {P : Fin n → Fin 3 → ℝ} :
    ∀ (S : List (Fin n × Fin n × Fin n)) (K : List (Fin n)), (∀ s ∈ S, ∃ c : ℝ, qc x y (P s.2.1) (P s.2.2) = c • P s.1) → chainOk g S K = true → (∀ i ∈ K, On U x y (z (e i)) (P i)) →
      ∀ i, i ∈ K ∨ i ∈ S.map Prod.fst → On U x y (z (e i)) (P i) := by
  intro S
  induction S with
  | nil => intro K _ _ h i hi; exact h i (by simpa using hi)
  | cons s S ih =>
    obtain ⟨w, j, k⟩ := s
    intro K hs hc h i hi
    simp only [chainOk, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨hj, hk⟩, hjk⟩, h1⟩, h2⟩, h3⟩, h4⟩, hc⟩ := hc
    obtain ⟨c, hq⟩ := hs (w, j, k) (by simp)
    have a1 : (orthGraph z).Adj (e w) (e j) := e.map_rel_iff'.2 ⟨h1, h3⟩
    have a2 : (orthGraph z).Adj (e w) (e k) := e.map_rel_iff'.2 ⟨h2, h4⟩
    have new : On U x y (z (e w)) (P w) := (h j hj).step hx hy (h k hk) (hz.1 _) (hz.2 _ _ (e.injective.ne hjk)) a1.2 a2.2 hq
    refine ih (w :: K) (fun s hs' => hs s (by simp [hs'])) hc (fun i hi => ?_) i ?_
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact new
      · exact h i hi
    · simp only [List.map_cons, List.mem_cons] at hi ⊢
      tauto

/-- The value of a polynomial. -/
def Pol.ev (p : Pol) (x y : ℝ) : ℝ := (p.map fun m => (m.1 : ℝ) * x ^ m.2.1 * y ^ m.2.2).sum

/-- The coordinates of the ray `i`. -/
def at' (P : List (List Pol)) (x y : ℝ) (i : Fin 18) : Fin 3 → ℝ := fun j => ((P.getD i []).getD j []).ev x y

macro "step_tac " p:ident : tactic => `(tactic| (funext i; fin_cases i <;> simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, qc, at', $p:ident, Pol.ev] <;> ring))


/-! ### The steps of the five rows -/

theorem path6_ok (x y : ℝ) : ∀ s ∈ path6, ∃ c : ℝ, qc x y (at' pos6 x y s.2.1) (at' pos6 x y s.2.2) = c • at' pos6 x y s.1 := by
  intro s hs
  simp only [path6, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 0 * y ^ 0, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 0 * y ^ 0, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 0 * y ^ 0, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos6⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos6⟩

theorem path59_ok (x y : ℝ) : ∀ s ∈ path59, ∃ c : ℝ, qc x y (at' pos59 x y s.2.1) (at' pos59 x y s.2.2) = c • at' pos59 x y s.1 := by
  intro s hs
  simp only [path59, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 0 * y ^ 0, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos59⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos59⟩

theorem path71_ok (x y : ℝ) : ∀ s ∈ path71, ∃ c : ℝ, qc x y (at' pos71 x y s.2.1) (at' pos71 x y s.2.2) = c • at' pos71 x y s.1 := by
  intro s hs
  simp only [path71, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 0 * y ^ 0, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 0 * y ^ 2, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos71⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos71⟩

theorem path72_ok (x y : ℝ) : ∀ s ∈ path72, ∃ c : ℝ, qc x y (at' pos72 x y s.2.1) (at' pos72 x y s.2.2) = c • at' pos72 x y s.1 := by
  intro s hs
  simp only [path72, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 0 * y ^ 0, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 1 * y ^ 2, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos72⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos72⟩

theorem path73_ok (x y : ℝ) : ∀ s ∈ path73, ∃ c : ℝ, qc x y (at' pos73 x y s.2.1) (at' pos73 x y s.2.2) = c • at' pos73 x y s.1 := by
  intro s hs
  simp only [path73, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 0 * y ^ 0, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 0 * y ^ 1, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 1 * y ^ 2, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 1 * y ^ 0, by step_tac pos73⟩
  · exact ⟨(1) * x ^ 1 * y ^ 1, by step_tac pos73⟩

/-- The start: the four seeds of a row. -/
theorem start {V : Type} {g : List ℕ} {z : V → E} (hz : RealRays z) (e : maskGraph 18 g ≃g orthGraph z) (P : List (List Pol)) (a b r s : Fin 18)
    (hab : (maskGraph 18 g).Adj a b) (har : (maskGraph 18 g).Adj a r) (hbs : (maskGraph 18 g).Adj b s) (has : a ≠ s ∧ ¬(maskGraph 18 g).Adj a s) (hbr : b ≠ r ∧ ¬(maskGraph 18 g).Adj b r)
    (Pa : ∀ x y, at' P x y a = ![1, 0, 0]) (Pb : ∀ x y, at' P x y b = ![0, 1, 0]) (Pr : ∀ x y, at' P x y r = ![0, 1, 1]) (Ps : ∀ x y, at' P x y s = ![1, 0, 1]) :
    ∃ (x y : ℝ) (U : E ≃ₗᵢ[ℝ] E), 0 < x ∧ 0 < y ∧ ∀ i ∈ [a, b, r, s], On U x y (z (e i)) (at' P x y i) := by
  have adj : ∀ {i j}, (maskGraph 18 g).Adj i j → ⟪z (e i), z (e j)⟫_ℝ = 0 := fun h => (e.map_rel_iff'.2 h).2
  have non : ∀ {i j}, i ≠ j ∧ ¬(maskGraph 18 g).Adj i j → ⟪z (e i), z (e j)⟫_ℝ ≠ 0 := fun h h' => h.2 (e.map_rel_iff'.1 ⟨e.injective.ne h.1, h'⟩)
  obtain ⟨x, y, U, hx, hy, h1, h2, h3, h4⟩ := seeds (hz.1 (e a)) (hz.1 (e b)) (adj hab) (adj har) (adj hbs) (non has) (non hbr) (hz.2 _ _ (e.injective.ne hbr.1)) (hz.2 _ _ (e.injective.ne has.1))
  refine ⟨x, y, U, hx, hy, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · rw [Pa]; exact h1
  · rw [Pb]; exact h2
  · rw [Pr]; exact h3
  · rw [Ps]; exact h4

/-- All rays of a row, and the equation of each right angle. -/
theorem all_rays {V : Type} {g : List ℕ} {z : V → E} (hz : RealRays z) (e : maskGraph 18 g ≃g orthGraph z) (P : List (List Pol)) (S : List (Fin 18 × Fin 18 × Fin 18)) (a b r s : Fin 18)
    (hab : (maskGraph 18 g).Adj a b) (har : (maskGraph 18 g).Adj a r) (hbs : (maskGraph 18 g).Adj b s) (has : a ≠ s ∧ ¬(maskGraph 18 g).Adj a s) (hbr : b ≠ r ∧ ¬(maskGraph 18 g).Adj b r)
    (Pa : ∀ x y, at' P x y a = ![1, 0, 0]) (Pb : ∀ x y, at' P x y b = ![0, 1, 0]) (Pr : ∀ x y, at' P x y r = ![0, 1, 1]) (Ps : ∀ x y, at' P x y s = ![1, 0, 1])
    (hS : ∀ x y : ℝ, ∀ t ∈ S, ∃ c : ℝ, qc x y (at' P x y t.2.1) (at' P x y t.2.2) = c • at' P x y t.1) (hc : chainOk g S [a, b, r, s] = true) (hall : ∀ i, i ∈ [a, b, r, s] ∨ i ∈ S.map Prod.fst) :
    ∃ (x y : ℝ) (U : E ≃ₗᵢ[ℝ] E), 0 < x ∧ 0 < y ∧ (∀ i, On U x y (z (e i)) (at' P x y i)) ∧ ∀ i j, i ≠ j → ((maskGraph 18 g).Adj i j ↔ qd x y (at' P x y i) (at' P x y j) = 0) := by
  obtain ⟨x, y, U, hx, hy, h⟩ := start hz e P a b r s hab har hbs has hbr Pa Pb Pr Ps
  have H := fun i => chain hz e hx hy S _ (hS x y) hc h i (hall i)
  refine ⟨x, y, U, hx, hy, H, fun i j hij => ?_⟩
  rw [← (H i).contact hx hy (H j) (hz.1 _) (hz.1 _)]
  exact ⟨fun h => (e.map_rel_iff'.2 h).2, fun h => e.map_rel_iff'.1 ⟨e.injective.ne hij, h⟩⟩

end ThreeColours
