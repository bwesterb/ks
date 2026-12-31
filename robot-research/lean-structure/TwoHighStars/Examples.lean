import TwoHighStars.Data
import Exchange.Examples

/-!
# Controls

`rules_met_A` to `rules_met_D`: in each of the four cases an explicit incidence structure on 29 rays with exactly twelve bases satisfies ALL rules of the
search (with fifteen interior rays, and with whole numbers in place of the logarithms) and has a colouring.  So `Rules` is not contradictory, and in
`DoubleSearch` the condition "no colouring" cannot be left out (`colouring_needed`).
`geometry_met`: the geometric rules together with "no colouring" are met by the 31 rays of Conway and Kochen, in every orthonormal frame.
-/

set_option maxRecDepth 100000

open TriangleRules (GraphUncolourable)
open TwoThreefold

namespace TwoHighStars.Control

open Place

/-- A colouring: no right angle in `c`, every base is met. -/
def colOK {n : ℕ} (D : Dat n) (c : Finset (Fin n)) : Prop := (∀ v ∈ c, ∀ w ∈ c, D.A v w = false) ∧ ∀ t ∈ D.B, ∃ v ∈ t, v ∈ c

lemma coloured {n : ℕ} {D : Dat n} (H : Chk D) {c : Finset (Fin n)} (h : colOK D c) : ¬GraphUncolourable (graph H) (bases (graph H)) := fun hU => by
  obtain ⟨t, ht, m⟩ := hU {v | v ∈ c} fun v hv w hw o => by
    have o : D.A v w = true := o
    rw [h.1 v hv w hw] at o; cases o
  rw [bases_eq] at ht
  obtain ⟨v, h1, h2⟩ := h.2 t ht
  exact m v h1 h2

theorem chkA : Chk datA := by
  constructor
  case sub | degrees | rule_B =>
    intro t ht
    simp only [datA, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
theorem chkB : Chk datB := by
  constructor
  case sub | degrees | rule_B =>
    intro t ht
    simp only [datB, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
theorem chkC : Chk datC := by
  constructor
  case sub | degrees | rule_B =>
    intro t ht
    simp only [datC, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
theorem chkD : Chk datD := by
  constructor
  case sub | degrees | rule_B =>
    intro t ht
    simp only [datD, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel

/-- What a control says: all rules hold, and there is a colouring. -/
def Met (C : (G : SimpleGraph (Fin 29)) → (Fin 29 → Place) → Fin 29 → Fin 29 → Prop) : Prop :=
  ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (l : Fin 3 → Fin 29 → ℝ) (x y : Fin 29),
    Rules G place l x y 15 ∧ C G place x y ∧ ¬GraphUncolourable G (bases G)

lemma colA : colOK datA {0, 2, 4, 6, 8, 12, 13, 18, 20, 22, 24} := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datA, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Case A. -/
theorem rules_met_A : Met fun G place x y => CaseA G place x y := by
  have C : CaseA (graph chkA) datA.place datA.x datA.y := by
    refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
    · simp only [sid_eq, tri_eq]; decide +kernel
    · simp only [load_eq]; decide +kernel
    · simp only [sh_eq]; decide +kernel
  exact ⟨_, _, _, _, _, rules chkA (by norm_num) (Or.inl C), C, coloured chkA colA⟩

lemma colB : colOK datB {0, 3, 5, 7, 10, 12, 15, 18, 20, 22, 24} := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datB, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Case B. -/
theorem rules_met_B : Met fun G place x y => CaseB G place x y := by
  have C : CaseB (graph chkB) datB.place datB.x datB.y := by
    refine ⟨by decide +kernel, ⟨28, ?_⟩, ?_, ?_, ?_⟩
    · simp only [mul_eq, tog_iff]; decide +kernel
    · simp only [sid_eq, tri_eq]; decide +kernel
    · simp only [load_eq]; decide +kernel
    · simp only [sh_eq]; decide +kernel
  exact ⟨_, _, _, _, _, rules chkB (by norm_num) (Or.inr (Or.inl C)), C, coloured chkB colB⟩

lemma colC : colOK datC {5, 6, 11, 12, 14, 16, 17, 19, 21, 23} := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datC, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Case C. -/
theorem rules_met_C : Met fun G place x y => CaseC G place x y := by
  have C : CaseC (graph chkC) datC.place datC.x datC.y := by
    refine ⟨by decide +kernel, ⟨28, ?_⟩⟩
    simp only [mul_eq, tog_iff, load_eq, ext_eq, sid_eq, tri_eq]; decide +kernel
  exact ⟨_, _, _, _, _, rules chkC (by norm_num) (Or.inr (Or.inr (Or.inl C))), C, coloured chkC colC⟩

lemma colD : colOK datD {4, 9, 11, 12, 14, 15, 16, 18, 22, 27} := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datD, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Case D. -/
theorem rules_met_D : Met fun G place x y => CaseD G place x y := by
  have C : CaseD (graph chkD) datD.place datD.x datD.y := by
    refine ⟨⟨27, 28, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp only [mul_eq, tog_iff]; decide +kernel
    all_goals simp only [sid_eq, tri_eq]; decide +kernel
  exact ⟨_, _, _, _, _, rules chkD (by norm_num) (Or.inr (Or.inr (Or.inr C))), C, coloured chkD colD⟩

/-- **"No colouring" cannot be left out of `DoubleSearch`.** -/
theorem colouring_needed : ¬∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (x y : V), ¬Rules G place l x y 15 :=
  fun h => by obtain ⟨G, place, l, x, y, R, -⟩ := rules_met_A; exact h G place l x y R

end TwoHighStars.Control

open Classical in
/-- **The geometric rules and "no colouring" do not exclude each other**: the 31 rays of Conway and Kochen, in every orthonormal frame. -/
theorem TwoHighStars.geometry_met (e : Fin 3 → TriangleRules.E) (he : Orthonormal ℝ e) :
    TwoHighStars.Geo (TriangleRules.orthGraph Exchange.Examples.ck) (TwoThreefold.placeOf Exchange.Examples.ck e) (TwoThreefold.logOf Exchange.Examples.ck e) ∧
      GraphUncolourable (TriangleRules.orthGraph Exchange.Examples.ck) (bases (TriangleRules.orthGraph Exchange.Examples.ck)) :=
  ⟨TwoHighStars.geo Exchange.Examples.ck_isKS he, unc Exchange.Examples.ck_isKS⟩
