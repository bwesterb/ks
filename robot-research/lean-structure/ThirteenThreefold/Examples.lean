import ThirteenThreefold.Check7

/-!
# Controls

* `met_C` to `met_G`: in each of the five cases an explicit set of 29 or 30 rays with whole coordinates, with exactly thirteen geometric bases, that satisfies every condition of `Shape`,
  with an explicit colouring.  So `Shape` is not contradictory and every case occurs for real rays (`shape_occurs`).  (These sets break one rule of `Rules`: `extra`.)
  The three numbers of a ray are whole numbers here, not the logarithms themselves; they satisfy the same linear equations and comparisons.
* `needs_no_colouring`: 29 rays with thirteen bases and a ray in four of them: "uncolourable" cannot be left out of the theorem.
The systems of Conway and Kochen and of Peres: `Systems.lean`.
-/

set_option maxRecDepth 100000
set_option linter.deprecated false

open TriangleRules (GraphUncolourable orthGraph)
open TwoThreefold hiding sides triples
open BowTies (IsRays)
open QuadrantSwitches.Examples (Z3 sys raysOK isRays)

namespace ThirteenThreefold.Control

open Place

lemma coloured {n : ℕ} {D : Dat n} (H : Chk D) {c : Finset (Fin n)} (h : colOK D c) : ¬GraphUncolourable (graph H) (bases (graph H)) := fun hU => by
  obtain ⟨t, ht, m⟩ := hU {v | v ∈ c} fun v hv w hw o => by
    have o : D.A v w = true := o
    rw [h.1 v hv w hw] at o; cases o
  rw [bases_eq] at ht
  obtain ⟨v, h1, h2⟩ := h.2 t ht
  exact m v h1 h2

/-- The graph of the table is the graph of all right angles between the rays. -/
lemma graph_eq {n : ℕ} {D : Dat n} (H : Chk D) {L : List Z3} (hr : raysOK L n = true) (h : ∀ v w, QuadrantSwitches.Examples.ob L v w = D.A v w) :
    orthGraph (sys L : Fin n → TriangleRules.E) = graph H := by
  ext v w; rw [CommonMate.Examples.adj L hr, h]; exact Iff.rfl

/-- What a control says: rays with whole coordinates whose graph of right angles satisfies everything in `Shape`, in the case `C`, and has a colouring. -/
def Met (n : ℕ) (C : (G : SimpleGraph (Fin n)) → (Fin n → Place) → Fin n → Prop) : Prop :=
  ∃ (L : List Z3) (place : Fin n → Place) (l : Fin 3 → Fin n → ℝ) (X : Fin n), IsRays (sys L : Fin n → TriangleRules.E) ∧
    Shape (orthGraph (sys L : Fin n → TriangleRules.E)) place l X ∧ C (orthGraph (sys L : Fin n → TriangleRules.E)) place X ∧
    ¬GraphUncolourable (orthGraph (sys L : Fin n → TriangleRules.E)) (bases (orthGraph (sys L : Fin n → TriangleRules.E)))

lemma met {n : ℕ} {D : Dat n} (H : Chk D) {L : List Z3} (hr : raysOK L n = true) (h : ∀ v w, QuadrantSwitches.Examples.ob L v w = D.A v w) {c : Finset (Fin n)} (hc : colOK D c)
    {C : (G : SimpleGraph (Fin n)) → (Fin n → Place) → Fin n → Prop} (k : C (graph H) D.place D.x)
    (k' : (∃ W, CaseC (graph H) D.place W ∨ CaseD (graph H) D.place D.x W) ∨
      ∃ Y Z, CaseE (graph H) D.place D.x Y Z ∨ CaseF (graph H) D.place D.x Y Z ∨ CaseG (graph H) D.place D.x Y Z) : Met n C := by
  refine ⟨L, D.place, lg D, D.x, isRays L hr, ?_⟩
  rw [graph_eq H hr h]
  exact ⟨shape H k', k, coloured H hc⟩

lemma caseC : CaseC (graph chk3) dat3.place 10 :=
  ⟨(pl_iff chk3).1 (by decide +kernel), by rw [mul_eq]; decide +kernel, by decide +kernel, ⟨1, 11, by decide +kernel, by
    rw [bases_eq]
    have k : ({1, 10, 11} : Finset (Fin 29)) ∈ dat3.B := by simp only [dat3, Finset.mem_insert, true_or, or_true]
    convert k, by simp only [mul_eq]; decide +kernel⟩, by unfold Counts; simp only [sid_eq, tri_eq]; decide +kernel⟩
lemma caseD : CaseD (graph chk4) dat4.place dat4.x 9 :=
  ⟨(pl_iff chk4).1 (by decide +kernel), by rw [mul_eq]; decide +kernel, ⟨2, 1, 10, by decide +kernel, by decide +kernel, by
    rw [bases_eq]
    have k : ({0, 1, 2} : Finset (Fin 30)) ∈ dat4.B := by simp only [dat4, Finset.mem_insert, true_or, or_true]
    convert k using 1
    ext v; simp only [show dat4.x = 0 from rfl, Finset.mem_insert, Finset.mem_singleton]; tauto, by
    rw [bases_eq]
    have k : ({1, 9, 10} : Finset (Fin 30)) ∈ dat4.B := by simp only [dat4, Finset.mem_insert, true_or, or_true]
    convert k, by simp only [mul_eq]; decide +kernel⟩, Or.inr (by unfold Counts; simp only [sid_eq, tri_eq]; decide +kernel)⟩
lemma best5 : ∀ t ∈ dat5.B, dat5.x ∈ t → ∑ v ∈ t, dat5.R v ≤ dat5.R dat5.x + dat5.R 2 + dat5.R 1 := by
  intro t ht
  simp only [dat5, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
lemma best6 : ∀ t ∈ dat6.B, dat6.x ∈ t → ∑ v ∈ t, dat6.R v ≤ dat6.R dat6.x + dat6.R 2 + dat6.R 1 := by
  intro t ht
  simp only [dat6, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
lemma best7 : ∀ t ∈ dat7.B, dat7.x ∈ t → ∑ v ∈ t, dat7.R v ≤ dat7.R dat7.x + dat7.R 2 + dat7.R 1 := by
  intro t ht
  simp only [dat7, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
lemma flatE : Flat (graph chk5) dat5.place dat5.x 2 1 :=
  flat chk5 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) best5
lemma flatF : Flat (graph chk6) dat6.place dat6.x 2 1 :=
  flat chk6 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) best6
lemma flatG : Flat (graph chk7) dat7.place dat7.x 2 1 :=
  flat chk7 rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) best7
lemma caseE : CaseE (graph chk5) dat5.place dat5.x 2 1 :=
  ⟨flatE, by simp only [mul_eq]; decide +kernel, by unfold Counts; simp only [sid_eq, tri_eq]; decide +kernel⟩
lemma caseF : CaseF (graph chk6) dat6.place dat6.x 2 1 :=
  ⟨flatF, by simp only [mul_eq]; decide +kernel, 1, by norm_num, 0, by norm_num, 5, by norm_num, by unfold Counts; simp only [sid_eq, tri_eq]; decide +kernel⟩
lemma caseG : CaseG (graph chk7) dat7.place dat7.x 2 1 :=
  ⟨flatG, by simp only [mul_eq]; decide +kernel, ⟨2, by norm_num, by norm_num, 2, by norm_num, by norm_num, 2, by norm_num, by unfold Counts; simp only [sid_eq, tri_eq]; decide +kernel⟩,
    fun y (o : dat7.A dat7.x y = true) h => by
      rw [mul_eq] at h; rw [sup_eq, sup_eq]
      exact (by decide +kernel : ∀ y, dat7.A dat7.x y = true → dat7.R y = 2 → sup dat7 y ≤ sup dat7 2) y o h⟩

/-- Case C: 29 rays. -/
theorem met_C : Met 29 fun G place _ => ∃ W, CaseC G place W := met chk3 ray3.1 ray3.2 colours3 ⟨_, caseC⟩ (Or.inl ⟨_, Or.inl caseC⟩)
/-- Case D: 30 rays. -/
theorem met_D : Met 30 fun G place X => ∃ W, CaseD G place X W := met chk4 ray4.1 ray4.2 colours4 ⟨_, caseD⟩ (Or.inl ⟨_, Or.inr caseD⟩)
/-- Case E: 30 rays. -/
theorem met_E : Met 30 fun G place X => ∃ Y Z, CaseE G place X Y Z := met chk5 ray5.1 ray5.2 colours5 ⟨_, _, caseE⟩ (Or.inr ⟨_, _, Or.inl caseE⟩)
/-- Case F: 30 rays. -/
theorem met_F : Met 30 fun G place X => ∃ Y Z, CaseF G place X Y Z := met chk6 ray6.1 ray6.2 colours6 ⟨_, _, caseF⟩ (Or.inr ⟨_, _, Or.inr (Or.inl caseF)⟩)
/-- Case G: 30 rays. -/
theorem met_G : Met 30 fun G place X => ∃ Y Z, CaseG G place X Y Z := met chk7 ray7.1 ray7.2 colours7 ⟨_, _, caseG⟩ (Or.inr ⟨_, _, Or.inr (Or.inr caseG)⟩)

/-- **The shape alone is not contradictory.** -/
theorem shape_occurs : ¬∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (X : V), ¬Shape G place l X :=
  fun h => by obtain ⟨L, place, l, X, -, S, -⟩ := met_C; exact h _ place l X S

/-- **"Uncolourable" cannot be left out of the theorem**: 29 rays, thirteen bases, a ray in four of them. -/
theorem needs_no_colouring : ∃ (x : Fin 29 → TriangleRules.E) (X : Fin 29), IsRays x ∧ (bases (orthGraph x)).card = 13 ∧ mul (orthGraph x) X = 4 := by
  refine ⟨sys rays3, dat3.x, isRays _ ray3.1, ?_⟩
  rw [graph_eq chk3 ray3.1 ray3.2, bases_eq, mul_eq]
  decide +kernel

end ThirteenThreefold.Control
