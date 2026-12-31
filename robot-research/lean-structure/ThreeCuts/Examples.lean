import ThreeCuts.Check1
import ThreeCuts.Check2
import ThreeCuts.Check3

/-!
# Controls

`met_0` to `met_3`: in each of the four cases an explicit set of 29 or 30 rays with whole coordinates, with exactly thirteen geometric bases, that satisfies every condition of `Form`
except "no colouring", with an explicit colouring.  So `Shape` is not contradictory, every case occurs for real rays, and `CutSearch` without "no colouring" is false (`colouring_needed`).
The three numbers of a ray are whole numbers here, not the logarithms themselves; they satisfy the same linear equations and comparisons.
`theorem_needs_no_colouring`: 29 rays with thirteen bases, one ray in four of them, and only two cuts.
`geometry_met`: the geometric rules hold together with "no colouring" for the 31 rays of Conway and Kochen, in every orthonormal frame.
-/

set_option maxRecDepth 100000
set_option linter.deprecated false

open TriangleRules (GraphUncolourable orthGraph)
open TwoThreefold hiding sides triples
open BowTies (IsRays)
open QuadrantSwitches.Examples (Z3 sys raysOK isRays)

namespace ThreeCuts.Control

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

/-- What a control says: rays with whole coordinates whose graph of right angles satisfies everything in `Form` except "no colouring", in the case `C`, and has a colouring. -/
def Met (n : ℕ) (C : (G : SimpleGraph (Fin n)) → (Fin n → Place) → Fin n → Prop) : Prop :=
  ∃ (L : List Z3) (place : Fin n → Place) (l : Fin 3 → Fin n → ℝ) (X W : Fin n), IsRays (sys L : Fin n → TriangleRules.E) ∧
    Shape (orthGraph (sys L : Fin n → TriangleRules.E)) place l X W ∧ C (orthGraph (sys L : Fin n → TriangleRules.E)) place W ∧
    ¬GraphUncolourable (orthGraph (sys L : Fin n → TriangleRules.E)) (bases (orthGraph (sys L : Fin n → TriangleRules.E)))

lemma met {n : ℕ} {D : Dat n} (H : Chk D) {L : List Z3} (hr : raysOK L n = true) (h : ∀ v w, QuadrantSwitches.Examples.ob L v w = D.A v w) {c : Finset (Fin n)} (hc : colOK D c)
    {C : (G : SimpleGraph (Fin n)) → (Fin n → Place) → Fin n → Prop} (k : C (graph H) D.place D.y)
    (k' : Case0 (graph H) D.place ∨ Case1 (graph H) D.place ∨ Case2 (graph H) D.place D.y ∨ Case3 (graph H) D.place D.y) : Met n C := by
  refine ⟨L, D.place, lg D, D.x, D.y, isRays L hr, ?_⟩
  rw [graph_eq H hr h]
  exact ⟨shape H k', k, coloured H hc⟩

lemma case0 : Case0 (graph chk0) dat0.place :=
  ⟨by decide +kernel, by decide +kernel, by unfold Counts; simp only [sid_eq, tri_eq]; decide +kernel⟩
lemma case1 : Case1 (graph chk1) dat1.place :=
  ⟨⟨9, 8, by simp only [mul_eq]; decide +kernel⟩, Or.inl (by unfold Counts; simp only [sid_eq, tri_eq]; decide +kernel)⟩
lemma case2 : Case2 (graph chk2) dat2.place dat2.y :=
  ⟨⟨9, 8, 10, by decide +kernel, by decide +kernel, by
    rw [bases_eq]
    have k : ({1, 8, 10} : Finset (Fin 30)) ∈ dat2.B := by simp only [dat2, Finset.mem_insert, true_or, or_true]
    convert k using 1
    ext v; simp only [show dat2.y = 1 from rfl, Finset.mem_insert, Finset.mem_singleton]; tauto,
    by simp only [mul_eq]; decide +kernel⟩, Or.inr (by unfold Counts; simp only [sid_eq, tri_eq]; decide +kernel)⟩
lemma case3 : Case3 (graph chk3) dat3.place dat3.y :=
  ⟨by decide +kernel, ⟨10, 11, by decide +kernel, by
    rw [bases_eq]
    have k : ({1, 10, 11} : Finset (Fin 30)) ∈ dat3.B := by simp only [dat3, Finset.mem_insert, true_or, or_true]
    convert k using 1
    ext v; simp only [show dat3.y = 1 from rfl, Finset.mem_insert, Finset.mem_singleton]; tauto,
    by simp only [mul_eq]; decide +kernel⟩, Or.inr (by unfold Counts; simp only [sid_eq, tri_eq]; decide +kernel)⟩

/-- Case 0: 29 rays. -/
theorem met_0 : Met 29 fun G place _ => Case0 G place := met chk0 ray0.1 ray0.2 colours0 case0 (Or.inl case0)
/-- Case 1: 29 rays. -/
theorem met_1 : Met 29 fun G place _ => Case1 G place := met chk1 ray1.1 ray1.2 colours1 case1 (Or.inr (Or.inl case1))
/-- Case 2: 30 rays. -/
theorem met_2 : Met 30 fun G place W => Case2 G place W := met chk2 ray2.1 ray2.2 colours2 case2 (Or.inr (Or.inr (Or.inl case2)))
/-- Case 3: 30 rays. -/
theorem met_3 : Met 30 fun G place W => Case3 G place W := met chk3 ray3.1 ray3.2 colours3 case3 (Or.inr (Or.inr (Or.inr case3)))

/-- **"No colouring" cannot be left out of `CutSearch`.** -/
theorem colouring_needed : ¬∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (X W : V), ¬Shape G place l X W :=
  fun h => by obtain ⟨L, place, l, X, W, -, S, -⟩ := met_0; exact h _ place l X W S

/-- **"No colouring" cannot be left out of the theorem**: 29 rays, thirteen bases, a ray in four of them, two cuts. -/
theorem theorem_needs_no_colouring : ∃ (x : Fin 29 → TriangleRules.E) (X : Fin 29), IsRays x ∧ (bases (orthGraph x)).card = 13 ∧ mul (orthGraph x) X = 4 ∧
    (cuts (orthGraph x) X).card = 2 := by
  refine ⟨sys rays0, dat0.x, isRays _ ray0.1, ?_⟩
  rw [graph_eq chk0 ray0.1 ray0.2, bases_eq, mul_eq, cu_eq]
  decide +kernel

end ThreeCuts.Control

open Classical in
/-- **The geometric rules and "no colouring" do not exclude each other.** -/
theorem ThreeCuts.geometry_met (e : Fin 3 → TriangleRules.E) (he : Orthonormal ℝ e) :
    TwoHighStars.Geo (orthGraph Exchange.Examples.ck) (placeOf Exchange.Examples.ck e) (logOf Exchange.Examples.ck e) ∧
      GraphUncolourable (orthGraph Exchange.Examples.ck) (bases (orthGraph Exchange.Examples.ck)) :=
  ⟨TwoHighStars.geo Exchange.Examples.ck_isKS he, unc Exchange.Examples.ck_isKS⟩
