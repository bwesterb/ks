import FlatFits.ExampleData
import FlatFits.CheckLists

/-!
# Controls: the hypotheses are needed, the obstructions are minimal
-/

open scoped InnerProductSpace
open TriangleRules SimpleGraph

namespace FlatFits

/-- **Flatness is needed.**  Eight bases through one ray: the graph of bases is complete, so it
contains obstruction A, and the system has a faithful placement. -/
theorem flat_needed : HasObstruction (baseGraph (triples 17 pencil)) ∧ ¬Flat (triples 17 pencil) ∧
    ∃ x : Fin 17 → E, Faithful x (triples 17 pencil) := by
  have h1 : obsA ⊑ baseGraph (triples 17 pencil) :=
    checkCopy_sound (show checkCopy 8 17 edgesA pencil pencil = true by decide +kernel)
  have h2 : ∃ x : Fin 17 → E, Faithful x (triples 17 pencil) := by
    have h : check intOps pencil pencilPos = true := by decide +kernel
    have key : ∀ {n : ℕ} [NeZero n], pencilPos.length = n →
        ∃ x : Fin n → E, Faithful x (triples n pencil) := by
      intro n _ e; subst e; exact ⟨_, check_sound intReads h⟩
    exact key (by decide +kernel)
  refine ⟨Or.inl h1, fun hf => ?_, h2⟩
  obtain ⟨x, hx⟩ := h2
  exact no_flat_system hf (Or.inl h1) x hx.toPlaces

/-- **"Different rays on different lines" is needed.**  A can be placed on the three axes if rays may
coincide. -/
theorem different_needed : ∃ r : Fin edgesA.length → E, (∀ i, r i ≠ 0) ∧
    ∀ i j, i ≠ j → (edgesA[i].1 = edgesA[j].1 ∨ edgesA[i].1 = edgesA[j].2 ∨
      edgesA[i].2 = edgesA[j].1 ∨ edgesA[i].2 = edgesA[j].2) → ⟪r i, r j⟫_ℝ = 0 := by
  refine ⟨fun i => EuclideanSpace.single (colourA.getD i 0) (1 : ℝ), fun i => by simp, ?_⟩
  have key : ∀ i j : Fin edgesA.length, i ≠ j → (edgesA[i].1 = edgesA[j].1 ∨
      edgesA[i].1 = edgesA[j].2 ∨ edgesA[i].2 = edgesA[j].1 ∨ edgesA[i].2 = edgesA[j].2) →
      colourA.getD i 0 ≠ colourA.getD j 0 := by decide +kernel
  intro i j hij h
  have := key i j hij h
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_right this, mul_zero]

/-- The edges have a common end. -/
def common (e f : ℕ × ℕ) : Bool := e.1 == f.1 || (e.1 == f.2 || (e.2 == f.1 || e.2 == f.2))

/-- Check of a placement of the edges of a list. -/
def checkEdges {R : Type} (o : Ops R) (z : R) (L : List (ℕ × ℕ)) (vs : List (R × R × R)) : Bool :=
  (1).blt L.length && (List.range L.length).all fun i => (List.range L.length).all fun j =>
    i == j || (!o.par (vs.getD i (z, z, z)) (vs.getD j (z, z, z)) &&
      (!common (L.getD i (0, 0)) (L.getD j (0, 0)) ||
        o.orth (vs.getD i (z, z, z)) (vs.getD j (z, z, z))))

theorem checkEdges_sound {R : Type} {o : Ops R} {φ : R → ℝ} (hφ : Reads o φ) {z : R}
    {L : List (ℕ × ℕ)} {vs : List (R × R × R)} (h : checkEdges o z L vs = true) :
    ∃ r, EdgePlacement L r := by
  simp only [checkEdges, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨h1, h⟩ := h
  let r : Fin L.length → E := fun i => !₂[φ (vs.getD i (z, z, z)).1,
    φ (vs.getD i (z, z, z)).2.1, φ (vs.getD i (z, z, z)).2.2]
  have np : ∀ i j, i ≠ j → ∀ t : ℝ, r j ≠ t • r i := by
    intro i j hij t e
    have h2 := ((h i i.2 j j.2).resolve_left fun q => hij (Fin.ext q)).1
    rw [par_of hφ e] at h2
    exact absurd h2 (by simp)
  refine ⟨r, fun i e => ?_, np, fun i j hij hc => ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j : Fin L.length, j ≠ i :=
      Fintype.exists_ne_of_one_lt_card (by simpa using h1) i
    exact np j i hj 0 (by rw [e]; simp)
  · have h2 := ((h i i.2 j j.2).resolve_left fun q => hij (Fin.ext q)).2
    have hc' : common (L.getD i (0, 0)) (L.getD j (0, 0)) = true := by
      simpa [common, List.getD] using hc
    rw [hc'] at h2
    exact (orth_iff hφ _ _).1 (h2.resolve_left (by simp))

/-- **The obstructions are minimal**: without any one of its edges each of A, B, C, D has a
placement with all rays different. -/
theorem minimal : (∀ k < 10, ∃ r, EdgePlacement (edgesA.eraseIdx k) r) ∧
    (∀ k < 13, ∃ r, EdgePlacement (edgesB.eraseIdx k) r) ∧
    (∀ k < 13, ∃ r, EdgePlacement (edgesC.eraseIdx k) r) ∧
    (∀ k < 13, ∃ r, EdgePlacement (edgesD.eraseIdx k) r) := by
  have a : ((List.range 10).all fun k => checkEdges intOps 0 (edgesA.eraseIdx k) (lessA.getD k [])) = true := by
    decide +kernel
  have b : ((List.range 13).all fun k => checkEdges intOps 0 (edgesB.eraseIdx k) (lessB.getD k [])) = true := by
    decide +kernel
  have c : ((List.range 13).all fun k => checkEdges intOps 0 (edgesC.eraseIdx k) (lessC.getD k [])) = true := by
    decide +kernel
  have d : ((List.range 13).all fun k =>
      k == 8 || checkEdges intOps 0 (edgesD.eraseIdx k) (lessD.getD k [])) = true := by
    decide +kernel
  have e : checkEdges rootOps (0, 0) (edgesD.eraseIdx 8) lessD8 = true := by decide +kernel
  refine ⟨fun k hk => checkEdges_sound intReads (List.all_eq_true.1 a k (List.mem_range.2 hk)),
    fun k hk => checkEdges_sound intReads (List.all_eq_true.1 b k (List.mem_range.2 hk)),
    fun k hk => checkEdges_sound intReads (List.all_eq_true.1 c k (List.mem_range.2 hk)),
    fun k hk => ?_⟩
  by_cases h8 : k = 8
  · subst h8; exact checkEdges_sound rootReads e
  · have := List.all_eq_true.1 d k (List.mem_range.2 hk)
    rw [Bool.or_eq_true, beq_iff_eq] at this
    exact checkEdges_sound intReads (this.resolve_left h8)

end FlatFits
