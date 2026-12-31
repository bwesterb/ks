import LinearRelations.Main
import RealEmbeddings.Examples

/-! # Controls: the hypotheses can be met, and what fails without them -/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace LinearRelations.Examples

/-- **A smallest system exists**, with the set `Y` of section 4 (all rays) at every base; so the main theorems speak about
something. -/
theorem smallest_with_frame : ∃ (V : Type) (_ : Fintype V) (x : V → E), IsSmallestKS x ∧ Fintype.card V ≤ 31 ∧
    Nonempty (Frame x Set.univ) ∧ MeetsBases x Set.univ := by
  obtain ⟨V, i, x, h, hc, hn⟩ := RealEmbeddings.Examples.smallest_exists
  obtain ⟨s⟩ := exists_skeleton h.ks
  exact ⟨V, i, x, h, hn, ⟨⟨s, fun _ => trivial, fun _ => trivial, trivial⟩⟩, fun _ _ _ _ _ _ => Or.inl trivial⟩

theorem mem_algebraic {M : Subfield ℝ} (h : Multiquadratic ⊥ M) {r : ℝ} (hr : r ∈ M) : IsAlgebraic ℚ r := by
  obtain ⟨D, -, hD, rfl⟩ := h
  let A : Subfield ℝ := (algebraicClosure ℚ ℝ).toSubfield
  have mA : ∀ r, r ∈ A ↔ IsAlgebraic ℚ r := fun r => mem_algebraicClosure_iff
  have bot : (⊥ : Subfield ℝ) ≤ A := bot_le
  have : rootsField ⊥ D ≤ A := by
    refine Subfield.closure_le.2 ?_
    rintro s (hs | ⟨d, hd, rfl⟩)
    · exact bot hs
    · refine (mA _).2 (IsAlgebraic.of_pow two_pos ?_)
      rw [Real.sq_sqrt (hD d hd).1.le]
      exact (mA _).1 (bot (hD d hd).2)
  exact (mA r).1 (this hr)

/-- **Without "smallest system" the theorem is false**: two rays at a right angle in the rational plane `z = 0`, `(1,t,0)` and
`(-t,1,0)` with `t` transcendental.  Both lie on a `ℚ`-plane, and the field of their coordinates is not multiquadratic. -/
theorem needs_smallest : ∃ x : Fin 2 → E, BowTies.IsRays x ∧ (orthGraph x).Adj 0 1 ∧
    (∀ v, OnKPlane ⊥ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (x v)) ∧
    ¬Multiquadratic ⊥ (allField ⊥ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis x) := by
  obtain ⟨t, t0, ht⟩ := RealEmbeddings.Examples.exists_t
  have htr : Transcendental ℚ t := fun h => ht (by
    have h1 : IsAlgebraic ℚ (1 : ℝ) := isAlgebraic_one
    have := (h1.add (h.pow 2)).inv
    rwa [← one_div] at this)
  let x : Fin 2 → E := ![!₂[1, t, 0], !₂[-t, 1, 0]]
  have o : ⟪x 0, x 1⟫_ℝ = 0 := by simp [x, PiLp.inner_apply, Fin.sum_univ_three]
  have r : ∀ v i, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr (x v) i = x v i := fun v i => by
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have n0 : x 0 ≠ 0 := fun h => by have := congrFun (congrArg (fun p : E => (p : Fin 3 → ℝ)) h) 0; simp [x] at this
  have n1 : x 1 ≠ 0 := fun h => by have := congrFun (congrArg (fun p : E => (p : Fin 3 → ℝ)) h) 1; simp [x] at this
  refine ⟨x, ⟨fun v => ?_, fun v w hvw s e => ?_⟩, ⟨by decide, o⟩, fun v => ⟨![0, 0, 1], fun i => ?_, ?_, ?_⟩, fun h => ?_⟩
  · fin_cases v
    exacts [n0, n1]
  · have : ⟪x v, x w⟫_ℝ = 0 := by
      fin_cases v <;> fin_cases w <;> first
        | exact absurd rfl hvw
        | exact o
        | exact (real_inner_comm _ _).trans o
    have hw : x w ≠ 0 := by fin_cases w; exacts [n0, n1]
    refine hw (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    nth_rw 1 [e]; rw [real_inner_smul_left, this, mul_zero]
  · fin_cases i <;> simp [zero_mem, one_mem]
  · intro h; have := congrFun h 2; simp at this
  · rw [Fin.sum_univ_three, r, r, r]; fin_cases v <;> simp [x]
  · refine htr (mem_algebraic h (Subfield.subset_closure (Or.inr ⟨0, 1, 0, ?_⟩)))
    rw [r, r]; simp [x]

/-- The Petersen graph as a table of rows: the bits of `row i` are the neighbours of `i`. -/
def row : Fin 10 → ℕ := ![50, 69, 138, 276, 521, 385, 770, 548, 104, 208]

/-- **Twelve vertices are needed in the graph lemma**: the Petersen graph has ten vertices with three neighbours each, no triangle, no
ring of four, and no five vertices without an edge. -/
theorem ten_not_enough : ∃ G : SimpleGraph (Fin 10), SevenApart.NoSquare G ∧
    (∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) ∧ (∀ v, ∃ s : Finset (Fin 10), s.card = 3 ∧ ∀ w ∈ s, G.Adj v w) ∧
    ¬∃ s : Finset (Fin 10), s.card = 5 ∧ ∀ v ∈ s, ∀ w ∈ s, ¬G.Adj v w := by
  let G : SimpleGraph (Fin 10) :=
    { Adj := fun i j => (row i).testBit j = true
      symm := ⟨by decide +kernel⟩
      loopless := ⟨by decide +kernel⟩ }
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · show ∀ a b c d : Fin 10, a ≠ c → b ≠ d → (row a).testBit b = true → (row b).testBit c = true → (row c).testBit d = true →
      ¬(row d).testBit a = true
    decide +kernel
  · show ∀ a b c : Fin 10, (row a).testBit b = true → (row b).testBit c = true → ¬(row c).testBit a = true
    decide +kernel
  · have : ∀ v : Fin 10, (Finset.univ.filter fun w : Fin 10 => (row v).testBit w = true).card = 3 := by decide +kernel
    exact fun v => ⟨_, this v, fun w hw => (Finset.mem_filter.1 hw).2⟩
  · show ¬∃ s : Finset (Fin 10), s.card = 5 ∧ ∀ v ∈ s, ∀ w ∈ s, ¬(row v).testBit w = true
    decide +kernel

end LinearRelations.Examples
