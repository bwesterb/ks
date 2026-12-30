import OneCut.Graph
import BowTies.Main

/-! # The four small type bounds

Item 3 follows from item 1 with one ray less (`zeroZeroNeeds_of`): 19 instead of the 18 of the text.  Item 4 is proved
by hand (`oneZeroNeeds_ten`), from the graph statement `choose_one_zero`. -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace OneCut

/-- Two rays have a common perpendicular. -/
theorem exists_perp2 {u v : E} (hu : u ≠ 0) (h : ∀ r : ℝ, v ≠ r • u) :
    ∃ p : E, p ≠ 0 ∧ ⟪p, u⟫_ℝ = 0 ∧ ⟪p, v⟫_ℝ = 0 := by
  refine ⟨BowTies.cross u v, fun h0 => ?_, cross_orth_left u v, cross_orth_right u v⟩
  have e0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [BowTies.cross] using congrArg (fun z : E => z 0) h0
  have e1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [BowTies.cross] using congrArg (fun z : E => z 1) h0
  have e2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [BowTies.cross] using congrArg (fun z : E => z 2) h0
  have : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hu; ext i; fin_cases i
    exacts [hn.1, hn.2.1, hn.2.2]
  rcases this with k | k | k
  · refine h (v 0 / u 0) ?_
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith
  · refine h (v 1 / u 1) ?_
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith
  · refine h (v 2 / u 2) ?_
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith

/-- **Item 3 from item 1.**  If a forced 0 needs `N + 1` rays, then forbidding 00 on two rays needs `N`: add the common
perpendicular `p` of the two rays, if it is absent; `p = 1` would make both 0, so `p` is forced to 0. -/
theorem zeroZeroNeeds_of {N : ℕ} (h : ThreeLoose.ZeroNeeds (N + 1)) : ZeroZeroNeeds N := by
  classical
  intro Y _ y a b hy hab hf
  obtain ⟨p, p0, pa, pb⟩ := exists_perp2 (hy.ne_zero a) (hy.not_parallel a b hab)
  by_cases hp : ∃ j, ∃ r : ℝ, y j = r • p
  · obtain ⟨j, r, hj⟩ := hp
    have ja : Orth y j a := by rw [Orth, hj, inner_smul_left, pa, mul_zero]
    have jb : Orth y j b := by rw [Orth, hj, inner_smul_left, pb, mul_zero]
    have := h Y y j hy fun c hc hjc => by
      rcases hf c hc with k | k
      exacts [hc.not_orth j hjc a k (hy.ne_of_orth ja) ja, hc.not_orth j hjc b k (hy.ne_of_orth jb) jb]
    omega
  · push Not at hp
    let z : Option Y → E := fun o => o.elim p y
    have hz : IsRays z := by
      refine ⟨fun o => ?_, fun o o' hne r => ?_⟩
      · cases o
        exacts [p0, hy.ne_zero _]
      · cases o <;> cases o'
        · exact absurd rfl hne
        · exact hp _ r
        · rename_i j
          intro e
          have e : p = r • y j := e
          have r0 : r ≠ 0 := by rintro rfl; exact p0 (by rw [e, zero_smul])
          exact hp j r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
        · exact hy.not_parallel _ _ (fun e => hne (congrArg some e)) r
    have := h (Option Y) z none hz fun c hc hpc => by
      have col : IsColouring y Set.univ (some ⁻¹' c) :=
        ⟨fun _ _ => trivial, fun v hv w hw hvw => hc.not_orth (some v) hv (some w) hw (by simpa using hvw),
          fun T hT _ => hc.meets (fun i => some (T i)) hT fun _ => trivial⟩
      rcases hf _ col with k | k
      exacts [hc.not_orth none hpc (some a) k (by simp) pa, hc.not_orth none hpc (some b) k (by simp) pb]
    rw [Fintype.card_option] at this
    omega

/-- The graph of all right angles has no four-cycle. -/
theorem noSquare_orthGraph {V : Type} {x : V → E} (hx : IsRays x) : NoSquare (orthGraph x) :=
  fun _ _ _ _ ac bd h1 h2 h3 h4 => no_ring_of_four hx ac bd h1.2 h2.2 h3.2 h4.2

/-- A set of points of the graph without an edge that meets every triangle is a colouring. -/
theorem isColouring_of_graph {V : Type} {x : V → E} (hx : IsRays x) {S : Set V}
    (h1 : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) (h2 : ∀ q, Tri (orthGraph x) q → ∃ a ∈ q, a ∈ S) :
    IsColouring x Set.univ S := by
  classical
  refine ⟨fun _ _ => trivial, fun v hv w hw hvw o => h1 v hv w hw ⟨hvw, o⟩, fun T hT _ => ?_⟩
  have adj : ∀ i j, i ≠ j → (orthGraph x).Adj (T i) (T j) := fun i j hij => ⟨hx.ne_of_orth (hT i j hij), hT i j hij⟩
  obtain ⟨a, ha, hS⟩ := h2 {T 0, T 1, T 2} (SimpleGraph.is3Clique_iff.2
    ⟨_, _, _, adj 0 1 (by decide), adj 0 2 (by decide), adj 1 2 (by decide), rfl⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  exacts [⟨0, hS⟩, ⟨1, hS⟩, ⟨2, hS⟩]

/-- **Item 4: forbidding 10 on two rays needs ten rays.**  No computer search. -/
theorem oneZeroNeeds_ten : OneZeroNeeds 10 := by
  intro Y _ y a b hy hab hf
  by_contra h
  obtain ⟨S, h1, h2, h3, h4⟩ := choose_one_zero (noSquare_orthGraph hy) (by omega : Fintype.card Y ≤ 9) hab
  exact h4 (hf S (isColouring_of_graph hy h1 h2) h3)

end OneCut
