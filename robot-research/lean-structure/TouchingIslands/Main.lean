import TouchingIslands.Three
import TouchingIslands.Tangent

/-!
# When islands touch: the main theorems (math-model 038b)

Definitions: `Statement.lean`.  `RaySystem x T`: rays on different lines, `T` any finite list of bases without a colouring.
`IsIsland x T P S F`: `P` is an island, `S` its selection, `F` the base it misses.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake

namespace TouchingIslands
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S S' : Set V} {F F' : Finset V} {P Q : Set E}

/-! ### Section 1 -/

/-- **Single failures are maximal** independent sets of rays in bases, and have at least two members.  For any graph without a four-cycle. -/
theorem single_failure {G : SimpleGraph V} (h : Sys G T) (hS : SingleFailure G T S F) :
    (∀ D ⊆ used T, Indep G D → S ⊆ D → D = S) ∧ ∃ v ∈ S, ∃ w ∈ S, v ≠ w := by
  refine ⟨fun D h1 h2 h3 => hS.maximal h h1 h2 h3, ?_⟩
  obtain ⟨a, -⟩ := Finset.card_pos.1 (by rw [(h.tri F hS.miss.1).card_eq]; norm_num : 0 < F.card)
  obtain ⟨v, hv, -⟩ := hS.two h a
  obtain ⟨w, hw, k⟩ := hS.two h v
  exact ⟨v, hv, w, hw, k.symm⟩

/-- **Islands are the nonempty intersections of the open caps of single failures**: every island of the library `Islands` has a selection and a
missed base, both unique; it is the intersection of the open caps of the selection; and every single failure whose open caps meet arises. -/
theorem islands_eq (hU : RaySystem x T) :
    (∀ P ∈ Islands.islands x T, ∃ S F, IsIsland x T P S F) ∧ (∀ P S F, IsIsland x T P S F → P ∈ Islands.islands x T) ∧
    (∀ P S F, IsIsland x T P S F ↔ SingleFailure (orthGraph x) T S F ∧ P = openCaps x S ∧ P.Nonempty) ∧
    ∀ P S F S' F', IsIsland x T P S F → IsIsland x T P S' F' → S = S' ∧ F = F' := by
  refine ⟨?_, ?_, fun P S F => ⟨fun h => h.spec hU, ?_⟩, fun P S F S' F' h h' => h.unique hU h'⟩
  · rintro P ⟨p, hp, rfl⟩
    obtain ⟨F, hF⟩ := Finset.card_eq_one.1 hp
    exact ⟨_, F, p, hp, rfl, rfl, hF⟩
  · rintro P S F ⟨p, hp, e, -⟩; exact ⟨p, hp, e⟩
  · rintro ⟨h1, rfl, h2⟩; exact isIsland_of hU h1 h2

/-- **The closure of an island** (on the unit sphere) is the intersection of the closed caps of its selection; towards a point of it the selected
rays have pairwise positive scalar products. -/
theorem island_closure (hU : RaySystem x T) (h : IsIsland x T P S F) :
    border P = closedCaps x S ∧ ∀ p ∈ border P, ∀ v ∈ S, ∀ w ∈ S, 0 < ⟪p, ray x v⟫_ℝ * ⟪p, ray x w⟫_ℝ * ⟪ray x v, ray x w⟫_ℝ := by
  refine ⟨h.border hU, fun p hp v hv w hw => ?_⟩
  rw [h.border hU] at hp
  exact tri_pos hp.1 (hU.unit v) (hU.unit w) (hp.2 v hv) (hp.2 w hw) (hU.ne_zero (h.spec hU).1.one.indep hv hw)

/-- **No boundary circle meets an island**: on an island every ray in a base that is not selected is more than 45 degrees away, and every selected
ray less than 45 degrees.  So removing the circles from the definition of an island removes nothing. -/
theorem no_circles (hU : RaySystem x T) (h : IsIsland x T P S F) {p : E} (hp : p ∈ P) (h1 : ‖p‖ = 1) {v : V} (hv : v ∈ used T) :
    (v ∈ S → 1 / 2 < ⟪p, ray x v⟫_ℝ ^ 2) ∧ (v ∉ S → ⟪p, ray x v⟫_ℝ ^ 2 < 1 / 2) := by
  obtain ⟨hS, e, -⟩ := h.spec hU
  rw [e] at hp
  refine ⟨fun k => (hU.near h1 v).1 (hp v k), fun k => ?_⟩
  obtain ⟨z, hz, a⟩ := hS.blocked hU.sys hv k
  have k1 := (hU.near h1 z).1 (hp z hz)
  have g := gram_nonneg h1 (hU.unit v) (hU.unit z)
  rw [hU.adj a] at g
  linarith

/-! ### Section 2 -/

/-- **The ties at a unit vector**: at most one partner; not orthogonal to strict selections; a base with a tie has no strict selection. -/
theorem ties_facts (hU : RaySystem x T) {p : E} (hp : ‖p‖ = 1) :
    Matched (orthGraph x) (ties x T p) ∧ (∀ v ∈ sel x T p, ∀ w ∈ ties x T p, ¬(orthGraph x).Adj v w) ∧
    ∀ t ∈ T, (∃ v ∈ t, v ∈ ties x T p) → ∀ v ∈ t, v ∉ sel x T p :=
  ⟨ties_matched hU hp, fun _ hv _ hw => (sel_tie hU hp hv hw).2, fun _ ht ⟨_, hv, hv'⟩ _ hw hw' =>
    have k := sel_tie hU hp hw' hv'
    k.2 (hU.sys.adj ht hw hv k.1)⟩

/-- **Formula (1)**: the least number of missed bases over all completions of the strict selections, and it is at least 1. -/
theorem formula_one (hU : RaySystem x T) {p : E} (hp : ‖p‖ = 1) :
    IsLeast {k | ∃ I ⊆ tieSet x T p, Indep (orthGraph x) ↑I ∧ k = (failing T (sel x T p ∪ ↑I)).card}
      (leastFailures (orthGraph x) T (sel x T p) (tieSet x T p)) ∧
    1 ≤ leastFailures (orthGraph x) T (sel x T p) (tieSet x T p) := local_count hU hp

/-- **What changes when two islands touch.**  The changed rays form a perfect matching of orthogonal pairs without further right angles between
them.  If the missed base is the same, all exchanged pairs are silent (two private rays of one base).  Otherwise one pair transfers the
failure, between two disjoint bases, and all other pairs are silent. -/
theorem touching (hU : RaySystem x T) (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') (ht : Touch P Q) :
    (∀ v ∈ symmDiff S S', ∃! w, w ∈ symmDiff S S' ∧ (orthGraph x).Adj v w) ∧
    (F = F' → ∀ u ∈ S \ S', ∀ y ∈ S' \ S, (orthGraph x).Adj u y → Silent (orthGraph x) T u y) ∧
    (F ≠ F' → ∃ u ∈ S \ S', ∃ y ∈ S' \ S, Transfer (orthGraph x) T F F' u y ∧
      ∀ u' ∈ S \ S', ∀ y' ∈ S' \ S, (orthGraph x).Adj u' y' → (u' = u ∧ y' = y) ∨ Silent (orthGraph x) T u' y') := by
  obtain ⟨p, hp, hq⟩ := ht
  exact touch_exchange hU h h' hp hq

/-- If `T` contains all orthogonal triples, the common normal of a transfer pair in no common base is not among the rays. -/
theorem no_normal (hall : ∀ t, (orthGraph x).IsNClique 3 t → t ∈ T) {u y : V} (h : Transfer (orthGraph x) T F F' u y)
    (h0 : common T {u, y} = 0) : ∀ z, ¬((orthGraph x).Adj z u ∧ (orthGraph x).Adj z y) := by
  rintro z ⟨a, b⟩
  have m := hall {z, u, y} (SimpleGraph.is3Clique_iff.2 ⟨z, u, y, a, b, h.adj, rfl⟩)
  unfold common at h0
  rw [Finset.card_eq_zero] at h0
  have : ({z, u, y} : Finset V) ∈ ({t ∈ T | {u, y} ⊆ t} : Finset _) := Finset.mem_filter.2 ⟨m, Finset.subset_insert _ _⟩
  rw [h0] at this
  exact absurd this (Finset.notMem_empty _)

/-- **At most two missed bases at one direction**, whatever the number of islands that meet there. -/
theorem at_most_two (hU : RaySystem x T) (p : E) : ∃ F₁ F₂ : Finset V, ∀ P S F, IsIsland x T P S F → p ∈ border P → F = F₁ ∨ F = F₂ := by
  by_contra hn
  push Not at hn
  obtain ⟨P₁, S₁, F₁, a1, b1, -⟩ := hn ∅ ∅
  obtain ⟨P₂, S₂, F₂, a2, b2, n12, -⟩ := hn F₁ F₁
  obtain ⟨P₃, S₃, F₃, a3, b3, n13, n23⟩ := hn F₁ F₂
  rcases two_bases hU a1 a2 a3 b1 b2 b3 with e | e | e
  exacts [n12 e.symm, n13 e.symm, n23 e.symm]

/-- **The tangent test**: see `incident_iff`. -/
theorem tangent_test (hU : RaySystem x T) (hS : SingleFailure (orthGraph x) T S F) {p : E} (hp : p ∈ closedCaps x S) :
    (∃ P, IsIsland x T P S F ∧ p ∈ border P) ↔
      ∃ h : E, ⟪h, p⟫_ℝ = 0 ∧ ∀ v ∈ S ∩ ties x T p, 0 < ⟪h, ray x v⟫_ℝ * ⟪p, ray x v⟫_ℝ := incident_iff hU hS hp

/-! ### Section 3 -/

/-- **Different islands touch in at most one direction** (`p` and `-p` count once), also if they miss the same base. -/
theorem one_direction (hU : RaySystem x T) (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') (hne : P ≠ Q) :
    ∀ p ∈ border P ∩ border Q, ∀ p' ∈ border P ∩ border Q, p' = p ∨ p' = -p := fun _ hp _ hp' => one_point hU h h' hne hp hp'

/-- **At most three transfer points** on an island. -/
theorem at_most_three (hU : RaySystem x T) (h : IsIsland x T P S F) :
    ∃ C : Finset E, C.card ≤ 3 ∧ ∀ p ∈ transferPoints x T P F, p ∈ C ∨ -p ∈ C := by
  obtain ⟨C, h1, -, h2⟩ := three_points hU h
  exact ⟨C, h1, h2⟩

/-- **The case of three transfer points**: see `ThreeCase`. -/
theorem exactly_three (hU : RaySystem x T) (h : IsIsland x T P S F)
    (h3 : ∀ C : Finset E, (∀ p ∈ transferPoints x T P F, p ∈ C ∨ -p ∈ C) → 3 ≤ C.card) : ∀ q ∈ P, ∃ u, ThreeCase x T S F q u :=
  fun _ hq => three_case hU h (all_axes hU h h3) hq

/-! ### Section 4 -/

/-- **The three-ray test**: a set of at least three rays (independent or not) has intersecting open caps iff every three of its members pass
`TripleTest`; so a single failure `D` with at least three members is the selection of an island iff they do. -/
theorem three_ray_test (hU : RaySystem x T) {D : Finset V} (h3 : 3 ≤ D.card) :
    ((openCaps x ↑D).Nonempty ↔ ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a ≠ b → b ≠ c → c ≠ a → TripleTest (ray x a) (ray x b) (ray x c)) ∧
    ∀ F, SingleFailure (orthGraph x) T ↑D F → ((∃ P, IsIsland x T P ↑D F) ↔
      ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a ≠ b → b ≠ c → c ≠ a → TripleTest (ray x a) (ray x b) (ray x c)) := by
  refine ⟨caps_meet_iff hU h3, fun F hD => ?_⟩
  rw [← caps_meet_iff hU h3]
  exact ⟨fun ⟨P, hP⟩ => by obtain ⟨-, e, k⟩ := hP.spec hU; exact e ▸ k, fun k => ⟨_, isIsland_of hU hD k⟩⟩

/-! ### Bases listed twice -/

/-- **Repetitions in the list.**  For a list `B` of bases (indexed, so repetitions count): if exactly one entry of the list is missed by `D`, then
exactly one base of the set of bases is missed, and it occurs once in the list.  So the islands of a list with repetitions are islands of the
set of its bases, namely those whose missed base is listed once, and all theorems of this file apply to them, with multiplicities counted in the set. -/
theorem repeated_bases {ι : Type} [Fintype ι] (B : ι → Finset V) (D : Set V) (h : ({i | ∀ v ∈ B i, v ∉ D} : Finset ι).card = 1) :
    ∃ i, failing (Finset.univ.image B) D = {B i} ∧ ∀ j, B j = B i → j = i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
  have key : ∀ j, (∀ v ∈ B j, v ∉ D) ↔ j = i := fun j => by
    have : j ∈ ({i | ∀ v ∈ B i, v ∉ D} : Finset ι) ↔ j ∈ ({i} : Finset ι) := by rw [hi]
    simpa using this
  refine ⟨i, ?_, fun j e => (key j).1 (e ▸ (key i).2 rfl)⟩
  ext t
  rw [mem_failing]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, rfl⟩, k⟩; rw [(key j).1 k]
  · rintro rfl; exact ⟨⟨i, rfl⟩, (key i).2 rfl⟩

end TouchingIslands
