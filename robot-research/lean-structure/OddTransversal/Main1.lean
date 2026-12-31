import OddTransversal.Caps
import SixPaths.Main

/-!
# Section 1 of 070a: main theorems

Nothing is assumed beyond the text.  The proofs use less: any graph, finite or not, any list of cliques with at least three members, and of criticality only one colouring after deleting
one vertex that is not reached.  Uniqueness of the common perpendicular is not needed.
-/

open scoped InnerProductSpace
open TriangleRules SevenPairs PathsGenerate

namespace OddTransversal

/-! ### Any graph -/

section Graph
variable {V : Type}

/-- **Section 1 for graphs.**  `T` a critical list of cliques with at least three members.  A set that meets every odd cycle of the graph generates every vertex. -/
theorem graph_generates {G : SimpleGraph V} {T : Set (Finset V)} {S : Set V} (hT : CriticalList G T) (h : MeetsOddCycles G S) : Generates G S :=
  generates_of_bipartite hT (meets_iff.1 h)

/-- **The weakening for graphs.** -/
theorem graph_generates' {G : SimpleGraph V} {T : Set (Finset V)} {S A : Set V} (hT : CriticalList G T) (h : Helped G T S A) : Generates G S := generates_of_helped hT h

/-- "Equivalently, the graph on the rest is bipartite." -/
theorem odd_cycles_iff {G : SimpleGraph V} {S : Set V} : MeetsOddCycles G S ↔ (G.induce Sᶜ).Colorable 2 := meets_iff

end Graph

/-! ### Rays -/

variable {V : Type} [Fintype V] {x : V → E} {S A B : Set V}

omit [Fintype V] in
/-- Each step of the process is the common perpendicular: two rays at a right angle to the same two different rays are equal. -/
theorem step_unique (hx : IsKS x) {a b v w : V} (ab : a ≠ b) (va : (orthGraph x).Adj v a) (vb : (orthGraph x).Adj v b) (wa : (orthGraph x).Adj w a) (wb : (orthGraph x).Adj w b) : v = w := by
  by_contra n
  exact OneFailure.square_of_ks hx a v b w ab n va.symm vb wb.symm wa

/-- **Generation.**  In a finite ray-critical system any set of rays that meets every odd cycle generates all rays by common perpendiculars. -/
theorem generation (hx : OneCut.RayCritical x) (h : MeetsOddCycles (orthGraph x) S) : reached x S = Set.univ :=
  reached_univ.2 (graph_generates (criticalList hx) h)

/-- **The weakening.**  `S` meets each base, `A` is independent and disjoint from `S`, every base missed by `A` has two rays in `S`. -/
theorem generation_helped (hx : OneCut.RayCritical x) (h : Helped (orthGraph x) {t | (orthGraph x).IsNClique 3 t} S A) : reached x S = Set.univ :=
  reached_univ.2 (generates_of_helped (criticalList hx) h)

/-- **What is left after removing two independent sets generates** (they need not be disjoint). -/
theorem generation_two (hx : OneCut.RayCritical x) (hA : ∀ v ∈ A, ∀ w ∈ A, ¬(orthGraph x).Adj v w) (hB : ∀ v ∈ B, ∀ w ∈ B, ¬(orthGraph x).Adj v w) : reached x (A ∪ B)ᶜ = Set.univ :=
  reached_univ.2 (generates_of_bipartite (criticalList hx) (bipartite_of_two hA hB))

/-- **Any two colours of any proper four-colouring generate.** -/
theorem generation_colours (hx : OneCut.RayCritical x) (l : (orthGraph x).Coloring (Fin 4)) {i j : Fin 4} (ij : i ≠ j) : reached x {v | l v = i ∨ l v = j} = Set.univ := by
  obtain ⟨m, n, h⟩ : ∃ m n : Fin 4, ∀ k, (k = i ∨ k = j) ↔ ¬(k = m ∨ k = n) := by revert i j; decide
  have e : {v | l v = i ∨ l v = j} = ({v | l v = m} ∪ {v | l v = n})ᶜ := by ext v; exact h (l v)
  rw [e]
  exact generation_two hx (fun v hv w hw k => l.valid k (hv.trans hw.symm)) fun v hv w hw k => l.valid k (hv.trans hw.symm)

omit [Fintype V] in
/-- Proper four-colourings always exist (from the library `SixPaths`). -/
theorem four_colouring (hx : IsKS x) : Nonempty ((orthGraph x).Coloring (Fin 4)) := SixPaths.four_labels ⟨hx.ne_zero, hx.not_parallel⟩

/-- **Two caps.**  There are perpendicular unit vectors `p`, `q` such that the rays in neither open cap of 45 degrees about them are at most `⌊(√2 - 1)|X|⌋`; for any `p`, `q` such rays
generate. -/
theorem two_caps (hx : OneCut.RayCritical x) :
    (∀ p q : E, reached x {v | ¬InCap p (x v) ∧ ¬InCap q (x v)} = Set.univ) ∧
    ∃ p q : E, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p, q⟫_ℝ = 0 ∧ {v | ¬InCap p (x v) ∧ ¬InCap q (x v)}.ncard ≤ ⌊(√2 - 1) * Fintype.card V⌋₊ :=
  ⟨fun p q => reached_univ.2 (generates_of_bipartite (criticalList hx) (bipartite_of_caps x p q)), exists_two_caps x hx.ks.ne_zero⟩

/-- **At most 12 starting rays through 31.** -/
theorem twelve (hx : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) : ∃ S : Set V, S.ncard ≤ 12 ∧ reached x S = Set.univ := by
  obtain ⟨a, p, q, -, -, -, h⟩ := two_caps hx
  refine ⟨_, h.trans ?_, a p q⟩
  have s : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have n' : (Fintype.card V : ℝ) ≤ 31 := by exact_mod_cast n
  have s1 : 0 ≤ √2 - 1 := sub_nonneg.2 (Real.one_le_sqrt.2 (by norm_num))
  exact Nat.lt_succ_iff.1 ((Nat.floor_lt (by positivity)).2 (by push_cast; nlinarith))

end OddTransversal
