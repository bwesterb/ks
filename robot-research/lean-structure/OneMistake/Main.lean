import OneMistake.Caps

/-!
# One mistake and islands: the main theorems

Text: `notebook/33`, section 3.  All definitions are in `Statement.lean`.
-/

open scoped InnerProductSpace symmDiff Topology Pointwise
open Classical TriangleRules Exchange

namespace OneMistake

/-! ### 1. The mistake can be moved -/

section Graph
variable {V : Type*} {G : SimpleGraph V} {T : Finset (Finset V)} {I J : Set V} {A B : Finset V}

/-- **Moving the mistake.**  `G` has no colouring for the bases `T`, and bases are cliques.  `I` fails
only at `A`, `J` only at `B`, and `A ≠ B`.  Then a chain of joined vertices, alternately 1 in `J`
only and 1 in `I` only, leads from `A` to `B`.  Exchange `I` for `J` on **everything joined** to the
start of the chain (which contains the chain): the result fails only at `B`. -/
theorem move_mistake (h : GraphUncolourable G T) (hT : Cliques G T) (hI : OneMistakeAt G T I A)
    (hJ : OneMistakeAt G T J B) (hAB : A ≠ B) :
    ∃ (k : ℕ) (a b : ℕ → V), IsChain G I J A B k a b ∧
      OneMistakeAt G T (I ∆ joinedTo G I J (a 0)) B ∧
      ∀ i ≤ k, a i ∈ joinedTo G I J (a 0) ∧ b i ∈ joinedTo G I J (a 0) := move h hT hI hJ hAB

/-- With one mistake every other base has exactly one 1. -/
theorem exactly_one (hT : Cliques G T) (hI : OneMistakeAt G T I A) {t : Finset V} (ht : t ∈ T)
    (hne : t ≠ A) : ∃! v, v ∈ t ∧ v ∈ I := by
  obtain ⟨v, hv, hvI⟩ := hI.other ht hne
  refine ⟨v, ⟨hv, hvI⟩, fun w ⟨hw, hwI⟩ => ?_⟩
  by_contra hwv
  exact hI.indep w hwI v hvI (hT t ht w hw v hv hwv)

/-- **Which base can be the single mistake?**  Exactly those that are needed. -/
theorem mistake_at_iff_needed (h : GraphUncolourable G T) :
    (∃ I, OneMistakeAt G T I B) ↔ NeededBase G T B := needed_iff h

/-- **Existence.**  Leave out superfluous bases: some of the bases have no colouring either, and
each of them can be the single mistake. -/
theorem exists_minimal_family (h : GraphUncolourable G T) :
    ∃ T' ⊆ T, GraphUncolourable G T' ∧ ∀ B ∈ T', ∃ I, OneMistakeAt G T' I B := minimal_family h

end Graph

section Critical
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- In a vertex-critical graph a base with a vertex in no other base can be the single
mistake. -/
theorem critical_mistake (h : Critical G) {q : V} {B : Finset V}
    (hq : through (G.cliqueFinset 3) q = {B}) : ∃ I, OneMistakeAt G (G.cliqueFinset 3) I B := by
  obtain ⟨c, -, hc, ht⟩ := h.needed q
  refine ⟨c, (oneMistake_iff h.uncol hc).2 fun t htT hne => ht t htT fun hqt => hne ?_⟩
  have := mem_through.2 ⟨htT, hqt⟩
  rwa [hq, Finset.mem_singleton] at this

/-- A vertex-critical graph with `n` vertices and fewer than `2n/3` triangles has an assignment
with a single mistake.  (False without the count: `Examples.critical_two_mistakes`.) -/
theorem critical_has_mistake (h : Critical G)
    (hn : 3 * (G.cliqueFinset 3).card < 2 * Fintype.card V) :
    ∃ I B, OneMistakeAt G (G.cliqueFinset 3) I B := by
  by_contra hno
  have h2 : ∀ q, 2 ≤ (through (G.cliqueFinset 3) q).card := by
    intro q
    by_contra hlt
    obtain ⟨a, b, qa, qb, ab⟩ := h.in_triangle q
    have hm : ({q, a, b} : Finset V) ∈ through (G.cliqueFinset 3) q :=
      mem_through.2 ⟨tri_of_adj qa qb ab, by simp⟩
    have h1 : (through (G.cliqueFinset 3) q).card = 1 := by
      have := Finset.card_pos.2 ⟨_, hm⟩
      omega
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 h1
    obtain ⟨I, hI⟩ := critical_mistake h hB
    exact hno ⟨I, B, hI⟩
  have hc : ∑ q, (through (G.cliqueFinset 3) q).card = 3 * (G.cliqueFinset 3).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (Finset.univ : Finset V))
      (t := G.cliqueFinset 3) (fun q t => q ∈ t)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    unfold through
    rw [this, Finset.sum_congr rfl (g := fun _ => 3), Finset.sum_const, smul_eq_mul, mul_comm]
    intro t ht
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq
  have : ∑ _q : V, 2 ≤ ∑ q, (through (G.cliqueFinset 3) q).card := Finset.sum_le_sum fun q _ => h2 q
  rw [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  omega

end Critical

/-! ### 2. Islands -/

section Space
variable {V : Type} [Fintype V] {x : V → E}

theorem ks_uncol (h : IsKS x) : GraphUncolourable (orthGraph x) (bases x) :=
  Exchange.noColouring_iff_graphUncolourable.1 (Exchange.ks_noColouring h)

theorem mem_bases {t : Finset V} : t ∈ bases x ↔ (orthGraph x).IsNClique 3 t :=
  SimpleGraph.mem_cliqueFinset_iff

theorem bases_cliques (x : V → E) : Cliques (orthGraph x) (bases x) := fun _ ht _ hv _ hw hne =>
  (SimpleGraph.mem_cliqueFinset_iff.1 ht).isClique hv hw hne

omit [Fintype V] in
theorem cap_eq (x : V → E) (p : E) : cap x p = capSet (1 / 2) x p := by
  ext v; exact near_iff_cap

omit [Fintype V] in
theorem orthogonal (x : V → E) : Orthogonal (orthGraph x) x := fun _ _ h => h.2

omit [Fintype V] in
theorem cap_indep (x : V → E) (p : E) : Indep (orthGraph x) (cap x p) := by
  rw [cap_eq]; exact capSet_indep le_rfl (orthogonal x) p

omit [Fintype V] in
theorem ks_noRing (h : IsKS x) : NoRing (orthGraph x) := fun _ _ _ _ ac bd h1 h2 h3 h4 =>
  BowTies.no_ring_of_four h.isRays ac bd h1.2 h2.2 h3.2 h4.2

/-- A Kochen-Specker system with one mistake, moved: `move_mistake` for all orthogonal triples. -/
theorem ks_move_mistake (h : IsKS x) {I J : Set V} {A B : Finset V}
    (hI : OneMistakeAt (orthGraph x) (bases x) I A) (hJ : OneMistakeAt (orthGraph x) (bases x) J B)
    (hAB : A ≠ B) :
    ∃ (k : ℕ) (a b : ℕ → V), IsChain (orthGraph x) I J A B k a b ∧
      OneMistakeAt (orthGraph x) (bases x) (I ∆ joinedTo (orthGraph x) I J (a 0)) B := by
  obtain ⟨k, a, b, h1, h2, -⟩ := move (ks_uncol h) (bases_cliques x) hI hJ hAB
  exact ⟨k, a, b, h1, h2⟩

/-- A system with fewest rays, `n` rays and fewer than `2n/3` bases, has an assignment with a
single mistake (29 or 30 rays with 11 bases, for example). -/
theorem smallest_has_mistake (h : IsSmallestKS x) (hn : 3 * (bases x).card < 2 * Fintype.card V) :
    ∃ I B, OneMistakeAt (orthGraph x) (bases x) I B := critical_has_mistake h.critical hn

/-- **Outside a circle.**  If `p` is 45 degrees or more from `v` and from every ray at a right angle to
`v`, at least one base more fails at `p` than there are bases through `v`. -/
theorem outside_circle (h : IsKS x) {v : V} {p : E} (hv : ¬Near p (x v))
    (hn : ∀ u, u ≠ v → ⟪x v, x u⟫_ℝ = 0 → ¬Near p (x u)) :
    (through (bases x) v).card + 1 ≤ (failing (bases x) (cap x p)).card :=
  free_ray_count (ks_uncol h) (bases_cliques x) (cap_indep x p)
    ⟨hv, fun u hu e => hn u e.1.symm e.2 hu⟩

/-- **Just outside the circle of `v`** at least one base more fails than there are bases through `v`:
true near every direction `p₀` of the circle that is not also on the circle of a ray at a right
angle to `v` (there the two circles touch; see `Examples.ck_touching_point`). -/
theorem just_outside (h : IsKS x) {v : V} {p₀ : E} (hv : OnCircle p₀ (x v))
    (hn : ∀ u, u ≠ v → ⟪x v, x u⟫_ℝ = 0 → ¬OnCircle p₀ (x u)) :
    ∀ᶠ p in 𝓝 p₀, ¬Near p (x v) →
      (through (bases x) v).card + 1 ≤ (failing (bases x) (cap x p)).card := by
  have key : ∀ᶠ p in 𝓝 p₀, ∀ u, u ≠ v → ⟪x v, x u⟫_ℝ = 0 → ¬Near p (x u) := by
    rw [Filter.eventually_all]
    intro u
    by_cases hu : u ≠ v ∧ ⟪x v, x u⟫_ℝ = 0
    · have hb := bessel_two (p := p₀) hu.2
      have hne := hn u hu.1 hu.2
      unfold OnCircle at hv hne
      have hV : 0 < ‖x v‖ ^ 2 := by have := h.ne_zero v; positivity
      have hlt : 2 * ⟪p₀, x u⟫_ℝ ^ 2 < ‖p₀‖ ^ 2 * ‖x u‖ ^ 2 := by
        refine lt_of_le_of_ne ?_ hne
        refine le_of_mul_le_mul_right ?_ hV
        nlinarith
      have ho : IsOpen {p : E | 2 * ⟪p, x u⟫_ℝ ^ 2 < ‖p‖ ^ 2 * ‖x u‖ ^ 2} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [ho.mem_nhds hlt] with p hpu _ _ hN
      exact absurd hN (not_lt.2 (le_of_lt hpu))
    · exact Filter.Eventually.of_forall fun p h1 h2 => absurd ⟨h1, h2⟩ hu
  filter_upwards [key] with p hp hN
  exact outside_circle h hN hp

/-- At least one base fails for every direction. -/
theorem ks_one_fails (h : IsKS x) (p : E) :
    1 ≤ (failing (bases x) (capSet (1 / 2) x p)).card :=
  Finset.card_pos.2 (failing_nonempty (ks_uncol h) (by rw [← cap_eq]; exact cap_indep x p))

theorem island_cell (h : IsKS x) {p : E} (hp : p ∈ single x) :
    island x p = Cell (1 / 2) (bases x) x p := by
  have hs : single x = {q | (failing (bases x) (capSet (1 / 2) x q)).card = 1} := by
    ext q; unfold single; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, cap_eq]
  unfold island
  rw [hs] at hp ⊢
  exact component_eq_cell le_rfl (orthogonal x) (bases_cliques x) (ks_one_fails h) hp

/-- **An island is an intersection of caps**: the open 45-degree caps of the rays that lie in a base
and are 1 at `p`, each cap on the side of `p`.  (It lies in the gap of the failing base by itself, see
`island_same`.) -/
theorem island_caps (h : IsKS x) {p : E} (hp : p ∈ single x) (q : E) :
    q ∈ island x p ↔
      ∀ v, InBase x v → Near p (x v) → Near q (x v) ∧ 0 < ⟪p, x v⟫_ℝ * ⟪q, x v⟫_ℝ := by
  rw [island_cell h hp]
  simp only [Cell, Set.mem_ofPred_eq, near_iff_cap, InBase]

/-- Without "on the side of `p`": the island and its mirror image. -/
theorem island_mirror (h : IsKS x) {p : E} (hp : p ∈ single x) :
    {q | ∀ v, InBase x v → Near p (x v) → Near q (x v)} = island x p ∪ -island x p := by
  rw [island_cell h hp, ← cell_union_neg le_rfl p]
  simp only [near_iff_cap, InBase]

/-- **Islands are convex** (convex open cones; on the sphere: convex open regions). -/
theorem island_convex (h : IsKS x) {p : E} (hp : p ∈ single x) :
    Convex ℝ (island x p) ∧ IsOpen (island x p) ∧ ∀ q ∈ island x p, ∀ r : ℝ, 0 < r → r • q ∈ island x p := by
  rw [island_cell h hp]
  exact ⟨cell_convex (by norm_num) p, cell_open p, fun q hq r hr => cell_cone hq hr⟩

/-- On an island one base fails, always the same, and the rays in bases keep their values. -/
theorem island_same (h : IsKS x) {p q : E} (hp : p ∈ single x) (hq : q ∈ island x p) :
    failing (bases x) (cap x q) = failing (bases x) (cap x p) ∧
      ∀ v, InBase x v → (Near q (x v) ↔ Near p (x v)) := by
  have hq' := (island_caps h hp q).1 hq
  have hp' : (failing (bases x) (capSet (1 / 2) x p)).card = 1 := by rw [← cap_eq]; exact hp
  obtain ⟨h1, h2⟩ := same_caps le_rfl (orthogonal x) (bases_cliques x)
    (by rw [hp']; exact ks_one_fails h q) fun v hv hc => near_iff_cap.1 (hq' v hv (near_iff_cap.2 hc)).1
  rw [cap_eq, cap_eq]
  exact ⟨h1, fun v hv => by rw [near_iff_cap, near_iff_cap]; exact h2 v hv⟩

/-- **Two islands touch only where two circles meet.**  A direction on the border of two different
islands lies on the circle of a ray that is 1 on the first and 0 on the second, and on the circle of
a ray that is 0 on the first and 1 on the second. -/
theorem islands_touch (h : IsKS x) {p q r : E} (hp : p ∈ single x) (hq : q ∈ single x)
    (hne : island x p ≠ island x q) (hrp : r ∈ closure (island x p)) (hrq : r ∈ closure (island x q))
    (hr : r ≠ 0) :
    ∃ u w, (Near p (x u) ∧ ¬Near q (x u)) ∧ (Near q (x w) ∧ ¬Near p (x w)) ∧
      OnCircle r (x u) ∧ OnCircle r (x w) := by
  rw [island_cell h hp] at hne hrp
  rw [island_cell h hq] at hne hrq
  obtain ⟨u, w, -, -, a, b, c, d⟩ := touch le_rfl (orthogonal x) (bases_cliques x) (ks_one_fails h)
    (by rw [← cap_eq]; exact hp) (by rw [← cap_eq]; exact hq) hne hrp hrq hr
  simp only [near_iff_cap, OnCircle]
  exact ⟨u, w, a, b, by linarith, by linarith⟩

/-- **Two islands never share a stretch of coast**: their borders have only finitely many
directions in common. -/
theorem islands_share_no_arc (h : IsKS x) {p q : E} (hp : p ∈ single x) (hq : q ∈ single x)
    (hne : island x p ≠ island x q) :
    (closure (island x p) ∩ closure (island x q) ∩ Metric.sphere 0 1).Finite := by
  have hf : (⋃ u : V, ⋃ w : V, ⋃ _ : u ≠ w,
      {r : E | ‖r‖ = 1 ∧ OnCircle r (x u) ∧ OnCircle r (x w)}).Finite :=
    Set.finite_iUnion fun u => Set.finite_iUnion fun w => Set.finite_iUnion fun huw =>
      two_circles_finite (h.ne_zero u) (h.not_parallel u w huw)
  refine hf.subset ?_
  rintro r ⟨⟨h1, h2⟩, h3⟩
  have hr : ‖r‖ = 1 := by simpa using h3
  obtain ⟨u, w, a, b, c, d⟩ := islands_touch h hp hq hne h1 h2 (by rintro rfl; simp at hr)
  simp only [Set.mem_iUnion]
  exact ⟨u, w, by rintro rfl; exact b.2 a.1, hr, c, d⟩

end Space

end OneMistake
