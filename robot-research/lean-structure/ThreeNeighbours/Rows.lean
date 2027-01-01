import ThreeNeighbours.Small

/-!
# The matching rows of 087e (section 2, test 2; `path-frames/matching.hpp`)

READ THIS.  A partial configuration is a graph `h` on the rays with the right angles found so far: all pairs inside the bases and some extra pairs; `op` holds for the pairs that are still open.
For a matching `M` with at most eight unhit bases each test of the program is a necessary condition on the final graph, the graph of ALL right angles of an uncolourable family:
`enough` (reject if there are fewer open pairs than missing neighbours), `row_one`, `row_two` (one or two missing), `row_origin` (neighbours from fewer than two selected rays);
`matching_iff`: the test `popcount(hit) = 2 num` of the program; `covered_setting`: they apply to 29 covered rays at twelve bases and a matching of at least two edges, by 066j;
`covered_three`: (3) there.
`system_pair`: the corollary of 090 for `k(a) + k(b)`, in the words of the other libraries.
Links: `load_reach`, `extra_in`: `k` and extra pairs are those of the other libraries when the list is the list of all bases.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules
open TwoThreefold (bases mul load)
open CommonMate (Extra)
open SixResidual (times)

namespace ThreeNeighbours

/-! ### Links -/

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem load_reach (sq : SevenApart.NoSquare G) (v : V) : load G v = reach G (bases G) v := by
  rw [TwoThreefold.load_eq sq]
  unfold reach
  congr 1; ext t; simp only [Finset.mem_filter, TwoThreefold.mem_touched]; tauto

theorem extra_in {v w : V} : ExtraIn G (bases G) v w ↔ Extra G v w := Iff.rfl

theorem extras_eq (cover : ∀ v, ∃ t ∈ bases G, v ∈ t) (v : V) : extras G (bases G) v = CommonMate.extraDeg G v := by
  unfold extras CommonMate.extraDeg
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, raysOf, Finset.mem_biUnion, id, extra_in]
  exact ⟨fun h => h.2, fun h => ⟨cover w, h⟩⟩

theorem uncolourable {x : V → E} (h : IsKS x) : NineRequired.Uncolourable x (bases (orthGraph x)) := fun c hc =>
  TwoThreefold.unc h c fun v hv w hw a => hc v hv w hw a.1 a.2

theorem are_bases {x : V → E} : ∀ t ∈ bases (orthGraph x), Exchange.IsBase x t := fun _ ht => SimpleGraph.mem_cliqueFinset_iff.1 ht

end

/-- **The test of the program**: ordinary rays form a matching iff they hit twice as many bases as their number. -/
theorem matching_iff {V : Type} {F : Finset (Finset V)} {M : Finset V} (h2 : ∀ s ∈ M, times F s = 2) : Matching F M ↔ (hit F M).card = 2 * M.card := by
  refine ⟨fun m => m.hit_card, fun h => ⟨h2, fun t ht s hs s' hs' st s't => by_contra fun n => ?_⟩⟩
  have sub : hit F M ⊆ ((M.erase s').biUnion fun u => F.filter fun t => u ∈ t) ∪ (F.filter fun t => s' ∈ t).erase t := fun r hr => by
    obtain ⟨h3, u, hu, ur⟩ := Finset.mem_filter.1 hr
    by_cases e : r = t
    · subst e; exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨s, Finset.mem_erase.2 ⟨n, hs⟩, Finset.mem_filter.2 ⟨h3, st⟩⟩)
    · by_cases e' : u = s'
      · subst e'; exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨e, Finset.mem_filter.2 ⟨h3, ur⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, Finset.mem_erase.2 ⟨e', hu⟩, Finset.mem_filter.2 ⟨h3, ur⟩⟩)
  have a : ((M.erase s').biUnion fun u => F.filter fun t => u ∈ t).card ≤ (M.erase s').card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun u hu => (h2 u (Finset.mem_of_mem_erase hu)).le
  have b : ((F.filter fun t => s' ∈ t).erase t).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ht, s't⟩)]
    have : (F.filter fun t => s' ∈ t).card = 2 := h2 s' hs'
    omega
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem hs'] at a
  have := Finset.card_pos.2 ⟨s', hs'⟩
  omega

/-! ### The rows -/

section
variable {V : Type} [Fintype V] (F : Finset (Finset V)) (h : SimpleGraph V) (op : V → V → Prop) (M : Finset V)

/-- `marked`: the known neighbours of the matching on the unhit bases. -/
noncomputable def marked : Finset V := survivors h F M

/-- `origins`: the selected rays with a known neighbour there. -/
noncomputable def origins : Finset V := M.filter fun s => ∃ y ∈ raysOf (unhit F M), h.Adj s y

/-- `use`: the open pairs from the matching to an unmarked ray of the unhit bases that is not in two bases. -/
noncomputable def use : Finset (V × V) := (M ×ˢ raysOf (unhit F M)).filter fun p => p.2 ∉ marked F h M ∧ times F p.2 ≠ 2 ∧ op p.1 p.2

/-- `other`: the open pairs from the selected rays other than `z` to a ray of the unhit bases that is not in two bases. -/
noncomputable def other (z : V) : Finset (V × V) := (M ×ˢ raysOf (unhit F M)).filter fun p => p.1 ≠ z ∧ times F p.2 ≠ 2 ∧ op p.1 p.2

/-- **A partial configuration** of the graph `G`: `h` has only right angles of `G`, and all those inside bases; every other right angle of `G` is a pair that is still open. -/
structure Partial (G : SimpleGraph V) : Prop where
  sub : ∀ u v, h.Adj u v → G.Adj u v
  inside : ∀ t ∈ F, ∀ u ∈ t, ∀ v ∈ t, u ≠ v → h.Adj u v
  rest : ∀ u v, G.Adj u v → ¬h.Adj u v → op u v

end

section
variable {V : Type} [Fintype V] {x : V → E} {h : SimpleGraph V} {op : V → V → Prop} {M : Finset V}

local notation "𝔾" => orthGraph x
local notation "𝔽" => bases (orthGraph x)

/-- **The hypotheses of the test**: an uncolourable family without extra pairs of ordinary rays (066j), a matching with at most eight unhit bases, a partial configuration. -/
structure Setting (x : V → E) (h : SimpleGraph V) (op : V → V → Prop) (M : Finset V) : Prop where
  ks : IsKS x
  none : ∀ v u, mul (orthGraph x) v = 2 → mul (orthGraph x) u = 2 → ¬Extra (orthGraph x) v u
  matching : Matching (bases (orthGraph x)) M
  many : (bases (orthGraph x)).card ≤ 2 * M.card + 8
  config : Partial (bases (orthGraph x)) h op (orthGraph x)

variable (A : Setting x h op M)
include A

theorem Setting.indep : Cutting.NoRightAngle x (M : Set V) := fun a ha b hb e k =>
  matching_independent (G := 𝔾) A.matching (fun v w hvw k => A.none v w k.1 k.2 hvw) a ha b hb ⟨e, k⟩

theorem Setting.eight : (unhit 𝔽 M).card ≤ 8 := by
  have h2 := hit_add_unhit (F := 𝔽) (S := M)
  rw [A.matching.hit_card] at h2
  have := A.many; omega

/-- A right angle at a selected ray that is not yet in `h` is an open pair, and its other end is not in two bases. -/
theorem Setting.new {s y : V} (hs : s ∈ M) (a : (𝔾).Adj s y) (n : ¬h.Adj s y) : times 𝔽 y ≠ 2 ∧ op s y :=
  ⟨fun m => A.none s y (A.matching.two s hs) m ⟨a, fun ⟨t, ht, h1, h2⟩ => n (A.config.inside t ht s h1 y h2 a.ne)⟩, A.config.rest s y a n⟩

/-- Every unmarked member of `H` comes from a pair of `use`. -/
theorem Setting.from_use {y : V} (hy : y ∈ survivors 𝔾 𝔽 M) (n : y ∉ marked 𝔽 h M) : ∃ s, (s, y) ∈ use 𝔽 h op M ∧ (𝔾).Adj s y := by
  obtain ⟨h1, s, hs, a⟩ := Finset.mem_filter.1 hy
  have n' : ¬h.Adj s y := fun k => n (Finset.mem_filter.2 ⟨h1, s, hs, k⟩)
  exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, h1⟩, n, A.new hs a n'⟩, a⟩

/-- **Enough candidates**: at least `3 - |marked|` pairs of `use` are right angles at the end; so the program may reject if `use` is smaller. -/
theorem Setting.enough : 3 ≤ (marked 𝔽 h M).card + ((use 𝔽 h op M).filter fun p => (𝔾).Adj p.1 p.2).card := by
  have h3 := three_le ⟨A.ks.ne_zero, A.ks.not_parallel⟩ are_bases (uncolourable A.ks) A.indep A.eight
  have h4 : survivors 𝔾 𝔽 M ⊆ marked 𝔽 h M ∪ ((use 𝔽 h op M).filter fun p => (𝔾).Adj p.1 p.2).image Prod.snd := fun y hy => by
    by_cases n : y ∈ marked 𝔽 h M
    · exact Finset.mem_union_left _ n
    · obtain ⟨s, h1, h2⟩ := A.from_use hy n
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, y), Finset.mem_filter.2 ⟨h1, h2⟩, rfl⟩)
  have h5 := (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
  have h6 := Finset.card_image_le (s := (use 𝔽 h op M).filter fun p => (𝔾).Adj p.1 p.2) (f := Prod.snd)
  omega

theorem Setting.shortage : 3 ≤ (marked 𝔽 h M).card + (use 𝔽 h op M).card := A.enough.trans (Nat.add_le_add_left (Finset.card_filter_le _ _) _)

/-- **One neighbour is missing**: some pair of `use` is a right angle. -/
theorem Setting.row_one (h1 : (marked 𝔽 h M).card ≤ 2) : ∃ p ∈ use 𝔽 h op M, (𝔾).Adj p.1 p.2 := by
  have := A.enough
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < ((use 𝔽 h op M).filter fun p => (𝔾).Adj p.1 p.2).card by omega)
  exact ⟨p, Finset.mem_filter.1 hp⟩

/-- **Two are missing**: so it is after the removal of any one candidate. -/
theorem Setting.row_two (h1 : (marked 𝔽 h M).card ≤ 1) (q : V × V) : ∃ p ∈ (use 𝔽 h op M).erase q, (𝔾).Adj p.1 p.2 := by
  have := A.enough
  obtain ⟨p, hp, n⟩ := Finset.exists_mem_ne (show 1 < ((use 𝔽 h op M).filter fun p => (𝔾).Adj p.1 p.2).card by omega) q
  exact ⟨p, Finset.mem_erase.2 ⟨n, (Finset.mem_filter.1 hp).1⟩, (Finset.mem_filter.1 hp).2⟩

/-- **The known neighbours have at most the origin `z`** (`z` the only origin, or any selected ray if there is none): another selected ray has a further right angle to the unhit bases. -/
theorem Setting.row_origin {z : V} (hz : origins 𝔽 h M ⊆ {z}) : ∃ p ∈ other 𝔽 op M z, (𝔾).Adj p.1 p.2 ∧ ¬h.Adj p.1 p.2 := by
  obtain ⟨y, hy, s, hs, n, a, -⟩ := two_origins ⟨A.ks.ne_zero, A.ks.not_parallel⟩ are_bases (uncolourable A.ks) A.indep A.eight z
  have h1 := (Finset.mem_filter.1 hy).1
  have k : ¬h.Adj s y := fun k => n (Finset.mem_singleton.1 (hz (Finset.mem_filter.2 ⟨hs, y, h1, k⟩)))
  exact ⟨(s, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, h1⟩, n, A.new hs a k⟩, a, k⟩

end

/-- **The setting of 087e**: 29 covered rays, twelve bases, no colouring, 066j, and a matching of at least two edges. -/
theorem covered_setting (N : NoOrdinaryExtra) {V : Type} [Fintype V] {x : V → E} (S : OrdinaryMatching.Covered x) {M : Finset V} (m : Matching (bases (orthGraph x)) M) (h2 : 2 ≤ M.card)
    {h : SimpleGraph V} {op : V → V → Prop} (P : Partial (bases (orthGraph x)) h op (orthGraph x)) : Setting x h op M :=
  ⟨S.ks, fun v u => N x S v u, m, by rw [S.twelve]; omega, P⟩

/-- **(3) for 29 covered rays at twelve bases**, for every matching of at least two edges; `k` and `m` are those of the other libraries. -/
theorem covered_three (A : OrdinaryMatching.Earlier) (N : NoOrdinaryExtra) {V : Type} [Fintype V] {x : V → E} (S : OrdinaryMatching.Covered x) {M : Finset V} (m : Matching (bases (orthGraph x)) M)
    (h2 : 2 ≤ M.card) : 3 + 2 * (inside (bases (orthGraph x)) M).card ≤ ∑ s ∈ M, load (orthGraph x) s ∧
      3 ≤ (crossing (bases (orthGraph x)) M).card + ∑ s ∈ M, CommonMate.extraDeg (orthGraph x) s := by
  have hx : Cutting.IsRays x := ⟨S.ks.ne_zero, S.ks.not_parallel⟩
  have hS := matching_free N S m
  have h8 : (bases (orthGraph x)).card ≤ 2 * M.card + 8 := by rw [S.twelve]; omega
  have a := matching_k hx are_bases (uncolourable S.ks) hS m h8
  have b := (matching_m hx are_bases (uncolourable S.ks) hS m (fun v => (OrdinaryMatching.mul_two (OrdinaryMatching.flat12 A S) v).2) h8).2
  rw [Finset.sum_congr rfl fun s _ => load_reach (SevenApart.noSquare hx) s, Finset.sum_congr rfl fun s _ => (extras_eq S.cover s).symm]
  exact ⟨a, b⟩

/-- **`k(a) + k(b) ≥ 5`** for rays in two bases on opposite sides of a common mate, in any system without a colouring with at most twelve bases (not only on 29 rays). -/
theorem system_pair {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (h12 : (bases (orthGraph x)).card ≤ 12) {s t : Finset V} {a b z : V} (O : Opposite (bases (orthGraph x)) s t a b z)
    (ha : mul (orthGraph x) a = 2) (hb : mul (orthGraph x) b = 2) : 5 ≤ load (orthGraph x) a + load (orthGraph x) b := by
  have hx : Cutting.IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  rw [load_reach (SevenApart.noSquare hx), load_reach (SevenApart.noSquare hx)]
  exact pair_five hx are_bases (uncolourable h) h12 O ha hb

end ThreeNeighbours
