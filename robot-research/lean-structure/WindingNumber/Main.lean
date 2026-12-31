import WindingNumber.Rays
import QuadrantSwitches.Main

/-!
# Counting extra visits as well as turns: main theorems (math-model 051n)

Section 1: `gallai`, `gallai_flow`, `gallai_order`, `dual_below`, `gallai_exact`.  Section 2: `any_order`, `generic_pole` (= `pole_cover`), `ks_pole`.  The exact dual: `pole_witness`,
`order_witness`, `zero_from_slots`.  Section 3: `forced_ray`.  Section 4: `forced_ray_five`, `moves_iff_count`, `lonely_ray`, `six_outside`.  Comparison with 051m: `old_from_new`, `old_bound`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches
set_option linter.unusedSectionVars false

namespace WindingNumber

section graph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {r : V → ℕ} {α : V → ℝ} {K : Type} [LinearOrder K] {o : V → K}
  {T : Finset (Finset V)} {m : Finset V → ℕ}

/-- **Section 1 (Gallai).**  The vertices of `G` have angles `α` (in full turns), different on adjacent vertices; every vertex of positive weight `r` has a neighbour.
Then the vertices are covered to their weights by simple directed rings whose total winding is the weight of an independent set. -/
theorem gallai (hα : ∀ u w, G.Adj u w → turnFrac α u w ≠ 0) (hr : ∀ u, r u ≠ 0 → ∃ w, G.Adj u w) :
    ∃ L : List (List V), RingCover G r L ∧ ∃ S : Finset V, G.IsIndepSet S ∧ (L.map (winding α)).sum = ∑ u ∈ S, (r u : ℝ) := by
  obtain ⟨L, h, s, h1, -, h2, h3⟩ := gallai_dual (r := r) (fun u w _ => crossing_nonneg (fun a => Int.fract (α a)) u w) (fract_cost hα) hr
  refine ⟨L, h1, Finset.univ.filter fun u => 0 < s u, by simpa using h2, ?_⟩
  change total (turnFrac α) L = _
  rw [total_winding, h3]; push_cast; rfl

/-- The same with an integral circulation in place of the rings: the winding is the flow across the cut. -/
theorem gallai_flow (hα : ∀ u w, G.Adj u w → turnFrac α u w ≠ 0) (hr : ∀ u, r u ≠ 0 → ∃ w, G.Adj u w) :
    ∃ f : V → V → ℕ, IsFlow G r f ∧ ∃ S : Finset V, G.IsIndepSet S ∧ ∑ u, ∑ w, (f u w : ℝ) * turnFrac α u w = ∑ u ∈ S, (r u : ℝ) := by
  obtain ⟨L, h1, S, h2, h3⟩ := gallai hα hr
  exact ⟨_, flow_of_cover h1, S, h2, by rw [← total_steps, ← h3]; rfl⟩

/-- For a cyclic order, given by a linear order after a cut (`along_cut`: the place of the cut does not matter): the crossings of the cut. -/
theorem gallai_order (ho : ∀ u w, G.Adj u w → o u ≠ o w) (hr : ∀ u, r u ≠ 0 → ∃ w, G.Adj u w) :
    ∃ L : List (List V), RingCover G r L ∧ ∃ S : Finset V, G.IsIndepSet S ∧ total (crossing o) L = ∑ u ∈ S, (r u : ℤ) := by
  obtain ⟨L, h, s, h1, -, h2, h3⟩ := gallai_dual (r := r) (fun u w _ => crossing_nonneg o u w) (fun u w a => (crossing_two (ho u w a)).le) hr
  exact ⟨L, h1, Finset.univ.filter fun u => 0 < s u, by simpa using h2, by rw [h3]; push_cast; rfl⟩

/-- **The converse**: any integers `h`, `s` with `s ≥ 0` and `h b + s b ≤ h a + q(ab)` bound the winding of every cover from below. -/
theorem dual_below {h s : V → ℤ} (hp : IsPotential G (crossing fun u => Int.fract (α u)) h s) {L : List (List V)} (hL : RingCover G r L) :
    ∑ u, (r u : ℝ) * s u ≤ (L.map (winding α)).sum := by
  change _ ≤ total (turnFrac α) L
  rw [total_winding]; exact_mod_cast weak_rings hp hL

/-- **The least winding is the largest dual value.** -/
theorem gallai_exact (hr : ∀ u, r u ≠ 0 → ∃ w, G.Adj u w) :
    ∃ M : ℤ, IsLeast {z : ℝ | ∃ L, RingCover G r L ∧ (L.map (winding α)).sum = z} M ∧
      IsGreatest {z : ℤ | ∃ h s, IsPotential G (crossing fun u => Int.fract (α u)) h s ∧ ∑ u, (r u : ℤ) * s u = z} M := by
  obtain ⟨M, ⟨⟨L, h1, h2⟩, h3⟩, h4⟩ := least_eq_greatest (r := r) (fun u w _ => crossing_nonneg (fun a => Int.fract (α a)) u w) hr
  refine ⟨M, ⟨⟨L, h1, ?_⟩, ?_⟩, h4⟩
  · exact (total_winding α L).trans (by rw [h2])
  · rintro z ⟨L', k, rfl⟩
    have := h3 ⟨L', k, rfl⟩
    change _ ≤ total (turnFrac α) L'
    rw [total_winding]; exact_mod_cast this

/-- **Section 2, any cyclic order.**  `T` is a list of cliques of `G` with at least two members each (any sizes), `m` their multiplicities; the members of positive multiplicity have no
colouring.  Then there is a cover of the multiplicities of the vertices that crosses the cut at most `W - 1` times, `W = ∑ m t`. -/
theorem any_order (ho : ∀ u w, G.Adj u w → o u ≠ o w) (hT : ∀ t ∈ T, G.IsClique t ∧ 2 ≤ t.card) (unc : GraphUncolourable G {t ∈ T | m t ≠ 0}) :
    ∃ L : List (List V), RingCover G (weighted T m) L ∧ total (crossing o) L ≤ ((∑ t ∈ T, m t : ℕ) : ℤ) - 1 := by
  obtain ⟨L, h, s, h1, -, -, h2⟩ := list_bound (T := T) (m := m) hT (fun u w _ => crossing_nonneg o u w) (fun u w a => (crossing_two (ho u w a)).le)
  exact ⟨L, h1, h2 unc⟩

/-- **The exact dual, any cyclic order**: if every cover crosses the cut more than `W - 1` times, some integers `h`, `s` with the inequalities of section 1 give a colouring `{s > 0}`. -/
theorem order_witness (ho : ∀ u w, G.Adj u w → o u ≠ o w) (hT : ∀ t ∈ T, G.IsClique t ∧ 2 ≤ t.card)
    (big : ∀ L : List (List V), RingCover G (weighted T m) L → ((∑ t ∈ T, m t : ℕ) : ℤ) - 1 < total (crossing o) L) :
    ∃ h s : V → ℤ, IsPotential G (crossing o) h s ∧ G.IsIndepSet {u | 0 < s u} ∧ ∀ t ∈ T, m t ≠ 0 → ∃ u ∈ t, 0 < s u := by
  have h2 := fun u w (a : G.Adj u w) => (crossing_two (ho u w a)).le
  obtain ⟨L, h, s, h1, hp, h3, -⟩ := list_bound (T := T) (m := m) hT (fun u w _ => crossing_nonneg o u w) h2
  exact ⟨h, s, hp, dual_colours hT h2 hp (by rw [← h3]; exact big L h1)⟩

theorem weighted_one (T : Finset (Finset V)) (u : V) : weighted T (fun _ => 1) u = times T u := by
  unfold weighted times; rw [Finset.card_eq_sum_ones]

end graph

variable {V : Type} [Fintype V] {x : V → E} {v : V} {p a b : E}

/-- **Section 2 for a Kochen-Specker system**: all rays, all right angles, all `T` bases, every pole perpendicular to no ray. -/
theorem ks_pole (h : IsKS x) (hp : ∀ u, ⟪p, x u⟫_ℝ ≠ 0) (X : Axes p a b) :
    ∃ L : List (List V), RingCover (orthGraph x) (times (allBases x)) L ∧
      (L.map (winding fun u => azimuth p a b (x u))).sum ≤ (allBases x).card - 1 ∧
      (L.map (ringPrice x p a b)).sum + ∑ u, ((ringVisits L u : ℝ) - times (allBases x) u) ≤ (allBases x).card - 4 := by
  have g := ks_generic h hp
  obtain ⟨L, h1, h2, h3⟩ := pole_cover (m := fun _ => 1) g.orth g.bases (by simpa using g.uncolourable) g.ne_zero hp X
  have e : weighted (allBases x) (fun _ => 1) = times (allBases x) := funext (weighted_one _)
  rw [e] at h1 h3
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2 h3
  exact ⟨L, h1, h2, h3⟩

/-- For a pole perpendicular to no ray the same rings satisfy the bound of 051m, because the number of excess visits is not negative. -/
theorem ks_pole_old (h : IsKS x) (hp : ∀ u, ⟪p, x u⟫_ℝ ≠ 0) (X : Axes p a b) :
    ∃ L : List (List V), (∀ C ∈ L, IsRing (orthGraph x) C) ∧ (∀ u, times (allBases x) u ≤ ringVisits L u) ∧
      (L.map (ringPrice x p a b)).sum ≤ (allBases x).card - 4 := by
  obtain ⟨L, ⟨h1, h2⟩, -, h3⟩ := ks_pole h hp X
  have : 0 ≤ ∑ u, ((ringVisits L u : ℝ) - times (allBases x) u) := Finset.sum_nonneg fun u _ => sub_nonneg.2 (by exact_mod_cast h2 u)
  exact ⟨L, h1, h2, by linarith⟩

/-- **Section 3 in the words of the text**: a ray `v` that cannot be zero, all bases; `g` groups, `t` untouched bases. -/
theorem forced_ray (hx : IsRays x) (hv : CannotBeZero x v) (X : Axes (x v) a b) :
    ∃ L : List (List (Slot (activeGroups x (x v)) 4)),
      RingCover (slotGraph (activeGraph x (x v)) (group x (x v)) (colour x (x v) a b) (activeGroups x (x v)))
        (fun s => 1 + occ x (allBases x) (x v) a b s.1 s.2) L ∧
      (L.map (winding (slotAngle (groupPhase x (x v) a b)))).sum ≤ (activeGroups x (x v)).card + (untouched x (allBases x) (x v)).card - 1 ∧
      ∑ s, ((ringVisits L s : ℝ) - (1 + occ x (allBases x) (x v) a b s.1 s.2 : ℕ)) + total (slotPrice (groupPhase x (x v) a b)) L ≤
        (untouched x (allBases x) (x v)).card - 4 :=
  slots_from_pole hx (allBases_bases x) (hx.ne_zero v) hv.blocks X

/-- **Section 4 in the words of the text**: exactly five bases without a neighbour of `v`, and two groups with 1, 2, 3 or 5 occurrences in them (that is: two moving groups). -/
theorem forced_ray_five (hx : IsRays x) (hv : CannotBeZero x v) (X : Axes (x v) a b) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (two : ∃ g ∈ positive x (allBases x) (x v), ∃ g' ∈ positive x (allBases x) (x v), g ≠ g') :
    ∃ l : List (Arrow (group x (x v)) (ActiveOrth x (x v))), IsCycle from' to' l ∧ (∀ g ∈ positive x (allBases x) (x v), g ∈ l.map from') ∧
      (∀ e ∈ l, ∀ e' ∈ l, to' e = from' e' →
        (Moves x (allBases x) (x v) a b (to' e) ∧
          IsRun (occ x (allBases x) (x v) a b (to' e)) (colour x (x v) a b e.1.2) (colour x (x v) a b e'.1.1)) ∨
        (¬Moves x (allBases x) (x v) a b (to' e) ∧ colour x (x v) a b e'.1.1 = colour x (x v) a b e.1.2 - 1 ∧
          ∃ h h', Horizontal x (x v) h ∧ Horizontal x (x v) h' ∧ Orth x h h' ∧ Orth x h e.1.2 ∧ Orth x h' e'.1.1)) ∧
      (l.map fun e => turn (x v) a b (x e.1.1) (x e.1.2) - Real.pi / 2).sum = Real.pi / 2 ∧
      ∀ e ∈ l, ∃ δ, turn (x v) a b (x e.1.1) (x e.1.2) = Real.pi / 2 + δ ∧ 0 < δ ∧ δ < Real.pi / 2 ∧
        δ = Real.pi / 2 * Int.fract (groupPhase x (x v) a b (to' e) - groupPhase x (x v) a b (from' e)) ∧
        Real.sin δ = slope (x v) a b (x e.1.1) * slope (x v) a b (x e.1.2) := by
  have hp := hx.ne_zero v
  have mv : ∀ g ∈ positive x (allBases x) (x v), Moves x (allBases x) (x v) a b g := by
    rintro _ ⟨⟨u, rfl⟩, hu⟩; exact (moves_iff_count hx (allBases_bases x) hp hv.blocks X h5 u).2 hu
  obtain ⟨g, hg, g', hg', n⟩ := two
  obtain ⟨l, h1, h2, h3⟩ := five_contacts hx (allBases_bases x) hp hv.blocks X h5 ⟨g, g', n, mv g hg, mv g' hg'⟩
  exact ⟨l, h1, fun g hg => h2 g (mv g hg), h3⟩

/-- A ray with no horizontal neighbour is alone in its group, so on the cycle of section 4 it supplies both contacts. -/
theorem lonely_ray (hx : IsRays x) (hp : p ≠ 0) {e e' : Arrow (group x p) (ActiveOrth x p)}
    (h : to' e = from' e') (n : ∀ h, Horizontal x p h → ¬Orth x h e.1.2) : e'.1.1 = e.1.2 := by
  obtain ⟨-, -, h | ⟨h, h', m, o, -⟩⟩ := (group_eq hx hp e.2.1.2.1).1 (show group x p e'.1.1 = group x p e.1.2 from h.symm)
  · exact h.symm
  · exact absurd o (n h m.1)

/-- **The bound of 051m follows** from that of section 3, by the comparison `old_from_new`. -/
theorem old_bound {T : Finset (Finset V)} (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) :
    ∃ L' : List (List (Arrow (group x p) (ActiveOrth x p) ⊕ Set V)),
      IsCover (src from') (tgt to') (demand (group x p) (colour x p a b) (untouched x T p)) L' ∧
      totalCost (price (stepCost (colour x p a b))) L' ≤ (untouched x T p).card - 4 := by
  obtain ⟨L, h1, -, h2⟩ := slots_from_pole hx hT hp hB X
  obtain ⟨L', h3, h4⟩ := old_from_new hx hT hp hB X h1
  rw [← h4] at h2
  exact ⟨L', h3, by exact_mod_cast h2⟩

end WindingNumber
