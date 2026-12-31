import SwitchCycles.GenericMain
import SwitchCycles.Five
import SwitchCycles.Assign

/-!
# Cycles of quadrant switches: main theorems (math-model 051m)

No hypotheses beyond those of the text.  Sections 2 and 3 for any finite set of rays in groups with colours in `ZMod m` (no geometry):
`min_eq_max`, `board_cover`, `witness`, `antichain` (files `Board`, `Exact`).  Section 5, a generic pole: `generic_rings`,
`long_ring`, `generic_witness` (`GenericMain`), here for Kochen-Specker systems.  The formula with the arc sine: `min_price` (`Angle`).
Sections 1, 3, 4 for any pole and any list of bases: `groups_cover`, `five_cycle`, `five_components`; here for a ray `v`
that cannot be zero.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

namespace SwitchCycles

variable {V : Type} [Fintype V] {x : V → E} {v : V} {p a b : E}

/-- **Section 6**: the minimum cost of a cover (cycles of arrows and return loops) exists, is the maximum of the dual sums, and is the minimum
cost of an assignment of the copies of the vertices along nonempty walks. -/
theorem min_assignment {N A : Type} [Fintype N] [Fintype A] (s t : A → N) (ℓ : A → ℤ) (c : N → ℕ) (hℓ : ∀ a, 0 ≤ ℓ a) :
    ∃ M, IsLeast {r | ∃ L, IsCover (src s) (tgt t) c L ∧ totalCost (price ℓ) L = r} M ∧
      IsGreatest {r | ∃ h z, IsDual s t ℓ h z ∧ ∑ g, (c g : ℤ) * z g = r} M ∧
      IsLeast {r | IsAssignment (src s) (tgt t) (price ℓ) c r} M := by
  obtain ⟨M, h1, h2⟩ := min_eq_max s t ℓ c hℓ
  exact ⟨M, h1, h2, (least_iff (by rintro (a | g) <;> simp [price, hℓ]) M).1 h1⟩

/-- **Section 5 for a Kochen-Specker system** with `T` bases: for every pole perpendicular to no ray a list of simple rings that
visits every ray as often as it occurs in the bases, with whole prices `k ≥ 1`, `4 ∣ m + k`, of sum at most `T - 4`. -/
theorem ks_rings (h : IsKS x) (hp : ∀ u, ⟪p, x u⟫_ℝ ≠ 0) (X : Axes p a b) : ∃ L : List (List V),
    (∀ u, times (allBases x) u ≤ (L.map fun C => C.count u).sum) ∧
    (∀ C ∈ L, IsRing (orthGraph x) C ∧ ∃ k : ℤ, ringPrice x p a b C = k ∧ 1 ≤ k ∧ (4 : ℤ) ∣ C.length + k) ∧
    (L.map (ringPrice x p a b)).sum ≤ (allBases x).card - 4 ∧
    3 ≤ (L.map fun C => ((C.length : ℝ) - 3 * ringPrice x p a b C) / 4).sum :=
  generic_rings (ks_generic h hp) X

/-- **A long ring for every such pole**, and such poles exist: `m ≥ 3k + 4` rays, price `k ≥ 1`. -/
theorem ks_long_ring (h : IsKS x) : (∃ p : E, ∀ u, ⟪p, x u⟫_ℝ ≠ 0) ∧
    ∀ p a b : E, (∀ u, ⟪p, x u⟫_ℝ ≠ 0) → Axes p a b →
      ∃ (C : List V) (k : ℕ), IsRing (orthGraph x) C ∧ ringPrice x p a b C = k ∧ 1 ≤ k ∧ 3 * k + 4 ≤ C.length :=
  ⟨exists_pole h.ne_zero, fun _ _ _ hp X => long_ring (ks_generic h hp) X⟩

/-- **Section 3 for a ray `v` that cannot be zero**, with `t` untouched bases: the demands of the groups are covered by simple
cycles (arrows and return loops of cost one) of total cost at most `t - 4`. -/
theorem forced_cover (hx : IsRays x) (hv : CannotBeZero x v) (X : Axes (x v) a b) :
    ∃ L : List (List (Arrow (group x (x v)) (ActiveOrth x (x v)) ⊕ Set V)),
      IsCover (src from') (tgt to') (demand (group x (x v)) (colour x (x v) a b) (untouched x (allBases x) (x v))) L ∧
      totalCost (price (stepCost (colour x (x v) a b))) L + 4 ≤ (untouched x (allBases x) (x v)).card :=
  groups_cover hx (allBases_bases x) (hx.ne_zero v) hv.blocks X

/-- **The exact dual statement**, without the hypothesis on `v`: if every cover costs more than `t - 4`, then `v` can be zero (the explicit choice
of 1s is in `groups_witness`). -/
theorem can_be_zero (hx : IsRays x) (X : Axes (x v) a b)
    (big : ∀ L : List (List (Arrow (group x (x v)) (ActiveOrth x (x v)) ⊕ Set V)),
      IsCover (src from') (tgt to') (demand (group x (x v)) (colour x (x v) a b) (untouched x (allBases x) (x v))) L →
      ((untouched x (allBases x) (x v)).card : ℤ) - 4 < totalCost (price (stepCost (colour x (x v) a b))) L) :
    ∃ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ v ∉ c ∧ ∀ t ∈ allBases x, ∃ u ∈ t, u ∈ c := by
  obtain ⟨_, _, _, -, c, h1, h2, -, h3⟩ := groups_witness hx (allBases_bases x) (hx.ne_zero v) X big
  exact ⟨c, h1, fun hv => h2 v hv 1 (one_smul ℝ _).symm, h3⟩

/-- **The theorem of the text**: `v` cannot be zero and exactly five bases are untouched.  Every group has count at most 5; one simple
cycle visits every group with count 1, 2, 3 or 5, if there are at least two of them; the turns minus 90 degrees add up to
90 degrees around it; exactly one of its arrows has `ℓ = 1`, and the angles modulo 90 degrees increase from there on. -/
theorem five_untouched_cycle (hx : IsRays x) (hv : CannotBeZero x v) (X : Axes (x v) a b)
    (h5 : (untouched x (allBases x) (x v)).card = 5) :
    (∀ u, groupCount x (allBases x) (x v) (group x (x v) u) ≤ 5) ∧
    ((∃ g ∈ positive x (allBases x) (x v), ∃ g' ∈ positive x (allBases x) (x v), g ≠ g') →
      ∃ (e : Arrow (group x (x v)) (ActiveOrth x (x v))) (l : List (Arrow (group x (x v)) (ActiveOrth x (x v)))),
        IsCycle from' to' (e :: l) ∧ (∀ g ∈ positive x (allBases x) (x v), g ∈ (e :: l).map from') ∧
        stepCost (colour x (x v) a b) e = 1 ∧ (∀ e' ∈ l, stepCost (colour x (x v) a b) e' = 0) ∧
        ((e :: l).map fun e' => phase (x v) a b (x e'.1.2)).Pairwise (· < ·) ∧
        ((e :: l).map fun e' => turn (x v) a b (x e'.1.1) (x e'.1.2) - Real.pi / 2).sum = Real.pi / 2) :=
  ⟨fun u => (demand_five hx (allBases_bases x) (hx.ne_zero v) hv.blocks X h5 u).1,
    five_cycle hx (allBases_bases x) (hx.ne_zero v) hv.blocks X h5⟩

/-- **Deleting `k ≥ 1` groups** leaves at most `k` components that contain a group with count 1, 2, 3 or 5. -/
theorem five_untouched_components (hx : IsRays x) (hv : CannotBeZero x v) (h5 : (untouched x (allBases x) (x v)).card = 5)
    (S : Finset (Set V)) (hS : 1 ≤ S.card) :
    {C : ((groupGraph x (x v)).induce {g | g ∉ S}).ConnectedComponent | ∃ g, ∃ hg : g ∉ S, g ∈ positive x (allBases x) (x v) ∧
      C = ((groupGraph x (x v)).induce {g | g ∉ S}).connectedComponentMk ⟨g, hg⟩}.ncard ≤ S.card :=
  five_components hx (allBases_bases x) (hx.ne_zero v) hv.blocks h5 S hS

/-- Two different rays that both occur twice in the five untouched bases give two different groups of count 5: then the condition "at
least two groups" of `five_untouched_cycle` holds. -/
theorem two_of_repeated (hx : IsRays x) (hv : CannotBeZero x v) (h5 : (untouched x (allBases x) (x v)).card = 5) {u w : V}
    (n : u ≠ w) (hu : mult x (allBases x) (x v) u = 2) (hw : mult x (allBases x) (x v) w = 2) :
    ∃ g ∈ positive x (allBases x) (x v), ∃ g' ∈ positive x (allBases x) (x v), g ≠ g' := by
  have hT := allBases_bases x
  have hp := hx.ne_zero v
  obtain ⟨a, b, X⟩ := exists_axes hp
  have pos : ∀ {u}, mult x (allBases x) (x v) u = 2 → group x (x v) u ∈ positive x (allBases x) (x v) := by
    intro u hu
    refine ⟨⟨u, rfl⟩, ?_⟩
    have au := mult_active (p := x v) hx hT (u := u) (by omega)
    obtain ⟨q, hq⟩ := weights_five hx hT hp hv.blocks X h5 (mem_used.2 (by omega : mult x (allBases x) (x v) u ≠ 0))
    have l := le_weight (T := allBases x) (a := a) (b := b) (SameGroup.refl au)
    rw [hu] at l
    have j : ∀ q j : ZMod 4, j = q ∨ j = q + 1 ∨ j = q + 2 ∨ j = q + 3 := by decide
    rw [groupCount_eq (a := a) (b := b) hx hp au, sum_turned q]
    generalize quadrant (x v) a b (x u) = c at l
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      rcases j q c with e | e | e | e <;> rw [e] at l <;> first | (rw [h1, h2, h3, h4]; simp; done) | omega
  refine ⟨_, pos hu, _, pos hw, fun e => ?_⟩
  have au := mult_active (p := x v) hx hT (u := u) (by omega)
  obtain ⟨-, -, e | ⟨h, h', m, o, o'⟩⟩ := (group_eq hx hp au).1 e.symm
  · exact n e
  · exact (own_pair hx hv).2 h5.ge u w n (by rw [hu, h5]) (by rw [hw, h5]) h h' o o' m

end SwitchCycles
