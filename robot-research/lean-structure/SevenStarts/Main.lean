import SevenStarts.Charge
import SevenStarts.Listed
import NoFourfold.Main

/-!
# Main theorems (math-model 034)

`seven`, `sharper`: the theorem and the form that the proof gives.  `seven_critical`, `seven_smallest`: for all
right angles and all bases, and for a system with the smallest number of rays.  `common_perpendicular`,
`determined`: what a step means in space.  The graph lemma: `graph_lemma`, `interior_starts` in `Closure.lean`.
-/

open scoped InnerProductSpace

namespace SevenStarts

open Classical TriangleRules NoFourfold

/-- **A step is a common perpendicular**: if the ray `v` is at a right angle to the different rays `a` and
`b`, every vector orthogonal to both is a multiple of `x v`. -/
theorem common_perpendicular {V : Type} {x : V → E} (hx : BowTies.IsRays x) {a b v : V} (ab : a ≠ b)
    (va : (orthGraph x).Adj v a) (vb : (orthGraph x).Adj v b) {p : E} (pa : ⟪p, x a⟫_ℝ = 0)
    (pb : ⟪p, x b⟫_ℝ = 0) : ∃ r : ℝ, p = r • x v :=
  BowTies.perp_unique (hx.ne_zero a) (hx.ne_zero v) (hx.not_parallel a b ab) va.2 vb.2 pa pb

/-- **The known rays determine the others.** -/
theorem determined : Determined := by
  intro V x y hx hy hxy K hK h v
  induction hK v with
  | known hv => exact h _ hv
  | step _ _ ab va vb iha ihb =>
    obtain ⟨r, hr⟩ := iha
    obtain ⟨s, hs⟩ := ihb
    refine common_perpendicular hx ab va vb ?_ ?_
    · have h1 := (hxy va).2
      have r0 : r ≠ 0 := by
        rintro rfl; exact hy.ne_zero _ (by rw [hr, zero_smul])
      rw [hr, real_inner_smul_right] at h1
      exact (mul_eq_zero.1 h1).resolve_left r0
    · have h1 := (hxy vb).2
      have s0 : s ≠ 0 := by
        rintro rfl; exact hy.ne_zero _ (by rw [hs, zero_smul])
      rw [hs, real_inner_smul_right] at h1
      exact (mul_eq_zero.1 h1).resolve_left s0

/-- Interior: no zero coordinate in the frame `B`. -/
theorem interior_iff {V : Type} {x : V → E} {B : Finset V}
    (hB : (orthGraph x).IsNClique 3 B) {v : V} :
    Interior (orthGraph x) B v ↔ ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0 := by
  constructor
  · rintro ⟨h1, h2⟩ b hb h
    exact h2 b hb ⟨by rintro rfl; exact h1 hb, h⟩
  · intro h
    refine ⟨fun hv => ?_, fun b hb hvb => h b hb hvb.2⟩
    obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne (by rw [hB.card_eq]; norm_num : 1 < B.card) v
    exact h b hb (hB.isClique hv hb hne.symm).2

/-- **The theorem for the graph**: `G` in space, `Rich`, without a colouring. -/
theorem sharper_graph {V : Type} [Fintype V] {x : V → E} (hx : BowTies.IsRays x)
    (hG : Rich (orthGraph x)) (hU : GraphUncolourable (orthGraph x) ((orthGraph x).cliqueFinset 3))
    (hn : Fintype.card V ≤ 34) {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) :
    ∃ D : Finset V, D.card ≤ 9 ∧ (Fintype.card V ≤ 32 → 3 * D.card + 7 ≤ Fintype.card V) ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v := by
  have hN := noSquare hx
  obtain ⟨D, h1, h2, h3⟩ := procedure (G := orthGraph x) (K := (B : Set V))
    (Interior (orthGraph x) B) (Budget (orthGraph x))
    (fun S hS hKS hu => one_interior hG hN hB hS (Finset.coe_subset.1 hKS) hu)
    (by rw [cl_of_closed (closed_base hN hB)]; exact budget_zero hB)
    (fun s S S' _ hS _ hSS hc h => budget_step hN hS hSS hc h)
  have hcov : ∀ v, Covered ((orthGraph x).cliqueFinset 3) v := fun v => by
    obtain ⟨a, b, va, vb, ab⟩ := hG.in_triangle v
    exact ⟨{v, a, b}, tri_of_adj va vb ab, by simp⟩
  have no := no_budget (position hx) hN hU hcov h3
  have c := h3.1
  rw [Finset.card_univ] at c
  refine ⟨D, ?_, fun h32 => ?_, fun v hv => (interior_iff hB).1 (h1 v hv).1, h2⟩
  · by_contra h
    exact no (by omega) (Or.inr (by omega))
  · by_contra h
    exact no (by omega) (Or.inl h32)

/-- **The sharper form.** -/
theorem sharper : SharperTheorem := by
  intro V _ x H T hx hH hT hn B hB
  obtain ⟨b, -⟩ := Finset.card_pos.1 (by rw [hB.card_eq]; norm_num : 0 < B.card)
  have : Nonempty V := ⟨b⟩
  exact sharper_graph hx (hT.rich.mono hH) (uncol_mono hT hH) hn hB

/-- **At most seven further starting rays, all interior** (math-model 034). -/
theorem seven : SevenTheorem := by
  intro V _ x H T hx hH hT hn B hB
  obtain ⟨D, -, h1, h2, h3⟩ := sharper x H T hx hH hT (by omega) B hB
  exact ⟨D, by have := h1 (by omega); omega, h2, h3⟩

/-- All right angles and all bases, every ray needed. -/
theorem seven_critical {V : Type} [Fintype V] (x : V → E) (hx : BowTies.IsRays x)
    (h : Critical (orthGraph x)) (hn : Fintype.card V ≤ 30) (B : Finset V)
    (hB : (orthGraph x).IsNClique 3 B) : ∃ D : Finset V, D.card ≤ 7 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v :=
  seven x _ _ hx le_rfl (listed_of_critical h) hn B hB

/-- A Kochen-Specker system with the smallest number of rays. -/
theorem seven_smallest {V : Type} [Fintype V] (x : V → E) (h : IsSmallestKS x)
    (hn : Fintype.card V ≤ 30) (B : Finset V) (hB : (orthGraph x).IsNClique 3 B) :
    ∃ D : Finset V, D.card ≤ 7 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v :=
  seven_critical x ⟨h.ks.ne_zero, h.ks.not_parallel⟩ h.critical hn B hB

end SevenStarts
