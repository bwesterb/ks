import TwoAxes.Few

/-! # Main theorems (math-model 049g)

`v, a, b` is any base of the system.  `R = inside x v a b`: the rays off all three coordinate planes.  `K = innerField x v a b`:
the field of the squared cosines between the projections of the rays of `R` along `v`.  `P_v = planeField x v`: the same with
all rays other than `v`.  `F = cosField x`.  `C = boundary x v a b`: the other rays not perpendicular to `v`; `|C| = s =
d(a) + d(b) - 4` (`ncard_boundary`).  `B.relfinrank A` is the degree `[A : B]`, 0 if it is infinite. -/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings LocalAngles BowTies OneSide OneCut

namespace TwoAxes

variable {V : Type} {x : V → E} {v a b : V}

/-- An odd closed walk: the same as "not bipartite". -/
theorem hasOddWalk_iff {W : Type*} (G : SimpleGraph W) : HasOddWalk G ↔ ¬G.Colorable 2 := by
  rw [SimpleGraph.two_colorable_iff_forall_loop_even]
  unfold HasOddWalk
  push Not
  exact exists_congr fun u => exists_congr fun p => Nat.not_even_iff_odd.symm

/-- An odd cycle is one. -/
theorem hasOddWalk_of_cycle {W : Type*} {G : SimpleGraph W} {u : W} {p : G.Walk u u} (_ : p.IsCycle) (h : Odd p.length) :
    HasOddWalk G := ⟨u, p, h⟩

/-- **Theorem 1 of 049g.**  Every ray needed; `R` connected with an odd cycle (or closed walk).  Then `[F : K]` is 1 or 2.  It is 1
if a ray of `C` has two neighbours in `R`; otherwise every ray of `C` has degree three and completes, with another ray of `C`, a base
through `a` or through `b`. -/
theorem connected_odd [Fintype V] (hx : RayCritical x) (hb : Base x v a b) (hc : (insideGraph x v a b).Preconnected)
    (ho : HasOddWalk (insideGraph x v a b)) :
    ((innerField x v a b).relfinrank (cosField x) = 1 ∨ (innerField x v a b).relfinrank (cosField x) = 2) ∧
    ((∃ w ∈ boundary x v a b, ∃ y ∈ inside x v a b, ∃ z ∈ inside x v a b, y ≠ z ∧ Orth x w y ∧ Orth x w z) →
      innerField x v a b = cosField x) ∧
    (innerField x v a b ≠ cosField x → ∀ w ∈ boundary x v a b, ((orthGraph x).neighborSet w).ncard = 3 ∧
      ∃ w' ∈ boundary x v a b, Orth x w w' ∧ ((Orth x a w ∧ Orth x a w') ∨ (Orth x b w ∧ Orth x b w'))) := by
  have two := degree_two hx hb hc ho
  refine ⟨by omega, fun ⟨w, hw, y, hy, z, hz, yz, oy, oz⟩ => inner_eq_of_two hx hb hc ho hw hy hz yz oy oz, fun ne w hw => ?_⟩
  refine exception hx.ks.isRays hb (three_of_critical hx) (fun w hw y hy z hz oy oz => ?_) hw
  by_contra yz
  exact ne (inner_eq_of_two hx hb hc ho hw hy hz yz oy oz)

/-- A finite degree: every element is algebraic. -/
theorem algebraic_of_degree {K F : Subfield ℝ} (h : K ≤ F) (h0 : 0 < K.relfinrank F) {z : ℝ} (hz : z ∈ F) : IsAlgebraic K z := by
  rw [Subfield.relfinrank_eq_finrank_of_le h] at h0
  have : FiniteDimensional K (Subfield.extendScalars h) := FiniteDimensional.of_finrank_pos h0
  have := (Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨z, hz⟩ : Subfield.extendScalars h))
  exact this.algebraMap (A := ℝ)

theorem noCollision_of_smallest [Fintype V] (h : IsSmallestKS x) : NoCollision x := fun _ hy _ _ hvw r => hy.injective h hvw r

/-- **Theorem 2 of 049g, general form**: every ray needed and no collision. -/
theorem no_collision_degree [Fintype V] (hx : RayCritical x) (nc : NoCollision x) (hb : Base x v a b) :
    (0 < (innerField x v a b).relfinrank (planeField x v) ∧ (innerField x v a b).relfinrank (planeField x v) ≤ 2 * sides x a b) ∧
    (0 < (innerField x v a b).relfinrank (cosField x) ∧
      (innerField x v a b).relfinrank (cosField x) ≤ 2 ^ Nat.card (outside x v).ConnectedComponent * sides x a b) ∧
    ∀ z ∈ cosField x, IsAlgebraic (innerField x v a b) z := by
  have P := plane_over_inner hx nc hb
  have KP : innerField x v a b ≤ planeField x v := innerField_le hb.va
  have PF := planeField_le hx.ks v
  obtain ⟨m, hm, e⟩ := plane_degree (above_of_critical hx v)
  have mul := Subfield.relfinrank_mul_relfinrank KP PF
  rw [e] at mul
  have pos : 0 < (innerField x v a b).relfinrank (cosField x) := by rw [← mul]; exact Nat.mul_pos P.1 (by positivity)
  refine ⟨P, ⟨pos, ?_⟩, fun z hz => algebraic_of_degree (KP.trans PF) pos hz⟩
  have : Finite (outside x v).ConnectedComponent := Quot.finite _
  obtain ⟨u, hu⟩ := (above_of_critical hx v).exists_active
  have k1 : 0 < Nat.card (outside x v).ConnectedComponent :=
    Nat.card_pos_iff.2 ⟨⟨(outside x v).connectedComponentMk ⟨u, hu⟩⟩, inferInstance⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.card (outside x v).ConnectedComponent = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos k1).symm⟩
  rw [hk] at hm ⊢
  rw [← mul]
  calc _ ≤ (2 * sides x a b) * 2 ^ k := Nat.mul_le_mul P.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 2 ^ (k + 1) * sides x a b := by ring

/-- **Theorem 2 of 049g**: a system of minimum size, any base `v, a, b`, no hypothesis on `R`.  `s = d(a) + d(b) - 4`:
`[P_v : K] ≤ 2s` and `[F : K] ≤ 2^k s`, `k` the number of components of `G - N[v]`; `F` is algebraic over `K`. -/
theorem smallest_degree [Fintype V] (h : IsSmallestKS x) (hb : Base x v a b) :
    (0 < (innerField x v a b).relfinrank (planeField x v) ∧ (innerField x v a b).relfinrank (planeField x v) ≤ 2 * sides x a b) ∧
    (0 < (innerField x v a b).relfinrank (cosField x) ∧
      (innerField x v a b).relfinrank (cosField x) ≤ 2 ^ Nat.card (outside x v).ConnectedComponent * sides x a b) ∧
    ∀ z ∈ cosField x, IsAlgebraic (innerField x v a b) z :=
  no_collision_degree (rayCritical_of_smallest h) (noCollision_of_smallest h) hb

/-- **Stronger than the text**: at minimum size `[P_v : K] ≤ 4ρ`, `ρ` the number of components of `R`, whatever the degrees of `a`
and `b`; and `[F : K] ≤ 4` if `R` is connected, bipartite or not. -/
theorem smallest_components [Fintype V] (h : IsSmallestKS x) (hb : Base x v a b) :
    (innerField x v a b).relfinrank (planeField x v) ≤ 4 * Nat.card (insideGraph x v a b).ConnectedComponent ∧
    ((insideGraph x v a b).Preconnected →
      0 < (innerField x v a b).relfinrank (cosField x) ∧ (innerField x v a b).relfinrank (cosField x) ≤ 4) :=
  ⟨plane_over_inner_components (rayCritical_of_smallest h) (noCollision_of_smallest h) hb,
    degree_four (rayCritical_of_smallest h) (noCollision_of_smallest h) hb⟩

end TwoAxes
