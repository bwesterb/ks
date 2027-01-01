import ThreeNeighbours.DataA
import ThreeNeighbours.DataB
import ThreeNeighbours.DataC
import ThreeNeighbours.DataD
import ThreeNeighbours.Rows
import SixResidual.Peres

/-!
# Controls

* `peres_met`: on the 33 rays of Peres an independent selection of three rays leaves exactly eight of the sixteen bases unhit, so the hypotheses of `span_top` can be met, with the largest number allowed.
* `bound_needed`, `independence_needed`, `uncolourable_needed`: `span_top` is false without a bound on the number of unhit bases, without "independent", without "uncolourable".
* `small_met`: for each row of 066j an explicit graph on 29 vertices satisfies ALL of `SmallRules` and has a colouring; in the fourth the two normals at the absent axis are perpendicular.
  So the rules are not contradictory, and "no colouring" cannot be left out (`small_colouring_needed`).
-/

set_option maxRecDepth 100000

open scoped InnerProductSpace
open TriangleRules (GraphUncolourable orthGraph IsKS E)
open TwoThreefold hiding sides triples weight
open TwoHighStars.Control (Dat lg sid)
open OrdinaryMatching.Control (colOK coloured graph)

namespace ThreeNeighbours.Control

/-! ### 1. The theorem on selections -/

section
open SixResidual.Peres Classical

theorem three_indep : ∀ a ∈ ({0, 3, 22} : Finset (Fin 33)), ∀ b ∈ ({0, 3, 22} : Finset (Fin 33)), od a b = false := by decide +kernel

theorem three_left : ((required ++ optional).filter fun t => decide (t.1 ∉ ({0, 3, 22} : Finset (Fin 33)) ∧ t.2.1 ∉ ({0, 3, 22} : Finset (Fin 33)) ∧ t.2.2 ∉ ({0, 3, 22} : Finset (Fin 33)))).length = 8 := by
  decide +kernel

/-- **The hypotheses can be met**, and the conclusion holds there: a selection of three rays of Peres that leaves at most eight bases. -/
theorem peres_met : ∃ (x : Fin 33 → E) (S : Finset (Fin 33)), IsKS x ∧ S.card = 3 ∧ Cutting.NoRightAngle x (S : Set (Fin 33)) ∧ (unhit (bases (orthGraph x)) S).card ≤ 8 ∧
    Submodule.span ℝ (x '' (survivors (orthGraph x) (bases (orthGraph x)) S : Set (Fin 33))) = ⊤ := by
  have h := SixResidual.Peres.isKS
  have i : Cutting.NoRightAngle ray (({0, 3, 22} : Finset (Fin 33)) : Set (Fin 33)) := fun a ha b hb _ o => by
    have := three_indep a ha b hb; rw [orth.1 o] at this; cases this
  have u : (unhit (bases (orthGraph ray)) {0, 3, 22}).card ≤ 8 := by
    rw [TwoThreefold.bases_eq, allBases_eq, ← three_left]
    refine le_trans (Finset.card_le_card (t := (((required ++ optional).filter fun t => decide (t.1 ∉ ({0, 3, 22} : Finset (Fin 33)) ∧ t.2.1 ∉ ({0, 3, 22} : Finset (Fin 33)) ∧
      t.2.2 ∉ ({0, 3, 22} : Finset (Fin 33)))).map set3).toFinset) fun t ht => ?_) ((List.toFinset_card_le _).trans (le_of_eq (List.length_map _)))
    obtain ⟨h1, h2⟩ := mem_unhit.1 ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
    refine List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨hp, decide_eq_true ⟨fun k => h2 _ k ?_, fun k => h2 _ k ?_, fun k => h2 _ k ?_⟩⟩)) <;> simp [set3]
  exact ⟨ray, {0, 3, 22}, h, by decide, i, u, span_top ⟨h.ne_zero, h.not_parallel⟩ are_bases (uncolourable h) i u⟩

/-- **A bound on the number of unhit bases is needed**: in any family the neighbours of one selected ray are planar. -/
theorem bound_needed {V : Type} {x : V → E} (hx : Cutting.IsRays x) (F : Finset (Finset V)) (v : V) :
    Cutting.NoRightAngle x ((({v} : Finset V)) : Set V) ∧ Submodule.span ℝ (x '' (survivors (orthGraph x) F {v} : Set V)) ≠ ⊤ := by
  refine ⟨fun a ha b hb e => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) e, fun h => ?_⟩
  refine hx.ne_zero v ?_
  have k : x v ∈ (Submodule.span ℝ (x '' (survivors (orthGraph x) F {v} : Set V)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨y, hy, rfl⟩ := hu
      obtain ⟨-, s, hs, a⟩ := mem_survivors.1 hy
      obtain rfl := Finset.mem_singleton.1 hs
      rw [real_inner_comm]; exact a.2
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [inner_smul_left, ha, mul_zero]
  rw [h, Submodule.top_orthogonal_eq_bot] at k
  exact (Submodule.mem_bot ℝ).1 k

theorem no_survivors {V : Type} {G : SimpleGraph V} {F : Finset (Finset V)} {S : Finset V} {x : V → E} (h : survivors G F S = ∅) : Submodule.span ℝ (x '' (survivors G F S : Set V)) ≠ ⊤ := by
  rw [h, Finset.coe_empty, Set.image_empty, Submodule.span_empty]; exact bot_ne_top

/-- **Independence is needed**: all rays together leave no base unhit, and `H` is empty. -/
theorem independence_needed {V : Type} [Fintype V] {x : V → E} : (unhit (bases (orthGraph x)) Finset.univ).card ≤ 8 ∧
    Submodule.span ℝ (x '' (survivors (orthGraph x) (bases (orthGraph x)) Finset.univ : Set V)) ≠ ⊤ := by
  have h : unhit (bases (orthGraph x)) (Finset.univ : Finset V) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.2 fun t k => ?_
    obtain ⟨ht, k⟩ := mem_unhit.1 k
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [(mem_bases.1 ht).2]; norm_num : 0 < t.card)
    exact k v (Finset.mem_univ _) hv
  refine ⟨by rw [h]; norm_num, no_survivors ?_⟩
  unfold survivors raysOf; rw [h]; rfl

/-- **"Uncolourable" is needed**: nothing selected, no base in the list. -/
theorem uncolourable_needed {V : Type} {x : V → E} : Cutting.NoRightAngle x ((∅ : Finset V) : Set V) ∧ (unhit (∅ : Finset (Finset V)) (∅ : Finset V)).card ≤ 8 ∧
    Submodule.span ℝ (x '' (survivors (orthGraph x) ∅ ∅ : Set V)) ≠ ⊤ :=
  ⟨fun a ha => absurd ha (Finset.notMem_empty a), by simp [unhit], no_survivors (by simp [survivors, raysOf, unhit])⟩
end

/-! ### 2. The rules of 066j -/

theorem okA : colOK datA colA := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datA, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem okB : colOK datB colB := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datB, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem okC : colOK datC colC := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datC, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem okD : colOK datD colD := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [datD, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- All rules hold, and there is a colouring; `extra`: an additional condition on graph and places. -/
def Met (s : Fin 3 → ℕ) (extra : SimpleGraph (Fin 29) → (Fin 29 → Place) → Prop) : Prop :=
  ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (l : Fin 3 → Fin 29 → ℝ) (x y : Fin 29), SmallRules G place l x y s ∧ extra G place ∧ ¬GraphUncolourable G (bases G)

/-- **All rules can be met in each of the three rows**, and with two perpendicular normals at the absent axis, if a colouring is allowed. -/
theorem small_met : Met ![1, 1, 0] (fun _ _ => True) ∧ Met ![1, 1, 1] (fun _ _ => True) ∧ Met ![1, 1, 2] (fun _ _ => True) ∧
    Met ![1, 1, 2] fun G place => ∃ n n', G.Adj n n' ∧ place n = Place.plane 2 true ∧ place n' = Place.plane 2 false :=
  ⟨⟨_, _, _, _, _, small_rules chkA (by decide +kernel) (Or.inl rfl), trivial, coloured chkA okA⟩,
    ⟨_, _, _, _, _, small_rules chkB (by decide +kernel) (Or.inr (Or.inl rfl)), trivial, coloured chkB okB⟩,
    ⟨_, _, _, _, _, small_rules chkC (by decide +kernel) (Or.inr (Or.inr rfl)), trivial, coloured chkC okC⟩,
    ⟨_, _, _, _, _, small_rules chkD (by decide +kernel) (Or.inr (Or.inr rfl)), (by
      have h : ∃ n n', datD.A n n' = true ∧ datD.place n = Place.plane 2 true ∧ datD.place n' = Place.plane 2 false := by decide +kernel
      exact h), coloured chkD okD⟩⟩

/-- So "no colouring" is needed in the search: the rules alone are not contradictory. -/
theorem small_colouring_needed : ¬∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (x y : V) (s : Fin 3 → ℕ), ¬SmallRules G place l x y s := fun h => by
  obtain ⟨G, place, l, x, y, R, -⟩ := small_met.1
  exact h G place l x y _ R

end ThreeNeighbours.Control
