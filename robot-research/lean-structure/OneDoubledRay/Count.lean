import OneDoubledRay.Halves
import FewMarksPair.Closure

/-!
# The degrees at 72 right angles (math-model 107zo, section 2)
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace OneDoubledRay

open TriangleRules (E orthGraph)
open WeightedCircle (nbrs)
open SeventyTwo (deg angles)
open SeventyFive (wt)

variable {V : Type} [Fintype V] {x : V → E}

theorem deg_nbrs (h0 : ∀ v, x v ≠ 0) (v : V) : deg x v = #(nbrs x v) := by
  unfold deg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext y
  rw [SimpleGraph.mem_neighborFinset, nbrs, mem_filter]
  constructor
  · intro h; exact ⟨mem_univ _, h.2⟩
  · rintro ⟨-, h⟩; exact ⟨by rintro rfl; exact h0 _ (inner_self_eq_zero.1 h), h⟩

/-- Two rays have at most one common perpendicular. -/
theorem common (hx : BowTies.IsRays x) {o y u u' : V} (ne : o ≠ y) (h1 : ⟪x o, x u⟫_ℝ = 0) (h2 : ⟪x o, x u'⟫_ℝ = 0) (h3 : ⟪x y, x u⟫_ℝ = 0) (h4 : ⟪x y, x u'⟫_ℝ = 0) : u = u' := by
  have hvv : ∀ {u v : V}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := by rintro u v h rfl; exact hx.1 _ (inner_self_eq_zero.1 h)
  exact FewMarksPair.unique_of_rays hx.1 hx.2 o y u u' ne ⟨hvv h1, h1⟩ ⟨hvv h3, h3⟩ ⟨hvv h2, h2⟩ ⟨hvv h4, h4⟩

variable (hx : BowTies.IsRays x) (hV : Fintype.card V = 29) (m72 : angles x = 72) {o : V} (h8 : 8 ≤ deg x o) (h4 : ∀ v, v ≠ o → 4 ≤ deg x v)
include hx hV m72 h8 h4

theorem wt_total : ∑ v, wt (deg x v) ≤ 150 := by
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h := SeventyFive.weightedBound V x ⟨hx.1, hx.2⟩ fun v => by
    by_cases e : v = o
    · rw [e]; omega
    · have := h4 v e; omega
  rw [hV, m72] at h; norm_num at h; linarith

theorem deg_total : deg x o + ∑ v ∈ univ.erase o, deg x v = 144 := by
  rw [add_sum_erase _ _ (mem_univ o), SeventyTwo.sum_deg, m72]

theorem deg_eight : deg x o = 8 := by
  by_contra ne
  have W := wt_total hx hV m72 h8 h4
  have D := deg_total hx hV m72 h8 h4
  rw [← add_sum_erase _ _ (mem_univ o)] at W
  have a : ∀ v ∈ univ.erase o, 12 * (5 - (deg x v : ℤ)) ≤ wt (deg x v) := by
    intro v hv
    have := h4 v (mem_erase.1 hv).1
    rcases (by omega : deg x v = 4 ∨ 5 ≤ deg x v) with h | h
    · rw [h]; norm_num [wt]
    · have := SeventyFive.wt_nonneg (deg x v)
      have h' : (5:ℤ) ≤ deg x v := by exact_mod_cast h
      linarith
  have s := sum_le_sum a
  have c : #(univ.erase o) = 28 := by rw [card_erase_of_mem (mem_univ _), card_univ, hV]
  rw [← mul_sum, sum_sub_distrib, sum_const, c] at s
  have D' : ((deg x o : ℤ)) + ∑ v ∈ univ.erase o, (deg x v : ℤ) = 144 := by exact_mod_cast D
  have h9 : (9:ℤ) ≤ deg x o := by exact_mod_cast (by omega : 9 ≤ deg x o)
  have w9 : wt (deg x o) = 11 * (((deg x o : ℤ) - 5) * (deg x o - 6)) := by
    unfold wt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  rw [w9] at W
  generalize (∑ v ∈ univ.erase o, (deg x v : ℤ)) = S at s D'
  generalize (∑ v ∈ univ.erase o, wt (deg x v)) = T at s W
  norm_num at s
  nlinarith

/-- At least eighteen rays of weight one have degree five. -/
theorem eighteen (h6 : ∀ v, v ≠ o → deg x v ≤ 6) : 18 ≤ #{v | v ≠ o ∧ deg x v = 5} := by
  have W := wt_total hx hV m72 h8 h4
  have D := deg_total hx hV m72 h8 h4
  have d := deg_eight hx hV m72 h8 h4
  rw [← add_sum_erase _ _ (mem_univ o), d] at W
  rw [d] at D
  have w8 : wt 8 = 66 := by norm_num [wt]
  rw [w8] at W
  have a : ∀ v ∈ univ.erase o, 6 * (if deg x v = 5 then (1:ℤ) else 0) = 6 - 6 * ((deg x v : ℤ) - 5) - wt (deg x v) := by
    intro v hv
    have h1 := h4 v (mem_erase.1 hv).1
    have h2 := h6 v (mem_erase.1 hv).1
    rcases (by omega : deg x v = 4 ∨ deg x v = 5 ∨ deg x v = 6) with h | h | h <;> rw [h] <;> norm_num [wt]
  have s := sum_congr rfl a
  have c : #(univ.erase o) = 28 := by rw [card_erase_of_mem (mem_univ _), card_univ, hV]
  have D' : (8 : ℤ) + ∑ v ∈ univ.erase o, (deg x v : ℤ) = 144 := by exact_mod_cast D
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, c, sum_boole] at s
  have e : (univ.erase o).filter (fun v => deg x v = 5) = ({v | v ≠ o ∧ deg x v = 5} : Finset V) := by ext v; simp
  rw [e] at s
  generalize (∑ v ∈ univ.erase o, (deg x v : ℤ)) = S at s D'
  generalize (∑ v ∈ univ.erase o, wt (deg x v)) = T at s W
  norm_num at s
  have : (18:ℤ) ≤ #{v | v ≠ o ∧ deg x v = 5} := by push_cast; linarith
  exact_mod_cast this

/-- At most four of them are at a right angle to the doubled ray. -/
theorem four : #{v | ⟪x o, x v⟫_ℝ = 0 ∧ deg x v = 5} ≤ 4 := by
  have d := deg_eight hx hV m72 h8 h4
  have hvv : ∀ {u v : V}, ⟪x u, x v⟫_ℝ = 0 → v ≠ u := by rintro u v h rfl; exact hx.1 _ (inner_self_eq_zero.1 h)
  have dis : (↑(nbrs x o) : Set V).PairwiseDisjoint fun u => (nbrs x u).erase o := by
    intro u hu u' hu' ne
    refine disjoint_left.2 fun y hy hy' => ?_
    have o1 := (mem_filter.1 (mem_coe.1 hu)).2
    have o2 := (mem_filter.1 (mem_coe.1 hu')).2
    have y1 := (mem_filter.1 (mem_erase.1 hy).2).2
    have y2 := (mem_filter.1 (mem_erase.1 hy').2).2
    exact ne (common hx (Ne.symm (mem_erase.1 hy).1) o1 o2 (by rw [real_inner_comm]; exact y1) (by rw [real_inner_comm]; exact y2))
  have c := card_biUnion dis
  have sub : (nbrs x o).biUnion (fun u => (nbrs x u).erase o) ⊆ univ.erase o := fun y hy => by
    obtain ⟨u, -, hy⟩ := mem_biUnion.1 hy
    exact mem_erase.2 ⟨(mem_erase.1 hy).1, mem_univ _⟩
  have le := card_le_card sub
  rw [c, card_erase_of_mem (mem_univ _), card_univ, hV] at le
  have each : ∀ u ∈ nbrs x o, 3 + (if deg x u = 5 then 1 else 0) ≤ #((nbrs x u).erase o) := fun u hu => by
    have h1 := (mem_filter.1 hu).2
    have h2 := h4 u (hvv h1)
    have m : o ∈ nbrs x u := mem_filter.2 ⟨mem_univ _, by rw [real_inner_comm]; exact h1⟩
    rw [card_erase_of_mem m, ← deg_nbrs hx.1]
    split_ifs <;> omega
  have s := (sum_le_sum each).trans le
  rw [sum_add_distrib, sum_const, ← deg_nbrs hx.1, d, ← card_filter] at s
  have e : (nbrs x o).filter (fun u => deg x u = 5) = ({v | ⟪x o, x v⟫_ℝ = 0 ∧ deg x v = 5} : Finset V) := by ext v; simp [nbrs]
  rw [e] at s
  norm_num at s; omega

end OneDoubledRay
