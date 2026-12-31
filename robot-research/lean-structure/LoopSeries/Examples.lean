import LoopSeries.Main
import LoopSeries.Ring
import LoopSeries.Thirds
import SixResidual.Peres

/-!
# Controls

* `peres_critical`, `peres_loop`: the 33 rays of Peres with all 16 bases satisfy the hypotheses of `critical_loop`; the conclusion for them.
* `peres_private`: ray 2 there satisfies the hypotheses of `private_loop_mate_two`, with exactly two extra neighbours and two mates.
* `even_ring`: for a ring of even length 4 the inequality of `odd_ring` is false.
* `one_basis`: "no colouring" cannot be left out: for a single basis the signed sum is positive.
-/

open Finset
open scoped InnerProductSpace
open TriangleRules Cutting SixResidual.Peres

namespace LoopSeries.Examples

/-- For every ray a colouring after its deletion, as bits of a number. -/
def without : Fin 33 → ℕ := ![537592940, 1151412249, 1086924873, 4341694661, 1086924873, 5965388, 1151412249, 4341694541, 4341694661, 538641516,
  4341694541, 4308148301, 4333306957, 4341694541, 806035564, 4341694661, 4333245517, 13183053, 4333245517, 1086400601, 806035564, 1149315161,
  1149315161, 4333306957, 3868200, 4308148301, 1086400601, 1086400601, 538641516, 1149315161, 13183053, 4333245517, 13183053]

def on (a v : Fin 33) : Bool := (without a).testBit v

set_option maxRecDepth 100000 in
lemma on_self : ∀ a, on a a = false := by decide +kernel
set_option maxRecDepth 100000 in
lemma on_orth : ∀ a v, on a v = true → ∀ w, on a w = true → od v w = false := by decide +kernel
set_option maxRecDepth 100000 in
lemma on_hit : ∀ a, ((required ++ optional).all fun t => decide (a ∈ set3 t) || on a t.1 || on a t.2.1 || on a t.2.2) = true := by
  decide +kernel

theorem peres_without (a : Fin 33) : RayColouringWithout ray T16 a {v | on a v = true} := by
  refine ⟨by simp [on_self], fun v hv w hw _ h => ?_, fun t ht hat => ?_⟩
  · have := on_orth a v hv w hw
    rw [orth.1 h] at this; simp at this
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
    have h := List.all_eq_true.1 (on_hit a) s hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h
    · exact absurd h hat
    · exact ⟨_, by simp [set3], h⟩
    · exact ⟨_, by simp [set3], h⟩
    · exact ⟨_, by simp [set3], h⟩

theorem peres_all : AllBases ray T16 := fun u v w _ _ _ h1 h2 h3 =>
  ⟨{u, v, w}, triples_all u v (orth.1 h1) w (orth.1 h2) (orth.1 h3), fun z => by simp⟩

/-- **The hypotheses of `critical_loop` can be met.** -/
theorem peres_critical : Realizes ray T16 ∧ VectorUncolourable ray T16 ∧ (∀ a, ∃ c, RayColouringWithout ray T16 a c) ∧
    (ofRays ray T16).Admissible (fun _ => 1 / 3) :=
  ⟨realizes subset_rfl, uncol_of T13_sub, fun a => ⟨_, peres_without a⟩, thirds_admissible (realizes subset_rfl)⟩

open Classical in
/-- Every ray of Peres lies in a connected negative loop with an odd number of sites of degree two, at `p = 1/3`. -/
theorem peres_loop (a : Fin 33) : ∃ L ∈ subgraphs (ofRays ray T16) univ univ, ConnectedThrough L a ∧ NoLeaf L ∧ weight (fun _ => 1 / 3) L < 0 ∧
    Odd ({F | siteDegree L F = 2} : Finset {F : Finset (Fin 33) // IsSite ray T16 F}).card := by
  obtain ⟨h1, h2, h3, h4⟩ := peres_critical
  obtain ⟨L, hL, k1, k2, k3, k4⟩ := critical_loop h1 h2 h3 h4 (fun _ => by norm_num) a
  exact ⟨L, hL, k1, k2, k3, k4 fun _ => by norm_num⟩

set_option maxRecDepth 100000 in
lemma ray_two : (∀ y, od 2 y = true → y = 4 ∨ y = 24 ∨ y = 18 ∨ y = 30) ∧ od 2 18 = true ∧ od 2 30 = true ∧
    ((required ++ optional).all fun t => !decide (2 ∈ set3 t) || decide (set3 t = {2, 4, 24})) = true ∧ ({2, 4, 24} : Finset (Fin 33)) ∈ T16 := by
  decide +kernel

/-- **The hypotheses of the theorems on private rays can be met**: ray 2 lies only in the basis `{2, 4, 24}` and has the extra neighbours 18, 30.
For each of its mates 4 and 24 there is a loop that avoids it. -/
theorem peres_private : (∀ y, y ∈ ({18, 30} : Finset (Fin 33)) ↔ ExtraNeighbour ray T16 2 y) ∧ ∀ b, b = 4 ∨ b = 24 →
    ∃ y ∈ ({18, 30} : Finset (Fin 33)), (∃ c, RayColouringWithout ray T16 2 c ∧ y ∈ c) ∧ ∃ L, PrivateLoop ray T16 2 y L ∧ Avoids ray L b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ray_two
  have priv : ∀ s ∈ T16, 2 ∈ s → s = {2, 4, 24} := by
    intro s hs h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
    have := List.all_eq_true.1 h4 t ht
    simpa [h] using this
  have hN : ∀ y, y ∈ ({18, 30} : Finset (Fin 33)) ↔ ExtraNeighbour ray T16 2 y := by
    intro y
    constructor
    · intro hy
      rcases mem_insert.1 hy with rfl | hy
      · exact ⟨by decide, orth.2 h2, fun t ht h => by rw [priv t ht h]; decide⟩
      · rw [mem_singleton.1 hy]
        exact ⟨by decide, orth.2 h3, fun t ht h => by rw [priv t ht h]; decide⟩
    · rintro ⟨-, k2, k3⟩
      have k := k3 _ h5 (by decide)
      rcases h1 y (orth.1 k2) with rfl | rfl | rfl | rfl
      · exact absurd (by decide) k
      · exact absurd (by decide) k
      · decide
      · decide
  refine ⟨hN, ?_⟩
  rintro b (rfl | rfl)
  · exact private_loop_mate_two rays (realizes subset_rfl) peres_all (uncol_of T13_sub) h5 (by decide) (by decide) (by decide) priv
      ⟨_, peres_without 2⟩ _ hN (by decide)
  · exact private_loop_mate_two rays (realizes subset_rfl) peres_all (uncol_of T13_sub) h5 (by decide) (by decide) (by decide) priv
      ⟨_, peres_without 2⟩ _ hN (by decide)

/-- **"Odd" is needed in `odd_ring`**: two orthogonal vectors, used twice, make a ring of four in which the product is `1 > cos(π/4)^4 = 1/4`. -/
theorem even_ring : ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)), (∀ i, ‖x i‖ = 1) ∧ x 4 = x 0 ∧
    (∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) ∧ ‖u‖ = 1 ∧ (∀ i, ⟪x i, u⟫_ℝ ^ 2 < 1) ∧
    Real.cos (Real.pi / 4) ^ 4 < ∏ i ∈ range 4, (⟪x i, u⟫_ℝ ^ 2 / (1 - ⟪x i, u⟫_ℝ ^ 2)) := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[√2 / 2, √2 / 2]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu : ∀ j : Fin 2, ⟪EuclideanSpace.single j (1 : ℝ), u⟫_ℝ ^ 2 = 1 / 2 := by
    intro j
    rw [EuclideanSpace.inner_single_left]
    fin_cases j <;> simp [u, div_pow, h2] <;> norm_num
  let j : ℕ → Fin 2 := fun i => if Even i then 0 else 1
  have hj : ∀ i, j i ≠ j (i + 1) := by
    intro i; simp only [j, Nat.even_add_one]; by_cases h : Even i <;> simp [h]
  refine ⟨fun i => EuclideanSpace.single (j i) 1, u, fun i => by simp, by simp only [j]; rw [if_pos (by decide : Even 4), if_pos (by decide : Even 0)], fun i => ?_, ?_, fun i => ?_, ?_⟩
  · rw [EuclideanSpace.inner_single_left]
    simp [hj i]
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [u, div_pow, h2]; norm_num
  · rw [hu]; norm_num
  · simp only [hu]
    rw [Real.cos_pi_div_four, show (√2 / 2) ^ 4 = (√2 ^ 2) ^ 2 / 16 by ring, h2]
    norm_num

/-- **"No colouring" is needed**: for one basis of three rays the partition function is positive. -/
theorem one_basis : 0 < Z (⟨fun _ => univ, fun _ => True⟩ : Family (Fin 3) Unit) (fun _ => 1 / 3) univ univ := by
  have adm : (⟨fun _ => univ, fun _ => True⟩ : Family (Fin 3) Unit).Admissible (fun _ => 1 / 3) :=
    ⟨fun _ => by norm_num, fun _ => by norm_num, fun _ _ => by norm_num, fun _ h => absurd trivial h⟩
  refine lt_of_le_of_ne (Z_nonneg adm _ _) fun h => ?_
  refine (Z_eq_zero_iff adm fun _ => by norm_num).1 h.symm ⟨{0}, fun _ v _ w _ hv hw => ?_, fun _ _ => ⟨0, mem_univ _, rfl⟩⟩
  rw [Set.mem_singleton_iff.1 hv, Set.mem_singleton_iff.1 hw]

end LoopSeries.Examples
