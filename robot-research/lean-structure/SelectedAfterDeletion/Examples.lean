import SelectedAfterDeletion.Main
import SelectedAfterDeletion.Data.Sixty
import ClosedNeighbourhood.Examples

/-!
# Controls

* `ck_control`: the 31 rays of Conway and Kochen meet all hypotheses of the main theorem (critical, 31 rays, 17 bases).
* `sixty_one`: the 61 integer rays of 068, section 2: critical, and for one ray `H(v)` is empty.  So the main theorem is false without a bound on the numbers of rays and bases.
-/

namespace SelectedAfterDeletion.Examples

open Classical TriangleRules
open TwoThreefold (bases)
open CubicArrows.Examples (Cert ray Good sets mem_sets check sound_of)

/-- **The hypotheses can be met.** -/
theorem ck_control : OneCut.RayCritical Exchange.Examples.ck ∧ Fintype.card (Fin 31) ≤ 31 ∧ (bases (orthGraph Exchange.Examples.ck)).card ≤ 17 ∧
    ∀ u, (H (orthGraph Exchange.Examples.ck) u).Nonempty := by
  have c : (bases (orthGraph Exchange.Examples.ck)).card ≤ 17 := by
    rw [show bases (orthGraph Exchange.Examples.ck) = Cutting.bases Exchange.Examples.ck by ext t; rw [Cutting.mem_bases, mem_bases]; rfl, ClosedNeighbourhood.Examples.bases_card]
  exact ⟨ClosedNeighbourhood.Examples.ck_critical, by simp, c, fun u => (every_ray_can_be_one ClosedNeighbourhood.Examples.ck_critical (by simp) c u).1⟩

/-! ### 61 rays -/

/-- The 61 rays. -/
noncomputable def x61 : Fin 61 → E := ray 61 vecs

theorem good61 : Good 61 vecs nbs tris :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, sound_of (by decide +kernel), by decide +kernel⟩

theorem critical61 : OneCut.RayCritical x61 := good61.critical (C := cert) (cols := cols) (by decide +kernel) (by decide +kernel)

/-- A tree for some of the bases. -/
theorem tree_sound {c : Set (Fin 61)} (ind : ∀ i ∈ c, ∀ j ∈ c, ¬(orthGraph x61).Adj i j) {T : List (Fin 61 × Fin 61 × Fin 61)} (hc : ∀ t ∈ T, t.1 ∈ c ∨ t.2.1 ∈ c ∨ t.2.2 ∈ c) :
    ∀ (C : Cert) (off : ℕ), (∀ i ∈ c, off.testBit i = false) → check nbs T C off = false := by
  intro C
  induction C with
  | off => intros; rfl
  | node a b d p q r hp hq hr =>
    intro off h0
    by_contra k
    simp only [check, Bool.not_eq_false, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.or_eq_true] at k
    obtain ⟨⟨t, ht, rfl, rfl, rfl⟩, k1, k2, k3⟩ := k
    have step : ∀ i ∈ c, ∀ j ∈ c, (off ||| nbs.getD i 0).testBit j = false := fun i hi j hj => by
      rw [Nat.testBit_or, h0 j hj, Bool.false_or, ← Bool.not_eq_true]
      exact fun m => ind i hi j hj (good61.adj.2 m)
    rcases hc t ht with hwc | hwc | hwc
    · rw [h0 _ hwc, hp _ (step _ hwc)] at k1; simp at k1
    · rw [h0 _ hwc, hq _ (step _ hwc)] at k2; simp at k2
    · rw [h0 _ hwc, hr _ (step _ hwc)] at k3; simp at k3

theorem side_A : (trisA.all fun t => decide (t ∈ tris) && (decide (t.1.1 < 32) && (decide (t.2.1.1 < 32) && decide (t.2.2.1 < 32)))) = true := by decide +kernel
theorem side_B : (trisB.all fun t => decide (t ∈ tris) && (decide (32 ≤ t.1.1) && (decide (32 ≤ t.2.1.1) && decide (32 ≤ t.2.2.1)))) = true := by decide +kernel
theorem tree_A : check nbs trisA certA (nbs.getD 2 0) = true := by decide +kernel
theorem tree_B : check nbs trisB certB (nbs.getD 2 0) = true := by decide +kernel

/-- After every deletion one of the two copies is whole, and it forces the ray 2 = `(0, 4, 3)` to 0. -/
theorem never61 : H (orthGraph x61) 2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨S, hS, u1⟩ := mem_H.1 hw
  have hit : ∀ t ∈ tris, t.1 ≠ w → t.2.1 ≠ w → t.2.2 ≠ w → t.1 ∈ S ∨ t.2.1 ∈ S ∨ t.2.2 ∈ S := fun t ht h1 h2 h3 => by
    obtain ⟨o1, o2, o3⟩ := good61.sound t ht
    obtain ⟨a, ha, k⟩ := hS.hit _ (base_of_three (good61.adj.2 o1) (good61.adj.2 o2) (good61.adj.2 o3)) (by simp [h1.symm, h2.symm, h3.symm])
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [Or.inl k, Or.inr (Or.inl k), Or.inr (Or.inr k)]
  have off : ∀ i ∈ S, (nbs.getD (2 : Fin 61) 0).testBit i = false := fun i hi => by
    rw [← Bool.not_eq_true]; exact fun m => hS.ind 2 u1 i hi (good61.adj.2 m)
  rcases Nat.lt_or_ge w.1 32 with h | h
  · have := tree_sound hS.ind (T := trisB) (fun t ht => by
      have k := List.all_eq_true.1 side_B t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k
      exact hit t k.1 (fun e => by rw [e] at k; omega) (fun e => by rw [e] at k; omega) fun e => by rw [e] at k; omega) certB _ off
    exact absurd (tree_B.symm.trans this) (by simp)
  · have := tree_sound hS.ind (T := trisA) (fun t ht => by
      have k := List.all_eq_true.1 side_A t ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k
      exact hit t k.1 (fun e => by rw [e] at k; omega) (fun e => by rw [e] at k; omega) fun e => by rw [e] at k; omega) certA _ off
    exact absurd (tree_A.symm.trans this) (by simp)

/-- **Without a bound on the size the theorem is false** (068, section 2). -/
theorem sixty_one : ∃ x : Fin 61 → E, OneCut.RayCritical x ∧ ∃ u, H (orthGraph x) u = ∅ := ⟨x61, critical61, 2, never61⟩

end SelectedAfterDeletion.Examples
