import NineTransfer.Main
import NineTransfer.Control
import ActiveProblem.Examples

/-!
# Controls

* `Control.lean`: `split_four_rules_met`: the rules of the search of 056be without the numbers can be met, so that hypothesis is not empty (for 056bd: `ActiveProblem.rules_met`).
* In the 31 rays of Conway and Kochen (17 bases), `F` = all extra pairs between active rays: `ck_plane_sharp`: the bound for `X` in a coordinate plane is attained;
  `ck_slot_sharp`: (2) and (3) are attained together; `ck_mates_fail`: the bound (1) is false for a pair of mates, so "extra pair" is needed.

The general forms of `Count.lean` are used: no system with exactly nine bases that miss a ray is known.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports ActiveProblem
open CommonMate.Examples
open QuadrantSwitches.Examples (sys good full raysOK sets ob)

namespace NineTransfer

/-- The 31 rays. -/
noncomputable abbrev ck : Fin 31 → E := sys LC

/-- `F`: all extra pairs between active rays. -/
noncomputable abbrev ckF (o : Fin 31) : SimpleGraph (Fin 31) := activeExtras (orthGraph ck) o

def ckK (o v : Fin 31) : ℕ := ((List.finRange 31).map fun w => (if (ob LC v w && ckTog v w) && ckAct o w then ckMul w - 1 else 0) +
  if ob LC v w && !ckTog v w && ckAct o v && ckAct o w then ckMul w else 0).sum

lemma ck_mul (y : Fin 31) : mul (orthGraph ck) y = ckMul y := by rw [mul_eq LC TC okC.1 okC.2.1, ← sets_eq]
lemma ck_tog (a b : Fin 31) : Together (orthGraph ck) a b ↔ ckTog a b = true := (together LC TC okC.1 okC.2.1).trans (tog_eq a b)
lemma ck_adj {a b : Fin 31} : (orthGraph ck).Adj a b ↔ ob LC a b = true := CommonMate.Examples.adj LC okC.2.2
lemma ck_act (o a : Fin 31) : Act (orthGraph ck) o a ↔ ckAct o a = true := by rw [act LC okC.2.2]; unfold ckAct; simp

lemma ck_F (o v w : Fin 31) : (ckF o).Adj v w ↔ (ob LC v w && !ckTog v w && ckAct o v && ckAct o w) = true := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← ck_act, ← ck_adj, ← Bool.not_eq_true, ← ck_tog]
  exact ⟨fun h => ⟨⟨⟨h.1.1, h.1.2⟩, h.2.1⟩, h.2.2⟩, fun h => ⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2, h.2⟩⟩

lemma ck_kF (o v : Fin 31) : kF (orthGraph ck) o (ckF o) v = ckK o v := by
  unfold kF ckK
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← List.ofFn_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : Mate (orthGraph ck) v w ∧ Act (orthGraph ck) o w ↔ ((ob LC v w && ckTog v w) && ckAct o w) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true, ← ck_act, ← ck_adj, ← ck_tog]; rfl
  simp only [h1, ck_F, ck_mul]

/-- `F` consists of extra pairs between active rays. -/
lemma ck_retained (o : Fin 31) : Retained (orthGraph ck) o (ckF o) := fun _ _ h => h

/-- **"At most five" is sharp in its general form** `k_F(u) + k_F(v) + R(X) + 4 ≤ T`: the pole `(0,1,-2)`, the pair `(1,0,1)`, `(1,1,-1)`. -/
theorem ck_plane_sharp : ∃ o u v : Fin 31, (ckF o).Adj u v ∧ (∃ r s : ℝ, ck o = r • ck u + s • ck v) ∧
    kF (orthGraph ck) o (ckF o) u + kF (orthGraph ck) o (ckF o) v + mul (orthGraph ck) o + 4 = (bases (orthGraph ck)).card := by
  refine ⟨1, 16, 19, (ck_F _ _ _).2 (by decide +kernel), ⟨-1, 1, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> norm_num [ck, sys, QuadrantSwitches.Examples.pt, Exchange.Examples.vec, LC, Exchange.Examples.rays]
  · rw [ck_kF, ck_kF, ck_mul, bases_eq LC TC okC.1 okC.2.1]; decide +kernel

/-- **(2) and (3) are sharp together**, in the general forms `R(v) + k_F(v) + R(X) + 4 ≤ T + ε(v)` and `k_F(w) ≤ R(v) + 1`. -/
theorem ck_slot_sharp : ∃ o v h w : Fin 31, {v, h, w} ∈ bases (orthGraph ck) ∧ (orthGraph ck).Adj o h ∧ Act (orthGraph ck) o v ∧
    mul (orthGraph ck) v + kF (orthGraph ck) o (ckF o) v + mul (orthGraph ck) o + 4 = (bases (orthGraph ck)).card + 1 ∧
    kF (orthGraph ck) o (ckF o) w = mul (orthGraph ck) v + 1 := by
  refine ⟨23, 0, 27, 24, ?_, ck_adj.2 (by decide +kernel), (ck_act _ _).2 (by decide +kernel), ?_, ?_⟩
  · rw [bases_eq LC TC okC.1 okC.2.1]; decide +kernel
  · rw [ck_kF, ck_mul, ck_mul, bases_eq LC TC okC.1 okC.2.1]; decide +kernel
  · rw [ck_kF, ck_mul]; decide +kernel

/-- **(1) is false for two active mates**: there `k_F(v) + k_F(w) + R(X) + 1 > T`. -/
theorem ck_mates_fail : ∃ o v w : Fin 31, Mate (orthGraph ck) v w ∧ Act (orthGraph ck) o v ∧ Act (orthGraph ck) o w ∧
    (bases (orthGraph ck)).card < kF (orthGraph ck) o (ckF o) v + kF (orthGraph ck) o (ckF o) w + mul (orthGraph ck) o + 1 := by
  refine ⟨23, 0, 3, ⟨ck_adj.2 (by decide +kernel), (ck_tog _ _).2 (by decide +kernel)⟩, (ck_act _ _).2 (by decide +kernel), (ck_act _ _).2 (by decide +kernel), ?_⟩
  rw [ck_kF, ck_kF, ck_mul, bases_eq LC TC okC.1 okC.2.1]; decide +kernel

end NineTransfer
