import IslandField.Main
import OneFailure.ConwayKochen

/-!
# Conway and Kochen: `K = L` for all 66 selections (with positive products), and `D = 0` in the four with three single blockers

Kernel computation, no hypothesis.  `D = 0` is a fact about this system, not a consequence of the theory: see `Sharp.disc_not_zero` and `Main.disc_zero_iff`.
-/

open scoped InnerProductSpace
open TriangleRules PathsGenerate.Checker SixPaths.Examples SevenPairs CosineField LinearRelations OneFailure OneFailure.Check
open Exchange.Examples (ck ck_isKS)

namespace IslandField.ConwayKochen

set_option maxRecDepth 100000

/-- `K = L`: 31 rays, no hypothesis on the order. -/
theorem field {S : Set (Fin 31)} {F : Fin 3 → Fin 31} (h : IsOneFailure (orthGraph ck) S F) (hp : Positive ck S) : cosField ck = partField ck S :=
  field_eq ck_isKS h hp (OneFailure.ConwayKochen.alone h)

/-- `D = 0` for three vectors with whole-number coordinates, without denominators. -/
def zeroD (a b c : ℤ × ℤ × ℤ) : Bool :=
  let A := Exchange.Examples.dot a a; let B := Exchange.Examples.dot b b; let C := Exchange.Examples.dot c c
  let P := Exchange.Examples.dot a b ^ 2; let Q := Exchange.Examples.dot a c ^ 2; let R := Exchange.Examples.dot b c ^ 2
  decide ((A * B * C - P * C - Q * B - R * A) ^ 2 = 4 * P * Q * R)

theorem disc_of_zeroD {i j k : Fin 31} (h : zeroD (Exchange.Examples.z i) (Exchange.Examples.z j) (Exchange.Examples.z k) = true) : discOf ck i j k = 0 := by
  have h := of_decide_eq_true h
  have c : ∀ v w, cosSq (ck v) (ck w) = (Exchange.Examples.dot (Exchange.Examples.z v) (Exchange.Examples.z w) : ℝ) ^ 2 /
      ((Exchange.Examples.dot (Exchange.Examples.z v) (Exchange.Examples.z v) : ℝ) * (Exchange.Examples.dot (Exchange.Examples.z w) (Exchange.Examples.z w) : ℝ)) := fun v w => by
    unfold cosSq ck; rw [Exchange.Examples.norm_vec, Exchange.Examples.norm_vec, Exchange.Examples.inner_vec]
  have n : ∀ v, (Exchange.Examples.dot (Exchange.Examples.z v) (Exchange.Examples.z v) : ℝ) ≠ 0 := fun v => by
    rw [← Exchange.Examples.inner_vec]; exact inner_self_ne_zero.2 (ck_isKS.ne_zero v)
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  rw [discOf, c, c, c]
  have n1 := n i; have n2 := n j; have n3 := n k
  generalize (Exchange.Examples.dot (Exchange.Examples.z i) (Exchange.Examples.z i) : ℝ) = A at *
  generalize (Exchange.Examples.dot (Exchange.Examples.z j) (Exchange.Examples.z j) : ℝ) = B at *
  generalize (Exchange.Examples.dot (Exchange.Examples.z k) (Exchange.Examples.z k) : ℝ) = C at *
  generalize (Exchange.Examples.dot (Exchange.Examples.z i) (Exchange.Examples.z j) : ℝ) = P at *
  generalize (Exchange.Examples.dot (Exchange.Examples.z i) (Exchange.Examples.z k) : ℝ) = Q at *
  generalize (Exchange.Examples.dot (Exchange.Examples.z j) (Exchange.Examples.z k) : ℝ) = R at *
  have : disc (P ^ 2 / (A * B)) (Q ^ 2 / (A * C)) (R ^ 2 / (B * C)) =
      ((A * B * C - P ^ 2 * C - Q ^ 2 * B - R ^ 2 * A) ^ 2 - 4 * P ^ 2 * Q ^ 2 * R ^ 2) / (A * B * C) ^ 2 := by unfold disc; field_simp
  rw [this, h', sub_self, zero_div]

open OneFailure.ConwayKochen (nb sets)

/-- The common members of the bit pattern `s` and the neighbours of `f`. -/
def bl (s : ℕ) (f : Fin 31) : List (Fin 31) := (List.finRange 31).filter fun a => s.testBit a && (nb f).testBit a

theorem zeros : (sets.all fun s => (List.finRange 31).all fun a => s.testBit a || (List.finRange 31).all fun b => !(nb a).testBit b || (s.testBit b ||
    (List.finRange 31).all fun c => !(nb a).testBit c || (!(nb b).testBit c || (s.testBit c ||
      !singles nb s (a, b, c) || (bl s a).all fun u => (bl s b).all fun v => (bl s c).all fun w =>
        zeroD (Exchange.Examples.z u) (Exchange.Examples.z v) (Exchange.Examples.z w))))) = true := by decide +kernel

/-- **`D = 0` whenever each axis has a single blocker** (four selections, see `OneFailure.ConwayKochen.three_single`). -/
theorem disc_zero {S : Set (Fin 31)} {F u : Fin 3 → Fin 31} (h : IsOneFailure (orthGraph ck) S F) (hu : ∀ i a, a ∈ blockers (orthGraph ck) S (F i) ↔ a = u i) :
    discOf ck (u 0) (u 1) (u 2) = 0 := by
  obtain ⟨s, hs, rfl⟩ := OneFailure.ConwayKochen.listed h
  have M := OneFailure.ConwayKochen.model
  rw [← ckG_eq] at M
  have out : ∀ i, s.testBit (F i) = false := fun i => by
    have := h.out i; exact Bool.eq_false_iff.2 this
  have ad : ∀ i j, i ≠ j → (nb (F i)).testBit (F j) = true := fun i j hij => (M.adj _ _).1 (h.base i j hij)
  have sg : singles nb s (F 0, F 1, F 2) = true := by
    refine (singles_iff M (F := F) ?_).2 fun i a ha b hb => ((hu i a).1 ha).trans ((hu i b).1 hb).symm
    ext v; simp [tset, Fin.exists_fin_succ, eq_comm]
  have mb : ∀ i, u i ∈ bl s (F i) := fun i => by
    have hi := (hu i (u i)).2 rfl
    refine List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩
    rw [Bool.and_eq_true]; exact ⟨hi.1, (M.adj _ _).1 hi.2⟩
  have z := List.all_eq_true.1 zeros s hs
  have z := List.all_eq_true.1 z (F 0) (List.mem_finRange _)
  rw [out, Bool.false_or] at z
  have z := List.all_eq_true.1 z (F 1) (List.mem_finRange _)
  rw [ad 0 1 (by decide), out, Bool.not_true, Bool.false_or, Bool.false_or] at z
  have z := List.all_eq_true.1 z (F 2) (List.mem_finRange _)
  rw [ad 0 2 (by decide), ad 1 2 (by decide), out, sg, Bool.not_true, Bool.false_or, Bool.false_or, Bool.false_or, Bool.false_or] at z
  exact disc_of_zeroD (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 z _ (mb 0)) _ (mb 1)) _ (mb 2))

end IslandField.ConwayKochen
