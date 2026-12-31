import TouchingIslands.Main
import OddRings.Main

/-!
# Returning to the starting island: definitions (math-model 038c)

Definitions only; theorems in `Main.lean`, controls in `Examples.lean`.
Source: `islands/038c-rings-of-exchanges.md`.

From `TouchingIslands` (038b): `Sys G T`: a graph without a four-cycle and a finite list `T` of triangles without a colouring;
`SingleFailure G T S F`: `S` has no two joined members, consists of vertices in bases, and misses exactly the base `F`; `mult T v`: the number of
bases through `v`; `RaySystem x T`: rays on different lines and a finite list of bases without a colouring; `ray x v`: the unit representative;
`openCaps x S`, `border P`; `IsIsland x T P S F`.
Time and places on the ring are counted modulo `m` (`ZMod m`).
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake TouchingIslands

namespace RingsOfTransfers

section Graph
variable {V : Type}

/-- **A closed walk of `m ≥ 3` transfers**: at time `k` the selection `S k` misses exactly the base `F k`; from `k` to `k+1` one selected vertex is
exchanged for another one; no missed base is repeated.  (`k` runs modulo `m`, so the selection after `m` steps is the first one.) -/
structure ClosedWalk (G : SimpleGraph V) (T : Finset (Finset V)) (m : ℕ) (S : ZMod m → Set V) (F : ZMod m → Finset V) : Prop where
  three : 3 ≤ m
  single : ∀ k, SingleFailure G T (S k) (F k)
  step : ∀ k, ∃ u ∈ S k, ∃ y, y ∉ S k ∧ S (k + 1) = insert y (S k \ {u})
  inj : Function.Injective F

/-- **The ring of a closed walk**: vertices `r i` and `w i`, `i` modulo `m`. -/
structure IsRingOf (G : SimpleGraph V) (T : Finset (Finset V)) (m : ℕ) (S : ZMod m → Set V) (F : ZMod m → Finset V) (r w : ZMod m → V) :
    Prop where
  odd : Odd m
  five : 5 ≤ m
  inj : Function.Injective r
  /-- an induced cycle: joined iff consecutive -/
  adj : ∀ i j, G.Adj (r i) (r j) ↔ j = i + 1 ∨ i = j + 1
  mult : ∀ i, mult T (r i) = 2
  /-- the base missed at time `k` lies at the place `-2k`: the failure moves by two steps around the ring -/
  missed : ∀ k, F k = {r (-2 * k), r (-2 * k + 1), w (-2 * k)}
  /-- the selection on the ring at time `k`: `r (i+2), r (i+4), …, r (i+2h)` with `i = -2k`, `m = 2h+1` -/
  window : ∀ k i, r i ∈ S k ↔ ∃ s : ℕ, s < (m - 1) / 2 ∧ i = -2 * k + 2 + 2 * s
  /-- the third members are never selected and do not lie on the ring -/
  out : ∀ i k, w i ∉ S k
  off : ∀ i j, w i ≠ r j
  /-- everything selected outside the ring is selected all the time -/
  fixed : ∀ k v, v ∈ S k → (∀ i, v ≠ r i) → ∀ k', v ∈ S k'

/-- The vertices that are selected all the time. -/
def fixedSet {m : ℕ} (S : ZMod m → Set V) : Set V := {v | ∀ k, v ∈ S k}

end Graph

section Space
variable {V : Type}

/-- **A closed walk through islands**: at every time the open caps of the selection meet.  Consecutive islands need not touch. -/
structure IslandWalk (x : V → E) (T : Finset (Finset V)) (m : ℕ) (S : ZMod m → Set V) (F : ZMod m → Finset V) : Prop where
  walk : ClosedWalk (orthGraph x) T m S F
  island : ∀ k, (openCaps x (S k)).Nonempty

/-- Representatives `e i` (`= ±ray (r i)`) of the rays of a ring with all products of nonconsecutive ones positive. -/
structure PositiveRing (x : V → E) (m : ℕ) (r : ZMod m → V) (e : ZMod m → E) : Prop where
  rep : ∀ i, e i = ray x (r i) ∨ e i = -ray x (r i)
  next : ∀ i, ⟪e i, e (i + 1)⟫_ℝ = 0
  pos : ∀ i j, j ≠ i + 1 → i ≠ j + 1 → 0 < ⟪e i, e j⟫_ℝ

/-- The turn at the place `i`: the angle between the two neighbours. -/
noncomputable def turnAt {m : ℕ} (e : ZMod m → E) (i : ZMod m) : ℝ := Real.arccos ⟪e (i - 1), e (i + 1)⟫_ℝ

end Space
end RingsOfTransfers
