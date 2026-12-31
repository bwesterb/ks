import OnePair.Main
import TwoZeros.Main
import OneCut.Examples

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide TwoZeros

namespace OnePair.Examples

/-! ### The exception at 17 -/

/-- The label 20, the vector `(-√2, -√2, 3)`, has 17 active rays. -/
theorem active_17 : (active (upto 21) 20).ncard = 17 := by
  have e : active (upto 21) 20 = ((Finset.univ.filter fun i : Fin 21 => i ≠ 20 ∧ i ≠ 17 ∧ i ≠ 18 ∧ i ≠ 19 : Finset (Fin 21)) :
      Set (Fin 21)) := by
    ext w
    simp only [active, Set.mem_ofPred_eq, with_perpendicular.2.1 w, Finset.coe_filter, Finset.mem_univ, true_and]
    tauto
  rw [e, Set.ncard_coe_finset]; decide +kernel

theorem two_17_18 : Two (upto 21) 20 17 18 := by
  have o : ∀ i j : Fin 21, Orth (upto 21) i j ↔ at21 i j = true := fun i j => orth_iff i.2 j.2
  refine ⟨(o _ _).2 ?_, (o _ _).2 ?_, ?_, fun h => absurd ((o _ _).1 h) ?_⟩ <;> decide +kernel

/-- **The exception at 17 is attained** (051c with one ray more): 21 rays with a forced 0 and exactly 17 active rays, in which
two horizontal rays, not at a right angle, forbid 00.  So "at most one" cannot be replaced by "none". -/
theorem attained : IsRays (upto 21) ∧ FifteenActive.Forced (upto 21) 20 ∧ (active (upto 21) 20).ncard = 17 ∧
    Two (upto 21) 20 17 18 ∧ ForbidsZeroZero (upto 21) 17 18 :=
  ⟨with_perpendicular.1, with_perpendicular.2.2.1, active_17, two_17_18, with_perpendicular.2.2.2.1⟩

theorem none_false_at_17 : ¬∀ (Y : Type) [Fintype Y] (y : Y → E) (v : Y), IsRays y → FifteenActive.Forced y v →
    (active y v).ncard ≤ 17 → ∀ h k, Two y v h k → ¬ForbidsZeroZero y h k := fun H =>
  H _ _ _ attained.1 attained.2.1 active_17.le _ _ two_17_18 attained.2.2.2.2

/-- **"Not at a right angle" is needed**: horizontal rays at a right angle always forbid 00. -/
theorem orth_forbid {Y : Type} {y : Y → E} {v h k : Y} (hf : FifteenActive.Forced y v) (h1 : Orth y v h) (h2 : Orth y v k)
    (h3 : Orth y h k) : ForbidsZeroZero y h k := by
  intro c hc
  obtain ⟨i, hi⟩ := hc.meets ![v, h, k] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | exact h1
      | exact h2
      | exact h3
      | exact orth_symm h1
      | exact orth_symm h2
      | exact orth_symm h3) fun _ => trivial
  fin_cases i
  exacts [absurd hi (hf c hc), Or.inl hi, Or.inr hi]

/-! ### The component theorem is about something -/

/-- There is a ray-critical system with at most 31 rays: with the searches it has a component with 18 rays at every ray. -/
theorem exists_component (h : FifteenActive.Enumeration) (h16 : SeventeenActive.OnlyOne16) (h17 : PairsAt17) :
    ∃ (V : Type) (_ : Fintype V) (x : V → E), RayCritical x ∧ Fintype.card V ≤ 31 ∧
      ∀ v, ∃ K : (outside x v).ConnectedComponent, 18 ≤ (part K).ncard := by
  obtain ⟨V, i, x, hx, hn, -⟩ := OneCut.Examples.exists_critical
  refine ⟨V, i, x, hx, hn, fun v => ?_⟩
  obtain ⟨K, -, h2, -⟩ := eighteen_component h h16 h17 hx hn v
  exact ⟨K, h2⟩

/-! ### The second sign test is needed for eight points -/

/-- Eight points with the labels `a, b, c, c', b', c', b', a'` = 1, 3, 5, 6, 4, 6, 4, 2 (mates 1-2, 3-4, 5-6). -/
def rows8 : Fin 8 → ℕ := ![24, 160, 192, 49, 73, 138, 148, 102]
def lab8 : Fin 8 → ℕ := ![1, 3, 5, 6, 4, 6, 4, 2]
def g8 : SimpleGraph (Fin 8) where
  Adj i j := Nat.testBit (rows8 i) j = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel g8.Adj := fun i j => inferInstanceAs (Decidable (Nat.testBit (rows8 i) j = true))
def mates8 : Finset (ℕ × ℕ) := {(1, 2), (2, 1), (3, 4), (4, 3), (5, 6), (6, 5)}
/-- Four of the eight choices. -/
def bad8 : Finset (Finset ℕ) := {{1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

def solves8 (S : Finset ℕ) (I : Finset (Fin 8)) : Bool :=
  decide (∀ a ∈ I, ∀ b ∈ I, ¬g8.Adj a b) && decide (∀ a ∈ I, lab8 a ∉ S) &&
  decide (∀ a b d, g8.Adj a b ∧ g8.Adj b d ∧ g8.Adj a d → a ∈ I ∨ b ∈ I ∨ d ∈ I) &&
  decide (∀ a b, g8.Adj a b ∧ lab8 a = lab8 b ∧ lab8 a ∉ S → a ∈ I ∨ b ∈ I)
theorem unsolved8 : ∀ S ∈ bad8, ∀ I ∈ (Finset.univ : Finset (Fin 8)).powerset, solves8 S I = false := by decide +kernel

/-- **Without the sign test the small side fails**: a graph with eight points without a square, with all other rules of a
labelled board, and four bad choices, so that no label, and no two labels that are not mates, meet all bad choices. -/
theorem sign_needed : NoSquare g8 ∧ (∀ a b d, a ≠ b → lab8 a = lab8 b → g8.Adj a d → ¬g8.Adj b d) ∧
    (∀ a b, g8.Adj a b → (lab8 a, lab8 b) ∉ mates8) ∧
    (∀ S ∈ bad8, (∀ q ∈ mates8, q.1 ∈ S ↔ q.2 ∉ S) ∧ ¬∃ I, Solv g8 lab8 (S : Set ℕ) I) ∧
    ∀ i ∈ Finset.Icc 1 6, ∀ j ∈ Finset.Icc 1 6, (i, j) ∉ mates8 → ∃ S ∈ bad8, i ∉ S ∧ j ∉ S := by
  classical
  refine ⟨by unfold NoSquare; decide +kernel, by decide +kernel, by decide +kernel, fun S hS => ⟨by revert S; decide +kernel, ?_⟩,
    by decide +kernel⟩
  rintro ⟨I, hI⟩
  have pos : ∀ a, lab8 a ≠ 0 := by decide +kernel
  have m : ∀ a, a ∈ I.toFinset ↔ a ∈ I := fun a => Set.mem_toFinset
  refine absurd (unsolved8 S hS I.toFinset (Finset.mem_powerset.2 (Finset.subset_univ _))) ?_
  rw [Bool.not_eq_false, solves8]
  simp only [Bool.and_eq_true, decide_eq_true_eq, m]
  exact ⟨⟨⟨hI.indep, fun a ha h => hI.free a ha (pos a) h⟩, fun a b d h => hI.tri a b d h.1 h.2.1 h.2.2⟩,
    fun a b h => hI.pair a b ⟨h.1, h.2.1, pos a⟩ h.2.2⟩

/-- The 692 listed directions (`num/facts.py`: 273 pairs at a right angle, 27 of them with a common old neighbour). -/
theorem outs_length : SeventeenActive.outs.length = 692 := by decide +kernel

end OnePair.Examples
