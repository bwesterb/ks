import TenDetermine.Statement

/-! # A checker for: every set that meets every base reaches the rays of a given set -/

open TriangleRules LinearRelations SevenPairs

namespace TenDetermine

/-- A proof by cases: `step v a b t`: the ray `v` is at a right angle to `a` and `b`, which are there, so it is added; `base a b c ..`: one of the
rays of the base `a, b, c` is there. -/
inductive Tree
  | leaf
  | step (v a b : ℕ) (t : Tree)
  | base (a b c : ℕ) (ta tb tc : Tree)

/-- `t` proves that the rays `goal` are reached from the rays `S` (both as bits); `g` gives the neighbours of a ray (as bits). -/
def Tree.ok (n : ℕ) (g : ℕ → ℕ) (goal : ℕ) : Tree → ℕ → Bool
  | .leaf, S => Nat.beq (goal &&& S) goal
  | .step v a b t, S => Nat.blt v n && Nat.blt a n && Nat.blt b n && !Nat.beq a b && S.testBit a && S.testBit b && (g v).testBit a &&
      (g v).testBit b && t.ok n g goal (S ||| 1 <<< v)
  | .base a b c ta tb tc, S => Nat.blt a n && Nat.blt b n && Nat.blt c n && (g a).testBit b && (g a).testBit c && (g b).testBit c &&
      ta.ok n g goal (S ||| 1 <<< a) && tb.ok n g goal (S ||| 1 <<< b) && tc.ok n g goal (S ||| 1 <<< c)

theorem testBit_add (S v i : ℕ) : (S ||| 1 <<< v).testBit i = true ↔ S.testBit i = true ∨ i = v := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp only [decide_eq_true_eq]
  exact or_congr_right eq_comm

variable {n : ℕ} {x : Fin n → E} {g : ℕ → ℕ}

/-- **The checker is correct.**  `M` says that the starting set meets every base (needed for `base` only). -/
theorem Tree.sound (hg : ∀ i j : Fin n, (g i).testBit j = true → (orthGraph x).Adj i j) {goal : ℕ} {Y : Set (Fin n)} (hY : MeetsBases x Y) :
    ∀ (t : Tree) (S : ℕ), t.ok n g goal S = true → (∀ i : Fin n, S.testBit i = true → i ∈ reached x Y) →
      ∀ i : Fin n, goal.testBit i = true → i ∈ reached x Y
  | .leaf, S, h, hS => fun i hi => hS i (by
      have := congrArg (fun k => k.testBit i) (Nat.eq_of_beq_eq_true h)
      simp only [Nat.testBit_and, hi, Bool.true_and] at this
      exact this)
  | .step v a b t, S, h, hS => by
      simp only [Tree.ok, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv, ha⟩, hb⟩, hab⟩, sa⟩, sb⟩, ga⟩, gb⟩, ht⟩ := h
      refine Tree.sound hg hY t _ ht fun i hi => ?_
      rcases (testBit_add S v i).1 hi with h | h
      · exact hS i h
      · obtain rfl : i = ⟨v, hv⟩ := Fin.ext h
        exact .perp _ ⟨a, ha⟩ ⟨b, hb⟩ (hS ⟨a, ha⟩ sa) (hS ⟨b, hb⟩ sb) (fun e => by
          rw [show a = b from congrArg Fin.val e, Nat.beq_refl] at hab; exact absurd hab (by decide)) (hg _ ⟨a, ha⟩ ga) (hg _ ⟨b, hb⟩ gb)
  | .base a b c ta tb tc, S, h, hS => by
      simp only [Tree.ok, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, g1⟩, g2⟩, g3⟩, h1⟩, h2⟩, h3⟩ := h
      have go : ∀ (v : Fin n) (t : Tree), t.ok n g goal (S ||| 1 <<< v.1) = true → (t.ok n g goal (S ||| 1 <<< v.1) = true →
          (∀ i : Fin n, (S ||| 1 <<< v.1).testBit i = true → i ∈ reached x Y) → ∀ i : Fin n, goal.testBit i = true → i ∈ reached x Y) →
          v ∈ Y → ∀ i : Fin n, goal.testBit i = true → i ∈ reached x Y := fun v t ht ih hv => ih ht fun i hi => by
        rcases (testBit_add S v i).1 hi with h | h
        · exact hS i h
        · obtain rfl : i = v := Fin.ext h
          exact .start _ hv
      rcases hY ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ (hg _ _ g1) (hg _ _ g2) (hg _ _ g3) with h | h | h
      · exact go ⟨a, ha⟩ ta h1 (Tree.sound hg hY ta _) h
      · exact go ⟨b, hb⟩ tb h2 (Tree.sound hg hY tb _) h
      · exact go ⟨c, hc⟩ tc h3 (Tree.sound hg hY tc _) h

end TenDetermine
