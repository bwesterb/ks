import TwelveEquality.Sound

/-!
# Refutations as chains of clauses
-/

namespace TwelveEquality

open TwelveInterior (Inst AllFalse step step_sound clause_of oc)

/-- A refutation: if `f F = true`, the literals in `F` are not all false (in no `World` of the instance). -/
structure Pf (I : Inst) where
  f : ℕ → Bool
  ok : ∀ p, World (oc I.C) p → ¬Known p → ∀ F, f F = true → ¬AllFalse I.n (I.H p) F

/-- The end of a chain. -/
def Pf.stop (I : Inst) : Pf I := ⟨fun _ => false, fun _ _ _ _ h => absurd h (by simp)⟩

theorem use_ok {I : Inst} {n B A : ℕ} (hn : I.n = n) (hB : 2 ^ n = B) (hA : Val I A) (q : Pf I) :
    ∀ p, World (oc I.C) p → ¬Known p → ∀ F, step n B A q.f F = true → ¬AllFalse I.n (I.H p) F :=
  fun p hp hk F h => by subst hn hB; exact step_sound (hA p hp hk) (q.ok p hp hk) h

/-- **One link**: use the valid clause `A`, then go on. -/
def Pf.use {I : Inst} (n B A : ℕ) (hn : I.n = n) (hB : 2 ^ n = B) (hA : Val I A) (q : Pf I) : Pf I :=
  ⟨step n B A q.f, use_ok hn hB hA q⟩

/-- A chain that starts with the negation of `A` proves `A`. -/
theorem Pf.val {I : Inst} (A : ℕ) (q : Pf I) (h : q.f A = true) : Val I A :=
  fun p hp hk => clause_of (q.ok p hp hk A h)

/-- The empty clause: every such world is one of the two systems. -/
theorem Pf.none {I : Inst} (q : Pf I) (h : q.f 0 = true) (p : ℕ → ℝ × ℝ) :
    World (oc I.C) p → Known p :=
  fun hp => by_contra fun hk => q.ok p hp hk 0 h fun l hl => by simp at hl

end TwelveEquality
