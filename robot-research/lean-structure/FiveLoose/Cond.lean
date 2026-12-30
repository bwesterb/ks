import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

/-!
# Conditions on lists of labels, for `decide`
-/

set_option linter.style.setOption false

namespace FiveLoose

/-! ### Conditions on labels, for `decide` -/

def inT (a : ℕ) (t : ℕ × ℕ × ℕ) : Prop := a = t.1 ∨ a = t.2.1 ∨ a = t.2.2
instance (a : ℕ) (t : ℕ × ℕ × ℕ) : Decidable (inT a t) := by unfold inT; infer_instance

/-- The bases of `Y` have their first label in `1 … k`. -/
def isY (k : ℕ) (t : ℕ × ℕ × ℕ) : Prop := 1 ≤ t.1 ∧ t.1 ≤ k
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
instance (k : ℕ) (t : ℕ × ℕ × ℕ) : Decidable (isY k t) := by unfold isY; infer_instance

/-- The list `l` of pairs of joined bases covers all bases but `e₁`, `e₂`, which have the private rays `a`, `b`. -/
def MOK (k : ℕ) (bases : List (ℕ × ℕ × ℕ)) (a b : ℕ) (e₁ e₂ : ℕ × ℕ × ℕ) (l : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) : Prop :=
  e₁ ∈ bases ∧ e₂ ∈ bases ∧ inT a e₁ ∧ inT b e₂ ∧ a ≠ 0 ∧ b ≠ 0 ∧ ¬isY k e₁ ∧ ¬isY k e₂ ∧ (∀ t ∈ bases, isY k t → ¬inT a t ∧ ¬inT b t) ∧
  (∀ p ∈ l, p.1 ∈ bases ∧ p.2 ∈ bases ∧ ∃ c ∈ [p.1.1, p.1.2.1, p.1.2.2], c ≠ 0 ∧ inT c p.2) ∧
  (l.flatMap fun p => [p.1, p.2]).Nodup ∧ (∀ t ∈ bases, t = e₁ ∨ t = e₂ ∨ t ∈ l.flatMap fun p => [p.1, p.2]) ∧
  (∀ t ∈ l.flatMap fun p => [p.1, p.2], t ≠ e₁ ∧ t ≠ e₂) ∧
  ∀ t ∈ bases, ∀ t' ∈ bases, t ≠ t' → ¬inT t.1 t' ∨ ¬inT t.2.1 t' ∨ ¬inT t.2.2 t'
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
instance (k : ℕ) (bases : List (ℕ × ℕ × ℕ)) (a b : ℕ) (e₁ e₂ : ℕ × ℕ × ℕ) (l : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) : Decidable (MOK k bases a b e₁ e₂ l) := by
  unfold MOK; infer_instance

/-- `s`: labels of a tight set of `Y`, `N`: its neighbours except the base `b₁` of the ray `a`; every label of a private ray is `a`, in `R`
or in a base of `N`. -/
def POK (k L0 : ℕ) (bases : List (ℕ × ℕ × ℕ)) (a : ℕ) (b₁ : ℕ × ℕ × ℕ) (s N : List (ℕ × ℕ × ℕ)) (R : List ℕ) : Prop :=
  b₁ ∈ bases ∧ inT 0 b₁ ∧ inT a b₁ ∧ ¬isY k b₁ ∧ a ≠ 0 ∧ (∀ t ∈ bases, isY k t → ¬inT a t) ∧ (∀ t ∈ s, t ∈ bases ∧ isY k t) ∧ s.Nodup ∧
  (∀ t ∈ bases, ∀ t' ∈ bases, t ≠ t' → ¬inT t.1 t' ∨ ¬inT t.2.1 t' ∨ ¬inT t.2.2 t') ∧
  (∀ t ∈ bases, ¬isY k t → t ≠ b₁ → (∃ t' ∈ s, ∃ c ∈ [t'.1, t'.2.1, t'.2.2], c ≠ 0 ∧ inT c t) → t ∈ N) ∧ N.length ≤ s.length ∧
  (∀ t ∈ N, t ∈ bases ∧ ¬isY k t ∧ t ≠ b₁ ∧ ∃ t' ∈ s, ∃ c ∈ [t'.1, t'.2.1, t'.2.2], c ≠ 0 ∧ inT c t) ∧ R.Nodup ∧
  ∀ r < L0, r ≠ 0 → (∃ t ∈ bases, ¬isY k t ∧ inT r t) → (∀ t ∈ bases, isY k t → ¬inT r t) → r = a ∨ r ∈ R ∨ ∃ t ∈ N, inT r t
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
instance (k L0 : ℕ) (bases : List (ℕ × ℕ × ℕ)) (a : ℕ) (b₁ : ℕ × ℕ × ℕ) (s N : List (ℕ × ℕ × ℕ)) (R : List ℕ) : Decidable (POK k L0 bases a b₁ s N R) := by
  unfold POK; infer_instance

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem perm_tab : ∀ a < 5, ∀ b < 5, ∀ c < 5, ∀ d < 5, ∀ e < 5, 2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d + 2 ^ e = 31 →
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by decide +kernel

end FiveLoose
