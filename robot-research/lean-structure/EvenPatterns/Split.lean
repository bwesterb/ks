import EvenPatterns.Tables

/-! # A certificate in several parts: the branches of a node are checked one by one (for one graph with 30 vertices whose certificate needs more than 4 GB in one piece) -/

namespace EvenPatterns

open PathSigns

variable {len B : ℕ} {H Z K : List ℕ}

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

/-- A node with two choices. -/
theorem clause_two {c w : ℕ} {t₁ t₂ t₃ : Tree} {v u₁ u₂ : ℕ × ℕ} (d₁ e₁ d₂ : ℕ) (h : terms len B Z K c w = some [v, u₁, u₂])
    (h₁ : Nat.xor (Nat.xor v.2 u₁.2) 1 = d₁) (h₂ : Nat.xor v.2 u₁.2 = e₁) (h₃ : Nat.xor (Nat.xor v.2 u₂.2) 1 = d₂)
    (a : tree len B t₁ (d₁ :: H) Z K = true) (b : tree len B t₂ (d₂ :: e₁ :: H) Z K = true) : tree len B (.clause c w t₁ t₂ t₃) H Z K = true := by
  subst h₁ h₂ h₃
  simp only [tree, h, differ, agree, force_eq, a, b, Bool.and_self]

/-- A node with three choices. -/
theorem clause_three {c w : ℕ} {t₁ t₂ t₃ : Tree} {v u₁ u₂ u₃ : ℕ × ℕ} (d₁ e₁ d₂ e₂ d₃ : ℕ) (h : terms len B Z K c w = some [v, u₁, u₂, u₃])
    (h₁ : Nat.xor (Nat.xor v.2 u₁.2) 1 = d₁) (h₂ : Nat.xor v.2 u₁.2 = e₁) (h₃ : Nat.xor (Nat.xor v.2 u₂.2) 1 = d₂) (h₄ : Nat.xor v.2 u₂.2 = e₂) (h₅ : Nat.xor (Nat.xor v.2 u₃.2) 1 = d₃)
    (a : tree len B t₁ (d₁ :: H) Z K = true) (b : tree len B t₂ (d₂ :: e₁ :: H) Z K = true) (d : tree len B t₃ (d₃ :: e₂ :: e₁ :: H) Z K = true) :
    tree len B (.clause c w t₁ t₂ t₃) H Z K = true := by
  subst h₁ h₂ h₃ h₄ h₅
  simp only [tree, h, differ, agree, force_eq, a, b, d, Bool.and_self]

/-- A node for a zero. -/
theorem zero_node {i j : ℕ} {s t : Tree} (p : ℕ) (hi : Nat.blt i 32 = true) (hj : Nat.blt j 32 = true) (hp : kD.pk i j = p) (a : tree len B s H (p :: Z) K = true) (b : tree len B t H Z (p :: K) = true) :
    tree len B (.zero i j s t) H Z K = true := by
  subst hp
  simp only [tree, hi, hj, a, b, Bool.and_self]

/-- One graph with one tree. -/
theorem one_tree {n bits : ℕ} {t : Tree} (h : okPad n len bits = true) (a : tree len (2 * bits) t [] [] [] = true) : checkAll n len [bits] [.tree t] = true := by
  simp only [checkAll, check, h, a, Bool.and_self, Bool.and_true]

end EvenPatterns
