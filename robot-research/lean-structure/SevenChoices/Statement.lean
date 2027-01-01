import NoSharedExtra.Statement

/-! # Seven independent rays that meet twelve of thirteen bases (math-model 097i): statements

From other libraries: `LooseFull.Flat x`: 29 rays without a colouring, exactly thirteen bases, every ray in one or two of them; `bases G`: ALL bases; `mul G v`: the number of bases
through `v`; `bg G`: the graph of the bases, joined if they share a ray; `NoFull x`: no base has all its rays in two bases; `IsMatching x M`: the rays of `M` are in two bases each and no
two of them in a common base.  A ray is ordinary if it is in two bases, private if it is in one. -/

open Classical TriangleRules
open TwoThreefold (bases mul)
open OneCut (RayCritical)
open LooseFull (Bas bg Flat)
open InternalRays (NoFull)
open NoSharedExtra (IsMatching)

namespace SevenChoices

variable {V : Type} [Fintype V] (x : V → E)

/-- The base `B` is missed by `M`: a vacancy. -/
def Vacant (M B : Finset V) : Prop := B ∈ bases (orthGraph x) ∧ ∀ v ∈ M, v ∉ B

/-- **The clauses of section 2**: for five ordinary rays, no two in a common base, two different vacancies and a private ray in each, at least two of the seven rays are at a right angle. -/
def Clauses : Prop := ∀ M : Finset V, IsMatching x M → M.card = 5 → ∀ A B, Vacant x M A → Vacant x M B → A ≠ B → ∀ p ∈ A, ∀ q ∈ B, mul (orthGraph x) p = 1 → mul (orthGraph x) q = 1 →
  ∃ v ∈ insert p (insert q M), ∃ w ∈ insert p (insert q M), (orthGraph x).Adj v w

/-- **What the search is about**: a ray-critical family on one of the fifteen patterns without a full base, with three odd components and matching number five; no extra pair of ordinary
rays; and the clauses. -/
structure Setup : Prop where
  crit : RayCritical x
  flat : Flat x
  no_full : NoFull x
  ordinary : ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 → (orthGraph x).Adj u v → ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t
  three_odd : Nat.card {c : (bg (orthGraph x)).ConnectedComponent // Nat.card c.supp % 2 = 1} = 3
  at_most : ∀ M : Finset V, IsMatching x M → M.card ≤ 5
  clauses : Clauses x

/-- **The fifteen rows of the table**: no candidate.  (That the search covers all such families is part of the hypothesis.) -/
def Run : Prop := ∀ {V : Type} [Fintype V] (x : V → E), ¬Setup x

/-- **The choice of the theorem**: five ordinary rays `M` and two private rays `p`, `q`, independent, and exactly twelve bases are met. -/
structure FiveTwo (M : Finset V) (p q : V) : Prop where
  five : M.card = 5
  ordinary : ∀ v ∈ M, mul (orthGraph x) v = 2
  privates : p ≠ q ∧ mul (orthGraph x) p = 1 ∧ mul (orthGraph x) q = 1
  indep : ∀ v ∈ insert p (insert q M), ∀ w ∈ insert p (insert q M), ¬(orthGraph x).Adj v w
  meets : ((bases (orthGraph x)).filter fun t => ∃ v ∈ insert p (insert q M), v ∈ t).card = 12

/-- **The theorem of 097i.** -/
def Exists : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → NoFull x → ∃ M p q, FiveTwo x M p q

/-- **Available** for `M`: a private ray in a vacancy, at a right angle to no ray of `M`. -/
def Available (M : Finset V) (p : V) : Prop := mul (orthGraph x) p = 1 ∧ (∃ A, Vacant x M A ∧ p ∈ A) ∧ ∀ v ∈ M, ¬(orthGraph x).Adj p v

/-- **Section 1**: if there is no such choice, then for every matching `M` of five all available rays are in one vacancy, or there are exactly two, in different vacancies and at a right
angle. -/
def Dichotomy : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → NoFull x → (¬∃ M p q, FiveTwo x M p q) → ∀ M : Finset V, IsMatching x M → M.card = 5 →
  ((bases (orthGraph x)).filter fun B => Vacant x M B).card = 3 ∧
  ((∃ A, Vacant x M A ∧ ∀ p, Available x M p → p ∈ A) ∨
    ∃ p q A B, Vacant x M A ∧ Vacant x M B ∧ A ≠ B ∧ p ∈ A ∧ q ∈ B ∧ (orthGraph x).Adj p q ∧ ∀ r, Available x M r ↔ r = p ∨ r = q)

/-- **Between disjoint bases there is at most one right angle.** -/
def OnePair : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ A ∈ bases (orthGraph x), ∀ B ∈ bases (orthGraph x), Disjoint A B →
  ∀ p ∈ A, ∀ p' ∈ A, ∀ q ∈ B, ∀ q' ∈ B, (orthGraph x).Adj p q → (orthGraph x).Adj p' q' → p = p' ∧ q = q'

end SevenChoices
