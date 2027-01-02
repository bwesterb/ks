import ThreeRepeats.Main

/-!
# Which ordinary pairs extend at twenty-nine? (math-model 107zb, with the exception of 107za): statements

`Nine G B`, `nm`, `sz`, `av`, `rep`, `times`: M632 (107w); `Repair`: M630; `Input`: the input of the runs of 090g (M633); `FiveRepeats.Centre B M t`: all three rays of `t` are repeated available rays. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open FewMarksPair (Compatible marks)
open FewMarksThirty (times Repair)
open FourMarksNine NineInPaths FiveRepeats

namespace OrdinaryPairsExtend

/-- The nine available lists of 107za, section 1. -/
def lists : Fin 9 → Finset (Fin 18) := ![{0}, {1, 2}, {3, 4}, {5, 6}, {9, 12, 14}, {7, 8, 9}, {10, 11, 12}, {13, 14, 17}, {15, 16, 17}]

/-- The 34 right angles among the eighteen available rays (Yu-Oh, the pentagon 2, 6, 4, 15, 16, and the five contacts between them). -/
def contacts : Finset (Fin 18 × Fin 18) := {(0, 8), (0, 11), (0, 17), (1, 2), (1, 8), (1, 10), (1, 13), (2, 6), (2, 16), (3, 4), (3, 7), (3, 11), (3, 13), (4, 6), (4, 15), (5, 6), (5, 7), (5, 10), (5, 17), (7, 8), (7, 9), (8, 9), (9, 12), (9, 14), (10, 11), (10, 12), (11, 12), (12, 14), (13, 14), (13, 17), (14, 17), (15, 16), (15, 17), (16, 17)}

section
variable {V : Type} [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V)

/-- **The exception**: the available lists and all right angles between available rays are those of 107za, section 1. -/
def Exceptional : Prop := ∃ (r : Fin 18 → V) (l : Fin 9 → Finset V), Function.Injective r ∧ Function.Injective l ∧ univ.image l = B ∧ (∀ j, {v ∈ l j | v ∉ M} = (lists j).image r) ∧
  ∀ a b, a < b → ((orthGraph x).Adj (r a) (r b) ↔ (a, b) ∈ contacts)

/-- Two repeated available rays at a right angle are in a common list. -/
def Tight : Prop := ∀ a ∈ rep B M, ∀ b ∈ rep B M, (orthGraph x).Adj a b → ∃ t ∈ B, a ∈ t ∧ b ∈ t

end

/-- **The 102 runs of section 3**: eighteen available rays, four of them repeated, a list of three repeated rays, and no right angle between repeated rays outside the lists: only the exception.  (That the shapes with arms 1,1,1 and 1,1,2
are all is part of the hypothesis, and so is the identification of the recorded diagram, 107za section 2.) -/
def Runs : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V), Input x B M → #(av B M) = 18 → #(rep B M) = 4 → Tight x B M → (∃ t, Centre B M t) → Exceptional x B M

/-- **107za, sections 3 and 4**: no uncolourable family on at most thirty rays with thirteen bases has two compatible choices that miss nine bases with exactly these available lists and contacts. -/
def ExceptionColours : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → #(bases (orthGraph x)) = 13 → ∀ u v, u ≠ v → ¬(orthGraph x).Adj u v → #(missed (orthGraph x) u v) = 9 →
  ¬Exceptional x (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}

/-- **The lemma of section 1**: nine lists with at most five marks, four repeated rays: an independent choice meets eight of them, unless there are five marks and the lists are the exception. -/
def FourRepeats : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, Nine (orthGraph x) B → nm B M ≤ 5 → (∀ v, v ∉ M → times B v ≤ 2) → #(rep B M) = 4 → Tight x B M →
  Repair (orthGraph x) B M ∨ nm B M = 5 ∧ Exceptional x B M

/-- **The theorem**: in a flat uncolourable family (29 rays, thirteen bases) EVERY compatible pair of ordinary rays with at most five marks is part of an independent set that meets twelve bases. -/
def EveryPair : Prop := ∀ (V : Type) [Fintype V] (x : V → E), LooseFull.Flat x → ∀ u v, Compatible (orthGraph x) u v → marks (orthGraph x) u v ≤ 5 →
  ∃ I : Set V, u ∈ I ∧ v ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ 12 ≤ #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ I}

end OrdinaryPairsExtend
