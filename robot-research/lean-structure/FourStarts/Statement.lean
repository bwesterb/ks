import FiveStarts.Statement

/-!
# Four starting rays with eleven bases on 29 or 30 rays

Only definitions and statements (as `Prop`s).  Source: math-model 034f
(`skeleton-general/034f-four-starts-at-eleven-bases.md`), by another model.  It sharpens 034e (library `FiveStarts`)
for the pairs (29 rays, 11 bases) and (30 rays, 11 bases).  Proofs: `Check.lean`, `Sound.lean`, `Facts.lean`,
`Data.lean`, `ListsA.lean`, …, `Table.lean` (graphs on at most 15 vertices), `Steps.lean` (one greedy step),
`Count.lean` (right angles in five steps), `Charge.lean` (areas), `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (different rays, orthogonal) (`lean-rules`);
`BowTies.IsRays x` (nonzero vectors on different lines); `SevenStarts.Built G K v` (`v` is obtained from the set
`K` by repeating: a vertex joined to two different vertices that we have is added); `SevenStarts.RayCritical H T`
(no colouring for the listed bases `T`, one for every vertex when it is dropped with its bases);
`FiveStarts.baseCount x` (the number of all sets of three rays that are orthogonal two by two).
-/

open scoped InnerProductSpace

namespace FourStarts

open TriangleRules SevenStarts

/-- **The theorem (math-model 034f).**  `x` a set of exactly 29 or 30 rays of real 3-space with exactly 11 bases
(all bases are counted, listed or not), `H` a list of right angles among them and `T` a list of bases that is
ray-critical, `B` any base (listed or not).  Then at most **four** further rays, none with a zero coordinate in
the frame `B`, give together with `B` all rays by repeated common perpendiculars. -/
def FourTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (H : SimpleGraph V) (T : Finset (Finset V)),
    BowTies.IsRays x → H ≤ orthGraph x → RayCritical H T → Fintype.card V = 29 ∨ Fintype.card V = 30 →
    FiveStarts.baseCount x = 11 →
    ∀ B : Finset V, (orthGraph x).IsNClique 3 B → ∃ D : Finset V, D.card ≤ 4 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v

end FourStarts
