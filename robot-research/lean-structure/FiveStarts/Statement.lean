import SixStarts.Statement

/-!
# Five starting rays through twelve bases

Only definitions and statements (as `Prop`s).  Source: math-model 034e
(`skeleton-general/034e-five-starts-through-twelve-bases.md`), by another model.  It sharpens 034b (library
`SixStarts`) and 034 (library `SevenStarts`).  Proofs: `Claim.lean` (a small step before a large block),
`Greedy.lean` (the choice of the next ray), `Steps.lean` (right angles per step), `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (different rays, orthogonal) (`lean-rules`);
`BowTies.IsRays x` (nonzero vectors on different lines); `SevenStarts.Built G K v` (`v` is obtained from the set
`K` by repeating: a vertex joined to two different vertices that we have is added); `SevenStarts.RayCritical H T`
(no colouring for the listed bases `T`, one for every vertex when it is dropped with its bases).
-/

open scoped InnerProductSpace

namespace FiveStarts

open TriangleRules SevenStarts

/-- The number of all bases among the rays `x`: sets of three rays that are orthogonal two by two. -/
noncomputable def baseCount {V : Type} (x : V → E) : ℕ := {t : Finset V | (orthGraph x).IsNClique 3 t}.ncard

/-- **The theorem (math-model 034e).**  `x` a finite set of at most 30 rays of real 3-space with at most 12 bases
(all bases are counted, listed or not), `H` a list of right angles among them and `T` a list of bases that is
ray-critical, `B` any base (listed or not).  Then at most **five** further rays, none with a zero coordinate in
the frame `B`, give together with `B` all rays by repeated common perpendiculars. -/
def FiveTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (H : SimpleGraph V) (T : Finset (Finset V)),
    BowTies.IsRays x → H ≤ orthGraph x → RayCritical H T → Fintype.card V ≤ 30 → baseCount x ≤ 12 →
    ∀ B : Finset V, (orthGraph x).IsNClique 3 B → ∃ D : Finset V, D.card ≤ 5 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v

/-- **At most 26 rays**: the same without a condition on the number of bases. -/
def FiveSmall : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (H : SimpleGraph V) (T : Finset (Finset V)),
    BowTies.IsRays x → H ≤ orthGraph x → RayCritical H T → Fintype.card V ≤ 26 →
    ∀ B : Finset V, (orthGraph x).IsNClique 3 B → ∃ D : Finset V, D.card ≤ 5 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v

end FiveStarts
