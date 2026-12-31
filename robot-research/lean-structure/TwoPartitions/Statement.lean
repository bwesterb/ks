import EvenBases.Statement

/-!
# Two partitions into bases: definitions and statements (math-model 057zzat, 057zzas, 057zzau section 4)

Definitions and statements (as `Prop`s) only.  Theorems: `Sizes.lean` (one rotation for each size but ten), `Place.lean` (three placements of 30 rays), `Exclude.lean` (four candidates without a
placement), `Counts.lean` (colourings), `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles between the rays
`x v`); `RealRays x`: nonzero vectors on different lines.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)

namespace TwoPartitions

section
variable {V : Type} [DecidableEq V]

/-- **A partition into bases**: members are triples of rays at right angles, and every ray is in exactly one member. -/
structure IsPartition (G : SimpleGraph V) (P : Finset (Finset V)) : Prop where
  base : ∀ t ∈ P, G.IsNClique 3 t
  once : ∀ v, ∃! t, t ∈ P ∧ v ∈ t

/-- **The dual graph** of a list of bases: one vertex for each base, joined if they have a common ray. -/
def dual (B : Finset (Finset V)) : SimpleGraph B where
  Adj s t := s ≠ t ∧ ∃ v, v ∈ s.1 ∧ v ∈ t.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ k => ⟨k.2, k.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The incidence row of a triple over `K`. -/
def row (K : Type) [Field K] (t : Finset V) : V → K := fun v => if v ∈ t then 1 else 0

/-- **All that 057zzat says about one size `m`**: `3m` rays with two disjoint partitions `P`, `Q`; no right angles and no bases besides those of `P` and `Q`; no other partition; connected dual;
rank `2m - 1` over every field; a proper three-colouring. -/
structure Exact [Fintype V] (x : V → E) (m : ℕ) (P Q : Finset (Finset V)) : Prop where
  rays : RealRays x
  card : Fintype.card V = 3 * m
  first : IsPartition (orthGraph x) P
  second : IsPartition (orthGraph x) Q
  disjoint : Disjoint P Q
  sizes : P.card = m ∧ Q.card = m
  angles : (orthGraph x).edgeSet.ncard = 6 * m
  bases : ∀ t, (orthGraph x).IsNClique 3 t ↔ t ∈ P ∪ Q
  only : ∀ R, IsPartition (orthGraph x) R → R = P ∨ R = Q
  connected : (dual (P ∪ Q)).Connected
  rank : ∀ (K : Type) [Field K], Module.finrank K (Submodule.span K (Set.range fun t : (P ∪ Q : Finset (Finset V)) => row K t.1)) = 2 * m - 1
  colouring : ∃ col : V → Fin 3, ∀ v w, (orthGraph x).Adj v w → col v ≠ col w

end

/-- **057zzat**: every size `m = 9` and `m ≥ 11`, by one rotation. -/
def AllSizes : Prop := ∀ m : ℕ, m = 9 ∨ 11 ≤ m → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (x : V → E) (P Q : Finset (Finset V)), Exact x m P Q

/-- `3m` real rays have two different partitions into bases. -/
def TwoWays (m : ℕ) : Prop := ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (x : V → E) (P Q : Finset (Finset V)),
  RealRays x ∧ Fintype.card V = 3 * m ∧ IsPartition (orthGraph x) P ∧ IsPartition (orthGraph x) Q ∧ P ≠ Q

/-! ### Thirty rays -/

/-- **The six candidates** of 057zzas, section 1: `six k s i` is the base `i` of the partition `s` (rays 0 to 29).  The text counts them from 1; the patterns I, II, III are `k = 2, 4, 5`. -/
def six : Fin 6 → Fin 2 → Fin 10 → Fin 3 → Fin 30 :=
  ![![![![0, 1, 2], ![3, 9, 12], ![4, 14, 16], ![5, 10, 15], ![6, 13, 18], ![7, 11, 19], ![8, 17, 20], ![21, 22, 23], ![24, 25, 26], ![27, 28, 29]],
      ![![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![9, 10, 11], ![12, 13, 21], ![14, 15, 24], ![16, 17, 27], ![18, 25, 28], ![19, 22, 29], ![20, 23, 26]]],
    ![![![0, 1, 2], ![3, 9, 11], ![4, 14, 16], ![5, 10, 15], ![6, 12, 18], ![7, 13, 19], ![8, 17, 20], ![21, 22, 23], ![24, 25, 26], ![27, 28, 29]],
      ![![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![9, 10, 21], ![11, 12, 13], ![14, 15, 24], ![16, 17, 27], ![18, 25, 28], ![19, 22, 29], ![20, 23, 26]]],
    ![![![0, 1, 2], ![3, 9, 11], ![4, 14, 16], ![5, 10, 15], ![6, 12, 17], ![7, 13, 19], ![8, 18, 20], ![21, 22, 23], ![24, 25, 26], ![27, 28, 29]],
      ![![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![9, 10, 21], ![11, 12, 13], ![14, 15, 24], ![16, 22, 27], ![17, 18, 28], ![19, 25, 29], ![20, 23, 26]]],
    ![![![0, 1, 2], ![3, 9, 11], ![4, 13, 15], ![5, 10, 14], ![6, 12, 17], ![7, 16, 19], ![8, 18, 20], ![21, 22, 23], ![24, 25, 26], ![27, 28, 29]],
      ![![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![9, 10, 21], ![11, 12, 24], ![13, 14, 27], ![15, 16, 25], ![17, 18, 28], ![19, 22, 29], ![20, 23, 26]]],
    ![![![0, 1, 2], ![3, 9, 11], ![4, 13, 15], ![5, 10, 14], ![6, 17, 19], ![7, 12, 18], ![8, 16, 20], ![21, 22, 23], ![24, 25, 26], ![27, 28, 29]],
      ![![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![9, 10, 21], ![11, 12, 24], ![13, 14, 27], ![15, 16, 25], ![17, 18, 28], ![19, 22, 26], ![20, 23, 29]]],
    ![![![0, 1, 2], ![3, 9, 11], ![4, 13, 15], ![5, 10, 17], ![6, 14, 19], ![7, 12, 18], ![8, 16, 20], ![21, 22, 27], ![23, 24, 28], ![25, 26, 29]],
      ![![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![9, 10, 21], ![11, 12, 23], ![13, 14, 22], ![15, 16, 25], ![17, 18, 26], ![19, 20, 24], ![27, 28, 29]]]]

/-- The last candidate of 057zzau, section 4 (the dual is not bipartite). -/
def lastOne : Fin 20 → Fin 3 → Fin 30 := ![![0, 1, 2], ![0, 3, 4], ![1, 5, 7], ![2, 9, 11], ![3, 6, 10], ![4, 8, 12], ![5, 6, 13], ![7, 8, 14], ![9, 10, 16], ![11, 15, 17], ![12, 18, 19], ![13, 20, 22], ![14, 15, 21], ![16, 23, 25], ![17, 18, 26], ![19, 24, 27], ![20, 21, 28], ![22, 23, 24], ![25, 26, 29], ![27, 28, 29]]

/-- One partition of a candidate. -/
def part (k : Fin 6) (s : Fin 2) : Finset (Finset (Fin 30)) := Finset.univ.image fun i => Finset.univ.image (six k s i)
/-- Its 20 bases. -/
def all (k : Fin 6) : Finset (Finset (Fin 30)) := part k 0 ∪ part k 1

/-- The three lines of the table of 057zzas: for each base of the first partition the three bases of the second that it meets. -/
def lines : Fin 3 → Fin 10 → Fin 3 → Fin 10 :=
  ![![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![1, 3, 5], ![1, 4, 7], ![2, 4, 8], ![2, 7, 9], ![3, 6, 9], ![5, 8, 9], ![6, 7, 8]],
    ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![1, 3, 5], ![1, 7, 8], ![2, 4, 7], ![2, 6, 9], ![3, 8, 9], ![4, 6, 8], ![5, 7, 9]],
    ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![1, 3, 7], ![1, 5, 8], ![2, 4, 7], ![2, 6, 8], ![3, 5, 9], ![4, 8, 9], ![6, 7, 9]]]

/-- The candidates that are the patterns I, II, III. -/
def pattern : Fin 3 → Fin 6 := ![2, 4, 5]

/-- The 20 bases `T` are a copy of the candidate `k`. -/
def IsCopy {V : Type} [DecidableEq V] (T : Finset (Finset V)) (k : Fin 6) : Prop := ∃ f : Fin 30 ≃ V, T = (all k).image (Finset.image f)

/-- **The search of 057zzas, section 1** (cubic graphs, bipartite, signs): two disjoint partitions of 30 real rays are one of the six candidates.  A hypothesis. -/
def SixCandidates : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (P Q : Finset (Finset V)), RealRays x → Fintype.card V = 30 →
  IsPartition (orthGraph x) P → IsPartition (orthGraph x) Q → Disjoint P Q → ∃ k, IsCopy (P ∪ Q) k

/-- **057zzas, the theorem**: exactly three patterns. -/
def ThreePatterns : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (P Q : Finset (Finset V)), RealRays x → Fintype.card V = 30 →
    IsPartition (orthGraph x) P → IsPartition (orthGraph x) Q → Disjoint P Q → ∃ n, IsCopy (P ∪ Q) (pattern n)) ∧
  (∀ n, ∃ x : Fin 30 → E, Exact x 10 (part (pattern n) 0) (part (pattern n) 1)) ∧
  ∀ n n', IsCopy (all (pattern n)) (pattern n') → n = n'

/-- **057zzas, section 3**: the placements with the seeds of the text; `c` is a root in the given interval. -/
def Placements : Prop :=
  (∃ c : ℝ, 8 < c ∧ c < 9 ∧ c ^ 3 - 9 * c ^ 2 + 8 * c - 12 = 0 ∧ ∃ x : Fin 30 → E, Exact x 10 (part 2 0) (part 2 1) ∧
    x 0 = !₂[1, 0, 0] ∧ x 1 = !₂[0, 1, 0] ∧ x 3 = !₂[0, 1, 1] ∧ x 5 = !₂[1, 0, 1] ∧ x 9 = !₂[c, -1, 1]) ∧
  (∃ c : ℝ, 0 < c ∧ c < 1 ∧ 9 * c ^ 4 - 76 * c ^ 3 + 64 * c ^ 2 - 64 * c + 64 = 0 ∧ ∃ x : Fin 30 → E, Exact x 10 (part 4 0) (part 4 1) ∧
    x 0 = !₂[1, 0, 0] ∧ x 1 = !₂[0, 1, 0] ∧ x 3 = !₂[0, 1, 1] ∧ x 5 = !₂[1, 0, 2] ∧ x 7 = !₂[-81 * c ^ 3 + 756 * c ^ 2 - 968 * c + 192, 1120, 0] ∧ x 9 = !₂[c, -1, 1]) ∧
  (∃ c : ℝ, 0 < c ∧ c < 2 ∧ 5 * c ^ 6 + 22 * c ^ 5 + 21 * c ^ 4 + 16 * c ^ 3 - 28 * c ^ 2 - 136 * c - 100 = 0 ∧ ∃ x : Fin 30 → E, Exact x 10 (part 5 0) (part 5 1) ∧
    x 0 = !₂[1, 0, 0] ∧ x 1 = !₂[0, 1, 0] ∧ x 3 = !₂[0, 1, 1] ∧ x 7 = !₂[-435 * c ^ 5 - 1514 * c ^ 4 - 317 * c ^ 3 - 912 * c ^ 2 + 3826 * c + 8672, 1640, 0] ∧
    x 9 = !₂[c, -1, 1] ∧ x 13 = !₂[1, 1, 1])

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The **zero-one colourings** of a list of bases: the sets with exactly one ray in each base. -/
def zeroOne (T : Finset (Finset V)) : Finset (Finset V) := Finset.univ.filter fun S => ∀ t ∈ T, (S ∩ t).card = 1

/-- The **proper three-colourings** with named colours: three different colours in each base. -/
def threeColours (T : Finset (Finset V)) : Finset (V → Fin 3) := Finset.univ.filter fun c => ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → c v ≠ c w

end

/-- **The table of colourings.** -/
def Counts : Prop := ∀ n, (zeroOne (all (pattern n))).card = ![65, 60, 60] n ∧ (threeColours (all (pattern n))).card = ![192, 168, 144] n

/-- **057zzas, section 2**: the candidates 1, 2 and 4 have no real placement, with any further right angles allowed. -/
def Excluded : Prop := ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 3 → ∀ x : Fin 30 → E, RealRays x → ¬ ∀ s i, ∀ a b, a ≠ b → ⟪x (six k s i a), x (six k s i b)⟫_ℝ = 0

/-- **057zzau, section 4**: the last candidate has no real placement. -/
def LastExcluded : Prop := ∀ x : Fin 30 → E, RealRays x → ¬ ∀ i, ∀ a b, a ≠ b → ⟪x (lastOne i a), x (lastOne i b)⟫_ℝ = 0

/-- **057zzat, the theorem**: two different partitions exist for exactly the sizes from nine. -/
def FromNine : Prop := ∀ m, TwoWays m ↔ 9 ≤ m

end TwoPartitions
