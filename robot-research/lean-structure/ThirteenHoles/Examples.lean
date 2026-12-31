import ThirteenHoles.Main
import TwoHoles.Examples

/-! # Controls -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.deprecated false

namespace ThirteenHoles.Examples
open Exchange.Examples (ck)
open Check TwoHoles.Check

/-- **All hypotheses of `thirteen_bases` except the number of bases can be met together**: the 31 rays of Conway and Kochen (17 bases). -/
theorem met : IsKS ck ∧ 29 ≤ Fintype.card (Fin 31) ∧ (∀ v, ∃ t ∈ bases (orthGraph ck), v ∈ t) ∧ ∃ c, Ring (orthGraph ck) c :=
  ⟨TwoHoles.Examples.met.1, TwoHoles.Examples.met.2.2.2.1, TwoHoles.Examples.met.2.2.1, TwoHoles.Examples.met.2.2.2.2⟩

/-! The program is not satisfied for a trivial reason: one row, `r = (3,2,2,2,1)`, the edges 0, 1, 2, 4 in bases, the first two with a shared third ray,
`f = (2,1,2,2,1)`. -/

def rr : Fin 5 → ℕ := tup 3 2 2 2 1
def re : Fin 5 → ℕ := tup 1 1 1 0 1
def ra : Fin 5 → ℕ := tup 1 1 0 0 0
def rf : Fin 5 → ℕ := tup 2 1 2 2 1
def rp (i : Fin 5) : ℕ := rr (i + 1) - re i
def rq (i : Fin 5) : ℕ := rr (i + 4) - re (i + 4)
def rh (i : Fin 5) : ℕ := rr i - re i - re (i + 4)
def rb (i : Fin 5) : ℕ := rp i + rq i + ra i + ra (i + 4)

/-- The inequalities (1) to (3) do not refute this row without pairs; so the count (5) is needed.  With 29 rays it passes the leaf test. -/
theorem count_needed : deadS rr rp rq ra rf (fun _ => 0) = false ∧ leaf rr re ra rp rq rb rh rf 5 7 2 = true := by decide +kernel

/-- With a pair at the ray 0, (5) does not refute it either, but the inequalities with that pair do: the numbers `uᵢ` are needed. -/
theorem pairs_needed : full rf rh (tup 1 0 0 0 0) 5 7 2 = false ∧ deadS rr rp rq ra rf (tup 1 0 0 0 0) = true := by decide +kernel

/-- **With 28 rays the same row is left over** (`H = 6` in place of 5): the check, not necessarily the theorem, needs 29 rays. -/
theorem open28 : leaf rr re ra rp rq rb rh rf 6 7 2 = false := by decide +kernel

/-- The search hypothesis of 052g needs its numbers: without "no pentagon, 29 or 30 vertices, thirteen triangles" the conclusion fails for the graph of the
31 rays of Conway and Kochen. -/
theorem conclusion_fails : ¬∃ A : Finset (Fin 31), (∀ u ∈ A, ∀ v ∈ A, ¬(orthGraph ck).Adj u v) ∧ ∀ t ∈ bases (orthGraph ck), ∃ v ∈ t, v ∈ A := by
  rintro ⟨A, hA, hit⟩
  obtain ⟨t, ht, miss⟩ := unc_finset (unc met.1) hA
  obtain ⟨v, hv, hvA⟩ := hit t ht
  exact miss v hv hvA

end ThirteenHoles.Examples
