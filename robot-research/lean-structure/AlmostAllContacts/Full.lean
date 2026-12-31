import AlmostAllContacts.General
import AlmostAllContacts.Seven14
import AlmostAllContacts.Eighth5
import AlmostAllContacts.Ninth1
import TwoMoreLines.Main

/-!
# The theorems that need the tables

First run `tables/make-tables.sh`: it writes the imported files `Seven1.lean`, …, `Seven14.lean`, `Eighth1.lean`, …, `Eighth5.lean` and `Ninth1.lean`.

No hypothesis: `eightTheorem`, `nineTheorem`, `contactBound_nine_32`, `density_eight`, `noTwoPairs`, `ninthExcluded`.
With the one hypothesis `EightUnique` (057i, section 2: a search): `nineTenTheorem`, `contactBound_nine_30`, `noPath`, `noLines`.
-/

open TwoMoreLines (DisjointBases contacts ContactBound)

namespace AlmostAllContacts

/-! ### What the tables show -/

/-- **The table for seven bases**, from the trees of `Seven1` to `Seven14`. -/
theorem sevenTable : SevenTable := Seven.bad

/-- **No eighth base**, from the trees of `Eighth1` to `Eighth5`. -/
theorem eighthExcluded : EighthExcluded := by
  have h : (sev.flatMap fun R => masks7.map fun s => (e8H R s, e8 R s)) = Eighth.P261.reverse := by decide +kernel
  intro R hR s hs
  have h1 : (e8H R s, e8 R s) ∈ sev.flatMap fun R => masks7.map fun s => (e8H R s, e8 R s) :=
    List.mem_flatMap.2 ⟨R, hR, List.mem_map_of_mem hs⟩
  rw [h, List.mem_reverse] at h1
  exact Eighth.P261_good _ h1

/-- **No ninth base** (057i, section 3): the pattern `shown8` cannot be extended by a base with at least six contacts. -/
theorem ninthExcluded : NinthExcluded := by
  have h : (masks.map fun s => (patH s, pat s)) = Ninth.P37.reverse := by decide +kernel
  intro s hs
  have h1 : (patH s, pat s) ∈ masks.map fun s => (patH s, pat s) := List.mem_map_of_mem hs
  rw [h, List.mem_reverse] at h1
  exact Ninth.P37_good _ h1

/-! ### The theorems -/

theorem noFamily_twoOfEight : NoFamily 8 twoOfEight := no_twoOfEight sevenTable eighthExcluded
theorem noFamily_pathAndEdge : NoFamily 8 pathAndEdge := no_pathAndEdge sevenTable eighthExcluded
theorem noFamily_path4 : NoFamily 8 path4 := no_path4 sevenTable eighthExcluded
theorem noFamily_triangle : NoFamily 8 triangle := no_triangle sevenTable eighthExcluded

/-- **Eight disjoint bases without an external triangle have at most 25 contacts**; with 25, the three missing contacts have six different
ends. -/
theorem eightTheorem : EightTheorem := eightTheorem_of sevenTable eighthExcluded

/-- **Nine have at most 32**; with 32, the four missing contacts have eight different ends. -/
theorem nineTheorem : NineTheorem := nineTheorem_of sevenTable eighthExcluded

theorem contactBound_nine_32 : ContactBound 9 32 := nineTheorem.1

/-- **Nine have at most 30**, if the pattern of eight bases with 25 contacts is unique (057i, section 2). -/
theorem contactBound_nine_30 (U : EightUnique) : ContactBound 9 30 := nine_bound_30_of noFamily_twoOfEight U ninthExcluded

/-- **057i**: at most 30 contacts of nine bases, at most 37 of ten. -/
theorem nineTenTheorem (U : EightUnique) : NineTenTheorem := nineTenTheorem_of sevenTable eighthExcluded ninthExcluded U

/-! ### More bases -/

/-- **At most 25/28 of all pairs**, for eight or more bases. -/
theorem density_eight {n : ℕ} (hn : 8 ≤ n) (e : Fin n → Fin 3 → TriangleRules.E) (he : DisjointBases e) :
    56 * contacts e ≤ 25 * (n * (n - 1)) := by
  have := density (k := 8) (by norm_num) eightTheorem.1 hn e he
  linarith

/-- Ten, eleven, twelve bases, without hypothesis. -/
theorem contactBound_ten : ContactBound 10 40 := step contactBound_nine_32 (by norm_num)
theorem contactBound_eleven : ContactBound 11 48 := step contactBound_ten (by norm_num)
theorem contactBound_twelve : ContactBound 12 57 := step contactBound_eleven (by norm_num)

/-- Eleven and twelve bases, from `EightUnique`. -/
theorem contactBound_eleven_45 (U : EightUnique) : ContactBound 11 45 := step (nineTenTheorem U).2 (by norm_num)
theorem contactBound_twelve_54 (U : EightUnique) : ContactBound 12 54 := step (contactBound_eleven_45 U) (by norm_num)

/-! ### In `TwoMoreLines` -/

/-- **056i without hypothesis**: the graph of the centres is not two disjoint edges. -/
theorem noTwoPairs : TwoMoreLines.NoTwoPairs := TwoMoreLines.noTwoPairs contactBound_nine_32
/-- 056h, from `EightUnique`. -/
theorem noPath (U : EightUnique) : TwoMoreLines.NoPath := TwoMoreLines.noPath (contactBound_nine_30 U)
theorem noLines (U : EightUnique) : TwoMoreLines.NoLines := TwoMoreLines.noLines (contactBound_nine_30 U)

end AlmostAllContacts
