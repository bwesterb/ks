import AngleTables.Private
import AngleTables.Centres
import AngleTables.Run_c0_ppp
import AngleTables.Run_c1_nnn
import MarkedComparisons.Main

/-!
# All rows but two

`restBounds_of`, `extraPairs_of`, `line_six_of`: the local bounds and the theorem of 042c from the two rows for a centre with four
neighbours and no centre mate, `(z, m, q) = (0, 3, 1)` and `(0, 4, 0)`.
-/

namespace AngleTables

open TriangleRules

open TurnsHarmonic (cnt)
open MarkedComparisons (Nbr cnum PrivateBound CentreBound capC capP cratio RestBounds)

theorem c0_ppp_row (s : Fin 3 → Bool) (h : cnt s = 0) : CentreBound 0 s (cratio (0 + 3 + 0)) (capC 0 3 0) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 0) (C := 413600) c0_ppp_good c0_ppp_ok (by decide +kernel)) (q := 0) (by decide +kernel) s h
  simpa [capC] using this

theorem c1_nnn_row (s : Fin 3 → Bool) (h : cnt s = 0) : CentreBound 1 s (cratio (1 + 3 + 0)) (capC 1 3 0) := by
  have := centre_rows (by norm_num) (by norm_num) (ct (z := 1) (C := 614000) c1_nnn_good c1_nnn_ok (by decide +kernel)) (q := 0) (by decide +kernel) s h
  simpa [capC] using this

/-- **All rows, from the last two.** -/
theorem restBounds_of
    (h31 : ∀ s : Fin 3 → Bool, cnt s = 1 → CentreBound 0 s (cratio (0 + 3 + 1)) (capC 0 3 1))
    (h40 : ∀ s : Fin 4 → Bool, cnt s = 0 → CentreBound 0 s (cratio (0 + 4 + 0)) (capC 0 4 0)) :
    RestBounds := ⟨centre_table_of c0_ppp_row h31 h40 c1_nnn_row, private_rows⟩

/-- **The theorem of 042c, from the last two rows.** -/
theorem extraPairs_of
    (h31 : ∀ s : Fin 3 → Bool, cnt s = 1 → CentreBound 0 s (cratio (0 + 3 + 1)) (capC 0 3 1))
    (h40 : ∀ s : Fin 4 → Bool, cnt s = 0 → CentreBound 0 s (cratio (0 + 4 + 0)) (capC 0 4 0)) :
    MarkedComparisons.ExtraPairs := MarkedComparisons.extraPairs_rest (restBounds_of h31 h40)

/-- 29 rays, four centres, one base with two centres: at least 36 extra pairs, from the last two rows. -/
theorem line_six_of
    (h31 : ∀ s : Fin 3 → Bool, cnt s = 1 → CentreBound 0 s (cratio (0 + 3 + 1)) (capC 0 3 1))
    (h40 : ∀ s : Fin 4 → Bool, cnt s = 0 → CentreBound 0 s (cratio (0 + 4 + 0)) (capC 0 4 0))
    {V : Type} [Fintype V] (x : V → TriangleRules.E) (S : TurnsHarmonic.Eleven x 1) (h : Fintype.card V = 29) :
    36 ≤ ThreeLoose.numExtra (orthGraph x) := MarkedComparisons.line_six (restBounds_of h31 h40) x S h

end AngleTables
