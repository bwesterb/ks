import EighteenActive.Certs1
import EighteenActive.Certs2
import EighteenActive.Certs3
import EighteenActive.Certs4
import EighteenActive.Certs5
import EighteenActive.Certs6
import EighteenActive.Certs7
import EighteenActive.Certs8
import EighteenActive.Certs9
import EighteenActive.Certs10
import EighteenActive.Certs11
import EighteenActive.Certs12
import EighteenActive.Main

/-! # The 57 graphs checked, and the bound from the enumerations alone (math-model 030c) -/

open TriangleRules FifteenActive SeventeenActive

namespace EighteenActive

/-- **All 57 selections hold**: in every placement of a graph of the list the printed set is a selection.
The interval tests of the text are certificates that the kernel runs; no hypothesis. -/
theorem witnessed17 : Witnessed graphs17 := by
  intro g hg z p h
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hg
  have hi' : i < 57 := hi
  have hg' : g = graph17 i := by rw [← e]; unfold graph17; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  clear e hg hi
  subst hg'
  interval_cases i
  · exact w0 z p h
  · exact w1 z p h
  · exact w2 z p h
  · exact w3 z p h
  · exact w4 z p h
  · exact w5 z p h
  · exact w6 z p h
  · exact w7 z p h
  · exact w8 z p h
  · exact w9 z p h
  · exact w10 z p h
  · exact w11 z p h
  · exact w12 z p h
  · exact w13 z p h
  · exact w14 z p h
  · exact w15 z p h
  · exact w16 z p h
  · exact w17 z p h
  · exact w18 z p h
  · exact w19 z p h
  · exact w20 z p h
  · exact w21 z p h
  · exact w22 z p h
  · exact w23 z p h
  · exact w24 z p h
  · exact w25 z p h
  · exact w26 z p h
  · exact w27 z p h
  · exact w28 z p h
  · exact w29 z p h
  · exact w30 z p h
  · exact w31 z p h
  · exact w32 z p h
  · exact w33 z p h
  · exact w34 z p h
  · exact w35 z p h
  · exact w36 z p h
  · exact w37 z p h
  · exact w38 z p h
  · exact w39 z p h
  · exact w40 z p h
  · exact w41 z p h
  · exact w42 z p h
  · exact w43 z p h
  · exact w44 z p h
  · exact w45 z p h
  · exact w46 z p h
  · exact w47 z p h
  · exact w48 z p h
  · exact w49 z p h
  · exact w50 z p h
  · exact w51 z p h
  · exact w52 z p h
  · exact w53 z p h
  · exact w54 z p h
  · exact w55 z p h
  · exact w56 z p h

/-- **Eighteen active rays**, given only what the three searches find: `Enumeration` at 15,
`OnlyOne16` at 16, `Search17 graphs17` at 17. -/
theorem eighteen_active_of_searches (h : Enumeration) (h16 : OnlyOne16) (h17 : Search17 graphs17)
    {V : Type} {x : V → E} (hx : IsKS x) {p : E} (hp : p ≠ 0) [Fintype {w // Active x p w}] :
    18 ≤ Fintype.card {w // Active x p w} :=
  eighteen_active h h16 (selectionAt17_of h17 witnessed17) hx hp

open Classical in
/-- **The degree bound** `Δ ≤ n - 19`, given only what the three searches find. -/
theorem degree_add_19_le_of_searches (h : Enumeration) (h16 : OnlyOne16) (h17 : Search17 graphs17)
    {V : Type} [Fintype V] {x : V → E} (hx : IsKS x) (v : V) :
    (orthGraph x).degree v + 19 ≤ Fintype.card V :=
  degree_add_19_le_of_list h h16 h17 witnessed17 hx v

end EighteenActive
