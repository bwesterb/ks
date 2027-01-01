import NineTrees.Statement
import NineTrees.Part0
import NineTrees.Part1
import NineTrees.Part2
import NineTrees.Part3
import NineTrees.Part4
import NineTrees.Part5
import NineTrees.Part6
import NineTrees.Part7
import NineTrees.Part8
import NineTrees.Part9
import NineTrees.Part10
import NineTrees.Part11
import NineTrees.Part12
import NineTrees.Part13
import NineTrees.Part14
import NineTrees.Part15
import NineTrees.Part16
import NineTrees.Part17
import NineTrees.Part18
import NineTrees.Part19
import NineTrees.Part20
import NineTrees.Part21
import NineTrees.Part22
import NineTrees.Part23
import NineTrees.Part24
import NineTrees.Part25
import NineTrees.Rigid
import CaseTrees.Main
import ExtremeEights.Main

/-! # Nine bases with 31 contacts through 31 rays (math-model 056bp39): main theorems

READ THIS.
* `extends_all`: nothing is assumed.  For each of the 78 graphs: 27 real rays with this graph, whose common normals are as in the table, and at most four more rays are colourable (14,646 lemmas, checked by the kernel).
* `colourable_19`, `colourable_47`: nothing is assumed at all, for these two graphs (the table is proved in `Rigid.lean`).
* `nine_colourable`: from `NineNormals` (the table of common normals, a calculation in number fields) for all 78.
* `nine_thirty_31`: the theorem of 056bp39, from `NineNormals` and the cited 056bp35 (`NoEight 31`), 056bp30 (`SharpNine`), 056bp38 (`NineGraphs`).  The search `ExtremeEights.NineExtensions` is not needed any more.
* `nine_thirty_29`: through 29 rays 056bp35 is not needed as a hypothesis either (`CaseTrees.at_most_25`).
* `averages_31`: section 1 of the text. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks

namespace NineTrees

/-- **At most four further rays, all 78 graphs.** -/
theorem extends_all : ∀ m, Extends m := by
  intro m
  fin_cases m
  exacts [G0.extends_, G1.extends_, G2.extends_, G3.extends_, G4.extends_, G5.extends_, G6.extends_, G7.extends_, G8.extends_, G9.extends_, G10.extends_, G11.extends_, G12.extends_, G13.extends_, G14.extends_, G15.extends_, G16.extends_, G17.extends_, G18.extends_, G19.extends_, G20.extends_, G21.extends_, G22.extends_, G23.extends_, G24.extends_, G25.extends_, G26.extends_, G27.extends_, G28.extends_, G29.extends_, G30.extends_, G31.extends_, G32.extends_, G33.extends_, G34.extends_, G35.extends_, G36.extends_, G37.extends_, G38.extends_, G39.extends_, G40.extends_, G41.extends_, G42.extends_, G43.extends_, G44.extends_, G45.extends_, G46.extends_, G47.extends_, G48.extends_, G49.extends_, G50.extends_, G51.extends_, G52.extends_, G53.extends_, G54.extends_, G55.extends_, G56.extends_, G57.extends_, G58.extends_, G59.extends_, G60.extends_, G61.extends_, G62.extends_, G63.extends_, G64.extends_, G65.extends_, G66.extends_, G67.extends_, G68.extends_, G69.extends_, G70.extends_, G71.extends_, G72.extends_, G73.extends_, G74.extends_, G75.extends_, G76.extends_, G77.extends_]

/-- **The 78 graphs in at most 31 rays**, from the table of common normals. -/
theorem nine_colourable (H : NineNormals) (m : Fin 78) {V : Type} [Fintype V] {x : V → E} {q : Fin 27 → V} (hx : RealRays x) (g : ExtremeEights.IsGraph x m q) (c : Fintype.card V ≤ 31) : CaseTrees.Colourable x := by
  obtain ⟨N, n⟩ := H m V x q hx g
  exact extends_all m V x q N hx g n c

/-- **The graph 19 in at most 31 rays**: no hypothesis. -/
theorem colourable_19 {V : Type} [Fintype V] {x : V → E} {q : Fin 27 → V} (hx : RealRays x) (g : ExtremeEights.IsGraph x 19 q) (c : Fintype.card V ≤ 31) : CaseTrees.Colourable x := by
  obtain ⟨N, n⟩ := normals_of_19 V x q hx g
  exact extends_all 19 V x q N hx g n c

/-- **The graph 47 in at most 31 rays**: no hypothesis. -/
theorem colourable_47 {V : Type} [Fintype V] {x : V → E} {q : Fin 27 → V} (hx : RealRays x) (g : ExtremeEights.IsGraph x 47 q) (c : Fintype.card V ≤ 31) : CaseTrees.Colourable x := by
  obtain ⟨N, n⟩ := normals_of_47 V x q hx g
  exact extends_all 47 V x q N hx g n c

/-- **056bp39** for at most `n ≤ 31` rays. -/
theorem nine_thirty {n : ℕ} (hn : n ≤ 31) (H8 : ExtremeEights.NoEight n) (S9 : ExtremeEights.SharpNine) (G : ExtremeEights.NineGraphs) (H : NineNormals) : ExtremeEights.NineThirty n := fun V _ x ks cn e h => by
  by_contra lt
  have h31 : (contacts x e).card = 31 := by have := S9 V x e h; omega
  obtain ⟨m, q, g, -⟩ := G V x e h h31 fun k => H8 V x ks cn _ (h.sub (Fin.succAbove_right_injective (p := k)))
  exact CaseTrees.not_ks ks (nine_colourable H m h.rays g (cn.trans hn))

/-- **056bp39 through 31 rays.** -/
theorem nine_thirty_31 (H8 : ExtremeEights.NoEight 31) (S9 : ExtremeEights.SharpNine) (G : ExtremeEights.NineGraphs) (H : NineNormals) : ExtremeEights.NineThirty 31 := nine_thirty le_rfl H8 S9 G H

/-- **056bp39 through 29 rays**, with the eights by proof. -/
theorem nine_thirty_29 (H1 : EighthFour) (H2 : EightSearch) (S9 : ExtremeEights.SharpNine) (G : ExtremeEights.NineGraphs) (H : NineNormals) : ExtremeEights.NineThirty 29 :=
  nine_thirty (by norm_num) (CaseTrees.at_most_25 H1 H2) S9 G H

/-- **Section 1**: the bounds for longer lists, through 31 rays. -/
theorem averages_31 (H8 : ExtremeEights.NoEight 31) (S9 : ExtremeEights.SharpNine) (G : ExtremeEights.NineGraphs) (H : NineNormals) : ExtremeEights.Averages 31 := ExtremeEights.averages (nine_thirty_31 H8 S9 G H)

end NineTrees
