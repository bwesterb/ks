import FourInteriors.Statement

/-! # At multiplicity sum seven at least four bases are interior (math-model 092i): main theorem

READ THIS.  `theorem092i` from 092e, 092g, 092h, 093, 030i and the two rows. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases Together)
open CommonMate (extraDeg Extra)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open NineOff (numB)
open InteriorBases (touch inner sides)
open NineFromFourteen (Given)

namespace FourInteriors

/-- **The theorem of 092i.** -/
theorem theorem092i (D : Given) (G : InteriorBases.Runs) (T : NoFourfoldRay.Theorem092h) (Z : ForcedOne.OneNeeds 25) (A : NoFourfoldRay.Theorem030i) (R : Runs) : Theorem092i := by
  intro V _ x hc h29 hT F hF F7
  have h := hc.ks
  have g3 := (InteriorBases.three_interior D.cited G hc h29 hT hF F7).1
  have cs := InteriorBases.counts D.cited h h29 hT hF F7
  suffices s : (inner x F).card ≠ 3 by have := cs.2.1; omega
  intro g
  obtain ⟨X, Y, W, e, rest⟩ := ((NoFourfoldRay.consequences D T V x hc h29 hT).1 F hF).2 F7
  subst e
  have c3 := (mem_bases.1 hF).2
  have ne : X ≠ Y ∧ X ≠ W ∧ Y ≠ W := by
    refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩ <;> subst q
    · have := card_le_two (a := X) (b := W); simp at c3; omega
    · have := card_le_two (a := X) (b := Y); rw [insert_comm] at c3; simp at c3; rw [pair_comm] at c3; omega
    · have := card_le_two (a := X) (b := Y); simp at c3; omega
  have sX := cs.1 X (by simp); have sY := cs.1 Y (by simp); have sW := cs.1 W (by simp)
  have tot := cs.2.1
  rw [NineFromFourteen.sum3 _ ne.1 ne.2.1 ne.2.2] at tot F7
  have I : Input x X Y W := ⟨hc, h29, hT, ne, hF, g, ⟨⟨sX.2, sY.2, sW.2⟩, by omega⟩, T V x hc h29 hT, fun t ht => NineFromFourteen.base_seven D hc (by omega) hT ht, fun v v2 v0 => NoFourfoldRay.two_extras Z hc h29 v2 v0,
    fun u v a => by have := NineFromFourteen.extra_bound D hc (by omega) (by omega) a; omega, fun v v3 => by have := A V x h v (by omega); omega, fun t ht t7 => (InteriorBases.three_interior D.cited G hc h29 hT ht t7).2⟩
  obtain ⟨h1, h2 | h2⟩ := rest
  · exact R.r331 V x X Y W I ⟨h1, h2⟩
  · exact R.r322 V x X Y W I ⟨h1, h2⟩

end FourInteriors
