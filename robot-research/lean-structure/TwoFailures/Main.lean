import TwoFailures.Form
import AveragedFrames.Main

/-!
# Three good poles do not all miss the same basis at 29 rays (math-model 085e): the theorems

READ THIS.  `not_all_same`: no three nonzero orthogonal poles all miss just the same base; `two_different`: **the theorem of 085e**; `some_frame`: with the existence theorem of 085 (`AveragedFrames`, no
hypothesis) such a frame exists.  Hypotheses: `OrdinaryMatching.Earlier` (056x, 056ag, 047f, 057zh, 056bq), 066i and the search `RootedSearch`; `two_different'`: with the two searches behind 066i in its place.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open OneMistake
open TwoThreefold (bases unc)
open CoincidentFailures (Misses)
open OrdinaryMatching (Covered Earlier)

namespace TwoFailures

variable {V : Type} [Fintype V] {x : V → E}

/-- The poles need not have length one. -/
theorem not_all_same (A : Earlier) (M : OrdinaryMatching.OrdinaryMatching) (Q : RootedSearch) (S : Covered x) (F : Finset V) (q : Fin 3 → E) (hq : ∀ i, q i ≠ 0) (o : ∀ i j, i ≠ j → ⟪q i, q j⟫_ℝ = 0) :
    ¬∀ i, Misses x (bases (orthGraph x)) (q i) F := fun m => by
  obtain ⟨place, p, l, s, R, -⟩ := rules A M S hq o m
  have n := Q (orthGraph x) place p l s R
  exact n (unc S.ks)

/-- **The theorem of 085e.** -/
theorem two_different (A : Earlier) (M : OrdinaryMatching.OrdinaryMatching) (Q : RootedSearch) : TwoDifferent := by
  intro V _ x S p hp
  by_contra hn
  unfold Different at hn
  push Not at hn
  obtain ⟨F, hF⟩ := Finset.card_eq_one.1 (hp.good 0)
  exact not_all_same A M Q S F p hp.orthonormal.ne_zero (fun i j ij => hp.orthonormal.2 ij) fun i => (hn i 0).trans hF

/-- Every uncolourable system of the text has a frame of good poles; no hypothesis. -/
theorem exists_frame (S : Covered x) : ∃ p, ThreePoles.GoodFrame x (bases (orthGraph x)) p := by
  have K := setting S.ks
  obtain ⟨p, h, -⟩ := AveragedFrames.twelve_bases K.rays K.bases K.uncolourable S.twelve ((Finset.card_le_univ _).trans (by rw [S.order]; norm_num))
  exact ⟨p, h⟩

theorem some_frame (A : Earlier) (M : OrdinaryMatching.OrdinaryMatching) (Q : RootedSearch) : SomeFrame := fun x S => by
  obtain ⟨p, h⟩ := exists_frame S
  exact ⟨p, h, two_different A M Q x S p h⟩

/-- The same from the finite searches: those of 066g and 066i in place of 066i. -/
theorem two_different' (A : Earlier) (H : OrdinaryMatching.PairSearch) (L : OrdinaryMatching.LinkSearch) (Q : RootedSearch) : TwoDifferent :=
  two_different A (OrdinaryMatching.ordinaryMatching A H L) Q

end TwoFailures
