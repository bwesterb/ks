import OverlapCertificate.Main
import FifteenOff.Main
import ThreeMarks.Main

/-!
# What no longer depends on the computation

READ THIS.  `overlap_certificate` (in `Main`) is the certificate of 107zm section 3 as a theorem.  Here it is inserted into 107zm and 107zp.
-/

open scoped InnerProductSpace
open Classical
open Finset
open TriangleRules (E)
open RotatingSectors (IsB)
open LayersOfWeight (times hits)
open ThreeMarks
open FifteenOff (Indep)
open TwoMoreLines (ContactBound)

namespace OverlapCertificate

/-- 107zm (1). -/
theorem first : FifteenOff.First := FifteenOff.first overlap_certificate
/-- 107zm (2). -/
theorem second : FifteenOff.Second := FifteenOff.second overlap_certificate
/-- **107zm**: if at most fifteen bases omit the ray `u`, some independent selection with `u` meets all but at most one base. -/
theorem prescribed15 : FifteenOff.Prescribed15 := FifteenOff.prescribed15 overlap_certificate
theorem distribution : FifteenOff.Distribution := FifteenOff.distribution overlap_certificate
theorem sixteen : FifteenOff.Sixteen := FifteenOff.sixteen overlap_certificate

/-- **107zp**, now with the two bounds of 057r as the only hypotheses. -/
theorem three_marks {V : Type} [Fintype V] {x : V → E} (H10 : ContactBound 10 36) (H11 : ContactBound 11 44) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 11)
    (full : Full x T) (A : Finset V) (hA : ∑ v ∈ A, times T v ≤ 3) : ∃ S, Indep x S ∧ Disjoint S A ∧ (∀ v ∈ S, ∃ t ∈ T, v ∈ t) ∧ 10 ≤ hits T S :=
  ThreeMarks.three_marks overlap_certificate H10 H11 hx hT c full A hA

end OverlapCertificate
