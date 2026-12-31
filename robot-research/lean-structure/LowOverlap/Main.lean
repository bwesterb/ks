import LowOverlap.Statement
import LowOverlap.Total
import AlmostAllContacts.Full
import PentagonCut.Main
import PentagonCut.Pair
import TenRequired.Main

/-!
# Main theorems

`atMost28`: from the two bounds for contacts.  `tenBases`, `twelveConnected`: the theorem and the corollary of 057j.
-/

open TriangleRules Exchange Cutting

namespace LowOverlap

open PentagonCut (ColoursList ForcedAt PairExample ForcedPair up up_bases card_up mult_up)
open TwoMoreLines (ContactBound)

/-- 036: ten bases always have a colouring. -/
theorem colours_ten {V : Type} {x : V → E} {F : Finset (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : F.card ≤ 10) :
    ∃ s, ColoursList x F s := by
  by_contra hn
  refine TenRequired.ten_graph (orthGraph x) x F hx.ne_zero (fun _ _ k => k.2) hF h fun c hc => ?_
  by_contra hcon
  push Not at hcon
  exact hn ⟨c, fun p hp q hq hne h => hc p hp q hq ⟨hne, h⟩, hcon⟩

/-- **The reduction**: the rays in the ten bases, as an example in the sense of 055c, section 1. -/
theorem restrict {V : Type} [Fintype V] {x : V → E} {a b : V} (hx : IsRays x) (h10 : (Cutting.bases x).card = 10) (hab : a ≠ b)
    (fa : ForcedAt x (Cutting.bases x) a) (fb : ForcedAt x (Cutting.bases x) b) (hlow : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3) :
    ∃ (W : Type) (_ : Fintype W) (y : W → E) (a' b' : W), PairExample y a' b' ∧ Fintype.card W = {v | ∃ t ∈ Cutting.bases x, v ∈ t}.ncard := by
  classical
  have hcol := colours_ten hx (fun t ht => mem_bases.1 ht) h10.le
  let U : Set V := {v | ∃ t ∈ Cutting.bases x, v ∈ t}
  have : Fintype {v // v ∈ U} := Fintype.ofFinite _
  let y : {v // v ∈ U} → E := fun v => x v.1
  have e : up (Cutting.bases y) = Cutting.bases x := up_bases fun t => ⟨fun ht => ⟨mem_bases.1 ht, fun a ha => ⟨t, ht, ha⟩⟩, fun h => mem_bases.2 h.1⟩
  have hy : IsRays y := PentagonCut.isRays_sub hx
  have ty : (Cutting.bases y).card = 10 := by rw [← card_up, e]; exact h10
  have ca := fa.covered hcol
  have cb := fb.covered hcol
  have ga : ForcedAt y (Cutting.bases y) ⟨a, ca⟩ := ForcedAt.down (by rw [e]; exact fa)
  have gb : ForcedAt y (Cutting.bases y) ⟨b, cb⟩ := ForcedAt.down (by rw [e]; exact fb)
  have nab : (⟨a, ca⟩ : {v // v ∈ U}) ≠ ⟨b, cb⟩ := fun h => hab (congrArg Subtype.val h)
  have by' : ∀ t ∈ Cutting.bases y, IsBase y t := fun t ht => mem_bases.1 ht
  have cov : ∀ v, 1 ≤ PentagonCut.mult (Cutting.bases y) v := fun v => by
    rw [← mult_up, e]
    obtain ⟨t, ht, hv⟩ := v.2
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩
  have hroom := PentagonCut.room hy by' nab ga gb
  rw [ty] at hroom
  refine ⟨_, this, y, ⟨a, ca⟩, ⟨b, cb⟩, ?_, by rw [← Nat.card_eq_fintype_card]; rfl⟩
  exact
    { rays := hy, ten := ty, ne := nab, first := ga, second := gb, low := hlow, covered := cov
      colours := by obtain ⟨s, hs⟩ := hcol; rw [← e] at hs; exact ⟨_, hs.down⟩
      priv := fun v hv => by
        have h1 := cov v
        have h2 : PentagonCut.mult (Cutting.bases y) v + 9 ≤ 10 := by
          rw [← ty]; exact hv.elim (PentagonCut.forced_neighbour hy by' ga) (PentagonCut.forced_neighbour hy by' gb)
        omega
      room := fun v => by have := (hroom v).1; omega
      room' := fun v hv => by have := (hroom v).2 hv; omega }

/-- **Sections 1 to 5 of 057j**, from the bounds of 057i for contacts of nine and ten disjoint bases. -/
theorem atMost28 (h9 : ContactBound 9 30) (h10 : ContactBound 10 37) : AtMost28 := by
  intro V _ x a b hx hb hab fa fb hlow
  by_contra hn
  obtain ⟨W, _, y, a', b', S, hW⟩ := restrict hx hb hab fa fb hlow
  exact impossible S (by rw [hW]; omega) h9 h10

/-- The same from the uniqueness of the pattern of eight bases. -/
theorem atMost28_of (hU : AlmostAllContacts.EightUnique) : AtMost28 :=
  atMost28 (AlmostAllContacts.nineTenTheorem hU).1 (AlmostAllContacts.nineTenTheorem hU).2

/-- **The theorem of 057j.** -/
theorem tenBases (h28 : ForcedPair 28) (hU : AlmostAllContacts.EightUnique) : TenBases := by
  intro V _ x a b hx hb hab fa fb
  by_contra hlow
  obtain ⟨W, _, y, a', b', S, hW⟩ := restrict hx hb hab fa fb (not_lt.1 hlow)
  have h := atMost28_of hU V x a b hx hb hab fa fb (not_lt.1 hlow)
  exact absurd S.low (not_le.2 (h28 W y a' b' S.rays (by rw [hW]; exact h) S.ten S.colours S.ne S.first S.second))

/-- In the form of `PentagonCut`, for every number of rays. -/
theorem forcedPair (h28 : ForcedPair 28) (hU : AlmostAllContacts.EightUnique) (N : ℕ) : ForcedPair N :=
  fun V _ x a b hx _ hb _ hab fa fb => tenBases h28 hU V x a b hx hb hab fa fb

/-- **The corollary of 057j.** -/
theorem twelveConnected (h28 : ForcedPair 28) (hU : AlmostAllContacts.EightUnique) (hS : PentagonCut.SixSingleton) (h3 : PentagonCut.ThreeTriangles)
    (hT : PentagonCut.TwelveSearch) : TwelveConnected := fun V _ _ _ hK hc h12 =>
  PentagonCut.connected_of_forcedPair PentagonCut.sixBases hS h3 hT (forcedPair h28 hU (Fintype.card V)) hK hc h12 (by omega)

end LowOverlap
