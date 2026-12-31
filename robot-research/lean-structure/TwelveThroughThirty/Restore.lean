import TwelveThroughThirty.Numbers
import TwelveThroughThirty.Patterns
import TypeCosts.Costs
import TypeCosts.Table57c

/-!
# Rays restored after deleting some bases

* `extra_private`: every ray in one base has an extra neighbour (036);
* `centre_extra`: a centre `d` whose mates are private or at a right angle to another centre `a` has one (027c), if `a`, `d` are not at a right angle;
* `centre_two`: a centre with private mates only has at least two (057c);
* `source_private`, `source_unique`: a private ray whose only extra neighbour is `v`: all other neighbours of `v` are private, and `v` is not
  the only extra neighbour of another private ray (055e, section 1, the part without the gap);
* `partner_inner`, `further_of`: the extra neighbours of a plane ray are its axis and interior rays.
-/

open scoped InnerProductSpace
open Classical TriangleRules

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TwelveThroughThirty

open EndPrices
open TwoMoreLines (Covered11)
open TwoThreefold (Place placeOf placed_of Unpaired)
open TwoThreefold.Place

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem mate_iff {u v : V} : u ∈ mates 𝔾 v ↔ u ≠ v ∧ Joined x v u := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := LastPattern.Named.mate_base h
    exact ⟨h1.symm, h2⟩
  · rintro ⟨h, t, ht, h1, h2⟩
    exact TwoMoreLines.mem_mates ht h1 h2 h.symm

theorem joined_or_partner {u v : V} (h : (𝔾).Adj u v) : Partner 𝔾 u v ∨ Joined x u v := TwoMoreLines.adj_cases h

theorem not_joined {u v : V} (h : Partner 𝔾 u v) : ¬Joined x u v := (partner_iff.1 h).2

theorem Joined.adj {u v : V} (h : Joined x u v) (huv : u ≠ v) : (𝔾).Adj u v := by
  obtain ⟨t, ht, h1, h2⟩ := h; exact adj_of ht h1 h2 huv

/-- At most nine bases have a colouring in which `v` is 0 (057c). -/
theorem zero_possible (hx : Cutting.IsRays x) {F : Finset (Finset V)} (hF : ∀ t ∈ F, Exchange.IsBase x t) (h : F.card ≤ 9) (v : V) :
    ∃ c, TypeCosts.Colours 𝔾 F c ∧ v ∉ c := by
  have ex : ∃ c, TypeCosts.Colours 𝔾 F c := by
    by_contra hno
    have := TypeCosts.none_eleven hx hF fun c hc => hno ⟨c, hc⟩
    omega
  by_contra hno
  push Not at hno
  have := (TypeCosts.one_ten hx hF ⟨ex, hno⟩).2.2.1
  omega

section
variable (S : Covered11 x)
include S

/-- A choice without a right angle cannot be repaired by setting `v` to 1. -/
theorem no_repair {c : Set V} (hc : ∀ a ∈ c, ∀ b ∈ c, ¬(𝔾).Adj a b) (v : V)
    (h : ∀ t ∈ bases 𝔾, v ∉ t → ∃ u ∈ t, u ∈ c ∧ ¬(𝔾).Adj v u) : False := by
  obtain ⟨t, ht, miss⟩ := TwoThreefold.unc S.ks {w | (w ∈ c ∧ ¬(𝔾).Adj v w) ∨ w = v} (by
    rintro u (⟨hu, hu'⟩ | rfl) w (⟨hw, hw'⟩ | rfl)
    · exact hc u hu w hw
    · exact fun o => hu' o.symm
    · exact hw'
    · exact (𝔾).loopless.irrefl _)
  by_cases hv : v ∈ t
  · exact miss v hv (Or.inr rfl)
  · obtain ⟨u, hu, h1, h2⟩ := h t ht hv
    exact miss u hu (Or.inl ⟨h1, h2⟩)

theorem private_base {v : V} (hv : ¬IsShared 𝔾 v) {s t : Finset V} (hs : s ∈ bases 𝔾) (ht : t ∈ bases 𝔾) (h1 : v ∈ s) (h2 : v ∈ t) : s = t :=
  TwoMoreLines.base_eq (by rw [nb S, ite_eq_right hv]) hs ht h1 h2

/-- **Every private ray has an extra neighbour.** -/
theorem extra_private {v : V} (hv : ¬IsShared 𝔾 v) : 1 ≤ mm 𝔾 v := by
  by_contra h0
  obtain ⟨t, ht, hvt⟩ := S.covered v
  have hx := TwoMoreLines.isRays S.ks
  obtain ⟨c, hc⟩ : ∃ c, TypeCosts.Colours 𝔾 ((bases 𝔾).erase t) c := by
    obtain ⟨c, hc, -⟩ : ∃ c, TypeCosts.Colours 𝔾 ((bases 𝔾).erase t) c ∧ True := by
      by_contra hno
      have := TypeCosts.none_eleven hx (F := (bases 𝔾).erase t) (fun s hs => TwoMoreLines.isBase_of (Finset.mem_erase.1 hs).2)
        fun c hc => hno ⟨c, hc, trivial⟩
      rw [Finset.card_erase_of_mem ht, S.eleven] at this; omega
    exact ⟨c, hc⟩
  -- `t` is not met
  have miss : ∀ u ∈ t, u ∉ c := by
    intro u hu huc
    obtain ⟨s, hs, hno⟩ := TwoThreefold.unc S.ks c hc.indep
    by_cases hst : s = t
    · exact hno u (hst ▸ hu) huc
    · obtain ⟨w, hw, hwc⟩ := hc.meets s (Finset.mem_erase.2 ⟨hst, hs⟩); exact hno w hw hwc
  refine no_repair S hc.indep v fun s hs hvs => ?_
  obtain ⟨u, hu, huc⟩ := hc.meets s (Finset.mem_erase.2 ⟨fun e => hvs (e ▸ hvt), hs⟩)
  refine ⟨u, hu, huc, fun a => ?_⟩
  rcases joined_or_partner a with p | ⟨r, hr, h1, h2⟩
  · have : u ∈ partners 𝔾 v := mem_partners.2 p
    exact h0 (Finset.card_pos.2 ⟨u, this⟩)
  · rw [private_base S hv hr ht h1 hvt] at h2
    exact miss u h2 huc

/-- **A centre with an extra neighbour**: its mates are private or at a right angle to `a`. -/
theorem centre_extra {a d : V} (ha : IsShared 𝔾 a) (hd : IsShared 𝔾 d) (had : ¬(𝔾).Adj a d) (hne : a ≠ d)
    (hm : ∀ u ∈ mates 𝔾 d, ¬IsShared 𝔾 u ∨ (𝔾).Adj a u) : 1 ≤ mm 𝔾 d := by
  by_contra h0
  have hx := TwoMoreLines.isRays S.ks
  have nj : ∀ t ∈ bases 𝔾, a ∈ t → d ∉ t := fun t ht h1 h2 => had (adj_of ht h1 h2 hne)
  let F := (bases 𝔾).filter fun t => a ∉ t ∧ d ∉ t
  have cF : F.card ≤ 8 := by
    have c1 := Finset.card_filter_add_card_filter_not (s := bases 𝔾) (fun t => a ∈ t)
    have c2 : 2 ≤ ((bases 𝔾).filter fun t => a ∈ t).card := ha
    have c3 := S.eleven
    have : F.card ≤ ((bases 𝔾).filter fun t => a ∉ t).card := by
      refine Finset.card_le_card fun t ht => ?_
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨h1, h2⟩
    have c4 : 2 ≤ ((bases 𝔾).filter fun t => d ∈ t).card := hd
    have c5 : F.card + ((bases 𝔾).filter fun t => d ∈ t).card ≤ ((bases 𝔾).filter fun t => a ∉ t).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun t ht => ?_
        rcases Finset.mem_union.1 ht with ht | ht
        · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 ht
          exact Finset.mem_filter.2 ⟨h1, h2⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
          exact Finset.mem_filter.2 ⟨h1, fun h => nj t h1 h h2⟩
      · rw [Finset.disjoint_left]
        intro t h1 h2
        exact (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2
    omega
  obtain ⟨c, hc, hac, hit⟩ := NineRequired.exists_choice hx (v := a) (F := F) (fun t ht => by
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 ht
    exact ⟨TwoMoreLines.isBase_of h1, h2⟩) cF
  have ind : ∀ u ∈ c, ∀ w ∈ c, ¬(𝔾).Adj u w := fun u hu w hw o => hc u hu w hw o.1 o.2
  refine no_repair S ind d fun t ht hdt => ?_
  by_cases hat : a ∈ t
  · exact ⟨a, hat, hac, fun o => had o.symm⟩
  obtain ⟨u, hu, huc⟩ := hit t (Finset.mem_filter.2 ⟨ht, hat, hdt⟩)
  refine ⟨u, hu, huc, fun o => ?_⟩
  rcases joined_or_partner o with p | ⟨r, hr, h1, h2⟩
  · exact h0 (Finset.card_pos.2 ⟨u, mem_partners.2 p⟩)
  · rcases hm u (mate_iff.2 ⟨o.ne', r, hr, h1, h2⟩) with h | h
    · rw [private_base S h ht hr hu h2] at hdt; exact hdt h1
    · exact ind a hac u huc h

/-- **A centre with private mates only has at least two extra neighbours** (057c). -/
theorem centre_two {d : V} (hd : IsShared 𝔾 d) (hm : ∀ u ∈ mates 𝔾 d, ¬IsShared 𝔾 u) : 2 ≤ mm 𝔾 d := by
  by_contra h0
  have hx := TwoMoreLines.isRays S.ks
  obtain ⟨w, hw⟩ : ∃ w, ∀ u, Partner 𝔾 d u → u = w := by
    by_cases h : ∃ w, Partner 𝔾 d w
    · obtain ⟨w, hw⟩ := h
      refine ⟨w, fun u hu => Finset.card_le_one.1 (by unfold mm at h0; omega) u (mem_partners.2 hu) w (mem_partners.2 hw)⟩
    · exact ⟨d, fun u hu => absurd ⟨u, hu⟩ h⟩
  let F := (bases 𝔾).filter fun t => d ∉ t
  have cF : F.card ≤ 9 := by
    have c1 := Finset.card_filter_add_card_filter_not (s := bases 𝔾) (fun t => d ∈ t)
    have c2 : 2 ≤ ((bases 𝔾).filter fun t => d ∈ t).card := hd
    have c3 := S.eleven
    change ((bases 𝔾).filter fun t => ¬d ∈ t).card ≤ 9
    omega
  obtain ⟨c, hc, hwc⟩ := zero_possible hx (F := F) (fun t ht => TwoMoreLines.isBase_of (Finset.mem_filter.1 ht).1) cF w
  refine no_repair S hc.indep d fun t ht hdt => ?_
  obtain ⟨u, hu, huc⟩ := hc.meets t (Finset.mem_filter.2 ⟨ht, hdt⟩)
  refine ⟨u, hu, huc, fun o => ?_⟩
  rcases joined_or_partner o with p | ⟨r, hr, h1, h2⟩
  · exact hwc (hw u p ▸ huc)
  · rw [private_base S (hm u (mate_iff.2 ⟨o.ne', r, hr, h1, h2⟩)) ht hr hu h2] at hdt; exact hdt h1

/-- **055e, section 1**: `v` is the only extra neighbour of the private ray `a`; every other neighbour of `v` is private. -/
theorem source_private {a v w : V} (ha : ¬IsShared 𝔾 a) (h1 : mm 𝔾 a = 1) (hp : Partner 𝔾 a v) (hw : (𝔾).Adj v w) : ¬IsShared 𝔾 w := by
  by_cases h : w = a
  · rwa [h]
  have := TwoMoreLines.target_count S.ks (by rw [nb S, ite_eq_right ha]) h1 hp hw h
  rw [S.eleven, nb S] at this
  split_ifs at this with hs
  · omega
  · exact hs

/-- **055e, section 1**: two private rays do not have the same single extra neighbour `v`. -/
theorem source_unique {a b v : V} (ha : ¬IsShared 𝔾 a) (hb : ¬IsShared 𝔾 b) (h1 : mm 𝔾 a = 1) (h2 : mm 𝔾 b = 1) (pa : Partner 𝔾 a v)
    (pb : Partner 𝔾 b v) : a = b := by
  by_contra hab
  have hx := TwoMoreLines.isRays S.ks
  obtain ⟨A, hA, aA⟩ := S.covered a
  obtain ⟨B, hB, bB⟩ := S.covered b
  have only : ∀ {a : V}, mm 𝔾 a = 1 → Partner 𝔾 a v → ∀ u, Partner 𝔾 a u → u = v := fun h p u hu =>
    Finset.card_le_one.1 (le_of_eq h) u (mem_partners.2 hu) v (mem_partners.2 p)
  have bA : b ∉ A := fun h => pa.2 ⟨b, adj_of hA aA h hab, pb.1.symm⟩
  have nab : ¬(𝔾).Adj a b := fun o => by
    rcases joined_or_partner o with p | ⟨r, hr, h1, h2⟩
    · exact pb.1.ne (only h1 pa b p)
    · rw [private_base S ha hr hA h1 aA] at h2; exact bA h2
  have cF : (((bases 𝔾).erase A).erase B).card ≤ 9 := by
    have e : B ∈ (bases 𝔾).erase A := Finset.mem_erase.2 ⟨fun e => bA (e ▸ bB), hB⟩
    rw [Finset.card_erase_of_mem e, Finset.card_erase_of_mem hA, S.eleven]
  obtain ⟨c, hc, hvc⟩ := zero_possible hx (fun t ht => TwoMoreLines.isBase_of (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).2) cF v
  -- restore `a`, then `b`
  have step : ∀ {c : Set V} {a : V} {A : Finset V}, (∀ u ∈ c, ∀ w ∈ c, ¬(𝔾).Adj u w) → ¬IsShared 𝔾 a → mm 𝔾 a = 1 → Partner 𝔾 a v → A ∈ bases 𝔾 → a ∈ A → v ∉ c →
      ∃ c', c ⊆ c' ∧ (∀ u ∈ c', ∀ w ∈ c', ¬(𝔾).Adj u w) ∧ (∃ u ∈ A, u ∈ c') ∧ ∀ u ∈ c', u ∈ c ∨ u = a := by
    intro c a A hc ha h1 pa hA aA hv
    by_cases h : ∃ u ∈ A, u ∈ c
    · exact ⟨c, subset_rfl, hc, h, fun u hu => Or.inl hu⟩
    push Not at h
    have na : ∀ u ∈ c, ¬(𝔾).Adj a u := fun u hu o => by
      rcases joined_or_partner o with p | ⟨r, hr, k1, k2⟩
      · exact hv (only h1 pa u p ▸ hu)
      · rw [private_base S ha hr hA k1 aA] at k2; exact h u k2 hu
    refine ⟨insert a c, Set.subset_insert _ _, ?_, ⟨a, aA, Set.mem_insert _ _⟩, fun u hu => (Set.mem_insert_iff.1 hu).symm⟩
    rintro u (rfl | hu) w (rfl | hw)
    exacts [(𝔾).loopless.irrefl _, na w hw, fun o => na u hu o.symm, hc u hu w hw]
  obtain ⟨c1, s1, i1, m1, e1⟩ := step hc.indep ha h1 pa hA aA hvc
  have hv1 : v ∉ c1 := fun h => by
    rcases e1 v h with h | h
    exacts [hvc h, pa.1.ne h.symm]
  obtain ⟨c2, s2, i2, m2, e2⟩ := step i1 hb h2 pb hB bB hv1
  obtain ⟨t, ht, miss⟩ := TwoThreefold.unc S.ks c2 i2
  by_cases tA : t = A
  · obtain ⟨u, hu, huc⟩ := m1; exact miss u (tA ▸ hu) (s2 huc)
  by_cases tB : t = B
  · obtain ⟨u, hu, huc⟩ := m2; exact miss u (tB ▸ hu) huc
  obtain ⟨u, hu, huc⟩ := hc.meets t (Finset.mem_erase.2 ⟨tB, Finset.mem_erase.2 ⟨tA, ht⟩⟩)
  exact miss u hu (s2 (s1 huc))

/-! ### In a frame -/

variable {e : Fin 3 → E} {p : Fin 3 → V} (he : Orthonormal ℝ e) (hp : ∀ i, SixResidual.OnLine x (e i) (p i))
include he hp

/-- **The extra neighbours of a plane ray are its axis and interior rays.** -/
theorem partner_inner {h w : V} {i : Fin 3} {s : Bool} (hh : placeOf x e h = plane i s) (hw : Partner 𝔾 h w) (hi : w ≠ p i) :
    ∃ q, placeOf x e w = inner q := by
  have P := placed_of (SixResidual.ks_rays S.ks) he hp
  rcases hpl : placeOf x e w with j | ⟨j, s'⟩ | q
  · obtain rfl := (P.axis_iff j w).1 hpl
    rcases (P.axis_adj j h).1 hw.1.symm with ⟨j', -, rfl⟩ | ⟨s', hs'⟩
    · rw [P.axis_place] at hh; cases hh
    · rw [hh] at hs'; cases hs'; exact absurd rfl hi
  · obtain ⟨rfl, -⟩ := P.plane_adj h w i j s s' hw.1 hh hpl
    exact absurd ⟨p i, (P.of_plane hh).symm, (P.of_plane hpl).symm⟩ hw.2
  · exact ⟨q, rfl⟩

theorem further_of {h w : V} {i : Fin 3} {s : Bool} (hh : placeOf x e h = plane i s) (hw : Partner 𝔾 h w) (hi : w ≠ p i) :
    Further 𝔾 (placeOf x e) h := by
  obtain ⟨q, hq⟩ := partner_inner S he hp hh hw hi
  exact ⟨w, q, hq, hw⟩

/-- Two extra neighbours: one of them is interior. -/
theorem further_of_two {h : V} {i : Fin 3} {s : Bool} (hh : placeOf x e h = plane i s) (h2 : 2 ≤ mm 𝔾 h) : Further 𝔾 (placeOf x e) h := by
  obtain ⟨w, hw, hwi⟩ := Finset.exists_mem_ne (s := partners 𝔾 h) h2 (p i)
  exact further_of S he hp hh (mem_partners.1 hw) hwi

/-- A plane ray in a common base with its axis: every extra neighbour is interior. -/
theorem further_of_joined {h : V} {i : Fin 3} {s : Bool} (hh : placeOf x e h = plane i s) (hj : Joined x h (p i)) (h1 : 1 ≤ mm 𝔾 h) :
    Further 𝔾 (placeOf x e) h := by
  obtain ⟨w, hw⟩ := Finset.card_pos.1 h1
  have hw := mem_partners.1 hw
  exact further_of S he hp hh hw fun e => not_joined hw (e ▸ hj)

/-- **An unpaired normal in a plane `i`** has an interior extra neighbour, if some axis `a ≠ i` is a centre, and the normal is private or has
private mates only (027c). -/
theorem further_unpaired {a i : Fin 3} (ha : IsShared 𝔾 (p a)) (hai : a ≠ i) {h : V} (hu : Unpaired 𝔾 (placeOf x e) i h)
    (hm : ¬IsShared 𝔾 h ∨ ∀ w ∈ mates 𝔾 h, ¬IsShared 𝔾 w) : Further 𝔾 (placeOf x e) h := by
  have m2 : TwoThreefold.mul 𝔾 (p a) = 2 := by rw [mul_eq, nb S, ite_eq_left ha]
  obtain ⟨w, q, h1, h2, h3⟩ := TwoThreefold.normal_extra S.ks he hp (a := a) (by
      rw [m2]; exact S.eleven.le) hai hu (by rw [mul_eq, nb S]; omega) (by
      rcases hm with hm | hm
      · left; rw [mul_eq, nb S, ite_eq_right hm]
      · right; intro w hw hj; rw [mul_eq, nb S, ite_eq_right (hm w (mate_iff.2 ⟨hw.ne', hj⟩))])
  exact ⟨w, q, h1, (together_iff h2).1 h3⟩

end

end TwelveThroughThirty
