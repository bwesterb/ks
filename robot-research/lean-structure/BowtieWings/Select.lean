import BowtieWings.Statement
import TwoStars.Main

/-! # Selection: shared winners first, then private winners of bases whose centre won nothing -/

open MeasureTheory
open scoped InnerProductSpace

namespace BowtieWings

open Classical TriangleRules
open NoFourfold TakeOver

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {p : E}

lemma WinsIn.unique {t : Finset V} {v w : V} (h1 : WinsIn x p t v) (h2 : WinsIn x p t w) : v = w := by
  by_contra h
  exact lt_asymm (h1.2 w h2.1 (Ne.symm h)) (h2.2 v h1.1 h)

/-- Selection at one direction without ties. -/
theorem selection_point (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T)
    (hG : GraphUncolourable (orthGraph x) T)
    (tie : ∀ v u, (orthGraph x).Adj v u → share p (x v) ≠ share p (x u)) :
    ∃ v ∈ T.biUnion id, p ∈ Kept x T v := by
  let S : Set V := {v | ∃ t ∈ T, WinsIn x p t v ∧ ∀ w ∈ t, w ≠ v → ∀ s ∈ T, ¬WinsIn x p s w}
  have cov : ∀ {v}, v ∈ S → v ∈ T.biUnion id := fun ⟨t, ht, hv, _⟩ => mem_union_iff.2 ⟨t, ht, hv.1⟩
  have hit : ∀ t ∈ T, ∃ v ∈ t, v ∈ S := by
    intro t ht
    have ne : t.Nonempty := Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num)
    obtain ⟨v, hv, hm⟩ := t.exists_max_image (fun v => share p (x v)) ne
    have win : WinsIn x p t v := ⟨hv, fun w hw hwv =>
      (hm w hw).lt_of_ne (tie w v ((hT t ht).isClique hw hv hwv))⟩
    by_cases hc : ∀ w ∈ t, w ≠ v → ∀ s ∈ T, ¬WinsIn x p s w
    · exact ⟨v, hv, t, ht, win, hc⟩
    push Not at hc
    obtain ⟨w, hw, hwv, s, hs, hsw⟩ := hc
    have st : s ≠ t := by rintro rfl; exact hwv (hsw.unique win)
    refine ⟨w, hw, s, hs, hsw, fun z hz hzw r hr hrz => ?_⟩
    by_cases hrs : r = s
    · subst hrs; exact hzw (hrz.unique hsw)
    · exact hzw (hF.one s hs z hz w hsw.1 ⟨r, hr, s, hs, hrs, hrz.1, hz⟩ ⟨s, hs, t, ht, st, hsw.1, hw⟩)
  have : ∃ v ∈ S, ∃ w ∈ S, (orthGraph x).Adj v w := by
    by_contra hn
    push Not at hn
    obtain ⟨t, ht, hm⟩ := hG S hn
    obtain ⟨v, hv, hS⟩ := hit t ht
    exact hm v hv hS
  obtain ⟨v, hv, w, hw, hvw⟩ := this
  have no : ∀ r ∈ T, v ∈ r → w ∉ r := by
    intro r hr vr wr
    obtain ⟨s, hs, hsv, cs⟩ := hv
    obtain ⟨t, ht, htw, ct⟩ := hw
    by_cases h1 : s = r
    · subst h1; exact cs w wr hvw.ne' t ht htw
    by_cases h2 : t = r
    · subst h2; exact ct v vr hvw.ne s hs hsv
    exact hvw.ne (hF.one r hr v vr w wr ⟨s, hs, r, hr, h1, hsv.1, vr⟩ ⟨t, ht, r, hr, h2, htw.1, wr⟩)
  rcases lt_or_gt_of_ne (tie v w hvw) with h | h
  · exact ⟨v, cov hv, hv, w, cov hw, ⟨hvw, no⟩, h⟩
  · exact ⟨w, cov hw, hw, v, cov hv, ⟨hvw.symm, fun r hr h1 h2 => no r hr h2 h1⟩, h⟩

lemma rays_position (hx : BowTies.IsRays x) : TakeOver.Position (orthGraph x) x :=
  ⟨hx.ne_zero, fun _ _ hh => hh.2⟩

end

theorem selectionTheorem : SelectionTheorem := by
  intro V _ x T hx hT hF hG
  have hx := rays_position hx
  have h : ∀ᵐ p ∂(volume : Measure E), ∀ v u, (orthGraph x).Adj v u → share p (x v) ≠ share p (x u) := by
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : (orthGraph x).Adj v u
    · have := ties_null (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  filter_upwards [dir_ac.ae_le h] with p hp
  exact selection_point hT hF hG hp

/-- The shares of the events have together at least the value 1. -/
theorem kept_ge_one {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} (hx : BowTies.IsRays x)
    (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) (hG : GraphUncolourable (orthGraph x) T) :
    1 ≤ ∑ v ∈ T.biUnion id, PatternRule.dir.real (Kept x T v) := by
  have h : ∀ᵐ p ∂PatternRule.dir, p ∈ ⋃ v ∈ T.biUnion id, Kept x T v := by
    filter_upwards [selectionTheorem x T hx hT hF hG] with p ⟨v, hv, hp⟩
    exact Set.mem_biUnion (Finset.mem_coe.2 hv) hp
  have h1 : PatternRule.dir.real (⋃ v ∈ T.biUnion id, Kept x T v) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact h1.symm.le.trans (measureReal_biUnion_finset_le _ _)

end BowtieWings
