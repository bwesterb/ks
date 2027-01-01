import OrdinaryMatching.Examples
import ThreeNeighbours.Statement

/-! # The checks of `OrdinaryMatching.Check` imply the rules of 066j (controls) -/

open SixResidual (pos)
open TwoThreefold hiding sides triples weight
open CommonMate
open TwoHighStars (Geo sides triples untouched weight sharedMates sideRays needB)
open TwoHighStars.Control (Dat lg isAx isPl isIn unt sid tri wt sr nb su eb ob nth bit)
open OrdinaryMatching.Control

namespace ThreeNeighbours.Control

open Place

/-- **The checks imply the rules** of 066j.  (`Chk` also asks that one end has no ordinary mate; the rules do not.) -/
theorem small_rules {D : Dat 29} (H : Chk D) {s : Fin 3 → ℕ} (hs : ∀ i, (sid D i).card = s i) (row : s = ![1, 1, 0] ∨ s = ![1, 1, 1] ∨ s = ![1, 1, 2]) :
    SmallRules (graph H) D.place (lg D) D.x D.y s := by
  refine {
    toFrame := ⟨geo H, by rw [bases_eq]; exact H.twelve, fun v => by rw [mul_eq]; exact H.flat v, H.first, H.second, H.absent, by rw [mul_eq, mul_eq]; exact H.two⟩, order := Fintype.card_fin 29, sides_card := fun i => by rw [sid_eq]; exact hs i, row := row, words := fun q => ?_,
    groups := fun i => ⟨fun h hh => ?_, fun h h' s s' h1 h2 a => ?_, fun h h' s s' h1 h2 a q => ?_, fun h h' s s' h1 h2 a _ q q' => ?_⟩, degrees := fun t ht => ?_,
    private_extra := fun v => by rw [mul_eq, ext_eq]; exact H.private_extra v, ordinary_extra := fun v => by rw [mul_eq, ext_eq, sh_eq]; exact H.ordinary_extra v,
    load_one := fun v => by rw [mul_eq, load_eq]; exact H.load_one v, load_two := fun v w h => by rw [load_eq, load_eq]; exact H.load_two v w h.1 ((tog_false H v w).1 h.2),
    rule_B := fun t ht => ?_, two_extra := fun v => by rw [mul_eq, ext_eq, sh_eq]; exact H.two_extra v,
    high := fun v w h => by rw [mul_eq, mul_eq, sh_eq, sh_eq, load_eq, load_eq]; exact H.high v w h.1 ((tog_false H v w).1 h.2) }
  · obtain ⟨t, ht, h1⟩ := H.words q
    refine ⟨t, by rw [bases_eq]; exact ht, fun v hv => ?_⟩
    obtain ⟨q', hq⟩ := (in_iff H).1 (h1 v hv).1
    exact ⟨q', hq, fun e => (h1 v hv).2 (by rw [hq, e])⟩
  · rw [unt_eq]
    refine le_trans (le_of_eq ?_) (H.unpaired i h ((pl_iff H).2 hh.1) fun h' a => ?_)
    · congr 2; ext t; simp only [Finset.mem_filter]; exact Iff.rfl
    · by_contra hc
      obtain ⟨s, hs⟩ := (pl_iff H).1 (by simpa using hc : isPl D i h' = true)
      exact hh.2 h' s a hs
  · simp only [wt_eq H, unt_eq H]; exact (H.paired i h ((pl_iff H).2 ⟨s, h1⟩) h' ((pl_iff H).2 ⟨s', h2⟩) a).1
  · rw [wt_eq, unt_eq]; exact (H.paired i h ((pl_iff H).2 ⟨s, h1⟩) h' ((pl_iff H).2 ⟨s', h2⟩) a).2.1 q
  · rw [wt_eq, wt_eq, unt_eq]; exact (H.paired i h ((pl_iff H).2 ⟨s, h1⟩) h' ((pl_iff H).2 ⟨s', h2⟩) a).2.2 q q'
  · rw [bases_eq] at ht
    refine le_trans (le_of_eq ?_) (H.degrees t ht)
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  · rw [bases_eq] at ht
    simp only [load_eq H, mul_eq H, nb_eq H]; exact H.rule_B t ht

end ThreeNeighbours.Control
