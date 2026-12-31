import PolePair.Main
import PolePair.Count

/-!
# More than the text needs, and the words of a form

* `beside_maximal`, `not_both_maximal`: extra pairs at any number `T` of bases, any number of rays, no criticality.  027c: every ray is in at
  most `T - 9` bases; call a ray in `T - 9` bases maximal.  An extra neighbour of a maximal ray is in at most four bases, and (from `T = 13` on without
  any computer search) two maximal rays never form an extra pair.
* `Form.side_words`, `Form.triple_words`, `Form.three_blocks`: section 2, words and coincidences, from `Form` alone.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open TwoThreefold

namespace PolePair

open Place

section
variable {V : Type} [Fintype V] {x : V → E} {a b : V}

/-- `extra_total` for two rays. -/
theorem extra_total' (h : IsKS x) (o : (orthGraph x).Adj a b) (hn : ¬Together (orthGraph x) a b) (ha : 1 ≤ mul (orthGraph x) a)
    (hb : 1 ≤ mul (orthGraph x) b) :
    mul (orthGraph x) a + mul (orthGraph x) b + 4 + (if (bases (orthGraph x)).card ≤ mul (orthGraph x) a + 9 then 1 else 0) +
      (if (bases (orthGraph x)).card ≤ mul (orthGraph x) b + 9 then 1 else 0) ≤ (bases (orthGraph x)).card :=
  extra_total (p := ![a, b]) h o hn fun i => by fin_cases i; exacts [ha, hb]

/-- **An extra neighbour of a ray in `T - 9` bases is in at most four bases.** -/
theorem beside_maximal (h : IsKS x) (o : (orthGraph x).Adj a b) (hn : ¬Together (orthGraph x) a b)
    (hT : (bases (orthGraph x)).card ≤ mul (orthGraph x) a + 9) (ha : 1 ≤ mul (orthGraph x) a) : mul (orthGraph x) b ≤ 4 := by
  by_contra hb
  have := extra_total' h o hn ha (by omega)
  rw [if_pos hT] at this
  omega

/-- **From thirteen bases on, two rays in `T - 9` bases are not an extra pair**; no computer search. -/
theorem not_both_maximal (h : IsKS x) (h13 : 13 ≤ (bases (orthGraph x)).card) (o : (orthGraph x).Adj a b) (hn : ¬Together (orthGraph x) a b)
    (ha : (bases (orthGraph x)).card ≤ mul (orthGraph x) a + 9) : mul (orthGraph x) b + 9 < (bases (orthGraph x)).card := by
  by_contra hb
  have := extra_total' h o hn (by omega) (by omega)
  rw [if_pos ha, if_pos (by omega)] at this
  omega

/-- The same at twelve bases, from the search. -/
theorem not_both_maximal_all (H : PoleSearch) (h : IsKS x) (h12 : 12 ≤ (bases (orthGraph x)).card) (o : (orthGraph x).Adj a b)
    (hn : ¬Together (orthGraph x) a b) (ha : (bases (orthGraph x)).card ≤ mul (orthGraph x) a + 9) :
    mul (orthGraph x) b + 9 < (bases (orthGraph x)).card := by
  by_cases h13 : 13 ≤ (bases (orthGraph x)).card
  · exact not_both_maximal h h13 o hn ha
  by_contra hb
  obtain ⟨S, p', -, P⟩ := exists_poles (p := ![a, b]) h (by omega) (fun i => by
    fin_cases i
    · change 3 ≤ mul (orthGraph x) a; omega
    · change 3 ≤ mul (orthGraph x) b; omega) o hn
  exact P.false_of_search H

end

/-! ### The words -/

lemma mem_sides {W : Type} [Fintype W] {G : SimpleGraph W} {place : W → Place} {p : Fin 3 → W} {i : Fin 3} {t : Finset W} :
    t ∈ sides G place p i ↔ t ∈ bases G ∧ (∀ j, p j ∉ t) ∧ ∃ v ∈ t, ∃ s, place v = plane i s := Finset.mem_filter

namespace Form
variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {p : Fin 2 → V} {l : Fin 3 → V → ℝ} (F : Form G place p l)
include F

/-- **The word of a side**: the two octants of one sign at its coordinate, so `01` or `23` in `H₁` and `02` or `13` in `H₂`. -/
theorem side_words {i : Fin 2} {t : Finset V} (ht : t ∈ side G place p i) :
    ∃ s, ∀ q, (∃ v ∈ t, place v = inner q) ↔ pos q i.castSucc = s := by
  obtain ⟨G', H, Q⟩ := F.poled.placed F.no_third
  obtain ⟨tb, hax, h, hh, s, hs⟩ := Finset.mem_filter.1 ht
  refine ⟨s, fun q => ?_⟩
  have hax' : ∀ j, (![some (p 0), some (p 1), none] : Fin 3 → Option V) j ∉ up t := fun j hj => by
    fin_cases j
    exacts [hax 0 (mem_up.1 hj), hax 1 (mem_up.1 hj), none_up hj]
  have := Q.side_words (t := up t) (i := i.castSucc)
    (mem_sides.2 ⟨(up_base H.old).2 tb, hax', some h, mem_up.2 hh, s, hs⟩) (mem_up.2 hh) hs q
  rwa [up_exists] at this

/-- **The word of an interior triple**: one octant is absent.  With `Form.four` and the field `triples`: the four words are 012, 013, 023, 123. -/
theorem triple_words {t : Finset V} (ht : t ∈ inner3 G place) : ∃ m : Fin 4, ∀ q, (∃ v ∈ t, place v = inner q) ↔ q ≠ m := by
  obtain ⟨G', H, Q⟩ := F.poled.placed F.no_third
  obtain ⟨tb, hin⟩ := Finset.mem_filter.1 ht
  obtain ⟨m, hm⟩ := Q.triple_words ((up_base H.old).2 tb) (up_forall.2 hin)
  exact ⟨m, fun q => by have := hm q; rwa [up_exists] at this⟩

/-- **An interior ray in three bases is in both sides.** -/
theorem three_blocks {v : V} {q : Fin 4} (hv : place v = inner q) (h3 : mul G v = 3) (i : Fin 2) : ∃ t ∈ side G place p i, v ∈ t := by
  by_contra hno
  push Not at hno
  have P := F.poled
  have := (F.five i).twice v
  have e : ((bases G).filter fun t => v ∈ t).card ≤ ((free G (p i)).filter fun t => v ∈ t).card := by
    refine Finset.card_le_card fun t ht => ?_
    obtain ⟨tb, vt⟩ := Finset.mem_filter.1 ht
    have np : ∀ j, p j ∉ t := fun j hj => by
      obtain ⟨s, hs⟩ := P.mate tb hj vt (by rintro rfl; rw [P.axis_place] at hv; cases hv)
      rw [hv] at hs; cases hs
    refine Finset.mem_filter.2 ⟨mem_free.2 ⟨tb, fun u hu a => ?_⟩, vt⟩
    rcases (P.axis_adj i u).1 a with ⟨j, -, rfl⟩ | hs
    · exact np j hu
    · exact hno t (Finset.mem_filter.2 ⟨tb, np, u, hu, hs⟩) vt
  unfold mul times at h3
  omega

end Form
end PolePair
