import CrossedStars.Data
import CrossedStars.Nine
import ExtremeEights.Main
import SharpContacts.Outside
import RigidFifteen.Main

/-!
# 056bp47: `K ≥ 13` in a system of at most 31 rays forces Conway and Kochen

READ THIS.  `forced`: from `OldGraphs` (the enumeration of section 2), `OutsideSearch` (section 3) and `NineteenRays` (049q): in a KS system of at most 31 rays the configuration with `K ≥ 13` has `K = 16`, and the
system is Conway and Kochen's.  `through30`: so `K ≤ 12` through 30 rays.  Proved here, not assumed: each of the 47 graphs has a colouring (kernel), and the reduction to a marked outside graph.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace CrossedStars

variable {V : Type} {x : V → E}

/-- The bits of `s` have no edge and meet each triangle. -/
def goodColour (m : Fin 47) (s : ℕ) : Bool :=
  (List.finRange 25).all fun i => (List.finRange 25).all fun j => !joined m i j || (!(s.testBit i && s.testBit j) && (s.testBit i || s.testBit j || (List.finRange 25).all fun k => !(joined m i k && joined m j k) || s.testBit k))

set_option maxRecDepth 100000 in
/-- **Each of the 47 old graphs has a colouring.** -/
theorem good_all : ∀ m : Fin 47, goodColour m (colours.getD m 0) = true := by decide +kernel

theorem graph_colour {m : Fin 47} {q : Fin 25 → V} (h : IsGraph x m q) [DecidableEq V] : ∃ S, ExtremeEights.Colours (orthGraph x) (univ.image q) S := by
  let s := colours.getD m 0
  have ok : ∀ i j, joined m i j = true → ¬(s.testBit i = true ∧ s.testBit j = true) ∧ (s.testBit i = true ∨ s.testBit j = true ∨ ∀ k, joined m i k = true → joined m j k = true → s.testBit k = true) := fun i j ij => by
    have g := good_all m
    unfold goodColour at g
    have g := List.all_eq_true.1 (List.all_eq_true.1 g i (List.mem_finRange i)) j (List.mem_finRange j)
    rw [ij, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, List.all_eq_true] at g
    refine ⟨fun k => ?_, (or_assoc.1 g.2).imp id (Or.imp id fun g k h1 h2 => ?_)⟩
    · have := g.1; rw [show colours.getD m 0 = s from rfl, k.1, k.2] at this; exact absurd this (by decide)
    · have := g k (List.mem_finRange k); rw [h1, h2] at this; exact this
  have edge : ∀ i j, (orthGraph x).Adj (q i) (q j) → joined m i j = true := fun i j a => (h.angle i j).1 a.2
  refine ⟨{v | ∃ i, q i = v ∧ s.testBit i = true}, ?_, fun T hT cl => ?_⟩
  · rintro _ ⟨i, rfl, hi⟩ _ ⟨j, rfl, hj⟩ a
    exact (ok i j (edge i j a)).1 ⟨hi, hj⟩
  · obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := SimpleGraph.is3Clique_iff.1 cl
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hT (show u ∈ _ by simp)); obtain ⟨j, -, rfl⟩ := mem_image.1 (hT (show v ∈ _ by simp)); obtain ⟨k, -, rfl⟩ := mem_image.1 (hT (show w ∈ _ by simp))
    rcases (ok i j (edge _ _ uv)).2 with g | g | g
    · exact ⟨q i, by simp, i, rfl, g⟩
    · exact ⟨q j, by simp, j, rfl, g⟩
    · exact ⟨q k, by simp, k, rfl, g k (edge _ _ uw) (edge _ _ vw)⟩

/-- **Theorem of 056bp47**: the configuration with `K ≥ 13` in a system without a colouring of at most 31 rays: then `K = 16`, there are 31 rays, and they are those of Conway and Kochen up to an orthogonal map. -/
theorem forced (H1 : OldGraphs) (H2 : OutsideSearch) (H3 : NineteenRays) [Fintype V] (ks : IsKS x) (c31 : Fintype.card V ≤ 31) {e : Fin 12 → Fin 3 → V} (h : Crossed x e) (k : 13 ≤ K x e) :
    K x e = 16 ∧ Fintype.card V = 31 ∧ RigidFifteen.IsCopy x Exchange.Examples.ck := by
  classical
  have hx := h.bases.rays
  obtain ⟨m, q, lv, g, -⟩ := H1 V x e h k
  have cq : (univ.image q).card = 25 := by rw [card_image_of_injective _ g.inj]; rfl
  obtain ⟨O, -, dis, un, cov⟩ := ExtremeEights.reduce (G := orthGraph x) (univ.image q) (univ \ univ.image q) disjoint_sdiff (by
    rw [union_sdiff_of_subset (subset_univ _)]; exact fun t => ExtremeEights.ks_none ks (by convert t))
  have o1 : 1 ≤ O.card := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero]; rintro rfl
    exact un (by rw [union_empty]; exact graph_colour g)
  have o6 : O.card ≤ 6 := by
    have := card_le_univ (univ.image q ∪ O); rw [card_union_of_disjoint dis, cq] at this; omega
  obtain ⟨l16, f, fi, -, fa⟩ := H2 V x m q hx g O (by convert dis) o1 o6 (by convert SharpContacts.marked_of (SevenAndThree.noSquare hx.1 hx.2) dis cov) (by convert un)
  have c := H3 V x ks c31 f fi.injOn fun i _ j _ t => (fa i j).2 t
  exact ⟨lv ▸ l16, by rw [c.card]; rfl, c⟩

/-- **Through 30 rays `K ≤ 12`.** -/
theorem through30 (H1 : OldGraphs) (H2 : OutsideSearch) (H3 : NineteenRays) [Fintype V] (ks : IsKS x) (c30 : Fintype.card V ≤ 30) {e : Fin 12 → Fin 3 → V} (h : Crossed x e) : K x e ≤ 12 := by
  by_contra k
  have := (forced H1 H2 H3 ks (by omega) h (by omega)).2.1
  omega

end CrossedStars
