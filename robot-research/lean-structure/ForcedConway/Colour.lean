import ForcedConway.Statement
import SharpContacts.Main

/-!
# The 745 graphs have colourings; none of the 744 is in a system without a colouring through 31 rays

`good_all` (kernel, `chunks`): the colouring `colours m` of the graph `m` has no edge and meets each triangle.  `no_graph`: from `Extensions`, as in `SharpContacts.no_graph`.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace ForcedConway

variable {V : Type} {x : V → E}

/-- The bits of `s` have no edge of `g`, and at each edge without an end in `s` all common neighbours are in `s`. -/
def goodRows (g : List ℕ) (s : ℕ) : Bool :=
  (List.range g.length).all fun i => (List.range g.length).all fun j =>
    !(g.getD i 0).testBit j || (!(s.testBit i && s.testBit j) && (s.testBit i || s.testBit j || ((g.getD i 0 &&& g.getD j 0) &&& s == (g.getD i 0 &&& g.getD j 0))))

/-- The colourings of the graphs `25 k, ..., 25 k + 24` are good. -/
def chunk (k : ℕ) : Bool := (List.range 25).all fun i => goodRows (graphs.getD (25 * k + i) []) (colours.getD (25 * k + i) 0)

set_option maxRecDepth 1000000

/-! The kernel checks 25 graphs at a time (it would need more than 4 GB for all at once). -/
theorem chunk0 : chunk 0 = true := by decide +kernel
theorem chunk1 : chunk 1 = true := by decide +kernel
theorem chunk2 : chunk 2 = true := by decide +kernel
theorem chunk3 : chunk 3 = true := by decide +kernel
theorem chunk4 : chunk 4 = true := by decide +kernel
theorem chunk5 : chunk 5 = true := by decide +kernel
theorem chunk6 : chunk 6 = true := by decide +kernel
theorem chunk7 : chunk 7 = true := by decide +kernel
theorem chunk8 : chunk 8 = true := by decide +kernel
theorem chunk9 : chunk 9 = true := by decide +kernel
theorem chunk10 : chunk 10 = true := by decide +kernel
theorem chunk11 : chunk 11 = true := by decide +kernel
theorem chunk12 : chunk 12 = true := by decide +kernel
theorem chunk13 : chunk 13 = true := by decide +kernel
theorem chunk14 : chunk 14 = true := by decide +kernel
theorem chunk15 : chunk 15 = true := by decide +kernel
theorem chunk16 : chunk 16 = true := by decide +kernel
theorem chunk17 : chunk 17 = true := by decide +kernel
theorem chunk18 : chunk 18 = true := by decide +kernel
theorem chunk19 : chunk 19 = true := by decide +kernel
theorem chunk20 : chunk 20 = true := by decide +kernel
theorem chunk21 : chunk 21 = true := by decide +kernel
theorem chunk22 : chunk 22 = true := by decide +kernel
theorem chunk23 : chunk 23 = true := by decide +kernel
theorem chunk24 : chunk 24 = true := by decide +kernel
theorem chunk25 : chunk 25 = true := by decide +kernel
theorem chunk26 : chunk 26 = true := by decide +kernel
theorem chunk27 : chunk 27 = true := by decide +kernel
theorem chunk28 : chunk 28 = true := by decide +kernel
theorem chunk29 : chunk 29 = true := by decide +kernel

theorem chunks : ∀ k < 30, chunk k = true := by
  intro k hk
  interval_cases k
  exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29]

theorem good_all (m : Fin 745) : goodRows (graph m) (colours.getD m 0) = true := by
  have h := List.all_eq_true.1 (chunks (m / 25) (by omega)) (m % 25) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [Nat.div_add_mod] at h
  exact h

/-- Each of the 745 graphs has a colouring. -/
theorem graph_colour {m : Fin 745} {q : Fin (size m) → V} (h : IsGraph x m q) [DecidableEq V] : ∃ S, ExtremeEights.Colours (orthGraph x) (univ.image q) S := by
  let s := colours.getD m 0
  have ok : ∀ i j : Fin (size m), joined m i j = true → ¬(s.testBit i = true ∧ s.testBit j = true) ∧ (s.testBit i = true ∨ s.testBit j = true ∨ ∀ k : Fin (size m), joined m i k = true → joined m j k = true → s.testBit k = true) := fun i j ij => by
    have g := good_all m
    unfold goodRows at g
    have g := List.all_eq_true.1 (List.all_eq_true.1 g i (List.mem_range.2 i.2)) j (List.mem_range.2 j.2)
    have ij' : ((graph m).getD i 0).testBit j = true := ij
    rw [ij', Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq] at g
    refine ⟨fun k => ?_, (or_assoc.1 g.2).imp id (Or.imp id fun g k h1 h2 => ?_)⟩
    · have := g.1; rw [show colours.getD m 0 = s from rfl, k.1, k.2] at this; exact absurd this (by decide)
    · have h1 : ((graph m).getD i 0).testBit k = true := h1
      have h2 : ((graph m).getD j 0).testBit k = true := h2
      have := congrArg (fun a => a.testBit k) g
      simp only [Nat.testBit_and, h1, h2, Bool.and_self, Bool.true_and] at this
      exact this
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

/-- **Sections 3 to 5**: none of the 744 graphs is on the rays of a system without a colouring through 31 rays (all right angles between the old rays being those of the graph). -/
theorem no_graph (H : Extensions) [Fintype V] (ks : IsKS x) (c31 : Fintype.card V ≤ 31) {m : Fin 745} (hm : m.val ≠ ckIndex) {q : Fin (size m) → V} (g : IsGraph x m q) : False := by
  classical
  have hx : RealRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  have cq : (univ.image q).card = size m := by rw [card_image_of_injective _ g.inj, card_univ, Fintype.card_fin]
  refine ExtremeEights.ks_none ks (ExtremeEights.by_search (subset_univ (univ.image q)) (graph_colour g) (n := 31 - size m) (by rw [card_univ, cq]; omega) fun O dis o1 on cov _ => ?_)
  obtain ⟨c, D, K, I, t⟩ := H V x m q hm hx g O (by convert dis) o1 (by omega) (by convert SharpContacts.marked_of (SevenAndThree.noSquare hx.1 hx.2) dis cov)
  exact ⟨c, _, by convert t.test⟩

end ForcedConway
