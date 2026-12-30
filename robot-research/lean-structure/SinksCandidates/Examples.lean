import SinksCandidates.Main
import ReflectedRepairs.Examples

/-!
# Controls

* `orientation_met`: the hypotheses of the orientation rule can be met.  `arrows_needed`: it is false without arrows.
  `orientation_uncolourable_needed`: it is false for one base, which has a colouring.
* `one_uncolourable_needed`: (1) is false for one base.
* `moore_sharp`: equality in (6) for five vertices in a ring.  `eight_exists`: a graph with 8 vertices, 10 edges, degrees at most three, no triangle and no
  four-cycle; so this exclusion needs the right angles, not only the graph.

No list of *different* rays, uncolourable and with every ray in at most two bases, is known to this file, so whether the hypotheses of (1), (2) and the
table can be met together is not shown here.  With repeated rays they can (`ReflectedRepairs.Examples.critical_met`).
-/

namespace SinksCandidates.Examples

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra MayBeat)
open FlatBudget (Flat numExtra numPairs numShared sharedIn extraGraph flat_of_disjoint)
open SharedOnce (Thin nb room)
open ReflectedRepairs (priv ex cen surplus)
open Exchange.Examples TakeOver.Examples PatternRule

/-- All hypotheses of the orientation rule, with an arrow in both directions everywhere. -/
theorem orientation_met : ∃ (V : Type) (G : SimpleGraph V) (T : Finset (Finset V)) (A : V → V → Prop), (∀ t ∈ T, G.IsClique t) ∧
    (∀ v u, MayBeat G T v u → A v u ∨ A u v) ∧ GraphUncolourable G T := by
  obtain ⟨V, i, x, G, T, -, h2, -, -, h5⟩ := ReflectedRepairs.Examples.hypotheses_met
  exact ⟨V, G, T, fun _ _ => True, fun t ht => (h2 t ht).isClique, fun _ _ _ => Or.inl trivial, h5⟩

/-- Without arrows every covered ray is a sink. -/
theorem arrows_needed : ∃ (V : Type) (G : SimpleGraph V) (T : Finset (Finset V)) (A : V → V → Prop), (∀ t ∈ T, G.IsClique t) ∧
    GraphUncolourable G T ∧ ¬∃ t ∈ T, ∀ v ∈ t, ¬IsSink G T A v := by
  obtain ⟨V, i, x, G, T, -, h2, -, -, h5⟩ := ReflectedRepairs.Examples.hypotheses_met
  refine ⟨V, G, T, fun _ _ => False, fun t ht => (h2 t ht).isClique, h5, ?_⟩
  rintro ⟨t, ht, h⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < t.card by rw [(h2 t ht).card_eq]; norm_num)
  exact h v hv ⟨⟨t, ht, hv⟩, fun _ _ h => h⟩

/-- One base. -/
abbrev one : Finset (Finset (Fin 3)) := {Finset.univ}

lemma dis (v : Fin 3) : ¬Shared one v := by
  rintro ⟨s, hs, t, ht, hst, -⟩
  exact hst ((Finset.mem_singleton.1 hs).trans (Finset.mem_singleton.1 ht).symm)

theorem orientation_uncolourable_needed : (∀ t ∈ one, (⊤ : SimpleGraph (Fin 3)).IsClique (t : Set (Fin 3))) ∧
    ¬∃ t ∈ one, ∀ v ∈ t, ¬IsSink (⊤ : SimpleGraph (Fin 3)) one (fun _ _ => True) v := by
  refine ⟨fun t _ a _ b _ h => h, ?_⟩
  rintro ⟨t, ht, h⟩
  obtain rfl := Finset.mem_singleton.1 ht
  refine h 0 (Finset.mem_univ _) ⟨⟨_, ht, Finset.mem_univ _⟩, fun u hu => ?_⟩
  rcases hu.2.2 with h | h
  · exact absurd (Finset.mem_univ _) (h _ ht (Finset.mem_univ _))
  · exact absurd h.1 (dis 0)

/-- **"No colouring" is needed in (1)**: one base of three different rays. -/
theorem one_uncolourable_needed : ∃ x : Fin 3 → E, IsEmbedding (⊤ : SimpleGraph (Fin 3)) x ∧
    (∀ t ∈ one, (⊤ : SimpleGraph (Fin 3)).IsNClique 3 t) ∧ Flat one ∧
    ¬10 ^ 7 + 116381 * pActive (⊤ : SimpleGraph (Fin 3)) one + 116017 * surplus (⊤ : SimpleGraph (Fin 3)) one + 10 * cen one 0 0 + 5 * cen one 1 0 +
      9008 * cen one 1 1 ≤ 416070 * numExtra (⊤ : SimpleGraph (Fin 3)) one + 299300 * numPairs one + 65092 * room one +
        27361 * (OddCycles.oddCycles one).card := by
  have no : ∀ v u : Fin 3, v ≠ u → ∀ t : ℝ, ax u ≠ t • ax v := by
    intro v u h t e
    have h1 : Inner.inner ℝ (ax v) (ax u) = 0 := ax_orthonormal.2 h
    rw [e, inner_smul_right, mul_eq_zero, inner_self_eq_zero] at h1
    rcases h1 with h1 | h1
    · rw [h1, zero_smul] at e; exact ax_ne u e
    · exact ax_ne v h1
  refine ⟨ax, ⟨ax_ne, no, fun u v h => ax_orthonormal.2 h⟩, ?_, (flat_of_disjoint dis).2, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.1 ht]
    exact ⟨fun _ _ _ _ h => h, by simp⟩
  · have e : numExtra (⊤ : SimpleGraph (Fin 3)) one = 0 := by
      unfold numExtra
      rw [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
      ext v u
      simp [extraGraph, Extra]
    have W0 : numPairs one = 0 := by simp [numPairs, sharedIn, dis]
    have r0 : room one = 0 := by simp [room, dis]
    have o0 : (OddCycles.oddCycles one).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro C hC
      obtain ⟨-, k, B, v, hB, -⟩ := Finset.mem_filter.1 hC
      have b := hB.bases_inj ((Finset.mem_singleton.1 (hB.mem 0)).trans (Finset.mem_singleton.1 (hB.mem 1)).symm)
      have := hB.one_lt
      have h := congrArg ZMod.val b
      rw [ZMod.val_one'' (by omega), ZMod.val_zero] at h; omega
    rw [e, W0, r0, o0]; omega

/-! ### Graphs -/

section Graphs
variable {n : ℕ}

/-- A graph from a table. -/
def gr (f : Fin n → Fin n → Bool) (h1 : ∀ a b, f a b = true → f b a = true) (h2 : ∀ a, f a a = false) : SimpleGraph (Fin n) where
  Adj a b := f a b = true
  symm := ⟨h1⟩
  loopless := ⟨fun a h => by rw [h2] at h; cases h⟩

/-- A ring of five. -/
def ring5 : SimpleGraph (Fin 5) := gr (fun a b => (a.1 + 1) % 5 == b.1 || (b.1 + 1) % 5 == a.1) (by decide) (by decide)

/-- Edges `0 1`, `2 3`, joined by the four paths through `4`, `5`, `6`, `7`. -/
def f8 : Fin 8 → Fin 8 → Bool := fun a b =>
  let l := [(0, 1), (2, 3), (0, 4), (0, 5), (1, 6), (1, 7), (4, 2), (5, 3), (6, 2), (7, 3)]
  l.contains (a.1, b.1) || l.contains (b.1, a.1)
def graph8 : SimpleGraph (Fin 8) := gr f8 (by decide) (by decide)

lemma nb_gr {f : Fin n → Fin n → Bool} {h1 h2} (a : Fin n) :
    (nb (gr f h1 h2) Finset.univ a).card = (Finset.univ.filter fun b => f a b = true).card := by
  congr 1; ext b; simp only [SharedOnce.mem_nb, Finset.mem_univ, true_and, Finset.mem_filter]; rfl

/-- Equality in (6): `4 · 5² = 5² · 4`. -/
theorem moore_sharp : Thin ring5 Finset.univ ∧ (∑ a, (nb ring5 Finset.univ a).card) ^ 2 = Fintype.card (Fin 5) ^ 2 * (Fintype.card (Fin 5) - 1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a _ b _ c _; revert a b c; unfold ring5 gr; decide
  · intro a _ b _ c _ d _; revert a b c d; unfold ring5 gr; decide
  · unfold ring5; simp only [nb_gr]; decide

/-- The excluded graph `(8, 10)` exists as a graph. -/
theorem eight_exists : Thin graph8 Finset.univ ∧ (∀ a, (nb graph8 Finset.univ a).card ≤ 3) ∧ ∑ a, (nb graph8 Finset.univ a).card = 2 * 10 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a _ b _ c _; revert a b c; unfold graph8 gr; decide +kernel
  · intro a _ b _ c _ d _; revert a b c d; unfold graph8 gr; decide +kernel
  · unfold graph8; simp only [nb_gr]; decide +kernel
  · unfold graph8; simp only [nb_gr]; decide +kernel

end Graphs

end SinksCandidates.Examples
