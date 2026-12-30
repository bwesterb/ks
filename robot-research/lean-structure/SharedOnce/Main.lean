import SharedOnce.Mean
import SharedOnce.Count
import SharedOnce.Colour
import OneException.Main
import OddCycles.Main

/-!
# Main theorems of 045c

No hypothesis is left open.  The statements are the `Prop`s of `Statement.lean`:

* `charge : ChargeTheorem` (section 3), `Cand.lean`
* `identity : Identity` (1), `Count.lean`
* `winner : WinnerInequality` (2), `Win.lean`
* `candidate : CandidateInequality` (3), `candidateSharper`, `Mean.lean`
* `fourRings : FourRings` (section 5, sharper), `Colour.lean`

Here: section 5, the contacts.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget

namespace SharedOnce

section
variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

omit [Fintype V] in
/-- No odd ring in a bipartite graph of bases. -/
lemma no_rings (h : OneException.Bipartite T) : (OddCycles.oddRings T).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro R hR
  obtain ⟨-, k, B, v, hB, -⟩ := Finset.mem_filter.1 hR
  obtain ⟨f, hf⟩ := h
  have : NeZero k := ⟨by have := hB.one_lt; omega⟩
  have one : (1 : ZMod k) ≠ 0 := fun h => by
    have := congrArg ZMod.val h
    rw [ZMod.val_one'' hB.one_lt.ne', ZMod.val_zero] at this; omega
  have st : ∀ i, f (B (i + 1)) = !f (B i) := fun i => by
    have := hf _ (hB.mem (i + 1)) _ (hB.mem i) ⟨hB.bases_inj.ne fun h => one (by simpa using h), v (i + 1), hB.left _, hB.right i⟩
    revert this; cases f (B (i + 1)) <;> cases f (B i) <;> simp
  have all : ∀ n : ℕ, f (B (n : ZMod k)) = (f (B 0) ^^ decide (Odd n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, st, ih]
      by_cases o : Odd n
      · have : ¬Odd (n + 1) := by rw [Nat.not_odd_iff_even]; exact o.add_one
        simp [o, this]
      · have : Odd (n + 1) := (Nat.not_odd_iff_even.1 o).add_one
        simp [o, this]
  have := all k
  rw [ZMod.natCast_self] at this
  revert this; simp [hB.odd]

/-- An extra pair of two shared rays gives two ends. -/
lemma two_inner (G : SimpleGraph V) : 2 * numInner G T ≤ numEnds G T := by
  rw [← card_inner, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  unfold numEnds
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h
  · unfold ends
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun u hu => ?_
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact hu.1
  · rw [Nat.le_zero, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact h hu.2.1

lemma one_end {v u : V} {G : SimpleGraph V} (h : (extraGraph G T).Adj v u) : 1 ≤ ends G T v := by
  unfold ends
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.2 ⟨u, by rw [SimpleGraph.mem_neighborFinset]; exact h⟩

/-- A shared ray with a further neighbour is an end of an extra pair. -/
lemma extra_of (hF : FlatBudget.Flat T) {A B C : Finset V} (hA : A ∈ T) (hB : B ∈ T) (n : A ≠ B) {v w : V}
    (vA : v ∈ A) (vB : v ∈ B) (hC : C ∈ T) (wC : w ∈ C) (o : ⟪x v, x w⟫_ℝ = 0) (wA : w ∉ A) (wB : w ∉ B) :
    Shared T v ∧ 1 ≤ ends (orthGraph x) T v := by
  have hs : Shared T v := ⟨A, hA, B, hB, n, vA, vB⟩
  refine ⟨hs, one_end (u := w) ⟨⟨⟨fun e => wA (e ▸ vA), o⟩, fun D hD vD wD => ?_⟩, ⟨A, hA, vA⟩, C, hC, wC⟩⟩
  have hD' : D ∉ ({A, B} : Finset (Finset V)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> contradiction
  have := (Finset.card_le_card (show insert D ({A, B} : Finset (Finset V)) ⊆ through T v from fun X hX => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> exact mem_through.2 ⟨by assumption, by assumption⟩)).trans (hF v)
  rw [Finset.card_insert_of_notMem hD', Finset.card_pair n] at this
  omega

omit [Fintype V] in
lemma embed (hx : BowTies.IsRays x) : IsEmbedding (orthGraph x) x := ⟨hx.ne_zero, hx.not_parallel, fun _ _ h => h.2⟩

omit [Fintype V] in
lemma unc_of (h : GraphUncolourable (orthGraph x) T) : SevenCaps.Uncolourable x T :=
  fun c hc => h c fun v hv w hw a => hc v hv w hw a.1 a.2

end

/-- **Inequality (4)**: (3) and (1) together. -/
theorem four {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t)
    (hF : FlatBudget.Flat T) (unc : GraphUncolourable (orthGraph x) T) :
    10 ^ 7 + 133681 * numEnds (orthGraph x) T + 690 * numPairs T + 290900 * numInner (orthGraph x) T + 2540 * crowd (orthGraph x) T ≤
      290900 * TwoAverages.numContacts x T + 48530 * (OddCycles.oddCycles T).card := by
  have i := identity x T hx hT hF
  have c := candidate x (orthGraph x) T (embed hx) hT hF unc
  have m := min_le_left (numEnds (orthGraph x) T) (room T)
  omega

/-- At least one end and at most five odd cycles: 35 contacts.  The constants of (4) leave a margin of 431 in `10^7`. -/
theorem five_cycles {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} (hx : BowTies.IsRays x)
    (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : FlatBudget.Flat T) (unc : GraphUncolourable (orthGraph x) T)
    (h1 : 1 ≤ numEnds (orthGraph x) T) (h5 : (OddCycles.oddCycles T).card ≤ 5) : 35 ≤ TwoAverages.numContacts x T := by
  have := four hx hT hF unc
  omega

/-- **At least 36 contacts, bipartite graph of bases.** -/
theorem thirtySix : ThirtySix := by
  intro V _ x T hx hT hF unc hn hb
  obtain ⟨v, w, vw, h1, h2⟩ := OneException.twoExtraBipartite x T ⟨hx.ne_zero, hx.not_parallel⟩ hT (unc_of unc) hn hF hb
  have two : 2 ≤ numEnds (orthGraph x) T := by
    obtain ⟨A, hA, B, hB, n, vA, vB, C, hC, u, uC, o, uA, uB⟩ := h1
    obtain ⟨s1, e1⟩ := extra_of hF hA hB n vA vB hC uC o uA uB
    obtain ⟨A, hA, B, hB, n, vA, vB, C, hC, u, uC, o, uA, uB⟩ := h2
    obtain ⟨s2, e2⟩ := extra_of hF hA hB n vA vB hC uC o uA uB
    have : ∑ u ∈ {v, w}, ends (orthGraph x) T u ≤ numEnds (orthGraph x) T :=
      Finset.sum_le_sum_of_subset fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> simpa
    rw [Finset.sum_pair vw] at this
    omega
  have i := identity x T hx hT hF
  have c := candidateSharper x (orthGraph x) T (embed hx) hT hF unc
  have m := min_le_left (numEnds (orthGraph x) T) (room T)
  rw [no_rings hb] at c
  by_contra hlt
  omega

/-- **35 contacts**, from at most four odd rings. -/
theorem thirtyFiveGeneral : ThirtyFiveGeneral := by
  intro V _ x T hx hT hF unc hw ht h1
  have i := identity x T hx hT hF
  have w := winner x (orthGraph x) T (embed hx) hT hF unc
  have c := candidateSharper x (orthGraph x) T (embed hx) hT hF unc
  have m := min_le_left (numEnds (orthGraph x) T) (room T)
  have b := two_inner (T := T) (orthGraph x)
  by_contra hlt
  have := fourRings x T hx hT hF unc hw ht (by omega) (by omega)
  omega

/-- **At least 35 contacts**, at most 31 rays. -/
theorem thirtyFive : ThirtyFive := by
  intro V _ x T hx hT hF unc hn hr
  have u := card_union hT hF
  refine thirtyFiveGeneral x T hx hT hF unc (by omega) (by omega) ?_
  obtain ⟨A, hA, B, hB, n, v, vA, vB, C, hC, w, wC, -, o, wA, wB⟩ :=
    SharedDegree.shared_five TenRequired.colourPrice x T ⟨hx.ne_zero, hx.not_parallel⟩ hT hn (unc_of unc)
  obtain ⟨s, e⟩ := extra_of hF hA hB n vA vB hC wC o wA wB
  exact e.trans (Finset.single_le_sum (f := fun v => ends (orthGraph x) T v) (fun _ _ => Nat.zero_le _) (by simpa using s))

/-- **Kochen-Specker systems.** -/
theorem systemsThirtyFive : SystemsThirtyFive := by
  intro V _ x hKS T hF ht h29 h31
  exact thirtyFive x T hKS.isRays (fun _ ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) hF hKS.uncol h31 (by omega)

end SharedOnce
