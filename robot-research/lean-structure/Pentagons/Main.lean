import Pentagons.Systems
import Pentagons.Three

/-!
# Main theorems (math-model 052b)

Sections 1 and 2: any finite graph without a four-cycle, no geometry.  Section 3: `eleven_bases`, `eleven_critical` (file `Systems.lean`), no hypothesis left.
Section 4: `odd_cycle`, `thirteen` (file `Three.lean`), no hypothesis left; `odd_cycle_from_eight` is the text's own route, from formula (8).
-/

open Classical Finset OddHoles TriangleRules

namespace Pentagons
variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Without a four-cycle a pentagon is the same as an odd hole with five vertices. -/
theorem pentagon_iff_hole (h4 : NoFourCycle G) (P : Finset V) : IsPentagon G P ↔ IsOddHole G P ∧ P.card = 5 := by
  constructor
  · intro hP
    obtain ⟨a, b, c, d, e, h, rfl⟩ := pent_iff.1 hP
    have c1 := h.chord h4
    have c2 := h.rot.chord h4
    have c3 := h.rot.rot.chord h4
    have c4 := h.rot.rot.rot.chord h4
    have c5 := h.rot.rot.rot.rot.chord h4
    have inj : Function.Injective ![a, b, c, d, e] := by
      have := List.nodup_iff_injective_get.1 h.nd
      intro i j hij
      refine this ?_
      revert hij; fin_cases i <;> fin_cases j <;> exact id
    refine ⟨⟨5, le_rfl, by decide, ⟨⟨![a, b, c, d, e], inj⟩, ?_⟩, fun v => ?_⟩, ?_⟩
    · intro i j
      have k1 := h.ab; have k2 := h.bc; have k3 := h.cd; have k4 := h.de; have k5 := h.ea
      rw [SimpleGraph.cycleGraph_adj]
      fin_cases i <;> fin_cases j <;>
        first
        | exact iff_of_true ‹_› (by decide)
        | exact iff_of_true (SimpleGraph.Adj.symm ‹_›) (by decide)
        | exact iff_of_false ‹_› (by decide)
        | exact iff_of_false (fun h => absurd h.symm ‹_›) (by decide)
        | exact iff_of_false (G.loopless.irrefl _) (by decide)
    · simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · have := List.toFinset_card_of_nodup h.nd
      simpa using this
  · rintro ⟨⟨k, -, -, e, he⟩, hc⟩
    have hk : k = 5 := by
      have : P = univ.map e.toEmbedding := by ext v; rw [he]; simp
      rw [this, card_map, card_univ, Fintype.card_fin] at hc; exact hc
    subst hk
    have ad : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j → G.Adj (e i) (e j) := fun i j h => e.map_rel_iff.2 h
    have ne : ∀ i j : Fin 5, i ≠ j → e i ≠ e j := fun i j h k => h (e.injective k)
    refine ⟨e 0, e 1, e 2, e 3, e 4, ?_, ad _ _ (by decide), ad _ _ (by decide), ad _ _ (by decide), ad _ _ (by decide), ad _ _ (by decide), ?_⟩
    · simp [ne]
    · ext v; rw [he]; simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- **Section 1.**  A triangle `B` with degree sum `D`: `|P| = D - 6`, `|I| = n + 3 - D`, every `k ≤ 3`, `K = ∑ s - 2D + 12`, `C = ∑ binom(k, 2)`, formula (2),
and the three linear lower bounds. -/
theorem section_one (h4 : NoFourCycle G) {B : Finset V} (hB : B ∈ triangles G) :
    (near G B).card + 6 = ∑ x ∈ B, G.degree x ∧ (far G B).card + ∑ x ∈ B, G.degree x = Fintype.card V + 3 ∧ (∀ z ∈ far G B, kk G B z ≤ 3) ∧
    ∑ z ∈ far G B, kk G B z + 2 * ∑ x ∈ B, G.degree x = ∑ x ∈ B, ss G x + 12 ∧ through G B = ∑ z ∈ far G B, (kk G B z).choose 2 ∧
    (through G B : ℤ) = 9 - Fintype.card V + ∑ x ∈ B, ((ss G x : ℤ) - G.degree x) + {z ∈ far G B | kk G B z = 0}.card +
      {z ∈ far G B | kk G B z = 3}.card ∧
    ∑ z ∈ far G B, kk G B z ≤ through G B + (far G B).card ∧ 2 * ∑ z ∈ far G B, kk G B z ≤ through G B + 3 * (far G B).card :=
  ⟨card_near h4 hB, card_far h4 hB, fun _ hz => kk_le h4 hB hz, sum_kk h4 hB, through_eq h4 hB, through_formula h4 hB, through_lower h4 hB⟩

/-- **Section 2, (1).**  Every vertex in a triangle and of degree at least three: `14 m + (15 - n) T - 24 n + M + 6 L ≤ 5 C₅`. -/
theorem section_two (h4 : NoFourCycle G) (cov : ∀ x, ∃ t ∈ triangles G, x ∈ t) (deg : ∀ x, 3 ≤ G.degree x) :
    14 * (G.edgeFinset.card : ℤ) + (15 - Fintype.card V) * (triangles G).card - 24 * Fintype.card V + numEnds G + 6 * beyond G ≤ 5 * (pentagons G).card :=
  five_pentagons h4 (fun v => let ⟨t, ht, hv⟩ := cov v; card_pos.2 ⟨t, mem_filter.2 ⟨ht, hv⟩⟩) deg

/-- (1) for rays: a Kochen-Specker system in which every ray is needed; any number of bases. -/
theorem critical_pentagons {x : V → E} (h : IsKS x) (hc : Critical (orthGraph x)) :
    14 * ((orthGraph x).edgeFinset.card : ℤ) + (15 - Fintype.card V) * (triangles (orthGraph x)).card - 24 * Fintype.card V + numEnds (orthGraph x) +
      6 * beyond (orthGraph x) ≤ 5 * (pentagons (orthGraph x)).card :=
  section_two (ks_four h) (fun v => let ⟨_, _, h1, h2, h3⟩ := hc.in_triangle v; ⟨_, tri_of h1 h2 h3, by simp⟩) hc.three_le_degree

end Pentagons
