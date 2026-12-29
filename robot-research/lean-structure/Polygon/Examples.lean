import Polygon.Exact

/-!
# Uses and controls

* `isTable_two`: the constant `best` for at most two neighbours per ray (and `g` otherwise) is a table.
* `eleven_bases`: a system in which no ray has more than two neighbours that count has at least
  eleven bases (`10 * best < 1`).
* Controls: the bound is attained, so it cannot be lowered to `1/11` or `0.0933`; with three
  neighbours at one ray `best` is no longer proved, the table gives a larger number.
-/

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace Polygon

open TriangleRules (E IsKS orthGraph)
open StarBases TakeOver PatternRule

/-- More neighbours make the event larger: a bound for `d'` holds for `d ≤ d'` (if every ray has a
neighbour; otherwise the event is empty). -/
theorem wrong_mono {d d' : Fin 3 → ℕ} (hd : ∀ i, d i ≤ d' i) (h0 : ∀ i, 0 < d i) {b : Fin 3 → E}
    {u : ∀ i, Fin (d i) → E} (h : Position b u) :
    ∃ u' : ∀ i, Fin (d' i) → E, Position b u' ∧ Wrong b u ⊆ Wrong b u' := by
  refine ⟨fun i j => if hj : j.1 < d i then u i ⟨j.1, hj⟩ else u i ⟨0, h0 i⟩,
    ⟨h.base_ne, h.base_orth, fun i j => ?_, fun i j => ?_⟩, fun p hp i => ⟨(hp i).1, ?_⟩⟩
  · split_ifs <;> exact h.ne _ _
  · split_ifs <;> exact h.orth _ _
  · obtain ⟨j, hj⟩ := (hp i).2
    exact ⟨⟨j.1, j.2.trans_le (hd i)⟩, by simpa using hj⟩

/-- At most two neighbours per ray: `best`. -/
theorem isTable_two : IsTable fun d => if ∀ i, d i ≤ 2 then best else g := by
  intro b d u hb ho hu huo
  have h : Position b u := ⟨hb, ho, hu, huo⟩
  dsimp only
  split_ifs with hd
  · by_cases h0 : ∀ i, 0 < d i
    · obtain ⟨u', h', hs⟩ := wrong_mono (d' := fun _ => 2) hd h0 h
      change dir.real (Wrong b u) ≤ best
      rw [dir_real]
      refine (sh_mono hs).trans ?_
      rw [← dir_real]
      exact two.2 ⟨b, u', h', rfl⟩
    · have := isTable b d u hb ho hu huo
      unfold table at this
      rw [ite_eq_left (by push Not at h0; exact h0.imp fun i hi => by omega)] at this
      exact this.trans (by linarith [number.1])
  · have := table_gap b d u hb ho hu huo
    refine this.trans ?_
    dsimp only
    split_ifs
    · rw [← sh_gap (hb 0) (hb 1) (hb 2) (ho 0 1 (by decide)) (ho 0 2 (by decide))
        (ho 1 2 (by decide))]
      exact sh_nonneg _
    · exact le_rfl

/-- **A use.**  A Kochen-Specker system in which every ray of every base has at most two neighbours
that count (see `TakeOver.Counts`) has at least eleven bases. -/
theorem eleven_bases {V : Type} [Fintype V] {x : V → E} (h : IsKS x)
    (h2 : ∀ t ∈ (orthGraph x).cliqueFinset 3, ∀ v,
      deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t v ≤ 2) :
    11 ≤ ((orthGraph x).cliqueFinset 3).card := by
  by_cases hT : ((orthGraph x).cliqueFinset 3) = ∅
  · have := theorem_A dir dir_ac (ks_position h) _ h.uncol
    rw [hT] at this; norm_num at this
  · obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hT
    have hc := (SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq
    obtain ⟨v, -⟩ := Finset.card_pos.1 (by rw [hc]; norm_num : 0 < t.card)
    obtain ⟨e, he⟩ := numbers_exist (orthGraph x) ((orthGraph x).cliqueFinset 3)
      (fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) v
    have s := ks_table_sum isTable_two h he
    rw [Finset.sum_congr rfl fun t ht => ite_eq_left fun i => h2 t ht (e t i), Finset.sum_const,
      nsmul_eq_mul] at s
    by_contra hlt
    have : (((orthGraph x).cliqueFinset 3).card : ℝ) ≤ 10 := by
      exact_mod_cast (by omega : ((orthGraph x).cliqueFinset 3).card ≤ 10)
    nlinarith [number.1, number.2]

/-- Control: no number below `best` will do, in particular not `1/11` and not `0.0933`. -/
theorem sharp {C : ℝ} (hC : ∀ (b : Fin 3 → E) (u : ∀ i : Fin 3, Fin ((fun _ => 2 : Fin 3 → ℕ) i) → E),
    Position b u → dir.real (Wrong b u) ≤ C) : best ≤ C ∧ 1 / 11 < C ∧ 0.0933 < C := by
  obtain ⟨b, u, h, e⟩ := two.1
  have := hC b u h
  rw [← e] at this
  exact ⟨this, by linarith [number.1], by linarith [number.1]⟩

end Polygon
