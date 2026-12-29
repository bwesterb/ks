import TakeOver.Main

/-!
# A bound per base from the numbers of neighbours

`IsTable G`: `G` is any function of three numbers that bounds the share of the event of a base whose
rays have so many neighbours, over ALL positions of the neighbours.  No numerical table is used.
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace TakeOver

open TriangleRules StarBases PatternRule

/-- The property of the table: `b` any three orthogonal rays, `u i j` (`j < d i`) any rays
orthogonal to `b i` (they may coincide, with each other or with rays of the base).  The share of the
directions that are at least 45 degrees from each `b i` and nearer to some `u i j` than to `b i`, for
each `i`, is at most `G d`. -/
def IsTable (G : (Fin 3 → ℕ) → ℝ) : Prop :=
  ∀ (b : Fin 3 → E) (d : Fin 3 → ℕ) (u : ∀ i, Fin (d i) → E), (∀ i, b i ≠ 0) →
    (∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0) → (∀ i j, u i j ≠ 0) → (∀ i j, ⟪b i, u i j⟫_ℝ = 0) →
    dir.real {p | ∀ i, 2 * share p (b i) ≤ ‖p‖ ^ 2 ∧ ∃ j, share p (b i) < share p (u i j)} ≤ G d

/-- `e t` numbers the three vertices of the base `t`. -/
def Numbers {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)) (e : Finset V → Fin 3 → V) :
    Prop :=
  ∀ t ∈ T, (∀ i, e t i ∈ t) ∧ ∀ i j, i ≠ j → G.Adj (e t i) (e t j)

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} {T : Finset (Finset V)}
  {e : Finset V → Fin 3 → V} {Γ : (Fin 3 → ℕ) → ℝ}

/-- The event of a base has at most the share in the table. -/
theorem event_le (hΓ : IsTable Γ) (hx : Position G x) (he : Numbers G T e) {t : Finset V}
    (ht : t ∈ T) : dir.real (Event G T x t) ≤ Γ fun i => deg G T t (e t i) := by
  have n := fun i => (Fintype.equivFin {u // Counts G T t (e t i) u}).symm
  refine le_trans (measureReal_mono ?_) (hΓ (fun i => x (e t i)) _
    (fun i j => x (n i j).1) (fun i => hx.ne_zero _) (fun i j h => hx.orth _ _ ((he t ht).2 i j h))
    (fun i j => hx.ne_zero _) (fun i j => hx.orth _ _ (n i j).2.1))
  intro p hp i
  obtain ⟨h1, u, hu, h2⟩ := hp _ ((he t ht).1 i)
  exact ⟨h1, (n i).symm ⟨u, hu⟩, by simpa using h2⟩

/-- **Item 5**: `∑ G(d_t) ≥ 1`, for any graph without a colouring that has a position. -/
theorem table_sum (hΓ : IsTable Γ) (hx : Position G x) (hG : GraphUncolourable G T)
    (he : Numbers G T e) : 1 ≤ ∑ t ∈ T, Γ fun i => deg G T t (e t i) :=
  (theorem_A dir dir_ac hx T hG).trans (Finset.sum_le_sum fun _ ht => event_le hΓ hx he ht)

/-- Item 5 for a system, and any numbering of the rays of its bases. -/
theorem ks_table_sum (hΓ : IsTable Γ) (h : IsKS x)
    (he : Numbers (orthGraph x) ((orthGraph x).cliqueFinset 3) e) :
    1 ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3,
      Γ fun i => deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t (e t i) :=
  table_sum hΓ (ks_position h) h.uncol he

end

/-- A numbering exists. -/
theorem numbers_exist {V : Type} (G : SimpleGraph V) (T : Finset (Finset V))
    (hT : ∀ t ∈ T, G.IsNClique 3 t) (v₀ : V) : ∃ e, Numbers G T e := by
  have h : ∀ t : Finset V, ∃ f : Fin 3 → V, t ∈ T →
      (∀ i, f i ∈ t) ∧ ∀ i j, i ≠ j → G.Adj (f i) (f j) := by
    intro t
    by_cases ht : t ∈ T
    · have eq := (Finset.equivFinOfCardEq (hT t ht).card_eq).symm
      exact ⟨fun i => eq i, fun _ => ⟨fun i => (eq i).2, fun i j hij =>
        (hT t ht).isClique (eq i).2 (eq j).2 fun h => hij (eq.injective (Subtype.ext h))⟩⟩
    · exact ⟨fun _ => v₀, fun h => absurd h ht⟩
  choose e he using h
  exact ⟨e, he⟩

/-- A table exists: `g` = share of a gap, and 0 if some ray has no neighbour that counts. -/
theorem table_gap : IsTable fun d => if ∃ i, d i = 0 then 0 else g := by
  intro b d u hb ho _ _
  dsimp only
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    refine le_of_eq ((congrArg dir.real ?_).trans measureReal_empty)
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨-, j, -⟩ := hp i
    exact absurd j.2 (by omega)
  · rw [← sh_gap (hb 0) (hb 1) (hb 2) (ho 0 1 (by decide)) (ho 0 2 (by decide))
      (ho 1 2 (by decide)), dir_real]
    exact sh_mono fun p hp => ⟨(not_near_iff (hb 0)).2 (hp 0).1, (not_near_iff (hb 1)).2 (hp 1).1,
      (not_near_iff (hb 2)).2 (hp 2).1⟩

end TakeOver
