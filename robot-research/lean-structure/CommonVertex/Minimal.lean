import CommonVertex.Shared

/-! # Section 1: the minimal counterexample -/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy SmallestTwoFailures

namespace CommonVertex

variable {X H D A B : Finset Ray}

theorem not_minimal_erase (m : SmallestTwoFailures.Minimal D) {v : Ray} (hv : v ∈ D) : ¬Failure (D.erase v) := by
  obtain ⟨χ⟩ := m.2 ⟨v, hv⟩
  refine col_iff.2 ⟨fun w => if h : w ∈ D ∧ w ≠ v then χ ⟨⟨w, h.1⟩, fun e => h.2 (Subtype.mk.inj e)⟩ else 0, fun a ha b hb o => ?_⟩
  obtain ⟨a1, a2⟩ := Finset.mem_erase.1 ha
  obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hb
  beta_reduce
  rw [dif_pos ⟨a2, a1⟩, dif_pos ⟨b2, b1⟩]
  exact χ.valid (show ((graph D).induce _).Adj ⟨⟨a, a2⟩, _⟩ ⟨⟨b, b2⟩, _⟩ from ⟨fun e => perp_ne o (Subtype.mk.inj e), o⟩)

/-- **A ray of degree at most two can be labelled last.** -/
theorem restore {v : Ray} {S : Finset Ray} (d : degree X v ≤ 2) (h : ¬Failure ((X.erase v) \ S)) : ¬Failure (X \ S) := by
  obtain ⟨χ, hχ⟩ := col_iff.1 h
  obtain ⟨i, hi⟩ : ∃ i, i ∉ (X.filter fun q => Orth rep v q).image χ := by
    by_contra k
    push Not at k
    have := Finset.card_le_card (show (Finset.univ : Finset (Fin 3)) ⊆ _ from fun i _ => k i)
    have := this.trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at this
    unfold degree at d
    omega
  have ne : ∀ {w}, w ∈ X → Orth rep v w → χ w ≠ i := fun hw o e => hi (Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hw, o⟩, e⟩)
  refine col_iff.2 ⟨Function.update χ v i, fun a ha b hb o => ?_⟩
  obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 ha
  obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hb
  by_cases av : a = v
  · subst av
    have := (perp_ne o).symm
    rw [Function.update_self, Function.update_of_ne this]
    exact (ne b1 o).symm
  · by_cases bv : b = v
    · subst bv
      rw [Function.update_self, Function.update_of_ne av]
      exact ne a1 (osymm o)
    · rw [Function.update_of_ne av, Function.update_of_ne bv]
      exact hχ a (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨av, a1⟩, a2⟩) b (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨bv, b1⟩, b2⟩) o

theorem minimal_degree (m : SmallestTwoFailures.Minimal D) {v : Ray} (hv : v ∈ D) : 3 ≤ degree D v := by
  by_contra k
  have := restore (X := D) (v := v) (S := ∅) (by omega) (by rw [Finset.sdiff_empty]; exact not_minimal_erase m hv)
  rw [Finset.sdiff_empty] at this
  exact this m.1

theorem degree_le (h : A ⊆ B) (v : Ray) : degree A v ≤ degree B v := Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- **Peeling**: a minimal failure without `v` contains no neighbour of `v` of degree three. -/
theorem peel {v : Ray} (hv : v ∈ H) (m : SmallestTwoFailures.Minimal A) (hA : A ⊆ H.erase v) : (cubic H v).card + 1 + A.card ≤ H.card := by
  have out : ∀ w ∈ cubic H v, w ∉ A := fun w hw k => by
    obtain ⟨wH, o, d⟩ := Finset.mem_filter.1 hw
    have h1 := (minimal_degree m k).trans (degree_le hA w)
    have h2 : degree (H.erase v) w + 1 ≤ degree H w := by
      have : insert v ((H.erase v).filter fun q => Orth rep w q) ⊆ H.filter fun q => Orth rep w q := fun q hq => by
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact Finset.mem_filter.2 ⟨hv, osymm o⟩
        · obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
          exact Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase q1, q2⟩
      have c := Finset.card_le_card this
      rwa [Finset.card_insert_of_notMem fun k => Finset.notMem_erase v H (Finset.mem_filter.1 k).1] at c
    omega
  have dis : Disjoint (insert v (cubic H v)) A := Finset.disjoint_left.2 fun w hw k => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact Finset.notMem_erase w H (hA k)
    · exact out w hw k
  have nv : v ∉ cubic H v := fun k => perp_ne (Finset.mem_filter.1 k).2.1 rfl
  have sub : insert v (cubic H v) ∪ A ⊆ H := Finset.union_subset (Finset.insert_subset hv (Finset.filter_subset _ _)) (hA.trans (Finset.erase_subset _ _))
  have := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint dis, Finset.card_insert_of_notMem nv] at this

theorem exists_least (h : ¬OneDeletion X) : ∃ H ⊆ X, Least H := by
  induction X using Finset.strongInduction with
  | _ X ih =>
    by_cases k : ∀ H' ⊂ X, OneDeletion H'
    · exact ⟨X, subset_rfl, h, k⟩
    · push Not at k
      obtain ⟨H', s, b⟩ := k
      obtain ⟨H, h1, h2⟩ := ih H' s b
      exact ⟨H, h1.trans s.subset, h2⟩

theorem exists_smallest (h : Failure H) : ∃ D, Smallest D H := by
  obtain ⟨D, hD, m⟩ := Finset.exists_min_image (H.powerset.filter Failure) Finset.card ⟨H, Finset.mem_filter.2 ⟨Finset.mem_powerset_self H, h⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hD
  exact ⟨D, Finset.mem_powerset.1 h1, h2, fun A hA fA => m A (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hA, fA⟩)⟩

theorem Smallest.minimal (s : Smallest D H) : SmallestTwoFailures.Minimal D := by
  obtain ⟨D', h, m⟩ := exists_minimal rfl s.failure
  have : D' = D := Finset.eq_of_subset_of_card_le h (s.least D' (h.trans s.sub) m.1)
  exact this ▸ m

theorem Least.failure (h : Least H) : Failure H := by_contra fun k => h.bad (one_iff.2 (Or.inl k))
theorem Least.erase (h : Least H) {v : Ray} (hv : v ∈ H) : Failure (H.erase v) := by_contra fun k => h.bad (one_iff.2 (Or.inr ⟨v, hv, k⟩))

theorem Least.degree (h : Least H) {v : Ray} (hv : v ∈ H) : 3 ≤ degree H v := by
  by_contra k
  obtain ⟨S, hS, c, f⟩ := h.smaller _ (Finset.erase_ssubset hv)
  exact h.bad ⟨S, hS.trans (Finset.erase_subset _ _), c, restore (by omega) f⟩

theorem Least.proper (h : Least H) (s : Smallest D H) : D ⊂ H := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨s.sub, fun e => ?_⟩
  subst e
  obtain ⟨v, hv⟩ := nonempty s.failure
  exact not_minimal_erase s.minimal hv (h.erase hv)

theorem Least.cubic (h : Least H) (s : Smallest D H) {v : Ray} (hv : v ∈ H) : (cubic H v).card + 1 ≤ H.card - D.card := by
  obtain ⟨A, hA, m⟩ := exists_minimal rfl (h.erase hv)
  have := peel hv m hA
  have := s.least A (hA.trans (Finset.erase_subset _ _)) m.1
  omega

theorem section1 : Section1 := fun _ h => ⟨fun _ hv => h.degree hv, fun _ hv => ⟨h.erase hv, h.smaller _ (Finset.erase_ssubset hv)⟩,
  fun _ s => ⟨s.minimal, Finset.card_lt_card (h.proper s), fun _ hv => h.cubic s hv⟩⟩

/-! ### Section 3, the start -/

theorem section3 : Section3 := fun H D h c s le => by
  have k : H.card - D.card = 1 := by have := Finset.card_lt_card (h.proper s); omega
  refine ⟨fun v hv => ?_, fun v hv => h.erase hv, fun u hu v hv uv f => ?_⟩
  · -- a ray of degree three is a neighbour of its neighbours
    by_contra n
    have d := h.degree hv
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < (H.filter fun q => Orth rep v q).card from by unfold SmallestTwoFailures.degree at d; omega)
    obtain ⟨wH, o⟩ := Finset.mem_filter.1 hw
    have := h.cubic s wH
    rw [k] at this
    have : v ∈ CommonVertex.cubic H w := Finset.mem_filter.2 ⟨hv, osymm o, by omega⟩
    have := Finset.card_pos.2 ⟨v, this⟩
    omega
  · have := s.least _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) f
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨uv.symm, hv⟩), Finset.card_erase_of_mem hu] at this
    omega

end CommonVertex
