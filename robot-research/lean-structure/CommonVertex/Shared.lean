import CommonVertex.Statement
import SmallestTwoFailures.Failures

/-! # Colourings with labels on all rays; the equivalence; a single ray in a KS family -/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy SmallestTwoFailures

namespace CommonVertex

variable {X H D A B : Finset Ray}

theorem osymm {p q : Ray} (h : Orth rep p q) : Orth rep q p := by unfold Orth at *; rw [real_inner_comm]; exact h

/-- A colouring of the graph is a labelling of all rays. -/
theorem col_iff : ¬Failure X ↔ ∃ χ, Proper rep X χ := by
  rw [Failure, not_not]
  constructor
  · rintro ⟨χ⟩
    refine ⟨fun v => if h : v ∈ X then χ ⟨v, h⟩ else 0, fun a ha b hb o => ?_⟩
    beta_reduce
    rw [dif_pos ha, dif_pos hb]
    exact χ.valid (show (graph X).Adj ⟨a, ha⟩ ⟨b, hb⟩ from ⟨fun e => perp_ne o (Subtype.mk.inj e), o⟩)
  · rintro ⟨χ, h⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => χ v.1) fun {a b} o => h _ a.2 _ b.2 o.2⟩

theorem mono (h : A ⊆ X) (f : Failure A) : Failure X := by
  by_contra k
  obtain ⟨χ, c⟩ := col_iff.1 k
  exact (col_iff.2 ⟨χ, fun a ha b hb => c a (h ha) b (h hb)⟩) f

theorem nonempty (f : Failure A) : A.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact (col_iff.2 ⟨fun _ => 0, fun a ha => absurd ha (Finset.notMem_empty a)⟩) f

theorem sdiff_single (v : Ray) : X \ {v} = X.erase v := by rw [Finset.sdiff_singleton_eq_erase]

/-- One deletion is enough: nothing, or one ray. -/
theorem one_iff : OneDeletion X ↔ ¬Failure X ∨ ∃ v ∈ X, ¬Failure (X.erase v) := by
  constructor
  · rintro ⟨S, hS, c, h⟩
    rcases Finset.card_le_one_iff_subset_singleton.1 c with ⟨v, hv⟩
    rcases Finset.subset_singleton_iff.1 hv with rfl | rfl
    · rw [Finset.sdiff_empty] at h; exact Or.inl h
    · rw [sdiff_single] at h; exact Or.inr ⟨v, hS (Finset.mem_singleton_self v), h⟩
  · rintro (h | ⟨v, hv, h⟩)
    · exact ⟨∅, Finset.empty_subset _, by simp, by rwa [Finset.sdiff_empty]⟩
    · exact ⟨{v}, Finset.singleton_subset_iff.2 hv, by simp, by rwa [sdiff_single]⟩

theorem shared_ray : SharedRay := fun X => by
  rw [one_iff]
  constructor
  · rintro (h | ⟨v, hv, h⟩) ⟨A, hA, fA⟩
    · exact absurd (mono hA fA) h
    · exact ⟨v, hv, fun B hB fB => by_contra fun k => h (mono (fun x hx => Finset.mem_erase.2 ⟨fun e => k (e ▸ hx), hB hx⟩) fB)⟩
  · intro h
    by_cases f : Failure X
    · obtain ⟨v, hv, k⟩ := h ⟨X, subset_rfl, f⟩
      exact Or.inr ⟨v, hv, fun g => Finset.notMem_erase v X (k _ (Finset.erase_subset _ _) g)⟩
    · exact Or.inl f

/-! ### A single ray in a KS family -/

theorem mem_bases {t : Finset Ray} : t ∈ bases X ↔ (t ⊆ X ∧ t.card = 3) ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → Orth rep a b := by
  simp only [bases, Finset.mem_filter, Finset.mem_powersetCard]

theorem keystone : Keystone := fun X v un χ hχ => by
  -- a base without `v` has all labels
  have full : ∀ t ∈ bases X, ∀ i, Misses χ v t i → v ∈ t := by
    intro t ht i m
    by_contra k
    obtain ⟨⟨sub, c⟩, o⟩ := mem_bases.1 ht
    have ne : ∀ {a}, a ∈ t → a ≠ v := fun h e => k (e ▸ h)
    have inj : Set.InjOn χ t := fun a ha b hb e => by_contra fun ab =>
      hχ a (Finset.mem_erase.2 ⟨ne ha, sub ha⟩) b (Finset.mem_erase.2 ⟨ne hb, sub hb⟩) (o a ha b hb ab) e
    have : t.image χ = Finset.univ := Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn inj, c]; rfl)
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 (this ▸ Finset.mem_univ i)
    exact m a ha (ne ha) e
  -- a label in every base would be a KS colouring
  have some_ : ∀ i, ∃ t ∈ bases X, Misses χ v t i := by
    intro i
    by_contra k
    push Not at k
    refine un ⟨{a | a ∈ X.erase v ∧ χ a = i}, fun a h => Finset.mem_of_mem_erase h.1, fun a ha b hb _ o => hχ a ha.1 b hb.1 o (ha.2.trans hb.2.symm), fun T hT mem => ?_⟩
    have inj : Function.Injective T := fun p q e => by_contra fun pq => perp_ne (hT p q pq) e
    have ht : Finset.univ.image T ∈ bases X := by
      refine mem_bases.2 ⟨⟨fun a ha => ?_, by rw [Finset.card_image_of_injective _ inj]; rfl⟩, fun a ha b hb ab => ?_⟩
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ha; exact mem p
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hb
        exact hT p q fun e => ab (by rw [e])
    have := k _ ht
    unfold Misses at this
    push Not at this
    obtain ⟨a, ha, av, e⟩ := this
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨p, Finset.mem_erase.2 ⟨av, mem p⟩, e⟩
  have uniq : ∀ t ∈ bases X, v ∈ t → ∃! i, Misses χ v t i := by
    intro t ht vt
    obtain ⟨⟨sub, c⟩, o⟩ := mem_bases.1 ht
    obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 (show (t.erase v).card = 2 by rw [Finset.card_erase_of_mem vt, c])
    have ha := Finset.mem_erase.1 (e ▸ (by simp : a ∈ ({a, b} : Finset Ray)) : a ∈ t.erase v)
    have hb := Finset.mem_erase.1 (e ▸ (by simp : b ∈ ({a, b} : Finset Ray)) : b ∈ t.erase v)
    have d := hχ a (Finset.mem_erase.2 ⟨ha.1, sub ha.2⟩) b (Finset.mem_erase.2 ⟨hb.1, sub hb.2⟩) (o a ha.2 b hb.2 ab)
    have iff : ∀ i, Misses χ v t i ↔ χ a ≠ i ∧ χ b ≠ i := fun i => by
      constructor
      · intro m; exact ⟨m a ha.2 ha.1, m b hb.2 hb.1⟩
      · rintro ⟨h1, h2⟩ x hx xv
        have : x ∈ ({a, b} : Finset Ray) := e ▸ Finset.mem_erase.2 ⟨xv, hx⟩
        rcases Finset.mem_insert.1 this with rfl | h
        · exact h1
        · rw [Finset.mem_singleton.1 h]; exact h2
    have third : ∀ p q : Fin 3, p ≠ q → ∃ i, (p ≠ i ∧ q ≠ i) ∧ ∀ j, p ≠ j ∧ q ≠ j → j = i := by decide
    obtain ⟨i, h, k⟩ := third _ _ d
    exact ⟨i, (iff i).2 h, fun j hj => k j ((iff j).1 hj)⟩
  refine ⟨some_, full, uniq, ?_⟩
  choose t ht m using some_
  have inj : Function.Injective t := fun i j e => by
    obtain ⟨l, -, u⟩ := uniq (t i) (ht i) (full _ (ht i) i (m i))
    rw [u i (m i), u j (e ▸ m j)]
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := (bases X).filter fun t => v ∈ t) t (fun i _ => Finset.mem_filter.2 ⟨ht i, full _ (ht i) i (m i)⟩) inj.injOn
  simpa using this

/-! ### Collections of failures -/

theorem twenty_one (h : Twenty) : TwentyOne := fun C fC no => by
  by_contra k
  have sub : ∀ A ∈ C, A ⊆ C.biUnion id := fun A hA => Finset.subset_biUnion_of_mem id hA
  obtain ⟨A, hA, -⟩ := no (pt (.refl ℝ E) (whole (1, 0, 0)))
  obtain ⟨v, -, hv⟩ := (shared_ray _).1 (h _ (by omega)) ⟨A, sub A hA, fC A hA⟩
  obtain ⟨B, hB, n⟩ := no v
  exact n (hv B (sub B hB) (fC B hB))

theorem twenty_shared (h : Twenty) : TwentyShared := fun X hX => (shared_ray X).1 (h X hX)

end CommonVertex
