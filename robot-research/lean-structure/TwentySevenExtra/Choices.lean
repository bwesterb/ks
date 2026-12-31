import TwentySevenExtra.Statement
import SharedOnce.Colour
import BlockedCandidates.Lab

/-!
# Condition (2) of section 4

`spread`: a choice of core rays whose loose neighbours are all at a right angle to one direction extends to a colouring (seven gaps do not cover a cap, `SevenCaps`; the text quotes 027c).
`two_conditions`: so its capacities have sum at least 3, and at least two are positive.
-/

open scoped InnerProductSpace

namespace TwentySevenExtra

open Classical TriangleRules
open FlatBudget (extraGraph)
open NoFourfold (Covered)
open SharedOnce TakeOver PatternRule SinksCandidates

variable {V : Type} {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)} {y f : Fin 5 → V} {u w : V} {L : Fin 6 → Finset V}

/-- The six core bases in numbers. -/
def coreBases : Finset (Finset (Fin 12)) := {{0, 1, 5}, {1, 2, 6}, {2, 3, 7}, {3, 4, 8}, {4, 0, 9}, {5, 10, 11}}

lemma core_base (C : Core T y f u w L) {t : Finset V} (ht : t ∈ T) : (∃ A ∈ coreBases, t = A.image (ray y f u w)) ∨ ∃ j, t = L j := by
  rcases C.all t ht with ⟨i, rfl⟩ | rfl | h
  · left
    fin_cases i
    exacts [⟨{0, 1, 5}, by decide, by simp [ray]⟩, ⟨{1, 2, 6}, by decide, by simp [ray]⟩, ⟨{2, 3, 7}, by decide, by simp [ray]⟩, ⟨{3, 4, 8}, by decide, by simp [ray]⟩,
      ⟨{4, 0, 9}, by decide, by simp [ray]⟩]
  · exact Or.inl ⟨{5, 10, 11}, by decide, by simp [ray]⟩
  · exact Or.inr h

lemma base_mem (C : Core T y f u w L) {A : Finset (Fin 12)} (hA : A ∈ coreBases) : A.image (ray y f u w) ∈ T := by
  have r := C.ring
  have l := C.leaf
  simp only [coreBases, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [ray] using r 0
  · simpa [ray] using r 1
  · simpa [ray] using r 2
  · simpa [ray] using r 3
  · simpa [ray] using r 4
  · simpa [ray] using l

lemma ray_covered (C : Core T y f u w L) (i : Fin 12) : ∃ A ∈ coreBases, i ∈ A := by revert i; decide

section
variable [Fintype V]

/-- The rays of a choice are pairwise not joined. -/
lemma choice_free (C : Core T y f u w L) {S : Finset (Fin 12)} (hS : Choice G T y f u w S) {i j : Fin 12} (hi : i ∈ S) (hj : j ∈ S) :
    ¬G.Adj (ray y f u w i) (ray y f u w j) := by
  intro a
  have ij : i ≠ j := by rintro rfl; exact G.loopless.irrefl _ a
  obtain ⟨A, hA, iA⟩ := ray_covered C i
  obtain ⟨A', hA', jA'⟩ := ray_covered C j
  refine hS.2 i hi j hj ⟨⟨a, fun t ht h1 h2 => ?_⟩, ⟨_, base_mem C hA, Finset.mem_image_of_mem _ iA⟩, ⟨_, base_mem C hA', Finset.mem_image_of_mem _ jA'⟩⟩
  rcases core_base C ht with ⟨D, hD, rfl⟩ | ⟨l, rfl⟩
  · obtain ⟨i', hi', e⟩ := Finset.mem_image.1 h1
    obtain ⟨j', hj', e'⟩ := Finset.mem_image.1 h2
    obtain rfl := C.inj e
    obtain rfl := C.inj e'
    have := hS.1 D hD
    have : ({i', j'} : Finset (Fin 12)).card ≤ (S ∩ D).card := Finset.card_le_card fun z hz => by
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Finset.mem_inter.2 ⟨hi, hi'⟩
      · rw [Finset.mem_singleton.1 hz]; exact Finset.mem_inter.2 ⟨hj, hj'⟩
    rw [Finset.card_pair ij] at this
    omega
  · exact C.apart l i h1

/-- **A colouring from one direction.** -/
lemma spread (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (unc : GraphUncolourable G T) (C : Core T y f u w L) {S : Finset (Fin 12)} (hS : Choice G T y f u w S)
    {p : E} (p0 : p ≠ 0) (hp : ∀ i ∈ S, ∀ j, ∀ v ∈ L j, G.Adj (ray y f u w i) v → ⟪p, x v⟫_ℝ = 0) : False := by
  have hr := FlatBudget.rays_of hx
  have hB := basesOf hx hT
  obtain ⟨q, qp, hq⟩ := SevenCaps.uncovered hr.ne_zero p0 (F := Finset.univ.image L) (fun t h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h; exact hB _ (C.loose j)) (Finset.card_image_le.trans (by simp))
  have cross : ∀ i ∈ S, ∀ j, ∀ v ∈ L j, Exchange.Near q (x v) → ¬G.Adj (ray y f u w i) v := fun i hi j v hv n a => Exchange.near_not_orth qp n (hp i hi j v hv a)
  obtain ⟨t, ht, miss⟩ := unc {v | (∃ i ∈ S, v = ray y f u w i) ∨ (∃ j, v ∈ L j) ∧ Exchange.Near q (x v)} (by
    rintro a (⟨i, hi, rfl⟩ | ⟨⟨j, hj⟩, n⟩) b (⟨i', hi', rfl⟩ | ⟨⟨j', hj'⟩, n'⟩)
    · exact choice_free C hS hi hi'
    · exact cross i hi j' b hj' n'
    · exact fun h => cross i' hi' j a hj n h.symm
    · exact fun h => Exchange.near_not_orth n n' (hx.orth _ _ h))
  rcases core_base C ht with ⟨A, hA, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (hS.1 A hA)
    have : i ∈ S ∩ A := by rw [hi]; simp
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 this
    exact miss _ (Finset.mem_image_of_mem _ h2) (Or.inl ⟨i, h1, rfl⟩)
  · obtain ⟨a, ha, n⟩ := hq _ (Finset.mem_image_of_mem L (Finset.mem_univ j))
    exact miss a ha (Or.inr ⟨⟨j, ha⟩, n⟩)

/-- **Condition (2).** -/
theorem two_conditions (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (unc : GraphUncolourable G T) (C : Core T y f u w L) {S : Finset (Fin 12)}
    (hS : Choice G T y f u w S) : 3 ≤ ∑ i ∈ S, cross G L (ray y f u w i) ∧ 2 ≤ {i ∈ S | 0 < cross G L (ray y f u w i)}.card := by
  have mem : ∀ i j v, v ∈ L j → G.Adj (ray y f u w i) v → v ∈ ({v ∈ Finset.univ.biUnion L | G.Adj (ray y f u w i) v} : Finset V) := fun i j v hv a =>
    Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hv⟩, a⟩
  constructor
  · by_contra h
    push Not at h
    obtain ⟨p, p0, hp⟩ := SharedOnce.exists_normal (Z := S.biUnion fun i => {v ∈ Finset.univ.biUnion L | G.Adj (ray y f u w i) v})
      (Finset.card_biUnion_le.trans (by unfold cross at h; omega)) x
    exact spread hx hT unc C hS p0 fun i hi j v hv a => hp v (Finset.mem_biUnion.2 ⟨i, hi, mem i j v hv a⟩)
  · by_contra h
    push Not at h
    have none : ∀ i ∈ S, ∀ j, ∀ v ∈ L j, G.Adj (ray y f u w i) v → i ∈ ({i ∈ S | 0 < cross G L (ray y f u w i)} : Finset (Fin 12)) := fun i hi j v hv a =>
      Finset.mem_filter.2 ⟨hi, Finset.card_pos.2 ⟨v, mem i j v hv a⟩⟩
    obtain ⟨s, hs⟩ : ∃ s, ∀ i ∈ ({i ∈ S | 0 < cross G L (ray y f u w i)} : Finset (Fin 12)), i = s := by
      rcases Finset.eq_empty_or_nonempty ({i ∈ S | 0 < cross G L (ray y f u w i)} : Finset (Fin 12)) with e | ⟨s, hs⟩
      · exact ⟨0, fun i hi => by rw [e] at hi; simp at hi⟩
      · exact ⟨s, fun i hi => Finset.card_le_one.1 (by omega) _ hi _ hs⟩
    refine spread hx hT unc C hS (hx.ne_zero (ray y f u w s)) fun i hi j v hv a => ?_
    rw [← hs i (none i hi j v hv a)]
    exact hx.orth _ _ a
end

end TwentySevenExtra
