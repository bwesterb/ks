import NineCover.Consequences
import TwoZeros.Main

/-!
# Controls

* `nine_needed`: **"nine" cannot be replaced by "eleven"**: twenty rays, covered by their eleven bases, that forbid an external ray.  All other parts of `Blocks` hold.
* `ten_sharp`: one of the 57 graphs has exactly ten contexts, so "more than nine" has no room (section 1).

No list of nine bases that forbids a ray is known to us, so nothing here shows that `Blocks`, or the multiplicity `T - 9` with these data, can occur.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoZeros

namespace NineCover.Examples

theorem ten_sharp : ∃ g ∈ EighteenActive.graphs17, triCount g + g.k = 10 := by decide +kernel

theorem twenty_adj {i j : Fin 20} : (orthGraph twenty).Adj i j ↔ i ≠ j ∧ at21 i j = true :=
  ⟨fun h => ⟨h.1, (twenty_orth i j).1 h.2⟩, fun h => ⟨h.1, (twenty_orth i j).2 h.2⟩⟩

/-- `i` is a label of the triple `s`. -/
def inT (s : ℕ × ℕ × ℕ) (i : Fin 20) : Bool := i.1 == s.1 || i.1 == s.2.1 || i.1 == s.2.2

/-- The labels of the triple `s`. -/
def setT (s : ℕ × ℕ × ℕ) : Finset (Fin 20) := Finset.univ.filter fun i => inT s i = true

/-- The eleven bases as sets of labels. -/
noncomputable def triples11 : Finset (Finset (Fin 20)) := bases20.toFinset.image setT

theorem setT_card : ∀ s ∈ bases20, (setT s).card = 3 := by decide +kernel

theorem setT_inj : ∀ s ∈ bases20, ∀ t ∈ bases20, (∀ i, inT s i = inT t i) → s = t := by decide +kernel

theorem triples11_card : triples11.card = 11 := by
  unfold triples11
  rw [Finset.card_image_of_injOn]
  · decide
  · intro s hs t ht e
    refine setT_inj s (List.mem_toFinset.1 hs) t (List.mem_toFinset.1 ht) fun i => ?_
    have := Finset.ext_iff.1 e i
    simp only [setT, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Bool.eq_iff_iff.2 this

theorem at_all : ∀ i j : Fin 20, at21 i j = true → ∀ k : Fin 20, at21 i k = true → at21 j k = true → bases20.any (fun s => inT s i && inT s j && inT s k) = true := by decide +kernel

theorem all_at : ∀ s ∈ bases20, ∀ i j : Fin 20, inT s i = true → inT s j = true → i ≠ j → at21 i j = true := by decide +kernel

theorem covers : ∀ i : Fin 20, bases20.any (fun s => inT s i) = true := by decide +kernel

theorem twenty_triples : TwoThreefold.bases (orthGraph twenty) = triples11 := by
  ext t
  rw [mem_bases']
  unfold triples11
  rw [Finset.mem_image]
  constructor
  · intro h
    obtain ⟨i, j, l, ij, il, jl, rfl⟩ := Finset.card_eq_three.1 h.card_eq
    obtain ⟨h1, h2, h3⟩ := SimpleGraph.is3Clique_triple_iff.1 h
    obtain ⟨s, hs, k⟩ := List.any_eq_true.1 (at_all i j (twenty_adj.1 h1).2 l (twenty_adj.1 h2).2 (twenty_adj.1 h3).2)
    simp only [Bool.and_eq_true] at k
    refine ⟨s, List.mem_toFinset.2 hs, (Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [setT_card s hs, h.card_eq])).symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    unfold setT
    rcases ha with rfl | rfl | rfl <;> simp [k]
  · rintro ⟨s, hs, rfl⟩
    have hs := List.mem_toFinset.1 hs
    refine ⟨fun a ha b hb n => twenty_adj.2 ⟨n, all_at s hs a b ?_ ?_ n⟩, setT_card s hs⟩
    · exact (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
    · exact (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2

/-- **"Nine" is needed**: twenty rays, the union of their eleven bases, forbid the external ray `X` (at a right angle to the rays 17 and 18). -/
theorem nine_needed : ∃ X : E, X ≠ 0 ∧ Cutting.IsRays twenty ∧ (TwoThreefold.bases (orthGraph twenty)).card = 11 ∧
    (∀ v, ∃ t ∈ TwoThreefold.bases (orthGraph twenty), v ∈ t) ∧ (∀ v, ∀ r : ℝ, X ≠ r • twenty v) ∧
    (∀ c : Set (Fin 20), (∀ a ∈ c, ⟪X, twenty a⟫_ℝ ≠ 0) → (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph twenty).Adj a b) →
      ∃ t ∈ TwoThreefold.bases (orthGraph twenty), ∀ a ∈ t, a ∉ c) ∧ Fintype.card (Fin 20) < 22 := by
  refine ⟨vec20 20, vec_rays.ne_zero 20, ⟨twenty_rays.ne_zero, twenty_rays.not_parallel⟩, by rw [twenty_triples, triples11_card], fun v => by
    obtain ⟨s, hs, k⟩ := List.any_eq_true.1 (covers v)
    rw [twenty_triples]
    exact ⟨setT s, Finset.mem_image_of_mem _ (List.mem_toFinset.2 hs), Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩⟩,
    fun v r => vec_rays.not_parallel ⟨v, by omega⟩ 20 (fun e => by have := congrArg Fin.val e; have := v.2; simp at *; omega) r, fun c c1 c2 => ?_, by simp⟩
  by_contra hcon
  push Not at hcon
  have hc : BowTies.IsColouring twenty Set.univ c := by
    refine ⟨Set.subset_univ _, fun a ha b hb n h => c2 a ha b hb ⟨n, h⟩, fun T hT _ => ?_⟩
    have inj : ∀ i j, i ≠ j → T i ≠ T j := fun i j n e => twenty_rays.ne_zero (T i) ((inner_self_eq_zero (𝕜 := ℝ)).1 (by have := hT i j n; rwa [← e] at this))
    obtain ⟨a, h1, h2⟩ := hcon {T 0, T 1, T 2} (mem_bases'.2 (SimpleGraph.is3Clique_triple_iff.2
      ⟨⟨inj 0 1 (by decide), hT 0 1 (by decide)⟩, ⟨inj 0 2 (by decide), hT 0 2 (by decide)⟩, inj 1 2 (by decide), hT 1 2 (by decide)⟩))
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    exacts [⟨0, h2⟩, ⟨1, h2⟩, ⟨2, h2⟩]
  rcases twenty_forbids c hc with h | h
  · exact c1 17 h ((orth_iff (i := 20) (j := 17) (by omega) (by omega)).2 (by decide))
  · exact c1 18 h ((orth_iff (i := 20) (j := 18) (by omega) (by omega)).2 (by decide))

end NineCover.Examples
