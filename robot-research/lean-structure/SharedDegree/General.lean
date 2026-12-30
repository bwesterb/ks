import SharedDegree.Main

/-!
# Other and more general forms

* `graph_form`: any graph without a ring of four edges in place of right angles in real 3-space; angles enter only through the
  hypotheses `Small` and `Fixed`.
* `colourable_iff` (Reduction.lean): the equivalence for **every** decomposition, bases of any size.
* `extra_or_ten`: at most 31 rays without any hypothesis: a ray as in `HasExtra`, or ten bases of the list without a common ray
  that have no colouring.  So of math-model 036 only this case is used.
-/

open Classical
open TriangleRules Exchange Cutting

namespace SharedDegree

/-- **Graph form.**  `T`: cliques of three vertices in a graph without a ring of four; a vertex in two of them lies in no third
and has no neighbour (in the list) outside the two; at most `n ≤ 31` vertices. -/
theorem graph_form {V : Type} [Nonempty V] {G : SimpleGraph V} {T : Finset (Finset V)} (h : Setting G T) {n : ℕ} (hn : n ≤ 31)
    (hc : (T.biUnion id).card ≤ n) (hs : Small G T n) (h7 : Fixed G T) : Colourable G T := by
  obtain ⟨S, P, hP⟩ := exists_decomposition (baseGraph V) T
  exact h.colourable hP hn hc hs h7

/-- **At most 31 rays, no hypothesis**: a ray as in `HasExtra`, or ten bases without a common ray and without a colouring. -/
theorem extra_or_ten {V : Type} (x : V → E) (T : Finset (Finset V)) (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t)
    (hc : (Partial.raysOf T).card ≤ 31) (hu : SevenCaps.Uncolourable x T) :
    HasExtra x T ∨ ∃ F ⊆ T, F.card = 10 ∧ (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) ∧ SevenCaps.Uncolourable x F := by
  by_contra! hno
  obtain ⟨t, ht, -⟩ := hu ∅ (fun a ha => absurd ha (by simp))
  obtain ⟨v, -⟩ := Finset.card_pos.1 (by rw [(hT t ht).2]; norm_num : 0 < t.card)
  have : Nonempty V := ⟨v⟩
  have hs : Small (orthGraph x) T 31 := fun F hF hd hn => by
    by_cases e : F.card = 10
    · have h := hno.2 F hF e hd
      unfold SevenCaps.Uncolourable at h
      push Not at h
      obtain ⟨c, h1, h2⟩ := h
      exact colourable_of h1 h2
    · obtain ⟨c, h1, h2⟩ := Partial.colourPrice10 x F hx (fun t ht => hT t (hF ht)) (by omega)
      exact colourable_of h1 h2
  have hc' : (T.biUnion id).card ≤ 31 := by unfold Partial.raysOf at hc; convert hc
  obtain ⟨c, h1, h2⟩ := graph_form (setting hx hT hno.1) le_rfl hc' hs (fixed hx hT)
  obtain ⟨t, ht, h3⟩ := hu c fun a ha b hb hab e => h1 a ha b hb ⟨hab, e⟩
  obtain ⟨a, ha, hac⟩ := h2 t ht
  exact h3 a ha hac

end SharedDegree
