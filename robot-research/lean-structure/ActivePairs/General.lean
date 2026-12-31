import ActivePairs.Main

/-!
# General form: the contact degrees of chosen endpoints

For ANY choice of one active endpoint in each of `f` pair contexts the contact degrees add up to at least `2 f - 2`.  The main theorem of
056aa is the case `f = 3`: three degrees one would add up to 3, less than 4.  (Not in the text.)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting NineRequired

namespace ActivePairs

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}

open Classical in
/-- Marks at any chosen active endpoints of pair contexts. -/
theorem exists_marks_gen (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) {M : Finset (Finset V)} (hM : M ⊆ pairs x v F)
    (u : Finset V → V) (hu : ∀ t ∈ M, u t ∈ t ∧ ⟪x v, x (u t)⟫_ℝ ≠ 0) :
    ∃ S : Finset V, marked x v F S = M ∧ ∑ a ∈ S, deg x v F a = ∑ t ∈ M, deg x v F (u t) := by
  have sep : ∀ t ∈ M, ∀ s ∈ pairs x v F, u t ∈ s → s = t := by
    intro t ht s hs h
    by_contra ne
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 (hM ht)
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hs
    exact (hu t ht).2 (touched_share hx (hF s b1).1 (hF t a1).1 (hF s b1).2 (hF t a1).2 b2 a2 ne h (hu t ht).1)
  refine ⟨M.image u, ?_, ?_⟩
  · ext t
    constructor
    · intro h
      obtain ⟨h1, a, ha, -, h2⟩ := Finset.mem_filter.1 h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h2
      exact sep s hs t h1 ha ▸ hs
    · exact fun h => Finset.mem_filter.2 ⟨hM h, u t, (hu t h).1, (hu t h).2, Finset.mem_image_of_mem u h⟩
  · rw [Finset.sum_image fun s hs t ht e => sep t ht s (hM hs) (by rw [show u t = u s from e.symm]; exact (hu s hs).1)]

theorem sum_arith {b f m q : ℕ} (hb : b ≤ 9) (hfb : f ≤ b) (hm : m ≤ 36)
    (h3 : 100000000012 + (b - f) * 88546262452 + (9 - b) * 89418754550 ≤ (9 - f) * 100000000012 + m * 485674784 + q * 5726800000)
    (h4 : 100000000014 + (b - f) * 88788620592 + (9 - b) * 89000341586 ≤ (9 - f) * 100000000014 + m * 445812166 + q * 5605600000)
    (h5 : 100000000012 + (b - f) * 89216867955 + (9 - b) * 87405088695 ≤ (9 - f) * 100000000012 + m * 314758474 + q * 5392300000) :
    2 * f ≤ q + 2 ∧ (8 ≤ b → 1 ≤ f → 2 * f ≤ q + 1) := by
  interval_cases b <;> interval_cases f <;> omega

/-- **The degrees of chosen endpoints**: nine bases forbid `v` at one; in every member `t` of a set `M` of pair contexts an active ray `u t` is
chosen.  Then the contact degrees of the chosen rays add up to at least `2 |M| - 2`, and to `2 |M| - 1` if there are eight or nine pair
contexts (and `M` is not empty). -/
theorem degree_sum (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h9 : F.card = 9) {M : Finset (Finset V)}
    (hM : M ⊆ pairs x v F) (u : Finset V → V) (hu : ∀ t ∈ M, u t ∈ t ∧ ⟪x v, x (u t)⟫_ℝ ≠ 0) :
    2 * M.card ≤ ∑ t ∈ M, deg x v F (u t) + 2 ∧
      (8 ≤ (pairs x v F).card → 1 ≤ M.card → 2 * M.card ≤ ∑ t ∈ M, deg x v F (u t) + 1) := by
  classical
  obtain ⟨S, h1, h2⟩ := exists_marks_gen hx hF hM u hu
  have h := inequality_two hx hF hf S
  have m := contacts_le hx hF
  rw [h9, show Nat.choose 9 2 = 36 by decide] at m
  simp only [h1, h2, h9] at h
  exact sum_arith (h9 ▸ Finset.card_le_card (Finset.filter_subset _ _)) (Finset.card_le_card hM) m h.1 h.2.1 h.2.2

end ActivePairs
