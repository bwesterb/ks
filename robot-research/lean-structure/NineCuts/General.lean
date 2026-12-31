import NineCuts.Main
import NineCuts.Exact

/-!
# Additions and general forms

`level_of_bounds`: the cuts of 027h for any number of bases for which bounds with (1) are known.  `longest_list`: in assertion 3 some list has at least six
members for a pair and at least five for a triple.  `five_reach`, `eight_reach`: overlaps that five, seven and eight bases can exclude.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (height_sum)
open EightMargin (ForcesPole)
open TwoTerminals (absCos Extends)

namespace NineCuts

/-- **The cuts for `n` bases** need only bounds `b j < 1`, `j < n`, for the squared `|cos|` of two directions that cannot both be 1 over at most `j` bases,
with `b i + b j < 1` whenever `i, j ≥ 1` and `i + j ≤ n`. -/
theorem level_of_bounds {n : ℕ} {b : ℕ → ℝ} (h1 : ∀ i, i < n → b i < 1) (h2 : ∀ i j, 1 ≤ i → 1 ≤ j → i + j ≤ n → b i + b j < 1)
    (hb : ∀ {V : Type} (x : V → E) (u w : E) (F : Finset (Finset V)), IsRays x → u ≠ 0 → w ≠ 0 → (∀ t ∈ F, IsBase x t) → F.card < n → ¬Both x u w F →
      cosSq u w ≤ b F.card) : Level n := by
  refine ⟨fun x v F hx hv hF hc => ?_, fun x v a w C D hx hv ha hw hC hD nC nD hc hs => ?_⟩
  · by_contra h
    have := hb x v v F hx hv hv hF hc h
    rw [cosSq_self hv] at this
    linarith [h1 _ hc]
  · by_contra h
    rw [not_or] at h
    have c1 := nC.card_pos
    have c2 := nD.card_pos
    linarith [h2 _ _ c1 c2 hc, hb x v a C hx hv ha hC (by omega) h.1, hb x v w D hx hv hw hD (by omega) h.2]

theorem bud_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 8) : bud i ≤ bud j := by
  have : i ≤ 8 := by omega
  interval_cases j <;> interval_cases i <;> first | exact le_rfl | (simp only [bud]; norm_num)

variable {V : Type} {x : V → E} {v : E} {F : Finset (Finset V)}

/-- The hypotheses of assertion 3 can always be met: all eight other bases exclude `v` together with any active ray of `A`. -/
theorem rest_excludes [DecidableEq V] (hf : ForcesPole x v F) {A : Finset V} {a : V} (ha : a ∈ A)
    (_ : Active x v a) : ¬Both x v (x a) (F.erase A) := by
  rintro ⟨h0, c, c1, c2, c3⟩
  obtain ⟨y, hy, h1⟩ := hf ({a} ∪ c) (noRight_union (by rintro p rfl q rfl hne; exact absurd rfl hne) c1 (by rintro q rfl y hy; exact (c3 y hy).2))
    fun t ht => by
      by_cases e : t = A
      · exact ⟨a, e ▸ ha, Or.inl rfl⟩
      · obtain ⟨y, h2, h3⟩ := c2 t (Finset.mem_erase.2 ⟨e, ht⟩); exact ⟨y, h2, Or.inr h3⟩
  rcases hy with rfl | hy
  · exact h0 h1
  · exact (c3 y hy).1 h1

/-- **The longest list in assertion 3**: some active ray of `A` has a list of at least five bases, and of at least six if one ray of `A` is perpendicular
to `v`. -/
theorem longest_list [DecidableEq V] (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) {A : Finset V} (hA : A ∈ F) (h9 : F.card ≤ 9)
    (H : V → Finset (Finset V)) (h1 : ∀ a ∈ activeRays x v A, H a ⊆ F.erase A) (h2 : ∀ a ∈ activeRays x v A, ¬Both x v (x a) (H a)) :
    (∃ a ∈ activeRays x v A, 5 ≤ (H a).card) ∧ ((∃ r ∈ A, ¬Active x v r) → ∃ a ∈ activeRays x v A, 6 ≤ (H a).card) := by
  classical
  have hB := hF A hA
  have e8 : (F.erase A).card ≤ 8 := by rw [Finset.card_erase_of_mem hA]; omega
  have low : ∀ m ≤ 8, (∀ a ∈ activeRays x v A, (H a).card ≤ m) → ∀ a ∈ A, cosSq v (x a) ≤ bud m ∧ (¬Active x v a → cosSq v (x a) = 0) := by
    intro m hm h a ha
    have b0 : 0 ≤ bud m := by have := bud_mono (Nat.zero_le m) hm; simpa [bud] using this
    by_cases h3 : Active x v a
    · have ha' : a ∈ activeRays x v A := by unfold activeRays; exact Finset.mem_filter.2 ⟨ha, h3⟩
      exact ⟨(budget hx (fun t ht => hF t (Finset.mem_of_mem_erase (h1 a ha' ht))) hm (h a ha') hv (hx.ne_zero a) (h2 a ha')), fun h => absurd h3 h⟩
    · have := cosSq_zero (not_not.1 h3)
      exact ⟨by rw [this]; exact b0, fun _ => this⟩
  obtain ⟨p, q, r, n1, n2, n3, eA⟩ := SimpleGraph.is3Clique_iff.1 hB
  have pA : p ∈ A := by rw [eA]; simp
  have qA : q ∈ A := by rw [eA]; simp
  have rA : r ∈ A := by rw [eA]; simp
  have sum := height_sum hx hv hB pA qA rA n1.ne n2.ne n3.ne
  constructor
  · by_contra hcon
    push Not at hcon
    have l := low 4 (by norm_num) fun a ha => by have := hcon a ha; omega
    have b4 : bud 4 = (558 / 1000) ^ 2 := rfl
    have := (l p pA).1; have := (l q qA).1; have := (l r rA).1
    rw [b4] at *
    norm_num at *
    linarith
  · rintro ⟨s, hs, hs0⟩
    by_contra hcon
    push Not at hcon
    have l := low 5 (by norm_num) fun a ha => by have := hcon a ha; omega
    have b5 : bud 5 = (69 / 100) ^ 2 := rfl
    have l1 := (l p pA).1; have l2 := (l q qA).1; have l3 := (l r rA).1
    have ls := (l s hs).2 hs0
    rw [b5] at l1 l2 l3
    norm_num at l1 l2 l3
    rw [eA] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> linarith

/-- **Five bases** can exclude a pair with `|cos| = 4 √2 / 9 = 0.6285…`; the bound 0.69 of 027g cannot go below that. -/
theorem five_reach : Suffices 5 (4 * √2 / 9) ∧ 6285 / 10000 < 4 * √2 / 9 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · have h := (reached (n := 5) (by norm_num)).suffices
    have e : Real.sin (Θ 5) = 4 * √2 / 9 := by
      have hs : Real.sin α₂ = 1 / 3 := Real.sin_arcsin (by norm_num) (by norm_num)
      have hc : Real.cos α₂ = 2 * √2 / 3 := by
        unfold α₂
        have e : (2 * √2 / 3) ^ 2 = 8 / 9 := by rw [div_pow, mul_pow, h2]; norm_num
        rw [Real.cos_arcsin, show (1 - (1 / 3) ^ 2 : ℝ) = (2 * √2 / 3) ^ 2 by rw [e]; norm_num, Real.sqrt_sq (by positivity)]
      change Real.sin (α₂ + α₂) = _
      rw [Real.sin_add, hs, hc]; ring
    rwa [e] at h
  · have : (14142 / 10000 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith

/-- **Seven, eight and twelve bases** can exclude pairs with `|cos| > 0.8026`, `0.8701` and `0.9988`. -/
theorem more_reach : (∃ p, 8026 / 10000 < p ∧ Suffices 7 p) ∧ (∃ p, 8701 / 10000 < p ∧ Suffices 8 p) ∧ ∃ p, 9988 / 10000 < p ∧ Suffices 12 p := by
  refine ⟨⟨_, lt_of_lt_of_le ?_ e24.low, (reached (n := 7) (by norm_num)).suffices⟩, ⟨_, lt_of_lt_of_le ?_ e34.low, (reached (n := 8) (by norm_num)).suffices⟩,
    ⟨_, lt_of_lt_of_le ?_ e442.low, (reached (n := 12) (by norm_num)).suffices⟩⟩ <;> norm_num

end NineCuts
