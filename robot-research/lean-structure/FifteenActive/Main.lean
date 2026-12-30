import FifteenActive.Contexts
import FifteenActive.Colouring

/-! # Main theorems (math-model 028 and 028b)

Only `sixteen_active` and `degree_add_17_le` use the enumeration, as the hypothesis `Enumeration`. -/

open scoped InnerProductSpace
open TriangleRules

namespace FifteenActive

/-- **Fifteen active rays never occur in a Kochen-Specker system** as a placement of the graph: no
hypothesis about any enumeration.  `p` need not be a ray of the system, and the system may be
infinite.  The colouring that contradicts it has the state at 0. -/
theorem never_fifteen {V : Type} {x : V → E} (hx : IsKS x) {p : E} {l : ℕ → V}
    (hP : Placement (fun i => x (l i)) p) (hl : ∀ v, Active x p v → ∃ i ∈ actives, v = l i) :
    False := by
  obtain ⟨c, hc, hm⟩ := Known.colouring ⟨hx.ne_zero, hx.not_parallel, hl, hP.isExample⟩
  obtain ⟨t, ht, hn⟩ := (ghz_of_isKS hx hP.state).no_choice c hc
  obtain ⟨a, ha, hac⟩ := hm t ht
  exact hn a ha hac

/-- If every GHZ proof has at least `N` active rays, so has every direction `p` in a
Kochen-Specker system. -/
theorem active_of_atLeast {N : ℕ} (h : AtLeast N) {V : Type} {x : V → E} (hx : IsKS x)
    {p : E} (hp : p ≠ 0) [Fintype {w // Active x p w}] : N ≤ Fintype.card {w // Active x p w} :=
  h _ _ _ _ (ghz_of_isKS hx hp).active fun w => w.2

/-- **Sixteen active rays.**  Given the enumeration: in a Kochen-Specker system every direction `p`,
a ray of the system or not, has at least sixteen rays that are neither on the line of `p` nor at a
right angle to `p`. -/
theorem sixteen_active (h : Enumeration) {V : Type} {x : V → E} (hx : IsKS x) {p : E}
    (hp : p ≠ 0) [Fintype {w // Active x p w}] : 16 ≤ Fintype.card {w // Active x p w} := by
  have h15 := active_of_atLeast h.1 hx hp
  by_contra hlt
  obtain ⟨l, hl, hP⟩ := h.2 _ _ _ _ (ghz_of_isKS hx hp).active (fun w => w.2) (by omega)
  refine never_fifteen hx (l := fun i => (l i).1) hP fun v hv => ?_
  obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ ⟨v, hv⟩)
  exact ⟨i, hi, by rw [e]⟩

open Classical in
/-- The rays other than `v`: active for `v`, or joined to `v`. -/
theorem card_active_add_degree {V : Type} [Fintype V] {x : V → E}
    (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (v : V) :
    Fintype.card {w // Active x (x v) w} + (orthGraph x).degree v + 1 = Fintype.card V := by
  have e1 : Fintype.card {w // Active x (x v) w} =
      (Finset.univ.filter fun w => Active x (x v) w).card := Fintype.card_subtype _
  have e2 : (orthGraph x).degree v = (Finset.univ.filter fun w => w ≠ v ∧ ⟪x w, x v⟫_ℝ = 0).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    rw [SimpleGraph.mem_neighborFinset, orthGraph_adj, real_inner_comm]
    simp [ne_comm]
  have e3 : ({v} : Finset V).card = 1 := Finset.card_singleton v
  suffices H : _ + _ + ({v} : Finset V).card = Fintype.card V by rw [e1, e2]; rwa [e3] at H
  rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint, ← Finset.card_univ]
  · congr 1; ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      iff_true]
    by_cases hw : w = v
    · exact Or.inr hw
    · by_cases ho : ⟪x w, x v⟫_ℝ = 0
      · exact Or.inl (Or.inr ⟨hw, ho⟩)
      · exact Or.inl (Or.inl ⟨ho, hn v w (Ne.symm hw)⟩)
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rintro w (hw | hw) rfl
    · exact hw.2 1 (one_smul _ _).symm
    · exact hw.1 rfl
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun w hw hw' => hw.1 hw'.2

open Classical in
/-- **The degree bound** `Δ ≤ n - 17` (math-model 028), given the enumeration. -/
theorem degree_add_17_le (h : Enumeration) {V : Type} [Fintype V] {x : V → E} (hx : IsKS x)
    (v : V) : (orthGraph x).degree v + 17 ≤ Fintype.card V := by
  have h1 := sixteen_active h hx (hx.ne_zero v)
  have h2 := card_active_add_degree hx.not_parallel v
  omega

open Classical in
/-- The degree bound from the number alone: `Δ ≤ n - 1 - N`. -/
theorem degree_of_atLeast {N : ℕ} (h : AtLeast N) {V : Type} [Fintype V] {x : V → E} (hx : IsKS x)
    (v : V) : (orthGraph x).degree v + N + 1 ≤ Fintype.card V := by
  have h1 := active_of_atLeast h hx (hx.ne_zero v)
  have h2 := card_active_add_degree hx.not_parallel v
  omega

/-- A placement is the same as the example up to an orthogonal transformation and lengths; in
particular two placements differ only in this way. -/
theorem rigidity {z : ℕ → E} {p : E} (h : Placement z p) : IsExample z p := h.isExample

end FifteenActive
