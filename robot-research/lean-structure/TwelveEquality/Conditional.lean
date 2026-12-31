import TwelveEquality.Consequences

/-!
# The theorems with the finite search as a hypothesis (math-model 047b)
-/

open scoped InnerProductSpace
open TriangleRules FrameForest TwelveInterior

namespace TwelveEquality

variable {V : Type} [Fintype V] {x : V → E}

open Classical in
theorem copy_system (hS : Search) (hK : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e)
    (h12 : ({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).card ≤ 12) :
    ∃ e', SignedPerm e e' ∧ ∃ L, (L = ck31 ∨ L = peres33) ∧ HasCopy x ((orthGraph x).cliqueFinset 3) e' L ∧
      ∀ v, (∀ i, ⟪e i, x v⟫_ℝ ≠ 0) → ∃ z ∈ L, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e' z := by
  obtain ⟨h1, h2⟩ := system hK
  exact copy_of_search hS h1 h2 he (({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).image x)
    (Finset.card_image_le.trans h12) fun v hv =>
      ⟨x v, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩), 1, (one_smul _ _).symm⟩

open Classical in
theorem degree_base (hS : Search) (hK : IsKS x) (hn : Fintype.card V ≤ 30) {b : Fin 3 → V}
    (hb : IsFrame (orthGraph x) b) : (orthGraph x).degree (b 0) + (orthGraph x).degree (b 1) +
      (orthGraph x).degree (b 2) + 10 ≤ Fintype.card V := by
  have := base_of_interior hK (m := 13) (fun _ he => thirteen_system hS hK hn he) hb
  omega

open Classical in
theorem degree_pair (hS : Search) (hK : IsKS x) (hn : Fintype.card V ≤ 30) {p q : V}
    (hpq : (orthGraph x).Adj p q) (hc : ¬∃ w, (orthGraph x).Adj p w ∧ (orthGraph x).Adj q w) :
    (orthGraph x).degree p + (orthGraph x).degree q +
      ({v | v ≠ p ∧ v ≠ q ∧ ∃ r s : ℝ, x v = r • x p + s • x q} : Finset V).card + 13 ≤ Fintype.card V :=
  pair_of_interior hK (m := 13) (fun _ he => thirteen_system hS hK hn he) hpq hc

open Classical in
theorem degree_sum (hS : Search) (hK : IsKS x) (hn : Fintype.card V ≤ 30) (T : Finset (Finset V))
    (hT : T ⊆ (orthGraph x).cliqueFinset 3) :
    ∑ v, (T.filter fun t => v ∈ t).card * (orthGraph x).degree v + 10 * T.card ≤ Fintype.card V * T.card := by
  have := sum_of_interior hK (m := 13) (fun _ he => thirteen_system hS hK hn he) T hT
  linarith

end TwelveEquality
