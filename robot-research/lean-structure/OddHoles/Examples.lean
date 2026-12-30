import OddHoles.Main
import Exchange.Examples

/-! # Controls -/

open Classical TriangleRules
open scoped InnerProductSpace

namespace OddHoles.Examples

theorem met_of {V : Type} [Fintype V] {x : V → E} (h : IsKS x) : ∃ T, BowTies.IsRays x ∧ Turns.Bases x T ∧ GraphUncolourable (orthGraph x) T :=
  ⟨_, ks_rays h, ks_bases h, ks_unc h⟩

/-- The hypotheses on the rays can be met: the 31 rays of Conway and Kochen. -/
theorem met : ∃ (x : Fin 31 → E) (T : Finset (Finset (Fin 31))), BowTies.IsRays x ∧ Turns.Bases x T ∧ GraphUncolourable (orthGraph x) T :=
  ⟨Exchange.Examples.ck, met_of Exchange.Examples.ck_isKS⟩

open Exchange.Examples (ck ck_isKS ck_orth dot z tris) in
theorem ck_tris : ∀ a b : Fin 31, a ≠ b → dot (z a) (z b) = 0 → ∀ d, a ≠ d → b ≠ d → dot (z a) (z d) = 0 → dot (z b) (z d) = 0 →
    ∃ t ∈ tris, ∀ u, (u = a ∨ u = b ∨ u = d) ↔ (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) := by decide +kernel

theorem few_of_list {V : Type} [Fintype V] {G : SimpleGraph V} (l : List (V × V × V))
    (h : ∀ a b d, G.Adj a b → G.Adj a d → G.Adj b d → ∃ t ∈ l, ∀ u, (u = a ∨ u = b ∨ u = d) ↔ (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2)) :
    (G.cliqueFinset 3).card ≤ l.length := by
  have sub : G.cliqueFinset 3 ⊆ (l.map fun t => ({t.1, t.2.1, t.2.2} : Finset V)).toFinset := by
    intro t ht
    obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
    obtain ⟨t, h, e⟩ := h a b d h1 h2 h3
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨t, h, by ext u; simpa using (e u).symm⟩
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (by rw [List.length_map]))

theorem small_of {V : Type} [Fintype V] {x : V → E} {n : ℕ} (h : ((orthGraph x).cliqueFinset 3).card ≤ n) (hn : n ≤ 30) : Small x :=
  .inr (.inl (h.trans hn))

open Exchange.Examples (ck ck_isKS ck_orth tris) in
/-- **`Small` can be met**: the 31 rays of Conway and Kochen have at most 17 orthogonal triples.  So `ks_small` holds for them without any
named hypothesis. -/
theorem ck_small : IsKS ck ∧ Small ck :=
  ⟨ck_isKS, small_of (few_of_list tris fun a b d h1 h2 h3 =>
    ck_tris a b h1.1 (ck_orth.1 h1.2) d h2.1 h3.1 (ck_orth.1 h2.2) (ck_orth.1 h3.2)) (by decide +kernel : tris.length ≤ 30)⟩

/-- **Perfection is needed** in `marginal`: the weights 1/2 on a ring of five are clique weights but no marginals of a random
independent set (an independent set has at most two of the five vertices). -/
theorem ring_five : CliqueWeights (SimpleGraph.cycleGraph 5) (fun _ => 1 / 2) ∧ ¬IsMarginal (SimpleGraph.cycleGraph 5) fun _ => 1 / 2 := by
  have adj : ∀ u v : Fin 5, (SimpleGraph.cycleGraph 5).Adj u v ↔ (v = u + 1 ∨ u = v + 1) := by
    intro u v; rw [cyc (le_refl 5)]; revert u v; decide
  have small : ∀ K : Finset (Fin 5), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → (b = a + 1 ∨ a = b + 1)) → K.card ≤ 2 := by decide
  have two : ∀ A : Finset (Fin 5), (∀ a ∈ A, ∀ b ∈ A, ¬(b = a + 1 ∨ a = b + 1)) → A.card ≤ 2 := by decide
  constructor
  · refine ⟨fun _ => by norm_num, fun K hK => ?_⟩
    have := small K fun a ha b hb hab => (adj a b).1 (hK ha hb hab)
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (K.card : ℝ) ≤ 2 := by exact_mod_cast this
    linarith
  · intro h
    obtain ⟨A, hA, hL⟩ := h.exists_le (-∑ v, LinearMap.proj v)
    have h2 := two A fun a ha b hb h => hA a ha b hb ((adj a b).2 h)
    have e : ∑ v, ind A v = A.card := by simp [ind]
    simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.proj_apply, e] at hL
    have : (A.card : ℝ) ≤ 2 := by exact_mod_cast h2
    simp at hL
    linarith

/-- **"No colouring" is needed**: one base has no odd hole, and the empty set meets all of them at cost 0. -/
theorem one_base : ∃ x : Fin 3 → E, BowTies.IsRays x ∧ Turns.Bases x {Finset.univ} ∧ ¬∃ C, IsOddHole (orthGraph x) C := by
  let x : Fin 3 → E := fun i => EuclideanSpace.single i 1
  have o : ∀ i j : Fin 3, i ≠ j → ⟪x i, x j⟫_ℝ = 0 := fun i j h => by
    simp [x, EuclideanSpace.inner_single_left, h]
  refine ⟨x, ⟨fun v h => ?_, fun v w hvw r h => ?_⟩, ?_, ?_⟩
  · have := congrArg norm h; simp [x] at this
  · have := congrArg (fun p => ⟪x w, p⟫_ℝ) h
    simp only [real_inner_smul_right, o w v hvw.symm, mul_zero] at this
    simp [x] at this
  · intro B hB
    rw [Finset.mem_singleton.1 hB]
    exact ⟨fun i _ j _ h => ⟨h, o i j h⟩, rfl⟩
  · rintro ⟨C, k, hk, -, e, -⟩
    have := Fintype.card_le_of_injective e e.injective
    simp at this; omega

end OddHoles.Examples
