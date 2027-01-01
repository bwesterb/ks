import EveryRay.Count
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Counting from every ray: the theorems (math-model 077d)
-/

open scoped InnerProductSpace
open Classical

namespace EveryRay

open TriangleRules

variable {V : Type} [Fintype V] {x : V → E}

/-- (4): what the sum (3) at `u` gives above `4 d(u) - 12`. -/
noncomputable def surplus (x : V → E) (u : V) : ℤ :=
  2 * (((basesAt x u).card : ℤ) - 2) * (((nb x u).card : ℤ) - (basesAt x u).card - 3) +
    2 * (closePairs x u).card + (ties x u).card

/-- **(3), (4).** -/
theorem IsRays.surplus_eq (h : IsRays x) (u : V) :
    ((∑ p ∈ nb x u, arm x p u : ℕ) : ℤ) = 4 * (nb x u).card - 12 + surplus x u := by
  have c2 : 2 * (((basesAt x u).card).choose 2 : ℤ) = (basesAt x u).card * ((basesAt x u).card - 1) := by
    have := Nat.cast_choose_two ℚ (basesAt x u).card
    have h2 : (2 : ℚ) * (((basesAt x u).card).choose 2 : ℚ) = (basesAt x u).card * ((basesAt x u).card - 1) := by
      rw [this]; ring
    exact_mod_cast h2
  rw [h.arm_sum u, surplus, h.degree u]
  push_cast
  linear_combination 2 * c2

theorem Covered.nonempty (c : Covered x) (u : V) : (basesAt x u).Nonempty := by
  obtain ⟨B, hB, hu⟩ := c u; exact ⟨B, mem_basesAt.2 ⟨hB, hu⟩⟩

/-- The surplus is at least 0, except at an exceptional ray. -/
theorem IsRays.surplus_nonneg (h : IsRays x) (c : Covered x) {u : V} (hu : ¬Exceptional x u) : 0 ≤ surplus x u := by
  have hr := Finset.card_pos.2 (c.nonempty u)
  have hd := h.degree u
  obtain ⟨hB, hB'⟩ := h.close_count (c.nonempty u)
  unfold surplus
  rcases Nat.lt_or_ge 1 (basesAt x u).card with h2 | h1
  · have : 0 ≤ (((basesAt x u).card : ℤ) - 2) * (((nb x u).card : ℤ) - (basesAt x u).card - 3) := by
      rcases Nat.lt_or_ge 2 (basesAt x u).card with h3 | h3
      · apply mul_nonneg <;> omega
      · have : (basesAt x u).card = 2 := by omega
        rw [this]; norm_num
    nlinarith
  · have r1 : (basesAt x u).card = 1 := by omega
    rw [r1] at hd ⊢
    have : (extra x u).card ≤ (closePairs x u).card + 2 := by
      by_contra hc
      have e : (extra x u).card = (closePairs x u).card + 3 := by omega
      have dis := hB' e
      have : 2 * (closePairs x u).card ≤ (extra x u).card := by
        have hm : ∀ s ∈ closePairs x u, s ⊆ extra x u ∧ s.card = 2 := fun s hs =>
          Finset.mem_powersetCard.1 (Finset.mem_filter.1 hs).1
        have e2 : ((closePairs x u).biUnion id).card = ∑ s ∈ closePairs x u, s.card :=
          Finset.card_biUnion fun s hs t ht n => dis s hs t ht n
        rw [Finset.sum_congr rfl fun s hs => (hm s hs).2, Finset.sum_const, smul_eq_mul] at e2
        have := Finset.card_le_card (Finset.biUnion_subset.2 fun s hs => (hm s hs).1 : (closePairs x u).biUnion id ⊆ extra x u)
        omega
      exact hu ⟨r1, by omega, by omega, by omega, dis⟩
    push_cast
    omega

/-- At an exceptional ray the surplus is `J - 2`, so at least `-2`. -/
theorem IsRays.surplus_exceptional (h : IsRays x) {u : V} (hu : Exceptional x u) :
    surplus x u = (ties x u).card - 2 := by
  obtain ⟨r1, -, -, e, -⟩ := hu
  have hd := h.degree u
  unfold surplus
  rw [r1] at hd ⊢
  push_cast
  omega

/-- **Theorem (1) with all extra terms of par. 3.**  If no independent selection has more than `a`
rays: `n (a - 1) ≥ 8m - 12n + Σ_u (4) + Σ_p max(R_p, L_p)`. -/
theorem IsRays.count_all (h : IsRays x) {a : ℕ} (ha : ∀ S, Indep x S → S.card ≤ a) :
    8 * (pairs x : ℤ) - 12 * Fintype.card V + ∑ u, surplus x u + ∑ p, (max (remoteGain x p) (wider x p) : ℤ) ≤
      Fintype.card V * ((a : ℤ) - 1) := by
  have h1 : ∀ p, 1 + ∑ u ∈ nb x p, arm x p u + max (remoteGain x p) (wider x p) ≤ a := by
    intro p
    obtain ⟨S, hS, -, -, h1⟩ := h.select_remote p
    obtain ⟨S', hS', -, h2⟩ := h.select_wider p
    have := ha S hS; have := ha S' hS'
    omega
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun p _ => h1 p
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h2
  have h3 : ∑ p, ∑ u ∈ nb x p, arm x p u = ∑ u, ∑ p ∈ nb x u, arm x p u :=
    Finset.sum_comm' fun p u => by simp only [mem_nb, Finset.mem_univ, true_and, and_true]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  have h4 : ((∑ u, ∑ p ∈ nb x u, arm x p u : ℕ) : ℤ) = 4 * ((∑ u, (nb x u).card : ℕ) : ℤ) - 12 * Fintype.card V + ∑ u, surplus x u := by
    push_cast
    have := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ) fun u _ => h.surplus_eq u
    push_cast at this
    rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [mul_comm]
  have h5 : ∑ u, (nb x u).card = 2 * pairs x := by
    rw [pairs, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply Finset.sum_congr rfl; intro u _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext y; simp [mem_nb]
  rw [h3] at h2
  have h2 : ((Fintype.card V + ∑ u, ∑ p ∈ nb x u, arm x p u + ∑ p, max (remoteGain x p) (wider x p) : ℕ) : ℤ) ≤
    ((Fintype.card V * a : ℕ) : ℤ) := by exact_mod_cast h2
  rw [h5] at h4
  rw [Nat.cast_add, Nat.cast_add, h4] at h2
  push_cast at h2 ⊢
  linarith

theorem IsRays.surplus_sum (h : IsRays x) (c : Covered x) : -2 * (exceptionals x : ℤ) ≤ ∑ u, surplus x u := by
  have : ∑ u, (if Exceptional x u then (-2 : ℤ) else 0) ≤ ∑ u, surplus x u := by
    apply Finset.sum_le_sum; intro u _
    split_ifs with hu
    · rw [h.surplus_exceptional hu]; omega
    · exact h.surplus_nonneg c hu
  rw [← Finset.sum_filter, Finset.sum_const] at this
  simpa [exceptionals, mul_comm] using this

/-- **Theorem (1) of 077d.**  Distinct real rays, each in a geometric basis, no independent
selection with more than `a` rays: `n (a - 1) ≥ 8m - 12n - 2D`. -/
theorem IsRays.count (h : IsRays x) (c : Covered x) {a : ℕ} (ha : ∀ S, Indep x S → S.card ≤ a) :
    8 * (pairs x : ℤ) - 12 * Fintype.card V - 2 * exceptionals x ≤ Fintype.card V * ((a : ℤ) - 1) := by
  have h1 := h.count_all ha
  have h2 := h.surplus_sum c
  have h3 : 0 ≤ ∑ p, (max (remoteGain x p) (wider x p) : ℤ) :=
    Finset.sum_nonneg fun p _ => le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  linarith

/-- **The table.**  Thirty covered rays, no ten independent: `D ≥ 4m - 300`. -/
theorem IsRays.thirty (h : IsRays x) (c : Covered x) (n : Fintype.card V = 30) (ha : ∀ S, Indep x S → S.card ≤ 9) :
    4 * (pairs x : ℤ) - 300 ≤ exceptionals x := by
  have := h.count c ha
  rw [n] at this; push_cast at this; linarith

/-- **The equality case.**  If `m = 75` and there is no exceptional ray, then at every pole the
construction gives nine rays exactly, and neither enlargement adds a ray. -/
theorem IsRays.thirty_equality (h : IsRays x) (c : Covered x) (n : Fintype.card V = 30)
    (ha : ∀ S, Indep x S → S.card ≤ 9) (m : pairs x = 75) (D : exceptionals x = 0) (p : V) :
    1 + ∑ u ∈ nb x p, arm x p u = 9 ∧ remoteGain x p = 0 ∧ wider x p = 0 ∧ surplus x p = 0 := by
  have h1 : ∀ p, 1 + ∑ u ∈ nb x p, arm x p u + max (remoteGain x p) (wider x p) ≤ 9 := by
    intro p
    obtain ⟨S, hS, -, -, h1⟩ := h.select_remote p
    obtain ⟨S', hS', -, h2⟩ := h.select_wider p
    have := ha S hS; have := ha S' hS'
    omega
  have nn : ∀ u, 0 ≤ surplus x u := fun u => h.surplus_nonneg c fun hu => by
    have : u ∈ Finset.univ.filter fun u => Exceptional x u := by simp [hu]
    rw [Finset.card_eq_zero.1 D] at this; simp at this
  have tot := h.count_all ha
  rw [n, m] at tot
  have s1 : 0 ≤ ∑ u, surplus x u := Finset.sum_nonneg fun u _ => nn u
  have s2 : 0 ≤ ∑ p, (max (remoteGain x p) (wider x p) : ℤ) :=
    Finset.sum_nonneg fun p _ => le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have z1 : ∑ u, surplus x u = 0 := by push_cast at tot; linarith
  have z2 : ∑ p, (max (remoteGain x p) (wider x p) : ℤ) = 0 := by push_cast at tot; linarith
  have e1 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => nn u).1 z1
  have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => le_trans (Nat.cast_nonneg _) (le_max_left _ _)).1 z2 p (Finset.mem_univ _)
  -- the sum of the sizes is 30 * 9
  have sz : ∑ p, (1 + ∑ u ∈ nb x p, arm x p u) = ∑ _p : V, 9 := by
    rw [Finset.sum_add_distrib]
    have h3 : ∑ p, ∑ u ∈ nb x p, arm x p u = ∑ u, ∑ p ∈ nb x u, arm x p u :=
      Finset.sum_comm' fun p u => by simp only [mem_nb, Finset.mem_univ, true_and, and_true]; exact ⟨fun h => h.symm, fun h => h.symm⟩
    have h5 : ∑ u, (nb x u).card = 2 * pairs x := by
      rw [pairs, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      apply Finset.sum_congr rfl; intro u _
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext y; simp [mem_nb]
    have h4 : ((∑ u, ∑ p ∈ nb x u, arm x p u : ℕ) : ℤ) = 4 * ((∑ u, (nb x u).card : ℕ) : ℤ) - 12 * Fintype.card V + ∑ u, surplus x u := by
      push_cast
      have := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ) fun u _ => h.surplus_eq u
      push_cast at this
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [mul_comm]
    rw [h5, m, z1, n] at h4
    rw [h3]
    simp only [Finset.sum_const, Finset.card_univ, n, smul_eq_mul]
    push_cast at h4
    zify; linarith
  have e3 := (Finset.sum_eq_sum_iff_of_le fun p _ => le_trans (Nat.le_add_right _ _) (h1 p)).1 sz p (Finset.mem_univ _)
  have e4 : max (remoteGain x p) (wider x p) = 0 := by exact_mod_cast e2
  exact ⟨e3, by omega, by omega, e1 p (Finset.mem_univ _)⟩

/-- **Hypothesis: the theorem of 077b** (its constants were found by a program).  Thirty distinct
real rays, each in a geometric basis, with at most 74 perpendicular pairs, have ten independent ones. -/
def TenUpTo74 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsRays x → Covered x → Fintype.card V = 30 →
  pairs x ≤ 74 → ∃ S, Indep x S ∧ S.card = 10

/-- **Hypothesis: the theorem of 077c** (proved by hand there).  Thirty distinct real rays with at
least 80 perpendicular pairs have ten independent ones. -/
def TenFrom80 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsRays x → Fintype.card V = 30 →
  80 ≤ pairs x → ∃ S, Indep x S ∧ S.card = 10

/-- **The statement with the table.**  With 077b and 077c: if thirty covered rays have no independent
ten, then `75 ≤ m ≤ 79` and `D` is at least 0, 4, 8, 12, 16. -/
theorem IsRays.remaining (b : TenUpTo74) (c' : TenFrom80) (h : IsRays x) (c : Covered x) (n : Fintype.card V = 30)
    (ha : ¬∃ S, Indep x S ∧ S.card = 10) :
    (pairs x = 75 ∨ pairs x = 76 ∧ 4 ≤ exceptionals x ∨ pairs x = 77 ∧ 8 ≤ exceptionals x ∨
      pairs x = 78 ∧ 12 ≤ exceptionals x ∨ pairs x = 79 ∧ 16 ≤ exceptionals x) := by
  have h1 : ¬pairs x ≤ 74 := fun h' => ha (b V x h c n h')
  have h2 : ¬80 ≤ pairs x := fun h' => ha (c' V x h n h')
  have h3 : ∀ S, Indep x S → S.card ≤ 9 := by
    intro S hS
    by_contra hc
    obtain ⟨R, hR, h10⟩ := Finset.exists_subset_card_eq (show 10 ≤ S.card by omega)
    exact ha ⟨R, fun y hy z hz => hS y (hR hy) z (hR hz), h10⟩
  have := h.thirty c n h3
  omega

/-! ### The weighted version (par. 4) -/

/-- The weight of an independent selection counts the listed bases that it hits. -/
theorem weight_eq {T : Finset (Finset V)} (hT : Realizes x T) {S : Finset V} (hS : Indep x S) :
    ∑ y ∈ S, mult T y = (T.filter fun B => ∃ y ∈ S, y ∈ B).card := by
  unfold mult
  rw [swap_card, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro B hB
  split_ifs with hc
  · obtain ⟨y, yS, yB⟩ := hc
    rw [Finset.card_eq_one]
    refine ⟨y, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨zS, zB⟩
      by_contra n
      exact hS z zS y yS ⟨n, (hT B hB).2.2 z zB y yB n⟩
    · rintro rfl; exact ⟨yS, yB⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hy'; exact hc ⟨y, hy, hy'⟩

/-- In an uncolourable family the weight of an independent selection is at most `T - 1`. -/
theorem weight_lt {T : Finset (Finset V)} (hT : Realizes x T) (hu : VectorUncolourable x T) {S : Finset V}
    (hS : Indep x S) : ∑ y ∈ S, mult T y + 1 ≤ T.card := by
  rw [weight_eq hT hS, Nat.succ_le_iff]
  apply Finset.card_lt_card
  rw [Finset.filter_ssubset]
  obtain ⟨B, hB, h⟩ := hu (S : Set V) fun v hv w hw n e => hS v hv w hw ⟨n, e⟩
  exact ⟨B, hB, fun ⟨y, hy, hy'⟩ => h y hy' hy⟩

/-- **The test, 45 degrees.**  At every pole `p` and for all weights there is an independent selection
`S` from the rays within 45 degrees of `p`, with `p`; a ray within 45 degrees is left out only for a
perpendicular one in `S` that is at least as heavy. -/
theorem IsRays.weighted_cap (h : IsRays x) (p : V) (w : V → ℕ) : ∃ S, Choice x p (cap x p) w S :=
  (h.good_cap p).choice w

/-- **The test with the cutoff of par. 3**: the same for all rays in reach on the arms. -/
theorem IsRays.weighted_reach (h : IsRays x) (p : V) (w : V → ℕ) : ∃ S, Choice x p (reached x p) w S :=
  (h.good_reached p).choice w

/-- **The test for a KS system**: with the multiplicities as weights, the weight at each ray, for both
choices, is at most `T - 1`. -/
theorem IsRays.ks_test (h : IsRays x) {T : Finset (Finset V)} (hT : Realizes x T) (hu : VectorUncolourable x T) (p : V) :
    (∃ S, Choice x p (cap x p) (mult T) S ∧ ∑ y ∈ S, mult T y + 1 ≤ T.card) ∧
      ∃ S, Choice x p (reached x p) (mult T) S ∧ ∑ y ∈ S, mult T y + 1 ≤ T.card := by
  obtain ⟨S, hS⟩ := h.weighted_cap p (mult T)
  obtain ⟨S', hS'⟩ := h.weighted_reach p (mult T)
  exact ⟨⟨S, hS, weight_lt hT hu hS.indep⟩, S', hS', weight_lt hT hu hS'.indep⟩

end EveryRay
