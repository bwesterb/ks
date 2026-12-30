import EighteenActive.Nine

/-! # The average over all directions with a ray in three or more bases (math-model 034c, inequality (1))

Units: `A = 0.0155524`.  A ray in one base costs `m A`, in two `(2 m + z) A` (`FrameForest.cost_any`), in
`k ≥ 3` bases `0.0117 k + 0.0119 (m + z)` (`SevenStarts.loss_six`; the text has `(m + z + 0.6 k) A`).
`z`: the number of shared rays at a right angle. -/

open scoped InnerProductSpace
open Classical TriangleRules FrameForest
open NoFourfold (Covered Shared through Event Extra)
open TakeOver PatternRule FlatBudget MeasureTheory

namespace EighteenActive

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

/-- The shared rays: in two or more bases. -/
noncomputable def shared (G : SimpleGraph V) : Finset V := {v | 2 ≤ k G v}

omit [Fintype V] in
lemma nf_square (hS : FrameForest.NoSquare G) : NoFourfold.NoSquare G := by
  intro a b c d ab bc cd da
  by_contra h
  push Not at h
  exact hS a c b d h.1 h.2 ab da.symm bc.symm cd

lemma mem_shared {v : V} : v ∈ shared G ↔ 2 ≤ k G v := by simp [shared]

lemma shared_k {v : V} : Shared (bases G) v ↔ 2 ≤ k G v := FlatBudget.shared_iff

/-- The rays that win a base and are beaten: the event of FlatBudget is part of that of NoFourfold. -/
lemma lo_sub (hT : ∀ t ∈ bases G, G.IsNClique 3 t) (hL : Linear (bases G)) (v : V) :
    Lo G (bases G) x v ⊆ Event G (bases G) x v := by
  rintro p ⟨t, ht, hw, u, hu, hb⟩
  have ht' := FlatBudget.mem_through.1 ht
  refine ⟨⟨t, ht'.1, ht'.2, hw⟩, u, ?_, hb⟩
  have hv : Covered (bases G) v := ⟨t, ht'⟩
  rcases Finset.mem_union.1 ((counts_mem hT hL ht).1 hu) with h | h
  · obtain ⟨h1, -, h3⟩ := mem_ext.1 h
    exact ⟨h1.1, h3, Or.inl h1.2⟩
  · obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨hst, hs⟩ := Finset.mem_erase.1 hs
    have hs' := FlatBudget.mem_through.1 hs
    obtain ⟨h1, h2, h3⟩ := mem_mt.1 h
    obtain ⟨r, hr, -, -, -, hur, -⟩ := h3
    exact ⟨(hT s hs'.1).isClique hs'.2 h2 h1.symm, ⟨r, hr, hur⟩,
      Or.inr ⟨⟨s, hs'.1, t, ht'.1, hst, hs'.2, ht'.2⟩, (mem_mt.1 h).2.2⟩⟩

/-- **A ray in `k ≥ 2` bases**: `0.0117 k + 0.0119 (m + z)`. -/
lemma cost_high (hx : TakeOver.Position G x) (hT : ∀ t ∈ bases G, G.IsNClique 3 t)
    (hL : Linear (bases G)) {v : V} (hv : 2 ≤ k G v) :
    dir.real (Lo G (bases G) x v) ≤
      0.0117 * k G v + 0.0119 * ((FlatBudget.ext G (bases G) v).card + dg G (shared G) v) := by
  have hc : Covered (bases G) v := FlatBudget.covered_iff.2 (le_trans (by norm_num) hv)
  have b := (NoFourfold.bounds x G _ hx hT v hc).2.1 (Real.pi / 6) (by positivity)
    (by linarith [Real.pi_pos])
  have h0 := (measureReal_mono (lo_sub hT hL v) (measure_ne_top _ _)).trans b
  have m : NoFourfold.beaters G (bases G) v ≤ (FlatBudget.ext G (bases G) v).card + dg G (shared G) v := by
    refine le_trans (Finset.card_le_card fun u hu => ?_) (Finset.card_union_le _ _)
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
    rcases h3 with h3 | h3
    · exact Finset.mem_union_left _ (mem_ext.2 ⟨⟨h1, h3⟩, hc, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_shared.2 (shared_k.1 h3.2), h1⟩)
  have m' : (NoFourfold.beaters G (bases G) v : ℝ) ≤
      (FlatBudget.ext G (bases G) v).card + dg G (shared G) v := by exact_mod_cast m
  have a1 := mul_le_mul_of_nonneg_left SevenStarts.loss_six.1 (Nat.cast_nonneg (α := ℝ) (k G v))
  have a2 := mul_le_mul_of_nonneg_left SevenStarts.loss_six.2
    (Nat.cast_nonneg (α := ℝ) (NoFourfold.beaters G (bases G) v))
  change _ ≤ (k G v : ℝ) * _ + _ at h0
  linarith

/-- The shared mates are shared neighbours. -/
lemma Z_le (hT : ∀ t ∈ bases G, G.IsNClique 3 t) (hL : Linear (bases G)) (v : V) :
    Z (bases G) v ≤ dg G (shared G) v := by
  have h := card_blk (G := G) hL (Finset.Subset.refl (through (bases G) v))
  change _ = _ + Z (bases G) v at h
  have h2 : ((through (bases G) v).biUnion fun s => mt (bases G) s v).card = Z (bases G) v := by
    unfold blk at h
    rw [Finset.card_union_of_disjoint] at h
    · omega
    · refine Finset.disjoint_left.2 fun u hu hu' => ?_
      obtain ⟨s, hs, h'⟩ := Finset.mem_biUnion.1 hu'
      have hs' := FlatBudget.mem_through.1 hs
      exact (mem_ext.1 hu).1.2 s hs'.1 hs'.2 (mem_mt.1 h').2.1
  rw [← h2]
  refine Finset.card_le_card fun u hu => ?_
  obtain ⟨s, hs, h'⟩ := Finset.mem_biUnion.1 hu
  obtain ⟨h1, h3, h4⟩ := mem_mt.1 h'
  have hs' := FlatBudget.mem_through.1 hs
  exact Finset.mem_filter.2 ⟨mem_shared.2 (shared_k.1 h4), (hT s hs'.1).isClique hs'.2 h3 h1.symm⟩

/-- `∑ D(B) = ∑ k (m + k - 1)`, any multiplicities. -/
theorem sum_D_any : ∑ t ∈ bases G, D G t = ∑ v, k G v * (m G v + (k G v - 1)) := by
  simp only [D, k, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- **Inequality (1) of math-model 034c** for a system of rays in space without a colouring, every ray
in a base, some ray in three or more bases; `n` and the number of bases are arbitrary.
`67 ≤ ∑ D(B) + ∑ (z - 2)`, the second sum over the shared rays. -/
theorem sixty_seven (hx : BowTies.IsRays x) (hc : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t)
    (hG : GraphUncolourable (orthGraph x) (bases (orthGraph x))) (h3 : ∃ v, 3 ≤ k (orthGraph x) v) :
    67 + 2 * (shared (orthGraph x)).card ≤ ∑ t ∈ bases (orthGraph x), D (orthGraph x) t +
      SevenStarts.pairs (orthGraph x) (shared (orthGraph x)) (shared (orthGraph x)) := by
  set G := orthGraph x with hGdef
  have hp : TakeOver.Position G x := FlatBudget.pos_of (embedding hx)
  have hT : ∀ t ∈ bases G, G.IsNClique 3 t := fun t ht => isBase ht
  have hL : Linear (bases G) := FlatBudget.linear_of_embedding (embedding hx) hT
  have k1 : ∀ v, 1 ≤ k G v := fun v => by obtain ⟨t, ht, hv⟩ := hc v; exact one_le_k ht hv
  obtain ⟨v0, hv0⟩ := h3
  -- the bound for one ray
  have one : ∀ v, dir.real (Lo G (bases G) x v) + (if v = v0 then 0.0271 else 0) ≤
      0.0155524 * ((k G v * (m G v + (k G v - 1)) : ℕ) +
        if v ∈ shared G then (dg G (shared G) v : ℝ) - 2 else 0) := by
    intro v
    have hk := k1 v
    obtain ⟨j, hj⟩ : ∃ j, k G v = j + 1 := ⟨k G v - 1, by omega⟩
    have z0 : (0:ℝ) ≤ dg G (shared G) v := Nat.cast_nonneg _
    have m0 : (0:ℝ) ≤ m G v := Nat.cast_nonneg _
    rcases le_or_gt (k G v) 2 with h2 | h2
    · rw [ite_eq_right (show v ≠ v0 by rintro rfl; omega)]
      have c := cost_any hp hT hL (v := v) h2
      rw [ext_card hc] at c
      change _ ≤ 155524 / 10 ^ 7 * ((k G v : ℝ) * (m G v : ℝ) + _) at c
      have hz : (zs (bases G) v : ℝ) ≤ if v ∈ shared G then (dg G (shared G) v : ℝ) else 0 := by
        unfold zs
        by_cases hs : v ∈ shared G
        · rw [ite_eq_left hs, ite_eq_left (shared_k.2 (mem_shared.1 hs))]
          exact_mod_cast Z_le hT hL v
        · rw [ite_eq_right hs, ite_eq_right fun h => hs (mem_shared.2 (shared_k.1 h))]; simp
      by_cases hs : v ∈ shared G
      · rw [ite_eq_left hs] at hz ⊢
        have hk2 : k G v = 2 := le_antisymm h2 (mem_shared.1 hs)
        rw [hk2] at c ⊢
        push_cast at c ⊢
        linarith
      · rw [ite_eq_right hs] at hz ⊢
        have hk1 : k G v = 1 := by have := mt mem_shared.2 hs; omega
        rw [hk1] at c ⊢
        push_cast at c ⊢
        linarith
    · have hs : v ∈ shared G := mem_shared.2 (by omega)
      have c := cost_high hp hT hL (v := v) (by omega)
      rw [ext_card hc] at c
      rw [ite_eq_left hs]
      have i0 : (if v = v0 then (0.0271:ℝ) else 0) ≤ 0.0271 := by split_ifs <;> norm_num
      obtain ⟨i, hi⟩ : ∃ i, k G v = i + 3 := ⟨k G v - 3, by omega⟩
      rw [hi] at c ⊢
      rw [show i + 3 - 1 = i + 2 by omega]
      push_cast at c ⊢
      have p0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
      nlinarith [mul_nonneg p0 m0, mul_nonneg p0 p0]
  have h := FlatBudget.cover hp hT hG
  have h1 : (1:ℝ) ≤ ∑ v, dir.real (Lo G (bases G) x v) :=
    h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => measureReal_nonneg)
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) => one v
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ v0, ite_eq_left (Finset.mem_univ _),
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Nat.cast_sum, ← sum_D_any, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_sub_distrib, ← Nat.cast_sum, ← pairs_dg,
    Finset.sum_const, nsmul_eq_mul] at h2
  by_contra hlt
  have h5 : ((∑ t ∈ bases G, D G t : ℕ) : ℝ) + (SevenStarts.pairs G (shared G) (shared G) : ℕ) + 1 ≤
      67 + 2 * ((shared G).card : ℝ) := by exact_mod_cast (not_le.1 hlt)
  linarith

end EighteenActive
