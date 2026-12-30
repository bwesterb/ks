import OddHoles.Statement

/-! # Weights on perfect graphs are marginal probabilities (052, section 1) -/

open Classical

namespace OddHoles
variable {V : Type} {G : SimpleGraph V}

theorem IsPerfect.on [Finite V] {U : Set V} (h : IsPerfect (G.induce U)) : PerfectOn G U := by
  intro s hs m hm
  let s' : Set U := {u | u.1 ∈ s}
  have h1 := h s'
  have h2 : ((G.induce U).induce s').Colorable m := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, h1]
    obtain ⟨K, hK⟩ := ((G.induce U).induce s').exists_isNClique_cliqueNum
    rw [← hK.card_eq]
    have := hm (K.image fun a => a.1.1) (by intro v hv; simp only [Finset.coe_image, Set.mem_image] at hv; obtain ⟨a, -, rfl⟩ := hv; exact a.2)
      (by
        intro a ha b hb hab
        simp only [Finset.coe_image, Set.mem_image] at ha hb
        obtain ⟨a, ha, rfl⟩ := ha
        obtain ⟨b, hb, rfl⟩ := hb
        exact hK.isClique ha hb (fun e => hab (by rw [e])))
    rw [Finset.card_image_of_injective _ (fun a b e => Subtype.ext (Subtype.ext e))] at this
    exact_mod_cast this
  exact h2.of_hom (⟨fun a => ⟨⟨a.1, hs a.2⟩, a.2⟩, fun h => h⟩ : G.induce s →g (G.induce U).induce s')

variable [Fintype V]

omit [Fintype V] in
lemma indep_clique {A K : Finset V} (hA : Indep G A) (hK : G.IsClique K) : (K ∩ A).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  simp only [Finset.mem_inter] at ha hb
  exact hA a ha.2 b hb.2 (hK ha.1 hb.1 hab)

/-- **Replication**, in terms of whole-number weights: weights `a` with sum at most `D` on every clique are covered exactly
by `D` independent sets. -/
theorem cover {U : Set V} (hU : PerfectOn G U) : ∀ n : ℕ, ∀ a : V → ℕ, ∑ v, a v = n → (∀ v, a v ≠ 0 → v ∈ U) → ∀ D : ℕ,
    (∀ K : Finset V, G.IsClique K → ∑ v ∈ K, a v ≤ D) →
    ∃ A : Fin D → Finset V, (∀ i, Indep G (A i)) ∧ ∀ v, (Finset.univ.filter fun i => v ∈ A i).card = a v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn hsupp D hD
  by_cases h1 : ∀ v, a v ≤ 1
  · obtain ⟨c⟩ := hU {v | a v ≠ 0} hsupp D (by
      intro K hK hc
      refine le_trans ?_ (hD K hc)
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.2 (hK hv))
    refine ⟨fun i => {v | ∃ h : a v ≠ 0, c ⟨v, h⟩ = i}, ?_, ?_⟩
    · intro i v hv w hw hvw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
      obtain ⟨h, e⟩ := hv
      obtain ⟨h', e'⟩ := hw
      exact c.valid (v := ⟨v, h⟩) (w := ⟨w, h'⟩) hvw (e.trans e'.symm)
    · intro v
      by_cases h : a v = 0
      · simp [h]
      · have : a v = 1 := le_antisymm (h1 v) (Nat.one_le_iff_ne_zero.2 h)
        rw [this, Finset.card_eq_one]
        refine ⟨c ⟨v, h⟩, ?_⟩
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨_, e⟩ => e.symm, fun e => ⟨h, e.symm⟩⟩
  · push Not at h1
    obtain ⟨x, hx⟩ := h1
    -- one copy of `x` less
    let a' : V → ℕ := fun v => if v = x then a v - 1 else a v
    have a'le : ∀ v, a' v ≤ a v := fun v => by simp only [a']; split_ifs <;> omega
    have a'x : a' x = a x - 1 := by simp [a']
    have sum' : ∀ K : Finset V, x ∈ K → ∑ v ∈ K, a' v + 1 = ∑ v ∈ K, a v := by
      intro K hK
      rw [← Finset.add_sum_erase K a' hK, ← Finset.add_sum_erase K a hK, a'x]
      have : ∑ v ∈ K.erase x, a' v = ∑ v ∈ K.erase x, a v :=
        Finset.sum_congr rfl fun v hv => by simp [a', Finset.ne_of_mem_erase hv]
      omega
    have s1 := sum' Finset.univ (Finset.mem_univ x)
    obtain ⟨A, iA, cA⟩ := ih (∑ v, a' v) (by omega) a' rfl (fun v hv => hsupp v (by have := a'le v; omega)) D
      (fun K hK => (Finset.sum_le_sum fun v _ => a'le v).trans (hD K hK))
    obtain ⟨i₀, hi₀⟩ : ∃ i, x ∈ A i := by
      have : 0 < (Finset.univ.filter fun i => x ∈ A i).card := by rw [cA, a'x]; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.1 this
      exact ⟨i, by simpa using hi⟩
    have posA : ∀ v ∈ A i₀, 1 ≤ a' v := by
      intro v hv
      rw [← cA v]
      exact Finset.card_pos.2 ⟨i₀, by simpa using hv⟩
    -- one independent set less, but `x` stays
    let b : V → ℕ := fun v => if v ∈ A i₀ ∧ v ≠ x then a' v - 1 else a' v
    have ble : ∀ v, b v ≤ a' v := fun v => by simp only [b]; split_ifs <;> omega
    have badd : ∀ v, b v + (if v ∈ A i₀ then 1 else 0) = a v := by
      intro v
      by_cases hv : v ∈ A i₀
      · have := posA v hv
        by_cases e : v = x
        · subst e; simp only [b, hv, a'x, ne_eq, not_true, and_false, ite_false, ite_true]; omega
        · have e2 : a' v = a v := by simp [a', e]
          simp only [b, hv, e, ne_eq, not_false_iff, and_self, ite_true]; omega
      · have e : v ≠ x := fun e => hv (e ▸ hi₀)
        simp [b, hv, a', e]
    obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by have := i₀.2; omega⟩
    have hb : ∀ K : Finset V, G.IsClique K → ∑ v ∈ K, b v ≤ D := by
      intro K hK
      by_contra hlt
      push Not at hlt
      have h2 := Finset.sum_le_sum fun v (_ : v ∈ K) => ble v
      have h3 := hD K hK
      have h4 := Finset.sum_le_sum fun v (_ : v ∈ K) => a'le v
      have xK : x ∉ K := fun h => by have := sum' K h; omega
      have e1 : ∑ v ∈ K, b v + (K ∩ A i₀).card = ∑ v ∈ K, a v := by
        rw [← Finset.sum_congr rfl fun v (_ : v ∈ K) => badd v, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.card_eq_sum_ones]
      -- all the sets meet `K`
      have e2 : ∑ i, (K ∩ A i).card = ∑ v ∈ K, a' v := by
        rw [Finset.sum_congr rfl fun v (_ : v ∈ K) => (cA v).symm]
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      have e3 : ∑ i, (K ∩ A i).card ≤ (K ∩ A i₀).card + D := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have := Finset.sum_le_card_nsmul (Finset.univ.erase i₀) (fun i => (K ∩ A i).card) 1 (fun i _ => indep_clique (iA i) hK)
        simp only [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          Nat.add_sub_cancel] at this
        omega
      omega
    have sb : ∑ v, b v < n := by
      have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => ble v
      omega
    obtain ⟨B, iB, cB⟩ := ih (∑ v, b v) sb b rfl (fun v hv => hsupp v (by have := a'le v; have := ble v; omega)) D hb
    refine ⟨Fin.cons (A i₀) B, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using iA i₀
      · intro j; simpa using iB j
    · intro v
      rw [Finset.card_filter, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.card_filter, cB, add_comm]
      exact badd v

/-- The marginals form a closed set. -/
lemma isClosed_marginals : IsClosed {w : V → ℝ | IsMarginal G w} := by
  have : {f | ∃ A, Indep G A ∧ f = ind A}.Finite :=
    (Set.finite_range (ind : Finset V → V → ℝ)).subset (by rintro f ⟨A, -, rfl⟩; exact ⟨A, rfl⟩)
  exact this.isClosed_convexHull ℝ

/-- **Weights on a perfect graph are marginal probabilities** (the "standard consequence" of 052, section 1).  Only the graph
on the support has to be perfect. -/
theorem marginal {U : Set V} (hU : PerfectOn G U) {w : V → ℝ} (hw : CliqueWeights G w) (hs : ∀ v, w v ≠ 0 → v ∈ U) :
    IsMarginal G w := by
  have step : ∀ D : ℕ, IsMarginal G fun v => (⌊((D + 1 : ℕ) : ℝ) * w v⌋₊ : ℝ) / ((D + 1 : ℕ) : ℝ) := by
    intro D
    have D0 : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨A, iA, cA⟩ := cover hU _ (fun v => ⌊((D + 1 : ℕ) : ℝ) * w v⌋₊) rfl (by
        intro v hv
        refine hs v fun e => hv ?_
        simp [e]) (D + 1) (by
        intro K hK
        have : ((∑ v ∈ K, ⌊((D + 1 : ℕ) : ℝ) * w v⌋₊ : ℕ) : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          calc _ ≤ ∑ v ∈ K, ((D + 1 : ℕ) : ℝ) * w v :=
                Finset.sum_le_sum fun v _ => Nat.floor_le (mul_nonneg D0.le (hw.nonneg v))
            _ = ((D + 1 : ℕ) : ℝ) * ∑ v ∈ K, w v := by rw [Finset.mul_sum]
            _ ≤ ((D + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left (hw.clique K hK) D0.le
            _ = _ := mul_one _
        exact_mod_cast this)
    have e : (fun v => (⌊((D + 1 : ℕ) : ℝ) * w v⌋₊ : ℝ) / ((D + 1 : ℕ) : ℝ)) = ∑ i : Fin (D + 1), (1 / ((D + 1 : ℕ) : ℝ)) • ind (A i) := by
      funext v
      rw [Finset.sum_apply, ← cA v, Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ind, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    show _ ∈ convexHull ℝ _
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_ fun i _ => subset_convexHull ℝ _ ⟨A i, iA i, rfl⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine isClosed_marginals.mem_of_tendsto (f := fun D : ℕ => fun v => (⌊((D + 1 : ℕ) : ℝ) * w v⌋₊ : ℝ) / ((D + 1 : ℕ) : ℝ))
    (b := Filter.atTop) ?_ (Filter.Eventually.of_forall step)
  rw [tendsto_pi_nhds]
  intro v
  have h1 : Filter.Tendsto (fun D : ℕ => ((D + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (hw.nonneg v)).comp h1
  refine this.congr fun D => ?_
  simp [mul_comm]

/-- Expectation: if a sum of nonnegative numbers `L A` is at most `c` on average, some independent set in the mixture has `L A ≤ c`. -/
theorem IsMarginal.exists_le {w : V → ℝ} (h : IsMarginal G w) (L : (V → ℝ) →ₗ[ℝ] ℝ) : ∃ A, Indep G A ∧ L (ind A) ≤ L w := by
  by_contra hn
  push Not at hn
  have : convexHull ℝ {f | ∃ A, Indep G A ∧ f = ind A} ⊆ {f | L w < L f} :=
    convexHull_min (by rintro f ⟨A, hA, rfl⟩; exact hn A hA) (convex_halfSpace_gt L.isLinear _)
  exact absurd (this h) (lt_irrefl (L w))

end OddHoles
