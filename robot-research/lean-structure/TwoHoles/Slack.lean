import TwoHoles.Sphere

/-! # The degree identity (3) and the inequality (4) of 052e -/

open Classical TriangleRules OddHoles

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace TwoHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-! ### (3) -/

lemma sum_rZ : ∑ v, (r G v : ℤ) = 3 * (bases G).card := by exact_mod_cast sum_r (G := G)

lemma k_splitZ (h4 : NoFourCycle G) (v : V) : (∑ u ∈ mates G v, (r G u : ℤ)) + ∑ u ∈ extra G v, (r G u : ℤ) = k G v + 2 * r G v := by
  exact_mod_cast k_split h4 v

/-- Mates in ordered pairs: `∑ (r - 1)(r' - 1) = ∑ r r' - 4 R₂ + 6 T`. -/
lemma W_eq (h4 : NoFourCycle G) : ∑ v, ∑ p ∈ mates G v, ((r G v : ℤ) - 1) * ((r G p : ℤ) - 1) =
    ∑ v, ∑ p ∈ mates G v, (r G v : ℤ) * r G p - 4 * ∑ v, (r G v : ℤ) ^ 2 + 6 * (bases G).card := by
  have e : ∀ v p : V, ((r G v : ℤ) - 1) * ((r G p : ℤ) - 1) = (r G v : ℤ) * r G p - r G v - r G p + 1 := fun v p => by ring
  have c : ∀ v, ((mates G v).card : ℤ) = 2 * r G v := fun v => by exact_mod_cast mates_card h4 v
  have h1 : ∑ v, ∑ _p ∈ mates G v, (r G v : ℤ) = 2 * ∑ v, (r G v : ℤ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, c]; ring
  have h2 : ∑ v, ∑ p ∈ mates G v, (r G p : ℤ) = 2 * ∑ v, (r G v : ℤ) ^ 2 := by rw [← h1]; exact swap_mates fun _ p => (r G p : ℤ)
  have h3 : ∑ v, ∑ _p ∈ mates G v, (1 : ℤ) = 6 * (bases G).card := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, c]
    rw [← Finset.mul_sum, sum_rZ]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]; ring

/-- **(3) of 052e.**  The sums over pairs are over ordered pairs here: `2 Eᵣ` and `2 Wᵣ` of the text. -/
theorem three_identity (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) :
    ∑ v, (r G v : ℤ) * far G v = 3 * ((bases G).card : ℤ) ^ 2 + 12 * (bases G).card - 7 * ∑ v, (r G v : ℤ) ^ 2 + ∑ v, (2 * r G v + ex G v : ℤ) * (r G v : ℤ) ^ 2
      - ∑ v, (k G v : ℤ) ^ 2 - 3 * ∑ v, ∑ p ∈ extra G v, (r G v : ℤ) * r G p - 2 * ∑ v, ∑ p ∈ mates G v, ((r G v : ℤ) - 1) * ((r G p : ℤ) - 1) := by
  have a : ∀ v, (r G v : ℤ) * far G v = (bases G).card * r G v + (2 * r G v + ex G v : ℤ) * (r G v : ℤ) ^ 2 - 3 * (r G v : ℤ) ^ 2
      - (∑ p ∈ mates G v, (r G v : ℤ) * k G p + ∑ p ∈ extra G v, (r G v : ℤ) * k G p) - ∑ p ∈ extra G v, (r G v : ℤ) * r G p := by
    intro v
    have : (far G v : ℤ) + 3 * r G v + ((∑ p ∈ mates G v, (k G p : ℤ)) + ∑ p ∈ extra G v, (k G p : ℤ)) + ∑ p ∈ extra G v, (r G p : ℤ) =
        (bases G).card + (2 * r G v + ex G v) * r G v := by exact_mod_cast second_identity h4 nr v
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination (r G v : ℤ) * this
  have b : ∑ v, (∑ p ∈ mates G v, (r G v : ℤ) * k G p + ∑ p ∈ extra G v, (r G v : ℤ) * k G p) = ∑ v, (k G v : ℤ) ^ 2 + 2 * ∑ v, (r G v : ℤ) * k G v := by
    rw [Finset.sum_add_distrib, swap_mates fun v p => (r G v : ℤ) * k G p, swap_extra fun v p => (r G v : ℤ) * k G p, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, k_splitZ h4]; ring
  have c : ∑ v, ∑ p ∈ mates G v, (r G v : ℤ) * r G p + ∑ v, ∑ p ∈ extra G v, (r G v : ℤ) * r G p = ∑ v, (r G v : ℤ) * k G v + 2 * ∑ v, (r G v : ℤ) ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, k_splitZ h4]; ring
  rw [W_eq h4, Finset.sum_congr rfl fun v _ => a v, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, b,
    ← Finset.mul_sum, sum_rZ, ← Finset.mul_sum]
  linear_combination 2 * c

/-! ### Mates, base by base -/

lemma sum_mates (h4 : NoFourCycle G) {M : Type*} [AddCommMonoid M] (v : V) (g : V → M) :
    ∑ u ∈ mates G v, g u = ∑ t ∈ bases G with v ∈ t, ∑ u ∈ t.erase v, g u := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [mem_mates, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨a, w, hw⟩
      rw [mem_cn] at hw
      exact ⟨_, ⟨base_of a hw.1.symm hw.2.symm, by simp⟩, a.ne', by simp⟩
    · rintro ⟨t, ⟨ht, hv⟩, uv, hu⟩
      obtain ⟨w, hw, -⟩ := third_of ht hv hu uv.symm
      exact ⟨adj_of ht hv hu uv.symm, w, hw⟩
  · intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_filter] at hs ht
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    rw [Finset.mem_erase] at hu hu'
    exact hst (base_unique h4 hs.1 ht.1 hu.1 hu.2 hs.2 hu'.2 ht.2)

/-- The shared members of `t` other than `v`. -/
noncomputable def qe (G : SimpleGraph V) (v : V) (t : Finset V) : ℕ := {u ∈ t.erase v | 2 ≤ r G u}.card

lemma zz_eq (h4 : NoFourCycle G) (v : V) : zz G v = ∑ t ∈ bases G with v ∈ t, qe G v t := by
  unfold zz qe; simp only [Finset.card_filter]; exact sum_mates h4 v _

lemma qq_eq {v : V} {t : Finset V} (hv : v ∈ t) : qq G t = qe G v t + if 2 ≤ r G v then 1 else 0 := by
  unfold qq qe; rw [← Finset.insert_erase hv, Finset.filter_insert, Finset.erase_insert (Finset.notMem_erase v t)]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => Finset.notMem_erase v t (Finset.mem_filter.1 h').1)]
  · rfl

lemma qe_le {v : V} {t : Finset V} (ht : t ∈ bases G) (hv : v ∈ t) : qe G v t ≤ 2 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_erase_of_mem hv, (mem_bases.1 ht).card_eq]

lemma qe_two {v : V} {t : Finset V} (ht : t ∈ bases G) (hv : v ∈ t) : qe G v t = 2 ↔ ∀ u ∈ t, u ≠ v → 2 ≤ r G u := by
  have hc : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, (mem_bases.1 ht).card_eq]
  unfold qe
  rw [← hc, Finset.card_filter_eq_iff]
  exact ⟨fun h u hu e => h u (Finset.mem_erase.2 ⟨e, hu⟩), fun h u hu => h u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)⟩

lemma zz_ge (h4 : NoFourCycle G) {v : V} (hv : 2 ≤ r G v) : 2 * cc G v ≤ zz G v := by
  rw [zz_eq h4, mul_comm, ← smul_eq_mul]
  have : {t ∈ bases G | v ∈ t ∧ qq G t = 3} ⊆ {t ∈ bases G | v ∈ t} := fun t ht => by simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset this)
  refine Finset.card_nsmul_le_sum _ _ _ fun t ht => ?_
  rw [Finset.mem_filter] at ht
  have := qq_eq (G := G) ht.2.1
  rw [if_pos hv, ht.2.2] at this; omega

/-- `∑ z` over the shared rays `= 2 b + 6 c`. -/
lemma sum_zz (h4 : NoFourCycle G) : ∑ v ∈ sh G, zz G v = 2 * numQ G 2 + 6 * numQ G 3 := by
  have e1 : ∑ v ∈ sh G, zz G v = ∑ t ∈ bases G, ∑ v ∈ t with 2 ≤ r G v, qe G v t := by
    unfold sh; rw [Finset.sum_filter]
    simp only [zz_eq h4, Finset.sum_filter]
    have : ∀ v, (if 2 ≤ r G v then ∑ t ∈ bases G, if v ∈ t then qe G v t else 0 else 0) = ∑ t ∈ bases G, if v ∈ t then (if 2 ≤ r G v then qe G v t else 0) else 0 := by
      intro v; split_ifs with h
      · rfl
      · simp
    simp only [this]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_filter]; simp
  have e2 : 2 * numQ G 2 + 6 * numQ G 3 = ∑ t ∈ bases G, ((if qq G t = 2 then 2 else 0) + if qq G t = 3 then 6 else 0) := by
    unfold numQ; rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]; simp only [smul_eq_mul]; ring
  rw [e1, e2]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h3 : qq G t ≤ 3 := (Finset.card_filter_le _ _).trans (mem_bases.1 ht).card_eq.le
  have : ∀ v ∈ t.filter (fun v => 2 ≤ r G v), qe G v t = qq G t - 1 := fun v hv => by
    rw [Finset.mem_filter] at hv
    have := qq_eq (G := G) hv.1
    rw [if_pos hv.2] at this; omega
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  change qq G t * _ = _
  interval_cases qq G t <;> rfl

/-- Every base with exactly two shared rays has one private ray, and this ray has two shared mates. -/
lemma num_two (h4 : NoFourCycle G) (cov : ∀ v, 1 ≤ r G v) : ({v | r G v = 1 ∧ zz G v = 2} : Finset V).card = numQ G 2 := by
  have e1 : ({v | r G v = 1 ∧ zz G v = 2} : Finset V).card = ∑ v, ∑ t ∈ bases G, if v ∈ t then (if r G v = 1 ∧ qq G t = 2 then 1 else 0) else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]
    by_cases h1 : r G v = 1
    · obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (show {t ∈ bases G | v ∈ t}.card = 1 from h1)
      have hm : t ∈ {t ∈ bases G | v ∈ t} := by rw [ht]; simp
      rw [zz_eq h4, ht, Finset.sum_singleton, Finset.sum_singleton]
      have := qq_eq (G := G) (Finset.mem_filter.1 hm).2
      rw [if_neg (by omega), add_zero] at this
      rw [this]
    · rw [if_neg (fun h => h1 h.1)]
      exact (Finset.sum_eq_zero fun t _ => if_neg fun h => h1 h.1).symm
  rw [e1, Finset.sum_comm, numQ, Finset.card_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.sum_filter]
  split_ifs with h2
  · have := Finset.card_filter_add_card_filter_not (s := t) (fun u => 2 ≤ r G u)
    rw [(mem_bases.1 ht).card_eq, show (t.filter fun u => 2 ≤ r G u).card = 2 from h2] at this
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, Finset.filter_filter]
    have e : (Finset.univ.filter fun v => v ∈ t ∧ r G v = 1 ∧ qq G t = 2) = t.filter fun u => ¬2 ≤ r G u := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := cov u
      exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega, h2⟩⟩
    rw [e]; omega
  · exact Finset.sum_eq_zero fun v _ => if_neg fun h => h2 h.2

/-! ### Charging the shared pairs -/

/-- The vertices that can charge to `p`: neighbours of `p` outside a base `{p, u, w}` with `u, w` shared. -/
noncomputable def chg (G : SimpleGraph V) (p : V) : Finset V := {v | G.Adj p v ∧ ∃ t ∈ bases G, p ∈ t ∧ v ∉ t ∧ qe G p t = 2}

lemma spoil_sum (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) : ∑ v, r G v * spoil G v ≤ ∑ p, ∑ v ∈ chg G p, r G v := by
  have : ∑ p, ∑ v ∈ chg G p, r G v = ∑ v, ∑ p, if v ∈ chg G p then r G v else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_filter]; simp
  rw [this]
  refine Finset.sum_le_sum fun v _ => ?_
  unfold spoil
  split_ifs with h
  · obtain ⟨u, hu, w, hw, a, ru, rw'⟩ := h
    obtain ⟨p, vp, pu, pw⟩ := parent nr hu hw a
    have hb := base_of pu pw a
    have : v ∈ chg G p := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, vp.symm, _, hb, by simp, ?_, (qe_two hb (by simp)).2 ?_⟩
      · have h1 := (mem_second.1 hu).1; have h2 := (mem_second.1 hw).1
        simp [vp.ne, h1.symm, h2.symm]
      · intro y hy yp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        exacts [absurd rfl yp, ru, rw']
    refine le_trans (by rw [if_pos this, mul_one]) (Finset.single_le_sum (f := fun p => if v ∈ chg G p then r G v else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
  · simp

/-- `(k - 2)(k - 3)`. -/
noncomputable def prod (G : SimpleGraph V) (v : V) : ℤ := ((k G v : ℤ) - 2) * ((k G v : ℤ) - 3)

lemma prod_nonneg (v : V) : 0 ≤ prod G v := by
  unfold prod
  rcases le_or_gt (k G v : ℤ) 2 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

lemma mates_ge (h4 : NoFourCycle G) (cov : ∀ v, 1 ≤ r G v) (v : V) : 2 * r G v + zz G v ≤ ∑ u ∈ mates G v, r G u := by
  rw [← mates_card h4, zz, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ => by have := cov u; split_ifs <;> omega

lemma extra_ge (cov : ∀ v, 1 ≤ r G v) (v : V) : ex G v ≤ ∑ u ∈ extra G v, r G u := by
  rw [ex, Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun u _ => cov u

/-- `k⁰ ≤ k`. -/
lemma k0_le (h4 : NoFourCycle G) (cov : ∀ v, 1 ≤ r G v) (v : V) : k0 G v ≤ k G v := by
  have := k_split h4 v; have := mates_ge h4 cov v; have := extra_ge cov v
  unfold k0; omega

/-- **The charge at one vertex** (052e, section 3, three bullets and the last paragraph). -/
lemma charge (h4 : NoFourCycle G) (cov : ∀ v, 1 ≤ r G v) (p : V) :
    ((∑ v ∈ chg G p, r G v : ℕ) : ℤ) ≤ prod G p + if 2 ≤ r G p then
      (-(max 0 ((k0 G p : ℤ) - 2) * max 0 ((k0 G p : ℤ) - 3)) + if cc G p ≠ 0 then (k0 G p : ℤ) + 2 * r G p - (if cc G p = 1 then 4 else 0) else 0)
      else if zz G p = 2 then 1 else -prod G p := by
  have hk := k_split h4 p
  have hm := mates_ge h4 cov p
  have he := extra_ge cov p
  have h0 := k0_le h4 cov p
  have hall : ∑ v ∈ chg G p, r G v ≤ k G p + 2 * r G p := by
    rw [← k_eq h4]
    exact Finset.sum_le_sum_of_subset fun v hv => by
      have := (Finset.mem_filter.1 hv).2.1; simpa using this
  split_ifs with h2 h1 h3 h5
  · -- exactly one base with three shared rays
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h3
    have hmem : t ∈ {t ∈ bases G | p ∈ t ∧ qq G t = 3} := by rw [ht]; simp
    obtain ⟨tb, pt, q3⟩ := Finset.mem_filter.1 hmem
    have uni : ∀ s ∈ bases G, p ∈ s → qe G p s = 2 → s = t := fun s hs ps q => by
      have : s ∈ {t ∈ bases G | p ∈ t ∧ qq G t = 3} := Finset.mem_filter.2 ⟨hs, ps, by rw [qq_eq ps, if_pos h2, q]⟩
      rw [ht] at this; simpa using this
    have q2 : qe G p t = 2 := by have := qq_eq (G := G) pt; rw [if_pos h2] at this; omega
    have hs := (qe_two tb pt).1 q2
    have tc : (t.erase p).card = 2 := by rw [Finset.card_erase_of_mem pt, (mem_bases.1 tb).card_eq]
    have tm : t.erase p ⊆ mates G p := fun u hu => by
      rw [Finset.mem_erase] at hu
      obtain ⟨w, hw, -⟩ := third_of tb pt hu.2 hu.1.symm
      exact mem_mates.2 ⟨adj_of tb pt hu.2 hu.1.symm, w, hw⟩
    have out : ∀ v ∈ chg G p, G.Adj p v ∧ v ∉ t := fun v hv => by
      obtain ⟨-, a, s, hs, ps, vs, q⟩ := Finset.mem_filter.1 hv
      exact ⟨a, uni s hs ps q ▸ vs⟩
    have low : 4 ≤ ∑ v ∈ t.erase p, r G v := by
      have := Finset.card_nsmul_le_sum (t.erase p) (r G) 2 fun u hu => hs u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
      rw [tc] at this; simpa using this
    have le1 : ∑ v ∈ chg G p, r G v + 4 ≤ k G p + 2 * r G p := by
      refine (Nat.add_le_add_left low _).trans ?_
      rw [← Finset.sum_union, ← k_eq h4]
      · refine Finset.sum_le_sum_of_subset fun v hv => ?_
        rcases Finset.mem_union.1 hv with hv | hv
        · simpa using (out v hv).1
        · simpa using (mem_mates.1 (tm hv)).1
      · rw [Finset.disjoint_left]; exact fun v hv hv' => (out v hv).2 (Finset.mem_of_mem_erase hv')
    have z2 := zz_ge h4 h2
    rw [h3] at z2
    rcases Nat.lt_or_ge (k0 G p) 3 with hlt | hge
    · -- `k⁰ = 2`: all other neighbours are private mates
      have ez : zz G p = 2 := by unfold k0 at hlt; omega
      have ee0 : extra G p = ∅ := Finset.card_eq_zero.1 (by have : ex G p = 0 := by unfold k0 at hlt; omega
                                                            exact this)
      have eqs : t.erase p = {u ∈ mates G p | 2 ≤ r G u} := by
        refine Finset.eq_of_subset_of_card_le (fun u hu => Finset.mem_filter.2 ⟨tm hu, hs u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)⟩) ?_
        rw [tc]; exact ez.le
      have le2 : ∑ v ∈ chg G p, r G v ≤ (mates G p \ t.erase p).card := by
        have sub : chg G p ⊆ mates G p \ t.erase p := fun v hv => by
          obtain ⟨a, vt⟩ := out v hv
          refine Finset.mem_sdiff.2 ⟨?_, fun h => vt (Finset.mem_of_mem_erase h)⟩
          by_contra hn
          have : v ∈ extra G p := mem_extra.2 ⟨a, by
            by_contra h; exact hn (mem_mates.2 ⟨a, Finset.nonempty_iff_ne_empty.2 h⟩)⟩
          rw [ee0] at this; simp at this
        refine (Finset.sum_le_sum_of_subset sub).trans ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum fun v hv => ?_
        rw [Finset.mem_sdiff, eqs, Finset.mem_filter] at hv
        by_contra h; exact hv.2 ⟨hv.1, by omega⟩
      rw [Finset.card_sdiff_of_subset tm, tc, mates_card h4] at le2
      have k02 : (k0 G p : ℤ) = 2 := by unfold k0; rw [ez]; unfold k0 at hlt; push_cast; omega
      have := prod_nonneg (G := G) p
      rw [k02]
      have : ((∑ v ∈ chg G p, r G v : ℕ) : ℤ) ≤ 2 * r G p - 2 := by omega
      push_cast at this
      norm_num; linarith
    · have h0 : (k0 G p : ℤ) ≤ k G p := by exact_mod_cast h0
      have hge : (3 : ℤ) ≤ k0 G p := by exact_mod_cast hge
      have le1 : ((∑ v ∈ chg G p, r G v : ℕ) : ℤ) + 4 ≤ k G p + 2 * r G p := by exact_mod_cast le1
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      unfold prod
      have : (k G p : ℤ) - k0 G p ≤ (k G p - k0 G p) * (k G p + k0 G p - 5) := by
        rcases h0.eq_or_lt with e | e
        · rw [e]; simp
        · nlinarith
      linarith
  · -- at least two such bases
    have z2 := zz_ge h4 h2
    have hge : (3 : ℤ) ≤ k0 G p := by have : 3 ≤ k0 G p := by unfold k0; omega
                                      exact_mod_cast this
    have h0 : (k0 G p : ℤ) ≤ k G p := by exact_mod_cast h0
    have hall : ((∑ v ∈ chg G p, r G v : ℕ) : ℤ) ≤ k G p + 2 * r G p := by exact_mod_cast hall
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    unfold prod
    have : (k G p : ℤ) - k0 G p ≤ (k G p - k0 G p) * (k G p + k0 G p - 5) := by
      rcases h0.eq_or_lt with e | e
      · rw [e]; simp
      · nlinarith
    linarith
  · -- no such base: nothing is charged
    rw [not_not] at h1
    have : chg G p = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun v hv => by
      obtain ⟨-, a, s, hs, ps, vs, q⟩ := Finset.mem_filter.1 hv
      have : s ∈ {t ∈ bases G | p ∈ t ∧ qq G t = 3} := Finset.mem_filter.2 ⟨hs, ps, by rw [qq_eq ps, if_pos h2, q]⟩
      exact absurd h1 (Finset.card_pos.2 ⟨s, this⟩).ne'
    rw [this, Finset.sum_empty]
    have h0 : (k0 G p : ℤ) ≤ k G p := by exact_mod_cast h0
    have g := prod_nonneg (G := G) p
    rcases le_or_gt (k0 G p : ℤ) 3 with h | h
    · rw [max_eq_left (a := (0:ℤ)) (b := (k0 G p : ℤ) - 3) (by linarith)]; simpa using g
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      unfold prod; push_cast; nlinarith
  · -- private, two shared mates
    have r1 : r G p = 1 := by have := cov p; omega
    have le1 : ∑ v ∈ chg G p, r G v ≤ ∑ u ∈ extra G p, r G u := by
      refine Finset.sum_le_sum_of_subset fun v hv => ?_
      obtain ⟨-, a, s, hs, ps, vs, q⟩ := Finset.mem_filter.1 hv
      refine mem_extra.2 ⟨a, ?_⟩
      by_contra h
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 h
      rw [mem_cn] at hw
      obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (show {t ∈ bases G | p ∈ t}.card = 1 from r1)
      have m1 : s ∈ {t ∈ bases G | p ∈ t} := Finset.mem_filter.2 ⟨hs, ps⟩
      have m2 : ({p, v, w} : Finset V) ∈ {t ∈ bases G | p ∈ t} := Finset.mem_filter.2 ⟨base_of a hw.1.symm hw.2.symm, by simp⟩
      rw [ht, Finset.mem_singleton] at m1 m2
      exact vs (by rw [m1, ← m2]; simp)
    have : ((∑ v ∈ chg G p, r G v : ℕ) : ℤ) ≤ k G p - 2 := by omega
    unfold prod; nlinarith [sq_nonneg ((k G p : ℤ) - 3)]
  · -- private, not two shared mates: nothing is charged
    have r1 : r G p = 1 := by have := cov p; omega
    have : chg G p = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun v hv => by
      obtain ⟨-, a, s, hs, ps, vs, q⟩ := Finset.mem_filter.1 hv
      obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (show {t ∈ bases G | p ∈ t}.card = 1 from r1)
      have m1 : s ∈ {t ∈ bases G | p ∈ t} := Finset.mem_filter.2 ⟨hs, ps⟩
      rw [ht, Finset.mem_singleton] at m1
      exact h5 (by rw [zz_eq h4, ht, Finset.sum_singleton, ← m1, q])
    rw [this, Finset.sum_empty]; simp

/-! ### (4) -/

lemma sum_sh (cov : ∀ v, 1 ≤ r G v) (g : V → ℤ) : ∑ v, ((r G v : ℤ) - 1) * g v = ∑ v ∈ sh G, ((r G v : ℤ) - 1) * g v := by
  refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
  have : r G v = 1 := by have := cov v; have : ¬2 ≤ r G v := by simpa [sh] using hv
                         omega
  rw [this]; simp

/-- **(4) of 052e with its slack.**  `∑ r (U + J)` plus the products `(k - 2)(k - 3)` at the private rays in a base with fewer than two other shared rays is at
most the right side of (4). -/
theorem slack (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) (cov : ∀ v, 1 ≤ r G v) :
    ∑ v, (r G v : ℤ) * (far G v + spoil G v) + ∑ v with r G v = 1 ∧ zz G v ≠ 2, prod G v ≤ rhs4 G := by
  have h3 := three_identity h4 nr
  -- K
  have hK : ∑ v, (k G v : ℤ) = ∑ v, (ex G v : ℤ) + ∑ v ∈ sh G, ((r G v : ℤ) - 1) * (2 * r G v + ex G v) := by
    have a : ∀ v, (k G v : ℤ) = (∑ u ∈ mates G v, (r G u : ℤ)) + ∑ u ∈ extra G v, (r G u : ℤ) - 2 * r G v := fun v => by rw [k_splitZ h4]; ring
    rw [← sum_sh cov, Finset.sum_congr rfl fun v _ => a v, Finset.sum_sub_distrib, Finset.sum_add_distrib, swap_mates fun _ u => (r G u : ℤ),
      swap_extra fun _ u => (r G u : ℤ), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have c : ((mates G v).card : ℤ) = 2 * r G v := by exact_mod_cast mates_card h4 v
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, c]; unfold ex; ring
  -- squares
  have hS : ∑ v, (k G v : ℤ) ^ 2 = 5 * ∑ v, (k G v : ℤ) - 6 * Fintype.card V + ∑ v, prod G v := by
    have : ∀ v, (k G v : ℤ) ^ 2 = 5 * k G v - 6 + prod G v := fun v => by unfold prod; ring
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- E₀
  have hE : ∑ v, (ex G v : ℤ) + 2 * ∑ v ∈ sh G, ((r G v : ℤ) - 1) * ex G v ≤ ∑ v, ∑ p ∈ extra G v, (r G v : ℤ) * r G p := by
    have a : ∑ v, ∑ p ∈ extra G v, ((r G v : ℤ) + r G p - 1) ≤ ∑ v, ∑ p ∈ extra G v, (r G v : ℤ) * r G p :=
      Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun p _ => by
        have h1 : (1:ℤ) ≤ r G v := by exact_mod_cast cov v
        have h2 : (1:ℤ) ≤ r G p := by exact_mod_cast cov p
        nlinarith
    refine le_trans (le_of_eq ?_) a
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [swap_extra fun _ p => (r G p : ℤ), ← sum_sh cov, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul]; unfold ex; ring
  -- W₀
  have hW : 2 * ((numQ G 2 : ℤ) + 3 * numQ G 3 + ∑ v ∈ sh G, ((r G v : ℤ) - 2) * zz G v) ≤ ∑ v, ∑ p ∈ mates G v, ((r G v : ℤ) - 1) * ((r G p : ℤ) - 1) := by
    let s : V → ℤ := fun v => if 2 ≤ r G v then 1 else 0
    have a : ∑ v, ∑ p ∈ mates G v, (s v * s p * ((r G v : ℤ) - 2) + s v * s p * ((r G p : ℤ) - 2) + s v * s p) ≤
        ∑ v, ∑ p ∈ mates G v, ((r G v : ℤ) - 1) * ((r G p : ℤ) - 1) :=
      Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun p _ => by
        have h1 : (1:ℤ) ≤ r G v := by exact_mod_cast cov v
        have h2 : (1:ℤ) ≤ r G p := by exact_mod_cast cov p
        simp only [s]
        split_ifs with q1 q2
        · have q1 : (2:ℤ) ≤ r G v := by exact_mod_cast q1
          have q2 : (2:ℤ) ≤ r G p := by exact_mod_cast q2
          nlinarith
        all_goals nlinarith
    refine le_trans (le_of_eq ?_) a
    have zs : ∀ v, ∑ p ∈ mates G v, s v * s p = s v * zz G v := fun v => by
      rw [← Finset.mul_sum]; congr 1; simp only [s, zz, Finset.card_filter]; push_cast; rfl
    have b1 : ∑ v, ∑ p ∈ mates G v, s v * s p * ((r G v : ℤ) - 2) = ∑ v ∈ sh G, ((r G v : ℤ) - 2) * zz G v := by
      unfold sh; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_mul, zs]; simp only [s]; split_ifs <;> ring
    have b2 : ∑ v, ∑ p ∈ mates G v, s v * s p * ((r G p : ℤ) - 2) = ∑ v ∈ sh G, ((r G v : ℤ) - 2) * zz G v := by
      rw [← b1, swap_mates fun v p => s v * s p * ((r G p : ℤ) - 2)]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => by ring
    have b3 : ∑ v, ∑ p ∈ mates G v, s v * s p = 2 * numQ G 2 + 6 * numQ G 3 := by
      rw [Finset.sum_congr rfl fun v _ => zs v]
      have : ((∑ v ∈ sh G, zz G v : ℕ) : ℤ) = 2 * numQ G 2 + 6 * numQ G 3 := by exact_mod_cast sum_zz h4
      rw [← this]; unfold sh; rw [Finset.sum_filter]; push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [s]; split_ifs <;> simp
    simp only [Finset.sum_add_distrib]
    rw [b1, b2, b3]; ring
  -- the charges
  have hJ : ∑ v, (r G v : ℤ) * spoil G v ≤ ∑ v, prod G v + (numQ G 2 - ∑ v with r G v = 1 ∧ zz G v ≠ 2, prod G v) +
      (-∑ v ∈ sh G, max 0 ((k0 G v : ℤ) - 2) * max 0 ((k0 G v : ℤ) - 3) +
        ∑ v ∈ sh G with cc G v ≠ 0, ((k0 G v : ℤ) + 2 * r G v - if cc G v = 1 then 4 else 0)) := by
    have a : ((∑ v, r G v * spoil G v : ℕ) : ℤ) ≤ ((∑ p, ∑ v ∈ chg G p, r G v : ℕ) : ℤ) := by exact_mod_cast spoil_sum h4 nr
    rw [Nat.cast_sum (s := Finset.univ) (f := fun p => ∑ v ∈ chg G p, r G v)] at a
    refine le_trans (le_of_eq (by push_cast; rfl)) (a.trans ((Finset.sum_le_sum fun p _ => charge h4 cov p).trans (le_of_eq ?_)))
    rw [Finset.sum_add_distrib, add_assoc]; congr 1
    rw [← num_two h4 cov, Finset.card_filter, Finset.sum_filter, Finset.sum_filter]
    unfold sh
    rw [Finset.sum_filter, Finset.sum_filter]
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := cov v
    by_cases h2 : 2 ≤ r G v
    · have n1 : r G v ≠ 1 := by omega
      simp only [h2, n1, if_true, false_and, if_false]; ring
    · have n1 : r G v = 1 := by omega
      simp only [h2, n1, if_true, true_and, if_false]
      by_cases z : zz G v = 2 <;> simp [z]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hS, hK] at h3
  unfold rhs4
  simp only
  linarith

/-- **(4) of 052e.** -/
theorem four_ineq (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) (cov : ∀ v, 1 ≤ r G v) (unc : GraphUncolourable G (bases G)) :
    3 * ((bases G).card : ℤ) ≤ ∑ v, (r G v : ℤ) * (far G v + spoil G v) ∧ ∑ v, (r G v : ℤ) * (far G v + spoil G v) ≤ rhs4 G := by
  constructor
  · rw [← sum_rZ]
    refine Finset.sum_le_sum fun v _ => ?_
    have : (1:ℤ) ≤ far G v + spoil G v := by exact_mod_cast one h4 nr unc v
    have : (0:ℤ) ≤ r G v := Int.natCast_nonneg _
    nlinarith
  · have := slack h4 nr cov
    have : 0 ≤ ∑ v with r G v = 1 ∧ zz G v ≠ 2, prod G v := Finset.sum_nonneg fun v _ => prod_nonneg v
    linarith

end TwoHoles
