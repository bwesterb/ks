import EndpointCaps.Statement
import EndPrices.Price
import Bridge.Rules

/-!
# Counting with three kinds of rays (math-model 031, "Counts")

Class 0: shared (centre), class 1: private in a base with a shared ray (`W`), class 2: in a loose base (`L`).
Everything here is counting in a graph without a ring of four.
-/

namespace EndpointCaps

open Classical TriangleRules
open EndPrices
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The class: 0 shared, 1 private with a shared mate, 2 private without. -/
noncomputable def kind (G : SimpleGraph V) (v : V) : ℕ := if IsShared G v then 0 else if zz G v = 0 then 2 else 1

/-- The number of extra neighbours of class `j`. -/
noncomputable def ends (G : SimpleGraph V) (j : ℕ) (v : V) : ℕ := {u ∈ partners G v | kind G u = j}.card

theorem kind_lt (v : V) : kind G v < 3 := by unfold kind; split_ifs <;> norm_num

theorem kind_zero {v : V} : kind G v = 0 ↔ IsShared G v := by unfold kind; split_ifs <;> simp_all

theorem ends_zero (v : V) : ends G 0 v = qq G v := by
  unfold ends qq; simp only [kind_zero]

theorem mm_eq (v : V) : mm G v = ends G 0 v + ends G 1 v + ends G 2 v := by
  unfold mm ends
  rw [Finset.card_eq_sum_card_fiberwise (f := kind G) (t := Finset.range 3)
    (fun v _ => by simpa using kind_lt v)]
  simp [Finset.sum_range_succ]

/-- The loose bases. -/
noncomputable def Lo (G : SimpleGraph V) : Finset (Finset V) := {t ∈ bases G | dd G t = 0}
/-- The other bases. -/
noncomputable def NL (G : SimpleGraph V) : Finset (Finset V) := {t ∈ bases G | dd G t ≠ 0}

theorem card_Lo_NL : (Lo G).card + (NL G).card = (bases G).card :=
  Finset.card_filter_add_card_filter_not _

theorem card_Lo : (Lo G).card = numWith G 0 := rfl

/-- The number of bases of `B` through `v`. -/
noncomputable def thr (B : Finset (Finset V)) (v : V) : ℕ := {t ∈ B | v ∈ t}.card

/-- A private ray: its base has `zz` shared rays. -/
theorem dd_private (hN : NoSquare G) (hf : Flat G) {v : V} (hv : ¬IsShared G v) {t : Finset V}
    (ht : t ∈ bases G) (hvt : v ∈ t) : dd G t = zz G v := by
  have hz := zz_sum hN v
  have hr := numBases_eq hf v
  rw [if_neg hv] at hz hr
  obtain ⟨s, e⟩ := Finset.card_eq_one.1 hr
  have hs : t ∈ basesAt (bases G) v := mem_basesAt.2 ⟨ht, hvt⟩
  rw [e, Finset.mem_singleton] at hs
  rw [e, Finset.sum_singleton] at hz
  subst hs; omega

theorem dd_shared {v : V} (hv : IsShared G v) {t : Finset V} (hvt : v ∈ t) : dd G t ≠ 0 :=
  (Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hvt, hv⟩⟩).ne'

/-- Class 2: in a loose base. -/
theorem kind_two (hN : NoSquare G) (hf : Flat G) {v : V} {t : Finset V} (ht : t ∈ bases G) (hvt : v ∈ t) :
    kind G v = 2 ↔ dd G t = 0 := by
  unfold kind
  split_ifs with h h'
  · simpa using dd_shared h hvt
  · simpa [dd_private hN hf h ht hvt] using h'
  · simpa [dd_private hN hf h ht hvt] using h'

/-- `2 - a` bases through a ray of class `a` are not loose. -/
theorem thr_NL (hN : NoSquare G) (hf : Flat G) (v : V) : thr (NL G) v = 2 - kind G v := by
  have hr := numBases_eq hf v
  have e : thr (NL G) v = {t ∈ basesAt (bases G) v | dd G t ≠ 0}.card := by
    unfold thr NL SharedWinner.basesAt
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1; ext t; simp only [Finset.mem_filter]; tauto
  rw [e]
  by_cases h : kind G v = 2
  · rw [h]
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht => ?_)
    rw [mem_basesAt] at ht
    simpa using (kind_two hN hf ht.1 ht.2).1 h
  · rw [Finset.filter_true_of_mem fun t ht => ?_]
    · change numBases G v = _
      rw [hr]; unfold kind at h ⊢; split_ifs at h ⊢ <;> simp_all
    · rw [mem_basesAt] at ht
      exact fun h' => h ((kind_two hN hf ht.1 ht.2).2 h')

theorem thr_Lo (hN : NoSquare G) (hf : Flat G) (v : V) : thr (Lo G) v = if kind G v = 2 then 1 else 0 := by
  have h1 : thr (Lo G) v + thr (NL G) v = numBases G v := by
    unfold thr Lo NL numBases SharedWinner.basesAt
    rw [Finset.filter_comm, Finset.filter_comm (p := fun t => dd G t ≠ 0)]
    exact Finset.card_filter_add_card_filter_not _
  have hr := numBases_eq hf v
  rw [thr_NL hN hf, hr] at h1
  unfold kind at *
  split_ifs at * <;> simp_all

/-! ### Two bases have at most one right angle between them -/

/-- The extra pairs from `s` to `t`. -/
noncomputable def between (G : SimpleGraph V) (s t : Finset V) : ℕ :=
  ∑ v ∈ s, {u ∈ partners G v | u ∈ t}.card

theorem between_le (hN : NoSquare G) {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) :
    between G s t ≤ if s = t then 0 else 1 := by
  have e : between G s t = ((s ×ˢ t).filter fun p => Partner G p.1 p.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext u; simp [partners, and_comm]
  rw [e]
  split_ifs with hst
  · subst hst
    refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)).le
    rintro ⟨v, u⟩ hp h
    rw [Finset.mem_product] at hp
    exact (partner_iff.1 h).2 ⟨s, hs, hp.1, hp.2⟩
  refine Finset.card_le_one.2 ?_
  rintro ⟨a, b⟩ h ⟨c, d⟩ h'
  simp only [Finset.mem_filter, Finset.mem_product] at h h'
  obtain ⟨⟨as, bt⟩, ab⟩ := h
  obtain ⟨⟨cs, dt⟩, cd⟩ := h'
  have nt : ∀ {v u : V}, v ∈ s → u ∈ t → Partner G v u → v ∉ t := fun _ hu hp hv =>
    (partner_iff.1 hp).2 ⟨t, ht, hv, hu⟩
  have ns : ∀ {v u : V}, v ∈ s → u ∈ t → Partner G v u → u ∉ s := fun hv _ hp hu =>
    (partner_iff.1 hp).2 ⟨s, hs, hv, hu⟩
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · rw [hbd]
    · exact absurd (mem_of_two hN ht bt dt hbd ab.1 cd.1) (nt as bt ab)
  · by_cases hbd : b = d
    · subst hbd
      exact absurd (mem_of_two hN hs as cs hac ab.1.symm cd.1.symm) (ns as bt ab)
    · exact (hN a d b c (fun h => ns cs dt cd (h ▸ as)) (fun h => ns as bt ab (h ▸ cs)) ab.1
        (adj_of hs as cs hac) (adj_of ht dt bt (Ne.symm hbd)) cd.1.symm).elim

/-- Extra pairs between two lists of bases. -/
theorem sum_between (A B : Finset (Finset V)) :
    ∑ v, thr A v * ∑ u ∈ partners G v, thr B u = ∑ s ∈ A, ∑ t ∈ B, between G s t := by
  have h1 : ∀ v, ∑ u ∈ partners G v, thr B u = ∑ t ∈ B, {u ∈ partners G v | u ∈ t}.card := by
    intro v
    unfold thr
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∀ v, thr A v * ∑ u ∈ partners G v, thr B u =
      ∑ s ∈ A, if v ∈ s then ∑ t ∈ B, {u ∈ partners G v | u ∈ t}.card else 0 := by
    intro v
    rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
  rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter, Finset.filter_univ_mem]
  unfold between
  exact Finset.sum_comm

theorem ends_two (hN : NoSquare G) (hf : Flat G) (v : V) :
    ∑ u ∈ partners G v, thr (Lo G) u = ends G 2 v := by
  simp only [thr_Lo hN hf]; unfold ends; rw [Finset.card_filter]

/-- `∑ (2-a) s ≤ ℓ (T - ℓ)`. -/
theorem sum_beta (hN : NoSquare G) (hf : Flat G) :
    ∑ v, (2 - kind G v) * ends G 2 v ≤ (NL G).card * (Lo G).card := by
  have h := sum_between (G := G) (NL G) (Lo G)
  simp only [ends_two hN hf, thr_NL hN hf] at h
  rw [h, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun s hs => ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun t ht => ?_).trans (by simp)
  refine (between_le hN (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 ht).1).trans ?_
  split_ifs <;> norm_num

/-- `∑ [a = L] s ≤ ℓ (ℓ - 1)`. -/
theorem sum_gamma (hN : NoSquare G) (hf : Flat G) :
    ∑ v, (if kind G v = 2 then ends G 2 v else 0) + (Lo G).card ≤ (Lo G).card * (Lo G).card := by
  have h := sum_between (G := G) (Lo G) (Lo G)
  simp only [ends_two hN hf] at h
  simp only [thr_Lo hN hf, ite_mul, one_mul, zero_mul] at h
  rw [h]
  have : ∀ s ∈ Lo G, ∑ t ∈ Lo G, between G s t + 1 ≤ (Lo G).card := by
    intro s hs
    have h2 : ∑ t ∈ Lo G, between G s t ≤ ∑ t ∈ Lo G, if s = t then 0 else 1 :=
      Finset.sum_le_sum fun t ht => between_le hN (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 ht).1
    have h3 : ∑ t ∈ Lo G, (if s = t then 0 else 1) + ∑ t ∈ Lo G, (if s = t then 1 else 0) = (Lo G).card := by
      rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
    rw [Finset.sum_ite_eq, if_pos hs] at h3
    omega
  have h4 := Finset.sum_le_card_nsmul _ _ _ this
  rw [Finset.sum_add_distrib, smul_eq_mul] at h4
  simpa using h4

/-! ### Bases that contain a neighbour -/

/-- **Bases of a list `B` that contain a neighbour of `v`.** -/
theorem touched_part (hN : NoSquare G) {B : Finset (Finset V)} (hB : B ⊆ bases G) (v : V) :
    ∑ u ∈ G.neighborFinset v, thr B u = {t ∈ B | t ∈ touched G v}.card + thr B v := by
  have h1 : ∑ u ∈ G.neighborFinset v, thr B u = ∑ t ∈ B, {u ∈ t | G.Adj v u}.card := by
    unfold thr
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp [and_comm]
  rw [h1, Finset.sum_congr rfl fun t ht => card_nbrs hN (hB ht) v, Finset.sum_add_distrib,
    ← Finset.card_filter, ← Finset.card_filter]
  rfl

/-- Touched bases that are not loose: at least `r + 2 q + z + (2 - a)`. -/
theorem touched_NL (hN : NoSquare G) (hf : Flat G) (v : V) :
    ends G 1 v + 2 * ends G 0 v + zz G v + (2 - kind G v) ≤ (NL G).card := by
  have h := touched_part hN (B := NL G) (Finset.filter_subset _ _) v
  have hc : {t ∈ NL G | t ∈ touched G v}.card ≤ (NL G).card := Finset.card_filter_le _ _
  rw [thr_NL hN hf] at h
  have sp : ∑ u ∈ G.neighborFinset v, thr (NL G) u =
      ∑ u ∈ mates G v, thr (NL G) u + ∑ u ∈ partners G v, thr (NL G) u := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [mates, partners, SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have : Partner G v u → G.Adj v u := fun h => h.1
      tauto
    · refine Finset.disjoint_left.2 fun u h1 h2 => ?_
      simp only [mates, partners, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.2 h2
  have s1 : ∑ u ∈ partners G v, thr (NL G) u = ends G 1 v + 2 * ends G 0 v := by
    unfold ends
    rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [thr_NL hN hf]
    have := kind_lt (G := G) u
    interval_cases kind G u <;> simp
  have s2 : zz G v + 2 * (2 - kind G v) ≤ ∑ u ∈ mates G v, thr (NL G) u := by
    have e : zz G v = ∑ u ∈ mates G v, if IsShared G u then 1 else 0 := by
      unfold zz; rw [Finset.card_filter]
    by_cases hk : kind G v = 2
    · have : zz G v = 0 := by unfold kind at hk; split_ifs at hk <;> first | assumption | omega
      rw [this, hk]; exact Nat.zero_le _
    have hm : ∀ u ∈ mates G v, 1 + (if IsShared G u then 1 else 0) ≤ thr (NL G) u := by
      intro u hu
      simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and, partner_iff, not_and, not_not] at hu
      obtain ⟨t, ht, h1, h2⟩ := hu.2 hu.1
      have := mt (kind_two hN hf ht h1).2 hk
      have := mt (kind_two hN hf ht h2).1 this
      rw [thr_NL hN hf]
      unfold kind at this ⊢
      split_ifs at this ⊢ <;> simp_all
    have h3 := Finset.sum_le_sum hm
    rw [Finset.sum_add_distrib, ← e, Finset.sum_const, smul_eq_mul, mul_one, card_mates hN,
      numBases_eq hf] at h3
    unfold kind
    split_ifs at h3 ⊢ <;> omega
  rw [sp, s1] at h
  omega

/-- **Rule 1' for the numbers**: `r + k ≤ T - 5`. -/
theorem kk_five {x : V → E} (hx : IsEmbedding G x) (hU : GraphUncolourable G (bases G)) (hf : Flat G)
    (v : V) : kk G v + (if IsShared G v then 2 else 1) + 5 ≤ (bases G).card := by
  have hN := noSquare_of hx
  have h1 := touched_flat hf hN v
  have h0 : numBases G v ≤ 2 := by rcases hf v with h | h <;> omega
  have h2 := rule1' G x hx hU v (by
    refine le_trans (le_of_eq ?_) h0
    unfold numBases SharedWinner.basesAt bases; congr!)
  have h3 : {t ∈ bases G | ∀ u ∈ t, ¬G.Adj v u}.card + (touched G v).card = (bases G).card := by
    rw [add_comm, ← Finset.card_filter_add_card_filter_not (s := bases G) (fun t => ∃ u ∈ t, G.Adj v u)]
    congr 2; ext t; simp
  have h2' : 5 ≤ {t ∈ bases G | ∀ u ∈ t, ¬G.Adj v u}.card := by unfold bases; convert h2
  rw [← numBases_eq hf]
  omega

end EndpointCaps
