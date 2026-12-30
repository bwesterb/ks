import HighMultiplicity.Raw

/-!
# The counts (046g, section 2)

`mate_count`: two shared rays have at most one common shared mate, and two shared rays of one base have one only if the base has three shared
rays.  The rest: sums over the shared rays.
-/

open scoped InnerProductSpace

namespace HighMultiplicity

open Classical TriangleRules
open FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (cm priv)

variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- The shared mates of `v`. -/
noncomputable def mates (T : Finset (Finset V)) (v : V) : Finset V := (through T v).biUnion fun s => mt T s v

lemma mem_mates {v u : V} : u ∈ mates T v ↔ ∃ t ∈ T, v ∈ t ∧ u ∈ t ∧ u ≠ v ∧ Shared T u := by
  simp only [mates, Finset.mem_biUnion, mem_through, mem_mt]
  exact exists_congr fun t => by tauto

lemma card_mates (hL : Linear T) (v : V) : (mates T v).card = zz T v := by
  unfold mates zz
  rw [Finset.card_biUnion]
  · rfl
  · intro s hs t ht hst
    refine Finset.disjoint_left.2 fun u h1 h2 => hst ?_
    obtain ⟨h3, h4, -⟩ := mem_mt.1 h1
    obtain ⟨-, h5, -⟩ := mem_mt.1 h2
    exact hL.eq (mem_through.1 hs).1 (mem_through.1 ht).1 h3 h4 (mem_through.1 hs).2 h5 (mem_through.1 ht).2

variable [Fintype V]

/-- **(2) of 046g.** -/
theorem mate_count : MateCount := by
  intro V _ x G T hx hT
  have hL : Linear T := linear_of_embedding hx hT
  set S : Finset V := Finset.univ.filter (Shared T) with hS
  have mS : ∀ v, v ∈ S ↔ Shared T v := fun v => by simp [hS]
  have adj : ∀ v u, u ∈ mates T v → G.Adj v u := fun v u h => by
    obtain ⟨t, ht, h1, h2, h3, -⟩ := mem_mates.1 h
    exact (hT t ht).isClique h1 h2 h3.symm
  have shm : ∀ v u, u ∈ mates T v → Shared T u := fun v u h => by
    obtain ⟨t, ht, h1, h2, h3, h4⟩ := mem_mates.1 h; exact h4
  set D : Finset (V × V) := S.offDiag.filter fun q => ∃ t ∈ T, q.1 ∈ t ∧ q.2 ∈ t with hD
  set D3 : Finset (V × V) := (T.filter fun t => (sharedIn T t).card = 3).biUnion fun t => (sharedIn T t).offDiag with hD3
  have c3 : D3.card ≤ 6 * bases T 3 := by
    refine (Finset.card_biUnion_le_card_mul _ _ 6 fun t ht => ?_).trans_eq (mul_comm _ _)
    rw [Finset.offDiag_card, (Finset.mem_filter.1 ht).2]
  have cD : ∑ v ∈ S, zz T v ≤ D.card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := D) (t := S) (f := fun q : V × V => q.1) fun q hq =>
      (Finset.mem_offDiag.1 (Finset.mem_filter.1 hq).1).1
    rw [h]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← card_mates hL]
    refine Finset.card_le_card_of_injOn (fun u => (v, u)) (fun u hu => ?_) fun a _ b _ h => (Prod.mk.inj h).2
    have hu : u ∈ mates T v := hu
    obtain ⟨t, ht, h1, h2, h3, h4⟩ := mem_mates.1 hu
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hv, (mS u).2 h4, h3.symm⟩, t, ht, h1, h2⟩, rfl⟩)
  have cX : ∑ v ∈ S, (mates T v).offDiag.card = (S.biUnion fun v => (mates T v).offDiag).card := by
    rw [Finset.card_biUnion]
    intro v _ w _ hvw
    refine Finset.disjoint_left.2 fun q h1 h2 => hvw ?_
    obtain ⟨a1, a2, a3⟩ := Finset.mem_offDiag.1 h1
    obtain ⟨b1, b2, -⟩ := Finset.mem_offDiag.1 h2
    exact square hx (adj _ _ a1).symm (adj _ _ a2) (adj _ _ b2).symm (adj _ _ b1) a3
  have sub : (S.biUnion fun v => (mates T v).offDiag) ⊆ S.offDiag \ (D \ D3) := by
    intro q hq
    obtain ⟨v, hv, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨a1, a2, a3⟩ := Finset.mem_offDiag.1 hq
    refine Finset.mem_sdiff.2 ⟨Finset.mem_offDiag.2 ⟨(mS _).2 (shm _ _ a1), (mS _).2 (shm _ _ a2), a3⟩, fun h => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
    obtain ⟨-, t, ht, b1, b2⟩ := Finset.mem_filter.1 h1
    obtain ⟨w, w1, w2, e⟩ := TakeOver.third (hT t ht) b1 b2 a3
    have vw : v = w := square hx (adj _ _ a1).symm (adj _ _ a2) w2 w1.symm a3
    refine h2 (Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2 ⟨ht, ?_⟩, Finset.mem_offDiag.2
      ⟨Finset.mem_filter.2 ⟨b1, shm _ _ a1⟩, Finset.mem_filter.2 ⟨b2, shm _ _ a2⟩, a3⟩⟩)
    have : sharedIn T t = t := Finset.filter_true_of_mem fun u hu => by
      rw [e] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact shm _ _ a1
      · exact shm _ _ a2
      · rw [← vw]; exact (mS _).1 hv
    rw [this, (hT t ht).card_eq]
  have DS : D \ D3 ⊆ S.offDiag := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have h1 := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset DS, ← cX] at h1
  have h2 : D.card - D3.card ≤ (D \ D3).card := Finset.le_card_sdiff _ _
  have h3 : (D \ D3).card ≤ S.offDiag.card := Finset.card_le_card DS
  have e : ∑ v ∈ S, zz T v ^ 2 = ∑ v ∈ S, (mates T v).offDiag.card + ∑ v ∈ S, zz T v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.offDiag_card, card_mates hL, sq, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have o : S.offDiag.card = numSh T * (numSh T - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]; rfl
  show ∑ v ∈ S, zz T v ^ 2 ≤ _
  rw [e, ← o]; omega

/-! ### Sums -/

/-- The occurrences with `k` shared rays, `k` for each such base. -/
lemma sum_occ (k : ℕ) : ∑ v with Shared T v, occ T k v = k * bases T k := by
  have h := sum_swap (T := T) (Shared T) fun _ s => if (sharedIn T s).card = k then 1 else 0
  have e : ∀ v, ∑ s ∈ through T v, (if (sharedIn T s).card = k then 1 else 0) = occ T k v := fun v => by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; rfl
  simp only [e] at h
  rw [h]; unfold bases
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_const, smul_eq_mul]
  split_ifs with hk
  · rw [mul_one, mul_one]; exact hk
  · simp

omit [Fintype V] in
/-- `z = b + 2c`, and `b + c ≤ r`. -/
lemma zz_eq (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (hv : Shared T v) : zz T v = occ T 2 v + 2 * occ T 3 v ∧
    occ T 2 v + occ T 3 v ≤ mult T v := by
  unfold zz occ mult
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  have q : ∀ t ∈ through T v, 1 ≤ (sharedIn T t).card ∧ (sharedIn T t).card ≤ 3 ∧ cm T t v = (sharedIn T t).card - 1 := fun t ht =>
    ⟨Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 ht).2, hv⟩⟩, card_sharedIn_le hT (mem_through.1 ht).1, card_mt ht hv⟩
  constructor
  · refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := q t ht
    rw [h3]; split_ifs <;> omega
  · refine Finset.sum_le_sum fun t _ => ?_
    split_ifs <;> omega

omit [Fintype V] in
/-- `j` is `2` with a wholly shared base, else `1` with a base of two shared rays, else `0`. -/
lemma most_eq (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (hv : Shared T v) :
    most T v = if 0 < occ T 3 v then 2 else if 0 < occ T 2 v then 1 else 0 := by
  have q : ∀ t ∈ through T v, 1 ≤ (sharedIn T t).card ∧ (sharedIn T t).card ≤ 3 ∧ cm T t v = (sharedIn T t).card - 1 := fun t ht =>
    ⟨Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 ht).2, hv⟩⟩, card_sharedIn_le hT (mem_through.1 ht).1, card_mt ht hv⟩
  unfold most occ
  split_ifs with h3 h2
  · obtain ⟨t, ht⟩ := Finset.card_pos.1 h3
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    refine le_antisymm (Finset.sup_le fun s hs => by have := q s hs; omega) ?_
    have h4 : cm T t v ≤ _ := Finset.le_sup (f := fun t => cm T t v) h1
    have := q t h1; omega
  · obtain ⟨t, ht⟩ := Finset.card_pos.1 h2
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    refine le_antisymm (Finset.sup_le fun s hs => ?_) ?_
    · have := q s hs
      have n3 : (sharedIn T s).card ≠ 3 := fun h => h3 (Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩)
      omega
    · have h4 : cm T t v ≤ _ := Finset.le_sup (f := fun t => cm T t v) h1
      have := q t h1; omega
  · refine Nat.le_zero.1 (Finset.sup_le fun s hs => ?_)
    have := q s hs
    have n3 : (sharedIn T s).card ≠ 3 := fun h => h3 (Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩)
    have n2 : (sharedIn T s).card ≠ 2 := fun h => h2 (Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩)
    omega

/-- `n = p + h`. -/
lemma card_rays : (T.biUnion id).card = (priv T).card + numSh T := by
  have e : T.biUnion id = priv T ∪ Finset.univ.filter (Shared T) := by
    ext v
    simp only [Finset.mem_biUnion, id, Finset.mem_union, priv, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, hv⟩
      by_cases h : Shared T v
      · exact Or.inr h
      · exact Or.inl ⟨⟨t, ht, hv⟩, h⟩
    · rintro (⟨h, -⟩ | h)
      · exact h
      · exact covered_iff.2 (by have := shared_iff.1 h; omega)
  rw [e, Finset.card_union_of_disjoint]
  · rfl
  · exact Finset.disjoint_left.2 fun v h1 h2 => (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2

/-- `∑ (r - 1) = 3T - n` over the shared rays. -/
lemma sum_mult (hT : ∀ t ∈ T, G.IsNClique 3 t) : ∑ v with Shared T v, (mult T v - 1) + (T.biUnion id).card = 3 * T.card := by
  have h := sum_swap (T := T) (Covered T) fun _ _ => (1:ℕ)
  have e1 : ∑ v with Covered T v, ∑ _s ∈ through T v, 1 = ∑ v ∈ priv T, 1 + ∑ v with Shared T v, mult T v := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (Covered T)) (Shared T), add_comm]
    congr 1
    · refine Finset.sum_congr (by ext v; simp [priv]) fun v hv => ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one, ReflectedRepairs.mem_priv.1 (by simpa [priv] using hv)]
    · refine Finset.sum_congr ?_ fun v _ => by rw [Finset.sum_const, smul_eq_mul, mul_one]; rfl
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hs => covered_iff.2 (by have := shared_iff.1 hs; omega)
  have e2 : ∑ s ∈ T, ∑ v ∈ s with Covered T v, 1 = 3 * T.card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_true_of_mem fun v hv => ⟨s, hs, hv⟩, (hT s hs).card_eq]
  rw [e1, e2, Finset.sum_const, smul_eq_mul, mul_one] at h
  have e3 : ∑ v with Shared T v, mult T v = ∑ v with Shared T v, (mult T v - 1) + numSh T := by
    unfold numSh
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := shared_iff.1 (Finset.mem_filter.1 hv).2
    unfold mult; omega
  rw [card_rays]; omega

/-- `∑ (r - 1) = L + h`. -/
lemma sum_excess : ∑ v with Shared T v, (mult T v - 1) = excess T + numSh T := by
  unfold excess numSh
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  have := shared_iff.1 (Finset.mem_filter.1 hv).2
  unfold mult; omega

end HighMultiplicity
