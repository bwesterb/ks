import Pentagons.Flat
import SharedOnce.Win
import EndpointCaps.Centres
import OddHoles.Rays

/-! # Eleven bases on 29 or 30 rays: section 3 -/

open Classical Finset OddHoles TriangleRules

namespace Pentagons
variable {V : Type} {G : SimpleGraph V} [Fintype V]

/-! ### The quantities of the other libraries -/

lemma shared_iff {v : V} : NoFourfold.Shared (triangles G) v ↔ Shared G v := by
  unfold Shared rr
  rw [show 2 ≤ ({t ∈ triangles G | v ∈ t} : Finset _).card ↔ 1 < ({t ∈ triangles G | v ∈ t} : Finset _).card from Iff.rfl, one_lt_card]
  constructor
  · rintro ⟨s, hs, t, ht, h, h1, h2⟩; exact ⟨s, mem_filter.2 ⟨hs, h1⟩, t, mem_filter.2 ⟨ht, h2⟩, h⟩
  · rintro ⟨s, hs, t, ht, h⟩
    rw [mem_filter] at hs ht
    exact ⟨s, hs.1, t, ht.1, h, hs.2, ht.2⟩

lemma isShared_iff {v : V} : EndPrices.IsShared G v ↔ Shared G v := Iff.rfl

lemma covered (hr : ∀ x, 1 ≤ rr G x) (v : V) : NoFourfold.Covered (triangles G) v := by
  obtain ⟨t, ht⟩ := card_pos.1 (hr v)
  rw [mem_filter] at ht
  exact ⟨t, ht.1, ht.2⟩

lemma ends_eq (h4 : NoFourCycle G) (hr : ∀ x, 1 ≤ rr G x) (v : V) : SharedOnce.ends G (triangles G) v = ee G v := by
  rw [SharedOnce.ends, ← SimpleGraph.card_neighborFinset_eq_degree, ← card_extra h4]
  congr 1
  ext u
  rw [SimpleGraph.mem_neighborFinset, mem_sdiff, mem_mates, mate_iff, SimpleGraph.mem_neighborFinset]
  change ((G.Adj v u ∧ ∀ t ∈ triangles G, v ∈ t → u ∉ t) ∧ _ ∧ _) ↔ _
  rw [and_iff_left ⟨covered hr v, covered hr u⟩]
  constructor
  · rintro ⟨h, k⟩; exact ⟨h, fun ⟨_, t, ht, h1, h2⟩ => k t ht h1 h2⟩
  · rintro ⟨h, k⟩; exact ⟨h, fun t ht h1 h2 => k ⟨h.ne, t, ht, h1, h2⟩⟩

lemma numEnds_eq (h4 : NoFourCycle G) (hr : ∀ x, 1 ≤ rr G x) : SharedOnce.numEnds G (triangles G) = numEnds G := by
  unfold SharedOnce.numEnds numEnds
  simp only [shared_iff, ends_eq h4 hr]

/-- `∑ e = 2E`. -/
lemma sum_ee (h4 : NoFourCycle G) (hr : ∀ x, 1 ≤ rr G x) : ∑ v, ee G v = 2 * FlatBudget.numExtra G (triangles G) := by
  rw [FlatBudget.numExtra, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl fun v _ => (ends_eq h4 hr v).symm

/-- `m = 3T + E`. -/
lemma edges_eq (h4 : NoFourCycle G) (hr : ∀ x, 1 ≤ rr G x) :
    G.edgeFinset.card = 3 * (triangles G).card + FlatBudget.numExtra G (triangles G) := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := sum_ee h4 hr
  have h3 : ∑ x, rr G x = 3 * (triangles G).card := by exact_mod_cast sum_rr (G := G)
  rw [sum_congr rfl fun x _ => degree_eq h4 x, sum_add_distrib, ← mul_sum] at h1
  omega

/-- `P ≥ 2E - M - 2p`. -/
lemma crowd_ge (h4 : NoFourCycle G) (hr : ∀ x, 1 ≤ rr G x) :
    2 * FlatBudget.numExtra G (triangles G) + 2 * (sh G).card ≤ SharedOnce.crowd G (triangles G) + numEnds G + 2 * Fintype.card V := by
  have h1 : SharedOnce.crowd G (triangles G) = ∑ v with ¬Shared G v, (ee G v - 2) := by
    unfold SharedOnce.crowd
    simp only [shared_iff, ends_eq h4 hr, covered hr, true_and]
  have h2 := sum_filter_add_sum_filter_not univ (Shared G) (ee G)
  have h3 : ∑ v with ¬Shared G v, ee G v ≤ ∑ v with ¬Shared G v, ((ee G v - 2) + 2) := sum_le_sum fun v _ => by omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h3
  have h5 : (sh G).card + ({v | ¬Shared G v} : Finset V).card = Fintype.card V := card_filter_add_card_filter_not (s := (univ : Finset V)) (Shared G)
  have h6 := sum_ee h4 hr
  have h7 : numEnds G = ∑ v with Shared G v, ee G v := rfl
  omega

lemma sharedIn_eq (t : Finset V) : FlatBudget.sharedIn (triangles G) t = {v ∈ t | Shared G v} := by
  unfold FlatBudget.sharedIn; simp only [shared_iff]

/-- `W = n₂ + 3 n₃`. -/
lemma numPairs_eq : FlatBudget.numPairs (triangles G) = EndpointCaps.numWith G 2 + 3 * EndpointCaps.numWith G 3 := by
  unfold FlatBudget.numPairs EndpointCaps.numWith
  rw [card_filter, card_filter, mul_sum]
  change _ = ∑ t ∈ triangles G, (if ({v ∈ t | Shared G v} : Finset V).card = 2 then 1 else 0) +
    ∑ t ∈ triangles G, 3 * (if ({v ∈ t | Shared G v} : Finset V).card = 3 then 1 else 0)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [sharedIn_eq]
  have := card_filter_le t (Shared G)
  rw [tri_card ht] at this
  interval_cases ({v ∈ t | Shared G v} : Finset V).card <;> rfl

lemma twoShared_eq : twoShared G = EndpointCaps.numWith G 2 := rfl

lemma zz_eq (v : V) : EndPrices.zz G v = zz G v := by
  unfold EndPrices.zz zz EndPrices.mates
  congr 1; ext u
  rw [mem_filter, mem_filter, mem_filter, isShared_iff]
  unfold Mate Partner
  simp only [mem_univ, true_and, not_and, not_not]
  tauto

/-! ### The room `L` -/

lemma most_ge {t : Finset V} (ht : t ∈ triangles G) {v : V} (hv : v ∈ t) : ({u ∈ t | Shared G u} : Finset V).card - 1 ≤ SharedOnce.most (triangles G) v := by
  rw [← sharedIn_eq]
  exact le_sup (f := fun t => (FlatBudget.sharedIn (triangles G) t).card - 1) (show t ∈ NoFourfold.through (triangles G) v from mem_filter.2 ⟨ht, hv⟩)

lemma most_pos {v : V} (hv : Shared G v) (hz : zz G v ≠ 0) : 1 ≤ SharedOnce.most (triangles G) v := by
  obtain ⟨u, hu⟩ := card_pos.1 (Nat.pos_of_ne_zero hz)
  obtain ⟨m, hu⟩ := (mem_filter.1 hu).2
  obtain ⟨n, t, ht, h1, h2⟩ := mate_iff.1 m
  have h3 := most_ge ht h1
  have : 1 < ({u ∈ t | Shared G u} : Finset V).card := one_lt_card.2 ⟨v, mem_filter.2 ⟨h1, hv⟩, u, mem_filter.2 ⟨h2, hu⟩, n⟩
  omega

lemma room_eq : SharedOnce.room (triangles G) = ∑ v ∈ sh G, (2 - SharedOnce.most (triangles G) v) := by
  unfold SharedOnce.room sh; simp only [shared_iff]

/-- At most one shared mate each: `L ≤ 2w - ∑ z`. -/
lemma room_mates (h : ∀ v ∈ sh G, zz G v ≤ 1) : SharedOnce.room (triangles G) + ∑ v ∈ sh G, zz G v ≤ 2 * (sh G).card := by
  rw [room_eq, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun v hv => ?_
  have h1 := h v hv
  rcases Nat.eq_zero_or_pos (zz G v) with h0 | h0
  · omega
  · have := most_pos (mem_sh.1 hv) (by omega); omega

/-- A triangle of shared vertices takes no room. -/
lemma room_full {t : Finset V} (ht : t ∈ triangles G) (h : t ⊆ sh G) : SharedOnce.room (triangles G) = ∑ v ∈ sh G \ t, (2 - SharedOnce.most (triangles G) v) := by
  rw [room_eq, ← sum_sdiff h, sum_eq_zero (s := t), add_zero]
  intro v hv
  have h1 := most_ge ht hv
  have : ({u ∈ t | Shared G u} : Finset V) = t := filter_true_of_mem fun u hu => mem_sh.1 (h hu)
  rw [this, tri_card ht] at h1
  omega

lemma full_of (h : EndpointCaps.numWith G 3 ≠ 0) : ∃ t ∈ triangles G, t ⊆ sh G := by
  obtain ⟨t, ht⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  have h1 : t ∈ triangles G := h1
  refine ⟨t, h1, fun v hv => ?_⟩
  have := eq_of_subset_of_card_le (filter_subset (fun u => EndPrices.IsShared G u) t) (by rw [h2, tri_card h1])
  rw [← this] at hv
  exact mem_sh.2 (mem_filter.1 hv).2

/-! ### Lower bounds for the surplus -/

/-- `∑ e (e + z + 1)` over the shared vertices. -/
noncomputable def gain (G : SimpleGraph V) : ℤ := ∑ x ∈ sh G, (ee G x : ℤ) * (ee G x + zz G x + 1)

lemma numEnds_sum : (numEnds G : ℤ) = ∑ x ∈ sh G, (ee G x : ℤ) := by unfold numEnds sh; push_cast; rfl

lemma gain_two : 2 * (numEnds G : ℤ) ≤ gain G := by
  rw [numEnds_sum, gain, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h : (ee G x : ℤ) ≤ (ee G x : ℤ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
  have : (0 : ℤ) ≤ (ee G x : ℤ) * zz G x := by positivity
  linarith

/-- A lower bound `c e - (a - b z)` for every member gives one for the sum. -/
lemma gain_line (c a b : ℤ) (h : ∀ x ∈ sh G, c * ee G x - (a - b * zz G x) ≤ (ee G x : ℤ) * (ee G x + zz G x + 1)) :
    c * numEnds G - (a * (sh G).card - b * ∑ x ∈ sh G, (zz G x : ℤ)) ≤ gain G := by
  have := sum_le_sum h
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at this
  rw [numEnds_sum, gain]
  linarith

/-- For whole numbers: `e² + ke ≥ (2t + 1 + k) e - t (t + 1)`. -/
lemma parab (e t k : ℤ) : (2 * t + 1 + k) * e - t * (t + 1) ≤ e * (e + k) := by
  have : 0 ≤ (e - t) * (e - t - 1) := by
    rcases le_or_gt e t with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith [Int.add_one_le_iff.2 h])
  linarith

end Pentagons
