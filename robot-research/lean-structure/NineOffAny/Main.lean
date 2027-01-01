import NineOffAny.Statement
import TwoRings.Lift

/-!
# From the critical family to any family (092f §1)
-/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle close)
open CommonMate (Extra)
open OneCut (RayCritical)
namespace NineOffAny
open NineOff

variable {V : Type} [Fintype V] {x : V → E}

/-- **The critical case**: what is left after 092c and 066k is the profile 320 at thirty rays and
thirteen bases. -/
theorem critical (B : Before) (R : Run32030) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) {u w : V}
    (a : Extra (orthGraph x) u w) : mul (orthGraph x) u + mul (orthGraph x) w + 9 ≤ numB x := by
  by_cases hN : Fintype.card V ≤ 29 ∨ 14 ≤ numB x
  · exact extra_nine B.cited B.ordinary B.runs hc h30 hN a
  push Not at hN
  have h12 : 12 ≤ numB x := B.cited.twelve x hc.ks h30
  have ru := B.cited.ten x hc.ks h30 u
  have rw' := B.cited.ten x hc.ks h30 w
  have cu := count_one (x := x) u
  have cw := count_one (x := x) w
  have h8 := extra_sum B.cited hc.ks h30 a
  have ce := count_extra a
  have n30 : Fintype.card V = 30 := by omega
  rcases (by omega : numB x = 12 ∨ numB x = 13) with h | h
  · rcases B.twelve x hc n30 h u w a with h1 | h1 <;> omega
  · by_contra hno
    have h5 : mul (orthGraph x) u + mul (orthGraph x) w = 5 := by omega
    rcases (by omega : mul (orthGraph x) u = 3 ∧ mul (orthGraph x) w = 2 ∨
      mul (orthGraph x) w = 3 ∧ mul (orthGraph x) u = 2) with ⟨p, q⟩ | ⟨p, q⟩
    · exact R x hc n30 h u w a p q (by omega)
    · refine R x hc n30 h w u a.symm p q ?_
      have : ((bases (orthGraph x)).filter fun t => w ∉ t ∧ u ∉ t) = (bases (orthGraph x)).filter fun t => u ∉ t ∧ w ∉ t := by
        ext t; simp only [Finset.mem_filter, and_comm (a := w ∉ t)]
      rw [this]; omega

/-! ### Frames -/

theorem frame_inner {e : Fin 3 → E} (he : Orthonormal ℝ e) (u w : E) :
    ⟪u, w⟫_ℝ = ∑ i, ⟪e i, u⟫_ℝ * ⟪e i, w⟫_ℝ := by
  have fr : TriangleRules.IsFrame (e 0) (e 1) (e 2) := ⟨he.1 0, he.1 1, he.1 2, he.2 (by decide), he.2 (by decide), he.2 (by decide)⟩
  rw [fr.inner u w, Fin.sum_univ_three, real_inner_comm u, real_inner_comm u, real_inner_comm u, real_inner_comm w, real_inner_comm w, real_inner_comm w]

/-- A ray on the axis `i` has a nonzero coordinate there. -/
theorem axis_ne (h : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e) {v : V} {i : Fin 3}
    (hi : ∀ j, j ≠ i → ⟪e j, x v⟫_ℝ = 0) : ⟪e i, x v⟫_ℝ ≠ 0 := by
  intro h0
  apply h.ne_zero v
  rw [← inner_self_eq_zero (𝕜 := ℝ), frame_inner he]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases k0 : k = i
  · rw [k0, h0, zero_mul]
  · rw [hi k k0, zero_mul]

/-- Different rays on axes are on different axes, at a right angle. -/
theorem axes_apart (h : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e) {v w : V} (n : v ≠ w) {i j : Fin 3}
    (hi : ∀ k, k ≠ i → ⟪e k, x v⟫_ℝ = 0) (hj : ∀ k, k ≠ j → ⟪e k, x w⟫_ℝ = 0) : i ≠ j ∧ (orthGraph x).Adj v w := by
  have key : i ≠ j := by
    rintro rfl
    have ni := axis_ne h he hi
    refine h.not_parallel v w n (⟪e i, x w⟫_ℝ / ⟪e i, x v⟫_ℝ) ?_
    refine ext_inner_right ℝ fun z => ?_
    rw [real_inner_smul_left, frame_inner he (x w) z, frame_inner he (x v) z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases k0 : k = i
    · rw [k0]; field_simp
    · rw [hi k k0, hj k k0]; simp
  refine ⟨key, orthGraph_adj.2 ⟨n, ?_⟩⟩
  rw [frame_inner he]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases k0 : k = i
  · rw [hj k (k0 ▸ key), mul_zero]
  · rw [hi k k0, zero_mul]

theorem fin_three : ∀ i j m l : Fin 3, i ≠ j → m ≠ i → m ≠ j → l ≠ m → l = i ∨ l = j := by decide

/-- Two present axes, the third absent: an extra pair. -/
theorem extra_of_absent (h : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e)
    (ha : ∃ i, ¬∃ v, ∀ j, j ≠ i → ⟪e j, x v⟫_ℝ = 0) {u w : V} (n : u ≠ w) (hu : OnAxis x e u) (hw : OnAxis x e w) :
    Extra (orthGraph x) u w := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hw
  obtain ⟨m, hm⟩ := ha
  obtain ⟨ij, a⟩ := axes_apart h he n hi hj
  rcases extra_or_base a with a | ⟨z, hz, uw, uz, wz⟩
  · exact a
  · exfalso
    have mi : m ≠ i := by rintro rfl; exact hm ⟨u, hi⟩
    have mj : m ≠ j := by rintro rfl; exact hm ⟨w, hj⟩
    have zero : ∀ (v : V) (k : Fin 3), (∀ l, l ≠ k → ⟪e l, x v⟫_ℝ = 0) → v ≠ z → v ∈ ({u, w, z} : Finset V) → ⟪e k, x z⟫_ℝ = 0 := by
      intro v k hk vz hv
      have o : ⟪x v, x z⟫_ℝ = 0 := ((mem_bases.1 hz).1 v hv z (by simp) vz).2
      rw [frame_inner he, Finset.sum_eq_single_of_mem k (Finset.mem_univ _) fun l _ hl => by rw [hk l hl, zero_mul]] at o
      exact (mul_eq_zero.1 o).resolve_left (axis_ne h he hk)
    refine hm ⟨z, fun l hl => ?_⟩
    have : l = i ∨ l = j := fin_three i j m l ij mi mj hl
    rcases this with rfl | rfl
    · exact zero u _ hi uz (by simp)
    · exact zero w _ hj wz (by simp)

/-- The frame bound for a critical family. -/
theorem critical_frame (B : Before) (R : Run32030) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30)
    {e : Fin 3 → E} (he : Orthonormal ℝ e) (ha : ∃ i, ¬∃ v, ∀ j, j ≠ i → ⟪e j, x v⟫_ℝ = 0) : 9 ≤ (avoid x e).card := by
  have h := hc.ks
  by_cases h1 : ∃ u w, u ≠ w ∧ OnAxis x e u ∧ OnAxis x e w
  · obtain ⟨u, w, n, hu, hw⟩ := h1
    have a := extra_of_absent h he ha n hu hw
    have b1 := critical B R hc h30 a
    have b2 := count_extra a
    refine le_trans (by omega) (Finset.card_le_card (s := (bases (orthGraph x)).filter fun t => u ∉ t ∧ w ∉ t) fun t ht => ?_)
    obtain ⟨t1, t2, t3⟩ := Finset.mem_filter.1 ht
    refine Finset.mem_filter.2 ⟨t1, fun v hv o => ?_⟩
    have vu : v ≠ u := by rintro rfl; exact t2 hv
    have vw : v ≠ w := by rintro rfl; exact t3 hv
    have a1 := extra_of_absent h he ha vu.symm hu o
    have a2 := extra_of_absent h he ha vw.symm hw o
    exact a.2 ⟨_, triangle a.1 a1.1 a2.1, by simp, by simp⟩
  · push Not at h1
    by_cases h2 : ∃ u, OnAxis x e u
    · obtain ⟨u, hu⟩ := h2
      have b1 := B.cited.ten x h h30 u
      refine le_trans (by omega) (Finset.card_le_card (s := (bases (orthGraph x)).filter fun t => u ∉ t) fun t ht => ?_)
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨t1, fun v hv o => h1 u v (by rintro rfl; exact t2 hv) hu o⟩
    · push Not at h2
      have : avoid x e = bases (orthGraph x) := Finset.filter_true_of_mem fun t _ v _ => h2 v
      have h12 : 12 ≤ numB x := B.cited.twelve x h h30
      rw [this]; unfold numB at h12; omega

/-- The bases of a subset that avoid a frame are bases of the whole family that avoid it. -/
theorem avoid_sub {W : Type} [Fintype W] (f : W ↪ V) (e : Fin 3 → E) :
    (avoid (fun v => x (f v)) e).card ≤ (avoid x e).card := by
  refine Finset.card_le_card_of_injOn (fun t => t.map f) ?_ fun s _ t _ h => Finset.map_injective _ h
  intro t ht
  obtain ⟨t1, t2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
  obtain ⟨c, d⟩ := mem_bases.1 t1
  change t.map f ∈ ((avoid x e : Finset (Finset V)) : Set (Finset V))
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_bases.2 ⟨?_, by rw [Finset.card_map, d]⟩, ?_⟩)
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
    exact ⟨hab, (c a' ha' b' hb' fun h => hab (congrArg _ h)).2⟩
  · intro v hv
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
    exact t2 v' hv'

/-- **092f, for frames.** -/
theorem frameBound (B : Before) (R : Run32030) : FrameBound := by
  intro V _ x h h30 e he ⟨i, hi⟩
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub h
  refine (critical_frame B R hS ?_ he ⟨i, fun ⟨v, hv⟩ => hi ⟨v, hv⟩⟩).trans (avoid_sub ⟨Subtype.val, Subtype.val_injective⟩ e)
  rw [Fintype.card_coe]; exact (Finset.card_le_univ S).trans h30

/-- **092f, for pairs.** -/
theorem pairBound (B : Before) (R : Run32030) : PairBound := by
  intro V _ x h h30 u w a
  obtain ⟨e, he, e0, e1, ax⟩ := frame_of_pair h a.1
  have no : ∀ v, ¬((orthGraph x).Adj u v ∧ (orthGraph x).Adj w v) := fun v hv =>
    a.2 ⟨_, triangle a.1 hv.1 hv.2, by simp, by simp⟩
  have b := frameBound B R V x h h30 e he ⟨2, fun ⟨v, hv⟩ =>
    no v ⟨(e0 v).1 (hv 0 (by decide)), (e1 v).1 (hv 1 (by decide))⟩⟩
  have c := count_extra a
  have d : (avoid x e).card ≤ ((bases (orthGraph x)).filter fun t => u ∉ t ∧ w ∉ t).card := by
    refine Finset.card_le_card fun t ht => ?_
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨t1, fun h => t2 u h ((ax u).2 (Or.inl rfl)), fun h => t2 w h ((ax w).2 (Or.inr (Or.inl rfl)))⟩
  omega

/-- **Thirteen bases**: an extra neighbour of a ray in three bases is in at most one base. -/
theorem threefold (B : Before) (R : Run32030) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 13)
    {u w : V} (h3 : mul (orthGraph x) u = 3) (a : Extra (orthGraph x) u w) : mul (orthGraph x) w ≤ 1 := by
  have := pairBound B R V x h h30 u w a; omega

end NineOffAny
