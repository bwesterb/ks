import NineOff.Count

/-! # Nine bases off a frame (092), perpendicular multiplicities (092b), extra pairs (092c) -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle third close base_eq NoSquare)
open CommonMate (extraDeg Extra)
open TwoHighStars (sharedMates Interiors)
open OneCut (RayCritical)

namespace NineOff

variable {V : Type} [Fintype V] {x : V → E}

theorem one_le (hc : RayCritical x) (v : V) : 1 ≤ mul (orthGraph x) v := by
  obtain ⟨t, ht, hv⟩ := SixUntouched.covered_of hc v
  rw [mul_eq]; exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩

theorem one_extra {u w : V} (a : Extra (orthGraph x) u w) : 1 ≤ extraDeg (orthGraph x) u :=
  Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩⟩

theorem Extra.symm {u w : V} (a : Extra (orthGraph x) u w) : Extra (orthGraph x) w u :=
  ⟨a.1.symm, fun ⟨t, h1, h2, h3⟩ => a.2 ⟨t, h1, h3, h2⟩⟩

theorem extra_sum {u w : V} (C : Cited) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (a : Extra (orthGraph x) u w) :
    mul (orthGraph x) u + mul (orthGraph x) w + 8 ≤ numB x := by
  have := eight_extra C.eight h h30 a
  have := count_extra a
  omega

/-- **092, section 1, third axis absent**: an extra pair with exactly eight bases off it needs `N ≥ 17 + 2(T - 8)`. -/
theorem extra_order {u w : V} (C : Cited) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (a : Extra (orthGraph x) u w)
    (e : mul (orthGraph x) u + mul (orthGraph x) w + 8 = numB x) : 2 * numB x + 1 ≤ Fintype.card V := by
  have h1 := degree_extra C.interiors h h30 a
  have h2 := degree_ge h u
  have h3 := degree_ge h w
  have h4 := one_extra a
  have h5 := one_extra (Extra.symm a)
  omega

/-- **The extra pairs at fifteen bases and more.** -/
theorem extra_fifteen {u w : V} (C : Cited) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (hT : 15 ≤ numB x) (a : Extra (orthGraph x) u w) :
    mul (orthGraph x) u + mul (orthGraph x) w + 9 ≤ numB x := by
  have h1 := extra_sum C h h30 a
  by_contra hc
  have := extra_order C h h30 a (by omega)
  omega

/-- An axis in one base needs an extra neighbour. -/
theorem private_degree (hc : RayCritical x) {v : V} (h1 : mul (orthGraph x) v = 1) : 3 ≤ (orthGraph x).degree v := SixUntouched.three_le hc v

set_option maxHeartbeats 1000000 in
/-- **The bases at fifteen bases and more** (092, section 1 and the two runs): the three multiplicities add up to at most `T - 7`. -/
theorem base_fifteen (C : Cited) (R : Runs092) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : 15 ≤ numB x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) :
    ∑ v ∈ t, mul (orthGraph x) v + 7 ≤ numB x := by
  have h := hc.ks
  have h1 := eight_base C.eight h h30 ht
  have h2 := count_base h ht
  by_contra hn
  have h8 : ((bases (orthGraph x)).filter fun s => Disjoint s t).card = 8 := by omega
  have hd := TwoHighStars.degree_bound C.interiors h h30 ht
  have le : ∀ v ∈ t, 2 * mul (orthGraph x) v ≤ (orthGraph x).degree v := fun v _ => by have := degree_ge h v; omega
  have hs := Finset.sum_le_sum le
  rw [← Finset.mul_sum] at hs
  have hN : Fintype.card V = 30 := by omega
  have hT' : numB x = 15 := by omega
  have eq : ∀ v ∈ t, (orthGraph x).degree v = 2 * mul (orthGraph x) v := by
    have : ∑ v ∈ t, 2 * mul (orthGraph x) v = ∑ v ∈ t, (orthGraph x).degree v := by rw [← Finset.mul_sum]; omega
    exact fun v hv => ((Finset.sum_eq_sum_iff_of_le le).1 this v hv).symm
  have two : ∀ v ∈ t, 2 ≤ mul (orthGraph x) v := by
    intro v hv
    have a := one_le hc v
    have b := SixUntouched.three_le hc v
    have := eq v hv
    omega
  have four : ∀ v ∈ t, mul (orthGraph x) v ≤ 4 := by
    intro v _
    have a := ten C h h30 v
    by_contra n
    have := high_small C h h30 (v := v) (by omega)
    omega
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
  have s9 : mul (orthGraph x) u + mul (orthGraph x) v + mul (orthGraph x) w = 9 := by
    have : ∑ s ∈ ({u, v, w} : Finset V), mul (orthGraph x) s = mul (orthGraph x) u + (mul (orthGraph x) v + mul (orthGraph x) w) := by
      rw [Finset.sum_insert (by simp [uv, uw]), Finset.sum_pair vw]
    omega
  have bu := two u (by simp); have bv := two v (by simp); have bw := two w (by simp)
  have cu := four u (by simp); have cv := four v (by simp); have cw := four w (by simp)
  have p1 : ({u, w, v} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p2 : ({v, u, w} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p3 : ({v, w, u} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p4 : ({w, u, v} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p5 : ({w, v, u} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have go := fun p q r (e : ({p, q, r} : Finset V) = {u, v, w}) a b c => R.r432 x hc hN hT' p q r (by rw [e]; exact ht) a b c (by rw [e]; exact h8) (by rw [e]; exact eq)
  by_cases e3 : mul (orthGraph x) u = 3 ∧ mul (orthGraph x) v = 3
  · exact R.r333 x hc hN hT' u v w ht e3.1 e3.2 (by omega) h8 eq
  have : (mul (orthGraph x) u = 4 ∧ mul (orthGraph x) v = 3 ∧ mul (orthGraph x) w = 2) ∨ (mul (orthGraph x) u = 4 ∧ mul (orthGraph x) w = 3 ∧ mul (orthGraph x) v = 2) ∨
      (mul (orthGraph x) v = 4 ∧ mul (orthGraph x) u = 3 ∧ mul (orthGraph x) w = 2) ∨ (mul (orthGraph x) v = 4 ∧ mul (orthGraph x) w = 3 ∧ mul (orthGraph x) u = 2) ∨
      (mul (orthGraph x) w = 4 ∧ mul (orthGraph x) u = 3 ∧ mul (orthGraph x) v = 2) ∨ (mul (orthGraph x) w = 4 ∧ mul (orthGraph x) v = 3 ∧ mul (orthGraph x) u = 2) := by omega
  rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact go u v w rfl a b c
  · exact go u w v p1 a b c
  · exact go v u w p2 a b c
  · exact go v w u p3 a b c
  · exact go w u v p4 a b c
  · exact go w v u p5 a b c

/-- **Theorem of 092**: at fifteen bases and more, at least nine bases avoid any orthogonal frame, whether its axes are present or not. -/
theorem nine (C : Cited) (R : Runs092) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : 15 ≤ numB x) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    9 ≤ (avoid x e).card := by
  have h := hc.ks
  -- two rays on different axes are at a right angle; on the same axis they are equal
  have fr : TriangleRules.IsFrame (e 0) (e 1) (e 2) := ⟨he.1 0, he.1 1, he.1 2, he.2 (by decide), he.2 (by decide), he.2 (by decide)⟩
  have inn : ∀ u w : E, ⟪u, w⟫_ℝ = ∑ i, ⟪e i, u⟫_ℝ * ⟪e i, w⟫_ℝ := by
    intro u w
    rw [fr.inner u w, Fin.sum_univ_three, real_inner_comm u, real_inner_comm u, real_inner_comm u, real_inner_comm w, real_inner_comm w, real_inner_comm w]
  have ax : ∀ v w, v ≠ w → OnAxis x e v → OnAxis x e w → (orthGraph x).Adj v w := by
    rintro v w n ⟨i, hi⟩ ⟨j, hj⟩
    refine orthGraph_adj.2 ⟨n, ?_⟩
    have key : i ≠ j := by
      rintro rfl
      have ni : ⟪e i, x v⟫_ℝ ≠ 0 := by
        intro h0
        apply h.ne_zero v
        rw [← inner_self_eq_zero (𝕜 := ℝ), inn]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases k0 : k = i
        · rw [k0, h0, zero_mul]
        · rw [hi k k0, zero_mul]
      refine h.not_parallel v w n (⟪e i, x w⟫_ℝ / ⟪e i, x v⟫_ℝ) ?_
      refine ext_inner_right ℝ fun z => ?_
      rw [real_inner_smul_left, inn (x w) z, inn (x v) z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases k0 : k = i
      · rw [k0]; field_simp
      · rw [hi k k0, hj k k0]; simp
    rw [inn]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases k0 : k = i
    · rw [hj k (k0 ▸ key), mul_zero]
    · rw [hi k k0, zero_mul]
  by_cases h1 : ∃ u w, u ≠ w ∧ OnAxis x e u ∧ OnAxis x e w
  · obtain ⟨u, w, n, hu, hw⟩ := h1
    have a := ax u w n hu hw
    rcases extra_or_base a with a | ⟨z, hz, uw, uz, wz⟩
    · -- an extra pair
      have b1 := extra_fifteen C h h30 hT a
      have b2 := count_extra a
      refine le_trans (by omega) (Finset.card_le_card (s := (bases (orthGraph x)).filter fun t => u ∉ t ∧ w ∉ t) fun t ht => ?_)
      obtain ⟨t1, t2, t3⟩ := Finset.mem_filter.1 ht
      refine Finset.mem_filter.2 ⟨t1, fun v hv o => ?_⟩
      have vu : v ≠ u := by rintro rfl; exact t2 hv
      have vw : v ≠ w := by rintro rfl; exact t3 hv
      exact a.2 ⟨_, triangle a.1 (ax u v vu.symm hu o) (ax w v vw.symm hw o), by simp, by simp⟩
    · have b1 := base_fifteen C R hc h30 hT hz
      have b2 := count_base h hz
      refine le_trans (by omega) (Finset.card_le_card (s := (bases (orthGraph x)).filter fun t => Disjoint t {u, w, z}) fun t ht => ?_)
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      refine Finset.mem_filter.2 ⟨t1, fun v hv o => ?_⟩
      have nv := Finset.disjoint_left.1 t2 hv
      have vu : v ≠ u := by rintro rfl; exact nv (by simp)
      have vw : v ≠ w := by rintro rfl; exact nv (by simp)
      exact nv (close (sq h) hz (by simp : u ∈ _) (by simp : w ∈ _) uw (ax v u vu o hu) (ax v w vw o hw))
  · push Not at h1
    by_cases h2 : ∃ u, OnAxis x e u
    · obtain ⟨u, hu⟩ := h2
      have b1 := ten C h h30 u
      have b2 := count_one (x := x) u
      refine le_trans (by omega) (Finset.card_le_card (s := (bases (orthGraph x)).filter fun t => u ∉ t) fun t ht => ?_)
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      refine Finset.mem_filter.2 ⟨t1, fun v hv o => h1 u v (by rintro rfl; exact t2 hv) hu o⟩
    · push Not at h2
      have : avoid x e = bases (orthGraph x) := Finset.filter_true_of_mem fun t _ v _ => h2 v
      rw [this]; unfold numB at hT; omega

/-- **092, the three inequalities** for `T ≥ 15`: at a base; the sum of the squares; at two rays at a right angle. -/
theorem squares (C : Cited) (R : Runs092) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : 15 ≤ numB x) :
    ∑ v, mul (orthGraph x) v ^ 2 + 7 * numB x ≤ numB x * numB x := by
  have e : ∑ v, mul (orthGraph x) v ^ 2 = ∑ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v := by
    have : ∀ t : Finset V, ∑ v ∈ t, mul (orthGraph x) v = ∑ v, if v ∈ t then mul (orthGraph x) v else 0 := fun t => by simp
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← mul_eq, pow_two]
  have b := Finset.sum_le_sum fun t ht => base_fifteen C R hc h30 hT ht
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at b
  rw [e]; unfold numB at *; linarith

/-! ### 092b -/

/-- **Theorem of 092b**: `r(x) + r(y) ≤ T - 8` for two rays at a right angle. -/
theorem perpendicular (C : Cited) (R : Runs092) (R' : Runs092b) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) {u w : V} (a : (orthGraph x).Adj u w) :
    mul (orthGraph x) u + mul (orthGraph x) w + 8 ≤ numB x := by
  have h := hc.ks
  rcases extra_or_base a with a | ⟨z, hz, uw, uz, wz⟩
  · exact extra_sum C h h30 a
  have sum : ∑ s ∈ ({u, w, z} : Finset V), mul (orthGraph x) s = mul (orthGraph x) u + (mul (orthGraph x) w + mul (orthGraph x) z) := by
    rw [Finset.sum_insert (by simp [uw, uz]), Finset.sum_pair wz]
  have z1 := one_le hc z
  by_cases hT : 15 ≤ numB x
  · have := base_fifteen C R hc h30 hT hz; omega
  have h12 : 12 ≤ numB x := C.twelve x h h30
  have b1 := eight_base C.eight h h30 hz
  have b2 := count_base h hz
  have tu := ten C h h30 u
  have tw := ten C h h30 w
  by_contra hn
  have z1' : mul (orthGraph x) z = 1 := by omega
  have h8 : ((bases (orthGraph x)).filter fun s => Disjoint s {u, w, z}).card = 8 := by omega
  have hd := TwoHighStars.degree_bound C.interiors h h30 hz
  rw [Finset.sum_insert (by simp [uw, uz]), Finset.sum_pair wz] at hd
  have d1 := degree_ge h u; have d2 := degree_ge h w; have d3 := SixUntouched.three_le hc z
  have hN : 2 * numB x + 1 ≤ Fintype.card V := by omega
  have p2 : ({w, u, z} : Finset V) = {u, w, z} := by ext s; simp; tauto
  have : numB x = 13 ∨ numB x = 14 := by omega
  rcases this with e | e
  · exact R'.r331 _ (by omega) h30 x hc rfl e u w z hz (by omega) (by omega) z1' h8
  · rcases Nat.lt_or_ge (mul (orthGraph x) u) 4 with k | k
    · exact R'.r431 _ (by omega) h30 x hc rfl e w u z (by rw [p2]; exact hz) (by omega) (by omega) z1' (by rw [p2]; exact h8)
    · exact R'.r431 _ (by omega) h30 x hc rfl e u w z hz (by omega) (by omega) z1' h8

/-- **092b, section 1, last line**: nine bases contain neither member of a pair in a base. -/
theorem nine_pair (C : Cited) (R : Runs092) (R' : Runs092b) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) {u w : V} (a : (orthGraph x).Adj u w)
    (t : Together (orthGraph x) u w) : 9 ≤ ((bases (orthGraph x)).filter fun t => u ∉ t ∧ w ∉ t).card := by
  have h1 := perpendicular C R R' hc h30 a
  obtain ⟨t, ht, hu, hw⟩ := t
  have h2 := count_set (x := x) (A := {u, w}) (δ := 1) (by
    rw [Finset.sum_eq_single_of_mem t ht]
    · rw [Finset.filter_true_of_mem (by simp [hu, hw]), Finset.card_pair a.1]
    · intro s hs n
      have : (({u, w} : Finset V).filter fun v => v ∈ s).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro p hp q hq
        obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hp
        obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at a1 b1
        rcases a1 with rfl | rfl <;> rcases b1 with rfl | rfl
        exacts [rfl, absurd (base_eq (sq hc.ks) hs ht a.1 a2 b2 hu hw) n, absurd (base_eq (sq hc.ks) hs ht a.1 b2 a2 hu hw) n, rfl]
      omega)
  rw [Finset.sum_pair a.1] at h2
  have e : ((bases (orthGraph x)).filter fun t => ∀ v ∈ ({u, w} : Finset V), v ∉ t) = (bases (orthGraph x)).filter fun t => u ∉ t ∧ w ∉ t :=
    Finset.filter_congr fun t _ => by simp
  rw [e] at h2; omega

/-- **092b, section 3**: a ray in `T - 10` bases has only neighbours in one or two bases. -/
theorem neighbours_two (C : Cited) (R : Runs092) (R' : Runs092b) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) {u w : V}
    (hu : mul (orthGraph x) u + 10 = numB x) (a : (orthGraph x).Adj u w) : mul (orthGraph x) w ≤ 2 := by
  have := perpendicular C R R' hc h30 a; omega

/-- **Fourteen bases**: at most one ray in four bases, and it is at a right angle to no ray in three bases. -/
theorem fourteen (C : Cited) (R : Runs092) (R' : Runs092b) (T2 : TwoRays) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 14) {u w : V} (n : u ≠ w)
    (hu : mul (orthGraph x) u = 4) : mul (orthGraph x) w ≤ 3 ∧ (mul (orthGraph x) w = 3 → ¬(orthGraph x).Adj u w) := by
  have h1 := T2 x hc.ks h30 u w n
  refine ⟨by omega, fun h3 a => ?_⟩
  have := perpendicular C R R' hc h30 a; omega

/-- **Fifteen bases**: every ray is in at most four bases, two rays in four bases are not at a right angle, and there are at most three of them;
the common perpendicular of a threefold and a fourfold ray at a right angle is present and in one base only. -/
theorem fifteen (C : Cited) (R : Runs092) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 15) :
    (∀ v, mul (orthGraph x) v ≤ 4) ∧ (∀ v w, mul (orthGraph x) v = 4 → mul (orthGraph x) w = 4 → ¬(orthGraph x).Adj v w) ∧
    (Finset.univ.filter fun v => mul (orthGraph x) v = 4).card ≤ 3 ∧
    ∀ v w, mul (orthGraph x) v = 4 → mul (orthGraph x) w = 3 → (orthGraph x).Adj v w → ∃ z, {v, w, z} ∈ bases (orthGraph x) ∧ mul (orthGraph x) z = 1 := by
  have h := hc.ks
  have two : ∀ v w, (orthGraph x).Adj v w → mul (orthGraph x) v + mul (orthGraph x) w + 8 ≤ 15 ∧
      (mul (orthGraph x) v + mul (orthGraph x) w = 7 → ∃ z, {v, w, z} ∈ bases (orthGraph x) ∧ mul (orthGraph x) z = 1) := by
    intro v w a
    rcases extra_or_base a with a | ⟨z, hz, uw, uz, wz⟩
    · have := extra_fifteen C h h30 (by omega) a; exact ⟨by omega, fun e => by omega⟩
    · have b := base_fifteen C R hc h30 (by omega) hz
      rw [Finset.sum_insert (by simp [uw, uz]), Finset.sum_pair wz] at b
      have z1 := one_le hc z
      exact ⟨by omega, fun e => ⟨z, hz, by omega⟩⟩
  have four : ∀ v, mul (orthGraph x) v ≤ 4 := by
    intro v
    have a := ten C h h30 v
    by_contra n
    have := high_small C h h30 (v := v) (by omega)
    omega
  have apart : ∀ v w, mul (orthGraph x) v = 4 → mul (orthGraph x) w = 4 → ¬(orthGraph x).Adj v w := fun v w hv hw a => by
    have := (two v w a).1; omega
  refine ⟨four, apart, ?_, fun v w hv hw a => (two v w a).2 (by omega)⟩
  -- four such rays would be in sixteen different bases
  set A := Finset.univ.filter fun v => mul (orthGraph x) v = 4 with hA
  have c := count_set (x := x) (A := A) (δ := 0) (by
    refine Finset.sum_eq_zero fun t ht => ?_
    have : (A.filter fun v => v ∈ t).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hp
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hq
      by_contra n
      exact apart p q (Finset.mem_filter.1 a1).2 (Finset.mem_filter.1 b1).2 ((mem_bases.1 ht).1 p a2 q b2 n)
    omega)
  rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2, Finset.sum_const, smul_eq_mul] at c
  have c4 : A.card * 4 ≤ numB x := by convert Nat.le_of_add_left_le c.le using 2
  change A.card ≤ 3
  omega

/-! ### 092c -/

/-- **Theorem of 092c**: `r(x) + r(y) ≤ T - 9` for an extra pair through 29 rays, and on 30 rays if `T ≥ 14`. -/
theorem extra_nine (C : Cited) (J : NoOrdinaryExtra) (R : Runs092c) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hN : Fintype.card V ≤ 29 ∨ 14 ≤ numB x)
    {u w : V} (a : Extra (orthGraph x) u w) : mul (orthGraph x) u + mul (orthGraph x) w + 9 ≤ numB x := by
  have h := hc.ks
  have b1 := extra_sum C h h30 a
  by_cases hT : 15 ≤ numB x
  · exact extra_fifteen C h h30 hT a
  by_contra hn
  have e8 : mul (orthGraph x) u + mul (orthGraph x) w + 8 = numB x := by omega
  have h12 : 12 ≤ numB x := C.twelve x h h30
  have o := extra_order C h h30 a e8
  have c := count_extra a
  have c' := count_extra (Extra.symm a)
  have tu := ten C h h30 u
  have tw := ten C h h30 w
  -- a ray in `T - 10` bases has degree at least `2r + 1` and at most `N - 21`
  have big : ∀ {p q : V}, Extra (orthGraph x) p q → mul (orthGraph x) p + 10 = numB x → 2 * mul (orthGraph x) p + 22 ≤ Fintype.card V := by
    intro p q a e
    have h1 := (full C h h30 (v := p) (by omega)).1
    have h2 := degree_ge h p
    have h3 := one_extra a
    omega
  have : numB x = 12 ∨ numB x = 13 ∨ numB x = 14 := by omega
  rcases this with e | e | e
  · have := big a (by omega)
    rcases Nat.lt_or_ge (Fintype.card V) 29 with k | k
    · exact R.r220 _ (by omega) (by omega) x hc rfl e u w a (by omega) (by omega) (by omega)
    · rcases J x h (by omega) e (one_le hc) u w a with j | j <;> omega
  · rcases Nat.lt_or_ge (mul (orthGraph x) u) 3 with k | k
    · have := big (Extra.symm a) (by omega)
      exact R.r320 _ (by omega) (by omega) x hc rfl e w u (Extra.symm a) (by omega) (by omega) (by omega)
    · have := big a (by omega)
      exact R.r320 _ (by omega) (by omega) x hc rfl e u w a (by omega) (by omega) (by omega)
  · by_cases k4 : mul (orthGraph x) u = 4
    · have := big a (by omega)
      exact R.r420 x hc (by omega) e u w a k4 (by omega) (by omega)
    by_cases k4' : mul (orthGraph x) w = 4
    · have := big (Extra.symm a) (by omega)
      exact R.r420 x hc (by omega) e w u (Extra.symm a) k4' (by omega) (by omega)
    exact R.r330 _ (by omega) h30 x hc rfl e u w a (by omega) (by omega) (by omega)

/-- **The same in bases**: nine bases contain neither end of an extra pair. -/
theorem nine_extra (C : Cited) (J : NoOrdinaryExtra) (R : Runs092c) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hN : Fintype.card V ≤ 29 ∨ 14 ≤ numB x)
    {u w : V} (a : Extra (orthGraph x) u w) : 9 ≤ ((bases (orthGraph x)).filter fun t => u ∉ t ∧ w ∉ t).card := by
  have := extra_nine C J R hc h30 hN a
  have := count_extra a
  omega

/-- **Private extra neighbours**: every extra neighbour of a ray in `T - 10` bases is in one base only. -/
theorem private_neighbours (C : Cited) (J : NoOrdinaryExtra) (R : Runs092c) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30)
    (hN : Fintype.card V ≤ 29 ∨ 14 ≤ numB x) {u w : V} (hu : mul (orthGraph x) u + 10 = numB x) (a : Extra (orthGraph x) u w) : mul (orthGraph x) w = 1 := by
  have := extra_nine C J R hc h30 hN a
  have := one_le hc w
  omega

end NineOff
