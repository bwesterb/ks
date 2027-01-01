import NineOff.Main
import NineOff.Thirteen

/-! # At least nine bases avoid every frame at fourteen bases and above (math-model 092e) -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle third close base_eq NoSquare)
open CommonMate (extraDeg Extra)
open TwoHighStars (sharedMates Interiors)
open OneCut (RayCritical)
open NineOff

namespace NineFromFourteen

/-- **The six runs of 092e**, keys 42228 to 42230 and 33228 to 33230: fourteen bases, `N` rays, a base with the multiplicities 4, 2, 2 or 3, 3, 2 and exactly eight bases disjoint from it. -/
structure Runs092e : Prop where
  r422 : ∀ N, 28 ≤ N → N ≤ 30 → NoFrame N 14 4 2 2
  r332 : ∀ N, 28 ≤ N → N ≤ 30 → NoFrame N 14 3 3 2

/-- **Everything that is assumed**: the earlier theorems and runs, as in `NineOff`, and the six new runs. -/
structure Given : Prop where
  cited : Cited
  ordinary : NoOrdinaryExtra
  r092 : Runs092
  r092b : Runs092b
  r092c : Runs092c
  r092e : Runs092e

variable {V : Type} [Fintype V] {x : V → E}

theorem sum3 (r : V → ℕ) {u v w : V} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : ∑ s ∈ ({u, v, w} : Finset V), r s = r u + r v + r w := by
  rw [Finset.sum_insert (by simp [uv, uw]), Finset.sum_pair vw, add_assoc]

/-- At fourteen bases every ray is in at most four. -/
theorem le_four (D : Given) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 14) (v : V) : mul (orthGraph x) v ≤ 4 := by
  have := ten D.cited hc.ks h30 v; omega

set_option maxHeartbeats 1000000 in
/-- **The bases at fourteen bases**: the multiplicities add up to at most seven. -/
theorem base_seven (D : Given) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 14) {t : Finset V} (ht : t ∈ bases (orthGraph x)) :
    ∑ v ∈ t, mul (orthGraph x) v ≤ 7 := by
  have h := hc.ks
  have h1 := eight_base D.cited.eight h h30 ht
  have h2 := count_base h ht
  by_contra hn
  have h8 : ((bases (orthGraph x)).filter fun s => Disjoint s t).card = 8 := by omega
  -- at least fifteen interiors and thirteen others
  have hN : 28 ≤ Fintype.card V := by
    have hd := TwoHighStars.degree_bound D.cited.interiors h h30 ht
    have hs := Finset.sum_le_sum fun v (_ : v ∈ t) => (by have := degree_ge h v; omega : 2 * mul (orthGraph x) v ≤ (orthGraph x).degree v)
    rw [← Finset.mul_sum] at hs
    omega
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
  have adj := (mem_bases.1 ht).1
  have a1 := perpendicular D.cited D.r092 D.r092b hc h30 (adj u (by simp) v (by simp) uv)
  have a2 := perpendicular D.cited D.r092 D.r092b hc h30 (adj u (by simp) w (by simp) uw)
  have a3 := perpendicular D.cited D.r092 D.r092b hc h30 (adj v (by simp) w (by simp) vw)
  rw [sum3 _ uv uw vw] at h2 hn
  have cu := le_four D hc h30 hT u; have cv := le_four D hc h30 hT v; have cw := le_four D hc h30 hT w
  have p2 : ({v, u, w} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p4 : ({w, u, v} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p1 : ({u, w, v} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p3 : ({v, w, u} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have g4 := fun p q r (e : ({p, q, r} : Finset V) = {u, v, w}) a b c => D.r092e.r422 _ hN h30 x hc rfl hT p q r (by rw [e]; exact ht) a b c (by rw [e]; exact h8)
  have g3 := fun p q r (e : ({p, q, r} : Finset V) = {u, v, w}) a b c => D.r092e.r332 _ hN h30 x hc rfl hT p q r (by rw [e]; exact ht) a b c (by rw [e]; exact h8)
  have : (mul (orthGraph x) u = 4 ∧ mul (orthGraph x) v = 2 ∧ mul (orthGraph x) w = 2) ∨ (mul (orthGraph x) v = 4 ∧ mul (orthGraph x) u = 2 ∧ mul (orthGraph x) w = 2) ∨
      (mul (orthGraph x) w = 4 ∧ mul (orthGraph x) u = 2 ∧ mul (orthGraph x) v = 2) ∨ (mul (orthGraph x) u = 3 ∧ mul (orthGraph x) v = 3 ∧ mul (orthGraph x) w = 2) ∨
      (mul (orthGraph x) u = 3 ∧ mul (orthGraph x) w = 3 ∧ mul (orthGraph x) v = 2) ∨ (mul (orthGraph x) v = 3 ∧ mul (orthGraph x) w = 3 ∧ mul (orthGraph x) u = 2) := by omega
  rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact g4 u v w rfl a b c
  · exact g4 v u w p2 a b c
  · exact g4 w u v p4 a b c
  · exact g3 u v w rfl a b c
  · exact g3 u w v p1 a b c
  · exact g3 v w u p3 a b c

/-- **The inequality at a base, from fourteen bases on.** -/
theorem base_bound (D : Given) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : 14 ≤ numB x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) :
    ∑ v ∈ t, mul (orthGraph x) v + 7 ≤ numB x := by
  by_cases e : numB x = 14
  · have := base_seven D hc h30 e ht; omega
  · exact base_fifteen D.cited D.r092 hc h30 (by omega) ht

theorem extra_bound (D : Given) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : 14 ≤ numB x) {u w : V} (a : Extra (orthGraph x) u w) :
    mul (orthGraph x) u + mul (orthGraph x) w + 9 ≤ numB x := extra_nine D.cited D.ordinary D.r092c hc h30 (Or.inr hT) a

/-- Two rays on axes of a frame are at a right angle. -/
theorem axes_adj (h : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e) {v w : V} (n : v ≠ w) : OnAxis x e v → OnAxis x e w → (orthGraph x).Adj v w := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  have fr : TriangleRules.IsFrame (e 0) (e 1) (e 2) := ⟨he.1 0, he.1 1, he.1 2, he.2 (by decide), he.2 (by decide), he.2 (by decide)⟩
  have inn : ∀ u w : E, ⟪u, w⟫_ℝ = ∑ i, ⟪e i, u⟫_ℝ * ⟪e i, w⟫_ℝ := by
    intro u w
    rw [fr.inner u w, Fin.sum_univ_three, real_inner_comm u, real_inner_comm u, real_inner_comm u, real_inner_comm w, real_inner_comm w, real_inner_comm w]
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

/-- **The theorem of 092e**: from fourteen bases on at least nine bases avoid any orthogonal frame, whether its axes are present or not. -/
theorem nine (D : Given) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : 14 ≤ numB x) {e : Fin 3 → E} (he : Orthonormal ℝ e) : 9 ≤ (avoid x e).card := by
  have h := hc.ks
  have ax : ∀ v w, v ≠ w → OnAxis x e v → OnAxis x e w → (orthGraph x).Adj v w := fun v w n => axes_adj h he n
  by_cases h1 : ∃ u w, u ≠ w ∧ OnAxis x e u ∧ OnAxis x e w
  · obtain ⟨u, w, n, hu, hw⟩ := h1
    have a := ax u w n hu hw
    rcases extra_or_base a with a | ⟨z, hz, uw, uz, wz⟩
    · have b1 := extra_bound D hc h30 hT a
      have b2 := count_extra a
      refine le_trans (by omega) (Finset.card_le_card (s := (bases (orthGraph x)).filter fun t => u ∉ t ∧ w ∉ t) fun t ht => ?_)
      obtain ⟨t1, t2, t3⟩ := Finset.mem_filter.1 ht
      refine Finset.mem_filter.2 ⟨t1, fun v hv o => ?_⟩
      have vu : v ≠ u := by rintro rfl; exact t2 hv
      have vw : v ≠ w := by rintro rfl; exact t3 hv
      exact a.2 ⟨_, triangle a.1 (ax u v vu.symm hu o) (ax w v vw.symm hw o), by simp, by simp⟩
    · have b1 := base_bound D hc h30 hT hz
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
      have b1 := ten D.cited h h30 u
      have b2 := count_one (x := x) u
      refine le_trans (by omega) (Finset.card_le_card (s := (bases (orthGraph x)).filter fun t => u ∉ t) fun t ht => ?_)
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      refine Finset.mem_filter.2 ⟨t1, fun v hv o => h1 u v (by rintro rfl; exact t2 hv) hu o⟩
    · push Not at h2
      have : avoid x e = bases (orthGraph x) := Finset.filter_true_of_mem fun t _ v _ => h2 v
      rw [this]; unfold numB at hT; omega

theorem sum_bases (f : V → ℕ) : ∑ v, mul (orthGraph x) v * f v = ∑ t ∈ bases (orthGraph x), ∑ v ∈ t, f v := by
  have : ∀ t : Finset V, ∑ v ∈ t, f v = ∑ v, if v ∈ t then f v else 0 := fun t => by simp
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← mul_eq]

/-- **`Σ r(x)² ≤ T (T - 7)`.** -/
theorem squares (D : Given) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : 14 ≤ numB x) : ∑ v, mul (orthGraph x) v ^ 2 + 7 * numB x ≤ numB x * numB x := by
  have b := Finset.sum_le_sum fun t ht => base_bound D hc h30 hT ht
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, ← sum_bases] at b
  simp only [pow_two]
  unfold numB at *; linarith

/-! ### Section 3: the heaviest rays at fourteen bases -/

section shape
variable (D : Given) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 14)
include D hc h30 hT

/-- **Two threefold rays at a right angle have a private common normal in the system.** -/
theorem threefold_pair {u v : V} (hu : mul (orthGraph x) u = 3) (hv : mul (orthGraph x) v = 3) (a : (orthGraph x).Adj u v) :
    ∃ z, {u, v, z} ∈ bases (orthGraph x) ∧ u ≠ z ∧ v ≠ z ∧ mul (orthGraph x) z = 1 := by
  rcases extra_or_base a with a | ⟨z, hz, uv, uz, vz⟩
  · have := extra_bound D hc h30 (by omega) a; omega
  · have := base_seven D hc h30 hT hz
    rw [sum3 _ uv uz vz] at this
    have := one_le hc z
    exact ⟨z, hz, uz, vz, by omega⟩

/-- The graph of the threefold rays has no triangle (and, like the whole graph, no four-cycle). -/
theorem threefold_free {u v w : V} (hu : mul (orthGraph x) u = 3) (hv : mul (orthGraph x) v = 3) (hw : mul (orthGraph x) w = 3) (a : (orthGraph x).Adj u v) (b : (orthGraph x).Adj u w) :
    ¬(orthGraph x).Adj v w := by
  intro c
  have := base_seven D hc h30 hT (triangle a b c)
  rw [sum3 _ a.1 b.1 c.1] at this; omega

variable {X : V} (hX : mul (orthGraph x) X = 4)
include hX

/-- **Every base at a fourfold ray has a private mate and at most one ordinary mate.** -/
theorem fourfold_base {y z : V} (ht : {X, y, z} ∈ bases (orthGraph x)) (Xy : X ≠ y) (Xz : X ≠ z) (yz : y ≠ z) :
    (mul (orthGraph x) y = 1 ∧ mul (orthGraph x) z ≤ 2) ∨ (mul (orthGraph x) z = 1 ∧ mul (orthGraph x) y ≤ 2) := by
  have := base_seven D hc h30 hT ht
  rw [sum3 _ Xy Xz yz] at this
  have := one_le hc y; have := one_le hc z; omega

/-- All extra neighbours of a fourfold ray are private. -/
theorem fourfold_extra {y : V} (a : Extra (orthGraph x) X y) : mul (orthGraph x) y = 1 := by
  have := extra_bound D hc h30 (by omega) a
  have := one_le hc y; omega

/-- **The counts at a fourfold ray**: `29 ≤ N`, `32 - N ≤ z`, `e ≤ N - 29`. -/
theorem fourfold_counts : 29 ≤ Fintype.card V ∧ 32 ≤ Fintype.card V + sharedMates (orthGraph x) X ∧ extraDeg (orthGraph x) X + 29 ≤ Fintype.card V := by
  have h1 := full D.cited hc.ks h30 (v := X) (by omega)
  have h2 := degree_ge hc.ks X
  rw [hX] at h1 h2
  omega

/-- The bases without `X` that contain a neighbour of `X`: at most four, by 057zh. -/
theorem touching_le : ((bases (orthGraph x)).filter fun t => X ∉ t ∧ ∃ h ∈ t, (orthGraph x).Adj X h).card ≤ 4 := by
  have h := hc.ks
  have h6 := D.cited.plane x h h30 (x X) (h.ne_zero X)
  have h10 := count_one (x := x) X
  have sub : QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) (x X) ∪ ((bases (orthGraph x)).filter fun t => X ∉ t ∧ ∃ h ∈ t, (orthGraph x).Adj X h) ⊆
      (bases (orthGraph x)).filter fun t => X ∉ t := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨t1, t2⟩ := QuadrantSwitches.mem_untouched.1 ht
      have t1 : t ∈ bases (orthGraph x) := t1
      refine Finset.mem_filter.2 ⟨t1, fun vt => ?_⟩
      obtain ⟨d, hd, d1, -⟩ := third t1 X X
      exact t2 d hd ((mem_bases.1 t1).1 X vt d hd d1.symm).2
    · obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨t1, t2.1⟩
  have dis : Disjoint (QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) (x X)) ((bases (orthGraph x)).filter fun t => X ∉ t ∧ ∃ h ∈ t, (orthGraph x).Adj X h) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨t1, t2⟩ := QuadrantSwitches.mem_untouched.1 h1
    obtain ⟨-, -, d, hd, a⟩ := Finset.mem_filter.1 h2
    exact t2 d hd a.2
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at this
  omega

/-- **`z + e ≤ 4`**: each of these neighbours has a base of its own without `X`. -/
theorem fourfold_sum : sharedMates (orthGraph x) X + extraDeg (orthGraph x) X ≤ 4 := by
  refine le_trans ?_ (touching_le D hc h30 hT hX)
  have sh := sq hc.ks
  unfold sharedMates extraDeg
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun y h1 h2 => (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2.2.1)]
  have ex : ∀ y ∈ (Finset.univ.filter fun w => (orthGraph x).Adj X w ∧ Together (orthGraph x) X w ∧ 2 ≤ mul (orthGraph x) w) ∪ Finset.univ.filter (fun y => Extra (orthGraph x) X y),
      ∃ t, t ∈ bases (orthGraph x) ∧ X ∉ t ∧ y ∈ t ∧ (orthGraph x).Adj X y := by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨-, a, ⟨s, hs, Xs, ys⟩, y2⟩ := Finset.mem_filter.1 hy
      rw [mul_eq] at y2
      obtain ⟨t, ht, n⟩ := Finset.exists_mem_ne (by omega : 1 < ((bases (orthGraph x)).filter fun t => y ∈ t).card) s
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      exact ⟨t, t1, fun Xt => n (base_eq sh t1 hs a.1 Xt t2 Xs ys), t2, a⟩
    · obtain ⟨-, a⟩ := Finset.mem_filter.1 hy
      obtain ⟨t, ht, yt⟩ := SixUntouched.covered_of hc y
      exact ⟨t, ht, fun Xt => a.2 ⟨t, ht, Xt, yt⟩, yt, a.1⟩
  haveI : Nonempty (Finset V) := ⟨∅⟩
  choose! f f1 f2 f3 f4 using ex
  refine Finset.card_le_card_of_injOn f (fun y hy => Finset.mem_filter.2 ⟨f1 y hy, f2 y hy, y, f3 y hy, f4 y hy⟩) fun y hy z hz e => ?_
  by_contra n
  exact f2 y hy (close sh (f1 y hy) (f3 y hy) (show z ∈ f y from e ▸ f3 z hz) n (f4 y hy) (f4 z hz))

/-- **The other rays when there is a fourfold ray**: it is the only one, it is at a right angle to no threefold ray, and with `h` threefold rays there are exactly `39 - N - 2h` ordinary
ones, so `h ≤ 3`. -/
theorem fourfold_rest (T2 : TwoRays) : (∀ v, v ≠ X → mul (orthGraph x) v ≤ 3) ∧ (∀ v, mul (orthGraph x) v = 3 → ¬(orthGraph x).Adj X v) ∧
    (ordinary x).card + 2 * (high x).card + Fintype.card V = 39 ∧ sharedMates (orthGraph x) X ≤ (ordinary x).card ∧ (high x).card ≤ 3 := by
  have f := fun v (n : v ≠ X) => fourteen D.cited D.r092 D.r092b T2 hc h30 hT n.symm hX
  have f1 : ∀ v, v ≠ X → mul (orthGraph x) v ≤ 3 := fun v n => (f v n).1
  have f2 : ∀ v, mul (orthGraph x) v = 3 → ¬(orthGraph x).Adj X v := fun v h3 => (f v (by rintro rfl; omega)).2 h3
  have cnt : (ordinary x).card + 2 * (high x).card + Fintype.card V = 39 := by
    have s := sum_bases (x := x) fun _ => 1
    simp only [mul_one] at s
    have s2 : ∑ t ∈ bases (orthGraph x), ∑ _v ∈ t, 1 = numB x * 3 := Finset.sum_const_nat fun t ht => by rw [Finset.sum_const, (mem_bases.1 ht).2]; rfl
    rw [s2, hT, ← Finset.add_sum_erase _ _ (Finset.mem_univ X), hX] at s
    have e : ∑ v ∈ Finset.univ.erase X, mul (orthGraph x) v = ∑ v ∈ Finset.univ.erase X, (1 + (if mul (orthGraph x) v = 2 then 1 else 0) + 2 * (if mul (orthGraph x) v = 3 then 1 else 0)) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have a := f1 v (Finset.mem_erase.1 hv).1
      have b := one_le hc v
      generalize mul (orthGraph x) v = r at a b
      interval_cases r <;> rfl
    rw [e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_eq_sum_ones, Finset.card_erase_of_mem (Finset.mem_univ X),
      Finset.card_univ] at s
    have e2 : (Finset.univ.erase X).filter (fun v => mul (orthGraph x) v = 2) = ordinary x := by
      ext v; simp only [ordinary, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, and_iff_right_iff_imp]; rintro h rfl; omega
    have e3 : (Finset.univ.erase X).filter (fun v => mul (orthGraph x) v = 3) = high x := by
      ext v; simp only [high, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, and_iff_right_iff_imp]; rintro h rfl; omega
    rw [e2, e3] at s
    have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨X⟩
    omega
  have z : sharedMates (orthGraph x) X ≤ (ordinary x).card := by
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨-, a, -, v2⟩ := Finset.mem_filter.1 hv
    have := f1 v a.1.symm
    have n3 : mul (orthGraph x) v ≠ 3 := fun k => f2 v k a
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  have := fourfold_counts D hc h30 hT hX
  exact ⟨f1, f2, cnt, z, by omega⟩

/-- **Independent threefold rays next to a fourfold ray**: at most two, and two of them with `X` dominate every other shared ray (096c, which follows from 064zzh).
So three threefold rays span one or two right angles: not none (they are not independent), not three (`threefold_free`). -/
theorem fourfold_threes (T2 : TwoRays) (h5 : SharedRays.FiveMissTwo) :
    (∀ R ⊆ high x, (∀ v ∈ R, ∀ w ∈ R, ¬(orthGraph x).Adj v w) → R.card ≤ 2) ∧
    ∀ u ∈ high x, ∀ v ∈ high x, u ≠ v → ¬(orthGraph x).Adj u v → ∀ w, w ≠ X → w ≠ u → w ≠ v → 2 ≤ mul (orthGraph x) w →
      (orthGraph x).Adj w X ∨ (orthGraph x).Adj w u ∨ (orthGraph x).Adj w v := by
  obtain ⟨-, f2, -⟩ := fourfold_rest D hc h30 hT hX T2
  have key : ∀ R ⊆ high x, (∀ v ∈ R, ∀ w ∈ R, ¬(orthGraph x).Adj v w) → R.card ≤ 2 ∧ (R.card = 2 → ∀ v ∉ insert X R, 2 ≤ mul (orthGraph x) v → ∃ s ∈ insert X R, ⟪x v, x s⟫_ℝ = 0) := by
    intro R hR ind
    have m3 : ∀ r ∈ R, mul (orthGraph x) r = 3 := fun r hr => (Finset.mem_filter.1 (hR hr)).2
    have XR : X ∉ R := fun k => by have := m3 X k; omega
    have sel : SharedRays.Sel x (insert X R) := by
      intro a ha b hb n o
      have ad : (orthGraph x).Adj a b := orthGraph_adj.2 ⟨n, o⟩
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with e | ha <;> rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with e' | hb
      · exact n (e.trans e'.symm)
      · exact f2 b (m3 b hb) (e ▸ ad)
      · exact f2 a (m3 a ha) (e' ▸ ad.symm)
      · exact ind a ha b hb ad
    have := SharedRays.fourteen h5 (MissThree.four_miss_three h5) (MissThree.three_miss_four h5) (system hc.ks) hT (a := X) (by rw [mult_eq]; exact hX) XR sel fun r hr => by rw [mult_eq]; exact m3 r hr
    refine ⟨this.1, fun c v hv v2 => (this.2 c).2 v hv (by rw [mult_eq]; exact v2)⟩
  refine ⟨fun R hR ind => (key R hR ind).1, fun u hu v hv uv na w wX wu wv w2 => ?_⟩
  obtain ⟨s, hs, o⟩ := (key {u, v} (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption) (by
      intro a ha b hb ab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [ab.1 rfl, na ab, na ab.symm, ab.1 rfl])).2 (Finset.card_pair uv) w (by simp [wX, wu, wv]) w2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  exacts [Or.inl (orthGraph_adj.2 ⟨wX, o⟩), Or.inr (Or.inl (orthGraph_adj.2 ⟨wu, o⟩)), Or.inr (Or.inr (orthGraph_adj.2 ⟨wv, o⟩))]

end shape

end NineFromFourteen
