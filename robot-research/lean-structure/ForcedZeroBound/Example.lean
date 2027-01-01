import ForcedZeroBound.Numbers
import ForcedZeroBound.Tables

/-! # The selection in 091 (091, section 4, and 091m, section 1)

`selection_091`: a family that is "exactly 091" has six bases, four pairs in different planes, and a selection without the four conflicts: the rays 0, 3, 9, 14. -/

open scoped InnerProductSpace
open Classical
open TriangleRules (E IsKS orthGraph)
open TwoThreefold (bases mul)
open BowTies (IsRays)

namespace ForcedZeroBound

/-! ### 1. Linear algebra in coordinates -/

theorem dot (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

theorem eq_zero {h : E} (h0 : h 0 = 0) (h1 : h 1 = 0) (h2 : h 2 = 0) : h = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

/-- A vector at right angles to three rows with determinant not zero is zero. -/
theorem no_normal {h u v w : E} (hu : ⟪h, u⟫_ℝ = 0) (hv : ⟪h, v⟫_ℝ = 0) (hw : ⟪h, w⟫_ℝ = 0)
    (d : u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0) ≠ 0) : h = 0 := by
  rw [dot] at hu hv hw
  refine eq_zero ?_ ?_ ?_ <;> refine (mul_eq_zero.1 (?_ : _ * (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)) = 0)).resolve_right d
  · linear_combination (v 1 * w 2 - v 2 * w 1) * hu - (u 1 * w 2 - u 2 * w 1) * hv + (u 1 * v 2 - u 2 * v 1) * hw
  · linear_combination -(v 0 * w 2 - v 2 * w 0) * hu + (u 0 * w 2 - u 2 * w 0) * hv - (u 0 * v 2 - u 2 * v 0) * hw
  · linear_combination (v 0 * w 1 - v 1 * w 0) * hu - (u 0 * w 1 - u 1 * w 0) * hv + (u 0 * v 1 - u 1 * v 0) * hw

/-- If `h` is a normal of `u, v` and `k` of `u', v'`, and `h`, `k` are at a right angle, then so are the cross products. -/
theorem cross_zero {h k u v u' v' : E} (h0 : h ≠ 0) (k0 : k ≠ 0) (hu : ⟪h, u⟫_ℝ = 0) (hv : ⟪h, v⟫_ℝ = 0) (ku : ⟪k, u'⟫_ℝ = 0) (kv : ⟪k, v'⟫_ℝ = 0) (hk : ⟪h, k⟫_ℝ = 0) :
    ⟪u, u'⟫_ℝ * ⟪v, v'⟫_ℝ - ⟪u, v'⟫_ℝ * ⟪v, u'⟫_ℝ = 0 := by
  have hh : ⟪h, h⟫_ℝ ≠ 0 := fun q => h0 (inner_self_eq_zero.1 q)
  have kk : ⟪k, k⟫_ℝ ≠ 0 := fun q => k0 (inner_self_eq_zero.1 q)
  rw [dot] at hu hv ku kv hk hh kk
  have key : ∀ {h u v : E}, h 0 * u 0 + h 1 * u 1 + h 2 * u 2 = 0 → h 0 * v 0 + h 1 * v 1 + h 2 * v 2 = 0 → ∃ c : ℝ,
      (h 0 * h 0 + h 1 * h 1 + h 2 * h 2) * (u 1 * v 2 - u 2 * v 1) = c * h 0 ∧ (h 0 * h 0 + h 1 * h 1 + h 2 * h 2) * (u 2 * v 0 - u 0 * v 2) = c * h 1 ∧
      (h 0 * h 0 + h 1 * h 1 + h 2 * h 2) * (u 0 * v 1 - u 1 * v 0) = c * h 2 := fun {h u v} a b =>
    ⟨h 0 * (u 1 * v 2 - u 2 * v 1) + h 1 * (u 2 * v 0 - u 0 * v 2) + h 2 * (u 0 * v 1 - u 1 * v 0),
      by linear_combination (h 1 * v 2 - h 2 * v 1) * a + (h 2 * u 1 - h 1 * u 2) * b,
      by linear_combination (h 2 * v 0 - h 0 * v 2) * a + (h 0 * u 2 - h 2 * u 0) * b,
      by linear_combination (h 0 * v 1 - h 1 * v 0) * a + (h 1 * u 0 - h 0 * u 1) * b⟩
  obtain ⟨c, c0, c1, c2⟩ := key hu hv
  obtain ⟨d, d0, d1, d2⟩ := key ku kv
  refine (mul_eq_zero.1 (?_ : ((h 0 * h 0 + h 1 * h 1 + h 2 * h 2) * (k 0 * k 0 + k 1 * k 1 + k 2 * k 2)) * _ = 0)).resolve_left (mul_ne_zero hh kk)
  simp only [dot]
  have e0 := congrArg₂ (· * ·) c0 d0
  have e1 := congrArg₂ (· * ·) c1 d1
  have e2 := congrArg₂ (· * ·) c2 d2
  simp only at e0 e1 e2
  linear_combination e0 + e1 + e2 + c * d * hk

theorem ex_dot (z : ℝ) (i j : Fin 19) : ⟪ex z i, ex z j⟫_ℝ = D z i j := by rw [dot]; simp [ex, D]

theorem D_comm (z : ℝ) (i j : Fin 19) : D z i j = D z j i := by unfold D; ring

theorem ex_det {z : ℝ} {i j k : Fin 19} (d : det z i j k ≠ 0) {h : E} (h1 : ⟪h, ex z i⟫_ℝ = 0) (h2 : ⟪h, ex z j⟫_ℝ = 0) (h3 : ⟪h, ex z k⟫_ℝ = 0) : h = 0 :=
  no_normal h1 h2 h3 (by simpa [ex, det] using d)

/-! ### 2. The example -/

variable {z : ℝ}

theorem edges_zero (hz : z ^ 6 = z ^ 2 + 4) : ∀ q ∈ edges, D z q.1.castSucc q.2.castSucc = 0 := by
  intro q hq
  simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [zero_0_2 hz, zero_0_8 hz, zero_2_8 hz, zero_1_9 hz, zero_1_10 hz, zero_9_10 hz, zero_3_11 hz, zero_3_12 hz, zero_11_12 hz, zero_8_13 hz, zero_8_14 hz, zero_13_14 hz, zero_9_13 hz, zero_9_15 hz, zero_13_15 hz, zero_14_16 hz, zero_14_17 hz, zero_16_17 hz]

theorem pairs_one (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : ∀ q ∈ selPairs, D z q.1.castSucc q.2.castSucc ≠ 0 := by
  intro q hq
  simp only [selPairs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [one_0_3 h0 hz, one_0_9 h0 hz, one_0_14 h0 hz, one_3_9 h0 hz, one_3_14 h0 hz, one_9_14 h0 hz]

theorem pairs_two (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : ∀ q ∈ selPairs, D z 18 18 * D z q.1.castSucc q.2.castSucc - D z 18 q.2.castSucc * D z q.1.castSucc 18 ≠ 0 := by
  intro q hq
  simp only [selPairs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [two_0_3 h0 hz, two_0_9 h0 hz, two_0_14 h0 hz, two_3_9 h0 hz, two_3_14 h0 hz, two_9_14 h0 hz]

theorem bases_zero (hz : z ^ 6 = z ^ 2 + 4) : ∀ t ∈ bases091, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → D z i.castSucc j.castSucc = 0 := by
  intro t ht i hi j hj n
  rcases edges_all t ht i hi j hj n with h | h
  · exact edges_zero hz _ h
  · rw [D_comm]; exact edges_zero hz _ h

theorem sel_one (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : ∀ i ∈ sel, ∀ j ∈ sel, i ≠ j → D z i.castSucc j.castSucc ≠ 0 := by
  intro i hi j hj n
  rcases selPairs_all i hi j hj n with h | h
  · exact pairs_one h0 hz _ h
  · rw [D_comm]; exact pairs_one h0 hz _ h

theorem sel_two (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : ∀ i ∈ sel, ∀ j ∈ sel, i ≠ j →
    D z 18 18 * D z i.castSucc j.castSucc - D z 18 j.castSucc * D z i.castSucc 18 ≠ 0 := by
  intro i hi j hj n
  rcases selPairs_all i hi j hj n with h | h
  · exact pairs_two h0 hz _ h
  · have := pairs_two h0 hz _ h
    rwa [D_comm z j.castSucc i.castSucc, D_comm z 18 i.castSucc, D_comm z j.castSucc 18, mul_comm (D z i.castSucc 18)] at this

/-- The normals in the example. -/
def Nor (z : ℝ) (q : Finset (Fin 18)) (h : E) : Prop := h ≠ 0 ∧ ∀ i ∈ q, ⟪h, ex z i.castSucc⟫_ℝ = 0

theorem sel_three (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) {q : Finset (Fin 18)} (hq : q ∈ pairs091) (m : ∀ b ∈ q, b ∉ sel) {h : E} (N : Nor z q h) :
    ∀ i ∈ sel, ⟪h, ex z i.castSucc⟫_ℝ ≠ 0 := by
  intro i hi k
  simp only [sel, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases missed q hq m with rfl | rfl
  · have a := N.2 4 (by simp); have b := N.2 5 (by simp)
    rcases hi with rfl | rfl | rfl | rfl
    exacts [N.1 (ex_det (three_4_0 h0 hz) a b k), N.1 (ex_det (three_4_3 h0 hz) a b k), N.1 (ex_det (three_4_9 h0 hz) a b k), N.1 (ex_det (three_4_14 h0 hz) a b k)]
  · have a := N.2 6 (by simp); have b := N.2 7 (by simp)
    rcases hi with rfl | rfl | rfl | rfl
    exacts [N.1 (ex_det (three_6_0 h0 hz) a b k), N.1 (ex_det (three_6_3 h0 hz) a b k), N.1 (ex_det (three_6_9 h0 hz) a b k), N.1 (ex_det (three_6_14 h0 hz) a b k)]

theorem sel_four (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) {q q' : Finset (Fin 18)} (hq : q ∈ pairs091) (hq' : q' ∈ pairs091) (n : q ≠ q') (m : ∀ b ∈ q, b ∉ sel) (m' : ∀ b ∈ q', b ∉ sel)
    {h k : E} (N : Nor z q h) (N' : Nor z q' k) : ⟪h, k⟫_ℝ ≠ 0 := by
  have key : ∀ {h k : E}, Nor z {4, 5} h → Nor z {6, 7} k → ⟪h, k⟫_ℝ ≠ 0 := fun {h k} N N' e => by
    have := cross_zero N.1 N'.1 (N.2 4 (by simp)) (N.2 5 (by simp)) (N'.2 6 (by simp)) (N'.2 7 (by simp)) e
    rw [ex_dot, ex_dot, ex_dot, ex_dot] at this
    exact four h0 hz this
  rcases missed q hq m with rfl | rfl <;> rcases missed q' hq' m' with rfl | rfl
  · exact absurd rfl n
  · exact key N N'
  · rw [real_inner_comm]; exact key N' N
  · exact absurd rfl n

theorem apart_091 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) {q q' : Finset (Fin 18)} (hq : q ∈ pairs091) (hq' : q' ∈ pairs091) (n : q ≠ q') {h : E} (N : Nor z q h) (N' : Nor z q' h) : False := by
  have key : ∀ {a b c d : Fin 18}, det z a.castSucc b.castSucc c.castSucc ≠ 0 → Nor z {a, b} h → Nor z {c, d} h → False := fun {a b c d} D N N' =>
    N.1 (ex_det D (N.2 a (by simp)) (N.2 b (by simp)) (N'.2 c (by simp)))
  have two : ∀ r ∈ apartPairs, Nor z r.1 h → Nor z r.2 h → False := by
    intro r hr
    simp only [apartPairs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [key (apart_0_2 h0 hz), key (apart_0_4 h0 hz), key (apart_0_6 h0 hz), key (apart_2_4 h0 hz), key (apart_2_6 h0 hz), key (apart_4_6 h0 hz)]
  rcases apart_all q hq q' hq' n with h | h
  · exact two _ h N N'
  · exact two _ h N' N

/-! ### 3. Any copy of it -/

variable {V : Type} [Fintype V] {x : V → E} {p : E} {A : Finset V} {P : Finset (Finset V)}

/-- **091 inside a family**: six bases, four pairs in four different planes, and a selection without conflicts. -/
theorem selection_091 (S : Setting x p A P) (U : Is091 x p A P) : (basesIn x A).card = 6 ∧ P.card = 4 ∧ Apart x P ∧ ∃ T, Selection x p A P T := by
  obtain ⟨z, h0, hz, U, r, e, r0, hx, rfl, rfl, rfl⟩ := U
  have ip : ∀ (h : E) (i : Fin 18), ⟪h, x (e i)⟫_ℝ = 0 ↔ ⟪U.symm h, ex z i.castSucc⟫_ℝ = 0 := fun h i => by
    rw [hx, real_inner_smul_right, mul_eq_zero, or_iff_right (r0 _), ← U.symm.inner_map_map, U.symm_apply_apply]
  have ipX : ∀ h : E, ⟪h, r 18 • U (ex z 18)⟫_ℝ = 0 ↔ ⟪U.symm h, ex z 18⟫_ℝ = 0 := fun h => by
    rw [real_inner_smul_right, mul_eq_zero, or_iff_right (r0 _), ← U.symm.inner_map_map, U.symm_apply_apply]
  have xx : ∀ i j, ⟪x (e i), x (e j)⟫_ℝ = 0 ↔ D z i.castSucc j.castSucc = 0 := fun i j => by
    rw [ip, hx, map_smul, U.symm_apply_apply, real_inner_smul_left, mul_eq_zero, or_iff_right (r0 _), ex_dot]
  have nor : ∀ {q : Finset (Fin 18)} {h : E}, Normal x (q.map e) h → Nor z q (U.symm h) := fun {q h} N =>
    ⟨fun k => N.1 (by simpa using k), fun i hi => (ip h i).1 (N.2 _ (Finset.mem_map_of_mem e hi))⟩
  have mP : ∀ {q}, q ∈ (pairs091.map (Finset.map e)).toFinset → ∃ q₀ ∈ pairs091, q₀.map e = q := fun {q} h => by simpa using h
  have cP : (pairs091.map (Finset.map e)).toFinset.card = 4 := by
    rw [List.toFinset_card_of_nodup ((List.nodup_map_iff (Finset.map_injective e)).2 nodup_pairs)]; rfl
  have sub : (bases091.map (Finset.map e)).toFinset ⊆ basesIn x (Finset.univ.map e) := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ : ∃ t₀ ∈ bases091, t₀.map e = t := by simpa using ht
    refine Finset.mem_filter.2 ⟨TwoThreefold.mem_bases.2 ⟨fun a ha b hb n => ?_, ?_⟩, Finset.map_subset_map.2 (Finset.subset_univ _)⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hb
      exact ⟨n, (xx i j).2 (bases_zero hz t₀ ht₀ i hi j hj fun k => n (congrArg e k))⟩
    · rw [Finset.card_map]; exact card_three t₀ ht₀
  have c6 : (bases091.map (Finset.map e)).toFinset.card = 6 := by
    rw [List.toFinset_card_of_nodup ((List.nodup_map_iff (Finset.map_injective e)).2 nodup_bases)]; rfl
  have six : (basesIn x (Finset.univ.map e)).card ≤ 6 := by have := S.ten; omega
  have all := Finset.eq_of_subset_of_card_le sub (by omega)
  have mS : ∀ {a}, a ∈ sel.map e → ∃ i ∈ sel, e i = a := fun {a} h => by simpa using h
  have miss : ∀ {q : Finset (Fin 18)}, (∀ b ∈ q.map e, b ∉ sel.map e) → ∀ b ∈ q, b ∉ sel := fun {q} h b hb k => h _ (Finset.mem_map_of_mem e hb) (Finset.mem_map_of_mem e k)
  refine ⟨by rw [← all, c6], cP, fun q hq q' hq' n h N N' => ?_, sel.map e, ⟨Finset.map_subset_map.2 (Finset.subset_univ _), fun t ht => ?_, fun a ha b hb n k => ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨q, hq0, rfl⟩ := mP hq
    obtain ⟨q', hq1, rfl⟩ := mP hq'
    exact apart_091 h0 hz hq0 hq1 (fun k => n (congrArg _ k)) (nor N) (nor N')
  · rw [← all] at ht
    obtain ⟨t₀, ht₀, rfl⟩ : ∃ t₀ ∈ bases091, t₀.map e = t := by simpa using ht
    obtain ⟨i, i1, i2⟩ : ∃ i ∈ t₀, i ∈ sel := hit t₀ ht₀
    exact ⟨e i, Finset.mem_map_of_mem e i1, Finset.mem_map_of_mem e i2⟩
  · obtain ⟨i, hi, rfl⟩ := mS ha
    obtain ⟨j, hj, rfl⟩ := mS hb
    exact sel_one h0 hz i hi j hj (fun q => n (congrArg e q)) ((xx i j).1 k)
  · intro a ha b hb n h k hn kn hp kp hka hkb o
    obtain ⟨i, hi, rfl⟩ := mS ha
    obtain ⟨j, hj, rfl⟩ := mS hb
    have := cross_zero (h := U.symm h) (k := U.symm k) (by simpa using hn) (by simpa using kn) ((ipX h).1 hp) ((ip h i).1 hka) ((ipX k).1 kp) ((ip k j).1 hkb)
      (by rw [U.symm.inner_map_map]; exact o)
    rw [ex_dot, ex_dot, ex_dot, ex_dot] at this
    exact sel_two h0 hz i hi j hj (fun q => n (congrArg e q)) this
  · intro q hq m h N a ha k
    obtain ⟨q, hq0, rfl⟩ := mP hq
    obtain ⟨i, hi, rfl⟩ := mS ha
    exact sel_three h0 hz hq0 (miss m) (nor N) i hi ((ip h i).1 k)
  · intro q hq q' hq' n m m' h k N N' o
    obtain ⟨q, hq0, rfl⟩ := mP hq
    obtain ⟨q', hq1, rfl⟩ := mP hq'
    exact sel_four h0 hz hq0 hq1 (fun k => n (congrArg _ k)) (miss m) (miss m') (nor N) (nor N') (by rw [U.symm.inner_map_map]; exact o)

end ForcedZeroBound
