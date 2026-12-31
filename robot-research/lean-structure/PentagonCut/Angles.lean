import PentagonCut.Budget

/-!
# The five angles of a pentagon (055, section 1)

`lap_rel` is relation (1); `lap_pos`, `lap_lt_one`, `lap_sum_lt` say that the three squared overlaps at a vertex are strictly between 0 and 1.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (nn nn_norm nn_orth nn_sq nn_inner)

namespace PentagonCut

theorem i14 : ∀ i : Fin 5, i + 1 + 4 = i := by decide
theorem i23 : ∀ i : Fin 5, i + 2 + 3 = i := by decide
theorem i32 : ∀ i : Fin 5, i + 3 + 2 = i := by decide
theorem i41 : ∀ i : Fin 5, i + 4 + 1 = i := by decide
theorem i11 : ∀ i : Fin 5, i + 1 + 1 = i + 2 := by decide
theorem i21 : ∀ i : Fin 5, i + 2 + 1 = i + 3 := by decide
theorem i31 : ∀ i : Fin 5, i + 3 + 1 = i + 4 := by decide
theorem i22 : ∀ i : Fin 5, i + 2 + 2 = i + 4 := by decide
theorem i33 : ∀ i : Fin 5, i + 3 + 3 = i + 1 := by decide
theorem i12 : ∀ i : Fin 5, i + 1 + 2 = i + 3 := by decide
theorem i13 : ∀ i : Fin 5, i + 1 + 3 = i + 4 := by decide
theorem five : ∀ i j : Fin 5, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by decide

/-! ### Vectors -/

theorem exists_normal (u v : E) : ∃ n : E, n ≠ 0 ∧ ⟪u, n⟫_ℝ = 0 ∧ ⟪v, n⟫_ℝ = 0 := by
  classical
  let S := Submodule.span ℝ (({u, v} : Finset E) : Set E)
  have h1 : Module.finrank ℝ S ≤ 2 := (finrank_span_finset_le_card _).trans Finset.card_le_two
  have h2 := S.finrank_add_finrank_orthogonal
  have h3 : Module.finrank ℝ E = 3 := by simp [E]
  have h4 : Sᗮ ≠ ⊥ := fun h => by rw [h, finrank_bot] at h2; omega
  obtain ⟨n, hn, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
  exact ⟨n, h0, hn u (Submodule.subset_span (by simp)), hn v (Submodule.subset_span (by simp))⟩

theorem normal_sum {y z n v : E} (hy : y ≠ 0) (hz : z ≠ 0) (hn : n ≠ 0) (hv : v ≠ 0) (yz : ⟪y, z⟫_ℝ = 0) (yn : ⟪y, n⟫_ℝ = 0)
    (zn : ⟪z, n⟫_ℝ = 0) : cosSq v y + cosSq v z + cosSq v n = 1 := by
  have := SevenApart.sum_one (v := nn v) (nn_norm hv) (nn_norm hy) (nn_norm hz) (nn_norm hn) (nn_orth yz) (nn_orth yn) (nn_orth zn)
  rwa [nn_sq, nn_sq, nn_sq] at this

/-- Two vectors perpendicular to both `y` and `z`: what is perpendicular to one is perpendicular to the other. -/
theorem normal_unique {y z n m : E} (hy : y ≠ 0) (hz : z ≠ 0) (hm : m ≠ 0) (yz : ⟪y, z⟫_ℝ = 0) (yn : ⟪y, n⟫_ℝ = 0)
    (zn : ⟪z, n⟫_ℝ = 0) (ym : ⟪y, m⟫_ℝ = 0) (zm : ⟪z, m⟫_ℝ = 0) {a : E} (h : ⟪a, m⟫_ℝ = 0) : ⟪a, n⟫_ℝ = 0 := by
  have := SevenApart.expand (nn_norm hy) (nn_norm hz) (nn_norm hm) (nn_orth yz) (nn_orth ym) (nn_orth zm) n
  have e : ∀ q : E, ⟪q, n⟫_ℝ = 0 → ⟪n, nn q⟫_ℝ = 0 := fun q h => by
    unfold nn; rw [real_inner_smul_right, real_inner_comm, h]; ring
  rw [e y yn, e z zn, zero_smul, zero_smul, zero_add, zero_add] at this
  rw [this]
  unfold nn
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, h]; ring

theorem cosSq_eq_zero {u v : E} (h : ⟪u, v⟫_ℝ = 0) : cosSq u v = 0 := by unfold cosSq; rw [h]; simp

theorem inner_ne_zero {u v : E} (h : 0 < cosSq u v) : ⟪u, v⟫_ℝ ≠ 0 := fun h0 => by rw [cosSq_eq_zero h0] at h; exact lt_irrefl _ h

theorem cosSq_pos {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (h : ⟪u, v⟫_ℝ ≠ 0) : 0 < cosSq u v := by
  have := norm_pos_iff.2 hu
  have := norm_pos_iff.2 hv
  unfold cosSq; positivity

/-- The projection of `v` to the plane perpendicular to `u`. -/
theorem projection {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (h : cosSq v u < 1) :
    ∃ p : E, p ≠ 0 ∧ ⟪p, u⟫_ℝ = 0 ∧ cosSq v p = 1 - cosSq v u := by
  have uu : ⟪nn u, nn u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nn_norm hu]; norm_num
  have vv : ⟪nn v, nn v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nn_norm hv]; norm_num
  set q := ⟪nn v, nn u⟫_ℝ with hq
  have uv : ⟪nn u, nn v⟫_ℝ = q := by rw [real_inner_comm]
  have hq2 : q ^ 2 = cosSq v u := nn_sq v u
  have hvp : ⟪nn v, nn v - q • nn u⟫_ℝ = 1 - q ^ 2 := by
    rw [inner_sub_right, real_inner_smul_right, vv, ← hq]; ring
  have hpp : ‖nn v - q • nn u‖ ^ 2 = 1 - q ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_left, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, vv, uu, uv]; ring
  have pos : 0 < 1 - q ^ 2 := by rw [hq2]; linarith
  have hu' : ⟪nn v - q • nn u, nn u⟫_ℝ = 0 := by rw [inner_sub_left, real_inner_smul_left, uu]; ring
  refine ⟨nn v - q • nn u, fun h0 => ?_, ?_, ?_⟩
  · rw [h0, norm_zero] at hpp; linarith
  · have : u = ‖u‖ • nn u := by
      unfold nn; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_smul]
    have k : ⟪nn v - q • nn u, ‖u‖ • nn u⟫_ℝ = 0 := by rw [real_inner_smul_right, hu']; ring
    rwa [← this] at k
  · have e : cosSq v (nn v - q • nn u) = cosSq (nn v) (nn v - q • nn u) := by
      have := cosSq_scale (r := ‖v‖⁻¹) (s := 1) (inv_ne_zero (norm_ne_zero_iff.2 hv)) one_ne_zero v (nn v - q • nn u)
      rw [one_smul] at this
      exact this.symm
    rw [e, ← hq2]
    unfold cosSq
    rw [hvp, hpp, nn_norm hv]
    field_simp

/-- A path of right angles `c ⟂ d ⟂ e ⟂ a`: `cos²(a, c) = (1 - cos²(a, d)) (1 - cos²(c, e))`. -/
theorem path_rel {a c d e : E} (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (cd : ⟪c, d⟫_ℝ = 0) (de : ⟪d, e⟫_ℝ = 0) (ea : ⟪e, a⟫_ℝ = 0) :
    cosSq a c = (1 - cosSq a d) * (1 - cosSq c e) := by
  obtain ⟨n, hn, dn, en⟩ := exists_normal d e
  have h1 := normal_sum hd he hn ha de dn en
  have h2 := normal_sum hd he hn hc de dn en
  rw [cosSq_eq_zero cd] at h2
  rw [cosSq_eq_zero (by rwa [real_inner_comm] : ⟪a, e⟫_ℝ = 0)] at h1
  have e1 : 1 - cosSq a d = cosSq a n := by linarith
  have e2 : 1 - cosSq c e = cosSq c n := by linarith
  rw [e1, e2, ← nn_sq, ← nn_sq, ← nn_sq, ← mul_pow]
  congr 1
  have := SevenApart.expand (nn_norm hd) (nn_norm he) (nn_norm hn) (nn_orth de) (nn_orth dn) (nn_orth en) (nn a)
  rw [nn_orth (by rwa [real_inner_comm] : ⟪a, e⟫_ℝ = 0), zero_smul, add_zero] at this
  have k := congrArg (fun q => ⟪q, nn c⟫_ℝ) this
  simp only [inner_add_left, real_inner_smul_left] at k
  rw [nn_orth (by rwa [real_inner_comm] : ⟪d, c⟫_ℝ = 0), mul_zero, zero_add, real_inner_comm (nn c) (nn n)] at k
  exact k

/-! ### The pentagon -/

variable {V : Type} {x : V → E} {c : Fin 5 → V}

theorem IsPentagon.ne (hc : IsPentagon x c) {i j : Fin 5} (h : i ≠ j) : c i ≠ c j := hc.inj.ne h

theorem IsPentagon.back (hc : IsPentagon x c) (i : Fin 5) : ⟪x (c i), x (c (i + 4))⟫_ℝ = 0 := by
  have := hc.orth (i + 4)
  rw [i41] at this
  rwa [real_inner_comm]

/-- No chord. -/
theorem IsPentagon.chord (hx : IsRays x) (hc : IsPentagon x c) (i : Fin 5) : ⟪x (c i), x (c (i + 2))⟫_ℝ ≠ 0 := by
  intro h
  have n : ∀ {j k : Fin 5}, j ≠ k → ⟪x (c j), x (c k)⟫_ℝ = 0 → (orthGraph x).Adj (c j) (c k) := fun hjk h => ⟨hc.ne hjk, h⟩
  have h1 := hc.orth (i + 2)
  have h2 := hc.orth (i + 3)
  rw [i21] at h1
  rw [i31] at h2
  have d : ∀ i : Fin 5, i ≠ i + 2 ∧ i + 2 ≠ i + 3 ∧ i + 3 ≠ i + 4 ∧ i + 4 ≠ i ∧ i ≠ i + 3 ∧ i + 2 ≠ i + 4 := by decide
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d i
  exact SevenApart.noSquare hx (c i) (c (i + 2)) (c (i + 3)) (c (i + 4)) (hc.ne d5) (hc.ne d6) (n d1 h) (n d2 h1) (n d3 h2)
    (n d4 (by rw [real_inner_comm]; exact hc.back i))

theorem IsPentagon.chord' (hx : IsRays x) (hc : IsPentagon x c) (i : Fin 5) : ⟪x (c i), x (c (i + 3))⟫_ℝ ≠ 0 := by
  have := hc.chord hx (i + 3)
  rwa [i32, real_inner_comm] at this

theorem lap_symm (x : V → E) (c : Fin 5 → V) (i : Fin 5) : cosSq (x (c i)) (x (c (i + 3))) = lap x c (i + 3) := by
  unfold lap; rw [i32, cosSq_comm]

/-- **Relation (1)** of 055. -/
theorem lap_rel (hx : IsRays x) (hc : IsPentagon x c) (i : Fin 5) : lap x c i = (1 - lap x c (i + 3)) * (1 - lap x c (i + 2)) := by
  rw [← lap_symm]
  have h1 := hc.orth (i + 2)
  have h2 := hc.orth (i + 3)
  rw [i21] at h1
  rw [i31] at h2
  have := path_rel (hx.ne_zero (c i)) (hx.ne_zero (c (i + 2))) (hx.ne_zero (c (i + 3))) (hx.ne_zero (c (i + 4))) h1 h2
    (by rw [real_inner_comm]; exact hc.back i)
  unfold lap; rwa [i22]

theorem lap_pos (hx : IsRays x) (hc : IsPentagon x c) (i : Fin 5) : 0 < lap x c i :=
  cosSq_pos (hx.ne_zero _) (hx.ne_zero _) (hc.chord hx i)

theorem lap_lt_one (hx : IsRays x) (hc : IsPentagon x c) (i : Fin 5) : lap x c i < 1 := by
  have h := lap_rel hx hc (i + 3)
  have h1 := lap_pos hx hc (i + 3)
  rw [i32, i33] at h
  by_contra hcon
  have : lap x c i = 1 := le_antisymm (cosSq_le_one _ _) (not_lt.1 hcon)
  rw [this] at h; linarith

theorem lap_sum_lt (hx : IsRays x) (hc : IsPentagon x c) (i : Fin 5) : lap x c i + lap x c (i + 3) < 1 := by
  have h := lap_rel hx hc i
  have h1 := lap_pos hx hc (i + 2)
  have h2 := lap_lt_one hx hc (i + 3)
  nlinarith

/-- The normal of the edge opposite `c i`. -/
theorem lap_normal (hx : IsRays x) (hc : IsPentagon x c) (i : Fin 5) {n : E} (hn : n ≠ 0) (h1 : ⟪x (c (i + 2)), n⟫_ℝ = 0)
    (h2 : ⟪x (c (i + 3)), n⟫_ℝ = 0) : cosSq (x (c i)) n = 1 - lap x c i - lap x c (i + 3) := by
  have h := hc.orth (i + 2)
  rw [i21] at h
  have := normal_sum (hx.ne_zero (c (i + 2))) (hx.ne_zero (c (i + 3))) hn (hx.ne_zero (c i)) h h1 h2
  rw [lap_symm] at this
  unfold lap at *; linarith

end PentagonCut
