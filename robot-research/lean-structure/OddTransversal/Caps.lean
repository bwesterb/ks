import OddTransversal.Generation

/-! # Section 1: two caps about perpendicular axes -/

open scoped InnerProductSpace
open Classical MeasureTheory TriangleRules FrameCover

namespace OddTransversal

theorem inCap_iff {p v : E} (hp : ‖p‖ = 1) : InCap p v ↔ 1 / 2 < (|⟪v, p⟫_ℝ| / ‖v‖) ^ 2 := by
  rw [InCap, CosineField.cosSq, hp, div_pow, sq_abs, one_pow, one_mul, real_inner_comm]

/-- **Two nonzero vectors in one open cap of 45 degrees are not at a right angle.** -/
theorem cap_oblique {p u v : E} (hu : InCap p u) (hv : InCap p v) : ⟪u, v⟫_ℝ ≠ 0 := by
  intro o
  have ne : ∀ {w}, InCap p w → w ≠ 0 := fun {w} h e => by rw [e] at h; norm_num [InCap, CosineField.cosSq] at h
  have np : p ≠ 0 := fun e => by rw [e] at hu; norm_num [InCap, CosineField.cosSq] at hu
  have nu := norm_pos_iff.2 (ne hu); have nv := norm_pos_iff.2 (ne hv); have n := norm_pos_iff.2 np
  have on : Orthonormal ℝ ![‖u‖⁻¹ • u, ‖v‖⁻¹ • v] := by
    rw [orthonormal_iff_ite]
    have a : ⟪u, u⟫_ℝ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
    have b : ⟪v, v⟫_ℝ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have o' : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
    intro i j
    have h1 : ⟪‖u‖⁻¹ • u, ‖u‖⁻¹ • u⟫_ℝ = 1 := by rw [real_inner_smul_left, real_inner_smul_right, a]; field_simp
    have h2 : ⟪‖v‖⁻¹ • v, ‖v‖⁻¹ • v⟫_ℝ = 1 := by rw [real_inner_smul_left, real_inner_smul_right, b]; field_simp
    have h3 : ⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫_ℝ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, o]; ring
    have h4 : ⟪‖v‖⁻¹ • v, ‖u‖⁻¹ • u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h3
    fin_cases i <;> fin_cases j
    exacts [h1, h3, h4, h2]
  have s := on.sum_inner_products_le (x := p) (s := Finset.univ)
  rw [Fin.sum_univ_two] at s
  have h1 : ‖⟪(![‖u‖⁻¹ • u, ‖v‖⁻¹ • v] : Fin 2 → E) 0, p⟫_ℝ‖ ^ 2 = CosineField.cosSq p u * ‖p‖ ^ 2 := by
    show ‖⟪‖u‖⁻¹ • u, p⟫_ℝ‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_comm, CosineField.cosSq]; field_simp
  have h2 : ‖⟪(![‖u‖⁻¹ • u, ‖v‖⁻¹ • v] : Fin 2 → E) 1, p⟫_ℝ‖ ^ 2 = CosineField.cosSq p v * ‖p‖ ^ 2 := by
    show ‖⟪‖v‖⁻¹ • v, p⟫_ℝ‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_comm, CosineField.cosSq]; field_simp
  rw [h1, h2] at s
  have q : 0 < ‖p‖ ^ 2 := by positivity
  unfold InCap at hu hv
  nlinarith

variable {V : Type}

/-- **A frame with few gaps**: at most `(3/√2 - 2)|X|` rays are in none of the three caps about its axes, and no ray is on a border. -/
theorem exists_frame [Fintype V] (x : V → E) (h0 : ∀ v, x v ≠ 0) :
    ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ ({v | ∀ i, ¬InCap (e i) (x v)} : Finset V).card ≤ (3 / √2 - 2) * Fintype.card V := by
  obtain ⟨μ, h⟩ := exists_uniform
  have := h.prob
  let T : Finset (Finset V) := Finset.univ.image fun v => {v}
  have hT : ∀ v, v ∈ rays T := fun v => mem_rays.2 ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), by simp⟩
  have gp : ∀ᵐ e ∂μ, Orthonormal ℝ e ∧ Generic x T e := h.orthonormal.and (h.generic h0)
  by_contra k
  push Not at k
  -- the least number of gaps, plus a bit, is a lower bound almost everywhere
  have low : ∀ᵐ e ∂μ, (⌊(3 / √2 - 2) * Fintype.card V⌋₊ + 1 : ℝ) ≤ ∑ v : V, 1 * ({e | Gp (ab e (x v))}).indicator (fun _ => (1 : ℝ)) e := by
    filter_upwards [gp] with e he
    have c : ∑ v : V, 1 * ({e | Gp (ab e (x v))}).indicator (fun _ => (1 : ℝ)) e = ({v | ∀ i, ¬InCap (e i) (x v)} : Finset V).card := by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      have : (∀ i, ¬InCap (e i) (x v)) ↔ Gp (ab e (x v)) := forall_congr' fun i => by
        rw [inCap_iff (he.1.1 i)]
        exact ⟨fun k => lt_of_le_of_ne (not_lt.1 k) (he.2 v (hT v) i), fun k => not_lt.2 k.le⟩
      by_cases q : Gp (ab e (x v)) <;> simp [Set.indicator, q, this]
    rw [c]
    have := (Nat.floor_lt' (by have := k e he.1; intro z; rw [z] at this; have : (3 / √2 - 2) * (Fintype.card V : ℝ) < 0 := by simpa using this
                               have p : 0 ≤ 3 / √2 - 2 := by
                                 have s : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
                                 have s0 : 0 < √2 := by positivity
                                 rw [sub_nonneg, le_div_iff₀ s0]; nlinarith
                               nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])).2 (k e he.1)
    exact_mod_cast this
  have a := average (μ := μ) Finset.univ (fun _ : V => 1) (fun v => {e | Gp (ab e (x v))}) (fun v _ => Uniform.mset measurableSet_Gp _) _ low
  have g : ∀ v : V, μ.real {e | Gp (ab e (x v))} = 3 / √2 - 2 := fun v => (item3 h (h0 v)).1
  simp only [g, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a
  have := Nat.lt_floor_add_one ((3 / √2 - 2) * (Fintype.card V : ℝ))
  linarith

theorem three_caps (a b c g n : ℕ) (s : a + b + c + g = n) {r : ℝ} (h : (g : ℝ) ≤ (3 / √2 - 2) * n) (hr : r = √2 - 1) :
    (g + c : ℝ) ≤ r * n ∨ (g + b : ℝ) ≤ r * n ∨ (g + a : ℝ) ≤ r * n := by
  have e : 3 / √2 = 3 / 2 * √2 := by
    have s : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have : 0 < √2 := by positivity
    field_simp; nlinarith
  rw [e] at h; subst hr
  have s' : (a + b + c + g : ℝ) = n := by exact_mod_cast s
  by_contra k
  push Not at k
  nlinarith [k.1, k.2.1, k.2.2]

/-- **Two caps about perpendicular axes leave at most `(√2 - 1)|X|` rays.** -/
theorem exists_two_caps [Fintype V] (x : V → E) (h0 : ∀ v, x v ≠ 0) :
    ∃ p q : E, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p, q⟫_ℝ = 0 ∧ {v | ¬InCap p (x v) ∧ ¬InCap q (x v)}.ncard ≤ ⌊(√2 - 1) * Fintype.card V⌋₊ := by
  obtain ⟨e, he, hg⟩ := exists_frame x h0
  let N : Fin 3 → Finset V := fun i => {v | InCap (e i) (x v)}
  let g : Finset V := {v | ∀ i, ¬InCap (e i) (x v)}
  have dis : ∀ i j, i ≠ j → ∀ v, InCap (e i) (x v) → InCap (e j) (x v) → False := fun i j ij v hi hj => by
    obtain ⟨k, ik, jk⟩ := SignField.third_other i j
    have s := row_sum he (h0 v) (i := i) (j := j) (k := k) ⟨ij, ik, jk⟩
    rw [inCap_iff (he.1 _)] at hi hj
    have := sq_nonneg (ab e (x v) k)
    unfold ab at s this
    linarith
  have tot : (N 0).card + (N 1).card + (N 2).card + g.card = Fintype.card V := by
    have each : ∀ v : V, (if InCap (e 0) (x v) then 1 else 0) + (if InCap (e 1) (x v) then 1 else 0) + (if InCap (e 2) (x v) then 1 else 0) +
        (if ∀ i, ¬InCap (e i) (x v) then 1 else 0) = 1 := fun v => by
      have a := dis 0 1 (by decide) v; have b := dis 0 2 (by decide) v; have c := dis 1 2 (by decide) v
      have f : (∀ i, ¬InCap (e i) (x v)) ↔ ¬InCap (e 0) (x v) ∧ ¬InCap (e 1) (x v) ∧ ¬InCap (e 2) (x v) := by
        rw [Fin.forall_fin_succ, Fin.forall_fin_two]; rfl
      simp only [f]
      by_cases p0 : InCap (e 0) (x v) <;> by_cases p1 : InCap (e 1) (x v) <;> by_cases p2 : InCap (e 2) (x v) <;> simp_all
    have := Finset.sum_congr rfl fun v (_ : v ∈ (Finset.univ : Finset V)) => each v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at this
    simpa only [N, g, Finset.card_filter, Finset.card_univ, Finset.sum_const, smul_eq_mul, mul_one] using this
  have fin : ∀ i j k : Fin 3, i ≠ j → (∀ l, l = i ∨ l = j ∨ l = k) → (g.card + (N k).card : ℝ) ≤ (√2 - 1) * Fintype.card V →
      ∃ p q : E, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p, q⟫_ℝ = 0 ∧ {v | ¬InCap p (x v) ∧ ¬InCap q (x v)}.ncard ≤ ⌊(√2 - 1) * Fintype.card V⌋₊ := fun i j k ij all h => by
    refine ⟨e i, e j, he.1 i, he.1 j, he.2 ij, Nat.le_floor (le_trans ?_ h)⟩
    have sub : {v | ¬InCap (e i) (x v) ∧ ¬InCap (e j) (x v)} ⊆ ((g ∪ N k : Finset V) : Set V) := fun v hv => by
      by_cases c : InCap (e k) (x v)
      · simp [N, c]
      · have : ∀ l, ¬InCap (e l) (x v) := fun l => by rcases all l with rfl | rfl | rfl; exacts [hv.1, hv.2, c]
        simp [g, this]
    have := (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ((Set.ncard_coe_finset _).le.trans (Finset.card_union_le _ _))
    exact_mod_cast this
  rcases three_caps _ _ _ _ _ tot hg rfl with h | h | h
  · exact fin 0 1 2 (by decide) (by decide) h
  · exact fin 0 2 1 (by decide) (by decide) h
  · exact fin 1 2 0 (by decide) (by decide) h

/-- Two caps, any axes: what is left has a bipartite rest. -/
theorem bipartite_of_caps (x : V → E) (p q : E) :
    ((orthGraph x).induce {v | ¬InCap p (x v) ∧ ¬InCap q (x v)}ᶜ).Colorable 2 := by
  have := bipartite_of_two (G := orthGraph x) (A := {v | InCap p (x v)}) (B := {v | InCap q (x v)}) (fun v hv w hw k => cap_oblique hv hw k.2) fun v hv w hw k => cap_oblique hv hw k.2
  rwa [show {v | ¬InCap p (x v) ∧ ¬InCap q (x v)} = ({v | InCap p (x v)} ∪ {v | InCap q (x v)})ᶜ from by ext v; simp]

end OddTransversal
