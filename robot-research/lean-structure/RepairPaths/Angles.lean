import RepairPaths.Return
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # The angle form (2) of the bound for a path that comes back (075, section 3) -/

open scoped InnerProductSpace
open TriangleRules Cutting Real

namespace RepairPaths

lemma concave_log_cos : ConcaveOn ℝ (Set.Ioo (-(π / 2)) (π / 2)) fun t => log (cos t) := by
  have c : ∀ t ∈ Set.Ioo (-(π / 2)) (π / 2), HasDerivAt (fun t => log (cos t)) (-tan t) t := fun t ht => by
    have := (hasDerivAt_cos t).log (cos_pos_of_mem_Ioo ht).ne'
    convert this using 1
    rw [tan_eq_sin_div_cos, neg_div]
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioo _ _) (fun t ht => (c t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioo]; exact fun t ht => (c t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro s hs t ht hst
    rw [(c s hs).deriv, (c t ht).deriv]
    exact neg_le_neg (strictMonoOn_tan.monotoneOn hs ht hst)

/-- Angles in `[0, π/2)` with sum at least `δ`: the product of the cosines is at most `cos (δ / n) ^ n`. -/
lemma prod_cos_le {n : ℕ} (hn : 0 < n) (θ : ℕ → ℝ) (h : ∀ i < n, 0 ≤ θ i ∧ θ i < π / 2) {δ : ℝ} (h0 : 0 ≤ δ)
    (hs : δ ≤ ∑ i ∈ Finset.range n, θ i) : ∏ i ∈ Finset.range n, cos (θ i) ≤ cos (δ / n) ^ n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have pp := pi_pos
  have mem : ∀ i ∈ Finset.range n, θ i ∈ Set.Ioo (-(π / 2)) (π / 2) := fun i hi => by
    have := h i (Finset.mem_range.1 hi); exact ⟨by linarith, this.2⟩
  have w1 : ∑ _i ∈ Finset.range n, (n : ℝ)⁻¹ = 1 := by simp [n0.ne']
  have j := concave_log_cos.le_map_sum (t := Finset.range n) (w := fun _ => (n : ℝ)⁻¹) (p := θ) (fun _ _ => by positivity) w1 mem
  have mm : ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ • θ i ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    (convex_Ioo _ _).sum_mem (fun _ _ => by positivity) w1 mem
  simp only [smul_eq_mul, ← Finset.mul_sum] at j mm
  set m := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, θ i
  have cm : 0 < cos m := cos_pos_of_mem_Ioo mm
  have ci : ∀ i ∈ Finset.range n, cos (θ i) ≠ 0 := fun i hi => (cos_pos_of_mem_Ioo (mem i hi)).ne'
  have p0 : 0 < ∏ i ∈ Finset.range n, cos (θ i) := Finset.prod_pos fun i hi => cos_pos_of_mem_Ioo (mem i hi)
  have k : ∏ i ∈ Finset.range n, cos (θ i) ≤ cos m ^ n := by
    rw [← log_le_log_iff p0 (pow_pos cm n), log_prod ci, log_pow]
    rw [inv_mul_le_iff₀ n0] at j; exact j
  refine k.trans (pow_le_pow_left₀ cm.le ?_ n)
  have : δ / n ≤ m := by rw [div_le_iff₀ n0]; simp only [m]; field_simp; exact hs
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [mm.2]) this

/-- The angle of a chain of vectors is at most the sum of the angles. -/
lemma angle_chain (v : ℕ → E) (n : ℕ) :
    InnerProductGeometry.angle (v 0) (v n) ≤ ∑ i ∈ Finset.range n, InnerProductGeometry.angle (v i) (v (i + 1)) ∨ n = 0 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    left
    rw [Finset.sum_range_succ]
    rcases ih with ih | rfl
    · exact (InnerProductGeometry.angle_le_angle_add_angle _ (v n) _).trans (by linarith)
    · simp

/-- The angle between two rays, in `[0, π/2]`. -/
noncomputable def rayAngle (u v : E) : ℝ := arccos √(cosSq u v)

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : Set V} {a : V}

lemma Path.two_le (q : Path x T S a) (hx : IsRays x) (hT : Realizes x T) (hst : q.s = q.t) : 2 ≤ q.len := by
  have := q.pos
  by_contra h
  exact q.ends_ne hx hT (by omega) hst

lemma cosSq_smul_left {r : ℝ} (hr : r ≠ 0) (u v : E) : cosSq (r • u) v = cosSq u v := by
  simp only [cosSq, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [show (r * ⟪u, v⟫_ℝ) ^ 2 = r ^ 2 * ⟪u, v⟫_ℝ ^ 2 by ring, show r * (r * ⟪u, u⟫_ℝ) * ⟪v, v⟫_ℝ = r ^ 2 * (⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

lemma cosSq_comm (u v : E) : cosSq u v = cosSq v u := by rw [cosSq, cosSq, ip_comm u v, mul_comm ⟪u, u⟫_ℝ]

/-- Two unit vectors perpendicular to `a` and strictly within 45 degrees of the pole. -/
lemma cos_gt {a p n m : E} (ha : a ≠ 0) (hp : p ≠ 0) (n1 : ⟪n, n⟫_ℝ = 1) (m1 : ⟪m, m⟫_ℝ = 1) (an : ⟪a, n⟫_ℝ = 0) (am : ⟪a, m⟫_ℝ = 0)
    (pn : 0 < ⟪p, n⟫_ℝ) (pm : 0 < ⟪p, m⟫_ℝ) (pn' : ⟪p, p⟫_ℝ < 2 * ⟪p, n⟫_ℝ ^ 2) (pm' : ⟪p, p⟫_ℝ < 2 * ⟪p, m⟫_ℝ ^ 2) :
    1 < (1 - cosSq p a) * (1 + ⟪n, m⟫_ℝ) := by
  have pp := ip_pos hp; have aa := ip_pos ha
  have h := cs (off a p) (n + m)
  rw [off_self ha, inner_add_right, off_inner an, off_inner am] at h
  simp only [inner_add_left, inner_add_right, n1, m1, ip_comm m n] at h
  have e : ⟪p, p⟫_ℝ - ⟪a, p⟫_ℝ ^ 2 / ⟪a, a⟫_ℝ = ⟪p, p⟫_ℝ * (1 - cosSq p a) := by
    rw [cosSq, ip_comm p a]; field_simp
  rw [e] at h
  have pr : ⟪p, p⟫_ℝ < 2 * (⟪p, n⟫_ℝ * ⟪p, m⟫_ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    calc ⟪p, p⟫_ℝ ^ 2 = ⟪p, p⟫_ℝ * ⟪p, p⟫_ℝ := sq _
      _ < (2 * ⟪p, n⟫_ℝ ^ 2) * (2 * ⟪p, m⟫_ℝ ^ 2) := mul_lt_mul'' pn' pm' pp.le pp.le
      _ = _ := by ring
  refine lt_of_mul_lt_mul_left (a := 2 * ⟪p, p⟫_ℝ) ?_ (by positivity)
  nlinarith

/-- **Formula (2)**, for every path that comes back, in a cap of 45 degrees: `δ` is the angle between the first and the last blocker,
`h² = cos²` of the angle between the kept ray and the axis, `u²` the same for the pole and the axis. -/
theorem Path.returning_angle (q : Path x T S a) (hx : IsRays x) (hT : Realizes x T) {p : E} (hp : p ≠ 0) (hS : S = cap x p)
    (hst : q.s = q.t) {δ : ℝ} (hδ : δ = rayAngle (x (q.y 0)) (x (q.y (q.len - 1)))) :
    0 < δ ∧ δ < 2 * arccos (1 / √(2 - 2 * cosSq p (x a))) ∧
    cosSq (x q.s) (x a) / (1 - cosSq (x q.s) (x a)) ≤ sin (δ / 2) ^ 2 * cos (δ / (q.len - 1 : ℕ)) ^ (q.len - 1) := by
  have l2 := q.two_le hx hT hst
  have a0 := hx.ne_zero a
  have aa := ip_pos a0
  obtain ⟨n, hn, hr, pos, main⟩ := q.returning hx hT hp hS hst
  have hl : q.len - 1 < q.len := Nat.sub_lt q.pos one_pos
  obtain ⟨n1, an, pn, pn'⟩ := hn 0 q.pos
  obtain ⟨m1, am, pm, pm'⟩ := hn _ hl
  have g := cos_gt a0 hp n1 m1 an am pn pm pn' pm'
  have nor : ∀ i < q.len, ‖n i‖ = 1 := fun i hi => by
    have := (hn i hi).1
    rw [real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have ang : ∀ i < q.len, ∀ j < q.len, InnerProductGeometry.angle (n i) (n j) = arccos ⟪n i, n j⟫_ℝ := fun i hi j hj => by
    rw [InnerProductGeometry.angle, nor i hi, nor j hj, mul_one, div_one]
  have le1 : ∀ i < q.len, ∀ j < q.len, ⟪n i, n j⟫_ℝ ≤ 1 := fun i hi j hj => by
    have := real_inner_le_norm (n i) (n j); rwa [nor i hi, nor j hj, mul_one] at this
  have hC := pos 0 q.pos _ hl
  have hC1 := le1 0 q.pos _ hl
  have dC : δ = arccos ⟪n 0, n (q.len - 1)⟫_ℝ := by
    obtain ⟨r, r0, e⟩ := hr 0 q.pos
    obtain ⟨r', r0', e'⟩ := hr _ hl
    have : cosSq (x (q.y 0)) (x (q.y (q.len - 1))) = ⟪n 0, n (q.len - 1)⟫_ℝ ^ 2 := by
      rw [← cosSq_smul_left r0, ← e, cosSq_comm, ← cosSq_smul_left r0', ← e', cosSq_comm, cosSq, n1, m1, mul_one, div_one]
    rw [hδ, rayAngle, this, sqrt_sq hC.le]
  set C := ⟪n 0, n (q.len - 1)⟫_ℝ
  have ss := ip_pos (hx.ne_zero q.s)
  have h0 : 0 < ⟪x q.s, x a⟫_ℝ ^ 2 / ⟪x a, x a⟫_ℝ := by
    have : ⟪x q.s, x a⟫_ℝ ≠ 0 := fun e => q.start.2 (ip_zero_comm e)
    positivity
  have mem : ∀ i ∈ Finset.range (q.len - 1), i < q.len ∧ i + 1 < q.len := fun i hi => by
    have := Finset.mem_range.1 hi; omega
  have P0 : 0 ≤ ∏ i ∈ Finset.range (q.len - 1), ⟪n i, n (i + 1)⟫_ℝ := Finset.prod_nonneg fun i hi => (pos i (mem i hi).1 _ (mem i hi).2).le
  have cd : cos δ = C := by rw [dC, cos_arccos (by linarith) hC1]
  have hh : cosSq (x q.s) (x a) = ⟪x q.s, x a⟫_ℝ ^ 2 / ⟪x a, x a⟫_ℝ / ⟪x q.s, x q.s⟫_ℝ := by rw [cosSq]; field_simp
  set H := ⟪x q.s, x a⟫_ℝ ^ 2 / ⟪x a, x a⟫_ℝ
  set N := ⟪x q.s, x q.s⟫_ℝ
  set Q := ∏ i ∈ Finset.range (q.len - 1), ⟪n i, n (i + 1)⟫_ℝ
  have NH : 0 < N - H := by
    by_contra hh
    have : Q * ((N - H) * ((1 - C) / 2)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos P0 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    linarith
  have C1 : C < 1 := by
    refine lt_of_le_of_ne hC1 fun e => ?_
    rw [e] at main; simp at main; linarith
  have d0 : 0 < δ := by rw [dC]; exact arccos_pos.2 C1
  refine ⟨d0, ?_, ?_⟩
  · have D0 : 0 < 1 - cosSq p (x a) := by
      by_contra hh
      have := mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - cosSq p (x a) ≤ 0) (by linarith : 0 ≤ 1 + C)
      linarith
    set D := 1 - cosSq p (x a)
    have e2 : 2 - 2 * cosSq p (x a) = 2 * D := by simp only [D]; ring
    have D1 : 1 < 2 * D := by nlinarith
    rw [e2]
    have t0 : 0 ≤ 1 / √(2 * D) := by positivity
    have t2 : (1 / √(2 * D)) ^ 2 = 1 / (2 * D) := by rw [div_pow, sq_sqrt (by linarith), one_pow]
    have t1 : 1 / √(2 * D) ≤ 1 := by
      rw [div_le_one (sqrt_pos.2 (by linarith))]; exact one_le_sqrt.2 D1.le
    have c2 : cos (2 * arccos (1 / √(2 * D))) < C := by
      rw [cos_two_mul, cos_arccos (by linarith) t1, t2]
      have : 2 * (1 / (2 * D)) = 1 / D := by field_simp
      rw [this, sub_lt_iff_lt_add, div_lt_iff₀ D0]; linarith
    have b0 := arccos_nonneg (1 / √(2 * D))
    have b1 := arccos_le_pi_div_two.2 t0
    rw [← cd] at c2
    by_contra hh
    exact absurd (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by rw [dC]; exact arccos_le_pi _) (not_lt.1 hh)) (not_le.2 c2)
  · have sn : sin (δ / 2) ^ 2 = (1 - C) / 2 := by
      have := Real.cos_sq (δ / 2)
      rw [mul_div_cancel₀ δ two_ne_zero] at this
      have := sin_sq_add_cos_sq (δ / 2)
      rw [← cd]; linarith
    have pc : Q ≤ cos (δ / (q.len - 1 : ℕ)) ^ (q.len - 1) := by
      have : Q = ∏ i ∈ Finset.range (q.len - 1), cos (InnerProductGeometry.angle (n i) (n (i + 1))) :=
        Finset.prod_congr rfl fun i hi => by
          rw [ang i (mem i hi).1 _ (mem i hi).2, cos_arccos (by linarith [pos i (mem i hi).1 _ (mem i hi).2]) (le1 i (mem i hi).1 _ (mem i hi).2)]
      rw [this]
      refine prod_cos_le (by omega) _ (fun i hi => ⟨InnerProductGeometry.angle_nonneg _ _, ?_⟩) d0.le ?_
      · rw [ang i (by omega) _ (by omega)]; exact arccos_lt_pi_div_two.2 (pos i (by omega) _ (by omega))
      · rcases angle_chain n (q.len - 1) with h | h
        · rw [dC, ← ang 0 q.pos _ hl]; exact h
        · omega
    have N0 : N ≠ 0 := ss.ne'
    have e : H / N / (1 - H / N) = H / (N - H) := by
      have : N - H ≠ 0 := NH.ne'
      field_simp
    rw [hh, e, sn, div_le_iff₀ NH]
    calc H ≤ Q * ((N - H) * ((1 - C) / 2)) := main
      _ ≤ cos (δ / (q.len - 1 : ℕ)) ^ (q.len - 1) * ((N - H) * ((1 - C) / 2)) :=
          mul_le_mul_of_nonneg_right pc (mul_nonneg NH.le (by linarith))
      _ = _ := by ring

/-- **The bound without the cosines**: `h² (3 - 4u²) < 1 - 2u²`. -/
theorem Path.returning_cap (q : Path x T S a) (hx : IsRays x) (hT : Realizes x T) {p : E} (hp : p ≠ 0) (hS : S = cap x p)
    (hst : q.s = q.t) : cosSq (x q.s) (x a) * (3 - 4 * cosSq p (x a)) < 1 - 2 * cosSq p (x a) := by
  have a0 := hx.ne_zero a
  have aa := ip_pos a0
  obtain ⟨n, hn, hr, pos, main⟩ := q.returning hx hT hp hS hst
  have hl : q.len - 1 < q.len := Nat.sub_lt q.pos one_pos
  obtain ⟨n1, an, pn, pn'⟩ := hn 0 q.pos
  obtain ⟨m1, am, pm, pm'⟩ := hn _ hl
  have g := cos_gt a0 hp n1 m1 an am pn pm pn' pm'
  have le1 : ∀ i < q.len, ∀ j < q.len, ⟪n i, n j⟫_ℝ ≤ 1 := fun i hi j hj => by
    have := cs (n i) (n j)
    rw [(hn i hi).1, (hn j hj).1] at this
    nlinarith [pos i hi j hj]
  have hC := pos 0 q.pos _ hl
  have hC1 := le1 0 q.pos _ hl
  set C := ⟪n 0, n (q.len - 1)⟫_ℝ
  have ss := ip_pos (hx.ne_zero q.s)
  have mem : ∀ i ∈ Finset.range (q.len - 1), i < q.len ∧ i + 1 < q.len := fun i hi => by
    have := Finset.mem_range.1 hi; omega
  have P1 : ∏ i ∈ Finset.range (q.len - 1), ⟪n i, n (i + 1)⟫_ℝ ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => (pos i (mem i hi).1 _ (mem i hi).2).le) fun i hi => le1 i (mem i hi).1 _ (mem i hi).2
  have hh : ⟪x q.s, x a⟫_ℝ ^ 2 / ⟪x a, x a⟫_ℝ = cosSq (x q.s) (x a) * ⟪x q.s, x q.s⟫_ℝ := by rw [cosSq]; field_simp
  have h1 : cosSq (x q.s) (x a) ≤ 1 := by
    rw [cosSq, div_le_one (mul_pos ss aa)]; exact cs _ _
  rw [hh] at main
  set N := ⟪x q.s, x q.s⟫_ℝ
  set h := cosSq (x q.s) (x a)
  set u := cosSq p (x a)
  have R0 : 0 ≤ (N - h * N) * ((1 - C) / 2) := mul_nonneg (by nlinarith) (by linarith)
  have m2 : h * N ≤ (N - h * N) * ((1 - C) / 2) := main.trans (mul_le_of_le_one_left R0 P1)
  have m3 : 2 * h ≤ (1 - h) * (1 - C) := by
    refine le_of_mul_le_mul_right (a := N) ?_ ss
    linarith
  have D0 : 0 < 1 - u := by
    by_contra hh
    have := mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - u ≤ 0) (by linarith : 0 ≤ 1 + C)
    linarith
  have h2 : h < 1 := by
    refine lt_of_le_of_ne h1 fun e => ?_
    rw [e] at m3; norm_num at m3
  have m4 := mul_le_mul_of_nonneg_left m3 D0.le
  have m5 : (1 - h) * ((1 - u) * (1 - C)) < (1 - h) * (1 - 2 * u) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
  linarith

lemma cosSq_nonneg (u v : E) : 0 ≤ cosSq u v := by
  have := (real_inner_self_nonneg (x := u) : 0 ≤ ⟪u, u⟫_ℝ); have := (real_inner_self_nonneg (x := v) : 0 ≤ ⟪v, v⟫_ℝ)
  unfold cosSq; positivity

/-- `h² < 1/3` at every axis; `h² < 1/5` if the pole has `u² ≥ 1/3` there. -/
theorem Path.returning_third (q : Path x T S a) (hx : IsRays x) (hT : Realizes x T) {p : E} (hp : p ≠ 0) (hS : S = cap x p)
    (hst : q.s = q.t) : cosSq (x q.s) (x a) < 1 / 3 ∧ (1 / 3 ≤ cosSq p (x a) → cosSq (x q.s) (x a) < 1 / 5) := by
  have m := q.returning_cap hx hT hp hS hst
  have h0 := cosSq_nonneg (x q.s) (x a)
  have u0 := cosSq_nonneg p (x a)
  have u1 : cosSq p (x a) < 1 / 2 := by
    by_contra hh
    have u2 : cosSq p (x a) ≤ 1 := by
      rw [cosSq, div_le_one (mul_pos (ip_pos hp) (ip_pos (hx.ne_zero a)))]; exact cs _ _
    obtain ⟨n, hn, -, pos, -⟩ := q.returning hx hT hp hS hst
    obtain ⟨n1, an, pn, pn'⟩ := hn 0 q.pos
    have g := cos_gt (hx.ne_zero a) hp n1 n1 an an pn pn pn' pn'
    rw [n1] at g; linarith
  constructor
  · by_contra hh; nlinarith
  · intro u3; by_contra hh; nlinarith

/-- **One kept ray is not both ends at all three axes.** -/
theorem not_all_three (hx : IsRays x) (hT : Realizes x T) {F : Fin 3 → V} (hF : Tri (x (F 0)) (x (F 1)) (x (F 2))) {p : E} (hp : p ≠ 0)
    (hS : S = cap x p) (q : ∀ i, Path x T S (F i)) (s : V) : ¬∀ i, (q i).s = s ∧ (q i).t = s := by
  intro h
  have k : ∀ i, cosSq (x s) (x (F i)) < 1 / 3 := fun i => by
    have := ((q i).returning_third hx hT hp hS ((h i).1.trans (h i).2.symm)).1
    rwa [(h i).1] at this
  have e := hF.parseval (x s) (x s)
  have ss := ip_pos (hx.ne_zero s)
  have sum : cosSq (x s) (x (F 0)) + cosSq (x s) (x (F 1)) + cosSq (x s) (x (F 2)) = 1 := by
    have a := ip_pos hF.u0; have b := ip_pos hF.v0; have c := ip_pos hF.w0
    have : ∀ i, 0 < ⟪x (F i), x (F i)⟫_ℝ → cosSq (x s) (x (F i)) = ⟪x (F i), x s⟫_ℝ * ⟪x (F i), x s⟫_ℝ / ⟪x (F i), x (F i)⟫_ℝ / ⟪x s, x s⟫_ℝ :=
      fun i hi => by rw [cosSq, ip_comm (x s) (x (F i))]; field_simp
    rw [this 0 a, this 1 b, this 2 c, ← add_div, ← add_div, ← e, div_self ss.ne']
  linarith [k 0, k 1, k 2]

end RepairPaths
