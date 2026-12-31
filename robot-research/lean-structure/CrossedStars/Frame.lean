import CrossedStars.Stars
import CrossedStars.Logs

/-!
# Coordinates (056bp47, section 1)

READ THIS.  `Frame x e U c d z s`: after the orthogonal map `U` the 25 rays are the positions `pos c d z`; `s` says which leaf is `U + t H`.  `exists_frame`: every configuration has one, with `c, d > 0`
and `c² + d² = 1`.  `touch_iff`: contact means `|± z - z'| = ± log c` or `± log d`; `leaf_once`: only one right angle between two wings.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace CrossedStars

variable {V : Type} {x : V → E} {e : Fin 12 → Fin 3 → V}

theorem inner3 (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring

/-- **The coordinates**: `U` takes the positions to the rays. -/
structure Frame (x : V → E) (e : Fin 12 → Fin 3 → V) (U : E ≃ₗᵢ[ℝ] E) (c d : ℝ) (z : Fin 10 → ℝ) (s : Fin 10 → Fin 2) : Prop where
  cpos : 0 < c
  dpos : 0 < d
  one : c ^ 2 + d ^ 2 = 1
  five : ∀ i : Fin 5, ∃ r : ℝ, r ≠ 0 ∧ x (name e (.inl i)) = r • U (pos c d z (.inl i))
  leaves : ∀ i a, ∃ r : ℝ, r ≠ 0 ∧ x (leaf e i (a + s i)) = r • U (pos c d z (.inr (i, a)))

/-- Three axes. -/
theorem axes {X Y H : E} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hH : ‖H‖ = 1) (XY : ⟪X, Y⟫_ℝ = 0) (XH : ⟪X, H⟫_ℝ = 0) (YH : ⟪Y, H⟫_ℝ = 0) : ∃ B : OrthonormalBasis (Fin 3) ℝ E, B 0 = X ∧ B 1 = Y ∧ B 2 = H := by
  have on : Orthonormal ℝ ![X, Y, H] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hX, hY, hH, XY, XH, YH, real_inner_comm X Y, real_inner_comm X H, real_inner_comm Y H]
  refine ⟨OrthonormalBasis.mk on (on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge, ?_, ?_, ?_⟩ <;> rw [OrthonormalBasis.coe_mk] <;> rfl

/-- A vector at right angles to `H` and to a direction `(p, q)`. -/
theorem in_plane {p q : ℝ} (pq : p ^ 2 + q ^ 2 = 1) {v : E} (h : p * v 0 + q * v 1 = 0) : v 0 = (p * v 1 - q * v 0) * -q ∧ v 1 = (p * v 1 - q * v 0) * p := by
  constructor
  · linear_combination -v 0 * pq + p * h
  · linear_combination -v 1 * pq + q * h

theorem cen_dir (c d : ℝ) (k : Fin 4) : dir c d k = (-(cen c d k).2, (cen c d k).1) := by fin_cases k <;> simp [dir, cen]

/-- **One wing**: two vectors `v 0`, `v 1` at right angles to each other and to the unit vector `(p, q, 0)`, with `H`-component and other component not 0, are multiples of `U + t H`, `U - H/t`. -/
theorem wing_coords {p q : ℝ} (pq : p ^ 2 + q ^ 2 = 1) {v : Fin 2 → E} (h : ∀ a, p * v a 0 + q * v a 1 = 0) (h2 : ∀ a, v a 2 ≠ 0) (h1 : ∀ a, p * v a 1 - q * v a 0 ≠ 0) (o : ⟪v 0, v 1⟫_ℝ = 0) :
    ∃ (z : ℝ) (s : Fin 2), ∀ a, ∃ r : ℝ, r ≠ 0 ∧ v (a + s) = r • !₂[-q, p, if a = 0 then Real.exp z else -Real.exp (-z)] := by
  have key : ∀ a b, ⟪v a, v b⟫_ℝ = 0 → 0 < v a 2 / (p * v a 1 - q * v a 0) → ∃ z, (∃ r : ℝ, r ≠ 0 ∧ v a = r • !₂[-q, p, Real.exp z]) ∧ ∃ r : ℝ, r ≠ 0 ∧ v b = r • !₂[-q, p, -Real.exp (-z)] := fun a b ab pos => by
    set α := p * v a 1 - q * v a 0 with hα
    set β := p * v b 1 - q * v b 0 with hβ
    have ha := in_plane pq (h a); have hb := in_plane pq (h b)
    rw [← hα] at ha; rw [← hβ] at hb
    have α0 : α ≠ 0 := h1 a; have β0 : β ≠ 0 := h1 b
    have ab : α * β + v a 2 * v b 2 = 0 := by
      rw [inner3, ha.1, ha.2, hb.1, hb.2] at ab; linear_combination ab - α * β * pq
    refine ⟨Real.log (v a 2 / α), ⟨α, α0, ?_⟩, β, β0, ?_⟩
    · ext i; rw [Real.exp_log pos]; fin_cases i
      · simpa using ha.1
      · simpa using ha.2
      · simp; field_simp
    · ext i; rw [Real.exp_neg, Real.exp_log pos]; have := h2 a; fin_cases i
      · simpa using hb.1
      · simpa using hb.2
      · simp; field_simp; linear_combination ab
  rcases lt_or_gt_of_ne (div_ne_zero (h2 0) (h1 0)) with n | n
  · have o' : ⟪v 1, v 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
    have pos : 0 < v 1 2 / (p * v 1 1 - q * v 1 0) := by
      have ha := in_plane pq (h 0); have hb := in_plane pq (h 1)
      set α := p * v 0 1 - q * v 0 0 with hα
      set β := p * v 1 1 - q * v 1 0 with hβ
      have ab : α * β + v 0 2 * v 1 2 = 0 := by
        rw [inner3, ha.1, ha.2, hb.1, hb.2] at o; linear_combination o - α * β * pq
      have e : v 0 2 / α * (v 1 2 / β) = -1 := by have α0 : α ≠ 0 := h1 0; have β0 : β ≠ 0 := h1 1; field_simp; linear_combination ab
      by_contra k; nlinarith [mul_nonneg_of_nonpos_of_nonpos n.le (not_lt.1 k)]
    obtain ⟨z, A, B⟩ := key 1 0 o' pos
    exact ⟨z, 1, fun a => by fin_cases a <;> [simpa using A; simpa using B]⟩
  · obtain ⟨z, A, B⟩ := key 0 1 o n
    exact ⟨z, 0, fun a => by fin_cases a <;> [simpa using A; simpa using B]⟩

/-- **Every configuration has coordinates.** -/
theorem exists_frame (h : Crossed x e) : ∃ U c d z s, Frame x e U c d z s := by
  have n0 := h.bases.rays.1
  have no : ∀ v, 0 < ‖x v‖ := fun v => norm_pos_iff.2 (n0 v)
  -- the signs of `X`, `Y`
  let sg : V → ℝ := fun v => ⟪x v, x (centre e 2)⟫_ℝ / |⟪x v, x (centre e 2)⟫_ℝ|
  have sg1 : ∀ v, ⟪x v, x (centre e 2)⟫_ℝ ≠ 0 → |sg v| = 1 := fun v hv => by simp only [sg]; rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hv)]
  have xc := h.not_across (k := 0) (l := 2) (by decide)
  have yc := h.not_across (k := 1) (l := 2) (by decide)
  have un : ∀ v, |sg v| = 1 → ‖(sg v / ‖x v‖) • x v‖ = 1 := fun v hv => by
    rw [norm_smul, Real.norm_eq_abs, abs_div, hv, abs_of_pos (no v), one_div, inv_mul_cancel₀ (no v).ne']
  have pos : ∀ v, ⟪x v, x (centre e 2)⟫_ℝ ≠ 0 → 0 < ⟪(sg v / ‖x v‖) • x v, x (centre e 2)⟫_ℝ := fun v hv => by
    rw [real_inner_smul_left]; simp only [sg]
    rw [show ∀ t a n : ℝ, t / a / n * t = t * t / (a * n) by intros; field_simp]
    exact div_pos (mul_self_pos.2 hv) (mul_pos (abs_pos.2 hv) (no v))
  have hx0 : ⟪x (centre e 0), x (centre e 1)⟫_ℝ = 0 := h.centre_opp 0
  obtain ⟨B, B0, B1, B2⟩ := axes (un _ (sg1 _ xc)) (un _ (sg1 _ yc)) (H := (‖x (e 0 0)‖)⁻¹ • x (e 0 0)) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (no _).ne'])
    (by rw [real_inner_smul_left, real_inner_smul_right, hx0, mul_zero, mul_zero]) (by rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, h.hub_centre, mul_zero, mul_zero])
    (by rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, h.hub_centre, mul_zero, mul_zero])
  -- the coordinates
  let p : V → E := fun v => B.repr (x v)
  have pi : ∀ v w, ⟪p v, p w⟫_ℝ = ⟪x v, x w⟫_ℝ := fun v w => B.repr.inner_map_map _ _
  have co : ∀ v i, p v i = ⟪B i, x v⟫_ℝ := fun v i => B.repr_apply_apply _ _
  have back : ∀ {v : V} {r : ℝ} {P : E}, p v = r • P → x v = r • B.repr.symm P := fun {v r P} k => by rw [← map_smul, ← k]; exact (B.repr.symm_apply_apply _).symm
  have hub : ∀ v, p v 2 = (‖x (e 0 0)‖)⁻¹ * ⟪x (e 0 0), x v⟫_ℝ := fun v => by rw [co, B2, real_inner_smul_left]
  have p0 : ∀ v, p v 0 = sg (centre e 0) / ‖x (centre e 0)‖ * ⟪x (centre e 0), x v⟫_ℝ := fun v => by rw [co, B0, real_inner_smul_left]
  have p1 : ∀ v, p v 1 = sg (centre e 1) / ‖x (centre e 1)‖ * ⟪x (centre e 1), x v⟫_ℝ := fun v => by rw [co, B1, real_inner_smul_left]
  have c2 : ∀ k, p (centre e k) 2 = 0 := fun k => by rw [hub, h.hub_centre, mul_zero]
  have hub0 : ∀ k, ⟪x (centre e k), x (e 0 0)⟫_ℝ = 0 := fun k => by rw [real_inner_comm]; exact h.hub_centre k
  have sne : ∀ v, ⟪x v, x (centre e 2)⟫_ℝ ≠ 0 → sg v / ‖x v‖ ≠ 0 := fun v hv => div_ne_zero (fun k => by have := sg1 v hv; rw [k, abs_zero] at this; exact zero_ne_one this) (no v).ne'
  have self : ∀ v, ⟪x v, x v⟫_ℝ ≠ 0 := fun v => inner_self_ne_zero.2 (n0 v)
  set C := p (centre e 2) with hC
  have C0 : 0 < C 0 := by rw [hC, co, B0]; exact pos _ xc
  have C1 : 0 < C 1 := by rw [hC, co, B1]; exact pos _ yc
  let n := √(C 0 ^ 2 + C 1 ^ 2)
  have nn : n ^ 2 = C 0 ^ 2 + C 1 ^ 2 := Real.sq_sqrt (by positivity)
  have n1 : 0 < n := Real.sqrt_pos.2 (by positivity)
  let c := C 0 / n; let d := C 1 / n
  have one : c ^ 2 + d ^ 2 = 1 := by simp only [c, d]; rw [div_pow, div_pow, ← add_div, nn, div_self (by positivity)]
  -- the centres
  have cent : ∀ k, ∃ r : ℝ, r ≠ 0 ∧ p (centre e k) = r • !₂[(cen c d k).1, (cen c d k).2, 0] := by
    intro k
    have ck := c2 k
    fin_cases k
    · refine ⟨_, mul_ne_zero (sne _ xc) (self (centre e 0)), ?_⟩
      ext i; fin_cases i
      · simpa [cen] using p0 (centre e 0)
      · simpa [cen, real_inner_comm, hx0] using p1 (centre e 0)
      · simpa [cen] using ck
    · refine ⟨_, mul_ne_zero (sne _ yc) (self (centre e 1)), ?_⟩
      ext i; fin_cases i
      · simpa [cen, hx0] using p0 (centre e 1)
      · simpa [cen] using p1 (centre e 1)
      · simpa [cen] using ck
    · refine ⟨n, n1.ne', ?_⟩
      ext i; fin_cases i
      · simp [cen, c]; field_simp; rfl
      · simp [cen, d]; field_simp; rfl
      · simpa [cen] using ck
    · have o : ⟪C, p (centre e 3)⟫_ℝ = 0 := by rw [hC, pi]; exact h.centre_opp 2
      rw [inner3, show C 2 = 0 from c2 2, zero_mul, add_zero] at o
      have q := in_plane one (v := p (centre e 3)) (by simp only [c, d]; field_simp; linear_combination o)
      refine ⟨c * p (centre e 3) 1 - d * p (centre e 3) 0, fun k => n0 (centre e 3) ?_, ?_⟩
      · rw [k, zero_mul, zero_mul] at q
        have : p (centre e 3) = 0 := by ext i; fin_cases i <;> [exact q.1; exact q.2; exact ck]
        exact (map_eq_zero_iff _ B.repr.injective).1 this
      · ext i; fin_cases i
        · simpa [cen] using q.1
        · simpa [cen] using q.2
        · simpa [cen] using ck
  have unit : ∀ k, (cen c d k).1 ^ 2 + (cen c d k).2 ^ 2 = 1 := fun k => by fin_cases k <;> simp [cen] <;> linarith
  -- the leaves
  have lv : ∀ i : Fin 10, ∃ (z : ℝ) (s : Fin 2), ∀ a, ∃ r : ℝ, r ≠ 0 ∧ p (leaf e i (a + s)) = r • !₂[-(cen c d (star i)).2, (cen c d (star i)).1, if a = 0 then Real.exp z else -Real.exp (-z)] := by
    intro i
    obtain ⟨r, r0, hr⟩ := cent (star i)
    obtain ⟨r', r0', hr'⟩ := cent (opp (star i))
    refine wing_coords (unit (star i)) (v := fun a => p (leaf e i a)) (fun a => ?_) (fun a => ?_) (fun a => ?_) (by rw [pi]; exact h.leaf_leaf i (by decide))
    · have := h.centre_leaf i a
      rw [← pi, hr, real_inner_smul_left, inner3] at this
      simpa using (mul_eq_zero.1 this).resolve_left r0
    · rw [hub]; exact mul_ne_zero (inv_ne_zero (no _).ne') (h.leaf_hub i a)
    · intro k
      refine h.leaf_other i a ?_
      rw [← pi, hr', real_inner_smul_left, inner3]
      revert k; generalize star i = k; fin_cases k <;> simp [cen, opp] <;> intro k <;> right <;> linarith
  choose z s hz using lv
  refine ⟨B.repr.symm, c, d, z, s, div_pos C0 n1, div_pos C1 n1, one, fun j => ?_, fun i a => ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) j
    · show ∃ r : ℝ, r ≠ 0 ∧ x (e 0 0) = _
      refine ⟨_, mul_ne_zero (inv_ne_zero (no (e 0 0)).ne') (self (e 0 0)), back ?_⟩
      ext i; fin_cases i
      · simpa [CrossedStars.pos, hub0] using p0 (e 0 0)
      · simpa [CrossedStars.pos, hub0] using p1 (e 0 0)
      · simpa [CrossedStars.pos] using hub (e 0 0)
    · obtain ⟨r, r0, hr⟩ := cent k
      exact ⟨r, r0, back hr⟩
  · obtain ⟨r, r0, hr⟩ := hz i a
    refine ⟨r, r0, back (hr.trans ?_)⟩
    simp only [CrossedStars.pos, Sum.elim_inr, cen_dir]

end CrossedStars
