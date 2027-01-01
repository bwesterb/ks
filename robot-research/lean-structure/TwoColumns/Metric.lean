import TwoColumns.MetricData

/-!
# The rigid eighteen rays: two metric facts (057zzbi, section 2)

READ THIS.  `tied`: only two terminals have the absolute unit dot product `2 / ρ³`.  `no_plane`: no third ray is in the plane of two terminals.  Certificates: `D * s` is a nonzero constant modulo `P`.
-/

open scoped InnerProductSpace
open TriangleRules Finset ParityBlocks

namespace TwoColumns

set_option maxRecDepth 100000

/-- `(1+u)^6 dot² - 4 |v|²|w|²` after clearing. -/
def gapP (v w : Fin 18) (k : Bool × Bool) : List ℤ := addP (mulP (mulP (powP [1, 1] 6) (mulP (if k.1 then Uu else Vv) (if k.2 then [0, 1] else [1]))) (powP (dotP v w) 2)) (scale (-4) (mulP Vv (mulP (dotP v v) (dotP w w))))

/-- The remainder modulo `P`, as `x + y u + z u²`. -/
def remP (l : List ℤ) : ℤ × ℤ × ℤ := l.foldr (fun a r => (a + r.2.2, r.1 - 2 * r.2.2, r.2.1 - 3 * r.2.2)) (0, 0, 0)
/-- The remainder is a nonzero constant. -/
def unitP (l : List ℤ) : Bool := (remP l).1 != 0 && ((remP l).2.1 == 0 && (remP l).2.2 == 0)

theorem untied_ok : ∀ e ∈ untied, okDot e.2.2.1 e.1 e.2.1 = true ∧ okDot (false, false) e.1 e.1 = true ∧ okDot (false, false) e.2.1 e.2.1 = true ∧
    unitP (mulP (gapP e.1 e.2.1 e.2.2.1) e.2.2.2) = true := by decide +kernel
theorem untied_all : ∀ v w : Fin 18, v < w → (v ∈ ends3 ∧ w ∈ ends3) ∨ ∃ e ∈ untied, e.1 = v ∧ e.2.1 = w := by decide +kernel

section
variable {a b : ℝ}

theorem ev_rem {u : ℝ} (p : P u = 0) : ∀ l, ev u l = (remP l).1 + (remP l).2.1 * u + (remP l).2.2 * u ^ 2
  | [] => by simp [ev_nil, remP]
  | a :: l => by
    have e : remP (a :: l) = (a + (remP l).2.2, (remP l).1 - 2 * (remP l).2.2, (remP l).2.1 - 3 * (remP l).2.2) := rfl
    rw [ev_cons, ev_rem p l, e]; push_cast
    unfold P at p; linear_combination ((remP l).2.2 : ℝ) * p
theorem cert_nonzero (p : P (b ^ 2) = 0) {D s : List ℤ} (k : unitP (mulP D s) = true) : ev (b ^ 2) D ≠ 0 := fun z => by
  have e := ev_rem p (mulP D s)
  simp only [unitP, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at k
  rw [ev_mul, z, zero_mul, k.2.1, k.2.2] at e
  exact k.1 (by simpa using e.symm)

theorem gap_ne (h : Curve a b) (p : P (b ^ 2) = 0) {v w : Fin 18} (vw : v < w) (n : ¬(v ∈ ends3 ∧ w ∈ ends3)) :
    (1 + b ^ 2) ^ 6 * ⟪model a b v, model a b w⟫_ℝ ^ 2 ≠ 4 * (⟪model a b v, model a b v⟫_ℝ * ⟪model a b w, model a b w⟫_ℝ) := fun eq => by
  obtain ⟨e, he, rfl, rfl⟩ := (untied_all v w vw).resolve_left n
  obtain ⟨h1, h2, h3, h4⟩ := untied_ok e he
  refine cert_nonzero p h4 ?_
  have d1 := dot_val h h1; have d2 := dot_val h h2; have d3 := dot_val h h3
  have r := h.rel
  simp only [gapP, ev_mul, ev_add, ev_pow, ev_scale, ev_V, show ev (b ^ 2) [1, 1] = 1 + b ^ 2 by simp [ev]]
  simp only [fa, Bool.false_eq_true, if_false, one_mul] at d2 d3
  rw [← d2, ← d3]
  have t : (1 - b ^ 2 - (b ^ 2) ^ 2) * (fa a e.2.2.1.1 * fa b e.2.2.1.2) ^ 2 = ev (b ^ 2) (if e.2.2.1.1 then Uu else Vv) * ev (b ^ 2) (if e.2.2.1.2 then [0, 1] else [1]) := by
    have o : ev (b ^ 2) [1] = 1 := by simp [ev]
    have t : ev (b ^ 2) [0, 1] = b ^ 2 := by simp [ev]
    cases e.2.2.1.1 <;> cases e.2.2.1.2 <;> simp only [fa, if_true, if_false, Bool.false_eq_true, ev_U, ev_V, o, t]
    · ring
    · ring
    · linear_combination r
    · linear_combination b ^ 2 * r
  rw [← t]
  have d1' := congrArg (· ^ 2) d1
  push_cast
  generalize ⟪model a b e.1, model a b e.2.1⟫_ℝ = D at *
  generalize 1 - b ^ 2 - (b ^ 2) ^ 2 = V at *
  linear_combination V ^ 3 * eq - V * (1 + b ^ 2) ^ 6 * d1'
end

/-- **Only two terminals have the absolute unit dot product `2 / ρ³`.** -/
theorem tied {y : Fin 18 → E} (hy : Placed eleven y) {ρ : ℝ} (hρ : ρ ^ 3 - ρ - 1 = 0) {v w : Fin 18} (vw : v ≠ w) (q : |⟪y v, y w⟫_ℝ| / (‖y v‖ * ‖y w‖) = 2 / ρ ^ 3) : v ∈ ends3 ∧ w ∈ ends3 := by
  wlog l : v < w generalizing v w
  · rw [real_inner_comm, mul_comm] at q; exact (this vw.symm q (lt_of_le_of_ne (not_lt.1 l) vw.symm)).symm
  by_contra no
  obtain ⟨a, b, φ, c, p, h⟩ := to_model18 hy
  refine gap_ne c p l no ?_
  have r : ρ = 1 + b ^ 2 := root_unique hρ (by rw [root_P]; exact p)
  have r0 : 0 < ρ ^ 3 := pow_pos (by linarith [root_gt hρ]) 3
  have n : 0 < ‖y v‖ * ‖y w‖ := mul_pos (norm_pos_iff.2 (hy.rays.1 v)) (norm_pos_iff.2 (hy.rays.1 w))
  obtain ⟨s, s0, e1⟩ := (h v).symm; obtain ⟨t, t0, e2⟩ := (h w).symm
  rw [e1, e2]
  simp only [real_inner_smul_left, real_inner_smul_right, φ.inner_map_map, real_inner_self_eq_norm_sq, norm_smul, φ.norm_map, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [div_eq_div_iff n.ne' r0.ne'] at q
  have e' := congrArg (· ^ 2) q
  simp only [mul_pow, sq_abs] at e'
  rw [r] at e'
  linear_combination s ^ 2 * t ^ 2 * e'

/-! ### Coplanar rays -/

/-- A component of the cross product of two rays of the model, times `1 - u - u²`. -/
def crossP (v w : Fin 18) (i : Fin 3) : List ℤ := addP (term (coord v (i + 1)) (coord w (i + 2))) (scale (-1) (term (coord v (i + 2)) (coord w (i + 1))))
def crossE (j : Fin 3) (i : Fin 3) : Bool × Bool × List ℤ := (((crossK j).2.2 i).1, ((crossK j).2.2 i).2, crossP (crossK j).1 (crossK j).2.1 i)
def detP (j : Fin 3) (c : Fin 18) : List ℤ := addP (term (crossE j 0) (coord c 0)) (addP (term (crossE j 1) (coord c 1)) (term (crossE j 2) (coord c 2)))

theorem cross_ok : ∀ j i, okTerm ((crossK j).2.2 i) (coord (crossK j).1 (i + 1)) (coord (crossK j).2.1 (i + 2)) = true ∧ okTerm ((crossK j).2.2 i) (coord (crossK j).1 (i + 2)) (coord (crossK j).2.1 (i + 1)) = true := by decide +kernel
theorem dets_ok : ∀ e ∈ dets, (∀ i, okTerm e.2.2.1 (crossE e.1 i) (coord e.2.1 i) = true) ∧ unitP (mulP (detP e.1 e.2.1) e.2.2.2) = true := by decide +kernel
theorem dets_all : ∀ v ∈ ends3, ∀ w ∈ ends3, v < w → ∃ j, (crossK j).1 = v ∧ (crossK j).2.1 = w ∧ ∀ c, c ≠ v → c ≠ w → ∃ e ∈ dets, e.1 = j ∧ e.2.1 = c := by decide +kernel

/-- **No ray of the model is orthogonal to the normal of two terminals**, but for the two. -/
theorem model_plane {a b : ℝ} (h : Curve a b) (p : P (b ^ 2) = 0) {v w c : Fin 18} (hv : v ∈ ends3) (hw : w ∈ ends3) (vw : v < w) (cv : c ≠ v) (cw : c ≠ w) {z : E} (z0 : z ≠ 0)
    (zv : ⟪z, model a b v⟫_ℝ = 0) (zw : ⟪z, model a b w⟫_ℝ = 0) (zc : ⟪z, model a b c⟫_ℝ = 0) : False := by
  obtain ⟨j, rfl, rfl, all⟩ := dets_all v hv w hw vw
  obtain ⟨e, he, rfl, rfl⟩ := all c cv cw
  obtain ⟨h1, h2⟩ := dets_ok e he
  refine cert_nonzero p h2 ?_
  have cr : ∀ i, val a b (crossE e.1 i) = (1 - b ^ 2 - (b ^ 2) ^ 2) * (val a b (coord (crossK e.1).1 (i + 1)) * val a b (coord (crossK e.1).2.1 (i + 2)) - val a b (coord (crossK e.1).1 (i + 2)) * val a b (coord (crossK e.1).2.1 (i + 1))) := fun i => by
    obtain ⟨k1, k2⟩ := cross_ok e.1 i
    have t1 := term_val h k1; have t2 := term_val h k2
    have : val a b (crossE e.1 i) = fa a ((crossK e.1).2.2 i).1 * fa b ((crossK e.1).2.2 i).2 * ev (b ^ 2) (crossP (crossK e.1).1 (crossK e.1).2.1 i) := rfl
    rw [this, crossP, ev_add, ev_scale]; push_cast; linear_combination -t1 + t2
  have t0 := term_val h (h1 0); have t1 := term_val h (h1 1); have t2 := term_val h (h1 2)
  have V0 := h.V_pos.ne'
  have n0 := mul_ne_zero (fa_ne h.pos_a e.2.2.1.1) (fa_ne h.pos_b e.2.2.1.2)
  rw [cr] at t0 t1 t2
  rw [detP, ev_add, ev_add]
  refine (mul_eq_zero.1 (?_ : fa a e.2.2.1.1 * fa b e.2.2.1.2 * _ = 0)).resolve_left n0
  rw [inner3] at zv zw zc
  simp only [model, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at zv zw zc
  simp only [Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at t0 t1 t2
  have big : ∀ i, z i * ((val a b (coord (crossK e.1).1 1) * val a b (coord (crossK e.1).2.1 2) - val a b (coord (crossK e.1).1 2) * val a b (coord (crossK e.1).2.1 1)) * val a b (coord e.2.1 0) +
      (val a b (coord (crossK e.1).1 2) * val a b (coord (crossK e.1).2.1 0) - val a b (coord (crossK e.1).1 0) * val a b (coord (crossK e.1).2.1 2)) * val a b (coord e.2.1 1) +
      (val a b (coord (crossK e.1).1 0) * val a b (coord (crossK e.1).2.1 1) - val a b (coord (crossK e.1).1 1) * val a b (coord (crossK e.1).2.1 0)) * val a b (coord e.2.1 2)) = 0 := fun i => by
    generalize val a b (coord (crossK e.1).1 0) = p0 at *; generalize val a b (coord (crossK e.1).1 1) = p1 at *; generalize val a b (coord (crossK e.1).1 2) = p2 at *
    generalize val a b (coord (crossK e.1).2.1 0) = q0 at *; generalize val a b (coord (crossK e.1).2.1 1) = q1 at *; generalize val a b (coord (crossK e.1).2.1 2) = q2 at *
    generalize val a b (coord e.2.1 0) = r0 at *; generalize val a b (coord e.2.1 1) = r1 at *; generalize val a b (coord e.2.1 2) = r2 at *
    fin_cases i
    · show z 0 * _ = 0; linear_combination (q1 * r2 - q2 * r1) * zv + (r1 * p2 - r2 * p1) * zw + (p1 * q2 - p2 * q1) * zc
    · show z 1 * _ = 0; linear_combination (q2 * r0 - q0 * r2) * zv + (r2 * p0 - r0 * p2) * zw + (p2 * q0 - p0 * q2) * zc
    · show z 2 * _ = 0; linear_combination (q0 * r1 - q1 * r0) * zv + (r0 * p1 - r1 * p0) * zw + (p0 * q1 - p1 * q0) * zc
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by by_contra k; push Not at k; exact z0 (by ext i; exact k i)
  have det0 := (mul_eq_zero.1 (big i)).resolve_left hi
  linear_combination -t0 - t1 - t2 + (1 - b ^ 2 - (b ^ 2) ^ 2) ^ 2 * det0

/-- **No third ray is in the plane of two terminals.** -/
theorem no_plane {y : Fin 18 → E} (hy : Placed eleven y) {v w c : Fin 18} (hv : v ∈ ends3) (hw : w ∈ ends3) (vw : v ≠ w) (cv : c ≠ v) (cw : c ≠ w) {z : E} (z0 : z ≠ 0)
    (zv : ⟪z, y v⟫_ℝ = 0) (zw : ⟪z, y w⟫_ℝ = 0) (zc : ⟪z, y c⟫_ℝ = 0) : False := by
  wlog l : v < w generalizing v w
  · exact this hw hv vw.symm cw cv zw zv (lt_of_le_of_ne (not_lt.1 l) vw.symm)
  obtain ⟨a, b, φ, k, p, h⟩ := to_model18 hy
  have e : ∀ i, ⟪z, y i⟫_ℝ = 0 → ⟪φ z, model a b i⟫_ℝ = 0 := fun i k => by
    obtain ⟨s, s0, e⟩ := (h i).symm
    rw [e, real_inner_smul_right, φ.inner_map_map, k, mul_zero]
  exact model_plane k p hv hw l cv cw (fun k => z0 (by simpa using k)) (e v zv) (e w zw) (e c zc)

end TwoColumns
