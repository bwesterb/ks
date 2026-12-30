import CriticalFields.Six
import CosineField.General

/-! # The motion of the 36 rays (049c, section 4) -/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField

namespace CriticalFields

/-! ### The graph of the 36 rays: every ray is needed -/

/-- For every ray a colouring of the others, as bit sets. -/
def certs36 : List ℕ :=
  [11393344132, 2769564817, 9279644353, 9279644354, 2769564803, 55906010261, 9279644293, 675035203,
   4976674890, 11359495301, 11359494789, 55906010261, 2755790001, 11358307477, 691287171, 11393311365,
   683423811, 11358184597, 11393311365, 950351939, 682440771, 2769564803, 11358307477, 9279644234,
   55906010261, 11360019077, 691287171, 4911662136, 682440771, 21554660408, 21554660408, 4911662136,
   2772567189, 2772567189, 4911662136, 21554660408]

theorem certs36_ok : ∀ q : Fin 36, certOK (fun v => Fields.nbrs.getD v 0) q (certs36.getD q 0) = true := by
  decide +kernel

theorem start36_joined (v w : Fin 36) : (orthGraph start36).Adj v w ↔ Fields.joined v w = true := by
  rw [orthGraph_adj, start36, start36, Fields.inner_intRay, Fin.sum_univ_three, Fields.int_orth]
  exact_mod_cast Iff.rfl

/-- **Every one of the 36 rays is needed.** -/
theorem start36_critical : Critical (orthGraph start36) := by
  refine critical_of (fun c hc ht => ?_) fun q => ⟨_, cert_sound (fun v w h => (start36_joined v w).1 h)
    (certs36_ok q)⟩
  obtain ⟨u, v, w, e1, e2, e3, a, b, d, hu, hv, hw⟩ := Fields.moving36_isKS.uncolourable c
    fun v hv w hw e h => hc v hv w hw ⟨e, h⟩
  rcases ht u v w ⟨e1, a⟩ ⟨e2, b⟩ ⟨e3, d⟩ trivial trivial trivial with m | m | m
  · exact hu m
  · exact hv m
  · exact hw m

theorem start36_isCriticalKS : IsCriticalKS start36 := ⟨Fields.moving36_isKS, start36_critical⟩

/-- 79 right angles. -/
theorem start36_edges : ((Finset.univ : Finset (Fin 36 × Fin 36)).filter
    fun p => p.1 < p.2 ∧ Fields.joined p.1 p.2 = true).card = 79 := by decide +kernel

/-! ### Equation (1) -/

/-- **(1)**: `z·w` is the polynomial `eqOne`. -/
theorem dot_zw (t s : ℝ) : rayZ t ⬝ᵥ rayW s = eqOne t s := by
  simp [rayZ, rayW, rayB, rayD, X, eqOne, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

theorem lead_pos (t : ℝ) : 0 < 15 * t ^ 2 - 4 * t + 2 := by nlinarith [sq_nonneg (15 * t - 2)]

theorem sOf_start : sOf (4/5) = -8/5 := by
  have : √(disc (4/5)) = 84/25 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by unfold disc; norm_num) (by norm_num)]; unfold disc; norm_num
  unfold sOf; rw [this]; norm_num

/-- The derivative of (1) in `s` at the start is `84/25`. -/
theorem eqOne_deriv : HasDerivAt (fun s => eqOne (4/5) s) (84/25) (-8/5) := by
  have : (fun s => eqOne (4/5) s) = fun s => (42/5) * s ^ 2 + (756/25) * s + 672/25 := by
    ext s; unfold eqOne; ring
  rw [this]
  have h := (((hasDerivAt_pow 2 (-8/5 : ℝ)).const_mul (42/5 : ℝ)).add
    ((hasDerivAt_id (-8/5 : ℝ)).const_mul (756/25 : ℝ))).add_const (672/25 : ℝ)
  exact h.congr_deriv (by simp; norm_num)

theorem sOf_cont : Continuous sOf := by
  unfold sOf disc
  exact Continuous.div (by fun_prop) (by fun_prop) fun t => by have := lead_pos t; positivity

theorem eqOne_sOf {t : ℝ} (h : 0 ≤ disc t) : eqOne t (sOf t) = 0 := by
  have hA := (lead_pos t).ne'
  have hy := Real.mul_self_sqrt h
  have e : √(disc t) = 2 * (15 * t ^ 2 - 4 * t + 2) * sOf t + (21 * t ^ 2 + 16 * t + 4) := by
    unfold sOf; rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hA)]; ring
  rw [e] at hy
  apply (mul_eq_zero.1 (_ : (15 * t ^ 2 - 4 * t + 2) * eqOne t (sOf t) = 0)).resolve_left hA
  unfold eqOne; unfold disc at hy
  linear_combination (1 / 4 : ℝ) * hy

/-! ### The rays -/

/-- One of the six rays that turn. -/
def Mv (v : Fin 36) : Prop := v = 27 ∨ v = 31 ∨ v = 34 ∨ v = 30 ∨ v = 35 ∨ v = 29

theorem rays_still {t s : ℝ} {v : Fin 36} (hv : ¬Mv v) :
    rays36 t s v = fun i => (Fields.moving36 v i : ℝ) := by
  simp only [Mv, not_or] at hv
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  simp [rays36, h1, h2, h3, h4, h5, h6]

/-- The right angles with a ray that turns: eleven, here in both orders. -/
theorem moving_pairs : ∀ v w, Fields.joined v w = true →
    (v = 27 ∨ v = 31 ∨ v = 34 ∨ v = 30 ∨ v = 35 ∨ v = 29) →
    (v, w) ∈ [((27 : Fin 36), (26 : Fin 36)), (27, 31), (27, 34), (31, 27), (31, 32), (31, 34), (34, 27),
      (34, 29), (34, 31), (30, 26), (30, 29), (30, 35), (35, 5), (35, 29), (35, 30), (29, 30), (29, 34),
      (29, 35)] := by decide +kernel

theorem rays_orth {t s : ℝ} (h : eqOne t s = 0) : ∀ v w : Fin 36, Fields.joined v w = true →
    rays36 t s v 0 * rays36 t s w 0 + rays36 t s v 1 * rays36 t s w 1
      + rays36 t s v 2 * rays36 t s w 2 = 0 := by
  have main : ∀ v w, Fields.joined v w = true → Mv v → rays36 t s v 0 * rays36 t s w 0
      + rays36 t s v 1 * rays36 t s w 1 + rays36 t s v 2 * rays36 t s w 2 = 0 := by
    intro v w hj hv
    have hl := moving_pairs v w hj hv
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hl
    unfold eqOne at h
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [rays36, Fields.moving36, X, rayZ, rayW, rayB, rayD, cross_apply] <;>
      first | ring1 | linear_combination h
  intro v w hj
  by_cases hv : Mv v
  · exact main v w hj hv
  by_cases hw : Mv w
  · have hj' : Fields.joined w v = true := by
      have : ∀ v w, Fields.joined v w = Fields.joined w v := by decide +kernel
      rw [this]; exact hj
    rw [← main w v hj' hw]; ring
  · rw [rays_still hv, rays_still hw]; beta_reduce
    exact_mod_cast ((Fields.int_orth v w).1 hj).2

/-- Factor between `rays36 (4/5) (-8/5)` and the whole-number rays. -/
def scale36 (v : Fin 36) : ℚ :=
  if v = 27 then 1/5 else if v = 31 then -1/5 else if v = 34 then 21/25
  else if v = 30 then -1/5 else if v = 35 then -1/5 else if v = 29 then 14/25 else 1

theorem rays_start (v : Fin 36) (i : Fin 3) :
    rays36 (4/5) (sOf (4/5)) v i = (scale36 v : ℝ) * (Fields.moving36 v i : ℝ) := by
  rw [sOf_start]
  by_cases h : Mv v
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [rays36, scale36, Fields.moving36, X, rayZ, rayW, rayB, rayD, cross_apply] <;> norm_num
  · rw [rays_still h]
    simp only [Mv, not_or] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp [scale36, h1, h2, h3, h4, h5, h6]

theorem rays_cont (v : Fin 36) (i : Fin 3) : Continuous fun t => rays36 t (sOf t) v i := by
  have ht := sOf_cont
  unfold rays36 rayZ rayW rayB rayD X
  split_ifs <;> fin_cases i <;> simp [cross_apply] <;> fun_prop

end CriticalFields
