import ParityBlocks.Colour
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Real.Sqrt

/-!
# The eighteen rays (057zzaz, section 4)

READ THIS.  `eighteen`: existence, uniqueness, the right angles, the overlaps `2 / ρ³`, the colourings.  Computation modulo `P` is with certificates `dot * s = c + P h` in whole numbers, so no irreducibility of `P` is
needed.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)

namespace ParityBlocks

/-! ### The number `ρ` -/

theorem root_gt {r : ℝ} (h : r ^ 3 - r - 1 = 0) : 1 < r := by
  by_contra k
  obtain ⟨s, rfl⟩ : ∃ s, r = 1 - s := ⟨1 - r, by ring⟩
  have s0 : 0 ≤ s := by linarith
  have m := mul_nonneg s0 (sq_nonneg (s - 3 / 2))
  rcases lt_or_ge s 4 with l | l
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 l) (sq_nonneg s), sq_nonneg (s - 4)]

theorem root_unique {r s : ℝ} (h : r ^ 3 - r - 1 = 0) (k : s ^ 3 - s - 1 = 0) : r = s := by
  have h1 := root_gt h; have k1 := root_gt k
  have : (r - s) * (r ^ 2 + r * s + s ^ 2 - 1) = 0 := by linear_combination h - k
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by nlinarith))

theorem root_bounds {r : ℝ} (h : r ^ 3 - r - 1 = 0) : 1.32471795720 < r ∧ r < 1.32471795725 := by
  have h1 := root_gt h
  constructor
  · by_contra k; push Not at k
    nlinarith [mul_nonneg (sub_nonneg.2 k) (by nlinarith : (0 : ℝ) ≤ r ^ 2 + r * 1.32471795720 + 1.32471795720 ^ 2 - 1)]
  · by_contra k; push Not at k
    nlinarith [mul_nonneg (sub_nonneg.2 k) (by nlinarith : (0 : ℝ) ≤ r ^ 2 + r * 1.32471795725 + 1.32471795725 ^ 2 - 1)]

theorem root_exists : ∃ r : ℝ, r ^ 3 - r - 1 = 0 := by
  have : (0 : ℝ) ∈ (fun r : ℝ => r ^ 3 - r - 1) '' Set.Icc 1 2 := intermediate_value_Icc (by norm_num) (by fun_prop) ⟨by norm_num, by norm_num⟩
  obtain ⟨r, -, h⟩ := this; exact ⟨r, h⟩

theorem root_P (b : ℝ) : (1 + b ^ 2) ^ 3 - (1 + b ^ 2) - 1 = P (b ^ 2) := by unfold P; ring

/-- The special parameter exists. -/
theorem special : ∃ a b : ℝ, Curve a b ∧ P (b ^ 2) = 0 := by
  obtain ⟨r, h⟩ := root_exists
  obtain ⟨h1, h2⟩ := root_bounds h
  have b2 : √(r - 1) ^ 2 = r - 1 := Real.sq_sqrt (by linarith)
  have v : 0 < 1 - (r - 1) - (r - 1) ^ 2 := by nlinarith
  have q : 0 < ((r - 1) + (r - 1) ^ 2) / (1 - (r - 1) - (r - 1) ^ 2) := div_pos (by nlinarith) v
  refine ⟨√(((r - 1) + (r - 1) ^ 2) / (1 - (r - 1) - (r - 1) ^ 2)), √(r - 1), ⟨Real.sqrt_pos.2 q, Real.sqrt_pos.2 (by linarith), by rw [b2]; linarith, by rw [b2, Real.sq_sqrt q.le]⟩, ?_⟩
  rw [← root_P, b2]; linear_combination h

/-- It is unique. -/
theorem special_unique {a b a' b' : ℝ} (c : Curve a b) (c' : Curve a' b') (p : P (b ^ 2) = 0) (p' : P (b' ^ 2) = 0) : a = a' ∧ b = b' := by
  rw [← root_P] at p p'
  have e : b ^ 2 = b' ^ 2 := by have := root_unique p p'; linarith
  refine ⟨?_, (pow_left_inj₀ c.pos_b.le c'.pos_b.le two_ne_zero).1 e⟩
  have : a ^ 2 = a' ^ 2 := by rw [c.eq, c'.eq, e]
  exact (pow_left_inj₀ c.pos_a.le c'.pos_a.le two_ne_zero).1 this

/-! ### The model -/

set_option maxRecDepth 100000

theorem certs17_ok : ∀ i : Fin 17, okDot (certs17 i).1 i.castSucc 17 = true ∧
    sameP (mulP (dotP i.castSucc 17) (certs17 i).2.1) (addP [(certs17 i).2.2.2] (mulP [-1, 2, 3, 1] (certs17 i).2.2.1)) = true ∧
    ((certs17 i).2.2.2 = 0 → (certs17 i).2.1 = [1]) ∧ (near eleven i.castSucc 17 = true ↔ (certs17 i).2.2.2 = 0) := by decide +kernel
theorem near_old : ∀ v w : Fin 17, near eleven v.castSucc w.castSucc = true ↔ near ten v w = true ∨ (v = 0 ∧ w = 3 ∨ v = 3 ∧ w = 0) := by decide +kernel
theorem near_symm : ∀ v w : Fin 18, near eleven v w = near eleven w v := by decide +kernel

section
variable {a b : ℝ}

theorem model17_iff (h : Curve a b) (p : P (b ^ 2) = 0) (i : Fin 17) : ⟪model a b i.castSucc, model a b 17⟫_ℝ = 0 ↔ near eleven i.castSucc 17 = true := by
  obtain ⟨h1, h2, h3, h4⟩ := certs17_ok i
  have e := ev_same (c := b ^ 2) h2
  rw [ev_mul, ev_add, ev_mul, ev_P, p, zero_mul, add_zero, show ev (b ^ 2) [(certs17 i).2.2.2] = ((certs17 i).2.2.2 : ℝ) by simp [ev]] at e
  rw [dot_zero_iff h h1, h4]
  constructor
  · intro z; rw [z, zero_mul] at e; exact_mod_cast e.symm
  · intro z; rw [h3 z, z] at e; simpa [ev] using e

theorem model18_iff (h : Curve a b) (p : P (b ^ 2) = 0) (v w : Fin 18) (vw : v ≠ w) : ⟪model a b v, model a b w⟫_ℝ = 0 ↔ near eleven v w = true := by
  rcases Fin.eq_castSucc_or_eq_last v with ⟨i, rfl⟩ | rfl <;> rcases Fin.eq_castSucc_or_eq_last w with ⟨j, rfl⟩ | rfl
  · rw [model_iff h i j fun k => vw (by rw [k]), near_old]; simp [p]
  · exact model17_iff h p i
  · rw [real_inner_comm, near_symm]; exact model17_iff h p j
  · exact absurd rfl vw

theorem model18_placed (h : Curve a b) (p : P (b ^ 2) = 0) : Placed eleven (model a b) :=
  ⟨rays_of (model18_iff h p) (by decide +kernel) (by decide +kernel), fun v w n => (model18_iff h p v w (near_ne n)).2 n⟩

theorem overlap_ok : ∀ e ∈ overlap, okDot e.2.2.1 e.1 e.2.1 = true ∧ okDot (false, false) e.1 e.1 = true ∧ okDot (false, false) e.2.1 e.2.1 = true ∧
    sameP (mulP (mulP (powP [1, 1] 6) (mulP (if e.2.2.1.1 then Uu else Vv) (if e.2.2.1.2 then [0, 1] else [1]))) (powP (dotP e.1 e.2.1) 2))
      (addP (mulP [4] (mulP Vv (mulP (dotP e.1 e.1) (dotP e.2.1 e.2.1)))) (mulP [-1, 2, 3, 1] e.2.2.2)) = true := by decide +kernel
theorem overlap_all : ∀ v ∈ ends3, ∀ w ∈ ends3, v < w → ∃ e ∈ overlap, e.1 = v ∧ e.2.1 = w := by decide +kernel

/-- **`(1 + u)⁶ (v·w)² = 4 (v·v) (w·w)`** for two terminals. -/
theorem overlap_eq (h : Curve a b) (p : P (b ^ 2) = 0) {v w : Fin 18} (hv : v ∈ ends3) (hw : w ∈ ends3) (vw : v < w) :
    (1 + b ^ 2) ^ 6 * ⟪model a b v, model a b w⟫_ℝ ^ 2 = 4 * (⟪model a b v, model a b v⟫_ℝ * ⟪model a b w, model a b w⟫_ℝ) := by
  obtain ⟨e, he, rfl, rfl⟩ := overlap_all v hv w hw vw
  obtain ⟨h1, h2, h3, h4⟩ := overlap_ok e he
  have d1 := dot_val h h1; have d2 := dot_val h h2; have d3 := dot_val h h3
  have q := ev_same (c := b ^ 2) h4
  have r := h.rel
  have V0 := h.V_pos.ne'
  simp only [ev_mul, ev_add, ev_pow, ev_P, p, zero_mul, add_zero, ev_V, show ev (b ^ 2) [1, 1] = 1 + b ^ 2 by simp [ev], show ev (b ^ 2) [4] = 4 by simp [ev]] at q
  simp only [fa, Bool.false_eq_true, if_false, one_mul] at d2 d3
  rw [← d2, ← d3] at q
  have t : (1 - b ^ 2 - (b ^ 2) ^ 2) * (fa a e.2.2.1.1 * fa b e.2.2.1.2) ^ 2 = ev (b ^ 2) (if e.2.2.1.1 then Uu else Vv) * ev (b ^ 2) (if e.2.2.1.2 then [0, 1] else [1]) := by
    have o : ev (b ^ 2) [1] = 1 := by simp [ev]
    have t : ev (b ^ 2) [0, 1] = b ^ 2 := by simp [ev]
    cases e.2.2.1.1 <;> cases e.2.2.1.2 <;> simp only [fa, if_true, if_false, Bool.false_eq_true, ev_U, ev_V, o, t]
    · ring
    · ring
    · linear_combination r
    · linear_combination b ^ 2 * r
  rw [← t] at q
  have d1' := congrArg (· ^ 2) d1
  generalize ⟪model a b e.1, model a b e.2.1⟫_ℝ = D at *
  generalize 1 - b ^ 2 - (b ^ 2) ^ 2 = V at *
  refine mul_left_cancel₀ (pow_ne_zero 3 V0) ?_
  linear_combination q + V * (1 + b ^ 2) ^ 6 * d1'

end

/-! ### Every placement -/

theorem Placed.old {y : Fin 18 → E} (hy : Placed eleven y) : Placed ten fun v => y v.castSucc :=
  ⟨⟨fun v => hy.rays.1 _, fun v w vw => hy.rays.2 _ _ fun k => vw (Fin.castSucc_injective _ k)⟩, fun v w n => hy.orth _ _ ((near_old v w).2 (Or.inl n))⟩

theorem to_model18 {y : Fin 18 → E} (hy : Placed eleven y) : ∃ (a b : ℝ) (φ : E ≃ₗᵢ[ℝ] E), Curve a b ∧ P (b ^ 2) = 0 ∧ ∀ v, Par (φ (y v)) (model a b v) := by
  obtain ⟨a, b, φ, c, p⟩ := to_model hy.old
  have z : P (b ^ 2) = 0 := by
    have : ⟪model a b (0 : Fin 17).castSucc, model a b (3 : Fin 17).castSucc⟫_ℝ = 0 := by
      rw [← (p 0).zero (p 3), φ.inner_map_map]; exact hy.orth _ _ (by decide +kernel)
    have k := (model_iff c 0 3 (by decide)).1 this
    have : near ten 0 3 = false := by decide +kernel
    rw [this] at k; simpa using k
  refine ⟨a, b, φ, c, z, fun v => ?_⟩
  rcases Fin.eq_castSucc_or_eq_last v with ⟨i, rfl⟩ | rfl
  · exact p i
  · have m := model18_placed c z; have g := hy.map φ
    exact par_step g.rays m.rays (q := 0) (r := 3) (p 0) (p 3) (by decide) (g.orth _ _ (by decide +kernel)) (g.orth _ _ (by decide +kernel)) (m.orth _ _ (by decide +kernel)) (m.orth _ _ (by decide +kernel))

theorem congruent18 (x y : Fin 18 → E) (hx : Placed eleven x) (hy : Placed eleven y) : Congruent x y := by
  obtain ⟨a, b, φ, c, p, h⟩ := to_model18 hx; obtain ⟨a', b', ψ, c', p', h'⟩ := to_model18 hy
  obtain ⟨rfl, rfl⟩ := special_unique c c' p p'
  refine ⟨φ.trans ψ.symm, fun v => ?_⟩
  obtain ⟨r, r0, e⟩ := (h v).trans (h' v).symm
  exact ⟨r, r0, by rw [LinearIsometryEquiv.trans_apply, e, map_smul, ψ.symm_apply_apply]⟩

theorem placed18_iff {y : Fin 18 → E} (hy : Placed eleven y) (v w : Fin 18) (vw : v ≠ w) : ⟪y v, y w⟫_ℝ = 0 ↔ near eleven v w = true := by
  obtain ⟨a, b, φ, c, p, h⟩ := to_model18 hy
  rw [← model18_iff c p v w vw, ← (h v).zero (h w), φ.inner_map_map]

theorem adj18 {y : Fin 18 → E} (hy : Placed eleven y) (v w : Fin 18) : (orthGraph y).Adj v w ↔ near eleven v w = true :=
  ⟨fun k => (placed18_iff hy v w k.1).1 k.2, fun k => ⟨near_ne k, hy.orth v w k⟩⟩

theorem overlap18 {y : Fin 18 → E} (hy : Placed eleven y) {ρ : ℝ} (hρ : ρ ^ 3 - ρ - 1 = 0) {v w : Fin 18} (hv : v ∈ ends3) (hw : w ∈ ends3) (vw : v ≠ w) : |⟪y v, y w⟫_ℝ| / (‖y v‖ * ‖y w‖) = 2 / ρ ^ 3 := by
  wlog l : v < w generalizing v w
  · rw [real_inner_comm, mul_comm]; exact this hw hv vw.symm (lt_of_le_of_ne (not_lt.1 l) vw.symm)
  obtain ⟨a, b, φ, c, p, h⟩ := to_model18 hy
  have e := overlap_eq c p hv hw l
  have r : ρ = 1 + b ^ 2 := root_unique hρ (by rw [root_P]; exact p)
  have r0 : 0 < ρ ^ 3 := pow_pos (by linarith [root_gt hρ]) 3
  have n : 0 < ‖y v‖ * ‖y w‖ := mul_pos (norm_pos_iff.2 (hy.rays.1 v)) (norm_pos_iff.2 (hy.rays.1 w))
  obtain ⟨s, s0, e1⟩ := (h v).symm; obtain ⟨t, t0, e2⟩ := (h w).symm
  rw [e1, e2] at e
  simp only [real_inner_smul_left, real_inner_smul_right, φ.inner_map_map, real_inner_self_eq_norm_sq, norm_smul, φ.norm_map, mul_pow, Real.norm_eq_abs, sq_abs] at e
  have e' : (ρ ^ 3 * |⟪y v, y w⟫_ℝ|) ^ 2 = (2 * (‖y v‖ * ‖y w‖)) ^ 2 := by
    rw [mul_pow, sq_abs, r]
    refine mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero s0 t0)) ?_
    linear_combination e
  have := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 e'
  rw [div_eq_div_iff n.ne' r0.ne']; linarith

theorem table11 : Table eleven (near eleven) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok11 : ∀ s ∈ branch (near eleven) eleven [], (∀ t ∈ eleven, (s.toFinset ∩ t.toFinset).card = 1) ∧ ∀ v ∈ s, ∀ w ∈ s, near eleven v w = false := by decide +kernel
theorem num11 : (found eleven (near eleven)).card = 12 ∧ ∀ A ∈ ([1, 2, 17] : List (Fin 18)).sublists, Odd A.toFinset.card → ((found eleven (near eleven)).filter fun S => S ∩ ends3 = A.toFinset).card = 3 := by decide +kernel
theorem boundary_eleven : boundary (fam eleven) = ends3 := by
  ext v; rw [mem_boundary]; revert v; decide +kernel
theorem card_eleven : (fam eleven).card = 11 := by decide +kernel
theorem clique18 {y : Fin 18 → E} (hy : Placed eleven y) (t : Finset (Fin 18)) : (orthGraph y).IsNClique 3 t ↔ t ∈ fam eleven := clique_iff table11 (adj18 hy) t

/-- **057zzaz, section 4.** -/
theorem eighteen : Eighteen := by
  obtain ⟨a, b, c, p⟩ := special
  obtain ⟨r, hr⟩ := root_exists
  refine ⟨⟨_, model18_placed c p⟩, congruent18, ⟨r, hr, fun s hs => root_unique hs hr⟩, fun ρ h => ?_, fun x hx => ⟨placed18_iff hx, fun ρ h v hv w hw vw => overlap18 hx h hv hw vw, ?_, ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := root_bounds h
    have e : ρ ^ 3 = ρ + 1 := by linarith
    refine ⟨root_gt h, ?_, ?_⟩ <;> rw [e]
    · rw [lt_div_iff₀ (by linarith)]; norm_num at h1 h2 ⊢; linarith
    · rw [div_lt_iff₀ (by linarith)]; norm_num at h1 h2 ⊢; linarith
  · rw [colourings_eq table11 (adj18 hx) ok11, Set.ncard_coe_finset]; exact num11.1
  · intro S hS
    have := parity (T := fam eleven) fun t ht => hS.1 t ((clique18 hx t).2 ht)
    rw [boundary_eleven, card_eleven] at this
    exact Nat.not_even_iff_odd.1 fun k => absurd (this.1 k) (by decide)
  · intro A hA odd
    rw [count_part (colourings_eq table11 (adj18 hx) ok11)]
    exact subsets (t := [1, 2, 17]) (p := fun A => Odd A.card → ((found eleven (near eleven)).filter fun S => S ∩ ends3 = A).card = 3) num11.2 (by simpa [ends3] using hA) odd

end ParityBlocks
