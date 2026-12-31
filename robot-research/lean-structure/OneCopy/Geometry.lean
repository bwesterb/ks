import OneCopy.Statement

/-! # Lines and coordinates -/

open TriangleRules BowTies BalancedCuts
open scoped InnerProductSpace

namespace OneCopy

theorem rep_rays : IsRays rep := by
  refine ⟨fun p => p.rep_nonzero, fun p q h r e => h ?_⟩
  have hr : r ≠ 0 := by rintro rfl; exact q.rep_nonzero (e.trans (zero_smul _ _))
  rw [← p.mk_rep, ← q.mk_rep]
  exact ((Projectivization.mk_eq_mk_iff' ℝ _ _ p.rep_nonzero q.rep_nonzero).2 ⟨r⁻¹, (congrArg (r⁻¹ • ·) e).trans (by rw [smul_smul, inv_mul_cancel₀ hr, one_smul])⟩)

theorem perp_ne {p q : Ray} (h : Orth rep p q) : p ≠ q := rep_rays.ne_of_orth h

theorem normal_eq {a b w w' : Ray} (ab : a ≠ b) (h1 : Orth rep w a) (h2 : Orth rep w b) (h3 : Orth rep w' a) (h4 : Orth rep w' b) : w = w' := normal_unique rep_rays ab h1 h2 h3 h4

theorem rep_mk {v : E} (hv : v ≠ 0) : ∃ r : ℝ, r ≠ 0 ∧ rep (Projectivization.mk ℝ v hv) = r • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  exact ⟨a, a.ne_zero, ha.symm⟩

/-- Two different lines have a common normal. -/
theorem exists_common {p q : Ray} (h : p ≠ q) : ∃ r : Ray, Orth rep r p ∧ Orth rep r q := by
  obtain ⟨n, n0, h1, h2⟩ := OneCut.exists_perp2 (rep_rays.ne_zero p) (rep_rays.not_parallel p q h)
  obtain ⟨r, -, e⟩ := rep_mk n0
  exact ⟨Projectivization.mk ℝ n n0, by rw [Orth, e, inner_smul_left, h1, mul_zero], by rw [Orth, e, inner_smul_left, h2, mul_zero]⟩

/-! ### Coordinates -/

theorem Num.val_add (x y : Num) : (x.add y).val = x.val + y.val := by simp only [Num.val, Num.add]; push_cast; ring
theorem Num.val_sub (x y : Num) : (x.sub y).val = x.val - y.val := by simp only [Num.val, Num.sub]; push_cast; ring
theorem Num.val_mul (x y : Num) : (x.mul y).val = x.val * y.val := by
  simp only [Num.val, Num.mul]; push_cast
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination (-(x.b : ℝ) * y.b) * this

theorem Num.val_eq_zero {x : Num} : x.val = 0 ↔ x = ⟨0, 0⟩ := by
  constructor
  · intro h
    by_cases hb : x.b = 0
    · have : (x.a : ℝ) = 0 := by simpa [Num.val, hb] using h
      exact Num.ext (by exact_mod_cast this) hb
    · exfalso
      have hb' : (x.b : ℝ) ≠ 0 := by exact_mod_cast hb
      refine irrational_sqrt_two ⟨-(x.a : ℚ) / x.b, ?_⟩
      push_cast
      rw [div_eq_iff hb']
      simp only [Num.val] at h
      linarith
  · rintro rfl; simp [Num.val]

theorem inner_vec (v w : Vec) : ⟪vec v, vec w⟫_ℝ = (dot v w).val := by
  simp only [dot, Num.val_add, Num.val_mul, vec, PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

theorem cross_vec (v w : Vec) : vec (cross v w) = BowTies.cross (vec v) (vec w) := by
  ext i; fin_cases i <;> simp [vec, cross, BowTies.cross, Num.val_sub, Num.val_mul]

/-- The code of a nonzero vector. -/
def Good (v : Vec) : Prop := dot v v ≠ ⟨0, 0⟩
instance : DecidablePred Good := fun _ => inferInstanceAs (Decidable (¬_ = _))

theorem vec_ne {v : Vec} (h : Good v) : vec v ≠ 0 := fun e => h (Num.val_eq_zero.1 (by rw [← inner_vec, e, inner_zero_left]))

variable {U : E ≃ₗᵢ[ℝ] E}

theorem rep_pt {v : Vec} (h : Good v) : ∃ r : ℝ, r ≠ 0 ∧ rep (pt U v) = r • U (vec v) := by
  have : U (vec v) ≠ 0 := fun e => vec_ne h (by simpa using e)
  rw [pt, dite_eq_left this]
  exact rep_mk this

/-- **Right angles by coordinates.** -/
theorem orth_pt {v w : Vec} (hv : Good v) (hw : Good w) : Orth rep (pt U v) (pt U w) ↔ dot v w = ⟨0, 0⟩ := by
  obtain ⟨r, hr, e⟩ := rep_pt (U := U) hv
  obtain ⟨s, hs, e'⟩ := rep_pt (U := U) hw
  rw [Orth, e, e', inner_smul_left, inner_smul_right, U.inner_map_map, inner_vec, ← Num.val_eq_zero]
  simp [hr, hs]

/-- **The common normal by coordinates.** -/
theorem normal_pt {v w : Vec} (hv : Good v) (hw : Good w) (hc : Good (cross v w)) {r : Ray} (h1 : Orth rep r (pt U v)) (h2 : Orth rep r (pt U w)) : r = pt U (cross v w) := by
  have a : Orth rep (pt U (cross v w)) (pt U v) := (orth_pt hc hv).2 (Num.val_eq_zero.1 (by rw [← inner_vec, cross_vec, cross_orth_left]))
  have b : Orth rep (pt U (cross v w)) (pt U w) := (orth_pt hc hw).2 (Num.val_eq_zero.1 (by rw [← inner_vec, cross_vec, cross_orth_right]))
  refine normal_eq (fun e => ?_) h1 h2 a b
  -- equal lines have zero cross product
  obtain ⟨p, hp, e1⟩ := rep_pt (U := U) hv
  obtain ⟨q, hq, e2⟩ := rep_pt (U := U) hw
  have : U (p • vec v) = U (q • vec w) := by rw [map_smul, map_smul, ← e1, ← e2, e]
  have this := U.injective this
  apply vec_ne hc
  have e3 : vec v = (p⁻¹ * q) • vec w := by rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hp, one_smul]
  rw [cross_vec, e3]
  ext i; fin_cases i <;> simp [BowTies.cross] <;> ring

theorem cross_zero_smul {v w : Vec} (hw : Good w) (h : cross v w = (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)) : ∃ r : ℝ, vec v = r • vec w := by
  have hc : BowTies.cross (vec v) (vec w) = 0 := by rw [← cross_vec, h]; ext i; fin_cases i <;> simp [vec, Num.val]
  have e0 : vec v 1 * vec w 2 - vec v 2 * vec w 1 = 0 := by simpa [BowTies.cross] using congrArg (fun z : E => z 0) hc
  have e1 : vec v 2 * vec w 0 - vec v 0 * vec w 2 = 0 := by simpa [BowTies.cross] using congrArg (fun z : E => z 1) hc
  have e2 : vec v 0 * vec w 1 - vec v 1 * vec w 0 = 0 := by simpa [BowTies.cross] using congrArg (fun z : E => z 2) hc
  have : vec w 0 ≠ 0 ∨ vec w 1 ≠ 0 ∨ vec w 2 ≠ 0 := by
    by_contra hn
    push Not at hn
    apply vec_ne hw; ext i; fin_cases i
    exacts [hn.1, hn.2.1, hn.2.2]
  rcases this with k | k | k
  · refine ⟨vec v 0 / vec w 0, ?_⟩
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith
  · refine ⟨vec v 1 / vec w 1, ?_⟩
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith
  · refine ⟨vec v 2 / vec w 2, ?_⟩
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith

/-- **Equal lines by coordinates.** -/
theorem pt_eq {v w : Vec} (hv : Good v) (hw : Good w) : pt U v = pt U w ↔ cross v w = (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) := by
  constructor
  · intro e
    by_contra hc
    have hc : Good (cross v w) := fun h => hc (by
      have h : ⟪vec (cross v w), vec (cross v w)⟫_ℝ = 0 := by rw [inner_vec, h]; simp [Num.val]
      have h := inner_self_eq_zero.1 h
      have z : ∀ i, vec (cross v w) i = 0 := fun i => by rw [h]; rfl
      exact Prod.ext (Num.val_eq_zero.1 (z 0)) (Prod.ext (Num.val_eq_zero.1 (z 1)) (Num.val_eq_zero.1 (z 2))))
    obtain ⟨p, hp, e1⟩ := rep_pt (U := U) hv
    obtain ⟨q, hq, e2⟩ := rep_pt (U := U) hw
    have : U (p • vec v) = U (q • vec w) := by rw [map_smul, map_smul, ← e1, ← e2, e]
    have this := U.injective this
    apply vec_ne hc
    have e3 : vec v = (p⁻¹ * q) • vec w := by rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hp, one_smul]
    rw [cross_vec, e3]
    ext i; fin_cases i <;> simp [BowTies.cross] <;> ring
  · intro h
    obtain ⟨r, e⟩ := cross_zero_smul hw h
    have hr : r ≠ 0 := by rintro rfl; exact vec_ne hv (by rw [e, zero_smul])
    obtain ⟨p, hp, e1⟩ := rep_pt (U := U) hv
    obtain ⟨q, hq, e2⟩ := rep_pt (U := U) hw
    by_contra k
    refine rep_rays.not_parallel _ _ k (q * r⁻¹ * p⁻¹) ?_
    rw [e1, e2, e, map_smul, smul_smul, smul_smul]
    congr 1; field_simp

theorem mem_rays {L : List Vec} {r : Ray} : r ∈ rays U L ↔ ∃ v ∈ L, pt U v = r := by simp [rays]

end OneCopy
