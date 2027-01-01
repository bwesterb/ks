import RepeatedNine.Field

/-!
# 056bp41, section 4: the proper closures

READ THIS.  `turn`: a pair of orthogonal rays with no other right angles than those with a third ray `p` can be turned in the plane orthogonal to `p`; all but finitely many positions have the same right angles, and the
angle with any other ray takes each value finitely often.  `third_triangle`: a triangle `i, j, k` with one known neighbour for each ray: up to scale the only positions are those of the text, with a quadratic equation.
Nothing is assumed.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks NineContacts ExtremeEights Finset

namespace RepeatedNine

/-- A polynomial of degree at most two that is not zero has finitely many roots. -/
theorem quad_finite {A B D : ℝ} (h : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) : {t : ℝ | A * t ^ 2 + B * t + D = 0}.Finite := by
  have p0 : (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C D : Polynomial ℝ) ≠ 0 := fun k => by
    have a2 := congrArg (fun p => Polynomial.coeff p 2) k; have a1 := congrArg (fun p => Polynomial.coeff p 1) k; have a0 := congrArg (fun p => Polynomial.coeff p 0) k
    simp [Polynomial.coeff_X, Polynomial.coeff_C] at a2 a1 a0
    tauto
  refine (Polynomial.finite_setOf_isRoot p0).subset fun t ht => ?_
  simpa [Polynomial.IsRoot] using ht

/-! ### Free pairs -/

section
variable {W : Type} {y : W → E} {a b p : W}

/-- The pair `a, b` turned: `a + t b` and the vector orthogonal to it. -/
noncomputable def turned (y : W → E) (a b : W) (t : ℝ) (i : W) : E := if i = a then y a + t • y b else if i = b then y b - (t * ⟪y b, y b⟫_ℝ / ⟪y a, y a⟫_ℝ) • y a else y i

theorem turned_a (t : ℝ) : turned y a b t a = y a + t • y b := by unfold turned; rw [ite_eq_left rfl]
theorem turned_b (ab : a ≠ b) (t : ℝ) : turned y a b t b = y b - (t * ⟪y b, y b⟫_ℝ / ⟪y a, y a⟫_ℝ) • y a := by unfold turned; rw [ite_eq_right ab.symm, ite_eq_left rfl]
theorem turned_other {i : W} (ia : i ≠ a) (ib : i ≠ b) (t : ℝ) : turned y a b t i = y i := by unfold turned; rw [ite_eq_right ia, ite_eq_right ib]
theorem turned_zero : turned y a b 0 = y := by
  funext i; unfold turned; split_ifs with h h' <;> simp [*]

/-- **Free pairs**: `a ⟂ b`, both orthogonal to `p` and to no other ray. -/
theorem turn [Finite W] (hy : RealRays y) (ab : a ≠ b) (z : ⟪y a, y b⟫_ℝ = 0) (na : ∀ i, i ≠ a → i ≠ b → (⟪y i, y a⟫_ℝ = 0 ↔ i = p)) (nb : ∀ i, i ≠ a → i ≠ b → (⟪y i, y b⟫_ℝ = 0 ↔ i = p)) (pa : p ≠ a) (pb : p ≠ b) :
    {t | ¬(RealRays (turned y a b t) ∧ ∀ i j, ⟪turned y a b t i, turned y a b t j⟫_ℝ = 0 ↔ ⟪y i, y j⟫_ℝ = 0)}.Finite ∧
      ∀ w, w ≠ a → w ≠ b → w ≠ p → ∀ c : ℝ, {t | ⟪turned y a b t w, turned y a b t a⟫_ℝ ^ 2 = c * (⟪turned y a b t w, turned y a b t w⟫_ℝ * ⟪turned y a b t a, turned y a b t a⟫_ℝ)}.Finite := by
  have a0 : 0 < ⟪y a, y a⟫_ℝ := real_inner_self_pos.2 (hy.1 a)
  have b0 : 0 < ⟪y b, y b⟫_ℝ := real_inner_self_pos.2 (hy.1 b)
  have z' : ⟪y b, y a⟫_ℝ = 0 := by rw [real_inner_comm]; exact z
  have pa0 := (na p pa pb).2 rfl; have pb0 := (nb p pa pb).2 rfl
  have iA : ∀ i, i ≠ a → i ≠ b → ∀ t, ⟪y i, turned y a b t a⟫_ℝ = ⟪y i, y a⟫_ℝ + t * ⟪y i, y b⟫_ℝ := fun i _ _ t => by rw [turned_a, inner_add_right, real_inner_smul_right]
  have iB : ∀ i, i ≠ a → i ≠ b → ∀ t, ⟪y i, turned y a b t b⟫_ℝ = ⟪y i, y b⟫_ℝ - t * ⟪y b, y b⟫_ℝ / ⟪y a, y a⟫_ℝ * ⟪y i, y a⟫_ℝ := fun i _ _ t => by rw [turned_b ab, inner_sub_right, real_inner_smul_right]
  have AA : ∀ t, ⟪turned y a b t a, turned y a b t a⟫_ℝ = ⟪y a, y a⟫_ℝ + t ^ 2 * ⟪y b, y b⟫_ℝ := fun t => by
    rw [turned_a, inner_add_left, inner_add_right, inner_add_right]; simp only [real_inner_smul_left, real_inner_smul_right, z, z']; ring
  have AB : ∀ t, ⟪turned y a b t a, turned y a b t b⟫_ℝ = 0 := fun t => by
    rw [turned_a, turned_b ab, inner_add_left, inner_sub_right, inner_sub_right]; simp only [real_inner_smul_left, real_inner_smul_right, z, z']; field_simp; ring
  constructor
  · -- the bad values of `t`
    have fin : (⋃ i ∈ {i | i ≠ a ∧ i ≠ b ∧ i ≠ p}, {t : ℝ | ⟪y i, turned y a b t a⟫_ℝ = 0} ∪ {t | ⟪y i, turned y a b t b⟫_ℝ = 0}).Finite := by
      refine Set.Finite.biUnion (Set.toFinite _) fun i hi => ?_
      obtain ⟨ia, ib, ip⟩ := hi
      refine ((quad_finite (A := 0) (B := ⟪y i, y b⟫_ℝ) (D := ⟪y i, y a⟫_ℝ) (Or.inr (Or.inr fun k => ip ((na i ia ib).1 k)))).subset fun t ht => ?_).union
        ((quad_finite (A := 0) (B := -(⟪y b, y b⟫_ℝ / ⟪y a, y a⟫_ℝ * ⟪y i, y a⟫_ℝ)) (D := ⟪y i, y b⟫_ℝ) (Or.inr (Or.inr fun k => ip ((nb i ia ib).1 k)))).subset fun t ht => ?_)
      · have ht : ⟪y i, turned y a b t a⟫_ℝ = 0 := ht
        rw [iA i ia ib] at ht; change _ = _; linear_combination ht
      · have ht : ⟪y i, turned y a b t b⟫_ℝ = 0 := ht
        rw [iB i ia ib] at ht; change _ = _; linear_combination ht
    refine fin.subset fun t ht => ?_
    by_contra good
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_union, not_exists, not_or] at good
    refine ht ⟨?_, ?_⟩
    · have na0 : turned y a b t a ≠ 0 := fun k => by
        have := AA t; rw [k, inner_zero_left] at this; have := mul_nonneg (sq_nonneg t) b0.le; linarith
      have nb0 : turned y a b t b ≠ 0 := fun k => by
        have h : ⟪y b, turned y a b t b⟫_ℝ = 0 := by rw [k, inner_zero_right]
        rw [turned_b ab, inner_sub_right, real_inner_smul_right, z'] at h; linarith
      have n0 : ∀ i, turned y a b t i ≠ 0 := fun i => by
        by_cases ia : i = a
        · rw [ia]; exact na0
        · by_cases ib : i = b
          · rw [ib]; exact nb0
          · rw [turned_other ia ib]; exact hy.1 i
      -- no other ray is on the line of a turned one
      have la : ∀ i, i ≠ a → i ≠ b → ∀ r : ℝ, y i ≠ r • turned y a b t a := fun i ia ib r k => by
        by_cases ip : i = p
        · subst ip
          have h := iA i ia ib t; rw [pa0, pb0] at h
          rw [k, real_inner_smul_left] at h
          rcases mul_eq_zero.1 (h.trans (by ring)) with q | q
          · exact hy.1 i (by rw [k, q, zero_smul])
          · exact na0 (inner_self_eq_zero.1 q)
        · exact (good i ⟨ia, ib, ip⟩).2 (by rw [k, real_inner_smul_left, AB, mul_zero])
      have lb : ∀ i, i ≠ a → i ≠ b → ∀ r : ℝ, y i ≠ r • turned y a b t b := fun i ia ib r k => by
        by_cases ip : i = p
        · subst ip
          have h := iB i ia ib t; rw [pa0, pb0] at h
          rw [k, real_inner_smul_left] at h
          rcases mul_eq_zero.1 (h.trans (by ring)) with q | q
          · exact hy.1 i (by rw [k, q, zero_smul])
          · exact nb0 (inner_self_eq_zero.1 q)
        · exact (good i ⟨ia, ib, ip⟩).1 (by rw [k, real_inner_smul_left, real_inner_comm, AB, mul_zero])
      have flip : ∀ {u v : E} {r : ℝ}, u ≠ 0 → u = r • v → v = r⁻¹ • u := fun {u v r} u0 k => by
        have r0 : r ≠ 0 := fun q => u0 (by rw [k, q, zero_smul])
        rw [k, inv_smul_smul₀ r0]
      have lab : ∀ r : ℝ, turned y a b t b ≠ r • turned y a b t a := fun r k => by
        have h := AB t; rw [k, real_inner_smul_right] at h
        rcases mul_eq_zero.1 h with q | q
        · exact nb0 (by rw [k, q, zero_smul])
        · exact na0 (inner_self_eq_zero.1 q)
      refine ⟨n0, fun i j ij r k => ?_⟩
      by_cases ia : i = a
      · subst ia
        by_cases jb : j = b
        · subst jb; exact lab r k
        · rw [turned_other ij.symm jb] at k; exact la j ij.symm jb r k
      · by_cases ib : i = b
        · subst ib
          by_cases ja : j = a
          · subst ja; exact lab _ (flip (n0 _) k)
          · rw [turned_other ja ij.symm] at k; exact lb j ja ij.symm r k
        · by_cases ja : j = a
          · subst ja; rw [turned_other ia ib] at k; exact la i ia ib _ (flip na0 k)
          · by_cases jb : j = b
            · subst jb; rw [turned_other ia ib] at k; exact lb i ia ib _ (flip nb0 k)
            · rw [turned_other ia ib, turned_other ja jb] at k; exact hy.2 i j ij r k
    · have ga : ∀ i, i ≠ a → i ≠ b → (⟪y i, turned y a b t a⟫_ℝ = 0 ↔ ⟪y i, y a⟫_ℝ = 0) := fun i ia ib => by
        rw [na i ia ib]
        exact ⟨fun k => by by_contra ip; exact (good i ⟨ia, ib, ip⟩).1 k, fun k => by rw [iA i ia ib, k, pa0, pb0]; ring⟩
      have gb : ∀ i, i ≠ a → i ≠ b → (⟪y i, turned y a b t b⟫_ℝ = 0 ↔ ⟪y i, y b⟫_ℝ = 0) := fun i ia ib => by
        rw [nb i ia ib]
        exact ⟨fun k => by by_contra ip; exact (good i ⟨ia, ib, ip⟩).2 k, fun k => by rw [iB i ia ib, k, pa0, pb0]; ring⟩
      have sa : ⟪turned y a b t a, turned y a b t a⟫_ℝ ≠ 0 := by rw [AA]; have := mul_nonneg (sq_nonneg t) b0.le; linarith
      have sb : ⟪turned y a b t b, turned y a b t b⟫_ℝ ≠ 0 := fun k => by
        have k := inner_self_eq_zero.1 k
        have h : ⟪y b, turned y a b t b⟫_ℝ = 0 := by rw [k, inner_zero_right]
        rw [turned_b ab, inner_sub_right, real_inner_smul_right, z'] at h; linarith
      intro i j
      by_cases ia : i = a
      · subst ia
        by_cases ja : j = i
        · subst ja; exact iff_of_false sa a0.ne'
        · by_cases jb : j = b
          · subst jb; exact iff_of_true (AB t) z
          · rw [turned_other ja jb, real_inner_comm, ga j ja jb, real_inner_comm]
      · by_cases ib : i = b
        · subst ib
          by_cases ja : j = a
          · subst ja; exact iff_of_true (by rw [real_inner_comm]; exact AB t) z'
          · by_cases jb : j = i
            · subst jb; exact iff_of_false sb b0.ne'
            · rw [turned_other ja jb, real_inner_comm, gb j ja jb, real_inner_comm]
        · rw [turned_other ia ib]
          by_cases ja : j = a
          · subst ja; exact ga i ia ib
          · by_cases jb : j = b
            · subst jb; exact gb i ia ib
            · rw [turned_other ja jb]
  · intro w wa wb wp c
    have w0 : 0 < ⟪y w, y w⟫_ℝ := real_inner_self_pos.2 (hy.1 w)
    refine (quad_finite (A := ⟪y w, y b⟫_ℝ ^ 2 - c * (⟪y w, y w⟫_ℝ * ⟪y b, y b⟫_ℝ)) (B := 2 * ⟪y w, y a⟫_ℝ * ⟪y w, y b⟫_ℝ) (D := ⟪y w, y a⟫_ℝ ^ 2 - c * (⟪y w, y w⟫_ℝ * ⟪y a, y a⟫_ℝ))
      (Or.inr (Or.inl (mul_ne_zero (mul_ne_zero two_ne_zero fun k => wp ((na w wa wb).1 k)) fun k => wp ((nb w wa wb).1 k))))).subset fun t ht => ?_
    have ht : ⟪turned y a b t w, turned y a b t a⟫_ℝ ^ 2 = c * (⟪turned y a b t w, turned y a b t w⟫_ℝ * ⟪turned y a b t a, turned y a b t a⟫_ℝ) := ht
    rw [turned_other wa wb, iA w wa wb, AA] at ht
    change _ = _
    linear_combination ht
end

/-! ### A triangle with one known neighbour for each ray -/

section
variable {K : Type*} [Field K]

/-- The coordinates of `i`, `j`, `k` for the parameter `t`: `u = x + t y` with `x = N(r, s)`, `y = N(r, x)`; `v = N(u, s)`; `w = N(u, v)`. -/
def uAt (G r s : Fin 3 → K) (t : K) : Fin 3 → K := fun k => normal G r s k + t * normal G r (normal G r s) k
/-- The condition `w ⟂ d`. -/
def value (G s d u : Fin 3 → K) : K := dot G (normal G u (normal G u s)) d

/-- **The condition is a quadratic equation in `t`**; its leading coefficient is the value at infinity, for `u = y`. -/
theorem value_quadratic (G r s d : Fin 3 → K) : ∃ B : K, ∀ t, value G s d (uAt G r s t) = value G s d (normal G r (normal G r s)) * t ^ 2 + B * t + value G s d (normal G r s) := by
  obtain ⟨x, hx⟩ : ∃ x, x = normal G r s := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = normal G r x := ⟨_, rfl⟩
  refine ⟨dot G (normal G x (normal G y s)) d + dot G (normal G y (normal G x s)) d, fun t => ?_⟩
  have u : uAt G r s t = fun k => x k + t * y k := by unfold uAt; rw [← hx, ← hy]
  rw [u, ← hx, ← hy]
  simp only [value, dot, normal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
end

/-- **Section 4, the triangle.**  Known rays `r`, `s`, `d`; a triangle `i, j, k` of real rays with `i ⟂ r`, `j ⟂ s`, `k ⟂ d`, and `r`, `s` as well as `i`, `s` on different lines.  Then the triangle has, up to scale, the
coordinates of the text with `u = y` (infinity) or `u = x + t y`, and the condition of the text holds; if the leading coefficient is not zero, infinity is impossible and `t` is a root of the quadratic equation. -/
theorem third_triangle {X : Fin 3 → E} {g : Fin 3 → ℝ} {C : ℝ} (F : Frame X g C) {vr vs vd i j k : E} {r s d : Fin 3 → ℝ} (hr : On X vr r) (hs : On X vs s) (hd : On X vd d) (rs : LinearIndependent ℝ ![vr, vs])
    (i0 : i ≠ 0) (j0 : j ≠ 0) (k0 : k ≠ 0) (ij : ⟪i, j⟫_ℝ = 0) (ik : ⟪i, k⟫_ℝ = 0) (jk : ⟪j, k⟫_ℝ = 0) (ir : ⟪i, vr⟫_ℝ = 0) (js : ⟪j, vs⟫_ℝ = 0) (kd : ⟪k, vd⟫_ℝ = 0) (is : LinearIndependent ℝ ![i, vs]) :
    ∃ u, (u = normal g r (normal g r s) ∨ ∃ t, u = uAt g r s t) ∧ On X i u ∧ On X j (normal g u s) ∧ On X k (normal g u (normal g u s)) ∧ value g s d u = 0 ∧
      (value g s d (normal g r (normal g r s)) ≠ 0 → ∃ t, u = uAt g r s t) := by
  have sw : ∀ {v w : E}, ⟪v, w⟫_ℝ = 0 → ⟪w, v⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  -- the orthogonal basis `r`, `x`, `y`
  have basis : ∃ u, (u = normal g r (normal g r s) ∨ ∃ t, u = uAt g r s t) ∧ On X i u := by
    have r0 : vr ≠ 0 := rs.ne_zero 0
    obtain ⟨x, hx⟩ : ∃ x, x = normal g r s := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = normal g r x := ⟨_, rfl⟩
    have x0 : x ≠ 0 := fun z => by
      have rr : r ≠ 0 := fun q => r0 (by obtain ⟨c, -, h⟩ := hr; rw [h, q]; simp)
      obtain ⟨t, ht⟩ := parallel_of_normal (fun i => (F.gpos i).ne') rr (hx ▸ z)
      obtain ⟨c, c0, e⟩ := hr; obtain ⟨c', -, f⟩ := hs
      refine (LinearIndependent.pair_iff' r0).1 rs (c' * t * c⁻¹) ?_
      rw [e, f, smul_smul, inv_mul_cancel_right₀ c0, mul_smul, smul_sum]
      simp only [ht, mul_smul]
    have ox : On X (∑ k, x k • X k) x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    have oy : On X (∑ k, y k • X k) y := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    have rx := sw ((F.perp ox hr).2 (by rw [hx]; exact dot_normal_left _ _ _))
    have ry := sw ((F.perp oy hr).2 (by rw [hy]; exact dot_normal_left _ _ _))
    have xy := sw ((F.perp oy ox).2 (by rw [hy]; exact dot_normal_right _ _ _))
    have ex := F.ne x0
    have y0 : y ≠ 0 := fun z => by
      have rr : r ≠ 0 := fun q => r0 (by obtain ⟨c, -, h⟩ := hr; rw [h, q]; simp)
      obtain ⟨t, ht⟩ := parallel_of_normal (fun i => (F.gpos i).ne') rr (hy ▸ z)
      obtain ⟨c, c0, e⟩ := hr
      have q : ∑ k, x k • X k = (t * c⁻¹) • vr := by
        rw [e, smul_smul, inv_mul_cancel_right₀ c0, smul_sum]; simp only [ht, mul_smul]
      rw [q, real_inner_smul_right] at rx
      rcases mul_eq_zero.1 rx with h | h
      · exact ex (by rw [q, h, zero_smul])
      · exact r0 (inner_self_eq_zero.1 h)
    have ey := F.ne y0
    have co : i = (⟪i, ∑ k, x k • X k⟫_ℝ / ⟪∑ k, x k • X k, ∑ k, x k • X k⟫_ℝ) • (∑ k, x k • X k) + (⟪i, ∑ k, y k • X k⟫_ℝ / ⟪∑ k, y k • X k, ∑ k, y k • X k⟫_ℝ) • ∑ k, y k • X k := by
      refine ext_inner_right ℝ fun z => ?_
      rw [OneFailure.parseval r0 ex ey rx ry xy i z, inner_add_left, real_inner_smul_left, real_inner_smul_left, ir]
      ring
    generalize ⟪i, ∑ k, x k • X k⟫_ℝ / ⟪∑ k, x k • X k, ∑ k, x k • X k⟫_ℝ = α at co
    generalize ⟪i, ∑ k, y k • X k⟫_ℝ / ⟪∑ k, y k • X k, ∑ k, y k • X k⟫_ℝ = β at co
    by_cases a0 : α = 0
    · rw [a0, zero_smul, zero_add] at co
      exact ⟨y, Or.inl (by rw [hy, hx]), β, fun q => i0 (by rw [co, q, zero_smul]), co⟩
    · refine ⟨uAt g r s (β / α), Or.inr ⟨_, rfl⟩, α, a0, ?_⟩
      have : uAt g r s (β / α) = fun k => x k + β / α * y k := by unfold uAt; rw [← hx, ← hy]
      rw [this, co]
      simp only [add_smul, sum_add_distrib, smul_add, mul_smul, ← smul_sum]
      rw [smul_smul α, mul_div_cancel₀ _ a0]
  obtain ⟨u, hu, oi⟩ := basis
  have oj := F.normal oi hs j0 is (sw ij) js
  have li : LinearIndependent ℝ ![i, j] := by
    rw [LinearIndependent.pair_iff' i0]
    intro c h
    rw [← h, real_inner_smul_right] at ij
    rcases mul_eq_zero.1 ij with q | q
    · exact j0 (by rw [← h, q, zero_smul])
    · exact i0 (inner_self_eq_zero.1 q)
  have ok := F.normal oi oj k0 li (sw ik) (sw jk)
  have v0 : value g s d u = 0 := (F.perp ok hd).1 kd
  exact ⟨u, hu, oi, oj, ok, v0, fun h => hu.resolve_left fun q => h (q ▸ v0)⟩

end RepeatedNine
