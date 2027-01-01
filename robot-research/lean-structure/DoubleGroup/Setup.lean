import DoubleGroup.Tools

/-! # Coordinates for the pattern 2,1,1 (064t section 1, 064v section 1)

`A = (0,1,u)`, `B = (1,0,v)`, `C = (1,t,0)`, `D = (1,s,0)`, `E = (1,y,z)` relative to the axes of the missed base. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes PointsBack SecondInterior

namespace DoubleGroup

/-- The three standard vectors. -/
def st (j : Fin 3) : E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] j

/-- Five selections that miss one base, with the pattern 2,1,1, in coordinates.  The signs of `t` and `s` are free. -/
def Conf (u v y z t s : ℝ) : Prop := ∃ (V : Type) (x : V → E) (F : Finset (Finset V)) (t₀ : Finset V) (q : Fin 5 → V) (ax : Fin 3 → V), Five x F t₀ double q ax ∧
  x (q 0) = !₂[0, 1, u] ∧ x (q 1) = !₂[1, 0, v] ∧ x (q 2) = !₂[1, t, 0] ∧ x (q 3) = !₂[1, s, 0] ∧ x (q 4) = !₂[1, y, z] ∧ ∀ j, ∃ κ : ℝ, κ ≠ 0 ∧ x (ax j) = κ • st j

/-- New representatives for the five rays, the axes stay. -/
theorem rescale {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ double z ax) (ε : Fin 5 → ℝ) (e0 : ∀ n, ε n ≠ 0) :
    ∃ y : V → E, Five y F t₀ double z ax ∧ (∀ n, y (z n) = ε n • x (z n)) ∧ ∀ j, y (ax j) = x (ax j) := by
  classical
  let l : V → ℝ := fun v => if h : ∃ n, z n = v then ε h.choose else 1
  have hl : ∀ n, l (z n) = ε n := fun n => by
    have h : ∃ m, z m = z n := ⟨n, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos h]; congr 1
    by_contra e; exact k.inj _ _ e h.choose_spec
  have hl' : ∀ j, l (ax j) = 1 := fun j => by
    change dite _ _ _ = _
    rw [dif_neg]; rintro ⟨p, h⟩; exact k.off double_two p (by rw [h]; exact k.mem j)
  refine ⟨fun v => l v • x v, k.same (l := l) ⟨fun v => ?_, fun v w => by rw [real_inner_smul_left, real_inner_smul_right]; ring⟩, fun n => by change l _ • _ = _; rw [hl], fun j => by change l _ • _ = _; rw [hl', one_smul]⟩
  change dite _ _ _ ≠ 0; split_ifs; exacts [e0 _, one_ne_zero]

theorem st_inner (v : E) (j : Fin 3) : ⟪v, st j⟫_ℝ = v j := by
  rw [UnequalIntervals.eta v]; fin_cases j <;> simp [st, ip3]

/-- Dividing by the first nonzero coordinates. -/
theorem conf_of {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {q : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ double q ax) (h : ∀ j, ∃ κ : ℝ, κ ≠ 0 ∧ x (ax j) = κ • st j) :
    Conf (x (q 0) 2 / x (q 0) 1) (x (q 1) 2 / x (q 1) 0) (x (q 4) 1 / x (q 4) 0) (x (q 4) 2 / x (q 4) 0) (x (q 2) 1 / x (q 2) 0) (x (q 3) 1 / x (q 3) 0) ∧ ∀ n j, x (q n) j = 0 ↔ double n = some j := by
  have b : ∀ n j, x (q n) j = 0 ↔ double n = some j := fun n j => by
    obtain ⟨κ, κ0, e⟩ := h j
    rw [← k.block n j, e, real_inner_smul_right, st_inner]; simp [κ0]
  refine ⟨?_, b⟩
  have h00 := (b 0 0).2 rfl; have h11 := (b 1 1).2 rfl; have h22 := (b 2 2).2 rfl; have h32 := (b 3 2).2 rfl
  have h01 : x (q 0) 1 ≠ 0 := fun e => by have := (b 0 1).1 e; revert this; decide
  have h10 : x (q 1) 0 ≠ 0 := fun e => by have := (b 1 0).1 e; revert this; decide
  have h20 : x (q 2) 0 ≠ 0 := fun e => by have := (b 2 0).1 e; revert this; decide
  have h30 : x (q 3) 0 ≠ 0 := fun e => by have := (b 3 0).1 e; revert this; decide
  have h40 : x (q 4) 0 ≠ 0 := fun e => by have := (b 4 0).1 e; revert this; decide
  obtain ⟨y, k', e1, e2⟩ := rescale k ![(x (q 0) 1)⁻¹, (x (q 1) 0)⁻¹, (x (q 2) 0)⁻¹, (x (q 3) 0)⁻¹, (x (q 4) 0)⁻¹] (fun n => by fin_cases n <;> simpa)
  refine ⟨V, y, F, t₀, q, ax, k', ?_, ?_, ?_, ?_, ?_, fun j => by rw [e2]; exact h j⟩
  · rw [e1]; ext i; fin_cases i <;> simp [h00, h01]; field_simp
  · rw [e1]; ext i; fin_cases i <;> simp [h11, h10]; field_simp
  · rw [e1]; ext i; fin_cases i <;> simp [h22, h20]; field_simp
  · rw [e1]; ext i; fin_cases i <;> simp [h32, h30]; field_simp
  · rw [e1]; ext i; fin_cases i <;> simp [h40] <;> field_simp

/-- Exchange of the blockers `C` and `D`. -/
theorem Conf.cd {u v y z t s : ℝ} (h : Conf u v y z t s) : Conf u v y z s t := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  exact ⟨V, x, F, t₀, _, _, k.perm (σ := ![0, 1, 3, 2, 4]) (τ := id) (by decide) (by decide) (by decide) (by decide), h0, h1, h3, h2, h4, ha⟩

/-- Exchange of the first two axes. -/
theorem Conf.ex {u v y z t s : ℝ} (h : Conf u v y z t s) : Conf v u (1 / y) (z / y) (1 / t) (1 / s) := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  let T : E → E := fun v => !₂[v 1, v 0, v 2]
  have Ti : ∀ v w : E, ⟪T v, T w⟫_ℝ = ⟪v, w⟫_ℝ := fun v w => by
    rw [UnequalIntervals.eta v, UnequalIntervals.eta w]; change ⟪(!₂[_, _, _] : E), !₂[_, _, _]⟫_ℝ = _
    rw [ip3, ip3]; simp; ring
  have k' : Five (fun v => T (x v)) F t₀ double q ax := k.same (l := fun _ => 1) ⟨fun _ => one_ne_zero, fun v w => by rw [Ti]; ring⟩
  have k2 := k'.perm (pat' := double) (σ := ![1, 0, 2, 3, 4]) (τ := ![1, 0, 2]) (by decide) (by decide) (by decide) (by decide)
  have := (conf_of k2 (fun j => by
    obtain ⟨κ, κ0, e⟩ := ha (![1, 0, 2] j)
    refine ⟨κ, κ0, ?_⟩; change T (x _) = _; rw [e]
    ext i; fin_cases i <;> fin_cases j <;> simp [T, st])).1
  simpa [T, h0, h1, h2, h3, h4] using this

/-- No right angles. -/
theorem Conf.non {u v y z t s : ℝ} (h : Conf u v y z t s) : u ≠ 0 ∧ v ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ t ≠ 0 ∧ s ≠ 0 ∧ t ≠ s ∧ 1 + t * s ≠ 0 ∧ 1 + t * y ≠ 0 ∧ 1 + s * y ≠ 0 := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  have n := k.non
  have b := (conf_of k ha).2
  have n23 := n 2 3 (by decide); have n24 := n 2 4 (by decide); have n34 := n 3 4 (by decide)
  rw [h2, h3, ip3] at n23; rw [h2, h4, ip3] at n24; rw [h3, h4, ip3] at n34
  have c : ∀ n j, double n ≠ some j → x (q n) j ≠ 0 := fun n j h e => h ((b n j).1 e)
  have a1 := c 0 2 (by decide); have a2 := c 1 2 (by decide); have a3 := c 4 1 (by decide); have a4 := c 4 2 (by decide); have a5 := c 2 1 (by decide); have a6 := c 3 1 (by decide)
  rw [h0] at a1; rw [h1] at a2; rw [h4] at a3 a4; rw [h2] at a5; rw [h3] at a6
  refine ⟨by simpa using a1, by simpa using a2, by simpa using a3, by simpa using a4, by simpa using a5, by simpa using a6, ?_, fun e => n23 (by linarith), fun e => n24 (by linarith), fun e => n34 (by linarith)⟩
  rintro rfl
  exact k.sys.rays.2 _ _ (k.inj 2 3 (by decide)) 1 (by rw [one_smul, h2, h3])

/-- **The witness at `A`** (064v (2)), with cleared denominators. -/
theorem Conf.wA {u v y z t s : ℝ} (h : Conf u v y z t s) : u * v * t = 1 + u ^ 2 ∨ u * v * s = 1 + u ^ 2 ∨ v * (u * y - z) = 1 + u ^ 2 ∨ 1 + u ^ 2 + u ^ 2 * (t * s) = 0 ∨ 1 + u ^ 2 + u * t * (u * y - z) = 0 ∨ 1 + u ^ 2 + u * s * (u * y - z) = 0 := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨m, n, m0, n0, mn, r⟩ := k.witness (n := 0) (j := 0) rfl (by decide)
  unfold R at r
  fin_cases m <;> fin_cases n <;> first | exact (m0 rfl).elim | exact (n0 rfl).elim | exact (mn rfl).elim | skip
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, h4, ip3] at r
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; left; linarith
  · right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; right; linarith
  · right; right; left; linarith
  · right; right; right; right; left; linarith
  · right; right; right; right; right; linarith

/-- **The witness at `B`** (064v (3)), with cleared denominators. -/
theorem Conf.wB {u v y z t s : ℝ} (h : Conf u v y z t s) : (1 + v ^ 2) * t = u * v ∨ (1 + v ^ 2) * s = u * v ∨ (1 + v ^ 2) * y = u * (v - z) ∨ v ^ 2 + (1 + v ^ 2) * (t * s) = 0 ∨ v ^ 2 + (1 + v ^ 2) * (t * y) = v * z ∨ v ^ 2 + (1 + v ^ 2) * (s * y) = v * z := by
  obtain ⟨V, x, F, t₀, q, ax, k, h0, h1, h2, h3, h4, ha⟩ := h
  obtain ⟨m, n, m0, n0, mn, r⟩ := k.witness (n := 1) (j := 1) rfl (by decide)
  unfold R at r
  fin_cases m <;> fin_cases n <;> first | exact (m0 rfl).elim | exact (n0 rfl).elim | exact (mn rfl).elim | skip
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, h4, ip3] at r
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; left; linarith
  · right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; right; linarith
  · right; right; left; linarith
  · right; right; right; right; left; linarith
  · right; right; right; right; right; linarith

/-- **Coordinates exist** (064p): the interior is positive, and every axis has a blocker with the same sign. -/
theorem coordinates {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {q : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ double q ax) :
    ∃ u v y z t s, Conf u v y z t s ∧ 0 < u ∧ 0 < v ∧ 0 < y ∧ 0 < z ∧ 0 < t := by
  classical
  have hx := k.sys.rays
  have c0 : ∀ j, ⟪x (q 4), x (ax j)⟫_ℝ ≠ 0 := fun j e => by have := (k.block 4 j).1 e; revert this; fin_cases j <;> decide
  let e : Fin 3 → E := fun j => ⟪x (q 4), x (ax j)⟫_ℝ • x (ax j)
  have e0 : ∀ j, 0 < ⟪e j, e j⟫_ℝ := fun j => real_inner_self_pos.2 (smul_ne_zero (c0 j) (hx.ne_zero _))
  have eo : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j h => by change ⟪_ • _, _ • _⟫_ℝ = 0; rw [real_inner_smul_left, real_inner_smul_right, k.perp i j h]; ring
  have rr : ∀ j, ∃ r : ℝ, 0 < r ∧ r ^ 2 = ⟪e j, e j⟫_ℝ := fun j => ⟨√_, Real.sqrt_pos.2 (e0 j), Real.sq_sqrt (e0 j).le⟩
  choose r r0 hr using rr
  let T : E → E := fun v => !₂[⟪v, e 0⟫_ℝ / r 0, ⟪v, e 1⟫_ℝ / r 1, ⟪v, e 2⟫_ℝ / r 2]
  have Tj : ∀ v j, T v j = ⟪v, e j⟫_ℝ / r j := fun v j => by fin_cases j <;> rfl
  have fr : IsFrame ((r 0)⁻¹ • e 0) ((r 1)⁻¹ • e 1) ((r 2)⁻¹ • e 2) := by
    have n : ∀ j, ‖(r j)⁻¹ • e j‖ = 1 := fun j => by
      have : r j = ‖e j‖ := by have h' := hr j; rw [real_inner_self_eq_norm_sq] at h'; exact (sq_eq_sq₀ (r0 j).le (norm_nonneg _)).1 h'
      rw [norm_smul, this, norm_inv, norm_norm, inv_mul_cancel₀ (by rw [← this]; exact (r0 j).ne')]
    refine ⟨n _, n _, n _, ?_, ?_, ?_⟩ <;> simp only [real_inner_smul_left, real_inner_smul_right, eo 0 1 (by decide), eo 0 2 (by decide), eo 1 2 (by decide), mul_zero]
  have Ti : ∀ v w : E, ⟪T v, T w⟫_ℝ = ⟪v, w⟫_ℝ := fun v w => by
    rw [show ⟪v, w⟫_ℝ = _ from FiveFurther.frame_inner fr v w]
    change ⟪(!₂[_, _, _] : E), !₂[_, _, _]⟫_ℝ = _
    rw [ip3]; simp only [real_inner_smul_right, div_eq_mul_inv]; ring
  have k' : Five (fun v => T (x v)) F t₀ double q ax := k.same (l := fun _ => 1) ⟨fun _ => one_ne_zero, fun v w => by rw [Ti]; ring⟩
  have hax : ∀ j, ∃ κ : ℝ, κ ≠ 0 ∧ T (x (ax j)) = κ • st j := fun j => by
    refine ⟨⟪x (ax j), e j⟫_ℝ / r j, div_ne_zero ?_ (r0 j).ne', ?_⟩
    · change ⟪_, _ • _⟫_ℝ ≠ 0; rw [real_inner_smul_right]; exact mul_ne_zero (c0 j) (self_pos hx _).ne'
    · have o : ∀ i, i ≠ j → ⟪x (ax j), e i⟫_ℝ = 0 := fun i h => by change ⟪_, _ • _⟫_ℝ = 0; rw [real_inner_smul_right, k.perp j i h.symm, mul_zero]
      ext i; rw [Tj]
      by_cases h : i = j
      · subst h; fin_cases i <;> simp [st]
      · rw [o i h]; fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | simp [st]
  have pos : ∀ j, 0 < T (x (q 4)) j := fun j => by
    rw [Tj]; refine div_pos ?_ (r0 j); change 0 < ⟪_, _ • _⟫_ℝ; rw [real_inner_smul_right]; exact mul_self_pos.2 (c0 j)
  obtain ⟨cf, b⟩ := conf_of k' hax
  -- the signs
  have sgn : ∀ i j : Fin 3, i ≠ j → ∃ n, T (x (q n)) i ≠ 0 ∧ T (x (q n)) j ≠ 0 ∧ 0 < T (x (q n)) i * T (x (q n)) j ∧ ∀ l, l ≠ i → l ≠ j → T (x (q n)) l = 0 := by
    have tF : t₀ ∈ F ∧ ∀ a ∈ t₀, a ∉ Set.range q := by
      obtain ⟨t, ht, hm⟩ := k.sys.uncol (Set.range q) (by rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ n; exact k.non m m' fun e => n (by rw [e]))
      have : t = t₀ := by by_contra n; obtain ⟨m, h⟩ := k.hit t ht n; exact hm _ h ⟨m, rfl⟩
      subst this; exact ⟨ht, hm⟩
    have hm : missed F (Finset.univ.image q) = {t₀} := by
      ext t; rw [mem_missed, Finset.mem_singleton]
      refine ⟨fun h => ?_, ?_⟩
      · by_contra n; obtain ⟨m, h'⟩ := k.hit t h.1 n; exact h.2 _ h' (by simp)
      · rintro rfl; exact ⟨tF.1, fun a ha h => tF.2 a ha (by simpa using h)⟩
    have hS : Sel (fun v => T (x v)) (Finset.univ.image q) := by
      intro a ha b' hb n
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨m, rfl⟩ := ha; obtain ⟨m', rfl⟩ := hb; exact k'.non m m' fun e => n (by rw [e])
    have inn : ∀ w j, ∃ κ : ℝ, κ ≠ 0 ∧ ⟪T w, T (x (ax j))⟫_ℝ = κ * T w j := fun w j => by
      obtain ⟨κ, κ0, h⟩ := hax j; exact ⟨κ, κ0, by rw [h, real_inner_smul_right, st_inner]⟩
    have int : ∀ n, (∀ j, T (x (q n)) j ≠ 0) → n = 4 := fun n h => by
      have : ∀ j, double n ≠ some j := fun j e => h j ((b n j).2 e)
      exact (by decide : ∀ n, (∀ j, double n ≠ some j) → n = 4) n this
    -- signs of the axes
    obtain ⟨κ0, k0, h0⟩ := hax 0; obtain ⟨κ1, k1, h1⟩ := hax 1; obtain ⟨κ2, k2, h2⟩ := hax 2
    have i0 : ∀ w : V, ⟪T (x w), T (x (ax 0))⟫_ℝ = κ0 * T (x w) 0 := fun w => by rw [h0, real_inner_smul_right, st_inner]
    have i1 : ∀ w : V, ⟪T (x w), T (x (ax 1))⟫_ℝ = κ1 * T (x w) 1 := fun w => by rw [h1, real_inner_smul_right, st_inner]
    have i2 : ∀ w : V, ⟪T (x w), T (x (ax 2))⟫_ℝ = κ2 * T (x w) 2 := fun w => by rw [h2, real_inner_smul_right, st_inner]
    obtain ⟨p, p2, hp⟩ : ∃ p : ℝ, p ^ 2 = 1 ∧ 0 < p * (κ0 * κ1) := by
      rcases lt_or_gt_of_ne (mul_ne_zero k0 k1) with h | h; exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
    obtain ⟨p', p2', hp'⟩ : ∃ p : ℝ, p ^ 2 = 1 ∧ 0 < p * (κ0 * κ2) := by
      rcases lt_or_gt_of_ne (mul_ne_zero k0 k2) with h | h; exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
    have hp'' : 0 < p * p' * (κ1 * κ2) := by
      have := mul_pos hp hp'
      rw [show p * (κ0 * κ1) * (p' * (κ0 * κ2)) = p * p' * (κ1 * κ2) * κ0 ^ 2 by ring] at this
      exact pos_of_mul_pos_left this (sq_nonneg _)
    have m : Miss (fun v => T (x v)) t₀ (ax 0) (ax 1) (ax 2) := ⟨⟨k'.sys.rays, k'.perp 0 1 (by decide), k'.perp 0 2 (by decide), k'.perp 1 2 (by decide)⟩, k.mem 0, k.mem 1, k.mem 2⟩
    obtain ⟨⟨s0, m0, o0, g0⟩, ⟨s1, m1, o1, g1⟩, ⟨s2, m2, o2, g2⟩⟩ := one_octant k'.sys hS hm m p2 p2' (fun s hs a0 a1 a2 => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hs
      obtain ⟨n, rfl⟩ := hs
      change ⟪T _, T _⟫_ℝ ≠ 0 at a0 a1 a2
      rw [i0] at a0; rw [i1] at a1; rw [i2] at a2
      have := int n (fun j => by fin_cases j; exacts [right_ne_zero_of_mul a0, right_ne_zero_of_mul a1, right_ne_zero_of_mul a2]); subst this
      unfold HasSign; change 0 < p * (⟪T _, T _⟫_ℝ * ⟪T _, T _⟫_ℝ) ∧ 0 < p' * (⟪T _, T _⟫_ℝ * ⟪T _, T _⟫_ℝ)
      rw [i0, i1, i2]
      have a := mul_pos hp (mul_pos (pos 0) (pos 1)); have b := mul_pos hp' (mul_pos (pos 0) (pos 2))
      constructor <;> linarith)
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at m0 m1 m2
    obtain ⟨n0, rfl⟩ := m0; obtain ⟨n1, rfl⟩ := m1; obtain ⟨n2, rfl⟩ := m2
    change ⟪T _, T _⟫_ℝ = 0 at o0 o1 o2
    unfold HasSign at g0 g1 g2
    change 0 < p * p' * (⟪T _, T _⟫_ℝ * ⟪T _, T _⟫_ℝ) at g0; change 0 < p' * (⟪T _, T _⟫_ℝ * ⟪T _, T _⟫_ℝ) at g1; change 0 < p * (⟪T _, T _⟫_ℝ * ⟪T _, T _⟫_ℝ) at g2
    rw [i0] at o0; rw [i1] at o1; rw [i2] at o2
    have o0 := (mul_eq_zero.1 o0).resolve_left k0; have o1 := (mul_eq_zero.1 o1).resolve_left k1; have o2 := (mul_eq_zero.1 o2).resolve_left k2
    rw [i1, i2] at g0; rw [i0, i2] at g1; rw [i0, i1] at g2
    have g0 : 0 < T (x (q n0)) 1 * T (x (q n0)) 2 := by rw [show p * p' * (κ1 * T (x (q n0)) 1 * (κ2 * T (x (q n0)) 2)) = p * p' * (κ1 * κ2) * (T (x (q n0)) 1 * T (x (q n0)) 2) by ring] at g0; exact (mul_pos_iff_of_pos_left hp'').1 g0
    have g1 : 0 < T (x (q n1)) 0 * T (x (q n1)) 2 := by rw [show p' * (κ0 * T (x (q n1)) 0 * (κ2 * T (x (q n1)) 2)) = p' * (κ0 * κ2) * (T (x (q n1)) 0 * T (x (q n1)) 2) by ring] at g1; exact (mul_pos_iff_of_pos_left hp').1 g1
    have g2 : 0 < T (x (q n2)) 0 * T (x (q n2)) 1 := by rw [show p * (κ0 * T (x (q n2)) 0 * (κ1 * T (x (q n2)) 1)) = p * (κ0 * κ1) * (T (x (q n2)) 0 * T (x (q n2)) 1) by ring] at g2; exact (mul_pos_iff_of_pos_left hp).1 g2
    have three : ∀ i j : Fin 3, i ≠ j → (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
    intro i j ij
    rcases three i j ij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨n0, left_ne_zero_of_mul g0.ne', right_ne_zero_of_mul g0.ne', g0, fun l h h' => by fin_cases l; exacts [o0, (h rfl).elim, (h' rfl).elim]⟩
    · exact ⟨n0, right_ne_zero_of_mul g0.ne', left_ne_zero_of_mul g0.ne', by linarith, fun l h h' => by fin_cases l; exacts [o0, (h' rfl).elim, (h rfl).elim]⟩
    · exact ⟨n1, left_ne_zero_of_mul g1.ne', right_ne_zero_of_mul g1.ne', g1, fun l h h' => by fin_cases l; exacts [(h rfl).elim, o1, (h' rfl).elim]⟩
    · exact ⟨n1, right_ne_zero_of_mul g1.ne', left_ne_zero_of_mul g1.ne', by linarith, fun l h h' => by fin_cases l; exacts [(h' rfl).elim, o1, (h rfl).elim]⟩
    · exact ⟨n2, left_ne_zero_of_mul g2.ne', right_ne_zero_of_mul g2.ne', g2, fun l h h' => by fin_cases l; exacts [(h rfl).elim, (h' rfl).elim, o2]⟩
    · exact ⟨n2, right_ne_zero_of_mul g2.ne', left_ne_zero_of_mul g2.ne', by linarith, fun l h h' => by fin_cases l; exacts [(h' rfl).elim, (h rfl).elim, o2]⟩
  have quot : ∀ {a c : ℝ}, 0 < a * c → 0 < c / a := fun {a c} h => by
    have a0 : a ≠ 0 := left_ne_zero_of_mul h.ne'
    have : c / a = a * c / a ^ 2 := by field_simp
    rw [this]; positivity
  have u0 : 0 < T (x (q 0)) 2 / T (x (q 0)) 1 := by
    obtain ⟨n, -, -, g, o⟩ := sgn 1 2 (by decide)
    have := (b n 0).1 (o 0 (by decide) (by decide)); have := (by decide : ∀ n, double n = some 0 → n = 0) n this
    subst this; exact quot g
  have v0 : 0 < T (x (q 1)) 2 / T (x (q 1)) 0 := by
    obtain ⟨n, -, -, g, o⟩ := sgn 0 2 (by decide)
    have := (b n 1).1 (o 1 (by decide) (by decide)); have := (by decide : ∀ n, double n = some 1 → n = 1) n this
    subst this; exact quot g
  have y0 : 0 < T (x (q 4)) 1 / T (x (q 4)) 0 := div_pos (pos 1) (pos 0)
  have z0 : 0 < T (x (q 4)) 2 / T (x (q 4)) 0 := div_pos (pos 2) (pos 0)
  obtain ⟨n, -, -, g, o⟩ := sgn 0 1 (by decide)
  have := (b n 2).1 (o 2 (by decide) (by decide)); have := (by decide : ∀ n, double n = some 2 → n = 2 ∨ n = 3) n this
  rcases this with rfl | rfl
  · exact ⟨_, _, _, _, _, _, cf, u0, v0, y0, z0, quot g⟩
  · exact ⟨_, _, _, _, _, _, cf.cd, u0, v0, y0, z0, quot g⟩

end DoubleGroup
