import AngularCost.Classify

/-! The two rings, put into the form of section 1. -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches

namespace AngularCost

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Set V} {p a b : E} {R₁ R₂ : List V} {d : ℝ}

theorem cost_pos {s : V} (h0 : lineAngle p (x s) ≠ 0) (h1 : lineAngle p (x s) < Real.pi / 4) : 0 < cost p (x s) := by
  have := (lineAngle_mem p (x s)).1
  unfold cost; rw [Real.arcsin_pos]
  have : 0 < Real.tan (lineAngle p (x s)) := Real.tan_pos_of_pos_of_lt_pi_div_two (lt_of_le_of_ne this h0.symm) (by linarith [Real.pi_pos])
  positivity

/-- The required bases whose mark is not on the line of the pole. -/
noncomputable def offPole (x : V → E) (T : Finset (Finset V)) (A : Set V) (p : E) : Finset (Finset V) := T.filter fun t => ∃ s ∈ t, s ∈ A ∧ lineAngle p (x s) ≠ 0

theorem Tight.off_iff (K : Tight x T A p) (lc : ∀ t ∈ T, ∀ s ∈ t, s ∈ A → loss x A p t = cost p (x s)) {t : Finset V} (ht : t ∈ T) :
    t ∈ offPole x T A p ↔ 0 < loss x A p t := by
  obtain ⟨s, hs, sA⟩ := K.capped.marked t ht
  unfold offPole
  rw [Finset.mem_filter, lc t ht s hs sA]
  constructor
  · rintro ⟨-, s', hs', sA', n⟩
    obtain rfl := (K.capped.exactly_one ht).unique ⟨hs, sA⟩ ⟨hs', sA'⟩
    exact cost_pos n (K.capped.cap s sA)
  · intro h
    refine ⟨ht, s, hs, sA, fun e => ?_⟩
    unfold cost at h; rw [e] at h; simp at h

theorem longitude_coe {m : ℕ} (hd : d = Real.pi / (2 * m)) (r : Fin 2) (k : ZMod m) :
    ((longitude m r k : ℝ) : Real.Angle) = k.val • turnBy d + ((if r = 0 then 0 else Real.pi / 2 : ℝ) : Real.Angle) := by
  unfold longitude turnBy
  rw [Real.Angle.coe_add, Real.Angle.natCast_mul_eq_nsmul, hd]

theorem val_smul {m : ℕ} [NeZero m] {β : Real.Angle} (h : m • β = 0) (z : ℤ) : ((z : ZMod m).val) • β = z • β := by
  rw [← natCast_zsmul, ZMod.val_intCast, Int.emod_def, sub_smul, mul_comm, mul_smul, natCast_zsmul, h, smul_zero, sub_zero]

theorem Tight.pack (K : Tight x T A p) (lc : ∀ t ∈ T, ∀ s ∈ t, s ∈ A → loss x A p t = cost p (x s)) (X : Axes p a b)
    (Q₁ : Around x T A p a b R₁ d) (Q₂ : Around x T A p a b R₂ d) {n : ℕ} (l1 : R₁.length = 4 * n + 3) (hd : d = Real.pi / (2 * (4 * n + 3 : ℕ)))
    (cov : ∀ u, High x T A p u → u ∈ R₁ ∨ u ∈ R₂) (e : ℤ)
    (h : up p a b (x (R₂[0]'Q₂.length_pos)) = up p a b (x (R₁[0]'Q₁.length_pos)) + ((Real.pi / 2 : ℝ) : Real.Angle) + (4 * e) • turnBy d) :
    ∃ a' b', Axes p a' b' ∧ ∃ F, IsTwoRings x (offPole x T A p) A p a' b' (4 * n + 3) F := by
  have hp := K.capped.unit
  set m := 4 * n + 3 with hm
  have cl : m • turnBy d = 0 := l1 ▸ Q₁.closed
  have sd : height m = Real.sin d := by rw [hd]; rfl
  obtain ⟨s0, s1, -⟩ := height_mem (m := m) (by omega)
  set U := up p a b (x (R₁[0]'Q₁.length_pos)) with hU
  set φ₀ := U.toReal with hφ₀
  have tar : ∀ r (k : ZMod m), ((φ₀ + longitude m r k : ℝ) : Real.Angle) = U + (k.val • turnBy d + ((if r = 0 then 0 else Real.pi / 2 : ℝ) : Real.Angle)) := fun r k => by
    rw [Real.Angle.coe_add, longitude_coe hd, hφ₀, Real.Angle.coe_toReal]
  have ex : ∀ r (k : ZMod m), ∃ u, High x T A p u ∧ tilt p (x u) = d ∧ up p a b (x u) = ((φ₀ + longitude m r k : ℝ) : Real.Angle) := by
    intro r k
    fin_cases r
    · obtain ⟨u, hu, e1⟩ := Q₁.up_int k.val
      refine ⟨u, (Q₁.high u hu).1, (Q₁.high u hu).2, ?_⟩
      rw [tar, e1, natCast_zsmul]; simp [← hU]
    · obtain ⟨u, hu, e1⟩ := Q₂.up_int (k.val - 4 * e)
      refine ⟨u, (Q₂.high u hu).1, (Q₂.high u hu).2, ?_⟩
      rw [tar, e1, h, sub_smul, natCast_zsmul]
      simp only [Fin.mk_one, one_ne_zero, ite_eq_right, not_false_eq_true]; abel
  have sur : ∀ u, High x T A p u → ∃ r, ∃ k : ZMod m, tilt p (x u) = d ∧ up p a b (x u) = ((φ₀ + longitude m r k : ℝ) : Real.Angle) := by
    intro u hu
    rcases cov u hu with c | c
    · obtain ⟨i, -, e1⟩ := Q₁.up_mem c
      refine ⟨0, ((-(i : ℤ) : ℤ) : ZMod m), (Q₁.high u c).2, ?_⟩
      rw [tar, val_smul cl, e1]; simp [← hU, sub_eq_add_neg]
    · obtain ⟨i, -, e1⟩ := Q₂.up_mem c
      refine ⟨1, ((4 * e - (i : ℤ) : ℤ) : ZMod m), (Q₂.high u c).2, ?_⟩
      rw [tar, val_smul cl, e1, h, sub_smul, natCast_zsmul]
      simp only [one_ne_zero, ite_eq_right, not_false_eq_true]; abel
  have slot : ∀ r (k : ZMod m), ∃ g : Fin 3 → V, {g 0, g 1, g 2} ∈ T ∧ g 0 ∉ A ∧ g 1 ∉ A ∧ g 2 ∈ A ∧ ⟪p, x (g 0)⟫_ℝ ≠ 0 ∧
      ∀ i, ∃ c : ℝ, c ≠ 0 ∧ x (g i) = c • slotRay p a b (height m) (φ₀ + longitude m r k) i := by
    intro r k
    obtain ⟨u, ⟨⟨t, ht, ut⟩, uA, uz⟩, tu, up1⟩ := ex r k
    obtain ⟨w, s, hw, hs, et, -, sA, wA, wz, uw, us, ws⟩ := K.capped.high_base K.hor ht ut uA uz
    have o := K.capped.orth t ht
    obtain ⟨c, c0, hc⟩ := high_shape hp X (K.capped.isFlat ht ut uA) uz up1
    rw [tu, ← sd] at hc
    obtain ⟨h1, h2⟩ := base_shape hp X s0 (K.capped.ne_zero w) (K.capped.ne_zero s) c0 hc (o u ut w hw uw) (o u ut s hs us) (o w hw s hs ws) wz
    refine ⟨![u, w, s], by simpa [← et] using ht, uA, wA, sA, uz, fun i => ?_⟩
    fin_cases i
    · exact ⟨c, c0, hc⟩
    · exact h1
    · exact h2
  choose g gT g0 g1 g2 gz gs using slot
  let F : Place m → V := fun v => g v.1 v.2.1 v.2.2
  have X' := horiz_axes X φ₀
  have ray : ∀ v, ∃ r : ℝ, r ≠ 0 ∧ x (F v) = r • ringRay p (horiz a b φ₀) (horiz a b (φ₀ + Real.pi / 2)) m v := fun v => by
    obtain ⟨c, c0, hc⟩ := gs v.1 v.2.1 v.2.2
    exact ⟨c, c0, by unfold ringRay; rw [slot_turn]; exact hc⟩
  have im : ∀ r k, (ringBase m r k).image F = {g r k 0, g r k 1, g r k 2} := fun r k => by
    unfold ringBase; simp [F, Finset.image_insert]
  refine ⟨_, _, X', F, ?_, ray, ?_, ?_⟩
  · intro v v' e
    by_contra ne
    obtain ⟨c, c0, hc⟩ := ray v
    obtain ⟨c', c0', hc'⟩ := ray v'
    refine (ringRays hp X' (m := m) (by omega)).not_parallel v v' ne (c'⁻¹ * c) ?_
    rw [mul_smul, ← hc, e, hc', smul_smul, inv_mul_cancel₀ c0', one_smul]
  · ext t
    rw [Finset.mem_image]
    constructor
    · intro m1
      have ht : t ∈ T := (Finset.mem_filter.1 m1).1
      obtain ⟨u, ut, hu⟩ := K.high_of_loss ht ((K.off_iff lc ht).1 m1)
      obtain ⟨r, k, tu, up1⟩ := sur u hu
      refine ⟨_, mem_ringBases.2 ⟨r, k, rfl⟩, ?_⟩
      rw [im]
      obtain ⟨c, c0, hc⟩ := high_shape hp X (K.capped.isFlat ht ut hu.2.1) hu.2.2 up1
      rw [tu, ← sd] at hc
      obtain ⟨c', c0', hc'⟩ := gs r k 0
      have : u = g r k 0 := by
        by_contra ne
        exact K.rays.not_parallel u _ ne (c' * c⁻¹) (by rw [hc', hc, smul_smul, inv_mul_cancel_right₀ c0])
      exact K.capped.one_base K.rays K.hor hu.2.2 hu.2.1 (gT r k) ht (by simp [this]) ut
    · rintro ⟨_, ht, rfl⟩
      obtain ⟨r, k, rfl⟩ := mem_ringBases.1 ht
      rw [im, K.off_iff lc (gT r k), K.capped.loss_eq (gT r k)]
      refine Finset.sum_pos' (fun v _ => (tilt_mem _ _).1) ⟨g r k 0, Finset.mem_filter.2 ⟨by simp, g0 r k⟩, ?_⟩
      exact ((K.capped.isFlat (gT r k) (by simp) (g0 r k)).tilt_pos hp).2 (gz r k)
  · rintro ⟨r, k, i⟩
    change g r k i ∈ A ↔ i = 2
    fin_cases i
    · simp [g0 r k]
    · simp [g1 r k]
    · simp [g2 r k]

theorem Tight.classify (K : Tight x T A p) (lc : ∀ t ∈ T, ∀ s ∈ t, s ∈ A → loss x A p t = cost p (x s)) :
    ∃ n : ℕ, ∃ a b, Axes p a b ∧ ∃ F, IsTwoRings x (offPole x T A p) A p a b (4 * n + 3) F := by
  have hpi := Real.pi_pos
  obtain ⟨a, b, X⟩ := exists_axes (unit_ne K.capped.unit)
  obtain ⟨R₁, R₂, d, Q₁, Q₂, ll, l4, hd, cov, opp⟩ := K.two_rings X
  obtain ⟨n, hn⟩ : ∃ n, R₁.length = 4 * n + 3 := ⟨R₁.length / 4, by omega⟩
  refine ⟨n, ?_⟩
  set U₁ := up p a b (x (R₁[0]'Q₁.length_pos)) with hU₁
  set U₂ := up p a b (x (R₂[0]'Q₂.length_pos)) with hU₂
  have hd' : d = Real.pi / (2 * (4 * n + 3 : ℕ)) := by rw [hd, hn]
  have mr : ((4 * n + 3 : ℕ) : ℝ) = 4 * n + 3 := by push_cast; ring
  have m0 : (0 : ℝ) < 4 * n + 3 := by positivity
  have re : R₁.length • ((2 : ℕ) • U₁ - (2 : ℕ) • U₂) = (((4 * n + 3) * (2 * (U₁.toReal - U₂.toReal)) : ℝ) : Real.Angle) := by
    rw [hn, ← mr, Real.Angle.natCast_mul_eq_nsmul, mul_sub, Real.Angle.coe_sub, ← Nat.cast_ofNat (R := ℝ), Real.Angle.natCast_mul_eq_nsmul, Real.Angle.natCast_mul_eq_nsmul,
      Real.Angle.coe_toReal, Real.Angle.coe_toReal]
  rw [re, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at opp
  obtain ⟨q, hq⟩ := opp
  have dv : d = Real.pi / (2 * (4 * n + 3)) := by rw [hd', mr]
  -- one of the two rings is a quarter turn ahead of the other, up to places of the ring
  have shift : ∀ (Y Z : Real.Angle) (e : ℤ), Z.toReal = Y.toReal + Real.pi / 2 + 2 * Real.pi * e / (4 * n + 3) →
      Z = Y + ((Real.pi / 2 : ℝ) : Real.Angle) + (4 * e) • turnBy d := by
    intro Y Z e h
    unfold turnBy
    rw [← Real.Angle.intCast_mul_eq_zsmul, ← Real.Angle.coe_toReal Y, ← Real.Angle.coe_toReal Z, ← Real.Angle.coe_add, ← Real.Angle.coe_add,
      Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    refine ⟨-e, ?_⟩
    rw [h, dv]; push_cast; field_simp; ring
  rcases Int.even_or_odd q with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine K.pack lc X Q₁ Q₂ hn hd' cov (-(j + n + 1)) (shift U₁ U₂ _ ?_)
    have : (q : ℝ) = 2 * j := by rw [hj]; push_cast; ring
    rw [this] at hq
    push_cast; field_simp; linear_combination -hq
  · refine K.pack lc X Q₂ Q₁ (ll ▸ hn) hd' (fun u hu => (cov u hu).symm) (j - n) (shift U₂ U₁ _ ?_)
    have : (q : ℝ) = 2 * j + 1 := by rw [hj]; push_cast; ring
    rw [this] at hq
    push_cast; field_simp; linear_combination hq

end AngularCost
