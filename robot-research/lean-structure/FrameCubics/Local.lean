import FrameCubics.Main

/-! # Seven frames around one direction (067, section 1), and the test on the original list -/

open scoped InnerProductSpace
open TriangleRules (E)

namespace FrameCubics

variable {V : Type*} {x : V → E} {T : Set (Finset V)} {C : E → E → E → ℝ}

/-- A quadratic form in two variables with three different zeros on the projective line is 0. -/
theorem quad_zero {p q r : ℝ} {b g : Fin 3 → ℝ} (h : ∀ i, p * b i ^ 2 + q * (b i * g i) + r * g i ^ 2 = 0)
    (hd : ∀ i j, i ≠ j → b i * g j - b j * g i ≠ 0) : p = 0 ∧ q = 0 ∧ r = 0 := by
  have d01 := hd 0 1 (by decide)
  have d02 := hd 0 2 (by decide)
  have d12 := hd 1 2 (by decide)
  have D := mul_ne_zero (mul_ne_zero d01 d02) d12
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  refine ⟨(mul_eq_zero.1 ?_).resolve_right D, (mul_eq_zero.1 ?_).resolve_right D, (mul_eq_zero.1 ?_).resolve_right D⟩
  · linear_combination (g 1 * g 2 * (b 1 * g 2 - b 2 * g 1)) * h0 - (g 0 * g 2 * (b 0 * g 2 - b 2 * g 0)) * h1
      + (g 0 * g 1 * (b 0 * g 1 - b 1 * g 0)) * h2
  · linear_combination (-(b 1 ^ 2 * g 2 ^ 2 - b 2 ^ 2 * g 1 ^ 2)) * h0 + (b 0 ^ 2 * g 2 ^ 2 - b 2 ^ 2 * g 0 ^ 2) * h1
      - (b 0 ^ 2 * g 1 ^ 2 - b 1 ^ 2 * g 0 ^ 2) * h2
  · linear_combination (b 1 * b 2 * (b 1 * g 2 - b 2 * g 1)) * h0 - (b 0 * b 2 * (b 0 * g 2 - b 2 * g 0)) * h1
      + (b 0 * b 1 * (b 0 * g 1 - b 1 * g 0)) * h2

/-- **The binary cubic of 067 (1).**  A special `v` with four different special neighbours: there is
an orthonormal basis with first axis on `v`, all three axes special, and `C(uᵢ, uᵢ, uᵢ) = 0` for the
two others (so `C` is zonal about `v`). -/
theorem four_special (hC : IsCubic C) (hh : IsHarmonic C) {v : E} (hv : v ≠ 0) (sv : Special C v) (a : Fin 4 → E)
    (a0 : ∀ i, a i ≠ 0) (va : ∀ i, ⟪v, a i⟫_ℝ = 0) (hd : ∀ i j, i ≠ j → ∀ r : ℝ, a i ≠ r • a j)
    (sa : ∀ i, Special C (a i)) :
    ∃ u : OrthonormalBasis (Fin 3) ℝ E, v = ‖v‖ • u 0 ∧ (∀ i, Special C (u i)) ∧ C (u 1) (u 1) (u 1) = 0 ∧
      C (u 2) (u 2) (u 2) = 0 := by
  -- a frame with first axis `v` and second axis `a 0`
  obtain ⟨u, hu, hu1⟩ : ∃ u : OrthonormalBasis (Fin 3) ℝ E, v = ‖v‖ • u 0 ∧ a 0 = ‖a 0‖ • u 1 := by
    obtain ⟨w, hw⟩ := exists_pole hv
    have nv := norm_ne_zero_iff.2 hv
    have w2 : ⟪w 2, a 0⟫_ℝ = 0 := by
      have := va 0
      rw [hw, inner_smul_left] at this
      exact (mul_eq_zero.1 this).resolve_left (by simpa using hv)
    have e := exp3 w (a 0)
    rw [w2, zero_smul, add_zero] at e
    have f := onb_frame w
    have n10 : ⟪w 1, w 0⟫_ℝ = 0 := onb_ne w (by decide)
    have n20 : ⟪w 2, w 0⟫_ℝ = 0 := onb_ne w (by decide)
    have n21 : ⟪w 2, w 1⟫_ℝ = 0 := onb_ne w (by decide)
    have g : IsFrame v (a 0) ((-⟪w 1, a 0⟫_ℝ) • w 0 + ⟪w 0, a 0⟫_ℝ • w 1) := by
      refine ⟨hv, a0 0, ?_, va 0, ?_, ?_⟩
      · intro z
        have z0 := congrArg (fun y => ⟪w 0, y⟫_ℝ) z
        have z1 := congrArg (fun y => ⟪w 1, y⟫_ℝ) z
        simp [inner_add_right, inner_smul_right, f.ab, n10] at z0 z1
        exact a0 0 (by rw [e, z0, z1]; simp)
      · rw [hw]; simp [inner_add_right, inner_smul_right, inner_smul_left, n20, n21]
      · nth_rw 1 [e]
        simp [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, f.ab, n10]; ring
    obtain ⟨u, h1, h2, -⟩ := g.onb
    exact ⟨u, h1, h2⟩
  have nv := norm_ne_zero_iff.2 hv
  have s0 : Special C (u 0) := Special.smul hC nv (hu ▸ sv)
  have s1 : Special C (u 1) := Special.smul hC (norm_ne_zero_iff.2 (a0 0)) (hu1 ▸ sa 0)
  have n01 := onb_ne u (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := onb_ne u (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := onb_ne u (show (1 : Fin 3) ≠ 2 by decide)
  have n10 := onb_ne u (show (1 : Fin 3) ≠ 0 by decide)
  have n20 := onb_ne u (show (2 : Fin 3) ≠ 0 by decide)
  have n21 := onb_ne u (show (2 : Fin 3) ≠ 1 by decide)
  have o0 : ∀ i, ⟪u 0, a i⟫_ℝ = 0 := fun i => by
    have := va i
    rw [hu, inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left (by simpa using hv)
  have ea : ∀ i, a i = ⟪u 1, a i⟫_ℝ • u 1 + ⟪u 2, a i⟫_ℝ • u 2 := fun i => by
    have := exp3 u (a i); rwa [o0, zero_smul, zero_add] at this
  obtain ⟨c012, c0⟩ := (special_iff hC u).1 s0
  have h' := s1 (u 0) (u 2) n10 n12 n02
  have h1 : C (u 1) (u 2) (u 2) = C (u 1) (u 0) (u 0) := by
    have := s1 (u 0 + u 2) (u 0 + (-1 : ℝ) • u 2) (by simp [inner_add_right, n10, n12])
      (by simp [inner_add_right, n10, n12]) (by simp [inner_add_left, inner_add_right, n02, n20])
    simp only [hC.add2, hC.add3, hC.smul3] at this
    rw [hC.swap' (u 1) (u 2) (u 0)] at this
    linarith
  have t1 := hh.trace hC u (u 1)
  have t2 := hh.trace hC u (u 2)
  have k : ∀ i j, C (u j) (u j) (u i) = C (u i) (u j) (u j) := fun i j => by rw [hC.swap', hC.swap]
  have p1 : ∀ i j, C (u j) (u i) (u j) = C (u i) (u j) (u j) := fun i j => hC.swap _ _ _
  rw [k 1 0, k 1 2] at t1
  rw [k 2 0, k 2 1] at t2
  -- the condition for `β u₁ + γ u₂`, tested on a frame that misses `u 0`
  have test : ∀ β γ : ℝ, Special C (β • u 1 + γ • u 2) →
      C (β • u 1 + γ • u 2) ((-γ) • u 1 + β • u 2) ((-γ) • u 1 + β • u 2) =
        (β ^ 2 + γ ^ 2) * C (β • u 1 + γ • u 2) (u 0) (u 0) := by
    intro β γ s
    set y := β • u 1 + γ • u 2 with hy
    set z := (-γ) • u 1 + β • u 2 with hz
    have yz : ⟪y, z⟫_ℝ = 0 := by
      simp [hy, hz, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, n12, n21]; ring
    have zz : ⟪z, z⟫_ℝ = β ^ 2 + γ ^ 2 := by
      rw [ip3 u z z]
      simp [hz, inner_add_right, inner_smul_right, n01, n02, n12, n21]; ring
    have y0 : ⟪y, u 0⟫_ℝ = 0 := by simp [hy, inner_add_left, inner_smul_left, n10, n20]
    have z0 : ⟪z, u 0⟫_ℝ = 0 := by simp [hz, inner_add_left, inner_smul_left, n10, n20]
    have z0' : ⟪u 0, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact z0
    have e1 := s (u 0) z y0 yz z0'
    have e2 := s ((β ^ 2 + γ ^ 2) • u 0 + z) (u 0 + (-1 : ℝ) • z)
      (by rw [inner_add_right, inner_smul_right, y0, yz]; ring)
      (by rw [inner_add_right, inner_smul_right, y0, yz]; ring)
      (by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, z0, z0', zz, onb_self,
          RCLike.conj_to_real]; ring)
    simp only [hC.add2, hC.add3, hC.smul2, hC.smul3] at e2
    rw [hC.swap' y z (u 0), e1] at e2
    linarith
  have gi : ∀ i : Fin 3, ⟪u 2, a i.succ⟫_ℝ ≠ 0 := by
    intro i h
    have e := ea i.succ
    rw [h, zero_smul, add_zero] at e
    refine hd i.succ 0 (Fin.succ_ne_zero i) (⟪u 1, a i.succ⟫_ℝ / ‖a 0‖) ?_
    have n0 := norm_ne_zero_iff.2 (a0 0)
    nth_rw 1 [e]
    rw [hu1, norm_smul, u.orthonormal.1 1, norm_norm, mul_one, smul_smul, div_mul_cancel₀ _ n0]
  obtain ⟨p0, q0, r0⟩ := quad_zero (p := C (u 2) (u 2) (u 2) - 2 * C (u 2) (u 1) (u 1) - C (u 2) (u 0) (u 0))
    (q := C (u 1) (u 1) (u 1) - 2 * C (u 1) (u 2) (u 2) - C (u 1) (u 0) (u 0))
    (r := C (u 2) (u 1) (u 1) - C (u 2) (u 0) (u 0))
    (b := fun i => ⟪u 1, a i.succ⟫_ℝ) (g := fun i => ⟪u 2, a i.succ⟫_ℝ)
    (fun i => by
      have := test _ _ (ea i.succ ▸ sa i.succ)
      simp only [hC.add, hC.add2, hC.add3, hC.smul, hC.smul2, hC.smul3] at this
      rw [k 2 1, k 1 2, p1 1 2, p1 2 1] at this
      refine (mul_eq_zero.1 ?_).resolve_left (gi i)
      linear_combination this - ⟪u 1, a i.succ⟫_ℝ ^ 3 * h1)
    (fun i j hij h => by
      refine hd i.succ j.succ (fun e => hij (Fin.succ_injective _ e)) (⟪u 2, a i.succ⟫_ℝ / ⟪u 2, a j.succ⟫_ℝ) ?_
      nth_rw 1 [ea i.succ]
      nth_rw 2 [ea j.succ]
      have g := gi j
      rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ g]
      congr 2
      field_simp
      linear_combination h)
  have B0 : C (u 2) (u 1) (u 1) = 0 := by linarith
  have s2 : Special C (u 2) := by
    obtain ⟨r0', r1, r2⟩ := rot_apply u
    obtain ⟨m0, m1, m2⟩ := rot_apply (rot u)
    have := (special_iff hC (rot (rot u))).2
    rw [m0, m1, m2, r1, r2, r0'] at this
    exact this ⟨by rw [hC.swap, hC.swap', c012], by linarith⟩
  refine ⟨u, hu, fun i => by fin_cases i; exacts [s0, s1, s2], by linarith, by linarith⟩

/-- **The test on the original list** (067), without a hypothesis: in an uncolourable family let `v`
lie in two different listed bases, and let four different rays `a i` perpendicular to `v` do the same
or lie in a listed basis that misses the line of `v`.  Then the listed bases have full rank. -/
theorem four_neighbours (hB : Bases x T) (hU : Uncolourable x T) {v : V} (hv : Repeated x T v) (a : Fin 4 → V)
    (va : ∀ i, ⟪x v, x (a i)⟫_ℝ = 0) (hd : ∀ i j, i ≠ j → ∀ r : ℝ, x (a i) ≠ r • x (a j))
    (ha : ∀ i, Repeated x T (a i) ∨ ∃ t ∈ T, a i ∈ t ∧ ∀ m ∈ t, ∀ r : ℝ, x v ≠ r • x m) : FullRank x T := by
  refine fullRank_of_no_cubic hB fun C hC hh van => ?_
  by_contra h0
  push Not at h0
  have sv := hv.special hC hB van
  have v0 : x v ≠ 0 := by obtain ⟨t, ht, -, -, h, -⟩ := hv; exact (hB t ht).2.1 v h
  have a0 : ∀ i, x (a i) ≠ 0 := fun i => by
    rcases ha i with ⟨t, ht, -, -, h, -⟩ | ⟨t, ht, h, -⟩ <;> exact (hB t ht).2.1 _ h
  have sa : ∀ i, Special C (x (a i)) := by
    intro i
    rcases ha i with h | ⟨t, ht, hat, hm⟩
    · exact h.special hC hB van
    · obtain ⟨p, q, ap, aq, pq, hM, f⟩ := hB.split ht hat
      have hp := (hM p).2 (by simp)
      have hq := (hM q).2 (by simp)
      exact special_of_two hC f (van t ht _ hat p hp q hq ap aq pq) (by rw [real_inner_comm]; exact va i) (hm p hp) (hm q hq)
        fun z g => by rw [hC.swap]; exact sv _ _ (va i) g.bc g.ac
  obtain ⟨u, -, su, -, -⟩ := four_special hC hh v0 sv (fun i => x (a i)) a0 va hd sa
  obtain ⟨S, hS, -⟩ := triangle_selection hC hh h0 (onb_frame u) (su 0) (su 1) (su 2)
  exact hU _ (hS.colouring hB van)

/-- **067, section 1: seven independent frames around `v`.**  Two different frames through `v`; for
each of four different neighbours `a i` of `v` a frame `a i, b i, c i` that misses `v`; one frame
`p, q, r` without a ray perpendicular to `v`.  No uncolourability is used. -/
theorem seven_local {v d e w z p q r : E} {a b c : Fin 4 → E} (f1 : IsFrame v d e) (f2 : IsFrame v w z)
    (wd : ∀ s : ℝ, w ≠ s • d) (we : ∀ s : ℝ, w ≠ s • e) (fa : ∀ i, IsFrame (a i) (b i) (c i))
    (va : ∀ i, ⟪v, a i⟫_ℝ = 0) (hd : ∀ i j, i ≠ j → ∀ s : ℝ, a i ≠ s • a j) (vb : ∀ i, ∀ s : ℝ, v ≠ s • b i)
    (vc : ∀ i, ∀ s : ℝ, v ≠ s • c i) (g : IsFrame p q r) (hp : ⟪v, p⟫_ℝ ≠ 0) (hq : ⟪v, q⟫_ℝ ≠ 0) (hr : ⟪v, r⟫_ℝ ≠ 0) :
    LinearIndependent ℝ ![framePoly v d e, framePoly v w z, framePoly (a 0) (b 0) (c 0),
      framePoly (a 1) (b 1) (c 1), framePoly (a 2) (b 2) (c 2), framePoly (a 3) (b 3) (c 3), framePoly p q r] := by
  have := independent_of_no_cubic ![v, v, a 0, a 1, a 2, a 3, p] ![d, w, b 0, b 1, b 2, b 3, q]
    ![e, z, c 0, c 1, c 2, c 3, r] (fun i => by fin_cases i; exacts [f1, f2, fa 0, fa 1, fa 2, fa 3, g]) ?_
  · convert this using 1
    funext i; fin_cases i <;> rfl
  intro C hC hh h
  have h1 : C v d e = 0 := h 0
  have h2 : C v w z = 0 := h 1
  have h3 : ∀ i, C (a i) (b i) (c i) = 0 := fun i => by fin_cases i; exacts [h 2, h 3, h 4, h 5]
  have h4 : C p q r = 0 := h 6
  have sv : Special C v := special_of_two hC f1 h1 f2.ab wd we fun y g => by
    obtain ⟨s, hs⟩ := f2.third g.ac g.bc
    rw [hs, hC.smul3, h2, mul_zero]
  have sa : ∀ i, Special C (a i) := fun i =>
    special_of_two hC (fa i) (h3 i) (by rw [real_inner_comm]; exact va i) (vb i) (vc i)
      fun y g => by rw [hC.swap]; exact sv _ _ (va i) g.bc g.ac
  obtain ⟨u, hu, su, c1, c2⟩ := four_special hC hh f1.ne_a sv a (fun i => (fa i).ne_a) va hd sa
  refine zero_of_axes hC hh u (su 0) (su 1) (su 2) fun i => ?_
  rw [diagonal hC hh u (su 0) (su 1) (su 2) g.ab g.ac g.bc, c1, c2] at h4
  have nz : ∀ y, ⟪v, y⟫_ℝ ≠ 0 → ⟪u 0, y⟫_ℝ ≠ 0 := fun y hy h => hy (by rw [hu, inner_smul_left, h, mul_zero])
  have c0 : C (u 0) (u 0) (u 0) = 0 := by
    have n := mul_ne_zero (mul_ne_zero (nz _ hp) (nz _ hq)) (nz _ hr)
    exact (mul_eq_zero.1 (show C (u 0) (u 0) (u 0) * _ = 0 by linear_combination (2 / 5 : ℝ) * h4)).resolve_right n
  fin_cases i
  exacts [c0, c1, c2]

end FrameCubics
