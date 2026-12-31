import TwelveUnknown.Local

/-! # A base with a wing at each axis: degree at most 16 (072g, section 5, "Nine")

A different proof from the text.  In the basis `u, v` (the leaves at `x`, linear in the slope `t`) the ray `y = σ u + τ v` satisfies two binary quadratic
equations in `σ, τ`, with coefficients of degrees 2 and 6 in `t`.  Their resultant `R` has degree at most 16, and is not 0: modulo `u · u` it is a square of a
product of linear polynomials.  If the two equations are proportional at `t`, the minimal polynomial of `t` divides all three minors, and its square divides `R`;
then `t` has degree at most 8 and `y` costs one more quadratic equation.  Otherwise `y` is defined over `K(t)`. -/

open scoped InnerProductSpace
open Polynomial TriangleRules LinearRelations OneOffPlanes RaySign

namespace TwelveUnknown

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {t : ℝ} {x y z u v a c d e f g u₂ v₂ u₃ v₃ : E}

/-- Two binary quadratic equations with a common solution that are not proportional: the solution is rational in the coefficients. -/
theorem common_rational {L : Subfield ℝ} {p q r p' q' r' s t : ℝ} (hp : p ∈ L) (hq : q ∈ L) (hr : r ∈ L) (hp' : p' ∈ L) (hq' : q' ∈ L) (hr' : r' ∈ L)
    (h1 : s ^ 2 * p + s * t * q + t ^ 2 * r = 0) (h2 : s ^ 2 * p' + s * t * q' + t ^ 2 * r' = 0)
    (hn : ¬(p * r' - p' * r = 0 ∧ p * q' - p' * q = 0 ∧ q * r' - q' * r = 0)) : s = 0 ∨ t = 0 ∨ s / t ∈ L := by
  by_contra hc; push Not at hc
  obtain ⟨hs, ht, hst⟩ := hc
  have a1 : (p * q' - p' * q) * s = (p' * r - p * r') * t := mul_right_cancel₀ ht (by linear_combination p * h2 - p' * h1)
  have a2 : (q * r' - q' * r) * t = (p' * r - p * r') * s := mul_right_cancel₀ hs (by linear_combination r' * h1 - r * h2)
  have m1 : p' * r - p * r' ∈ L := L.sub_mem (L.mul_mem hp' hr) (L.mul_mem hp hr')
  by_cases h3 : p * q' - p' * q = 0
  · rw [h3, zero_mul] at a1
    have h4 := (mul_eq_zero.1 a1.symm).resolve_right ht
    rw [h4, zero_mul] at a2
    exact hn ⟨by linarith, h3, (mul_eq_zero.1 a2).resolve_right ht⟩
  · exact hst (by
      rw [show s / t = (p' * r - p * r') / (p * q' - p' * q) by field_simp; linarith]
      exact L.div_mem m1 (L.sub_mem (L.mul_mem hp hq') (L.mul_mem hp' hq)))

/-- A root `t` of `p`, `q`, `r` and the resultant: the square of the minimal polynomial divides the resultant. -/
theorem half_degree {F G H : K[X]} {n : ℕ} (hF : aeval t F = 0) (hG : aeval t G = 0) (hH : aeval t H = 0) (h0 : F ^ 2 - G * H ≠ 0)
    (hn : (F ^ 2 - G * H).natDegree ≤ 2 * n) : RootOfDegree K n t := by
  have alg : IsAlgebraic K t := ⟨F ^ 2 - G * H, h0, by simp [hF, hG]⟩
  refine ⟨minpoly K t, minpoly.ne_zero alg.isIntegral, ?_, minpoly.aeval K t⟩
  have hd : minpoly K t ^ 2 ∣ F ^ 2 - G * H :=
    dvd_sub (pow_dvd_pow_of_dvd (minpoly.dvd K t hF) 2) (by rw [pow_two]; exact mul_dvd_mul (minpoly.dvd K t hG) (minpoly.dvd K t hH))
  have := natDegree_le_of_dvd hd h0
  rw [natDegree_pow] at this; omega

/-- **Nine rays**: a base `x, y, z` with a wing at each axis, the contact `a` different from the others: at most 16. -/
theorem nine (hG : GramIn K b) (xy : ⟪x, y⟫_ℝ = 0) (xz : ⟪x, z⟫_ℝ = 0) (yz : ⟪y, z⟫_ℝ = 0) (h₁ : Wing K b x u v a g) (h₂ : Wing K b y u₂ v₂ c d)
    (h₃ : Wing K b z u₃ v₃ e f) (ag : Differ a g) (ac : Differ a c) (ad : Differ a d) (ae : Differ a e) (af : Differ a f) :
    Within K b 16 {x, y, z, u, v, u₂, v₂, u₃, v₃} := by
  obtain ⟨a', g', ka, kg, ⟨ra, ra0, ea⟩, ⟨rg, rg0, eg⟩, H⟩ := h₁.vec
  obtain ⟨c', d', kc, kd, ⟨rc, rc0, ec⟩, ⟨rd, rd0, ed⟩, H₂⟩ := h₂.vec
  obtain ⟨e', f', ke, kf, ⟨re, re0, ee⟩, ⟨rf, rf0, ef⟩, H₃⟩ := h₃.vec
  replace ag := differ_scale ra0 rg0 ea eg ag
  replace ac := differ_scale ra0 rc0 ea ec ac
  replace ad := differ_scale ra0 rd0 ea ed ad
  replace ae := differ_scale ra0 re0 ea ee ae
  replace af := differ_scale ra0 rf0 ea ef af
  obtain ⟨t, U, V, L⟩ := exists_leaves hG ka kg H.ka.1 H.kc.1 ag H.u0 H.v0 H.uK H.uv H.au H.cv
  obtain ⟨U0, V0, xU, xV, UV⟩ := L.scaled H.u0 H.v0 H.xu H.xv H.uv
  obtain ⟨σ, τ, st, ey⟩ := in_leaves H.x0 U0 V0 xU xV UV H₂.x0 xy
  have kuv := L.kray H.u0 H.v0
  have hL := K_le_slope K t
  have hG' := gram_mono hL hG
  have kx := kray_of_two hG' H.x0 kuv.1 kuv.2 (differ_orth H.v0 H.uv) H.xu H.xv
  -- when `y` is known over a field that contains `K(t)`, all rays are
  have fin : ∀ M : Subfield ℝ, slopeField K t ≤ M → IsKRay M b y → ∀ p ∈ ({x, y, z, u, v, u₂, v₂, u₃, v₃} : Set E), IsKRay M b p := fun M hM ky => by
    have kz := kray_of_two (gram_mono hM hG') H₃.x0 (kray_mono hM kx) ky (differ_orth H₂.x0 xy) (sw xz) (sw yz)
    have l2 := h₂.leaves hG (hL.trans hM) ky
    have l3 := h₃.leaves hG (hL.trans hM) kz
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [kray_mono hM kx, ky, kz, kray_mono hM kuv.1, kray_mono hM kuv.2, l2.1, l2.2, l3.1, l3.2]
  -- the coefficients of the two quadratic equations
  set N := dotP hG U U with hN
  set W := dotP hG V V with hW
  set cu := dotP hG (cst kc) U with hcu
  set cv := dotP hG (cst kc) V with hcv
  set du := dotP hG (cst kd) U with hdu
  set dv := dotP hG (cst kd) V with hdv
  set eu := dotP hG (cst ke) U with heu
  set ev := dotP hG (cst ke) V with hev
  set fu := dotP hG (cst kf) U with hfu
  set fv := dotP hG (cst kf) V with hfv
  set cd : K[X] := C ⟨⟪c', d'⟫_ℝ, kc.inner hG kd⟩ with hcd
  set ef : K[X] := C ⟨⟪e', f'⟫_ℝ, ke.inner hG kf⟩ with hef
  have acd : aeval t cd = ⟪c', d'⟫_ℝ := by rw [hcd, aeval_C]; rfl
  have aef : aeval t ef = ⟪e', f'⟫_ℝ := by rw [hef, aeval_C]; rfl
  set P : K[X] := cu * du - cd * N with hP
  set Q : K[X] := cu * dv + cv * du with hQ
  set R : K[X] := cv * dv - cd * W with hR
  set P' : K[X] := N ^ 2 * (ev * fv - ef * W) with hP'
  set Q' : K[X] := -(N * W * (ev * fu + eu * fv)) with hQ'
  set R' : K[X] := W ^ 2 * (eu * fu - ef * N) with hR'
  have l1 : ∀ {g} (kg : KVec K b g) {P : Fin 3 → K[X]}, (∀ i, (P i).natDegree ≤ 1) → (dotP hG (cst kg) P).natDegree ≤ 1 := fun kg P hP =>
    (dotP_deg hG (m := 0) (n := 1) (fun i => (natDegree_C _).le) hP)
  have dN : N.natDegree ≤ 2 := dotP_deg hG L.degU L.degU
  have dW : W.natDegree ≤ 2 := dotP_deg hG L.degV L.degV
  have mm : ∀ {A B : K[X]} {m n k : ℕ}, A.natDegree ≤ m → B.natDegree ≤ n → m + n = k → (A * B).natDegree ≤ k := fun hA hB h => h ▸ natDegree_mul_le.trans (add_le_add hA hB)
  have ss : ∀ {A B : K[X]} {k : ℕ}, A.natDegree ≤ k → B.natDegree ≤ k → (A - B).natDegree ≤ k := fun hA hB => (natDegree_sub_le_of_le hA hB).trans (max_self _).le
  have cc : ∀ {A : K[X]} (r : K) {k : ℕ}, A.natDegree ≤ k → (C r * A).natDegree ≤ k := fun r k hA => mm (natDegree_C r).le hA (zero_add k)
  have pp : ∀ {A : K[X]} {m k : ℕ}, A.natDegree ≤ m → 2 * m = k → (A ^ 2).natDegree ≤ k := fun hA h => h ▸ natDegree_pow_le_of_le 2 hA
  have dP : P.natDegree ≤ 2 := ss (mm (l1 kc L.degU) (l1 kd L.degU) rfl) (cc _ dN)
  have dQ : Q.natDegree ≤ 2 := natDegree_add_le_of_degree_le (mm (l1 kc L.degU) (l1 kd L.degV) rfl) (mm (l1 kc L.degV) (l1 kd L.degU) rfl)
  have dR : R.natDegree ≤ 2 := ss (mm (l1 kc L.degV) (l1 kd L.degV) rfl) (cc _ dW)
  have dP' : P'.natDegree ≤ 6 := mm (pp dN rfl) (ss (mm (l1 ke L.degV) (l1 kf L.degV) rfl) (cc _ dW)) rfl
  have dQ' : Q'.natDegree ≤ 6 := by
    rw [hQ', natDegree_neg]
    exact mm (mm dN dW rfl) (natDegree_add_le_of_degree_le (mm (l1 ke L.degV) (l1 kf L.degU) rfl) (mm (l1 ke L.degU) (l1 kf L.degV) rfl)) rfl
  have dR' : R'.natDegree ≤ 6 := mm (pp dW rfl) (ss (mm (l1 ke L.degU) (l1 kf L.degU) rfl) (cc _ dN)) rfl
  -- the resultant
  have deg : ((P * R' - P' * R) ^ 2 - (P * Q' - P' * Q) * (Q * R' - Q' * R)).natDegree ≤ 16 :=
    ss (pp (ss (mm dP dR' rfl) (mm dP' dR rfl)) rfl) (mm (ss (mm dP dQ' rfl) (mm dP' dQ rfl)) (ss (mm dQ dR' rfl) (mm dQ' dR rfl)) rfl)
  have ne : (P * R' - P' * R) ^ 2 - (P * Q' - P' * Q) * (Q * R' - Q' * R) ≠ 0 := fun h0 => by
    have hd : N ∣ (cu * du * (W ^ 2 * (eu * fu))) ^ 2 := by
      have k1 : N ∣ P' := ⟨N * (ev * fv - ef * W), by rw [hP']; ring⟩
      have k2 : N ∣ Q' := ⟨-(W * (ev * fu + eu * fv)), by rw [hQ']; ring⟩
      have k3 : N ∣ (P * R') ^ 2 := by
        have : (P * R') ^ 2 = P' * (2 * P * R' * R - P' * R ^ 2) + (P * Q' - P' * Q) * (Q * R' - Q' * R) := by linear_combination h0
        rw [this]
        exact dvd_add (k1.mul_right _) ((dvd_sub (k2.mul_left _) (k1.mul_right _)).mul_right _)
      have k4 := L.prime.dvd_of_dvd_pow k3
      have : cu * du * (W ^ 2 * (eu * fu)) = P * R' + N * (cd * (W ^ 2 * (eu * fu)) + (cu * du - cd * N) * (W ^ 2 * ef)) := by rw [hP, hR']; ring
      rw [this]
      exact (dvd_add k4 (Dvd.intro _ rfl)).trans (dvd_pow_self _ two_ne_zero)
    have no : ∀ {g} (kg : KVec K b g), Differ a' g → ¬N ∣ dotP hG (cst kg) U := fun kg h hd => L.other kg h (L.small _ (l1 kg L.degU) hd)
    have hd := L.prime.dvd_of_dvd_pow hd
    rcases L.prime.dvd_or_dvd hd with hd | hd
    · exact (L.prime.dvd_or_dvd hd).elim (no kc ac) (no kd ad)
    rcases L.prime.dvd_or_dvd hd with hd | hd
    · exact L.square (L.prime.dvd_of_dvd_pow hd)
    · exact (L.prime.dvd_or_dvd hd).elim (no ke ae) (no kf af)
  -- the two equations at `t`
  have eN : aeval t N = ⟪pt b t U, pt b t U⟫_ℝ := dotP_at hG U U t
  have eW : aeval t W = ⟪pt b t V, pt b t V⟫_ℝ := dotP_at hG V V t
  have eq1 : σ ^ 2 * aeval t P + σ * τ * aeval t Q + τ ^ 2 * aeval t R = 0 := by
    have := conic H₂.x0 H₂.u0 H₂.v0 H₂.xu H₂.xv H₂.uv H₂.au H₂.cv
    rw [ey] at this
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, UV, sw UV] at this
    simp only [hP, hQ, hR, map_sub, map_add, map_mul, acd, eN, eW, hcu, hcv, hdu, hdv, dotP_at, cst_at]
    linear_combination this
  have eq2 : σ ^ 2 * aeval t P' + σ * τ * aeval t Q' + τ ^ 2 * aeval t R' = 0 := by
    have := conic H₃.x0 H₃.u0 H₃.v0 H₃.xu H₃.xv H₃.uv H₃.au H₃.cv
    have uu : ⟪pt b t U, pt b t U⟫_ℝ ≠ 0 := inner_self_ne_zero.2 U0
    have vv : ⟪pt b t V, pt b t V⟫_ℝ ≠ 0 := inner_self_ne_zero.2 V0
    -- `z` is on the line of `σ U² v - τ V² u`
    set z' := (σ * ⟪pt b t U, pt b t U⟫_ℝ) • pt b t V - (τ * ⟪pt b t V, pt b t V⟫_ℝ) • pt b t U with hz
    have z1 : ⟪z', x⟫_ℝ = 0 := by rw [hz, inner_sub_left, real_inner_smul_left, real_inner_smul_left, sw xU, sw xV]; ring
    have z2 : ⟪z', y⟫_ℝ = 0 := by
      rw [hz, ey]; simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, UV, sw UV]; ring
    obtain ⟨r, hr⟩ := parallel H.x0 (differ_orth H₂.x0 xy) H₃.x0 z1 z2 (sw xz) (sw yz)
    have key : ⟪e', z'⟫_ℝ * ⟪f', z'⟫_ℝ = ⟪e', f'⟫_ℝ * ⟪z', z'⟫_ℝ := by
      rw [hr]; simp only [real_inner_smul_left, real_inner_smul_right]; linear_combination r ^ 2 * this
    rw [hz] at key
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, UV, sw UV] at key
    simp only [hP', hQ', hR', map_neg, map_sub, map_add, map_mul, map_pow, aef, eN, eW, heu, hev, hfu, hfv, dotP_at, cst_at]
    linear_combination key
  have mem : ∀ F : K[X], aeval t F ∈ slopeField K t := fun F => by
    rw [aeval_eq_sum_range]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]; exact mul_mem (hL (F.coeff j).2) (pow_mem (t_mem_slope K t) j)
  by_cases prop : aeval t P * aeval t R' - aeval t P' * aeval t R = 0 ∧ aeval t P * aeval t Q' - aeval t P' * aeval t Q = 0 ∧
      aeval t Q * aeval t R' - aeval t Q' * aeval t R = 0
  · have root : RootOfDegree K 8 t := half_degree (F := P * R' - P' * R) (G := P * Q' - P' * Q) (H := Q * R' - Q' * R) (by simpa using prop.1)
      (by simpa using prop.2.1) (by simpa using prop.2.2) ne deg
    obtain ⟨M, m1, m2, m3, m4⟩ := next_axis hG hL h₂ kx (differ_kray H.x0 h₂.ka H.xK) xy
    exact within_trans hL (degree_le root).1 (degree_le root).2 ⟨M, m1, m2, m3, fin M m1 (m4 y (by simp))⟩
  · refine within_of_root (t := t) ⟨_, ne, deg, ?_⟩ (fin _ le_rfl ?_)
    · simp only [map_sub, map_mul, map_pow]
      exact res_of_common st eq1 eq2
    · have kU : ∀ {F : Fin 3 → K[X]}, KVec (slopeField K t) b (pt b t F) := fun {F} i => by
        rw [show b.repr (pt b t F) i = aeval t (F i) from repr_vec _ i]; exact mem _
      rcases common_rational (mem P) (mem Q) (mem R) (mem P') (mem Q') (mem R') eq1 eq2 prop with h | h | h
      · exact isKRay_iff.2 ⟨H₂.x0, _, kU (F := V), τ, by rw [ey, h, zero_smul, zero_add]⟩
      · exact isKRay_iff.2 ⟨H₂.x0, _, kU (F := U), σ, by rw [ey, h, zero_smul, add_zero]⟩
      · by_cases h0 : τ = 0
        · exact isKRay_iff.2 ⟨H₂.x0, _, kU (F := U), σ, by rw [ey, h0, zero_smul, add_zero]⟩
        · exact isKRay_iff.2 ⟨H₂.x0, _, (kU (F := U)).smul h |>.add (kU (F := V)), τ, by rw [ey, smul_add, smul_smul, mul_div_cancel₀ _ h0]⟩

end TwelveUnknown
