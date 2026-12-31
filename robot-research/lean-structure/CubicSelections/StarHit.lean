import CubicSelections.StarRule

/-!
# Every zero frame of the star is hit

A frame always has a member with a strict extreme at `o` (no use of the cubic).  If it is not inside the
small segment, the threshold gives a perpendicular partner, and the partner is a member of the zero frame.
No generic frames, no limits.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics Real

namespace CubicSelections

variable {C : E → E → E → ℝ} {p : Fin 3 → ℝ} {e : Fin 3 → E} {τ : E} {A φ : ℝ} {o : Fin 3}

/-- The trilinear form `E(fgh) + A t u v`. -/
noncomputable def triple (p : Fin 3 → ℝ) (e : Fin 3 → E) (τ : E) (A : ℝ) (x y z : E) : ℝ :=
  ∑ i, p i * (⟪e i, x⟫_ℝ * ⟪e i, y⟫_ℝ * ⟪e i, z⟫_ℝ) + A * (⟪τ, x⟫_ℝ * ⟪τ, y⟫_ℝ * ⟪τ, z⟫_ℝ)

theorem onb_ext (v : OrthonormalBasis (Fin 3) ℝ E) {x y : E} (h : ∀ i, ⟪v i, x⟫_ℝ = ⟪v i, y⟫_ℝ) : x = y := by
  rw [exp3 v x, exp3 v y, h, h, h]

/-- An admissible ray outside the segment has a partner. -/
theorem star_partner (h : Star C p e τ A) (h0 : 0 < φ) (h1 : φ < π) (hA : A = 2 * cos φ) {x : E}
    (hx : ∀ i, i ≠ o → ⟪e i, x⟫_ℝ < ⟪e o, x⟫_ℝ) (hs : ⟪τ, x⟫_ℝ = 0 → ∃ i, i ≠ o ∧ 0 < ⟪e i, x⟫_ℝ) :
    ∃ r η : ℝ, 0 < r ∧ -π < η ∧ η < π ∧ ⟪τ, r • x⟫_ℝ = sin η ∧ sin (φ + η) < ⟪e o, r • x⟫_ℝ ∧
      (∀ i, i ≠ o → ⟪e i, r • x⟫_ℝ < sin (φ + η)) ∧ ∑ i, p i * (⟪e i, r • x⟫_ℝ - sin (φ + η))⁻¹ * sin φ ^ 2 = -sin (φ - η) := by
  have s0 := sin_pos_of_pos_of_lt_pi h0 h1
  have mx := h.mean_zero x
  have w1 := h.weight.sum_one
  set t := ⟪τ, x⟫_ℝ with ht
  set P : ℝ → ℝ := fun f => (f - cos φ * t) ^ 2 + sin φ ^ 2 * t ^ 2 with hP
  have P0 : ∀ f, 0 ≤ P f := fun f => by positivity
  have P1 : ∀ f, (t = 0 → 0 < f) → 0 < P f := by
    intro f hf
    by_cases t0 : t = 0
    · have := pow_pos (hf t0) 2; simp only [hP, t0]; linarith
    · have : 0 < sin φ ^ 2 * t ^ 2 := mul_pos (pow_pos s0 2) (by have t0' : t ≠ 0 := t0; positivity)
      have := sq_nonneg (f - cos φ * t)
      simp only [hP]; linarith
  -- the two other points, the larger value last
  obtain ⟨j, k, jo, ko, jk, all, sum, le⟩ : ∃ j k : Fin 3, j ≠ o ∧ k ≠ o ∧ j ≠ k ∧ (∀ i, i = o ∨ i = j ∨ i = k) ∧
      (∀ f : Fin 3 → ℝ, ∑ i, f i = f o + f j + f k) ∧ ⟪e j, x⟫_ℝ ≤ ⟪e k, x⟫_ℝ := by
    obtain ⟨j, k, jo, ko, jk, all, sum⟩ := others o
    rcases le_total ⟪e j, x⟫_ℝ ⟪e k, x⟫_ℝ with l | l
    · exact ⟨j, k, jo, ko, jk, all, sum, l⟩
    · exact ⟨k, j, ko, jo, jk.symm, fun i => by rcases all i with h | h | h <;> simp [h],
        fun f => by rw [sum]; ring, l⟩
  have kpos : t = 0 → 0 < ⟪e k, x⟫_ℝ := by
    intro t0
    obtain ⟨i, hi, hi'⟩ := hs t0
    rcases all i with q | q | q
    · exact absurd q hi
    · rw [q] at hi'; linarith
    · rw [q] at hi'; exact hi'
  have opos : t = 0 → 0 < ⟪e o, x⟫_ℝ := fun t0 => (kpos t0).trans (hx k ko)
  obtain ⟨b, b1, b2, root⟩ := exists_root (w0 := p o * P ⟪e o, x⟫_ℝ) (w1 := p j * P ⟪e j, x⟫_ℝ) (w2 := p k * P ⟪e k, x⟫_ℝ)
    le (hx k ko) (mul_pos (h.weight.pos o) (P1 _ opos)) (mul_nonneg (h.weight.pos j).le (P0 _))
    (mul_pos (h.weight.pos k) (P1 _ kpos))
  obtain ⟨r, η, r0, a0, a1, rb, rt⟩ := polar (b := b) (t := t) h0 h1 fun t0 => (kpos t0).trans b1
  have lt : ∀ i, i ≠ o → ⟪e i, x⟫_ℝ < b := by
    intro i hi
    rcases all i with q | q | q
    · exact absurd q hi
    · rw [q]; linarith
    · rw [q]; exact b1
  refine ⟨r, η, r0, a0, a1, by rw [inner_smul_right, rt], by rw [inner_smul_right, ← rb]; exact mul_lt_mul_of_pos_left b2 r0,
    fun i hi => by rw [inner_smul_right, ← rb]; exact mul_lt_mul_of_pos_left (lt i hi) r0, ?_⟩
  have ne : ∀ i, b - ⟪e i, x⟫_ℝ ≠ 0 := by
    intro i
    by_cases hi : i = o
    · rw [hi]; linarith
    · linarith [lt i hi]
  -- long division
  have div : ∑ i, p i * (b - ⟪e i, x⟫_ℝ)⁻¹ * P b = b - A * t := by
    have e1 : ∀ i, p i * (b - ⟪e i, x⟫_ℝ)⁻¹ * P b =
        p i * P ⟪e i, x⟫_ℝ / (b - ⟪e i, x⟫_ℝ) + (p i * (b - A * t) + p i * ⟪e i, x⟫_ℝ) := by
      intro i
      have := ne i
      field_simp
      simp only [hP, hA]; ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.sum_mul, w1, mx]
    rw [sum, root]; ring
  have Pb : r ^ 2 * P b = sin φ ^ 2 := by
    have k1 := sin_sq_add_cos_sq φ
    have k2 := sin_sq_add_cos_sq η
    have : r ^ 2 * P b = (r * b - cos φ * (r * t)) ^ 2 + sin φ ^ 2 * (r * t) ^ 2 := by simp only [hP]; ring
    rw [this, rb, rt, sin_add]
    linear_combination sin φ ^ 2 * k2
  have e2 : ∀ i, p i * (⟪e i, r • x⟫_ℝ - sin (φ + η))⁻¹ * sin φ ^ 2 = -r * (p i * (b - ⟪e i, x⟫_ℝ)⁻¹ * P b) := by
    intro i
    have n := ne i
    have n' : ⟪e i, r • x⟫_ℝ - sin (φ + η) = -(r * (b - ⟪e i, x⟫_ℝ)) := by rw [inner_smul_right, ← rb]; ring
    rw [n', ← Pb]
    field_simp
  simp only [e2, ← Finset.mul_sum, div]
  rw [← (two_sums φ η).2, ← rb, ← rt, hA]; ring

/-- **Every zero frame is hit.** -/
theorem star_hit (h : Star C p e τ A) (h0 : 0 < φ) (h1 : φ < π) (hA : A = 2 * cos φ)
    (v : OrthonormalBasis (Fin 3) ℝ E) (hz : triple p e τ A (v 0) (v 1) (v 2) = 0) : Hit (StarN p e τ φ o) v := by
  have s0 := sin_pos_of_pos_of_lt_pi h0 h1
  have w1 := h.weight.sum_one
  obtain ⟨j, k, jo, ko, jk, all, sum⟩ := others o
  -- a member with its extreme at `o`
  obtain ⟨a, s, s1, hj, hk⟩ : ∃ a, ∃ s : ℝ, s ≠ 0 ∧ ⟪e j, s • v a⟫_ℝ < ⟪e o, s • v a⟫_ℝ ∧ ⟪e k, s • v a⟫_ℝ < ⟪e o, s • v a⟫_ℝ := by
    have g : 0 < ⟪e o - e j, e o - e k⟫_ℝ := by
      have := real_inner_self_nonneg (x := e o)
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h.gram o k ko.symm, h.gram j o jo, h.gram j k jk]
      linarith
    rw [← v.sum_inner_mul_inner] at g
    obtain ⟨a, ha⟩ : ∃ a, 0 < ⟪e o - e j, v a⟫_ℝ * ⟪v a, e o - e k⟫_ℝ := by
      by_contra hn
      push Not at hn
      linarith [Finset.sum_nonpos fun a (_ : a ∈ Finset.univ) => hn a]
    rw [real_inner_comm (e o - e k) (v a)] at ha
    refine ⟨a, ⟪e o - e j, v a⟫_ℝ, left_ne_zero_of_mul ha.ne', ?_, ?_⟩
    · have q := mul_self_pos.2 (left_ne_zero_of_mul ha.ne')
      nth_rw 2 [inner_sub_left] at q
      rw [inner_smul_right, inner_smul_right]; linarith
    · have q := ha
      nth_rw 2 [inner_sub_left] at q
      rw [inner_smul_right, inner_smul_right]; linarith
  set x := s • v a with hx
  have mx := h.mean_zero x
  have hlt : ∀ i, i ≠ o → ⟪e i, x⟫_ℝ < ⟪e o, x⟫_ℝ := by
    intro i hi
    rcases all i with q | q | q
    · exact absurd q hi
    · rw [q]; exact hj
    · rw [q]; exact hk
  have po := h.weight.pos o
  have pj := h.weight.pos j
  have pk := h.weight.pos k
  have fo : 0 < ⟪e o, x⟫_ℝ := by
    rw [sum] at mx w1
    have := mul_lt_mul_of_pos_left hj pj
    have := mul_lt_mul_of_pos_left hk pk
    have : ⟪e o, x⟫_ℝ = (p o + p j + p k) * ⟪e o, x⟫_ℝ := by rw [w1, one_mul]
    linarith
  by_cases seg : ⟪τ, x⟫_ℝ = 0 ∧ ∀ i, i ≠ o → ⟪e i, x⟫_ℝ ≤ 0
  · -- the segment is inside
    obtain ⟨t0, hle⟩ := seg
    set r := 3 * sin φ / ⟪e o, x⟫_ℝ with hr
    have r0 : 0 < r := by positivity
    have ro : r * ⟪e o, x⟫_ℝ = 3 * sin φ := by rw [hr]; field_simp
    refine Or.inl ⟨a, r * s, _, mul_ne_zero r0.ne' s1, ?_, 0, by linarith [pi_pos], pi_pos, ?_, ?_, ?_, rfl⟩
    · rw [mul_smul, ← hx, mul_zero, sub_zero, add_zero]
      have : ∑ i, p i * log |⟪e i, r • x⟫_ℝ - sin φ| - log (sin φ) = ∑ i, p i * (log |⟪e i, r • x⟫_ℝ - sin φ| - log (sin φ)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w1]; ring
      rw [this]
      refine Finset.sum_pos' (fun i _ => mul_nonneg (h.weight.pos i).le ?_) ⟨o, Finset.mem_univ o, mul_pos po ?_⟩
      · rw [sub_nonneg, inner_smul_right]
        refine log_le_log s0 ?_
        by_cases hi : i = o
        · rw [hi, ro, abs_of_pos (by linarith)]; linarith
        · have := mul_nonpos_of_nonneg_of_nonpos r0.le (hle i hi)
          rw [abs_of_neg (by linarith)]; linarith
      · rw [sub_pos, inner_smul_right, ro]
        refine log_lt_log s0 ?_
        rw [abs_of_pos (by linarith)]; linarith
    · rw [mul_smul, ← hx, inner_smul_right, t0]; simp
    · rw [mul_smul, ← hx, inner_smul_right, ro, add_zero]; linarith
    · intro i hi
      have := mul_nonpos_of_nonneg_of_nonpos r0.le (hle i hi)
      rw [mul_smul, ← hx, inner_smul_right, add_zero]; linarith
  -- the partner
  obtain ⟨r, η, r0, a0, a1, tx, xo, xi, root⟩ := star_partner h h0 h1 hA hlt fun t0 => by
    by_contra hn
    push Not at hn
    exact seg ⟨t0, hn⟩
  have rs : r * s ≠ 0 := mul_ne_zero r0.ne' s1
  have ex : r • x = (r * s) • v a := by rw [hx, smul_smul]
  rw [ex] at tx xo root
  simp only [ex] at xi
  set y := (r * s) • v a with hy
  have my := h.mean_zero y
  set B := sin (φ + η) with hB
  set B' := sin (φ - η) with hB'
  obtain ⟨id1, id2⟩ := two_sums φ η
  rw [← hB, ← hB'] at id1 id2
  have id3 : A * sin η ^ 2 = B * sin η - B' * sin η := by rw [← id2, hA]; ring
  set X : Fin 3 → ℝ := fun i => (⟪e i, y⟫_ℝ - B)⁻¹ with hX
  have ne : ∀ i, ⟪e i, y⟫_ℝ - B ≠ 0 := by
    intro i
    by_cases hi : i = o
    · rw [hi]; linarith
    · linarith [xi i hi]
  have eX : ∀ i, (⟪e i, y⟫_ℝ - B) * X i = 1 := fun i => mul_inv_cancel₀ (ne i)
  have root' : sin φ ^ 2 * ∑ i, p i * X i = -B' := by
    rw [← root, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨z, zi, zt⟩ := star_vector h (g := fun i => B' + sin φ ^ 2 * X i) (-sin η) (by
    have : ∀ i, p i * (B' + sin φ ^ 2 * X i) = p i * B' + sin φ ^ 2 * (p i * X i) := fun i => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, w1, root']; ring)
  have pr : ∀ i, (⟪e i, y⟫_ℝ - B) * (⟪e i, z⟫_ℝ - B') = sin φ ^ 2 := fun i => by
    rw [zi]; linear_combination sin φ ^ 2 * eX i
  have mz := h.mean_zero z
  -- multiplication by `y` on `z`
  have mult : ∀ w, triple p e τ A y z w = B' * ⟪y, w⟫_ℝ + B * ⟪z, w⟫_ℝ := by
    intro w
    have mw := h.mean_zero w
    rw [← h.isometry y w, ← h.isometry z w, triple, tx, zt]
    simp only [Fin.sum_univ_three] at mw ⊢
    linear_combination (p 0 * ⟪e 0, w⟫_ℝ) * pr 0 + (p 1 * ⟪e 1, w⟫_ℝ) * pr 1 + (p 2 * ⟪e 2, w⟫_ℝ) * pr 2
      + (sin φ ^ 2 - B * B') * mw - ⟪τ, w⟫_ℝ * id3
  have yz : ⟪y, z⟫_ℝ = 0 := by
    rw [← h.isometry y z, tx, zt]
    simp only [Fin.sum_univ_three] at my mz w1 ⊢
    linear_combination p 0 * pr 0 + p 1 * pr 1 + p 2 * pr 2 + B' * my + B * mz - B * B' * w1 + sin φ ^ 2 * w1 - id1
  have zo : 0 < ⟪e o, z⟫_ℝ - B' := by
    have := pr o
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (sub_pos.2 xo).le (neg_nonneg.2 hn), pow_pos s0 2]
  have zi' : ∀ i, i ≠ o → ⟪e i, z⟫_ℝ < B' := by
    intro i hi
    have := pr i
    have := xi i hi
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (sub_pos.2 this).le (sub_nonneg.2 hn), pow_pos s0 2]
  have z0 : z ≠ 0 := by
    rintro rfl
    simp only [inner_zero_right] at zo zi'
    linarith [zi' j jo]
  -- the two other members
  obtain ⟨b, d, ba, da, bd, tri, -⟩ := others a
  have oa : ∀ i, i ≠ a → ⟪v i, z⟫_ℝ * 0 = 0 ∧ ⟪y, v i⟫_ℝ = 0 := fun i hi =>
    ⟨mul_zero _, by rw [hy, inner_smul_left, onb_ne v (Ne.symm hi), mul_zero]⟩
  have za : ⟪v a, z⟫_ℝ = 0 := by
    rw [hy, inner_smul_left] at yz
    exact (mul_eq_zero.1 yz).resolve_left (by simpa using rs)
  have zexp : z = ⟪v b, z⟫_ℝ • v b + ⟪v d, z⟫_ℝ • v d := by
    refine onb_ext v fun i => ?_
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    rcases tri i with q | q | q
    · subst q; rw [za, onb_ne v ba.symm, onb_ne v da.symm]; ring
    · subst q; rw [onb_self, onb_ne v bd]; ring
    · subst q; rw [onb_self, onb_ne v bd.symm]; ring
  suffices H : ⟪v b, z⟫_ℝ = 0 ∨ ⟪v d, z⟫_ℝ = 0 by
    -- the partner is a member
    have fin : ∀ i, i ≠ a → ∀ c : ℝ, z = c • v i → Hit (StarN p e τ φ o) v := by
      intro i hi c hc
      have c0 : c ≠ 0 := by rintro rfl; exact z0 (by rw [hc, zero_smul])
      refine Or.inr ⟨a, i, hi.symm, r * s, c, _, _, rs, c0, ⟨η, a0, a1, tx, xo, xi, rfl⟩,
        ⟨-η, by linarith, by linarith, by rw [← hc, zt, sin_neg], ?_, ?_, rfl⟩, ?_⟩
      · rw [← hc, ← sub_eq_add_neg]; linarith
      · intro i hi; rw [← hc, ← sub_eq_add_neg]; exact zi' i hi
      · rw [← hc, ← sub_eq_add_neg, ← hB, ← hB']
        have : ∑ i, p i * log |⟪e i, y⟫_ℝ - B| + ∑ i, p i * log |⟪e i, z⟫_ℝ - B'| = 2 * log (sin φ) := by
          rw [← Finset.sum_add_distrib]
          have : ∀ i, p i * log |⟪e i, y⟫_ℝ - B| + p i * log |⟪e i, z⟫_ℝ - B'| = p i * (2 * log (sin φ)) := by
            intro i
            have n : (⟪e i, y⟫_ℝ - B) * (⟪e i, z⟫_ℝ - B') ≠ 0 := by rw [pr]; positivity
            rw [log_abs, log_abs, ← mul_add, ← log_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n), pr, log_pow]
            norm_num
          simp only [this, ← Finset.sum_mul, w1, one_mul]
        linear_combination this
    rcases H with q | q
    · exact fin d da _ (by rw [q, zero_smul, zero_add] at zexp; exact zexp)
    · exact fin b ba _ (by rw [q, zero_smul, add_zero] at zexp; exact zexp)
  by_contra hn
  push Not at hn
  obtain ⟨nb, nd⟩ := hn
  -- then `y` is special, with eigenvalue `B`
  have zero : triple p e τ A y (v b) (v d) = 0 := by
    have : triple p e τ A y (v b) (v d) = (r * s) * triple p e τ A (v 0) (v 1) (v 2) := by
      simp only [triple, hy, inner_smul_right, Fin.sum_univ_three]
      revert ba da bd
      clear * -
      revert a b d
      intro a b d
      fin_cases a <;> fin_cases b <;> fin_cases d <;> intro h1 h2 h3 <;> first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact absurd rfl h3
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)
    rw [this, hz, mul_zero]
  have lin : ∀ (c c' : ℝ) (w w' q : E), triple p e τ A y (c • w + c' • w') q = c * triple p e τ A y w q + c' * triple p e τ A y w' q := by
    intro c c' w w' q
    simp only [triple, inner_add_right, inner_smul_right, Fin.sum_univ_three]; ring
  have sym : ∀ w q, triple p e τ A y w q = triple p e τ A y q w := by
    intro w q; simp only [triple, Fin.sum_univ_three]; ring
  have eb : triple p e τ A y (v b) (v b) = B := by
    have := mult (v b)
    rw [zexp, lin, sym (v d), zero, (oa b ba).2, inner_add_left, inner_smul_left, inner_smul_left, onb_self, onb_ne v bd.symm] at this
    simp only [conj_trivial] at this
    apply mul_left_cancel₀ nb; linarith
  have ed : triple p e τ A y (v d) (v d) = B := by
    have := mult (v d)
    rw [zexp, lin, zero, (oa d da).2, inner_add_left, inner_smul_left, inner_smul_left, onb_self, onb_ne v bd] at this
    simp only [conj_trivial] at this
    apply mul_left_cancel₀ nd; linarith
  -- a vector perpendicular to both
  set w := ⟪v d, z⟫_ℝ • v b + (-⟪v b, z⟫_ℝ) • v d with hw
  have wb : ⟪v b, w⟫_ℝ = ⟪v d, z⟫_ℝ := by rw [hw, inner_add_right, inner_smul_right, inner_smul_right, onb_self, onb_ne v bd]; ring
  have wd : ⟪v d, w⟫_ℝ = -⟪v b, z⟫_ℝ := by rw [hw, inner_add_right, inner_smul_right, inner_smul_right, onb_self, onb_ne v bd.symm]; ring
  have wa : ⟪v a, w⟫_ℝ = 0 := by rw [hw, inner_add_right, inner_smul_right, inner_smul_right, onb_ne v ba.symm, onb_ne v da.symm]; ring
  have w0 : w ≠ 0 := by intro q; rw [q, inner_zero_right] at wb; exact nd wb.symm
  have yw : ⟪y, w⟫_ℝ = 0 := by rw [hy, inner_smul_left, wa, mul_zero]
  have zw : ⟪z, w⟫_ℝ = 0 := by
    rw [zexp, inner_add_left, inner_smul_left, inner_smul_left, wb, wd]; simp only [conj_trivial]; ring
  have mw := h.mean_zero w
  -- `y w - B w` is a combination of 1 and `y`
  set l : ℝ := triple p e τ A y w (v a) / (r * s) with hl
  have all' : ∀ q, triple p e τ A y w q = B * ⟪w, q⟫_ℝ + l * ⟪y, q⟫_ℝ := by
    have on : ∀ i, triple p e τ A y w (v i) = B * ⟪w, v i⟫_ℝ + l * ⟪y, v i⟫_ℝ := by
      intro i
      rcases tri i with q | q | q
      · subst q
        rw [real_inner_comm, wa, hy, inner_smul_left, onb_self]
        simp only [conj_trivial]; rw [hl]; field_simp; ring
      · subst q
        rw [real_inner_comm, wb, (oa i ba).2, hw, lin, sym (v d), zero, eb]; ring
      · subst q
        rw [real_inner_comm, wd, (oa i da).2, hw, lin, zero, ed]; ring
    intro q
    have lin2 : ∀ (c0 c1 c2 : ℝ) (q0 q1 q2 : E), triple p e τ A y w (c0 • q0 + c1 • q1 + c2 • q2) =
        c0 * triple p e τ A y w q0 + c1 * triple p e τ A y w q1 + c2 * triple p e τ A y w q2 := by
      intros; simp only [triple, inner_add_right, inner_smul_right, Fin.sum_univ_three]; ring
    rw [exp3 v q, lin2, on 0, on 1, on 2]
    simp only [inner_add_right, inner_smul_right]; ring
  set κ : ℝ := ∑ i, p i * (⟪e i, y⟫_ℝ * ⟪e i, w⟫_ℝ) with hκ
  have κt : κ = -(sin η * ⟪τ, w⟫_ℝ) := by
    have := h.isometry y w
    rw [yw, tx] at this; linarith
  obtain ⟨H, Hi, Ht⟩ := star_vector h (g := fun i => ⟪e i, y⟫_ℝ * ⟪e i, w⟫_ℝ - B * ⟪e i, w⟫_ℝ - κ - l * ⟪e i, y⟫_ℝ)
    (A * sin η * ⟪τ, w⟫_ℝ - B * ⟪τ, w⟫_ℝ - l * sin η) (by
      simp only [Fin.sum_univ_three] at hκ mw my w1 ⊢
      linear_combination -hκ - B * mw - l * my - κ * w1)
  have H0 : H = 0 := by
    have q := all' H
    have mH := h.mean_zero H
    rw [← h.isometry w H, ← h.isometry y H, triple, tx] at q
    have s2 := h.isometry H H
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    rw [← s2]
    have e1 : ∀ i, p i * (⟪e i, H⟫_ℝ * ⟪e i, H⟫_ℝ) =
        p i * ((⟪e i, y⟫_ℝ * ⟪e i, w⟫_ℝ - B * ⟪e i, w⟫_ℝ - κ - l * ⟪e i, y⟫_ℝ) * ⟪e i, H⟫_ℝ) := fun i => by
      nth_rw 1 [Hi i]
    have e2 : ⟪τ, H⟫_ℝ * ⟪τ, H⟫_ℝ = (A * sin η * ⟪τ, w⟫_ℝ - B * ⟪τ, w⟫_ℝ - l * sin η) * ⟪τ, H⟫_ℝ := by
      nth_rw 1 [Ht]
    simp only [e1, e2, Fin.sum_univ_three] at q mH ⊢
    linear_combination q - κ * mH
  have hi : ∀ i, (⟪e i, y⟫_ℝ - B) * ⟪e i, w⟫_ℝ = κ + l * ⟪e i, y⟫_ℝ := fun i => by
    have := Hi i
    rw [H0, inner_zero_right] at this
    linarith
  have ht : B' * ⟪τ, w⟫_ℝ + l * sin η = 0 := by
    rw [H0, inner_zero_right] at Ht
    rw [← id2, hA.symm]
    linear_combination Ht
  -- `B' w = l z`
  have par : B' • w = l • z := by
    refine star_ext h (fun i => ?_) ?_
    · rw [inner_smul_right, inner_smul_right]
      apply mul_left_cancel₀ (ne i)
      linear_combination B' * hi i - l * pr i + B' * κt - sin η * ht + l * id1
    · rw [inner_smul_right, inner_smul_right, zt]; linarith
  have l0 : l = 0 := by
    have : ⟪z, B' • w⟫_ℝ = ⟪z, l • z⟫_ℝ := by rw [par]
    rw [inner_smul_right, inner_smul_right, zw, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (fun q => z0 (inner_self_eq_zero.1 q))
  by_cases B0 : B' = 0
  · have sη : sin η ≠ 0 := by
      intro q
      rw [B0, q] at id1
      have := pow_pos s0 2
      linarith
    have par2 : (sin η ^ 2) • w = κ • z := by
      refine star_ext h (fun i => ?_) ?_
      · rw [inner_smul_right, inner_smul_right]
        apply mul_left_cancel₀ (ne i)
        have k1 := hi i
        have k2 := pr i
        rw [l0] at k1
        rw [B0] at k2 id1
        linear_combination sin η ^ 2 * k1 - κ * k2 + κ * id1
      · rw [inner_smul_right, inner_smul_right, zt, κt]; ring
    have κ0 : κ = 0 := by
      have : ⟪z, (sin η ^ 2) • w⟫_ℝ = ⟪z, κ • z⟫_ℝ := by rw [par2]
      rw [inner_smul_right, inner_smul_right, zw, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (fun q => z0 (inner_self_eq_zero.1 q))
    rw [κ0, zero_smul] at par2
    exact (smul_eq_zero.1 par2).elim (fun q => sη (pow_eq_zero_iff two_ne_zero |>.1 q)) w0
  · rw [l0, zero_smul] at par
    exact (smul_eq_zero.1 par).elim B0 w0

/-- A selection for each of the three points. -/
theorem star_selection (hC : IsCubic C) (h : Star C p e τ A) (h0 : 0 < φ) (h1 : φ < π) (hA : A = 2 * cos φ) (o : Fin 3) :
    IsSelection C (Sel (StarN p e τ φ o)) ∧ Coherent (Sel (StarN p e τ φ o)) := by
  refine (star_potential h h0 h1).selection hC fun v hv => star_hit h h0 h1 hA v ?_
  obtain ⟨k, k0, hk⟩ := h.cubic
  rw [hk _ _ _ (onb_frame v)] at hv
  exact (mul_eq_zero.1 hv).resolve_left k0

end CubicSelections
