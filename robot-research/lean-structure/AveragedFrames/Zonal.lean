import AveragedFrames.Sphere

/-!
# Zonal kernels on the sphere, without spherical harmonics

`mean_turns`: turn `q` around `y` by the `N > n` multiples of `2π/N`; the mean of `P_n(p · Rq)` is `P_n(p · y) P_n(q · y)`.  No addition theorem is quoted: both sides are polynomials in `q · y` of degree
at most `n` orthogonal to all lower ones.
`zonal`: `∫ φ(q · y) P_n(q · p) dq = (∫ φ(q · z) P_n(q · z) dq) P_n(y · p)` for bounded measurable `φ`.
`reproducing`: `∫ P_m(x · q) P_n(q · p) dq` is 0 for `m ≠ n` and `P_n(x · p)/(2n+1)` for `m = n`.
`multiplier`: the mean over the group of `P_n(gu · q) h(gw)` is `P_n(u · w) ∫ P_n(p · q) h(p) dp`.
-/

open MeasureTheory Set Polynomial
open scoped InnerProductSpace
open TriangleRules
open FrameCover (U3)
open ManyInOneCap (turn mom)

namespace AveragedFrames

/-- `P_n(p · q)` on the sphere. -/
noncomputable def P (n : ℕ) (p q : S2) : ℝ := L n (dot p q)

lemma P_comm (n : ℕ) (p q : S2) : P n p q = P n q p := by unfold P; rw [dot_comm]
lemma P_self (n : ℕ) (p : S2) : P n p p = 1 := by unfold P; rw [dot_self, L_at_one]
lemma L_cont (n : ℕ) : Continuous (L n) := (lp n).continuous
lemma P_cont (n : ℕ) : Continuous fun z : S2 × S2 => P n z.1 z.2 := (L_cont n).comp dot_cont
@[fun_prop] lemma P_cont_left (n : ℕ) (q : S2) : Continuous fun p => P n p q := (L_cont n).comp (dot_cont_left q)
@[fun_prop] lemma P_cont_right (n : ℕ) (p : S2) : Continuous fun q => P n p q := (L_cont n).comp (dot_cont_right p)
lemma P_act (n : ℕ) (g : U3) (p q : S2) : P n (act g p) (act g q) = P n p q := by unfold P; rw [dot_act]

/-! ### Turns -/

section turns
variable (b : OrthonormalBasis (Fin 3) ℝ E) {ω : ℂ} {N : ℕ}

/-- The turn by `ω^k` around `b 0`. -/
noncomputable def tn (hω : ‖ω‖ = 1) (k : ℕ) : U3 := ofIso (turn b (z := ω ^ k) (by rw [norm_pow, hω, one_pow]))

lemma dot_tn_axis (hω : ‖ω‖ = 1) (k : ℕ) {y : S2} (hy : b 0 = y) (q : S2) : dot (act (tn b hω k) q) y = dot q y := by
  unfold dot tn; rw [act_ofIso, ← hy, ManyInOneCap.turn_axis]

/-- **The mean of a polynomial over the turns** is a polynomial in `q · y`, of the same degree. -/
lemma mean_poly (hN : IsPrimitiveRoot ω N) (hω : ‖ω‖ = 1) {y : S2} (hy : b 0 = y) (p : S2) (f : ℝ[X]) (hf : f.natDegree < N) :
    ∃ g : ℝ[X], g.natDegree ≤ f.natDegree ∧ ∀ q : S2, ∑ k ∈ Finset.range N, f.eval (dot p (act (tn b hω k) q)) = N * g.eval (dot q y) := by
  let s := dot p y
  let M : ℕ → ℝ[X] := fun j => if Even j then C ((j.choose (j / 2) : ℝ) / 2 ^ j) * (C (1 - s ^ 2) * (1 - X ^ 2)) ^ (j / 2) else 0
  have Md : ∀ j, (M j).natDegree ≤ j := fun j => by
    simp only [M]
    split_ifs with h
    · refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
      have : (C (1 - s ^ 2) * (1 - X ^ 2) : ℝ[X]).natDegree ≤ 2 := by
        refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_); simp
      calc j / 2 * _ ≤ j / 2 * 2 := Nat.mul_le_mul_left _ this
        _ ≤ j := Nat.div_mul_le_self j 2
    · simp
  have Me : ∀ j t, (M j).eval t = mom ((1 - s ^ 2) * (1 - t ^ 2)) j := fun j t => by
    simp only [M, mom]; split_ifs <;> simp
  let G : ℕ → ℝ[X] := fun i => ∑ j ∈ Finset.range (i + 1), M j * (C s * X) ^ (i - j) * C (i.choose j : ℝ)
  have Gd : ∀ i, (G i).natDegree ≤ i := fun i => by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 : ((C s * X : ℝ[X]) ^ (i - j)).natDegree ≤ i - j := by
      refine natDegree_pow_le.trans ?_
      have : (C s * X : ℝ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      calc _ ≤ (i - j) * 1 := Nat.mul_le_mul_left _ this
        _ = _ := mul_one _
    have := Md j; omega
  refine ⟨∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * G i, ?_, fun q => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans ((Gd i).trans ?_)
    have := Finset.mem_range.1 hi; omega
  · obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟨⟪(p : E), b 1⟫_ℝ * ⟪(q : E), b 1⟫_ℝ + ⟪(p : E), b 2⟫_ℝ * ⟪(q : E), b 2⟫_ℝ,
        ⟪(p : E), b 1⟫_ℝ * ⟪(q : E), b 2⟫_ℝ - ⟪(p : E), b 2⟫_ℝ * ⟪(q : E), b 1⟫_ℝ⟩ := ⟨_, rfl⟩
    have cp := ManyInOneCap.norm_coords b (p : E)
    have cq := ManyInOneCap.norm_coords b (q : E)
    rw [p.norm] at cp
    rw [q.norm] at cq
    have nw : Complex.normSq w = (1 - s ^ 2) * (1 - dot q y ^ 2) := by
      rw [hw, Complex.normSq_apply]
      simp only [s, dot, ← hy]
      have e1 : 1 - ⟪(p : E), b 0⟫_ℝ ^ 2 = ⟪(p : E), b 1⟫_ℝ ^ 2 + ⟪(p : E), b 2⟫_ℝ ^ 2 := by linarith
      have e2 : 1 - ⟪(q : E), b 0⟫_ℝ ^ 2 = ⟪(q : E), b 1⟫_ℝ ^ 2 + ⟪(q : E), b 2⟫_ℝ ^ 2 := by linarith
      rw [e1, e2]; ring
    have e : ∀ k, dot p (act (tn b hω k) q) = s * dot q y + (w * ω ^ k).re := fun k => by
      unfold dot tn
      rw [act_ofIso, ManyInOneCap.inner_turn, ← hw]
      simp only [s, dot, ← hy]
    have ev : ∀ t : ℝ, f.eval t = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * t ^ i := fun t => eval_eq_sum_range t
    simp only [e, ev]
    rw [Finset.sum_comm, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [← Finset.mul_sum, ManyInOneCap.mean_pow hN hω _ w (by omega), nw, eval_mul, eval_C, eval_finsetSum]
    simp only [eval_mul, Me, eval_pow, eval_C, eval_X]
    ring

end turns

lemma exists_root (n : ℕ) : ∃ (N : ℕ) (ω : ℂ), n < N ∧ IsPrimitiveRoot ω N ∧ ‖ω‖ = 1 :=
  ⟨n + 1, Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)), by omega, Complex.isPrimitiveRoot_exp _ (by omega),
    (Complex.isPrimitiveRoot_exp _ (by omega)).norm'_eq_one (by omega)⟩

/-- **Turning under the integral**: if `F` depends on `q · y` only and `f` is a polynomial, then `∫ F(q) f(q · p) dq = ∫ F(q) g(q · y) dq` with a polynomial `g` of no larger degree. -/
lemma turn_int {f : ℝ[X]} (p y : S2) : ∃ g : ℝ[X], g.natDegree ≤ f.natDegree ∧
    ∀ φ : ℝ → ℝ, BM (fun q => φ (dot q y)) → ∫ q, φ (dot q y) * f.eval (dot q p) ∂sg = ∫ q, φ (dot q y) * g.eval (dot q y) ∂sg := by
  obtain ⟨b, hb⟩ := TenBases.exists_basis (y : E) y.norm
  obtain ⟨N, ω, hN, hr, h1⟩ := exists_root f.natDegree
  obtain ⟨g, gd, hg⟩ := mean_poly b hr h1 hb p f hN
  refine ⟨g, gd, fun φ hφ => ?_⟩
  have bf : BM fun q => f.eval (dot q p) := BM.of_cont (f.continuous.comp (dot_cont_left p))
  have k0 : ∀ k, ∫ q, φ (dot q y) * f.eval (dot p (act (tn b h1 k) q)) ∂sg = ∫ q, φ (dot q y) * f.eval (dot q p) ∂sg := fun k => by
    have := int_sg_act (hφ.mul bf).meas (tn b h1 k)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce; rw [dot_tn_axis b h1 k hb, dot_comm p]
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine mul_left_cancel₀ N0 ?_
  have int : ∀ k ∈ Finset.range N, Integrable (fun q => φ (dot q y) * f.eval (dot p (act (tn b h1 k) q))) sg := fun k _ =>
    (hφ.mul (BM.of_cont (f.continuous.comp ((dot_cont_right p).comp (act_cont_right _))))).int _
  have s := integral_finsetSum (Finset.range N) int
  simp only [k0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, hg] at s
  rw [← s, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by beta_reduce; ring)

/-- `P_n(· · p)` is orthogonal to lower powers of `· · y`. -/
lemma P_orth {n k : ℕ} (hk : k < n) (p y : S2) : ∫ q, dot q y ^ k * P n q p ∂sg = 0 := by
  obtain ⟨g, gd, h⟩ := turn_int (f := X ^ k) y p
  have := h (L n) (BM.of_cont ((L_cont n).comp (dot_cont_left p)))
  simp only [eval_pow, eval_X] at this
  have e : ∫ q, dot q y ^ k * P n q p ∂sg = ∫ q, L n (dot q p) * dot q y ^ k ∂sg :=
    integral_congr_ae (Filter.Eventually.of_forall fun q => mul_comm _ _)
  rw [e, this]
  have := law_poly (lp n * g) p
  simp only [eval_mul] at this
  exact this.trans (mean_lp_mul (gd.trans_lt (by rw [natDegree_X_pow]; exact hk)))

/-- **The mean over the turns.** -/
theorem mean_turns (b : OrthonormalBasis (Fin 3) ℝ E) {ω : ℂ} {N n : ℕ} (hN : IsPrimitiveRoot ω N) (hω : ‖ω‖ = 1) (hn : n < N) {y : S2} (hy : b 0 = y) (p q : S2) :
    ∑ k ∈ Finset.range N, P n p (act (tn b hω k) q) = N * (P n p y * P n q y) := by
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  obtain ⟨g, gd, hg⟩ := mean_poly b hN hω hy p (lp n) ((deg_le n).trans_lt hn)
  have fixy : ∀ k, act (tn b hω k) y = y := fun k => Subtype.ext (by unfold tn; rw [act_ofIso, ← hy, ManyInOneCap.turn_basis]; rfl)
  have g1 : g.eval 1 = P n p y := by
    have := hg y
    rw [dot_self] at this
    simp only [fixy, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact (mul_left_cancel₀ N0 this).symm
  have orth : ∀ k < n, mean (g * X ^ k) = 0 := fun k hk => by
    refine mul_left_cancel₀ N0 ?_
    rw [← law_poly (g * X ^ k) y, ← integral_const_mul, mul_zero]
    have e : ∀ q, (N : ℝ) * (g * X ^ k).eval (dot q y) = ∑ j ∈ Finset.range N, dot q y ^ k * P n p (act (tn b hω j) q) := fun q => by
      rw [← Finset.mul_sum, show ∑ j ∈ Finset.range N, P n p (act (tn b hω j) q) = N * g.eval (dot q y) from hg q, eval_mul, eval_pow, eval_X]; ring
    simp only [e]
    have bj : ∀ j, BM fun q => dot q y ^ k * P n p (act (tn b hω j) q) := fun j =>
      BM.of_cont (((dot_cont_left y).pow k).mul ((P_cont_right n p).comp (act_cont_right _)))
    rw [integral_finsetSum _ fun j _ => (bj j).int _]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := int_sg_act (f := fun q => dot q y ^ k * P n p q) (by fun_prop) (tn b hω j)
    simp only [dot_tn_axis b hω j hy] at h
    rw [h]
    simp only [P_comm n p]
    exact P_orth hk p y
  have := eq_smul_lp (gd.trans (deg_le n)) orth
  rw [show ∑ k ∈ Finset.range N, P n p (act (tn b hω k) q) = N * g.eval (dot q y) from hg q, this, eval_mul, eval_C, g1]; rfl

/-- **Zonal functions are multiplied by a number** (Funk and Hecke). -/
theorem zonal (n : ℕ) {φ : ℝ → ℝ} {y : S2} (hφ : BM fun q => φ (dot q y)) (p : S2) :
    ∫ q, φ (dot q y) * P n q p ∂sg = (∫ q, φ (dot q y) * P n q y ∂sg) * P n y p := by
  obtain ⟨b, hb⟩ := TenBases.exists_basis (y : E) y.norm
  obtain ⟨N, ω, hN, hr, h1⟩ := exists_root n
  have k0 : ∀ k, ∫ q, φ (dot q y) * P n p (act (tn b h1 k) q) ∂sg = ∫ q, φ (dot q y) * P n q p ∂sg := fun k => by
    have := int_sg_act (hφ.mul (BM.of_cont (P_cont_left n p))).meas (tn b h1 k)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce; rw [dot_tn_axis b h1 k hb, P_comm n p]
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine mul_left_cancel₀ N0 ?_
  have bk : ∀ k, BM fun q => φ (dot q y) * P n p (act (tn b h1 k) q) := fun k =>
    hφ.mul (BM.of_cont ((P_cont_right n p).comp (act_cont_right (tn b h1 k))))
  have s := integral_finsetSum (Finset.range N) fun k _ => (bk k).int sg
  simp only [k0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, mean_turns b hr h1 hN hb] at s
  rw [← s, ← integral_mul_const, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by beta_reduce; rw [P_comm n p y]; ring)

/-- **The kernels reproduce.** -/
theorem reproducing (m n : ℕ) (x p : S2) : ∫ q, P m x q * P n q p ∂sg = if m = n then P n x p / (2 * n + 1) else 0 := by
  have h := zonal n (φ := L m) (y := x) (BM.of_cont ((L_cont m).comp (dot_cont_left x))) p
  have e : ∫ q, P m x q * P n q p ∂sg = ∫ q, L m (dot q x) * P n q p ∂sg :=
    integral_congr_ae (Filter.Eventually.of_forall fun q => by beta_reduce; rw [P_comm m]; rfl)
  have l := law_poly (lp m * lp n) x
  simp only [eval_mul] at l
  have l : ∫ q, L m (dot q x) * P n q x ∂sg = mean (lp m * lp n) := l
  rw [e, h, l]
  split_ifs with hmn
  · subst hmn; rw [mean_sq]; ring
  · rcases lt_or_gt_of_ne hmn with h | h
    · rw [mul_comm (lp m), mean_lp_mul ((deg_le m).trans_lt h), zero_mul]
    · rw [mean_lp_mul ((deg_le n).trans_lt h), zero_mul]

/-- **The mean over the group.** -/
theorem multiplier (n : ℕ) {h : S2 → ℝ} (hh : BM h) (u w q : S2) :
    ∫ g, P n (act g u) q * h (act g w) ∂nu = P n u w * ∫ p, P n p q * h p ∂sg := by
  obtain ⟨b, hb⟩ := TenBases.exists_basis (w : E) w.norm
  obtain ⟨N, ω, hN, hr, h1⟩ := exists_root n
  have fixw : ∀ k, act (tn b h1 k) w = w := fun k => Subtype.ext (by unfold tn; rw [act_ofIso, ← hb, ManyInOneCap.turn_basis]; rfl)
  have bh : BM fun g => h (act g w) := hh.comp (act_cont w).measurable
  have k0 : ∀ k, ∫ g, P n (act g (act (tn b h1 k) u)) q * h (act g w) ∂nu = ∫ g, P n (act g u) q * h (act g w) ∂nu := fun k => by
    rw [← int_nu_right (f := fun g => P n (act g u) q * h (act g w)) (tn b h1 k)]
    simp only [act_mul, fixw]
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine mul_left_cancel₀ N0 ?_
  have bk : ∀ k, BM fun g => P n (act g (act (tn b h1 k) u)) q * h (act g w) := fun k =>
    (BM.of_cont ((P_cont_left n q).comp (act_cont (act (tn b h1 k) u)))).mul bh
  have s := integral_finsetSum (Finset.range N) fun k _ => (bk k).int nu
  -- `P_n(g R u · q) = P_n(g⁻¹ q · R u)`
  have inv : ∀ g : U3, ∀ v : S2, P n (act g v) q = P n (act g⁻¹ q) v := fun g v => by
    rw [← P_act n g⁻¹ (act g v) q, ← act_mul, inv_mul_cancel, act_one, P_comm]
  simp only [k0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul] at s
  simp only [inv, mean_turns b hr h1 hN hb] at s
  simp only [inv]
  rw [← s, ← int_act (f := fun p => P n p q * h p) ((P_cont_left n q).measurable.mul hh.meas) w, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => by beta_reduce; rw [inv]; ring)

end AveragedFrames
