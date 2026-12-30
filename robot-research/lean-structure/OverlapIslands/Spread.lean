import OverlapIslands.Energy

/-!
# A set with a positive share is not one point

`spread`: in a set of directions with a share above `σ` there are finitely many unit vectors and weights
for which the test energy `∑∑ w w K` is smaller than `K(1)` by a fixed amount.  (Replaces section 4 of the text: no
integrals, no derivatives.)  Either two of the directions are far apart, or all are close together; then points are
added one by one, each away from the centre of gravity of the earlier ones.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh un norm_un)

lemma sh_zero : sh ({0} : Set E) = 0 := by
  have : TenBases.ballMeasure ({0} : Set E) = 0 := by
    unfold TenBases.ballMeasure
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
  unfold StarBases.sh Measure.real; rw [this]; simp

/-- `S` does not change when a vector is multiplied by a number `≠ 0`. -/
def Cone (S : Set E) : Prop := ∀ (r : ℝ) (p : E), r ≠ 0 → p ∈ S → r • p ∈ S

/-- Away from any given vector `c`. -/
lemma exists_away {S : Set E} (hS : Cone S) {σ : ℝ} (s0 : 0 < σ) (s1 : σ < 1) (h : σ < sh S) (c : E) :
    ∃ p ∈ S, ‖p‖ = 1 ∧ |⟪p, c⟫_ℝ| ≤ ‖c‖ * (1 - σ) := by
  by_contra hn
  push Not at hn
  have unit : ∀ p ∈ S, p ≠ 0 → ‖c‖ * (1 - σ) * ‖p‖ < |⟪p, c⟫_ℝ| := by
    intro p hp p0
    have n0 := norm_pos_iff.2 p0
    have := hn (‖p‖⁻¹ • p) (hS _ _ (inv_ne_zero n0.ne') hp) (norm_un p0)
    rw [inner_smul_left, abs_mul, conj_trivial, abs_inv, abs_norm, inv_mul_eq_div, lt_div_iff₀ n0] at this
    exact this
  by_cases c0 : c = 0
  · have : S ⊆ {0} := fun p hp => by
      by_contra p0
      have := unit p hp p0; rw [c0] at this; simp at this
    have := StarBases.sh_mono this; rw [sh_zero] at this; linarith
  · have n0 := norm_pos_iff.2 c0
    have : S ⊆ {0} ∪ {p | (1 - σ) ^ 2 * ‖p‖ ^ 2 < ⟪p, un c⟫_ℝ ^ 2} := fun p hp => by
      by_cases p0 : p = 0
      · exact Or.inl p0
      · right
        have := unit p hp p0
        have e : |⟪p, un c⟫_ℝ| = |⟪p, c⟫_ℝ| / ‖c‖ := by
          simp only [un, inner_smul_right, abs_mul, abs_inv, abs_norm]; field_simp
        have l : (1 - σ) * ‖p‖ < |⟪p, un c⟫_ℝ| := by rw [e, lt_div_iff₀ n0]; linarith
        show (1 - σ) ^ 2 * ‖p‖ ^ 2 < ⟪p, un c⟫_ℝ ^ 2
        rw [← mul_pow, ← sq_abs ⟪p, un c⟫_ℝ]
        exact pow_lt_pow_left₀ l (mul_nonneg (by linarith) (norm_nonneg _)) two_ne_zero
    have := (StarBases.sh_mono this).trans (StarBases.sh_union_le _ _)
    rw [sh_zero, StarBases.sh_cone _ (by nlinarith) (by nlinarith) _ (norm_un c0), Real.sqrt_sq (by linarith)] at this
    linarith

/-- `n` weighted members of `S` whose centre of gravity has length `≤ e`. -/
def Reach (S : Set E) (n : ℕ) (e : ℝ) : Prop :=
  ∃ (w : Fin n → ℝ) (p : Fin n → E), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, p k ∈ S) ∧ ‖∑ k, w k • p k‖ ≤ e

/-- One more point. -/
lemma Reach.step {S : Set E} {σ : ℝ} (s1 : σ < 1) (hS : ∀ c : E, ∃ p ∈ S, ‖p‖ = 1 ∧ ⟪p, c⟫_ℝ ≤ ‖c‖ * (1 - σ)) {n : ℕ} {e e' u : ℝ}
    (h : Reach S n e) (u0 : 0 ≤ u) (u1 : u ≤ 1) (he : 0 ≤ e')
    (hu : (1 - u) ^ 2 * e ^ 2 + 2 * u * (1 - u) * e * (1 - σ) + u ^ 2 ≤ e' ^ 2) : Reach S (n + 1) e' := by
  obtain ⟨w, p, h0, h1, h2, h3⟩ := h
  obtain ⟨q, q1, q2, q3⟩ := hS (∑ k, w k • p k)
  refine ⟨Fin.cons u fun k => (1 - u) * w k, Fin.cons q p, ?_, ?_, ?_, ?_⟩
  · intro k; refine Fin.cases u0 (fun k => mul_nonneg (by linarith) (h0 k)) k
  · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [← Finset.mul_sum, h1]; ring
  · intro k; exact Fin.cases q1 h2 k
  · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, mul_smul]
    rw [← Finset.smul_sum]
    set c := ∑ k, w k • p k
    have c0 := norm_nonneg c
    refine le_of_sq_le_sq ?_ he
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, q2, conj_trivial]
    simp only [Real.norm_eq_abs, mul_one, mul_pow, sq_abs]
    have a1 : (1 - u) ^ 2 * ‖c‖ ^ 2 ≤ (1 - u) ^ 2 * e ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 h3 2) (sq_nonneg _)
    have a2 : u * (1 - u) * ⟪q, c⟫_ℝ ≤ u * (1 - u) * (e * (1 - σ)) :=
      mul_le_mul_of_nonneg_left (q3.trans (mul_le_mul_of_nonneg_right h3 (by linarith))) (mul_nonneg u0 (by linarith))
    linarith

/-- The numbers of the spread argument: `K(1) - K ≥ A` for `c² ≤ ω/1000` and `K(1) - K ≥ κ (1 - c²)` for
`c² ≥ ω/1000`, in the units of `K`. -/
def Cert.sok (c : Cert) (K1 A κ ω : ℤ) : Bool :=
  decide (c.K.sum = K1) && decide (0 < ω) && decide (ω < 1000) &&
  pos 24 ω 1000 (add [K1 - A] (sm (-1) c.K)) &&
  pos 24 (1000 - ω) 1000 (add (add [K1] (sm (-1) (flip c.K))) [0, -κ])

lemma pe_one (c : List ℤ) : pe c 1 = c.sum := by
  induction c with
  | nil => simp
  | cons c cs ih => rw [pe_cons, ih, List.sum_cons]; push_cast; ring

/-- **Spread.** -/
theorem spread {c : Cert} {K1 A κ ω : ℤ} (hc : c.sok K1 A κ ω = true) (hκ : 0 ≤ κ) {S : Set E} (hS : Cone S)
    {σ : ℝ} (s0 : 0 < σ) (s1 : σ < 1) (h : σ < sh S) {z0 : ℝ} (z1 : 4 / 5 ≤ z0) (z2 : z0 ^ 2 ≤ ω / 1000) {n : ℕ} {e D : ℝ}
    (hr : ∀ S' : Set E, (∃ p ∈ S', ‖p‖ = 1) → (∀ c : E, ∃ p ∈ S', ‖p‖ = 1 ∧ ⟪p, c⟫_ℝ ≤ ‖c‖ * (1 - σ)) → Reach S' n e)
    (hA : D ≤ A / 2) (hE : D ≤ κ * (1 + z0) * (1 - e ^ 2)) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → E), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, p k ∈ S ∧ ‖p k‖ = 1) ∧
      ∑ k, ∑ l, w k * w l * pe c.K (⟪p k, p l⟫_ℝ ^ 2) ≤ K1 - D := by
  simp only [Cert.sok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨k1, o0⟩, o1⟩, h1⟩, h2⟩ := hc
  have kk : pe c.K 1 = K1 := by rw [pe_one, k1]
  have o0' : (0:ℝ) < ω := by exact_mod_cast o0
  have o1' : (ω:ℝ) < 1000 := by exact_mod_cast o1
  have far : ∀ w : ℝ, 0 ≤ w → w ≤ ω / 1000 → pe c.K w ≤ K1 - A := by
    intro w w0 w1
    have := pos_pe h1 o0 (by norm_num) w0 (by push_cast; exact w1)
    rw [add_pe, sm_pe] at this; simp only [pe_cons, pe_nil] at this; push_cast at this; linarith
  have near : ∀ w : ℝ, ω / 1000 ≤ w → w ≤ 1 → pe c.K w ≤ K1 - κ * (1 - w) := by
    intro w w0 w1
    have := pos_pe h2 (by omega) (by norm_num) (x := 1 - w) (by linarith) (by push_cast; linarith)
    rw [add_pe, add_pe, sm_pe, flip_pe, sub_sub_cancel] at this
    simp only [pe_cons, pe_nil] at this; push_cast at this; linarith
  by_cases hf : ∃ p ∈ S, ∃ q ∈ S, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p, q⟫_ℝ ^ 2 ≤ ω / 1000
  · obtain ⟨p, hp, q, hq, np, nq, hpq⟩ := hf
    refine ⟨2, fun _ => 1 / 2, ![p, q], fun _ => by norm_num, by norm_num, ?_, ?_⟩
    · intro k; fin_cases k; exacts [⟨hp, np⟩, ⟨hq, nq⟩]
    · have f := far _ (sq_nonneg _) hpq
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_self_eq_norm_sq, np, nq,
        real_inner_comm p q]
      rw [show ((1:ℝ) ^ 2) ^ 2 = 1 by norm_num, kk]
      rw [real_inner_comm] at f
      first | linarith | (rw [real_inner_comm] at f; linarith)
  · push Not at hf
    obtain ⟨p1, hp1, n1, -⟩ := exists_away hS s0 s1 h 0
    let S' : Set E := {p | p ∈ S ∧ ‖p‖ = 1 ∧ 0 < ⟪p, p1⟫_ℝ}
    have big : ∀ p ∈ S', z0 < ⟪p, p1⟫_ℝ := by
      rintro p ⟨hp, np, h0⟩
      have := hf p hp p1 hp1 np n1
      exact lt_of_pow_lt_pow_left₀ 2 h0.le (by linarith)
    have pair : ∀ p ∈ S', ∀ q ∈ S', z0 < ⟪p, q⟫_ℝ := by
      intro p hp q hq
      have b1 := big p hp
      have b2 := big q hq
      have h3 := hf p hp.1 q hq.1 hp.2.1 hq.2.1
      have pr := parallelogram_law_with_norm ℝ (p - p1) (q - p1)
      have m1 := mul_self_nonneg ‖p - p1 + (q - p1)‖
      have e1 := norm_sub_sq_real p p1
      have e2 := norm_sub_sq_real q p1
      have e3 := norm_sub_sq_real p q
      rw [hp.2.1, n1] at e1; rw [hq.2.1, n1] at e2; rw [hp.2.1, hq.2.1] at e3
      rw [show p - p1 - (q - p1) = p - q by abel] at pr
      have : 0 < ⟪p, q⟫_ℝ := by nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 this.le (by linarith)
    have away : ∀ c : E, ∃ p ∈ S', ‖p‖ = 1 ∧ ⟪p, c⟫_ℝ ≤ ‖c‖ * (1 - σ) := by
      intro c
      obtain ⟨p, hp, np, hpc⟩ := exists_away hS s0 s1 h c
      rcases lt_trichotomy ⟪p, p1⟫_ℝ 0 with g | g | g
      · refine ⟨-p, ⟨?_, by rw [norm_neg, np], by rw [inner_neg_left]; linarith⟩, by rw [norm_neg, np], ?_⟩
        · have := hS (-1) p (by norm_num) hp; simpa using this
        · rw [inner_neg_left]; linarith [neg_abs_le ⟪p, c⟫_ℝ]
      · have := hf p hp p1 hp1 np n1
        rw [g] at this; have : (0:ℝ) < ω / 1000 := by positivity
        linarith
      · exact ⟨p, ⟨hp, np, g⟩, np, (le_abs_self _).trans hpc⟩
    obtain ⟨w, p, w0, w1, hp, hc⟩ := hr S' ⟨p1, ⟨hp1, n1, by rw [real_inner_self_eq_norm_sq, n1]; norm_num⟩, n1⟩ away
    refine ⟨n, w, p, w0, w1, fun k => ⟨(hp k).1, (hp k).2.1⟩, ?_⟩
    have κ0 : (0:ℝ) ≤ κ := by exact_mod_cast hκ
    have t : ∀ k l, w k * w l * pe c.K (⟪p k, p l⟫_ℝ ^ 2) ≤
        w k * w l * (K1 - κ * (1 + z0)) + κ * (1 + z0) * (w k * w l * ⟪p k, p l⟫_ℝ) := by
      intro k l
      have b := pair _ (hp k) _ (hp l)
      have b1 := real_inner_le_norm (p k) (p l)
      rw [(hp k).2.1, (hp l).2.1, mul_one] at b1
      have f := near _ (hf _ (hp k).1 _ (hp l).1 (hp k).2.1 (hp l).2.1).le (by nlinarith)
      set z := ⟪p k, p l⟫_ℝ
      have g : (1 + z0) * (1 - z) ≤ 1 - z ^ 2 := by nlinarith
      have g' := mul_le_mul_of_nonneg_left g κ0
      have := mul_le_mul_of_nonneg_left (show pe c.K (z ^ 2) ≤ K1 - κ * (1 + z0) + κ * (1 + z0) * z by linarith)
        (mul_nonneg (w0 k) (w0 l))
      linarith
    refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => t k l).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, w1, mul_one, one_mul]
    have nn : ∑ k, ∑ l, w k * w l * ⟪p k, p l⟫_ℝ = ‖∑ k, w k • p k‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
    rw [nn]
    have c2 : ‖∑ k, w k • p k‖ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    have := mul_le_mul_of_nonneg_left c2 (mul_nonneg κ0 (by linarith : 0 ≤ 1 + z0))
    linarith

end OverlapIslands
