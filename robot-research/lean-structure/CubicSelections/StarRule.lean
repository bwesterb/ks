import CubicSelections.Potential
import CubicSelections.Trig

/-!
# The three-leaf star: a selection for every one of the three points (067h)

With `A = 2 cos φ`, a ray is scaled so that `t = sin η`; the threshold is `sin (φ + η)` and the
potential is `∑ pᵢ log |fᵢ - sin (φ + η)| - log sin φ - η cot φ`.  The pair rule is the inequality between
the arithmetic and the geometric mean, and the tangent of `sin` at `φ`.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics Real

namespace CubicSelections

variable {C : E → E → E → ℝ} {p : Fin 3 → ℝ} {e : Fin 3 → E} {τ : E} {A φ : ℝ} {o : Fin 3}

/-- Admissible representatives at the point `o`. -/
def StarN (p : Fin 3 → ℝ) (e : Fin 3 → E) (τ : E) (φ : ℝ) (o : Fin 3) (a : E) (ψ : ℝ) : Prop :=
  ∃ η : ℝ, -π < η ∧ η < π ∧ ⟪τ, a⟫_ℝ = sin η ∧ sin (φ + η) < ⟪e o, a⟫_ℝ ∧
    (∀ i, i ≠ o → ⟪e i, a⟫_ℝ < sin (φ + η)) ∧
    ψ = ∑ i, p i * log |⟪e i, a⟫_ℝ - sin (φ + η)| - log (sin φ) - cos φ / sin φ * η

/-- The geometric mean is at most the arithmetic mean. -/
theorem mean_log {q : Fin 3 → ℝ} (hp : CubicCurve.IsWeight p) (hq : ∀ i, 0 < q i) :
    0 < ∑ i, p i * q i ∧ ∑ i, p i * log (q i) ≤ log (∑ i, p i * q i) ∧
      (∑ i, p i * log (q i) = log (∑ i, p i * q i) → ∀ i, q i = ∑ i, p i * q i) := by
  set M := ∑ i, p i * q i with hM
  have M0 : 0 < M := Finset.sum_pos (fun i _ => mul_pos (hp.pos i) (hq i)) Finset.univ_nonempty
  have s : ∑ i, p i * (q i / M - 1 - log (q i / M)) = log M - ∑ i, p i * log (q i) := by
    have : ∀ i, p i * (q i / M - 1 - log (q i / M)) = (p i * q i) / M - p i + p i * log M - p i * log (q i) := by
      intro i; rw [log_div (hq i).ne' M0.ne']; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hp.sum_one]
    rw [← hM, div_self M0.ne']; ring
  have nn : ∀ i ∈ Finset.univ, 0 ≤ p i * (q i / M - 1 - log (q i / M)) := fun i _ =>
    mul_nonneg (hp.pos i).le (by linarith [log_le_sub_one_of_pos (div_pos (hq i) M0)])
  refine ⟨M0, by linarith [Finset.sum_nonneg nn], fun h i => ?_⟩
  rw [h, sub_self, Finset.sum_eq_zero_iff_of_nonneg nn] at s
  have := (mul_eq_zero.1 (s i (Finset.mem_univ i))).resolve_left (hp.pos i).ne'
  by_contra hn
  have ne : q i / M ≠ 1 := fun h => hn (by rwa [div_eq_one_iff_eq M0.ne'] at h)
  linarith [log_lt_sub_one_of_pos (div_pos (hq i) M0) ne]

/-- The three points. -/
theorem others (o : Fin 3) : ∃ j k : Fin 3, j ≠ o ∧ k ≠ o ∧ j ≠ k ∧ (∀ i, i = o ∨ i = j ∨ i = k) ∧
    ∀ f : Fin 3 → ℝ, ∑ i, f i = f o + f j + f k := by
  fin_cases o
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; rfl⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide, fun f => by
      rw [Fin.sum_univ_three]; change _ = f 1 + f 0 + f 2; ring⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, fun f => by
      rw [Fin.sum_univ_three]; change _ = f 2 + f 0 + f 1; ring⟩

theorem star_ext (h : Star C p e τ A) {x y : E} (hi : ∀ i, ⟪e i, x⟫_ℝ = ⟪e i, y⟫_ℝ) (ht : ⟪τ, x⟫_ℝ = ⟪τ, y⟫_ℝ) : x = y := by
  have := h.isometry (x - y) (x - y)
  simp only [inner_sub_right, hi, ht, sub_self, mul_zero, Finset.sum_const_zero, add_zero] at this
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (by simp only [inner_sub_right]; exact this.symm))

/-- The vector with given coordinates. -/
theorem star_vector (h : Star C p e τ A) {g : Fin 3 → ℝ} (u : ℝ) (hg : ∑ i, p i * g i = 0) :
    ∃ y : E, (∀ i, ⟪e i, y⟫_ℝ = g i) ∧ ⟪τ, y⟫_ℝ = u := by
  refine ⟨∑ i, (p i * g i) • e i + u • τ, fun i => ?_, ?_⟩
  · have m := h.mean_zero (e i)
    have g1 := h.gram
    have t := h.gram_tau i
    obtain ⟨j, k, ji, ki, jk, -, sum⟩ := others i
    rw [sum] at m hg
    rw [inner_add_right, inner_sum, sum, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, t, g1 i j ji.symm, g1 i k ki.symm]
    rw [g1 j i ji, g1 k i ki] at m
    have w := h.weight.sum_one
    rw [sum] at w
    linear_combination g i * m + g i * w - hg
  · rw [inner_add_right, inner_sum, inner_smul_right, h.tau, mul_one, Finset.sum_eq_zero, zero_add]
    intro i _
    rw [inner_smul_right, real_inner_comm, h.gram_tau, mul_zero]

/-- A root between the largest and the second value. -/
theorem exists_root {f0 f1 f2 w0 w1 w2 : ℝ} (h1 : f1 ≤ f2) (h2 : f2 < f0) (k0 : 0 < w0)
    (k1 : 0 ≤ w1) (k2 : 0 < w2) : ∃ b, f2 < b ∧ b < f0 ∧ w0 / (b - f0) + w1 / (b - f1) + w2 / (b - f2) = 0 := by
  suffices ∃ b, f2 < b ∧ b < f0 ∧ w0 * ((b - f1) * (b - f2)) + w1 * ((b - f0) * (b - f2)) + w2 * ((b - f0) * (b - f1)) = 0 by
    obtain ⟨b, b1, b2, hb⟩ := this
    have n0 : b - f0 ≠ 0 := by linarith
    have n1 : b - f1 ≠ 0 := by linarith
    have n2 : b - f2 ≠ 0 := by linarith
    refine ⟨b, b1, b2, ?_⟩
    field_simp
    linear_combination hb
  rcases h1.eq_or_lt with q | q
  · subst q
    have W : 0 < w0 + w1 + w2 := by linarith
    refine ⟨(w0 * f1 + (w1 + w2) * f0) / (w0 + w1 + w2), ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ W]; nlinarith [mul_pos k2 (sub_pos.2 h2), mul_nonneg k1 (sub_pos.2 h2).le]
    · rw [div_lt_iff₀ W]; nlinarith [mul_pos k0 (sub_pos.2 h2)]
    · field_simp; ring
  · have hc : ContinuousOn (fun b : ℝ => w0 * ((b - f1) * (b - f2)) + w1 * ((b - f0) * (b - f2)) +
        w2 * ((b - f0) * (b - f1))) (Set.Icc f2 f0) := by fun_prop
    have l : w0 * ((f2 - f1) * (f2 - f2)) + w1 * ((f2 - f0) * (f2 - f2)) + w2 * ((f2 - f0) * (f2 - f1)) < 0 := by
      have := mul_pos k2 (mul_pos (sub_pos.2 h2) (sub_pos.2 q)); nlinarith
    have r : 0 < w0 * ((f0 - f1) * (f0 - f2)) + w1 * ((f0 - f0) * (f0 - f2)) + w2 * ((f0 - f0) * (f0 - f1)) := by
      have := mul_pos k0 (mul_pos (sub_pos.2 (q.trans h2)) (sub_pos.2 h2)); nlinarith
    obtain ⟨b, hb, e⟩ := intermediate_value_Ioo h2.le hc ⟨l, r⟩
    exact ⟨b, hb.1, hb.2, e⟩

section
variable (h : Star C p e τ A) (h0 : 0 < φ) (h1 : φ < π)
include h h0 h1

/-- Two admissible representatives whose potentials do not add up to a negative number have a
nonnegative inner product, and it is 0 only for partners. -/
theorem star_pair {a b : E} {η ζ : ℝ} (a0 : -π < η) (a1 : η < π) (b0 : -π < ζ) (b1 : ζ < π)
    (ta : ⟪τ, a⟫_ℝ = sin η) (tb : ⟪τ, b⟫_ℝ = sin ζ)
    (ao : sin (φ + η) < ⟪e o, a⟫_ℝ) (ai : ∀ i, i ≠ o → ⟪e i, a⟫_ℝ < sin (φ + η))
    (bo : sin (φ + ζ) < ⟪e o, b⟫_ℝ) (bi : ∀ i, i ≠ o → ⟪e i, b⟫_ℝ < sin (φ + ζ))
    (hs : 0 ≤ (∑ i, p i * log |⟪e i, a⟫_ℝ - sin (φ + η)| - log (sin φ) - cos φ / sin φ * η) +
      (∑ i, p i * log |⟪e i, b⟫_ℝ - sin (φ + ζ)| - log (sin φ) - cos φ / sin φ * ζ))
    (hab : ⟪a, b⟫_ℝ ≤ 0) :
    ⟪a, b⟫_ℝ = 0 ∧ (∑ i, p i * log |⟪e i, a⟫_ℝ - sin (φ + η)| - log (sin φ) - cos φ / sin φ * η) +
      (∑ i, p i * log |⟪e i, b⟫_ℝ - sin (φ + ζ)| - log (sin φ) - cos φ / sin φ * ζ) = 0 ∧ ζ = -η ∧
      ∀ i, (⟪e i, a⟫_ℝ - sin (φ + η)) * (⟪e i, b⟫_ℝ - sin (φ + ζ)) = sin φ ^ 2 := by
  have s0 := sin_pos_of_pos_of_lt_pi h0 h1
  set q : Fin 3 → ℝ := fun i => (⟪e i, a⟫_ℝ - sin (φ + η)) * (⟪e i, b⟫_ℝ - sin (φ + ζ)) with hq
  have q0 : ∀ i, 0 < q i := by
    intro i
    by_cases hi : i = o
    · subst hi; exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith [ai i hi]) (by linarith [bi i hi])
  obtain ⟨M0, le, eq⟩ := mean_log h.weight q0
  have ma := h.mean_zero a
  have mb := h.mean_zero b
  have mw := h.weight.sum_one
  have is := h.isometry a b
  rw [ta, tb] at is
  have M : ∑ i, p i * q i = ⟪a, b⟫_ℝ + sin φ * sin (φ + (η + ζ)) := by
    rw [← sin_product, ← is]
    simp only [hq, Fin.sum_univ_three] at ma mb mw ⊢
    linear_combination -(sin (φ + ζ)) * ma - sin (φ + η) * mb + sin (φ + η) * sin (φ + ζ) * mw
  have sp : 0 < sin (φ + (η + ζ)) := by
    have : 0 < sin φ * sin (φ + (η + ζ)) := by linarith
    exact (mul_pos_iff_of_pos_left s0).1 this
  -- the two angles
  have rg : 0 < sin (φ + η) ∨ 0 < sin (φ + ζ) ∨ sin η * sin ζ < 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨n1, n2, n3⟩ := hn
    obtain ⟨j, k, jo, ko, jk, -, sum⟩ := others o
    have fj := (ai j jo).trans_le n1
    have fk := (ai k ko).trans_le n1
    have gj := (bi j jo).trans_le n2
    have gk := (bi k ko).trans_le n2
    have po := h.weight.pos o
    have pj := h.weight.pos j
    have pk := h.weight.pos k
    rw [sum] at ma mb is
    have fo : 0 < ⟪e o, a⟫_ℝ := by
      have := mul_neg_of_pos_of_neg pj fj
      have := mul_neg_of_pos_of_neg pk fk
      exact (mul_pos_iff_of_pos_left po).1 (by linarith)
    have go : 0 < ⟪e o, b⟫_ℝ := by
      have := mul_neg_of_pos_of_neg pj gj
      have := mul_neg_of_pos_of_neg pk gk
      exact (mul_pos_iff_of_pos_left po).1 (by linarith)
    have := mul_pos po (mul_pos fo go)
    have := mul_pos pj (mul_pos_of_neg_of_neg fj gj)
    have := mul_pos pk (mul_pos_of_neg_of_neg fk gk)
    linarith
  obtain ⟨r0, r1⟩ := range_of_angles h0 h1 a0 a1 b0 b1 sp rg
  obtain ⟨l1, l2⟩ := log_sin_le h0 h1 r0 r1 sp
  have ls : log (sin φ * sin (φ + (η + ζ))) = log (sin (φ + (η + ζ)) / sin φ) + 2 * log (sin φ) := by
    rw [log_mul s0.ne' sp.ne', log_div sp.ne' s0.ne']; ring
  have mono : log (∑ i, p i * q i) ≤ log (sin φ * sin (φ + (η + ζ))) := log_le_log M0 (by linarith)
  have sum : (∑ i, p i * log |⟪e i, a⟫_ℝ - sin (φ + η)| - log (sin φ) - cos φ / sin φ * η) +
      (∑ i, p i * log |⟪e i, b⟫_ℝ - sin (φ + ζ)| - log (sin φ) - cos φ / sin φ * ζ) =
      ∑ i, p i * log (q i) - 2 * log (sin φ) - cos φ / sin φ * (η + ζ) := by
    have : ∀ i, p i * log (q i) = p i * log |⟪e i, a⟫_ℝ - sin (φ + η)| + p i * log |⟪e i, b⟫_ℝ - sin (φ + ζ)| := by
      intro i
      rw [log_abs, log_abs, ← mul_add, ← log_mul (left_ne_zero_of_mul (q0 i).ne') (right_ne_zero_of_mul (q0 i).ne')]
    simp only [this, Finset.sum_add_distrib]; ring
  rw [sum] at hs ⊢
  have z := l2 (by linarith)
  have eM : ∑ i, p i * q i = sin φ * sin (φ + (η + ζ)) :=
    log_injOn_pos (Set.mem_Ioi.2 M0) (Set.mem_Ioi.2 (mul_pos s0 sp)) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, fun i => ?_⟩
  have := eq (by linarith) i
  rw [eM, z, add_zero] at this
  rw [← sq] at this
  exact this

theorem star_potential : IsPotential (StarN p e τ φ o) := by
  refine ⟨?_, ?_⟩
  · rintro a b ψ χ ⟨η, a0, a1, ta, ao, ai, rfl⟩ ⟨ζ, b0, b1, tb, bo, bi, rfl⟩ hs
    have key := star_pair h h0 h1 a0 a1 b0 b1 ta tb ao ai bo bi hs
    refine ⟨?_, fun q => (key q.le).2.1⟩
    by_contra hn
    push Not at hn
    exact hn.ne (key hn.le).1
  · rintro a b b' ⟨η, a0, a1, ta, ao, ai, ea⟩ ⟨ζ, b0, b1, tb, bo, bi, eb⟩ ⟨ξ, c0, c1, tc, co, ci, ec⟩ hb hc
    obtain ⟨-, -, z1, q1⟩ := star_pair h h0 h1 a0 a1 b0 b1 ta tb ao ai bo bi (by rw [← ea, ← eb, add_zero]) hb.le
    obtain ⟨-, -, z2, q2⟩ := star_pair h h0 h1 a0 a1 c0 c1 ta tc ao ai co ci (by rw [← ea, ← ec, add_zero]) hc.le
    subst z1 z2
    refine star_ext h (fun i => ?_) (by rw [tb, tc])
    have n : ⟪e i, a⟫_ℝ - sin (φ + η) ≠ 0 := by
      by_cases hi : i = o
      · subst hi; linarith
      · linarith [ai i hi]
    have := mul_left_cancel₀ n ((q1 i).trans (q2 i).symm)
    linarith

end

end CubicSelections
