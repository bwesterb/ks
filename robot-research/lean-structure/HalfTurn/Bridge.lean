import HalfTurn.Loop
import FrameRings.Space

/-! # From three axes in space to words of turns -/

open scoped InnerProductSpace
open Real Quaternion TriangleRules BowTies FrameRings

set_option linter.unusedSimpArgs false

namespace HalfTurn

/-- Three unit vectors at right angles. -/
structure Unit3 (b : Fin 3 → E) : Prop where
  one : ∀ i, ⟪b i, b i⟫_ℝ = 1
  orth : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0

theorem Unit3.isAxes {b : Fin 3 → E} (h : Unit3 b) : IsAxes b :=
  ⟨fun i h0 => by have := h.one i; rw [h0, inner_zero_left] at this; exact zero_ne_one this, h.orth⟩

/-- The axis `i` of the frame `q`, when the first axes are `b`. -/
noncomputable def ax (b : Fin 3 → E) (q : ℍ[ℝ]) (i : Fin 3) : E :=
  match i with
  | 0 => (q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2) • b 0 + (2 * (q.imI * q.imJ + q.re * q.imK)) • b 1 +
      (2 * (q.imI * q.imK - q.re * q.imJ)) • b 2
  | 1 => (2 * (q.imI * q.imJ - q.re * q.imK)) • b 0 + (q.re ^ 2 + q.imJ ^ 2 - q.imI ^ 2 - q.imK ^ 2) • b 1 +
      (2 * (q.imJ * q.imK + q.re * q.imI)) • b 2
  | 2 => (2 * (q.imI * q.imK + q.re * q.imJ)) • b 0 + (2 * (q.imJ * q.imK - q.re * q.imI)) • b 1 +
      (q.re ^ 2 + q.imK ^ 2 - q.imI ^ 2 - q.imJ ^ 2) • b 2

variable {b : Fin 3 → E} {q : ℍ[ℝ]}

theorem inner_comb (hb : Unit3 b) (a₀ a₁ a₂ c₀ c₁ c₂ : ℝ) :
    ⟪a₀ • b 0 + a₁ • b 1 + a₂ • b 2, c₀ • b 0 + c₁ • b 1 + c₂ • b 2⟫_ℝ = a₀ * c₀ + a₁ * c₁ + a₂ * c₂ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hb.one,
    hb.orth 0 1 (by decide), hb.orth 0 2 (by decide), hb.orth 1 2 (by decide), hb.orth 1 0 (by decide),
    hb.orth 2 0 (by decide), hb.orth 2 1 (by decide)]
  ring

theorem ax_unit3 (hb : Unit3 b) (hq : normSq q = 1) : Unit3 (ax b q) := by
  rw [normSq_def'] at hq
  constructor
  · intro i
    fin_cases i <;> simp only [ax, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> rw [inner_comb hb] <;>
      linear_combination (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 + 1) * hq
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [ax, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; rw [inner_comb hb]; ring)

theorem ax_one (b : Fin 3 → E) (i : Fin 3) : ax b 1 i = b i := by
  fin_cases i <;> simp [ax]

/-- A turn keeps the axis `i` and turns the two others by the angle `t`. -/
theorem ax_turn (b : Fin 3 → E) (q : ℍ[ℝ]) (i : Fin 3) (t : ℝ) : ax b (q * turn i t) i = ax b q i ∧
    ax b (q * turn i t) (i + 1) = cos t • ax b q (i + 1) + sin t • ax b q (i + 2) ∧
    ax b (q * turn i t) (i + 2) = cos t • ax b q (i + 2) - sin t • ax b q (i + 1) := by
  obtain ⟨c, s, o⟩ := half_sq t
  rw [c, s]
  have key : ∀ (a₀ a₁ a₂ c₀ c₁ c₂ : ℝ), a₀ = c₀ → a₁ = c₁ → a₂ = c₂ →
      a₀ • b 0 + a₁ • b 1 + a₂ • b 2 = c₀ • b 0 + c₁ • b 1 + c₂ • b 2 := by rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  have comb : ∀ (p r a₀ a₁ a₂ c₀ c₁ c₂ : ℝ), p • (a₀ • b 0 + a₁ • b 1 + a₂ • b 2) + r • (c₀ • b 0 + c₁ • b 1 + c₂ • b 2) =
      (p * a₀ + r * c₀) • b 0 + (p * a₁ + r * c₁) • b 1 + (p * a₂ + r * c₂) • b 2 := by intros; module
  have comb' : ∀ (p r a₀ a₁ a₂ c₀ c₁ c₂ : ℝ), p • (a₀ • b 0 + a₁ • b 1 + a₂ • b 2) - r • (c₀ • b 0 + c₁ • b 1 + c₂ • b 2) =
      (p * a₀ - r * c₀) • b 0 + (p * a₁ - r * c₁) • b 1 + (p * a₂ - r * c₂) • b 2 := by intros; module
  fin_cases i
  · show ax b (q * turn 0 t) 0 = ax b q 0 ∧ ax b (q * turn 0 t) 1 = _ • ax b q 1 + _ • ax b q 2 ∧
      ax b (q * turn 0 t) 2 = _ • ax b q 2 - _ • ax b q 1
    rw [mul_turn0]
    simp only [ax, tw, tx, ty, tz]
    rw [comb, comb']
    refine ⟨key _ _ _ _ _ _ ?_ ?_ ?_, key _ _ _ _ _ _ ?_ ?_ ?_, key _ _ _ _ _ _ ?_ ?_ ?_⟩ <;> first | ring1 | skip
    · linear_combination (q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2) * o
    · linear_combination (2 * (q.imI * q.imJ + q.re * q.imK)) * o
    · linear_combination (2 * (q.imI * q.imK - q.re * q.imJ)) * o
  · show ax b (q * turn 1 t) 1 = ax b q 1 ∧ ax b (q * turn 1 t) 2 = _ • ax b q 2 + _ • ax b q 0 ∧
      ax b (q * turn 1 t) 0 = _ • ax b q 0 - _ • ax b q 2
    rw [mul_turn1]
    simp only [ax, tw, tx, ty, tz]
    rw [comb, comb']
    refine ⟨key _ _ _ _ _ _ ?_ ?_ ?_, key _ _ _ _ _ _ ?_ ?_ ?_, key _ _ _ _ _ _ ?_ ?_ ?_⟩ <;> first | ring1 | skip
    · linear_combination (2 * (q.imI * q.imJ - q.re * q.imK)) * o
    · linear_combination (q.re ^ 2 + q.imJ ^ 2 - q.imI ^ 2 - q.imK ^ 2) * o
    · linear_combination (2 * (q.imJ * q.imK + q.re * q.imI)) * o
  · show ax b (q * turn 2 t) 2 = ax b q 2 ∧ ax b (q * turn 2 t) 0 = _ • ax b q 0 + _ • ax b q 1 ∧
      ax b (q * turn 2 t) 1 = _ • ax b q 1 - _ • ax b q 0
    rw [mul_turn2]
    simp only [ax, tw, tx, ty, tz]
    rw [comb, comb']
    refine ⟨key _ _ _ _ _ _ ?_ ?_ ?_, key _ _ _ _ _ _ ?_ ?_ ?_, key _ _ _ _ _ _ ?_ ?_ ?_⟩ <;> first | ring1 | skip
    · linear_combination (2 * (q.imI * q.imK + q.re * q.imJ)) * o
    · linear_combination (2 * (q.imJ * q.imK - q.re * q.imI)) * o
    · linear_combination (q.re ^ 2 + q.imK ^ 2 - q.imI ^ 2 - q.imJ ^ 2) * o

theorem _root_.FrameRings.SameLine.trans {a b c : E} (h : SameLine a b) (h' : SameLine b c) : SameLine a c := by
  obtain ⟨r, r0, rfl⟩ := h
  obtain ⟨s, s0, rfl⟩ := h'
  exact ⟨s * r, mul_ne_zero s0 r0, by rw [smul_smul]⟩

theorem cosSq_line {a b c : E} (h : SameLine a b) : cosSq a c = cosSq b c := by
  obtain ⟨r, r0, rfl⟩ := h
  unfold cosSq
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, mul_pow,
    show r * (r * ⟪a, a⟫_ℝ) * ⟪c, c⟫_ℝ = r ^ 2 * (⟪a, a⟫_ℝ * ⟪c, c⟫_ℝ) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 r0)]

theorem lineAngle_line {a b c : E} (h : SameLine a b) : lineAngle a c = lineAngle b c := by
  rw [lineAngle_eq, lineAngle_eq, cosSq_line h]

theorem shifts : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide

/-- **One step** in space is one turn, with the same cost. -/
theorem next_frame (hb : Unit3 b) (hq : normSq q = 1) {f g : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g)
    (hV : ∀ l, SameLine (ax b q l) (f l)) {i : Fin 3} (h : SameLine (f i) (g i)) :
    ∃ t, |t| = turning f g ∧ ∀ l, SameLine (ax b (q * turn i t) l) (g l) := by
  obtain ⟨n1, n2, n3⟩ := shifts i
  have hv := ax_unit3 hb hq
  have hi := (hV i).trans h
  set v := ax b q with hvd
  set α := ⟪g (i + 1), v (i + 1)⟫_ℝ with hα
  set β := ⟪g (i + 1), v (i + 2)⟫_ℝ with hβ
  have o : ⟪g (i + 1), v i⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hi.symm.orth (hg.orth _ _ n1)
  have e : g (i + 1) = α • v (i + 1) + β • v (i + 2) := by
    rw [← sub_eq_zero]
    refine hv.isAxes.eq_zero fun l => ?_
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases cover3 i (i + 1) (i + 2) n1 n2 n3 l with rfl | rfl | rfl
    · rw [o, hv.orth _ _ n1.symm, hv.orth _ _ n2.symm]; ring
    · rw [hv.one, hv.orth _ _ n3.symm, ← hα]; ring
    · rw [hv.one, hv.orth _ _ n3, ← hβ]; ring
  have en : ⟪g (i + 1), g (i + 1)⟫_ℝ = α ^ 2 + β ^ 2 := by
    conv_lhs => rw [e]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hv.one, hv.one, hv.orth _ _ n3, hv.orth _ _ n3.symm]; ring
  have pos : 0 < α ^ 2 + β ^ 2 := by rw [← en]; exact inner_self_pos (hg.ne_zero _)
  obtain ⟨σ, hσ, ha⟩ := sign_abs α
  have σ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha' : |α| = σ * α := by rw [ha, abs_mul, abs_abs, ← mul_assoc, σ2]; rcases hσ with rfl | rfl <;> simp
  set N := √(α ^ 2 + β ^ 2) with hN
  have N0 : 0 < N := sqrt_pos.2 pos
  have N2 : N ^ 2 = α ^ 2 + β ^ 2 := sq_sqrt pos.le
  have sq1 : (|α| / N) ^ 2 + (σ * β / N) ^ 2 = 1 := by
    rw [ha']; field_simp; rw [N2]; linear_combination (α ^ 2 + β ^ 2) * σ2
  have r1 : -1 ≤ σ * β / N ∧ σ * β / N ≤ 1 := by constructor <;> nlinarith [sq_nonneg (|α| / N)]
  have hs : sin (arcsin (σ * β / N)) = σ * β / N := sin_arcsin r1.1 r1.2
  have hc : cos (arcsin (σ * β / N)) = |α| / N := by
    rw [cos_arcsin, ← sq1, add_sub_cancel_right, sqrt_sq (by positivity)]
  refine ⟨arcsin (σ * β / N), ?_, ?_⟩
  · rw [← turning_eq hf hg n1 h, ← lineAngle_line (hV (i + 1)), lineAngle_eq]
    have : √(cosSq (v (i + 1)) (g (i + 1))) = |α| / N := by
      unfold cosSq
      rw [hv.one, one_mul, en, real_inner_comm, ← hα, sqrt_div (sq_nonneg _), sqrt_sq_eq_abs]
    rw [this, ← hc, ← cos_abs, arccos_cos (abs_nonneg _)]
    have := abs_le.2 ⟨by linarith [neg_pi_div_two_le_arcsin (σ * β / N)], arcsin_le_pi_div_two (σ * β / N)⟩
    linarith [pi_pos]
  · obtain ⟨t1, t2, t3⟩ := ax_turn b q i (arcsin (σ * β / N))
    have hw : Unit3 (ax b (q * turn i (arcsin (σ * β / N)))) := ax_unit3 hb (by rw [map_mul, hq, normSq_turn, one_mul])
    have c1 : SameLine (ax b (q * turn i (arcsin (σ * β / N))) i) (g i) := by rw [t1]; exact hi
    have σ0 : σ ≠ 0 := by rintro rfl; simp at σ2
    have c2 : SameLine (ax b (q * turn i (arcsin (σ * β / N))) (i + 1)) (g (i + 1)) := by
      refine ⟨σ * N, mul_ne_zero σ0 N0.ne', ?_⟩
      rw [t2, hs, hc, e, ha', ← hvd, smul_add, smul_smul, smul_smul]
      congr 2
      · field_simp; linear_combination -α * σ2
      · field_simp; linear_combination -β * σ2
    have c3 : SameLine (ax b (q * turn i (arcsin (σ * β / N))) (i + 2)) (g (i + 2)) := by
      have a := hw.isAxes
      obtain ⟨r, hr⟩ := third (a.ne_zero i) (a.ne_zero (i + 1)) (a.ne_zero (i + 2)) (a.orth _ _ n1) (a.orth _ _ n2)
        (a.orth _ _ n3) (sym0 (c1.symm.orth (hg.orth _ _ n2))) (sym0 (c2.symm.orth (hg.orth _ _ n3)))
      exact ⟨r, by rintro rfl; exact hg.ne_zero _ (by rw [hr, zero_smul]), hr⟩
    exact three _ _ _ n1 n2 n3 _ c1 c2 c3

/-- **A sequence of axes is a word** with the same axes and the same costs. -/
theorem exists_word (hb : Unit3 b) (n : ℕ) (f : ℕ → Fin 3 → E) (p : ℕ → Fin 3) (h0 : ∀ l, SameLine (b l) (f 0 l))
    (hf : ∀ k ≤ n, IsAxes (f k)) (hp : ∀ k < n, SameLine (f k (p k)) (f (k + 1) (p k))) :
    ∃ t : ℕ → ℝ, (∀ k < n, |t k| = turning (f k) (f (k + 1))) ∧
      ∀ l, SameLine (ax b (val ((List.range n).map fun k => (p k, t k))) l) (f n l) := by
  induction n with
  | zero => exact ⟨fun _ => 0, by simp, fun l => by rw [List.range_zero, List.map_nil, val_nil, ax_one]; exact h0 l⟩
  | succ n ih =>
    obtain ⟨t, h1, h2⟩ := ih (fun k hk => hf k (by omega)) fun k hk => hp k (by omega)
    obtain ⟨s, h3, h4⟩ := next_frame hb (normSq_val _) (hf n (by omega)) (hf (n + 1) le_rfl) h2 (hp n (by omega))
    refine ⟨fun k => if k = n then s else t k, fun k hk => ?_, fun l => ?_⟩
    · by_cases hkn : k = n
      · subst hkn; simpa using h3
      · simp only [hkn, ite_false]; exact h1 k (by omega)
    · have e : ((List.range n).map fun k => (p k, if k = n then s else t k)) = (List.range n).map fun k => (p k, t k) :=
        List.map_congr_left fun k hk => by rw [ite_eq_right (List.mem_range.1 hk).ne]
      rw [List.range_succ, List.map_append, val_append, e, List.map_singleton, val_one]
      simpa using h4 l

theorem cost_range (n : ℕ) (p : ℕ → Fin 3) (t : ℕ → ℝ) :
    cost ((List.range n).map fun k => (p k, t k)) = ∑ k ∈ Finset.range n, |t k| := by
  induction n with
  | zero => simp [cost_nil]
  | succ n ih => rw [List.range_succ, List.map_append, cost_append, ih, List.map_singleton, cost_one, Finset.sum_range_succ]

/-- The unit vectors on the first axes. -/
theorem exists_unit3 {f : Fin 3 → E} (hf : IsAxes f) : ∃ b, Unit3 b ∧ ∀ l, SameLine (b l) (f l) := by
  have n := fun i => norm_pos_iff.2 (hf.ne_zero i)
  refine ⟨fun i => ‖f i‖⁻¹ • f i, ⟨fun i => ?_, fun i j hij => ?_⟩, fun l => ⟨‖f l‖, (n l).ne', ?_⟩⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have := (n i).ne'
    field_simp
  · rw [real_inner_smul_left, real_inner_smul_right, hf.orth i j hij]; ring
  · rw [smul_smul, mul_inv_cancel₀ (n l).ne', one_smul]

/-- Every axis at a right angle to where it started: all four entries are ±1/2. -/
theorem cycling_of_orth (hb : Unit3 b) (hq : normSq q = 1) (h : ∀ i, ⟪ax b q i, b i⟫_ℝ = 0) : IsCycling q := by
  rw [normSq_def'] at hq
  have c : ∀ a₀ a₁ a₂ : ℝ, ⟪a₀ • b 0 + a₁ • b 1 + a₂ • b 2, b 0⟫_ℝ = a₀ ∧ ⟪a₀ • b 0 + a₁ • b 1 + a₂ • b 2, b 1⟫_ℝ = a₁ ∧
      ⟪a₀ • b 0 + a₁ • b 1 + a₂ • b 2, b 2⟫_ℝ = a₂ := by
    intro a₀ a₁ a₂
    have h0 := inner_comb hb a₀ a₁ a₂ 1 0 0
    have h1 := inner_comb hb a₀ a₁ a₂ 0 1 0
    have h2 := inner_comb hb a₀ a₁ a₂ 0 0 1
    simp only [one_smul, zero_smul, add_zero, zero_add, mul_one, mul_zero] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [ax] at h0 h1 h2
  rw [(c _ _ _).1] at h0
  rw [(c _ _ _).2.1] at h1
  rw [(c _ _ _).2.2] at h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end HalfTurn
