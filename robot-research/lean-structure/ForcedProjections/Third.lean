import ForcedProjections.Coplanar

/-! # Two of four coplanar rays are more than 70.5 degrees apart (057zzu, section 3; proof from 057zzy, section 2) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles

namespace ForcedProjections

variable {p q s t : E}

theorem lt_norms {a b : E} (a0 : a ≠ 0) (b0 : b ≠ 0) (h : Different a b) : ⟪a, b⟫_ℝ < ‖a‖ * ‖b‖ := by
  have n1 := norm_pos_iff.2 a0; have n2 := norm_pos_iff.2 b0
  have := lt_one (norm_nz a0) (norm_nz b0) (h.nz b0)
  rw [inner_nz, ← mul_assoc, ← mul_inv, inv_mul_eq_div, div_lt_one (by positivity)] at this
  exact this

/-- **The coplanar bound**: if four different coplanar rays with positive inner products block two bases with `x ⟂ y`, the cosine of some angle
between two of them is strictly below `1/3`. -/
theorem coplanar_third (H : Four p q s t) (B : Blocks p q s t) :
    ⟪p, q⟫_ℝ < 1 / 3 * (‖p‖ * ‖q‖) ∨ ⟪s, t⟫_ℝ < 1 / 3 * (‖s‖ * ‖t‖) ∨ ⟪p, s⟫_ℝ < 1 / 3 * (‖p‖ * ‖s‖) ∨ ⟪p, t⟫_ℝ < 1 / 3 * (‖p‖ * ‖t‖) ∨
      ⟪q, s⟫_ℝ < 1 / 3 * (‖q‖ * ‖s‖) ∨ ⟪q, t⟫_ℝ < 1 / 3 * (‖q‖ * ‖t‖) := by
  have J := (blocks_iff H).1 B
  obtain ⟨p0, q0, s0, t0⟩ := H.ne
  obtain ⟨-, -, d3, d4, d5, d6⟩ := H.diff
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.pos
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  have np := norm_pos_iff.2 p0; have nq := norm_pos_iff.2 q0; have ns := norm_pos_iff.2 s0; have nt := norm_pos_iff.2 t0
  set W := √(‖p‖ * ‖q‖ * ‖s‖ * ‖t‖) with hW
  have W2 : W ^ 2 = ‖p‖ * ‖q‖ * ‖s‖ * ‖t‖ := Real.sq_sqrt (by positivity)
  have W0 : 0 < W := Real.sqrt_pos.2 (by positivity)
  have lo : ∀ {a b c d : E}, 0 < ‖a‖ * ‖b‖ → 0 < ‖c‖ * ‖d‖ → (‖a‖ * ‖b‖) * (‖c‖ * ‖d‖) = W ^ 2 → 1 / 3 * (‖a‖ * ‖b‖) ≤ ⟪a, b⟫_ℝ →
      1 / 3 * (‖c‖ * ‖d‖) ≤ ⟪c, d⟫_ℝ → W / 3 ≤ root a b c d := fun {a b c d} p1 p2 e l1 l2 => by
    refine Real.le_sqrt_of_sq_le ?_
    have := mul_le_mul l1 l2 (by positivity) (le_trans (by positivity) l1)
    linarith
  have up : ∀ {a b c d : E}, 0 < ⟪a, b⟫_ℝ → 0 < ⟪c, d⟫_ℝ → (‖a‖ * ‖b‖) * (‖c‖ * ‖d‖) = W ^ 2 → ⟪a, b⟫_ℝ < ‖a‖ * ‖b‖ →
      ⟪c, d⟫_ℝ < ‖c‖ * ‖d‖ → root a b c d < W := fun {a b c d} p1 p2 e l1 l2 => by
    refine (Real.sqrt_lt' W0).2 ?_
    rw [← e]; exact mul_lt_mul'' l1 l2 p1.le p2.le
  have x := lo (a := p) (b := q) (c := s) (d := t) (by positivity) (by positivity) (by rw [W2]; ring) h1 h2
  have y := lo (a := p) (b := s) (c := q) (d := t) (by positivity) (by positivity) (by rw [W2]; ring) h3 h6
  have z := lo (a := p) (b := t) (c := q) (d := s) (by positivity) (by positivity) (by rw [W2]; ring) h4 h5
  have y' := up a3 a6 (by rw [W2]; ring) (lt_norms p0 s0 d3) (lt_norms q0 t0 d6)
  have z' := up a4 a5 (by rw [W2]; ring) (lt_norms p0 t0 d4) (lt_norms q0 s0 d5)
  have : |root p s q t - root p t q s| < 2 / 3 * W := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

/-- The four rays `(1,b), (1,-b), (1,g), (1,-g)` of a plane, `0 < g < b < 1`. -/
theorem four_ex {b g : ℝ} (g0 : 0 < g) (gb : g < b) (b1 : b < 1) :
    Four !₂[1, b, 0] !₂[1, -b, 0] !₂[1, g, 0] !₂[1, -g, 0] := by
  have k1 : b * g < 1 := by nlinarith
  refine ⟨⟨!₂[0, 0, 1], ne3 (by simp), ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_⟩
  iterate 4 (rw [in3]; ring)
  iterate 6 (rw [in3]; nlinarith)
  all_goals
    intro r h1 h2 h3
    have : r = 1 := by linarith
    subst this; linarith

/-- For them the condition is `b² + g² ≥ 1`. -/
theorem four_ex_iff {b g : ℝ} (g0 : 0 < g) (gb : g < b) (b1 : b < 1) :
    Blocks !₂[1, b, 0] !₂[1, -b, 0] !₂[1, g, 0] !₂[1, -g, 0] ↔ 1 ≤ b ^ 2 + g ^ 2 := by
  have H := four_ex g0 gb b1
  have k1 : b * g < 1 := by nlinarith
  have e1 : root !₂[1, b, 0] !₂[1, g, 0] !₂[1, -b, 0] !₂[1, -g, 0] = 1 + b * g := by
    rw [root, in3, in3, show (1 * 1 + b * g + 0 * 0) * (1 * 1 + -b * -g + 0 * 0) = (1 + b * g) ^ 2 by ring]
    exact Real.sqrt_sq (by nlinarith)
  have e2 : root !₂[1, b, 0] !₂[1, -g, 0] !₂[1, -b, 0] !₂[1, g, 0] = 1 - b * g := by
    rw [root, in3, in3, show (1 * 1 + b * -g + 0 * 0) * (1 * 1 + -b * g + 0 * 0) = (1 - b * g) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have x := root_pos H.pos.1 H.pos.2.1
  rw [blocks_iff H, sq_le x.1, x.2, e1, e2, in3, in3]
  constructor <;> intro h <;> nlinarith

/-- **`1/3` is sharp** for the contact geometry with positive inner products. -/
theorem third_sharp {k : ℝ} (hk : k < 1 / 3) : ∃ p q s t : E, Four p q s t ∧ Blocks p q s t ∧ k * (‖p‖ * ‖q‖) < ⟪p, q⟫_ℝ ∧
    k * (‖s‖ * ‖t‖) < ⟪s, t⟫_ℝ ∧ k * (‖p‖ * ‖s‖) < ⟪p, s⟫_ℝ ∧ k * (‖p‖ * ‖t‖) < ⟪p, t⟫_ℝ ∧ k * (‖q‖ * ‖s‖) < ⟪q, s⟫_ℝ ∧
    k * (‖q‖ * ‖t‖) < ⟪q, t⟫_ℝ := by
  wlog k0 : 0 ≤ k generalizing k
  · obtain ⟨p, q, s, t, h1, h2, h⟩ := this (k := 0) (by norm_num) le_rfl
    simp only [zero_mul] at h
    have m : ∀ a b : E, k * (‖a‖ * ‖b‖) ≤ 0 := fun a b => mul_nonpos_of_nonpos_of_nonneg (not_le.1 k0).le (by positivity)
    exact ⟨p, q, s, t, h1, h2, (m _ _).trans_lt h.1, (m _ _).trans_lt h.2.1, (m _ _).trans_lt h.2.2.1, (m _ _).trans_lt h.2.2.2.1,
      (m _ _).trans_lt h.2.2.2.2.1, (m _ _).trans_lt h.2.2.2.2.2⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ k * (3 / 2 + ε) < 1 / 2 - ε := by
    refine ⟨(1 - 3 * k) / (4 * (1 + k)), div_pos (by linarith) (by linarith), ?_, ?_⟩
    · rw [div_le_iff₀ (by linarith)]; linarith
    · have : (1 + k) * ((1 - 3 * k) / (4 * (1 + k))) = (1 - 3 * k) / 4 := by field_simp
      linarith
  obtain ⟨b, b0, hb⟩ : ∃ b : ℝ, 0 < b ∧ b ^ 2 = 1 / 2 + ε := ⟨√(1 / 2 + ε), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  obtain ⟨g, g0, hg⟩ : ∃ g : ℝ, 0 < g ∧ g ^ 2 = 1 / 2 - ε := ⟨√(1 / 2 - ε), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  have gb : g < b := lt_of_pow_lt_pow_left₀ 2 b0.le (by linarith)
  have b1 : b < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith)
  have bg : b * g ≤ 1 / 2 := by nlinarith [sq_nonneg (b - g)]
  have bg0 := mul_pos b0 g0
  have ov : ∀ {u v : E} {c : ℝ}, 0 < c → c ≤ ⟪u, v⟫_ℝ → k ^ 2 * (⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ) < c ^ 2 → k * (‖u‖ * ‖v‖) < ⟪u, v⟫_ℝ := by
    intro u v c c0 hc h
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 c0.le ?_) hc
    calc _ = k ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by ring
      _ < _ := h
  have s1 : k ^ 2 * (3 / 2 + ε) ^ 2 < (1 / 2 - ε) ^ 2 := by
    rw [← mul_pow]; exact pow_lt_pow_left₀ e2 (by positivity) two_ne_zero
  have s2 : k ^ 2 * (3 / 2 - ε) ^ 2 < (1 / 2) ^ 2 := by
    rw [← mul_pow]; exact pow_lt_pow_left₀ (by nlinarith) (mul_nonneg k0 (by linarith)) two_ne_zero
  have s3 : k ^ 2 * ((3 / 2 + ε) * (3 / 2 - ε)) < (1 / 2) ^ 2 := by nlinarith
  refine ⟨_, _, _, _, four_ex g0 gb b1, (four_ex_iff g0 gb b1).2 (by linarith), ov (c := 1 / 2 - ε) (by linarith) ?_ ?_,
    ov (c := 1 / 2) (by norm_num) ?_ ?_, ov (c := 1 / 2) (by norm_num) ?_ ?_, ov (c := 1 / 2) (by norm_num) ?_ ?_,
    ov (c := 1 / 2) (by norm_num) ?_ ?_, ov (c := 1 / 2) (by norm_num) ?_ ?_⟩ <;> simp only [in3]
  · linarith
  · refine lt_of_eq_of_lt ?_ s1; rw [show 3 / 2 + ε = 1 + b ^ 2 by linarith]; ring
  · linarith
  · refine lt_of_eq_of_lt ?_ s2; rw [show 3 / 2 - ε = 1 + g ^ 2 by linarith]; ring
  · linarith
  · refine lt_of_eq_of_lt ?_ s3; rw [show 3 / 2 - ε = 1 + g ^ 2 by linarith, show 3 / 2 + ε = 1 + b ^ 2 by linarith]; ring
  · linarith
  · refine lt_of_eq_of_lt ?_ s3; rw [show 3 / 2 - ε = 1 + g ^ 2 by linarith, show 3 / 2 + ε = 1 + b ^ 2 by linarith]; ring
  · linarith
  · refine lt_of_eq_of_lt ?_ s3; rw [show 3 / 2 - ε = 1 + g ^ 2 by linarith, show 3 / 2 + ε = 1 + b ^ 2 by linarith]; ring
  · linarith
  · refine lt_of_eq_of_lt ?_ s3; rw [show 3 / 2 - ε = 1 + g ^ 2 by linarith, show 3 / 2 + ε = 1 + b ^ 2 by linarith]; ring

/-! ### The partition of 072c -/

variable {V : Type} [Fintype V] {x : V → E} {S : Set V} {f g : Fin 3 → V} {p q s t : V}

/-- In a smallest system with the partition the four forced ones can be oriented so that all inner products are positive. -/
theorem orient (hx : IsSmallestKS x) (h : ExceptionalPartition x S f g p q s t)
    (hc : ∃ n : E, n ≠ 0 ∧ ⟪n, x p⟫_ℝ = 0 ∧ ⟪n, x q⟫_ℝ = 0 ∧ ⟪n, x s⟫_ℝ = 0 ∧ ⟪n, x t⟫_ℝ = 0) :
    ∃ a b c d : ℝ, (|a| = 1 ∧ |b| = 1 ∧ |c| = 1 ∧ |d| = 1) ∧ Four (a • x p) (b • x q) (c • x s) (d • x t) := by
  obtain ⟨hp, hq, hs, ht⟩ := h.forced
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h.different
  have T := fun {P Q R : V} (hP : ForcedOneIn x S P) (hQ : ForcedOneIn x S Q) (hR : ForcedOneIn x S R) =>
    (forced_triple hx (by have := h.card; omega) hP hQ hR).1
  have sg : ∀ v, ∃ e : ℝ, |e| = 1 ∧ e * ⟪x p, x v⟫_ℝ = |⟪x p, x v⟫_ℝ| := fun v => sign_of
  choose e e1 e2 using sg
  have e0 : ∀ v, e v ≠ 0 := fun v h0 => by have := e1 v; rw [h0] at this; simp at this
  have pos : ∀ {v w}, ForcedOneIn x S v → ForcedOneIn x S w → 0 < ⟪e v • x v, e w • x w⟫_ℝ := fun {v w} hv hw => by
    have t := T hp hv hw
    have nv : ⟪x p, x v⟫_ℝ ≠ 0 := by intro h; rw [h] at t; simp at t
    have nw : ⟪x p, x w⟫_ℝ ≠ 0 := by intro h; rw [h] at t; simp at t
    have h3 := mul_pos (mul_pos (abs_pos.2 nv) (abs_pos.2 nw)) t
    rw [← e2, ← e2] at h3
    rw [real_inner_smul_left, real_inner_smul_right]
    exact pos_of_mul_pos_left (b := (⟪x p, x v⟫_ℝ * ⟪x p, x w⟫_ℝ) ^ 2) (h3.trans_eq (by ring)) (by positivity)
  have df : ∀ {v w}, v ≠ w → Different (e v • x v) (e w • x w) := fun {v w} hvw r h' =>
    hx.ks.not_parallel v w hvw ((e w)⁻¹ * (r * e v)) (by rw [mul_smul, mul_smul, ← h', smul_smul, inv_mul_cancel₀ (e0 w), one_smul])
  obtain ⟨n, n0, n1, n2, n3, n4⟩ := hc
  have o : ∀ {v}, ⟪n, x v⟫_ℝ = 0 → ⟪n, e v • x v⟫_ℝ = 0 := fun h => by rw [real_inner_smul_right, h, mul_zero]
  exact ⟨e p, e q, e s, e t, ⟨e1 _, e1 _, e1 _, e1 _⟩, ⟨n, n0, o n1, o n2, o n3, o n4⟩,
    ⟨pos hp hq, pos hs ht, pos hp hs, pos hp ht, pos hq hs, pos hq ht⟩, df d1, df d6, df d2, df d3, df d4, df d5⟩

/-- **The partition with coplanar contacts**, smallest system: the test `|Y - Z| ≥ 2 X` holds for the absolute inner products, and two of the
four forced ones have `|cos| < 1/3`. -/
theorem partition_third (hx : IsSmallestKS x) (h : ExceptionalPartition x S f g p q s t)
    (hc : ∃ n : E, n ≠ 0 ∧ ⟪n, x p⟫_ℝ = 0 ∧ ⟪n, x q⟫_ℝ = 0 ∧ ⟪n, x s⟫_ℝ = 0 ∧ ⟪n, x t⟫_ℝ = 0) :
    2 * √(|⟪x p, x q⟫_ℝ| * |⟪x s, x t⟫_ℝ|) ≤ |√(|⟪x p, x s⟫_ℝ| * |⟪x q, x t⟫_ℝ|) - √(|⟪x p, x t⟫_ℝ| * |⟪x q, x s⟫_ℝ|)| ∧
    ∃ v w, v ≠ w ∧ v ∈ ({p, q, s, t} : Set V) ∧ w ∈ ({p, q, s, t} : Set V) ∧ |⟪x v, x w⟫_ℝ| < 1 / 3 * (‖x v‖ * ‖x w‖) := by
  obtain ⟨a, b, c, d, ⟨a1, b1, c1, d1⟩, H⟩ := orient hx h hc
  have B : Blocks (a • x p) (b • x q) (c • x s) (d • x t) := ⟨_, _, h.bases.scale a b c d⟩
  have ab : ∀ {e e' : ℝ} {u v : E}, |e| = 1 → |e'| = 1 → 0 < ⟪e • u, e' • v⟫_ℝ → ⟪e • u, e' • v⟫_ℝ = |⟪u, v⟫_ℝ| :=
    fun {e e' u v} h1 h2 h3 => by
      rw [← abs_of_pos h3, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, h1, h2, one_mul, one_mul]
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := H.pos
  have k1 := ab a1 b1 q1; have k2 := ab c1 d1 q2; have k3 := ab a1 c1 q3; have k4 := ab a1 d1 q4; have k5 := ab b1 c1 q5
  have k6 := ab b1 d1 q6
  obtain ⟨d1', d2', d3', d4', d5', d6'⟩ := h.different
  constructor
  · have := (blocks_iff H).1 B
    simpa only [root, k1, k2, k3, k4, k5, k6] using this
  · have nn : ∀ {e : ℝ} {u : E}, |e| = 1 → ‖e • u‖ = ‖u‖ := fun h => by rw [norm_smul, Real.norm_eq_abs, h, one_mul]
    have := coplanar_third H B
    rw [k1, k2, k3, k4, k5, k6, nn a1, nn b1, nn c1, nn d1] at this
    rcases this with h | h | h | h | h | h
    · exact ⟨p, q, d1', by simp, by simp, h⟩
    · exact ⟨s, t, d6', by simp, by simp, h⟩
    · exact ⟨p, s, d2', by simp, by simp, h⟩
    · exact ⟨p, t, d3', by simp, by simp, h⟩
    · exact ⟨q, s, d4', by simp, by simp, h⟩
    · exact ⟨q, t, d5', by simp, by simp, h⟩

end ForcedProjections
