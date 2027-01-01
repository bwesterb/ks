import FirstTypes.Interval

/-! # Type 1, conclusion: negative signs, three stars, and the theorem of 064zc -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools

namespace FirstTypes

theorem One.both_neg {b c d e : ℝ} (h : One b c d e) (hb : 0 < b) (hc : 0 < c) (d0 : d < 0) (e0 : e < 0) : False := by
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have hd : 0 < -d := by linarith
  have he : 0 < -e := by linarith
  have L0 : 0 ≤ b / c + b / -d + -e / c := by positivity
  have a1 : b / c * c = b := div_mul_cancel₀ _ hc.ne'
  have a2 : -e / c * c = -e := div_mul_cancel₀ _ hc.ne'
  have a3 : b / -d * d ^ 2 = -(b * d) := by field_simp; try ring
  have p1 : 0 < b / -d * c := by positivity
  have p2 : 0 ≤ b / c * d ^ 2 := by positivity
  have p3 : 0 ≤ -e / c * d ^ 2 := by positivity
  have Lc : b + -e ≤ (b / c + b / -d + -e / c) * c := by linarith
  refine h.ab hb hc d0.ne 0 (b / c + b / -d + -e / c) le_rfl L0 (by rw [zero_mul]; exact one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · have := mul_nonneg (sq_nonneg b) (mul_nonneg L0 hc.le); linarith
  · linarith
  · have := mul_pos hb hd; linarith
  · linarith
  · linarith
  · have := mul_nonneg (sq_nonneg b) (mul_nonneg L0 hc.le); linarith

/-- `0 < d < c`, `e < 0`. -/
theorem One.neg_small {b c d e : ℝ} (h : One b c d e) (hb : 0 < b) (hc : 0 < c) (d0 : 0 < d) (dc : d < c) (e0 : e < 0) : False := by
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have he : 0 < -e := by linarith
  have cd : 0 < c - d := by linarith
  have G0 : 0 < (1 + c ^ 2) * b - e * (1 + c * d) := by have := mul_pos J0 hb; have := mul_pos he (by positivity : 0 < 1 + c * d); linarith
  obtain ⟨n1, hn1⟩ : ∃ n1, n1 = ((1 + c ^ 2) * b - e) / c := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = ((1 + c ^ 2) * b - e * (1 + c * d)) / (c - d) := ⟨_, rfl⟩
  have Jb := mul_pos J0 hb
  have n10 : 0 < n1 := by rw [hn1]; exact div_pos (by linarith) hc
  have n20 : 0 < n2 := by rw [hn2]; exact div_pos G0 cd
  have m1 : n1 * c = (1 + c ^ 2) * b - e := by rw [hn1]; exact div_mul_cancel₀ _ hc.ne'
  have m2 : n2 * (c - d) = (1 + c ^ 2) * b - e * (1 + c * d) := by rw [hn2]; exact div_mul_cancel₀ _ cd.ne'
  have bc := mul_pos hb hc
  have s2 : n2 * (c - d) ^ 2 = ((1 + c ^ 2) * b - e * (1 + c * d)) * (c - d) := by rw [← m2]; ring
  have g1 : 0 ≤ (b * c + n1) * (c - d) ^ 2 := by positivity
  have g2 : 0 < -e * (1 + c * d) * (c - d) := by positivity
  have g3 := mul_pos n20 hc
  have g4 := mul_pos bc hc
  refine h.ce hb hc dc.ne 0 (b * c + n1 + n2) 0 (b * c + n1 + n2) le_rfl le_rfl (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by linarith) (by linarith) (by rw [mul_zero]; exact J0) ?_ ?_ ?_
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · have := mul_pos Jb cd; linarith
  · linarith
  · have := mul_pos G0 cd; linarith
  all_goals rw [mul_zero]; positivity

theorem One.equal {b c d : ℝ} (h : One b c d b) (hb : 0 < b) (hc : 0 < c) (d0 : d < 0) : False := by
  obtain ⟨V, y, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, ⟨κ, κ0, y6⟩, -⟩ := axes k hb hc y0 y1 y2
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have hx := k.sys.rays
  let c' : Fin 3 → V := ![z 0, z 1, z 4]
  let P : Set V := {z 2, z 3, ax 1}
  -- finite ends: slopes 0, 0, -bc/H; infinite ends downwards
  let e : Fin 3 → E := ![!₂[0, 0, 1], !₂[0, 0, 1], !₂[-c, -(b * c), 1 + b ^ 2]]
  let f : Fin 3 → E := ![!₂[0, -1, 0], !₂[b, -1, 0], !₂[b, -1, 0]]
  have ne0 : ∀ a b c : ℝ, (b ≠ 0 ∨ c ≠ 0) → (!₂[a, b, c] : E) ≠ 0 := fun a b c h e => by
    have e1 := congrArg (fun v : E => v 1) e; have e2 := congrArg (fun v : E => v 2) e; simp at e1 e2
    rcases h with h | h; exacts [h e1, h e2]
  have m1 : ∀ m n : Fin 5, m ≠ n → ⟪y (z m), y (z n)⟫_ℝ ≠ 0 := k.non
  have offt := k.off single_two
  have bc := mul_pos hb hc
  refine k.refute single_two (sectors hx (c := c') (P := P) (e := e) (f := f) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (fun p => ?_) (Or.inl ⟨1, Or.inr (Or.inr rfl)⟩)
  · intro i j
    by_cases ij : i = j
    · subst ij; exact (self_pos hx _).ne'
    · fin_cases i <;> fin_cases j
      exacts [(ij rfl).elim, m1 0 1 (by decide), m1 0 4 (by decide), m1 1 0 (by decide), (ij rfl).elim, m1 1 4 (by decide), m1 4 0 (by decide), m1 4 1 (by decide), (ij rfl).elim]
  · have w1 := m1 2 3 (by decide)
    have b2 : ∀ p : Fin 5, single p ≠ some 1 → ⟪y (z p), y (ax 1)⟫_ℝ ≠ 0 := fun p h e => h ((k.block p 1).1 e)
    have w2 := b2 2 (by decide); have w3 := b2 3 (by decide)
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) n
    exacts [(n rfl).elim, w1, w2, fun e => w1 (isy e), (n rfl).elim, w3, fun e => w2 (isy e), fun e => w3 (isy e), (n rfl).elim]
  · have g : ∀ p : Fin 5, p ≠ 2 → p ≠ 3 → z p ∉ P := by
      rintro p p2 p3 (h | h | h)
      exacts [k.inj _ _ p2 h, k.inj _ _ p3 h, offt p (by rw [h]; exact k.mem 1)]
    intro i; fin_cases i; exacts [g 0 (by decide) (by decide), g 1 (by decide) (by decide), g 4 (by decide) (by decide)]
  · intro i; fin_cases i; exacts [ne0 _ _ _ (Or.inr one_ne_zero), ne0 _ _ _ (Or.inr one_ne_zero), ne0 _ _ _ (Or.inr H0.ne')]
  · intro i; fin_cases i <;> exact ne0 _ _ _ (Or.inl (by norm_num))
  · intro i; fin_cases i
    · change ⟪y (z 0), !₂[(0:ℝ), 0, 1]⟫_ℝ = 0; rw [y0, ip3]; ring
    · change ⟪y (z 1), !₂[(0:ℝ), 0, 1]⟫_ℝ = 0; rw [y1, ip3]; ring
    · change ⟪y (z 4), !₂[-c, -(b * c), 1 + b ^ 2]⟫_ℝ = 0; rw [y4, ip3]; ring
  · intro i; fin_cases i
    · change ⟪y (z 0), !₂[(0:ℝ), -1, 0]⟫_ℝ = 0; rw [y0, ip3]; ring
    · change ⟪y (z 1), !₂[b, -1, 0]⟫_ℝ = 0; rw [y1, ip3]; ring
    · change ⟪y (z 4), !₂[b, -1, 0]⟫_ℝ = 0; rw [y4, ip3]; ring
  · intro i; fin_cases i
    · change ⟪(!₂[(0:ℝ), 0, 1] : E), !₂[(0:ℝ), -1, 0]⟫_ℝ = 0; rw [ip3]; ring
    · change ⟪(!₂[(0:ℝ), 0, 1] : E), !₂[b, -1, 0]⟫_ℝ = 0; rw [ip3]; ring
    · change ⟪(!₂[-c, -(b * c), 1 + b ^ 2] : E), !₂[b, -1, 0]⟫_ℝ = 0; rw [ip3]; ring
  · have sg : ∀ (a : E) (r s : ℝ), 0 < r → 0 ≤ s → ⟪a, !₂[b, -1, t]⟫_ℝ = r → ∀ a' : E, ⟪a', !₂[b, -1, t]⟫_ℝ = s → (0 < ⟪a, y (ax 1)⟫_ℝ ∧ 0 ≤ ⟪a', y (ax 1)⟫_ℝ) ∨ (⟪a, y (ax 1)⟫_ℝ < 0 ∧ ⟪a', y (ax 1)⟫_ℝ ≤ 0) := fun a r s hr hs h a' h' => by
      rw [y6, real_inner_smul_right, real_inner_smul_right, h, h']
      rcases lt_or_gt_of_ne κ0 with g | g
      · exact Or.inr ⟨mul_neg_of_neg_of_pos g hr, mul_nonpos_of_nonpos_of_nonneg g.le hs⟩
      · exact Or.inl ⟨mul_pos g hr, mul_nonneg g.le hs⟩
    have b2 : 0 < b ^ 2 := by positivity
    have hd : 0 < -d := by linarith
    intro i; fin_cases i
    · change ∀ p ∈ P, (0 < ⟪(!₂[0, 0, 1] : E), y p⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, -1, 0] : E), y p⟫_ℝ) ∨ (⟪(!₂[0, 0, 1] : E), y p⟫_ℝ < 0 ∧ ⟪(!₂[0, -1, 0] : E), y p⟫_ℝ ≤ 0)
      rintro p (rfl | rfl | rfl)
      · left; rw [y2, ip3, ip3]; constructor <;> linarith
      · right; rw [y3, ip3, ip3]; constructor <;> linarith
      · exact sg _ t 1 t0 zero_le_one (by rw [ip3]; ring) _ (by rw [ip3]; ring)
    · change ∀ p ∈ P, (0 < ⟪(!₂[0, 0, 1] : E), y p⟫_ℝ ∧ 0 ≤ ⟪(!₂[b, -1, 0] : E), y p⟫_ℝ) ∨ (⟪(!₂[0, 0, 1] : E), y p⟫_ℝ < 0 ∧ ⟪(!₂[b, -1, 0] : E), y p⟫_ℝ ≤ 0)
      rintro p (rfl | rfl | rfl)
      · left; rw [y2, ip3, ip3]; constructor <;> linarith
      · right; rw [y3, ip3, ip3]; constructor <;> linarith
      · exact sg _ t (1 + b ^ 2) t0 H0.le (by rw [ip3]; ring) _ (by rw [ip3]; ring)
    · change ∀ p ∈ P, (0 < ⟪(!₂[-c, -(b * c), 1 + b ^ 2] : E), y p⟫_ℝ ∧ 0 ≤ ⟪(!₂[b, -1, 0] : E), y p⟫_ℝ) ∨ (⟪(!₂[-c, -(b * c), 1 + b ^ 2] : E), y p⟫_ℝ < 0 ∧ ⟪(!₂[b, -1, 0] : E), y p⟫_ℝ ≤ 0)
      rintro p (rfl | rfl | rfl)
      · left; rw [y2, ip3, ip3]; have := mul_pos hc b2; constructor <;> linarith
      · right; rw [y3, ip3, ip3]; have := mul_pos hc b2; have := mul_pos hd H0; constructor <;> linarith
      · exact sg _ ((1 + b ^ 2) * t) (1 + b ^ 2) (by positivity) H0.le (by rw [ip3]; ring) _ (by rw [ip3]; ring)
  · have sy : ∀ i j, (0 < ⟪e i, e j⟫_ℝ ∧ 0 ≤ ⟪e i, f j⟫_ℝ ∧ 0 ≤ ⟪f i, e j⟫_ℝ ∧ 0 ≤ ⟪f i, f j⟫_ℝ) → (0 < ⟪e j, e i⟫_ℝ ∧ 0 ≤ ⟪e j, f i⟫_ℝ ∧ 0 ≤ ⟪f j, e i⟫_ℝ ∧ 0 ≤ ⟪f j, f i⟫_ℝ) := fun i j ⟨h1, h2, h3, h4⟩ =>
      ⟨by rw [real_inner_comm]; exact h1, by rw [real_inner_comm]; exact h3, by rw [real_inner_comm]; exact h2, by rw [real_inner_comm]; exact h4⟩
    have c01 : 0 < ⟪e 0, e 1⟫_ℝ ∧ 0 ≤ ⟪e 0, f 1⟫_ℝ ∧ 0 ≤ ⟪f 0, e 1⟫_ℝ ∧ 0 ≤ ⟪f 0, f 1⟫_ℝ := by
      change 0 < ⟪(!₂[0, 0, 1] : E), !₂[0, 0, 1]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, 0, 1] : E), !₂[b, -1, 0]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, -1, 0] : E), !₂[0, 0, 1]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, -1, 0] : E), !₂[b, -1, 0]⟫_ℝ
      rw [ip3, ip3, ip3, ip3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have c02 : 0 < ⟪e 0, e 2⟫_ℝ ∧ 0 ≤ ⟪e 0, f 2⟫_ℝ ∧ 0 ≤ ⟪f 0, e 2⟫_ℝ ∧ 0 ≤ ⟪f 0, f 2⟫_ℝ := by
      change 0 < ⟪(!₂[0, 0, 1] : E), !₂[-c, -(b * c), 1 + b ^ 2]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, 0, 1] : E), !₂[b, -1, 0]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, -1, 0] : E), !₂[-c, -(b * c), 1 + b ^ 2]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, -1, 0] : E), !₂[b, -1, 0]⟫_ℝ
      rw [ip3, ip3, ip3, ip3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have c12 : 0 < ⟪e 1, e 2⟫_ℝ ∧ 0 ≤ ⟪e 1, f 2⟫_ℝ ∧ 0 ≤ ⟪f 1, e 2⟫_ℝ ∧ 0 ≤ ⟪f 1, f 2⟫_ℝ := by
      change 0 < ⟪(!₂[0, 0, 1] : E), !₂[-c, -(b * c), 1 + b ^ 2]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, 0, 1] : E), !₂[b, -1, 0]⟫_ℝ ∧ 0 ≤ ⟪(!₂[b, -1, 0] : E), !₂[-c, -(b * c), 1 + b ^ 2]⟫_ℝ ∧ 0 ≤ ⟪(!₂[b, -1, 0] : E), !₂[b, -1, 0]⟫_ℝ
      rw [ip3, ip3, ip3, ip3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    intro i j ij; left
    fin_cases i <;> fin_cases j
    exacts [(ij rfl).elim, c01, c02, sy _ _ c01, (ij rfl).elim, c12, sy _ _ c02, sy _ _ c12, (ij rfl).elim]
  · by_cases h2 : p = 2
    · exact Or.inl (Or.inl (by rw [h2]))
    by_cases h3 : p = 3
    · exact Or.inl (Or.inr (Or.inl (by rw [h3])))
    have : ∀ p : Fin 5, p = 2 ∨ p = 3 ∨ p = 0 ∨ p = 1 ∨ p = 4 := by decide
    rcases this p with h | h | h | h | h
    exacts [(h2 h).elim, (h3 h).elim, Or.inr ⟨0, by rw [h]; rfl⟩, Or.inr ⟨1, by rw [h]; rfl⟩, Or.inr ⟨2, by rw [h]; rfl⟩]

/-- **The three stars of 064zc, section 4.** -/
theorem One.three {b c d e : ℝ} (h : One b c d e) (hb : 0 < b) (hc : 0 < c) (d0 : d ≠ 0) (eb : b < e) (be : 2 ≤ b * e) (M Q : ℝ) (M1 : b * c ≤ M) (M2 : c ≤ M * (e - b)) (Q0 : 0 ≤ Q) (MQ : M * Q < 1)
    (T : ℝ) (hT : T = 1 + e ^ 2 - c * (1 + b * e) / d) (T0 : 0 < T) (u1 : -M ≤ b / d) (u2 : b / d ≤ Q) (S : ℝ) (hS : S = (b * (1 + c ^ 2) - e * (1 + c * d)) / d) (S0 : S < 0) (S1 : -M * T ≤ S)
    (X : ℝ) (hX : X = (b - e) * (1 + b * e + c * d) / d) (X1 : -M * (1 + b ^ 2) * T ≤ X) (X2 : X ≤ Q * T) : False := by
  have two := (bc_two h hb hc).1
  obtain ⟨V, y, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, ⟨κ, κ0, y6⟩, -⟩ := axes k hb hc y0 y1 y2
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have e0 : 0 < e := by linarith
  have g0 : 0 < e - b := by linarith
  have bc := mul_pos hb hc
  have M0 : 0 < M := by linarith
  have cQ : c * Q ≤ e - b := by
    by_contra n; have n := not_le.1 n
    have a1 := mul_le_mul_of_nonneg_right M2 Q0
    have a2 := mul_lt_mul_of_pos_right MQ g0
    linarith
  have den1 : ∀ q, q ≤ Q → 0 < 1 + e ^ 2 - e * c * q := fun q hq => by
    have a1 := mul_le_mul_of_nonneg_left hq (mul_pos e0 hc).le
    have a2 := mul_le_mul_of_nonneg_left cQ e0.le
    have := mul_pos e0 hb; linarith
  have den2 : ∀ q, (1 + b ^ 2) * q ≤ Q → 0 < 1 + e ^ 2 - c * (e - b) * q := fun q hq => by
    rcases le_total q 0 with s | s
    · have := mul_nonneg (mul_pos hc g0).le (neg_nonneg.2 s); have := sq_nonneg e; linarith
    · have a0 : q ≤ Q := by have := mul_nonneg (sq_nonneg b) s; linarith
      have a1 := den1 q a0; have := mul_nonneg (mul_pos hc hb).le s; linarith
  have b2 : 0 < b ^ 2 := by positivity
  have c2 : 0 < c ^ 2 := by positivity
  have bb : 4 ≤ b ^ 2 * c ^ 2 := by have := mul_le_mul two two (by norm_num) bc.le; linarith
  have r1 : 1 / t ≤ b * c := by rw [div_le_iff₀ t0, tt]; have := sq_nonneg t; linarith
  have r0 : 0 < 1 / t := by positivity
  have ce := mul_pos hc e0
  have A1 : 1 + c ^ 2 ≤ M * c * e := by
    have a1 := mul_le_mul_of_nonneg_right M1 ce.le
    have a2 := mul_le_mul_of_nonneg_left be c2.le
    have a3 : 2 * (b * c) ≤ e * c * (b * c) := by
      have : b * c ≤ e * c := mul_le_mul_of_nonneg_right eb.le hc.le
      exact mul_le_mul_of_nonneg_right (by linarith) bc.le
    linarith
  have A2 : 1 + c ^ 2 + b * e ≤ M * (1 + b ^ 2) * c * e := by
    have a1 := mul_le_mul_of_nonneg_right M1 (mul_nonneg b2.le ce.le)
    have a2 := mul_le_mul_of_nonneg_right bb (mul_pos hb e0).le
    have := mul_pos hb e0; linarith
  refine interval k (m := 0) (n := 1) (o := 4) (by decide) (by decide) (by decide) (j := 1) (by decide) y0 y1 y4 M0.le Q0 MQ (-(c / e)) (-(c / (e - b))) (by field_simp) ?_ ?_ (by field_simp) ?_ ?_ (fun q _ q2 => den1 q q2) (fun q _ q2 => den2 q q2)
    (fun q q1 q2 => ?_) (fun q q1 q2 => ?_) (-(1 / t)) (by linarith) (Or.inr ⟨?_, κ * t, mul_ne_zero κ0 t0.ne', by rw [y6, smv, smv]; congr 1; field_simp⟩)
    (fun p => if p = 3 then 1 / d else 1) (fun p => if p = 3 then 1 / d else 1) (fun p => if p = 3 then b / d else 0) (fun p => if p = 3 then 1 else c) (fun p => ?_) (fun p p0 p1 p4 => ?_) (fun p p0 p1 p4 => ?_) (fun p q p0 p1 p4 q0 q1 q4 pq => ?_)
  · rw [neg_le_neg_iff, div_le_iff₀ e0]; have := mul_pos M0 hb; linarith
  · have : 0 < c / e := by positivity
    linarith
  · rw [neg_le_neg_iff, div_le_iff₀ g0]; exact M2
  · have : 0 < (1 + b ^ 2) * (c / (e - b)) := by positivity
    linarith
  · have T2 := den2 q q2
    have f1 : 0 < e - c * q := by
      rcases le_total q 0 with s | s
      · have := mul_nonneg hc.le (neg_nonneg.2 s); linarith
      · have : q ≤ Q := by have := mul_nonneg b2.le s; linarith
        have := mul_le_mul_of_nonneg_left this hc.le; linarith
    constructor
    · rcases le_total 0 ((e - b) * q + c) with s | s
      · have a1 : (e - b) * ((1 + c ^ 2 + b * e) * q - e * c + M * (1 + e ^ 2 - c * (e - b) * q)) = ((e - b) * q + c) * (1 + b * e) + (M * (e - b) - c) * (1 + e ^ 2 - c * (e - b) * q) := by ring
        have a2 := mul_nonneg s (by positivity : 0 ≤ 1 + b * e); have a3 := mul_nonneg (sub_nonneg.2 M2) T2.le
        have := nonneg_of_mul_nonneg_right (by rw [a1]; linarith : 0 ≤ (e - b) * _) g0
        linarith
      · have a1 := mul_nonneg f1.le (neg_nonneg.2 s); have a2 := mul_le_mul_of_nonneg_right q1 T2.le
        linarith
    · rcases le_total q 0 with s | s
      · have a1 : 0 ≤ (1 + c ^ 2 + b * e) * -q := mul_nonneg (by positivity) (neg_nonneg.2 s)
        have := mul_nonneg Q0 T2.le; linarith
      · have a1 := mul_nonneg f1.le (by positivity : 0 ≤ (e - b) * q + c)
        have : q ≤ Q := by have := mul_nonneg b2.le s; linarith
        have := mul_le_mul_of_nonneg_right this T2.le; linarith
  · have T1 := den1 q q2
    have f1 : 0 ≤ e - b - c * q := by have := mul_le_mul_of_nonneg_left q2 hc.le; linarith
    have HM : -M * (1 + b ^ 2) * (1 + e ^ 2 - e * c * q) ≤ -M * (1 + e ^ 2 - e * c * q) := by have := mul_nonneg (mul_pos M0 b2).le T1.le; linarith
    constructor
    · refine HM.trans ?_
      rcases le_total 0 (e * q + c) with s | s
      · have a1 : e * ((1 + c ^ 2 + b * e) * q - c * (e - b) + M * (1 + e ^ 2 - e * c * q)) = (e * q + c) * (1 + b * e) + (M * e - c) * (1 + e ^ 2 - e * c * q) := by ring
        have a2 := mul_nonneg s (by positivity : 0 ≤ 1 + b * e); have a3 := mul_nonneg (by have := mul_pos M0 hb; linarith : 0 ≤ M * e - c) T1.le
        have := nonneg_of_mul_nonneg_right (by rw [a1]; linarith : 0 ≤ e * _) e0
        linarith
      · have a1 := mul_nonneg f1 (neg_nonneg.2 s); have a2 := mul_le_mul_of_nonneg_right q1 T1.le
        linarith
    · rcases le_total q 0 with s | s
      · have a1 : 0 ≤ (1 + c ^ 2 + b * e) * -q := mul_nonneg (by positivity) (neg_nonneg.2 s)
        have := mul_nonneg Q0 T1.le; have := mul_pos hc g0; linarith
      · have a1 := mul_nonneg f1 (by positivity : 0 ≤ e * q + c)
        have := mul_le_mul_of_nonneg_right q2 T1.le; linarith
  · have := mul_pos H0 r0; linarith
  · change (if p = 3 then 1 / d else 1) ≠ 0; split_ifs; exacts [one_div_ne_zero d0, one_ne_zero]
  all_goals have three : ∀ p : Fin 5, p ≠ 0 → p ≠ 1 → p ≠ 4 → p = 2 ∨ p = 3 := by decide
  · rcases three p p0 p1 p4 with rfl | rfl
    · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), y2, one_smul]
    · rw [if_pos rfl, if_pos rfl, if_pos rfl, y3, smv]; congr 1; field_simp
  · rcases three p p0 p1 p4 with rfl | rfl
    · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      have Mc := mul_pos M0 hc; have Qc := mul_nonneg Q0 hc.le
      have e2 : 0 < e ^ 2 := by positivity
      have B1 := mul_le_mul_of_nonneg_right A1 e0.le; have B2 := mul_le_mul_of_nonneg_right A2 e0.le
      have C1 := mul_le_mul_of_nonneg_right M1 (mul_nonneg b2.le hc.le)
      have C2 := mul_le_mul_of_nonneg_right bb hb.le
      have D1 := mul_nonneg Qc e2.le
      refine ⟨hc, by linarith, by linarith, by linarith, by linarith, by have := mul_pos hc e2; linarith, by linarith, by have := mul_pos e0 (by positivity : 0 < 1 + c ^ 2); linarith, by linarith, by have := mul_pos e0 (by positivity : 0 < 1 + c ^ 2 + b * e); linarith⟩
    · rw [if_pos rfl, if_pos rfl, if_pos rfl]
      have t1 : (1 + e ^ 2) * 1 - c * (1 / d) - c * e * (b / d) = T := by rw [hT]; ring
      have t2 : (1 + c ^ 2) * (b / d) - e * (1 / d) - e * c * 1 = S := by rw [hS]; field_simp; ring
      have t3 : (1 + c ^ 2 + b * e) * (b / d) - (e + b * (e ^ 2 + c ^ 2)) * (1 / d) - (e - b) * c * 1 = X := by rw [hX]; field_simp; ring
      have t4 : b / d - b * (1 / d) = 0 := by ring
      refine ⟨one_pos, by linarith, by linarith, by rw [t4]; have := mul_pos M0 H0; linarith, by rw [t4]; linarith, by rw [t1]; exact T0, by rw [t1, t2]; exact S1, by rw [t1, t2]; have := mul_nonneg Q0 T0.le; linarith, by rw [t1, t3]; exact X1, by rw [t1, t3]; exact X2⟩
  · rcases three p p0 p1 p4 with rfl | rfl <;> rcases three q q0 q1 q4 with rfl | rfl
    · exact (lt_irrefl _ pq).elim
    · simp only [show ¬(2 : Fin 5) = 3 by decide, if_true, if_false]
      have : (1 + e ^ 2 + c ^ 2) * (1 * (1 / d) + 0 * (b / d) + c * 1) - (1 + e * 0 + c * c) * (1 / d + e * (b / d) + c * 1) = e * -S := by rw [hS]; field_simp; ring
      rw [this]; exact mul_pos e0 (neg_pos.2 S0)
    · exact absurd pq (by decide)
    · exact (lt_irrefl _ pq).elim

/-- **Case (2) of 064zc.** -/
theorem One.two {b c d e : ℝ} (h : One b c d e) (hb : 0 < b) (hc : 0 < c) (d0 : 0 < d) (e0 : 0 < e) (bc : b ≤ c) (h1 : (1 + b ^ 2) * c ^ 2 ≤ e * b) (h2 : (1 + c ^ 2) * b ^ 2 ≤ c * d) : False := by
  have two := (bc_two h hb hc).1
  have b2 : 0 < b ^ 2 := by positivity
  have c2 : 0 < c ^ 2 := by positivity
  have p := mul_pos hb hc
  have bb : 4 ≤ b ^ 2 * c ^ 2 := by have := mul_le_mul two two (by norm_num) p.le; linarith
  have cc2 : 2 ≤ c ^ 2 := by have := mul_le_mul_of_nonneg_right bc hc.le; linarith
  have be6 : 6 ≤ b * e := by linarith
  -- `e ≥ b c²`, `d ≥ c b²`
  have e1 : b * c ^ 2 ≤ e := le_of_mul_le_mul_right (by linarith) hb
  have d1 : c * b ^ 2 ≤ d := le_of_mul_le_mul_right (by linarith) hc
  have ec : 2 * c ≤ e := by have := mul_le_mul_of_nonneg_right two hc.le; linarith
  have db : 2 * b ≤ d := by have := mul_le_mul_of_nonneg_right two hb.le; linarith
  have de0 := mul_pos d0 e0
  have de : 3 * (b * c) ≤ d * e := by
    have a1 := mul_le_mul h1 h2 (by positivity) (mul_pos e0 hb).le
    have a2 : (b * c) * (3 * (b * c)) ≤ (b * c) * (d * e) := by
      have : 0 ≤ b ^ 2 * (c ^ 2 * c ^ 2 - 2 * c ^ 2) := mul_nonneg b2.le (by have := mul_le_mul_of_nonneg_right cc2 c2.le; linarith)
      have : 0 ≤ b ^ 2 * b ^ 2 * c ^ 2 * (1 + c ^ 2) := by positivity
      linarith
    exact le_of_mul_le_mul_left a2 p
  have e2 : 0 < e ^ 2 := by positivity
  -- `c(1+be) ≤ (7/18) d e²`
  have t1 : 18 * (c * (1 + b * e)) ≤ 7 * (d * e ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_left be6 hc.le
    have a2 := mul_le_mul_of_nonneg_right de e0.le
    linarith
  have T0 : 0 < d * (1 + e ^ 2) - c * (1 + b * e) := by have := mul_pos d0 e2; linarith
  have T1 : 11 * (d * e ^ 2) ≤ 18 * (d * (1 + e ^ 2) - c * (1 + b * e)) := by linarith
  have cde : c * d * e ≤ d * e ^ 2 / 2 := by have := mul_le_mul_of_nonneg_right ec de0.le; linarith
  have e6 : e ≤ d * e ^ 2 / 6 := by have := mul_le_mul_of_nonneg_right (by linarith : 6 ≤ d * e) e0.le; linarith
  have be2 : b * e ^ 2 ≤ d * e ^ 2 / 2 := by have := mul_le_mul_of_nonneg_right db e2.le; linarith
  have de2 := mul_pos d0 e2
  have BT : 11 * (d * e ^ 2) ≤ 9 * (b * c * (d * (1 + e ^ 2) - c * (1 + b * e))) := by have := mul_le_mul_of_nonneg_right two T0.le; linarith
  have Te : (1 + e ^ 2 - c * (1 + b * e) / d) * d = d * (1 + e ^ 2) - c * (1 + b * e) := by field_simp
  have dd : ∀ u : ℝ, 0 < u * d → 0 < u := fun u h => (mul_pos_iff_of_pos_right d0).1 h
  have bu : b / d * d = b := div_mul_cancel₀ _ d0.ne'
  have be' : b < e := by have := mul_le_mul_of_nonneg_left cc2 hb.le; linarith
  have bJ : b * (1 + c ^ 2) ≤ e := le_of_mul_le_mul_right (by have := pow_le_pow_left₀ hb.le bc 2; linarith : b * (1 + c ^ 2) * b ≤ e * b) hb
  refine h.three hb hc d0.ne' be' (by linarith) (b * c) (b / d) le_rfl ?_ (by positivity) ?_ _ rfl (dd _ (by rw [Te]; exact T0)) ?_ le_rfl _ rfl (div_neg_of_neg_of_pos (by have := mul_pos e0 (mul_pos hc d0); linarith) d0) ?_ _ rfl ?_ ?_
  · have : 1 ≤ b * (e - b) := by have := mul_le_mul_of_nonneg_left cc2 b2.le; linarith
    have := mul_le_mul_of_nonneg_left this hc.le; linarith
  · rw [← mul_div_assoc, div_lt_one d0]; refine lt_of_mul_lt_mul_left (?_ : c * _ < c * d) hc.le; linarith
  · have : 0 < b / d := by positivity
    linarith
  · rw [le_div_iff₀ d0, mul_assoc, Te]; have := mul_pos hb (by positivity : 0 < 1 + c ^ 2); linarith
  · rw [le_div_iff₀ d0, mul_assoc, Te]
    have := mul_nonneg b2.le (mul_pos p T0).le
    have := mul_pos hb (by positivity : 0 < 1 + b * e + c * d); linarith
  · have q : 0 < 1 + e ^ 2 - c * (1 + b * e) / d := dd _ (by rw [Te]; exact T0)
    have : (b - e) * (1 + b * e + c * d) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) d0.le
    have : 0 < b / d * (1 + e ^ 2 - c * (1 + b * e) / d) := by positivity
    linarith

/-- **Case (4) of 064zc.** -/
theorem One.four {b c d e : ℝ} (h : One b c d e) (hb : 0 < b) (hc : 0 < c) (d0 : d < 0) (bc : c < b) (eb : b < e) (h1 : b * e ≤ -(c * d)) : False := by
  have two := (bc_two h hb hc).1
  have e0 : 0 < e := by linarith
  have g0 : 0 < e - b := by linarith
  have hd : 0 < -d := by linarith
  have p := mul_pos hb hc
  have b2 : 0 < b ^ 2 := by positivity
  have c2 : 0 < c ^ 2 := by positivity
  have e2 : 0 < e ^ 2 := by positivity
  have bb : 4 ≤ b ^ 2 * c ^ 2 := by have := mul_le_mul two two (by norm_num) p.le; linarith
  have be2 : 2 < b * e := by have := mul_lt_mul_of_pos_left (bc.trans eb) hb; linarith
  have be0 := mul_pos hb e0
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + e ^ 2 - c * (1 + b * e) / d := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (b - e) * (1 + b * e + c * d) / d := ⟨_, rfl⟩
  have Te : T * -d = -d * (1 + e ^ 2) + c * (1 + b * e) := by rw [hT]; field_simp [d0.ne]; ring
  have Xe : X * -d = (e - b) * (1 + b * e + c * d) := by rw [hX]; field_simp [d0.ne]; ring
  have dd : ∀ u v : ℝ, u * -d ≤ v * -d → u ≤ v := fun u v h => le_of_mul_le_mul_right h hd
  have T0 : 0 < T := by rw [hT, show 1 + e ^ 2 - c * (1 + b * e) / d = 1 + e ^ 2 + c * (1 + b * e) / -d by rw [div_neg]; ring]; positivity
  have T1 : b * e * (1 + e ^ 2) < c * (T * -d) := by
    rw [Te]; have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + e ^ 2); have := mul_pos c2 (by positivity : 0 < 1 + b * e); linarith
  have X3 : X * -d ≤ e - b := by rw [Xe]; have := mul_le_mul_of_nonneg_left (by linarith : 1 + b * e + c * d ≤ 1) g0.le; linarith
  have MX : ∀ M, 0 < M → M * c * (e - b) ≤ b * e * (1 + e ^ 2) → M * X < T := fun M M0 h => by
    refine lt_of_mul_lt_mul_right (?_ : M * X * (c * -d) < T * (c * -d)) (mul_pos hc hd).le
    have := mul_le_mul_of_nonneg_left X3 (mul_pos M0 hc).le; linarith
  have X0 : -(e * c) ≤ X := dd _ _ (by rw [Xe]; have := mul_pos g0 be0; have := mul_pos p hd; linarith)
  have bT : e * c ≤ b * c * (1 + e ^ 2) := by have := mul_pos p (by positivity : (0:ℝ) < 1); have := mul_le_mul_of_nonneg_right be2.le (mul_pos hc e0).le; have := mul_pos hc e0; linarith
  have Tl : 1 + e ^ 2 ≤ T := by
    refine dd _ _ ?_
    rw [Te]; have : 0 < c * (1 + b * e) := by positivity
    linarith
  have bTT : b * c * (1 + e ^ 2) ≤ b * c * T := mul_le_mul_of_nonneg_left Tl p.le
  obtain ⟨M, hM⟩ : ∃ M, M = max (b * c) (c / (e - b)) := ⟨_, rfl⟩
  have M1 : b * c ≤ M := by rw [hM]; exact le_max_left _ _
  have M0 : 0 < M := by linarith
  have MT := mul_le_mul_of_nonneg_right M1 T0.le
  have M2 : M * X < T := by
    have a1 : b * c * X < T := MX _ p (by
      have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (bc.trans eb).le 2) (mul_pos hb g0).le
      have := mul_pos (mul_pos hb hb) e2; linarith)
    have a2 : c / (e - b) * X < T := MX _ (by positivity) (by
      rw [show c / (e - b) * c * (e - b) = c ^ 2 by field_simp]
      have a := pow_le_pow_left₀ hc.le (bc.trans eb).le 2
      have := mul_le_mul_of_nonneg_right be2.le (by positivity : 0 ≤ 1 + e ^ 2); linarith)
    rw [hM]; rcases max_choice (b * c) (c / (e - b)) with q | q <;> rw [q] <;> assumption
  have db : b * (c * (b * e)) ≤ b * (c * (-(c * d))) := by have := mul_le_mul_of_nonneg_left h1 p.le; linarith
  refine h.three hb hc d0.ne eb be2.le M (max 0 (X / T)) M1 ?_ (le_max_left _ _) ?_ T hT T0 ?_ ?_ _ rfl ?_ ?_ X hX ?_ ?_
  · have : c / (e - b) ≤ M := by rw [hM]; exact le_max_right _ _
    exact (div_le_iff₀ g0).1 this
  · rcases max_choice 0 (X / T) with q | q <;> rw [q]
    · rw [mul_zero]; exact one_pos
    · rw [← mul_div_assoc, div_lt_one T0]; exact M2
  · refine dd _ _ ?_
    rw [show b / d * -d = -b by field_simp [d0.ne]]
    have a1 := mul_le_mul_of_nonneg_right M1 hd.le
    have a2 := mul_le_mul_of_nonneg_left h1 hb.le
    have a3 := mul_lt_mul_of_pos_left be2 hb
    linarith
  · exact (div_neg_of_pos_of_neg hb d0).le.trans (le_max_left _ _)
  · refine div_neg_of_pos_of_neg ?_ d0
    have := mul_le_mul_of_nonneg_left h1 e0.le; have := mul_pos hb c2; have := mul_lt_mul_of_pos_left be2 e0; linarith
  · refine dd _ _ ?_
    rw [show (b * (1 + c ^ 2) - e * (1 + c * d)) / d * -d = -(b * (1 + c ^ 2) - e * (1 + c * d)) by field_simp [d0.ne]]
    have a1 := mul_le_mul_of_nonneg_right MT hd.le
    have a2 := mul_le_mul_of_nonneg_right bT hd.le
    have a3 : b * c * (T * -d) = b * c * (-d * (1 + e ^ 2)) + b * c ^ 2 + b ^ 2 * c ^ 2 * e := by rw [Te]; ring
    have a4 := mul_le_mul_of_nonneg_right bb e0.le
    linarith
  · have := mul_nonneg b2.le (mul_pos M0 T0).le; linarith
  · calc X = X / T * T := (div_mul_cancel₀ _ T0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) T0.le

/-- `d < 0 < b < e`. -/
theorem One.mixed {b c d e : ℝ} (h : One b c d e) (hb : 0 < b) (hc : 0 < c) (d0 : d < 0) (eb : b < e) : False := by
  have two := (bc_two h hb hc).1
  have e0 : 0 < e := by linarith
  have hd : 0 < -d := by linarith
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have c2 : 0 < c ^ 2 := by positivity
  have p := mul_pos hb hc
  have ce := mul_pos hc e0
  have cd : 0 < c - d := by linarith
  have JB := mul_pos J0 hb
  have V : e / c * c = e := div_mul_cancel₀ _ hc.ne'
  by_cases w3 : (1 + c ^ 2) * b * e < c ^ 2 * (1 + c ^ 2 + e ^ 2)
  · have n1 : (1 + c ^ 2) * b / c * c = (1 + c ^ 2) * b := div_mul_cancel₀ _ hc.ne'
    obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = (1 + c ^ 2) * b / c := ⟨_, rfl⟩
    rw [← hn₁] at n1
    have n10 : 0 < n₁ := by rw [hn₁]; positivity
    obtain ⟨n₂, hn₂⟩ : ∃ n₂, n₂ = max n₁ (c * e) := ⟨_, rfl⟩
    have g1 : n₁ ≤ n₂ := by rw [hn₂]; exact le_max_left _ _
    have g2 : c * e ≤ n₂ := by rw [hn₂]; exact le_max_right _ _
    have g1c := mul_le_mul_of_nonneg_right g1 hc.le
    have nb : b * c ≤ n₁ := le_of_mul_le_mul_right (by linarith : b * c * c ≤ n₁ * c) hc
    have k1 : n₁ * (e / c) < 1 + c ^ 2 + e ^ 2 := by
      rw [hn₁, div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith
    refine h.ce hb hc (by linarith) 0 n₁ (e / c) n₂ le_rfl (by positivity) n10.le ?_ V.ge n1.ge ?_ ?_ ?_ ?_ ?_ ?_ nb (nb.trans g1) (by rw [mul_zero]; exact J0) ?_ k1 (by rw [mul_zero]; positivity)
    · have := mul_pos n10 hc; linarith
    · linarith
    · rw [V]; linarith
    · have : n₁ * (c - d) ^ 2 = (1 + c ^ 2) * b * (c - d) + n₁ * -d * (c - d) := by rw [← n1]; ring
      have := mul_pos (mul_pos n10 hd) cd; linarith
    · have := mul_pos JB cd; linarith
    · have a1 := mul_le_mul_of_nonneg_right g2 hd.le
      have a2 : (1 + c ^ 2) * b - e * (1 + c * d) ≤ n₂ * (c - d) := by linarith
      have := mul_le_mul_of_nonneg_right a2 cd.le; linarith
    · have a2 : e * (1 + c * d) - (1 + c ^ 2) * b ≤ e / c * (c - d) := by
        have : 0 < e / c * -d := by positivity
        have := mul_pos ce hd; linarith
      have := mul_le_mul_of_nonneg_right a2 cd.le; linarith
    · rw [hn₂]; rcases max_choice n₁ (c * e) with q | q <;> rw [q]
      · exact k1
      · rw [show c * e * (e / c) = e ^ 2 by field_simp]; linarith
  have w3 := not_lt.1 w3
  -- `b² J ≥ 4 c⁴`
  have am : 4 * c ^ 2 * c ^ 2 ≤ b ^ 2 * (1 + c ^ 2) := by
    have a1 := pow_le_pow_left₀ (by positivity) w3 2
    have a2 : 4 * ((1 + c ^ 2) * e ^ 2) ≤ (1 + c ^ 2 + e ^ 2) ^ 2 := by have := sq_nonneg (1 + c ^ 2 - e ^ 2); linarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ c ^ 2 * c ^ 2)
    refine le_of_mul_le_mul_right (?_ : _ * ((1 + c ^ 2) * e ^ 2) ≤ _ * ((1 + c ^ 2) * e ^ 2)) (by positivity); linarith
  have cb : c < b := by
    by_contra n; have n := not_lt.1 n
    have a1 := pow_le_pow_left₀ hb.le n 2
    have a2 := mul_le_mul_of_nonneg_right n hc.le
    have a3 := mul_le_mul_of_nonneg_right a1 J0.le
    have a4 := mul_le_mul_of_nonneg_right (by linarith : 2 ≤ c ^ 2) c2.le
    linarith
  have be2 : 2 < b * e := by have := mul_lt_mul_of_pos_left (cb.trans eb) hb; linarith
  by_cases h1 : b * e ≤ -(c * d)
  · exact h.four hb hc d0 cb eb h1
  have h1 := not_le.1 h1
  have be0 := mul_pos hb e0
  refine h.swap.ab hc hb e0.ne' (c / e) (max (-d / b) ((c - d) / (b * (1 + c ^ 2)))) (by positivity) (le_max_of_le_left (by positivity)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases max_choice (-d / b) ((c - d) / (b * (1 + c ^ 2))) with q | q <;> rw [q, div_mul_div_comm, div_lt_one (by positivity)]
    · linarith
    · have := mul_lt_mul_of_pos_left be2 c2; linarith
  · have a1 := mul_le_mul_of_nonneg_left (le_max_right (-d / b) ((c - d) / (b * (1 + c ^ 2)))) (mul_pos J0 hb).le
    rw [show (1 + c ^ 2) * b * ((c - d) / (b * (1 + c ^ 2))) = c - d by field_simp] at a1; linarith
  · have : 0 ≤ max (-d / b) ((c - d) / (b * (1 + c ^ 2))) * e ^ 2 := mul_nonneg (le_max_of_le_left (by positivity)) (sq_nonneg e)
    linarith
  · rw [show c / e * e ^ 2 = c * e by field_simp]
  · have a1 := mul_le_mul_of_nonneg_right (le_max_left (-d / b) ((c - d) / (b * (1 + c ^ 2)))) hb.le
    rw [div_mul_cancel₀ _ hb.ne'] at a1; linarith
  · have : 0 < c / e * b := by positivity
    linarith
  · have a1 := mul_le_mul_of_nonneg_left (le_max_right (-d / b) ((c - d) / (b * (1 + c ^ 2)))) (mul_pos J0 hb).le
    rw [show (1 + c ^ 2) * b * ((c - d) / (b * (1 + c ^ 2))) = c - d by field_simp] at a1; linarith

/-- **064zc in coordinates.** -/
theorem One.false {b c d e : ℝ} (h : One b c d e) (hb : 0 < b) (hc : 0 < c) : False := by
  obtain ⟨-, d0, e0⟩ := bc_two h hb hc
  have neg : ∀ {b c d e : ℝ}, One b c d e → 0 < b → 0 < c → d < 0 → 0 < e → False := fun {b c d e} h hb hc d0 e0 => by
    rcases lt_trichotomy e b with q | q | q
    · exact h.swap.neg_small hc hb e0 q d0
    · subst q; exact h.equal hb hc d0
    · exact h.mixed hb hc d0 q
  rcases lt_or_gt_of_ne d0 with d1 | d1 <;> rcases lt_or_gt_of_ne e0 with e1 | e1
  · exact h.both_neg hb hc d1 e1
  · exact neg h hb hc d1 e1
  · exact neg h.swap hc hb e1 d1
  · rcases le_total b c with q | q
    · obtain ⟨a1, a2⟩ := h.both_pos hb hc d1 e1 q; exact h.two hb hc d1 e1 q a1 a2
    · obtain ⟨a1, a2⟩ := h.swap.both_pos hc hb e1 d1 q; exact h.swap.two hc hb e1 d1 q a1 a2

/-- **064zc: type 1 is impossible.** -/
theorem type_one {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 2)) (rB : R x (z 1) (z 0) (z 3)) (rC : R x (z 2) (z 0) (z 4)) : False := by
  obtain ⟨y, l, b, c, s, hb, hc, y0, y1, y2, one, -⟩ := normal k.sys.rays (k.non 0 1 (by decide)) (k.non 0 2 (by decide)) (k.inj 0 1 (by decide)) (k.inj 0 2 (by decide)) rA
  have rB' := s.R.2 rB
  have rC' := s.R.2 rC
  have y3 := second_coordinate hb y0 y1 (one _ (k.non 0 3 (by decide))) rB'
  have e0 := one _ (k.non 0 4 (by decide))
  have y4 : y (z 4) = !₂[1, y (z 4) 1, c] := by
    unfold R at rC'
    rw [y0, y2, inner_eq, inner_eq, inner_eq, inner_eq] at rC'
    simp [e0] at rC'
    have : y (z 4) 2 = c := (rC'.resolve_right hc.ne').symm
    conv_lhs => rw [eta (y (z 4)), e0, this]
  exact One.false ⟨V, y, F, t₀, z, ax, k.same s, y0, y1, y2, y3, y4⟩ hb hc

end FirstTypes
