import PointsBack.Tests

/-! # Type 2, the three-star test dropping `A`, `C`, `D` (064zg, section 2), and the equality case by type 5 -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes

namespace PointsBack

/-- The interval test of 064ze, section 5, with an interior `(1,v,g)` beyond `(1,u,0)`: the conditions on the two cross projections are automatic. -/
theorem far_test {V : Type} {y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five y F t₀ single z ax) {m n o : Fin 5} (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o) {j : Fin 3} (hj : ∀ p, p ≠ m → p ≠ n → p ≠ o → single p ≠ some j)
    {b e f M Q : ℝ} (y0 : y (z m) = !₂[1, 0, 0]) (y1 : y (z n) = !₂[1, b, 0]) (y4 : y (z o) = !₂[1, e, f]) (hb : 0 < b) (eb : b < e) (M0 : 0 ≤ M) (Q0 : 0 ≤ Q) (MQ : M * Q < 1)
    (g1 : f ≤ M * e) (g2 : -f ≤ Q * e) (g3 : f ≤ M * (e - b)) (g4 : (1 + b ^ 2) * -f ≤ Q * (e - b))
    (r : ℝ) (r1 : -M ≤ r) (hf : (r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax j) = κ • !₂[0, r, 1]) ∨ ((1 + b ^ 2) * r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax j) = κ • !₂[-(b * r), r, 1]))
    (ε α β γ : Fin 5 → ℝ) (ε0 : ∀ p, ε p ≠ 0) (ev : ∀ p, p ≠ m → p ≠ n → p ≠ o → ε p • y (z p) = !₂[α p, β p, γ p]) (ok : ∀ p, p ≠ m → p ≠ n → p ≠ o → Ok b e f M Q (α p) (β p) (γ p))
    (pos : ∀ p q, p ≠ m → p ≠ n → p ≠ o → q ≠ m → q ≠ n → q ≠ o → p < q → 0 < (1 + e ^ 2 + f ^ 2) * (α p * α q + β p * β q + γ p * γ q) - (α p + e * β p + f * γ p) * (α q + e * β q + f * γ q)) : False := by
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have b2 : 0 < b ^ 2 := by positivity
  have e0 : 0 < e := by linarith
  have g0 : 0 < e - b := by linarith
  have HM : ∀ T : ℝ, 0 < T → -M * (1 + b ^ 2) * T ≤ -M * T := fun T h => by have := mul_nonneg (mul_nonneg M0 b2.le) h.le; linarith
  have fq : ∀ q, -M ≤ q → q ≤ Q → f * q < e - b := fun q q1 q2 => by
    have m := mul_lt_mul_of_pos_right MQ g0
    rcases le_total 0 f with s | s
    · have := mul_le_mul_of_nonneg_left q2 s; have := mul_le_mul_of_nonneg_right g3 Q0; linarith
    · have a1 := mul_le_mul_of_nonneg_left q1 (neg_nonneg.2 s)
      have a2 : -f ≤ Q * (e - b) := by have := mul_nonneg b2.le (neg_nonneg.2 s); linarith
      have := mul_le_mul_of_nonneg_right a2 M0; linarith
  have le : ∀ q, -M ≤ q → (1 + b ^ 2) * q ≤ Q → q ≤ Q := fun q _ h => by
    rcases le_total 0 q with s | s
    · have := mul_nonneg b2.le s; linarith
    · linarith
  have d1 : ∀ q, -M ≤ q → q ≤ Q → 0 < 1 + e ^ 2 - e * f * q := fun q q1 q2 => by
    have := mul_lt_mul_of_pos_left (fq q q1 q2) e0; have := mul_pos e0 hb; linarith
  have d2 : ∀ q, -M ≤ q → q ≤ Q → 0 < 1 + e ^ 2 - f * (e - b) * q := fun q q1 q2 => by
    have := mul_lt_mul_of_pos_left (fq q q1 q2) g0; have := mul_pos (mul_pos hb g0) one_pos; have := mul_pos e0 hb; linarith
  have s1 : ∀ r d : ℝ, 0 < d → (-M ≤ -(r / d) ↔ r ≤ M * d) := fun r d hd => by rw [neg_le_neg_iff, div_le_iff₀ hd]
  have be0 : 0 ≤ 1 + b * e := by positivity
  refine interval k mn mo no hj y0 y1 y4 M0 Q0 MQ (-(f / e)) (-(f / (e - b))) (by field_simp) ((s1 _ _ e0).2 g1) ?_ (by field_simp) ((s1 _ _ g0).2 g3) ?_ d1
    (fun q q1 q2 => d2 q q1 (le q q1 q2)) (fun q q1 q2 => ?_) (fun q q1 q2 => ?_) r r1 hf ε α β γ ε0 ev ok pos
  · rw [← neg_div, div_le_iff₀ e0]; exact g2
  · rw [← neg_div, ← mul_div_assoc, div_le_iff₀ g0]; exact g4
  · have q3 := le q q1 q2
    have f1 := fq q q1 q3
    refine betw (s := -(f / (e - b))) (k₁ := 1 + b * e) (k₂ := (e - f * q) * (e - b)) (d2 q q1 q3) (by field_simp; ring) (by field_simp; ring) be0 (mul_nonneg (by linarith) g0.le) q1 q3 ((s1 _ _ g0).2 g3) ?_
    rw [← neg_div, div_le_iff₀ g0]
    rcases le_total 0 f with s | s
    · have := mul_nonneg Q0 g0.le; linarith
    · have := mul_nonneg b2.le (neg_nonneg.2 s); linarith
  · have f1 := fq q q1 q2
    have T := d1 q q1 q2
    obtain ⟨a1, a2⟩ := betw (val := (1 + f ^ 2 + b * e) * q - f * (e - b)) (s := -(f / e)) (k₁ := 1 + b * e) (k₂ := (e - b - f * q) * e) T (by field_simp; ring) (by field_simp; ring) be0 (mul_nonneg (by linarith) e0.le) q1 q2 ((s1 _ _ e0).2 g1) (by rw [← neg_div, div_le_iff₀ e0]; exact g2)
    exact ⟨(HM _ T).trans a1, a2⟩

/-- A number just below `β` with four prescribed lower bounds. -/
theorem below {β p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ : ℝ} (h1 : 0 < q₁) (h2 : 0 < q₂) (h3 : 0 < q₃) (h4 : 0 < q₄) (g1 : p₁ < β * q₁) (g2 : p₂ < β * q₂) (g3 : p₃ < β * q₃) (g4 : p₄ < β * q₄) :
    ∃ Q, Q < β ∧ p₁ ≤ Q * q₁ ∧ p₂ ≤ Q * q₂ ∧ p₃ ≤ Q * q₃ ∧ p₄ ≤ Q * q₄ := by
  refine ⟨max (max (p₁ / q₁) (p₂ / q₂)) (max (p₃ / q₃) (p₄ / q₄)), ?_, ?_, ?_, ?_, ?_⟩
  · exact max_lt (max_lt ((div_lt_iff₀ h1).2 g1) ((div_lt_iff₀ h2).2 g2)) (max_lt ((div_lt_iff₀ h3).2 g3) ((div_lt_iff₀ h4).2 g4))
  · rw [← div_le_iff₀ h1]; exact (le_max_left _ _).trans (le_max_left _ _)
  · rw [← div_le_iff₀ h2]; exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [← div_le_iff₀ h3]; exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [← div_le_iff₀ h4]; exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Section 2**: drop `A`, `C`, `D`; `σ = ±1` is the sign of `x`.  Conditions (2), (3), (4). -/
theorem Two.acd {b c V x y : ℝ} (h : Two b c V x y) (σ : ℝ) (σ2 : σ ^ 2 = 1) (x0 : 0 < σ * x) (h1 : -(σ * x) ≤ c ^ 2 * (σ * y)) (h2 : σ * y < b ^ 2 * (σ * x)) (h3 : -((1 + c ^ 2) * (σ * x)) ≤ c ^ 2 * (σ * (y - 1))) (h4 : σ * (y - 1) < b ^ 2 * (σ * x))
    (h5 : σ * ((1 + b ^ 2) * y - V * (1 + b ^ 2 * x)) < 0) (h6 : 0 < σ * (x - 1 + c ^ 2 * V * (V * x - y))) (h7 : 0 ≤ σ * (((1 + b ^ 2) * (1 + c ^ 2)) ^ 2 * (x - 1) + b ^ 2 * (1 + (V - 1) * x - y))) : False := by
  have V1 := h.V0
  obtain ⟨hb, hc, hV, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, ⟨κ, κ0, hf⟩, -, -⟩ := axes k hb hc y0 y1 y2
  have b2 := pow_pos hb 2; have c2 := pow_pos hc 2
  have V0 : 0 < V := by linarith
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have hbc := mul_pos hb hc
  have σ0 : σ ≠ 0 := by rintro rfl; norm_num at σ2
  -- exchange the last two coordinates
  let u' : Y → E := fun v => !₂[u v 0, u v 2, u v 1]
  have sm : Same u u' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [u']; ring⟩
  have k' := k.same sm
  have ev : ∀ v a b c, u v = !₂[a, b, c] → u' v = !₂[a, c, b] := fun v a b c h => by change !₂[_, _, _] = _; rw [h]; simp
  have hf' : u' (ax 0) = (κ * t) • !₂[0, 1 / t, 1] := by rw [ev _ _ _ _ (hf.trans (smv _ _ _ _)), smv]; exact PairTypes.v3 (by ring) (by field_simp) (by ring)
  obtain ⟨d, hd⟩ : ∃ d, d = c * V := ⟨_, rfl⟩
  have cd : c * d = b ^ 2 + c ^ 2 + b ^ 2 * c ^ 2 := by rw [hd, ← hV]; ring
  have dc : c < d := by rw [hd]; have := mul_pos hc (by linarith : 0 < V - 1); linarith
  have d0 : 0 < d := by linarith
  have cHd : c * (1 + b ^ 2) ≤ d := by rw [hd]; exact mul_le_mul_of_nonneg_left V1.le hc.le
  obtain ⟨T, hT⟩ : ∃ T, T = σ * ((1 + d ^ 2) * (b * x) - b * 1 - b * d * (c * y)) := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT, hd]; have := mul_pos hb h6; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = σ * ((1 + b ^ 2 + c * d) * (c * y) - (d + c * (d ^ 2 + b ^ 2)) * 1 - (d - c) * b * (b * x)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = σ * ((1 + b ^ 2) * (c * y) - d * 1 - d * b * (b * x)) := ⟨_, rfl⟩
  have K0 : K < 0 := by rw [hK, hd]; have := mul_pos hc (neg_pos.2 h5); linarith
  -- lower bound for `L`
  have L1 : -(1 + c ^ 2) * T ≤ b * c * L := by
    have e : b * c * L + (1 + c ^ 2) * T = b * (σ * (((1 + b ^ 2) * (1 + c ^ 2)) ^ 2 * (x - 1) + b ^ 2 * (1 + (V - 1) * x - y))) := by
      rw [hL, hT, hd]
      have e1 : V = (b ^ 2 + c ^ 2 + b ^ 2 * c ^ 2) / c ^ 2 := by field_simp; linarith
      rw [e1]; field_simp; ring
    have := mul_nonneg hb.le h7; linarith
  have L2 : b * L = (1 + c * d) * b * K / (1 + b ^ 2) * 1 + (L - (1 + c * d) * K / (1 + b ^ 2)) * b := by ring
  -- the map to the second plane: `L = (1+cd) K + b c T`
  have L3 : L = (1 + c * d) * K + b * c * T := by rw [hL, hK, hT]; ring
  have cd0 := mul_pos hc d0
  have L4 : L < b * c * T := by have := mul_pos (by linarith : 0 < 1 + c * d) (neg_pos.2 K0); linarith
  have Ldc : (d - c) * L = (d - c) * (1 + c * d) * K + (d - c) * (b * c * T) := by rw [L3]; ring
  have bt1 : 1 < b * c * t := by rw [tt]; have := pow_pos t0 2; linarith
  have E1 : 0 < σ * (b * x) := by have := mul_pos hb x0; linarith
  obtain ⟨Q, Q1, Q2, Q3, Q4, Q5⟩ := below (β := b * c) E1 E1 T0 t0 (p₁ := σ * (c * y)) (p₂ := σ * (c * y) - c * σ) (p₃ := L) (p₄ := 1)
    (by have := mul_lt_mul_of_pos_left h2 hc; linarith) (by have := mul_lt_mul_of_pos_left h4 hc; linarith) L4 bt1
  have Q0 : 0 < Q := by by_contra n; have := mul_nonneg (neg_nonneg.2 (not_lt.1 n)) t0.le; linarith
  obtain ⟨M, hM⟩ : ∃ M, M = 1 / (b * c) := ⟨_, rfl⟩
  have Mb : M * (b * c) = 1 := by rw [hM]; field_simp
  have M0 : 0 < M := by rw [hM]; positivity
  have MQ : M * Q < 1 := by have := mul_lt_mul_of_pos_left Q1 M0; linarith
  have dv : ∀ u v : ℝ, u ≤ b * c * v → M * u ≤ v := fun u v h => by have h' := mul_le_mul_of_nonneg_left h M0.le; have e : M * (b * c * v) = v := by rw [← mul_assoc, Mb, one_mul]
                                                                    linarith
  have dv' : ∀ u v : ℝ, b * c * v ≤ u → v ≤ M * u := fun u v h => by have h' := mul_le_mul_of_nonneg_left h M0.le; have e : M * (b * c * v) = v := by rw [← mul_assoc, Mb, one_mul]
                                                                     linarith
  have okB : Ok c d b M Q 1 0 b := by
    have bd2 := mul_pos hb (pow_pos d0 2)
    have g1 := mul_le_mul_of_nonneg_left cHd d0.le
    have Hd := mul_pos d0 H0
    have t : (1 + d ^ 2) * b - b * 1 - b * d * 0 = b * d ^ 2 := by ring
    refine ⟨hb, by have := mul_pos M0 hb; linarith, by positivity, ?_, by have := mul_pos Q0 hb; linarith, by rw [t]; exact bd2, ?_, ?_, ?_, ?_⟩ <;> try rw [t]
    · have := dv' ((1 + c ^ 2) * b) c (by have := mul_pos hb one_pos; linarith); linarith
    · have := dv' (b * d ^ 2) (d * (1 + b ^ 2)) (by have := mul_le_mul_of_nonneg_left g1 hb.le; linarith); linarith
    · have := mul_pos Q0 bd2; linarith
    · have := dv' ((1 + c ^ 2) * (b * d ^ 2)) (d + c * (d ^ 2 + b ^ 2) + (d - c) * b * b) (by have := mul_le_mul_of_nonneg_left g1 hb.le; linarith); linarith
    · have := mul_pos Q0 bd2; have : 0 < c * (d ^ 2 + b ^ 2) := by positivity
      have := mul_pos (mul_pos (sub_pos.2 dc) hb) hb; linarith
  have okE : Ok c d b M Q (σ * 1) (σ * (c * y)) (σ * (b * x)) := by
    have t : (1 + d ^ 2) * (σ * (b * x)) - b * (σ * 1) - b * d * (σ * (c * y)) = T := by rw [hT]; ring
    have t1 : (1 + b ^ 2) * (σ * (c * y)) - d * (σ * 1) - d * b * (σ * (b * x)) = K := by rw [hK]; ring
    have t2 : (1 + b ^ 2 + c * d) * (σ * (c * y)) - (d + c * (d ^ 2 + b ^ 2)) * (σ * 1) - (d - c) * b * (σ * (b * x)) = L := by rw [hL]; ring
    refine ⟨E1, ?_, Q2, ?_, by linarith, by rw [t]; exact T0, ?_, ?_, ?_, ?_⟩ <;> try rw [t]
    · have := dv' (σ * (b * x)) (-(σ * (c * y))) (by have := mul_le_mul_of_nonneg_left h1 hb.le; linarith); linarith
    · have := dv' ((1 + c ^ 2) * (σ * (b * x))) (-(σ * (c * y)) + c * σ) (by have := mul_le_mul_of_nonneg_left h3 hb.le; linarith); linarith
    · rw [t1]
      -- `K (d - c) ≥ -b T` or `K ≥ L`
      have j1 := dv' ((1 + c ^ 2) * T) (-L) (by linarith)
      by_contra n
      have n1 := not_lt.1 fun q => n q.le
      have n2 : b * c * K ≤ -T := by
        have := mul_le_mul_of_nonneg_left n1 hbc.le
        have e : b * c * (-M * T) = -T := by linear_combination (-T) * Mb
        linarith
      have n3 := mul_le_mul_of_nonneg_left n2 (by linarith : 0 ≤ 1 + c * d)
      have n4 : b * c * L = (1 + c * d) * (b * c * K) + b ^ 2 * c ^ 2 * T := by rw [L3]; ring
      have n5 := mul_pos b2 T0
      have n6 : (1 + c * d) * T = (1 + b ^ 2) * (1 + c ^ 2) * T := by rw [cd]; ring
      linarith
    · rw [t1]; have := mul_pos Q0 T0; linarith
    · rw [t2]; have := dv' ((1 + c ^ 2) * T) (-L) (by linarith); linarith
    · rw [t2]; exact Q4
  refine far_test k' (m := 0) (n := 2) (o := 3) (by decide) (by decide) (by decide) (j := 0) (by decide) (ev _ _ _ _ y0) (ev _ _ _ _ y2) ((ev _ _ _ _ y3).trans (by rw [hd])) hc dc M0.le Q0.le MQ
    (dv' d b (by linarith [mul_pos b2 J0])) (by have := mul_pos Q0 d0; linarith) (dv' (d - c) b (by
      refine le_of_mul_le_mul_left (?_ : c * _ ≤ c * _) hc; have : 0 ≤ b ^ 2 := b2.le; linarith)) (by have := mul_pos Q0 (sub_pos.2 dc); have := mul_pos J0 hb; linarith)
    (1 / t) (by have : 0 < 1 / t := by positivity
                linarith) (Or.inl ⟨by rw [div_le_iff₀ t0]; exact Q5, κ * t, mul_ne_zero κ0 t0.ne', hf'⟩)
    (fun p => if p = 4 then σ else 1) (fun p => if p = 4 then σ * 1 else 1) (fun p => if p = 4 then σ * (c * y) else 0) (fun p => if p = 4 then σ * (b * x) else b) (fun p => by split_ifs; exacts [σ0, one_ne_zero]) (fun p p0 p1 p4 => ?_) (fun p p0 p1 p4 => ?_) (fun p q p0 p1 p4 q0 q1 q4 pq => ?_)
  all_goals have three : ∀ p : Fin 5, p ≠ 0 → p ≠ 2 → p ≠ 3 → p = 1 ∨ p = 4 := by decide
  · rcases three p p0 p1 p4 with rfl | rfl
    · simp only [show ¬(1 : Fin 5) = 4 by decide, if_false]; rw [ev _ _ _ _ y1, one_smul]
    · simp only [if_true]; rw [ev _ _ _ _ y4, smv]
  · rcases three p p0 p1 p4 with rfl | rfl
    · simp only [show ¬(1 : Fin 5) = 4 by decide, if_false]; exact okB
    · simp only [if_true]; exact okE
  · rcases three p p0 p1 p4 with rfl | rfl <;> rcases three q q0 q1 q4 with rfl | rfl
    · exact (lt_irrefl _ pq).elim
    · simp only [show ¬(1 : Fin 5) = 4 by decide, if_true, if_false]
      have := mul_pos d0 (neg_pos.2 K0); rw [hK] at this; linarith
    · exact absurd pq (by decide)
    · exact (lt_irrefl _ pq).elim

/-- **The equality case of section 4**: then `R(B,C,E)`, and the words are those of type 5. -/
theorem Two.five {b c V x y : ℝ} (h : Two b c V x y) (e : c ^ 2 * ((1 + b ^ 2) * y) = -(b ^ 2 * (1 - x))) : False := by
  obtain ⟨hb, hc, hV, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  have k' := k.perm (pat' := single) (σ := ![0, 2, 1, 3, 4]) (τ := ![0, 2, 1]) (by decide) (by decide) (by decide) (by decide)
  refine PairTypes.type_five k' ?_ ?_ ?_
  · change R u (z 0) (z 2) (z 1); unfold R; rw [y0, y1, y2, ip3, ip3, ip3, ip3]; ring
  · change R u (z 2) (z 1) (z 3); unfold R; rw [y1, y2, y3, ip3, ip3, ip3, ip3]; linarith
  · change R u (z 1) (z 2) (z 4); unfold R; rw [y1, y2, y4, ip3, ip3, ip3, ip3]; linarith

end PointsBack
