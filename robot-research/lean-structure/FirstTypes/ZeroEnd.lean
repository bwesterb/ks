import FirstTypes.Zero

/-! # Type 0, three stars (064ze, sections 3, 5-7), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools

namespace FirstTypes

/-- A value between two bounds from two linear identities (formula (4) of 064ze). -/
theorem betw {lo hi s q T val k₁ k₂ : ℝ} (T0 : 0 < T) (h1 : val - s * T = k₁ * (q - s)) (h2 : val - q * T = -(k₂ * (q - s))) (k10 : 0 ≤ k₁) (k20 : 0 ≤ k₂) (q1 : lo ≤ q) (q2 : q ≤ hi) (s1 : lo ≤ s) (s2 : s ≤ hi) :
    lo * T ≤ val ∧ val ≤ hi * T := by
  have a1 := mul_le_mul_of_nonneg_right q1 T0.le; have a2 := mul_le_mul_of_nonneg_right q2 T0.le
  have a3 := mul_le_mul_of_nonneg_right s1 T0.le; have a4 := mul_le_mul_of_nonneg_right s2 T0.le
  rcases le_total s q with h | h
  · have b1 := mul_nonneg k10 (sub_nonneg.2 h); have b2 := mul_nonneg k20 (sub_nonneg.2 h); constructor <;> linarith
  · have b1 := mul_nonneg k10 (sub_nonneg.2 h); have b2 := mul_nonneg k20 (sub_nonneg.2 h); constructor <;> linarith

/-- **064ze, section 6** with free `M`, `Q`. -/
theorem Zero.outer {b c e f : ℝ} {V : Type} {y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five y F t₀ single z ax)
    (y0 : y (z 0) = !₂[1, 0, 0]) (y1 : y (z 1) = !₂[1, b, 0]) (y2 : y (z 2) = !₂[1, 0, c]) (y3 : y (z 3) = !₂[1, b, c]) (y4 : y (z 4) = !₂[1, e, f])
    (hb : 0 < b) (eb : b < e) (M Q : ℝ) (M0 : 0 ≤ M) (Q0 : 0 ≤ Q) (MQ : M * Q < 1)
    (g1 : f ≤ M * e) (g2 : -f ≤ Q * e) (g3 : f ≤ M * (e - b)) (g4 : (1 + b ^ 2) * -f ≤ Q * (e - b)) {j : Fin 3} (hj : ∀ p, p ≠ 0 → p ≠ 1 → p ≠ 4 → single p ≠ some j)
    (r : ℝ) (r1 : -M ≤ r) (hf : (r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax j) = κ • !₂[0, r, 1]) ∨ ((1 + b ^ 2) * r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax j) = κ • !₂[-(b * r), r, 1]))
    (okC : Ok b e f M Q 1 0 c) (okD : Ok b e f M Q 1 b c) (pos : 0 < (1 + e ^ 2 + f ^ 2) * (1 + c ^ 2) - (1 + f * c) * (1 + e * b + f * c)) : False := by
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
  refine interval k (m := 0) (n := 1) (o := 4) (by decide) (by decide) (by decide) hj y0 y1 y4 M0 Q0 MQ (-(f / e)) (-(f / (e - b))) (by field_simp) ((s1 _ _ e0).2 g1) ?_ (by field_simp) ((s1 _ _ g0).2 g3) ?_ d1
    (fun q q1 q2 => d2 q q1 (le q q1 q2)) (fun q q1 q2 => ?_) (fun q q1 q2 => ?_) r r1 hf (fun _ => 1) (fun _ => 1) (fun p => if p = 3 then b else 0) (fun _ => c) (fun _ => one_ne_zero) (fun p p0 p1 p4 => ?_) (fun p p0 p1 p4 => ?_) (fun p q p0 p1 p4 q0 q1 q4 pq => ?_)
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
  all_goals have three : ∀ p : Fin 5, p ≠ 0 → p ≠ 1 → p ≠ 4 → p = 2 ∨ p = 3 := by decide
  · rcases three p p0 p1 p4 with rfl | rfl
    · rw [if_neg (by decide), y2, one_smul]
    · rw [if_pos rfl, y3, one_smul]
  · rcases three p p0 p1 p4 with rfl | rfl
    · rw [if_neg (by decide)]; exact okC
    · rw [if_pos rfl]; exact okD
  · rcases three p p0 p1 p4 with rfl | rfl <;> rcases three q q0 q1 q4 with rfl | rfl
    · exact (lt_irrefl _ pq).elim
    · simp only [show ¬(2 : Fin 5) = 3 by decide, if_true, if_false]; linarith
    · exact absurd pq (by decide)
    · exact (lt_irrefl _ pq).elim

/-- **Case (2).** -/
theorem Zero.two {b c e f : ℝ} (h : Zero b c e f) (hb : 0 < b) (hc : 0 < c) (bc : b ≤ c) (eb : b < e) : False := by
  obtain ⟨L1, rest⟩ := h.right hb hc bc eb
  obtain ⟨-, fc, two⟩ := h.ne hb hc
  obtain ⟨V, y, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, fA, ⟨κ, κ0, y6⟩, -⟩ := axes k hb hc y0 y1 y2
  have b2 : 0 < b ^ 2 := by positivity
  have c2 : 0 < c ^ 2 := by positivity
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have e0 : 0 < e := by linarith
  have e2 : 0 < e ^ 2 := by positivity
  have g0 : 0 < e - b := by linarith
  have be0 := mul_pos hb e0
  have b1 : b < 1 := by
    by_contra n; have := pow_le_pow_left₀ zero_le_one (not_lt.1 n) 2
    have := mul_le_mul_of_nonneg_right this J0.le; linarith
  have c3 : 2 < c := by have := mul_lt_mul_of_pos_right b1 hc; linarith
  have c4 : 4 < c ^ 2 := by have := mul_lt_mul_of_pos_left c3 hc; linarith
  have b2H : 2 * b ≤ 1 + b ^ 2 := by have := sq_nonneg (b - 1); linarith
  have Hc : 4 ≤ (1 + b ^ 2) * c := by have := mul_le_mul_of_nonneg_right b2H hc.le; linarith
  have e1 : 2 * e ≤ 1 + e ^ 2 := by have := sq_nonneg (e - 1); linarith
  have bee : b * e ≤ e := by have := mul_lt_mul_of_pos_right b1 e0; linarith
  have bee2 : b * e ^ 2 ≤ e ^ 2 := by have := mul_lt_mul_of_pos_right b1 e2; linarith
  have w : b / c * c = b := div_mul_cancel₀ _ hc.ne'
  have w2 : b / c < 1 / 2 := by rw [div_lt_iff₀ hc]; linarith
  have w0 : 0 < b / c := by positivity
  have yB : y (ax 1) = (κ * t) • !₂[-(b * -(1 / t)), -(1 / t), 1] := by rw [y6, smv, smv]; congr 1; field_simp
  -- the axis: `A` if `t ≤ Q`, otherwise `B` and `M` is enlarged
  have choice : ∀ M₀ Q : ℝ, 0 ≤ M₀ → 0 < Q → M₀ * Q < 1 → (∀ M, M₀ ≤ M → M * Q < 1 → ∀ j : Fin 3, (∀ p, p ≠ 0 → p ≠ 1 → p ≠ 4 → single p ≠ some j) → ∀ r, -M ≤ r →
      ((r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax j) = κ • !₂[0, r, 1]) ∨ ((1 + b ^ 2) * r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax j) = κ • !₂[-(b * r), r, 1])) → False) → False := by
    intro M₀ Q h0 hQ hM go
    rcases le_or_gt t Q with s | s
    · exact go M₀ le_rfl hM 0 (by decide) t (by linarith) (Or.inl ⟨s, fA⟩)
    · have i0 : 0 < 1 / t := by positivity
      refine go (max M₀ (1 / t)) (le_max_left _ _) ?_ 1 (by decide) (-(1 / t)) (neg_le_neg (le_max_right _ _)) (Or.inr ⟨by have := mul_pos H0 i0; linarith, κ * t, mul_ne_zero κ0 t0.ne', yB⟩)
      rcases max_choice M₀ (1 / t) with q | q <;> rw [q]
      · exact hM
      · rw [one_div, inv_mul_lt_iff₀ t0]; linarith
  rcases rest with ⟨f0, f1, e3⟩ | ⟨f0, f1, f2⟩
  · have cf0 := mul_nonneg hc.le f0
    have cf : 2 * (c * f) ≤ e := by
      refine le_of_mul_le_mul_left (?_ : (1 + b ^ 2) * _ ≤ (1 + b ^ 2) * _) H0
      have := mul_le_mul_of_nonneg_right b2H e0.le; linarith
    have f4 : 4 * f ≤ e := by have := mul_le_mul_of_nonneg_right c3.le f0; linarith
    have ecf : 2 * (e * (c * f)) ≤ e ^ 2 := by have := mul_le_mul_of_nonneg_left cf e0.le; linarith
    have ef : 4 * (e * f) ≤ e ^ 2 := by have := mul_le_mul_of_nonneg_left f4 e0.le; linarith
    have bef : b * (e * f) ≤ e * f := by have := mul_le_mul_of_nonneg_right b1.le (mul_nonneg e0.le f0); linarith
    have ff : 16 * f ^ 2 ≤ e ^ 2 := by have := pow_le_pow_left₀ (by positivity) f4 2; linarith
    have bff : b * f ^ 2 ≤ f ^ 2 := by have := mul_le_mul_of_nonneg_right b1.le (sq_nonneg f); linarith
    have bcf : 0 ≤ b * (c * f) := mul_nonneg hb.le cf0
    have ce2 := mul_lt_mul_of_pos_right c3 e2
    have L : c * (1 + e ^ 2) ≤ 2 * ((1 + e ^ 2) * c - f) := by linarith
    have T : c * (1 + e ^ 2) ≤ 2 * ((1 + e ^ 2) * c - f - f * e * b) := by linarith
    refine choice 2 (b / c) zero_le_two w0 (by linarith) fun M hM MQ j hj r r1 hf => ?_
    have M0 : 0 < M := by linarith
    have low : ∀ T' : ℝ, c * (1 + e ^ 2) ≤ 2 * T' → -M * (1 + b ^ 2) * T' ≤ -(4 * (1 + e ^ 2)) ∧ -M * T' ≤ -(c * (1 + e ^ 2)) ∧ 0 ≤ b / c * T' := fun T' h => by
      have T0 : 0 < T' := by have : 0 < c * (1 + e ^ 2) := (by positivity); linarith
      have a1 := mul_le_mul_of_nonneg_right hM T0.le
      have a2 := mul_le_mul_of_nonneg_left h H0.le
      have a3 := mul_le_mul_of_nonneg_right Hc (by positivity : 0 ≤ 1 + e ^ 2)
      have a4 := mul_le_mul_of_nonneg_left a1 H0.le
      exact ⟨by linarith, by linarith, by positivity⟩
    obtain ⟨l1, l2, l3⟩ := low _ L
    obtain ⟨n1, n2, n3⟩ := low _ T
    have Me := mul_le_mul_of_nonneg_right hM e0.le; have Mg := mul_le_mul_of_nonneg_right hM g0.le
    have Mc := mul_le_mul_of_nonneg_right hM hc.le
    have Mc' := mul_le_mul_of_nonneg_left Mc b2.le
    have we := mul_pos w0 e0; have wg := mul_pos w0 g0
    have c12 : 2 * (1 + e ^ 2) ≤ c * (1 + e ^ 2) := by linarith
    have cE : 0 < c * (1 + e ^ 2) := by positivity
    have ecf0 := mul_nonneg e0.le cf0; have bf0 := mul_nonneg hb.le (sq_nonneg f); have be20 := mul_nonneg hb.le e2.le; have gcf := mul_nonneg g0.le cf0
    refine Zero.outer k y0 y1 y2 y3 y4 hb eb M (b / c) M0.le w0.le MQ (by linarith) (by linarith) (by linarith) (by have := mul_nonneg b2.le f0; linarith) hj r r1 hf
      ⟨hc, by linarith, by rw [w]; exact hb.le, by have := mul_nonneg b2.le (by positivity : 0 ≤ c); linarith, by rw [w]; linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      ⟨hc, by linarith, w.ge, by have := mul_nonneg b2.le (by positivity : 0 ≤ c); linarith, by rw [w]; linarith, by linarith, by have := mul_nonneg hb.le (sq_nonneg f); linarith, ?_, ?_, ?_⟩ ?_
    · have : b * f ^ 2 ≤ e * (c * f) := by
        have a1 : b * f ≤ c * f := mul_le_mul_of_nonneg_right bc f0
        have a2 : e ≤ e * c := by have := mul_lt_mul_of_pos_left c3 e0; linarith
        have := mul_le_mul_of_nonneg_right (by linarith : b * f ≤ e * c) f0; linarith
      linarith
    · have := mul_nonneg b2.le e0.le; linarith
    · have := mul_nonneg g0.le (by positivity : 0 ≤ 1 + b * e + f * c)
      linarith
    · have := mul_lt_mul_of_pos_right c4 e2; have := mul_nonneg c2.le (sq_nonneg f); have := mul_le_mul_of_nonneg_right bee cf0; linarith [sq_nonneg f]
  · obtain ⟨g, rfl⟩ : ∃ g, f = -g := ⟨-f, by ring⟩
    have g1 : 0 < g := by linarith
    have gc : g * c < b * e := by linarith
    have gb : g * c ≤ b * e := gc.le
    have cg := mul_pos hc g1
    have e4 : 4 * b < e := by
      refine lt_of_mul_lt_mul_left (?_ : b * _ < b * _) hb.le
      have := mul_le_mul_of_nonneg_right c4.le b2.le; linarith
    have ge : 2 * g ≤ e := by
      have := mul_lt_mul_of_pos_left c3 g1; linarith
    have gg : 4 * g ^ 2 ≤ e ^ 2 := by have := pow_le_pow_left₀ (by positivity) ge 2; linarith
    have bgg : b * g ^ 2 ≤ g ^ 2 := by have := mul_le_mul_of_nonneg_right b1.le (sq_nonneg g); linarith
    have bg0 : 0 ≤ b * g ^ 2 := by positivity
    have q0 : 0 < (1 + b ^ 2) * g / (e - b) := by positivity
    have w1 : (1 + b ^ 2) * g / (e - b) * (e - b) = (1 + b ^ 2) * g := div_mul_cancel₀ _ g0.ne'
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (b / c) ((1 + b ^ 2) * g / (e - b)) := ⟨_, rfl⟩
    have Q1 : b / c ≤ Q := by rw [hQ]; exact le_max_left _ _
    have Q2 : (1 + b ^ 2) * g / (e - b) ≤ Q := by rw [hQ]; exact le_max_right _ _
    have Q0 : 0 < Q := by linarith
    have Qg : (1 + b ^ 2) * g ≤ Q * (e - b) := by have := mul_le_mul_of_nonneg_right Q2 g0.le; linarith
    have Qc : b ≤ Q * c := by have := mul_le_mul_of_nonneg_right Q1 hc.le; linarith
    have Qe : g ≤ Q * e := by have := mul_pos b2 g1; have := mul_pos Q0 hb; linarith
    have Q3 : 1 / 2 * Q < 1 := by
      have : (1 + b ^ 2) * g / (e - b) < 2 := by
        rw [div_lt_iff₀ g0]
        have : (1 + b ^ 2) * g ≤ 2 * g := mul_le_mul_of_nonneg_right (by have := mul_lt_mul_of_pos_left b1 hb; linarith) g1.le
        linarith
      rw [hQ]; rcases max_choice (b / c) ((1 + b ^ 2) * g / (e - b)) with q | q <;> rw [q] <;> linarith
    refine choice (1 / 2) Q (by norm_num) Q0 Q3 fun M hM MQ j hj r r1 hf => ?_
    have M0 : 0 < M := by linarith
    have E0 : 0 < 1 + e ^ 2 := by positivity
    have low : ∀ T' : ℝ, c * (1 + e ^ 2) ≤ T' → -M * (1 + b ^ 2) * T' ≤ -(2 * (1 + e ^ 2)) ∧ -M * T' ≤ -(1 + e ^ 2) ∧ g * c * (1 + e ^ 2) ≤ Q * e * T' := fun T' h => by
      have T0 : 0 < T' := lt_of_lt_of_le (mul_pos hc E0) h
      have a1 := mul_le_mul_of_nonneg_right hM T0.le
      have a2 := mul_le_mul_of_nonneg_left h H0.le
      have a3 := mul_le_mul_of_nonneg_right Hc E0.le
      have a4 := mul_le_mul_of_nonneg_left a1 H0.le
      have a5 := mul_le_mul_of_nonneg_right c3.le E0.le
      have a6 := mul_le_mul_of_nonneg_right Qe T0.le
      have a7 := mul_le_mul_of_nonneg_left h g1.le
      exact ⟨by linarith, by linarith, by linarith⟩
    have gE := mul_pos g1 be0
    obtain ⟨l1, l2, l3⟩ := low ((1 + e ^ 2) * c - -g * 1 - -g * e * 0) (by linarith)
    obtain ⟨n1, n2, n3⟩ := low ((1 + e ^ 2) * c - -g * 1 - -g * e * b) (by linarith)
    have n4 : g * (1 + b * e) ≤ Q * e * ((1 + e ^ 2) * c - -g * 1 - -g * e * b) - g * c * (1 + e ^ 2) + g * (1 + b * e) - g ^ 2 * (1 + b * e) := by
      have := mul_le_mul_of_nonneg_right Qe (by positivity : 0 ≤ (1 + e ^ 2) * c + g * (1 + e * b)); linarith
    have L0 : 0 < (1 + e ^ 2) * c - -g * 1 - -g * e * 0 := by have := mul_pos hc E0; linarith
    have T0 : 0 < (1 + e ^ 2) * c - -g * 1 - -g * e * b := by have := mul_pos hc E0; linarith
    have QL := mul_pos Q0 L0; have QT := mul_pos Q0 T0
    have Me := mul_pos M0 e0; have Mg := mul_pos M0 g0; have Mc := mul_pos M0 hc; have Qcp := mul_pos Q0 hc
    have HMc : b ≤ M * (1 + b ^ 2) * c := by have := mul_le_mul_of_nonneg_right hM (mul_pos H0 hc).le; linarith
    have can : ∀ u v : ℝ, e * u ≤ e * v → u ≤ v := fun u v h => le_of_mul_le_mul_left h e0
    have gce := mul_le_mul_of_nonneg_right gb e0.le
    have gcb := mul_le_mul_of_nonneg_left gb hb.le
    have b2e : b ^ 2 * e ≤ b * e := by have := mul_le_mul_of_nonneg_right b1.le be0.le; linarith
    refine Zero.outer k y0 y1 y2 y3 y4 hb eb M Q M0.le Q0.le MQ (by linarith) (by linarith) (by linarith) (by linarith) hj r r1 hf
      ⟨hc, by linarith, by linarith, by linarith, by linarith, L0, by have := mul_pos e0 cg; linarith, ?_, by have := mul_pos g0 cg; linarith, by have := mul_pos hb cg; linarith⟩
      ⟨hc, by linarith, Qc, by have := mul_pos M0 (mul_pos H0 hc); linarith, by linarith, T0, by have := mul_pos e0 cg; linarith, ?_, ?_, ?_⟩ ?_
    · refine can _ _ ?_; linarith
    · refine can _ _ ?_
      have a1 : e * (b * g ^ 2) ≤ g ^ 2 * (1 + b * e) := by have := sq_nonneg g; linarith
      have a2 : e * b ≤ e * e := by have := mul_le_mul_of_nonneg_left eb.le e0.le; linarith
      linarith
    · have := mul_pos g0 cg; have := mul_pos b2 e0; linarith
    · have := mul_nonneg g0.le (by linarith : 0 ≤ 1 + b * e - g * c); linarith
    · have := mul_lt_mul_of_pos_right c4 e2; have := mul_nonneg c2.le (sq_nonneg g); have := mul_pos be0 cg; linarith [sq_nonneg g]

/-- **064ze, section 3** for one `l`, `m`: centres `B`, `C`, `D`. -/
theorem Zero.left_of {b c e f : ℝ} {V : Type} {y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five y F t₀ single z ax)
    (y0 : y (z 0) = !₂[1, 0, 0]) (y1 : y (z 1) = !₂[1, b, 0]) (y2 : y (z 2) = !₂[1, 0, c]) (y3 : y (z 3) = !₂[1, b, c]) (y4 : y (z 4) = !₂[1, e, f])
    (hb : 0 < b) (hc : 0 < c) (bc : b ≤ c) (fc : f < c) (g : 0 < b - e) {t : ℝ} (t0 : 0 < t) (hf : ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[b, -1, t])
    (l m : ℝ) (tl : t ≤ l) (l1 : l < b * c) (hm : m * ((1 + b ^ 2 + c ^ 2) * (b * c - l)) = (1 + c ^ 2) * (1 + b ^ 2 + c ^ 2 + b * c * l))
    (m1 : c ≤ m * b) (m2 : (1 + c ^ 2) * -e ≤ m * (c - f)) (m3 : (1 + c ^ 2) * ((1 + c ^ 2) * -e + b * (1 + c * f)) ≤ m * ((1 + b ^ 2 + c ^ 2) * (c - f)))
    (e0 : e ≤ 0) (al : 0 ≤ (1 + c ^ 2) * -e + b * (1 + c * f)) (q1 : (1 + b ^ 2) * f ≤ l * (b - e)) (q2 : -(b * c) * f ≤ b - e)
    (q3 : -l * ((1 + b ^ 2 + c ^ 2) * (b - e)) ≤ (1 + b ^ 2) * (c * (1 + b * e) - (1 + b ^ 2) * f)) : False := by
  have b2 : 0 < b ^ 2 := by positivity
  have c2 : 0 < c ^ 2 := by positivity
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have N0 : 0 < 1 + b ^ 2 + c ^ 2 := by positivity
  have p := mul_pos hb hc
  have l0 : 0 < l := by linarith
  have dl : 0 < b * c - l := by linarith
  have cf : 0 < c - f := by linarith
  have bb := pow_le_pow_left₀ hb.le bc 2
  have m0 : 0 ≤ m := by
    have : 0 < m * ((1 + b ^ 2 + c ^ 2) * (b * c - l)) := by rw [hm]; positivity
    exact ((mul_pos_iff_of_pos_right (mul_pos N0 dl)).1 this).le
  -- membership in the two cones, for multiples
  have K1 : ∀ r s w : ℝ, 0 < r → -l * r ≤ s → b * c * s ≤ (1 + b ^ 2) * r → w = -s → ∀ v : ℝ × ℝ, v.1 = r * b → v.2 = -r → (!₂[v.1, v.2, w] : E) ∈ Cone !₂[b, -1, 0] !₂[0, 0, -1] (-l) ((1 + b ^ 2) / (b * c)) := fun r s w hr h1 h2 h3 v h4 h5 =>
    ⟨r, s / r, hr, (le_div_iff₀ hr).2 h1, by rw [div_le_div_iff₀ hr p]; linarith, by rw [h3, h4, h5]; ext i; fin_cases i <;> simp; field_simp⟩
  have K2 : ∀ r s w : ℝ, 0 < r → 0 ≤ s → s ≤ m * r → w = -s → ∀ v : ℝ × ℝ, v.1 = r * c → v.2 = -r → (!₂[v.1, w, v.2] : E) ∈ Cone !₂[c, 0, -1] !₂[0, -1, 0] 0 m := fun r s w hr h1 h2 h3 v h4 h5 =>
    ⟨r, s / r, hr, by positivity, (div_le_iff₀ hr).2 h2, by rw [h3, h4, h5]; ext i; fin_cases i <;> simp; field_simp⟩
  have un1 : ∀ v ∈ Cone !₂[b, -1, 0] !₂[0, 0, -1] (-l) ((1 + b ^ 2) / (b * c)), ∃ r q : ℝ, 0 < r ∧ -l ≤ q ∧ b * c * q ≤ 1 + b ^ 2 ∧ v = !₂[r * b, -r, -(r * q)] := by
    rintro _ ⟨r, q, hr, h1, h2, rfl⟩
    rw [le_div_iff₀ p] at h2
    exact ⟨r, q, hr, h1, by linarith, by ext i; fin_cases i <;> simp⟩
  have un2 : ∀ v ∈ Cone !₂[c, 0, -1] !₂[0, -1, 0] 0 m, ∃ r q : ℝ, 0 < r ∧ 0 ≤ q ∧ q ≤ m ∧ v = !₂[r * c, -(r * q), -r] := by
    rintro _ ⟨r, q, hr, h1, h2, rfl⟩
    exact ⟨r, q, hr, h1, h2, by ext i; fin_cases i <;> simp⟩
  have mN : (1 + c ^ 2) ≤ m * (b * c - l) := by
    refine le_of_mul_le_mul_left (?_ : (1 + b ^ 2 + c ^ 2) * _ ≤ (1 + b ^ 2 + c ^ 2) * _) N0
    have := mul_pos J0 (mul_pos p l0); linarith
  -- the critical return
  have crit : m * ((1 + b ^ 2) * (b * c) - l * (1 + b ^ 2 + c ^ 2)) ≤ (1 + b ^ 2 + c ^ 2) * ((1 + b ^ 2) + l * (b * c)) := by
    refine le_of_mul_le_mul_right (?_ : _ * ((1 + b ^ 2 + c ^ 2) * (b * c - l)) ≤ _ * ((1 + b ^ 2 + c ^ 2) * (b * c - l))) (mul_pos N0 dl)
    rw [mul_right_comm, hm]
    have a1 := mul_nonneg (mul_nonneg (mul_pos l0 dl).le p.le) (mul_pos N0 b2).le
    have a2 : 0 ≤ l * ((1 + b ^ 2 + c ^ 2) ^ 2 * (c ^ 2 - b ^ 2)) := mul_nonneg l0.le (mul_nonneg (sq_nonneg _) (by linarith))
    have a3 : 0 ≤ l * (b ^ 2 * c ^ 2 * (c ^ 2 * (1 + c ^ 2))) := by positivity
    have a4 : 0 < (b * c) * (1 + b ^ 2 + c ^ 2) * (1 + b ^ 2) * b ^ 2 := by positivity
    linarith
  obtain hf := hf
  refine drop_three k (m := 1) (n := 2) (o := 3) (by decide) (by decide) (by decide) (j := 1) (by decide) (Cone !₂[b, -1, 0] !₂[0, 0, -1] (-l) ((1 + b ^ 2) / (b * c))) (Cone !₂[c, 0, -1] !₂[0, -1, 0] 0 m) Cone.smul Cone.smul Cone.add Cone.add
    (by rw [y1]; exact Cone.perp (by rw [ip3]; ring) (by rw [ip3]; ring)) (by rw [y2]; exact Cone.perp (by rw [ip3]; ring) (by rw [ip3]; ring))
    (Cone.pos (by rw [ip3]; ring) (by linarith) (by positivity) (by
      rw [ip3, ip3, show b * b + -1 * -1 + 0 * 0 + -l * ((1 + b ^ 2) / (b * c)) * (0 * 0 + 0 * 0 + -1 * -1) = (1 + b ^ 2) * (b * c - l) / (b * c) by field_simp; ring]; positivity)) (Cone.pos (by rw [ip3]; ring) le_rfl m0 (by rw [ip3]; have := mul_pos hc hc; linarith))
    ?_ ?_ ?_ ?_ !₂[b * c, -c, -b] !₂[b, -1, 0] !₂[c, 0, -1] ⟨?_, ?_⟩ ⟨?_, by rw [y3, ip3]; ring⟩ ⟨?_, by rw [y3, ip3]; ring⟩ !₂[b, -1, t] hf (Or.inl ?_) (fun _ => 1) (fun _ => one_ne_zero) (fun q n1 n2 n3 => ?_) (fun p q p1 p2 p3 q1 q2 q3 pq => ?_)
  · intro v hv; obtain ⟨r, q, hr, h1, h2, rfl⟩ := un1 v hv
    have d : 0 < b * c + q := by linarith
    rw [y2, pj3]
    refine K2 (r * (b * c + q)) (r * (1 + c ^ 2)) _ (mul_pos hr d) (by positivity) ?_ (by ring) (_, _) (by ring) (by ring)
    have := mul_le_mul_of_nonneg_left (by linarith : b * c - l ≤ b * c + q) m0
    have := mul_le_mul_of_nonneg_left (mN.trans this) hr.le; linarith
  · intro v hv; obtain ⟨r, q, hr, h1, h2, rfl⟩ := un2 v hv
    rw [y1, pj3]
    refine K1 (r * (b * c + q)) (r * (1 + b ^ 2)) _ (by positivity) ?_ ?_ (by ring) (_, _) (by ring) (by ring)
    · have : 0 ≤ l * (r * (b * c + q)) := by positivity
      have := mul_pos hr H0; linarith
    · have : 0 ≤ (1 + b ^ 2) * (r * q) := by positivity
      linarith
  · intro v hv; obtain ⟨r, q, hr, h1, h2, rfl⟩ := un1 v hv
    have d : 0 < b * c + q := by linarith
    rw [y2, y3, pj3, pj3]
    refine K2 (r * ((1 + b ^ 2 + c ^ 2) * (b * c + q))) (r * ((1 + c ^ 2) * ((1 + b ^ 2 + c ^ 2) - b * c * q))) _ (by positivity) (mul_nonneg hr.le (mul_nonneg J0.le (by linarith))) ?_ (by ring) (_, _) (by ring) (by ring)
    have a1 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ q + l) m0) N0.le
    have a2 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ q + l) J0.le) p.le
    have : (1 + c ^ 2) * ((1 + b ^ 2 + c ^ 2) - b * c * q) ≤ m * ((1 + b ^ 2 + c ^ 2) * (b * c + q)) := by linarith
    have := mul_le_mul_of_nonneg_left this hr.le; linarith
  · intro v hv; obtain ⟨r, q, hr, h1, h2, rfl⟩ := un2 v hv
    rw [y1, y3, pj3, pj3]
    refine K1 (r * ((1 + b ^ 2 + c ^ 2) * (b * c + q))) (r * ((1 + b ^ 2) * ((1 + b ^ 2 + c ^ 2) - b * c * q))) _ (by positivity) ?_ ?_ (by ring) (_, _) (by ring) (by ring)
    · have : q * ((1 + b ^ 2) * (b * c) - l * (1 + b ^ 2 + c ^ 2)) ≤ (1 + b ^ 2 + c ^ 2) * ((1 + b ^ 2) + l * (b * c)) := by
        rcases le_total 0 ((1 + b ^ 2) * (b * c) - l * (1 + b ^ 2 + c ^ 2)) with s | s
        · exact (mul_le_mul_of_nonneg_right h2 s).trans crit
        · have := mul_nonneg h1 (neg_nonneg.2 s); have : 0 < (1 + b ^ 2 + c ^ 2) * ((1 + b ^ 2) + l * (b * c)) := by positivity
          linarith
      have := mul_le_mul_of_nonneg_left this hr.le; linarith
    · have : 0 ≤ r * (1 + b ^ 2) * q * ((1 + b ^ 2 + c ^ 2) + (b * c) * (b * c)) := by positivity
      linarith
  · exact K1 c b _ hc (by have := mul_pos l0 hc; linarith) (by have := mul_pos hc one_pos; linarith) rfl (_, _) (by ring) rfl
  · exact K2 b c _ hb hc.le m1 rfl (_, _) rfl rfl
  · exact K1 1 0 _ one_pos (by linarith) (by linarith) (by ring) (_, _) (by ring) rfl
  · exact K2 1 0 _ one_pos le_rfl (by linarith) (by ring) (_, _) (by ring) rfl
  · exact K1 1 (-t) _ one_pos (by linarith) (by have := mul_pos p t0; linarith) (by ring) (_, _) (by ring) rfl
  all_goals have two : ∀ p : Fin 5, p ≠ 1 → p ≠ 2 → p ≠ 3 → p = 0 ∨ p = 4 := by decide
  · rw [one_smul, y1, y2, y3]
    rcases two q n1 n2 n3 with rfl | rfl
    · rw [y0]; simp only [pj3]
      refine ⟨K1 b 0 _ hb (by have := mul_pos l0 hb; linarith) (by have := mul_pos H0 hb; linarith) (by ring) (_, _) (by ring) (by ring), K2 c 0 _ hc le_rfl (mul_nonneg m0 hc.le) (by ring) (_, _) (by ring) (by ring),
        K1 ((1 + b ^ 2 + c ^ 2) * b) ((1 + b ^ 2) * c) _ (by positivity) ?_ ?_ (by ring) (_, _) (by ring) (by ring), K2 ((1 + b ^ 2 + c ^ 2) * c) ((1 + c ^ 2) * b) _ (by positivity) (by positivity) ?_ (by ring) (_, _) (by ring) (by ring)⟩
      · have : 0 < l * ((1 + b ^ 2 + c ^ 2) * b) := by positivity
        have := mul_pos H0 hc; linarith
      · have := mul_pos hb (mul_pos H0 H0); linarith
      · have a1 := mul_le_mul_of_nonneg_right m1 (mul_pos N0 hc).le
        refine le_of_mul_le_mul_right (?_ : _ * b ≤ _ * b) hb
        have a2 := mul_le_mul_of_nonneg_right bb J0.le; have := mul_pos b2 c2; linarith
    · rw [y4]; simp only [pj3]
      refine ⟨K1 (b - e) (-((1 + b ^ 2) * f)) _ g (by linarith) ?_ (by ring) (_, _) (by ring) (by ring), K2 (c - f) ((1 + c ^ 2) * -e) _ cf (mul_nonneg J0.le (by linarith)) m2 (by ring) (_, _) (by ring) (by ring),
        K1 ((1 + b ^ 2 + c ^ 2) * (b - e)) ((1 + b ^ 2) * (c * (1 + b * e) - (1 + b ^ 2) * f)) _ (mul_pos N0 g) q3 ?_ (by ring) (_, _) (by ring) (by ring), K2 ((1 + b ^ 2 + c ^ 2) * (c - f)) ((1 + c ^ 2) * ((1 + c ^ 2) * -e + b * (1 + c * f))) _ (mul_pos N0 cf) (mul_nonneg J0.le al) m3 (by ring) (_, _) (by ring) (by ring)⟩
      · have := mul_le_mul_of_nonneg_left q2 H0.le; linarith
      · have := mul_le_mul_of_nonneg_left (by
          have a1 := mul_le_mul_of_nonneg_left q2 H0.le
          have a2 := mul_nonneg b2.le (mul_nonneg c2.le (neg_nonneg.2 e0)); have a3 := mul_nonneg c2.le (neg_nonneg.2 e0)
          linarith : b * c * (c * (1 + b * e) - (1 + b ^ 2) * f) ≤ (1 + b ^ 2 + c ^ 2) * (b - e)) H0.le
        linarith
  · rcases two p p1 p2 p3 with rfl | rfl <;> rcases two q q1 q2 q3 with rfl | rfl
    · exact (lt_irrefl _ pq).elim
    · rw [y0, y3, y4, ip3, ip3, ip3, ip3]; have := mul_pos hb g; have := mul_pos hc cf; linarith
    · exact absurd pq (by decide)
    · exact (lt_irrefl _ pq).elim

/-- **064ze, section 3**: `e < 0`, `f < c`. -/
theorem Zero.left {b c e f : ℝ} (h : Zero b c e f) (hb : 0 < b) (hc : 0 < c) (bc : b ≤ c) (e0 : e < 0) (fc : f < c) : False := by
  obtain ⟨-, -, two⟩ := h.ne hb hc
  obtain ⟨cc, bb, b4⟩ := base_facts hb hc two bc
  have b2 : 0 < b ^ 2 := by positivity
  have c2 : 0 < c ^ 2 := by positivity
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have N0 : 0 < 1 + b ^ 2 + c ^ 2 := by positivity
  have p := mul_pos hb hc
  have ha : 0 < -e := by linarith
  have g : 0 < b - e := by linarith
  have bg := mul_pos hb g
  have ba := mul_pos hb ha
  have w : b / c * c = b := div_mul_cancel₀ _ hc.ne'
  have cf : 0 < c - f := by linarith
  -- (1) of the text
  have F : (0 < f ∧ (f * c ≤ b * -e ∨ (1 + b ^ 2) * f * c ≤ b * (b - e))) ∨ (f ≤ 0 ∧ (1 + b ^ 2) * -f * c ≤ b * (b - e)) := by
    rcases lt_trichotomy f 0 with f0 | f0 | f0
    · refine Or.inr ⟨f0.le, ?_⟩
      by_contra n; have n := not_le.1 n
      have hf : 0 < -f := by linarith
      have f2 : 0 < f ^ 2 := by have := f0.ne; positivity
      have q1 : (b - e) / -f * f ^ 2 = (b - e) * -f := by field_simp
      have m1 := le_max_left (b / c) ((b - e) / -f); have m2 := le_max_right (b / c) ((b - e) / -f)
      have t1 := mul_le_mul_of_nonneg_right m2 f2.le
      have L : 0 < b / ((1 + b ^ 2) * c) * f ^ 2 := by positivity
      refine h.ab hb hc f0.ne (max (b / c) ((b - e) / -f)) (b / ((1 + b ^ 2) * c)) (le_max_of_le_left (by positivity)) (by positivity) ?_ (by rw [show (1 + b ^ 2) * (b / ((1 + b ^ 2) * c)) * c = b by field_simp]) ?_ ?_ ?_ ?_ ?_
      · rcases max_choice (b / c) ((b - e) / -f) with q | q <;> rw [q, div_mul_div_comm, div_lt_one (by positivity)]
        · have := mul_pos b2 c2; linarith
        · linarith
      · have := mul_le_mul_of_nonneg_right m1 hc.le; linarith
      · have := mul_pos ha hf; linarith
      · have := mul_pos hb hf; linarith
      · have := mul_pos H0 L; have := mul_pos g hf; linarith
      · linarith
    · exact Or.inr ⟨f0.le, by rw [f0]; linarith⟩
    · refine Or.inl ⟨f0, ?_⟩
      by_contra n; push Not at n; obtain ⟨n1, n2⟩ := n
      have f2 : 0 < f ^ 2 := by positivity
      have q1 : -e / f * f ^ 2 = -e * f := by field_simp
      have q2 : (b - e) / ((1 + b ^ 2) * f) * ((1 + b ^ 2) * f ^ 2) = (b - e) * f := by field_simp
      have q3 : b / ((1 + b ^ 2) * c) * ((1 + b ^ 2) * c) = b := by field_simp
      have m1 := le_max_left (-e / f) (max (b / ((1 + b ^ 2) * c)) ((b - e) / ((1 + b ^ 2) * f)))
      have m2 := (le_max_left (b / ((1 + b ^ 2) * c)) ((b - e) / ((1 + b ^ 2) * f))).trans (le_max_right (-e / f) _)
      have m3 := (le_max_right (b / ((1 + b ^ 2) * c)) ((b - e) / ((1 + b ^ 2) * f))).trans (le_max_right (-e / f) _)
      have t1 := mul_le_mul_of_nonneg_right m1 f2.le
      have t2 := mul_le_mul_of_nonneg_right m2 (mul_pos H0 hc).le
      have t3 := mul_le_mul_of_nonneg_right m3 (mul_pos H0 f2).le
      have P2 : 0 < b / c * f ^ 2 := by positivity
      have ef := mul_pos ha f0; have bf := mul_pos hb f0
      refine h.ab hb hc f0.ne' (b / c) (max (-e / f) (max (b / ((1 + b ^ 2) * c)) ((b - e) / ((1 + b ^ 2) * f)))) (by positivity) (le_max_of_le_left (by positivity)) ?_ (by linarith) w.ge (by linarith) (by linarith) (by linarith) (by linarith)
      rcases max_choice (-e / f) (max (b / ((1 + b ^ 2) * c)) ((b - e) / ((1 + b ^ 2) * f))) with q | q <;> rw [q]
      · rw [div_mul_div_comm, div_lt_one (by positivity)]; linarith
      rcases max_choice (b / ((1 + b ^ 2) * c)) ((b - e) / ((1 + b ^ 2) * f)) with q | q <;> rw [q, div_mul_div_comm, div_lt_one (by positivity)]
      · have := mul_pos b2 c2; linarith
      · linarith
  obtain ⟨V, y, F', t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, y6, -⟩ := axes k hb hc y0 y1 y2
  have tbc : t < b * c := by refine lt_of_mul_lt_mul_right (?_ : t * t < b * c * t) t0.le; linarith
  have q2 : -(b * c) * f ≤ b - e := by
    rcases F with ⟨f0, -⟩ | ⟨f0, h⟩
    · have := mul_pos p f0; linarith
    · refine le_of_mul_le_mul_left (?_ : (1 + b ^ 2) * _ ≤ (1 + b ^ 2) * _) H0
      have := mul_le_mul_of_nonneg_left h hb.le; linarith
  have bcf : b ^ 2 * f ≤ b ^ 2 * c := mul_le_mul_of_nonneg_left fc.le b2.le
  have Q1 : (1 + b ^ 2) * f < b * c * (b - e) := by
    rcases F with ⟨f0, h | h⟩ | ⟨f0, -⟩
    · have a1 := mul_le_mul_of_nonneg_right h hc.le
      have a2 := mul_le_mul_of_nonneg_right cc f0.le
      have : b ^ 2 * f < b ^ 2 * c := mul_lt_mul_of_pos_left fc b2
      linarith
    · refine lt_of_mul_lt_mul_right (?_ : _ * c < _ * c) hc.le
      have := mul_le_mul_of_nonneg_left cc bg.le; linarith
    · have := mul_pos p g; have := mul_nonneg H0.le (neg_nonneg.2 f0); linarith
  have Q3 : (1 + b ^ 2) * ((1 + b ^ 2) * f - c * (1 + b * e)) < b * c * ((1 + b ^ 2 + c ^ 2) * (b - e)) := by
    have a1 := mul_le_mul_of_nonneg_left fc.le (mul_pos H0 H0).le
    have a2 : 0 < b * c * c ^ 2 * -e := by positivity
    have a3 : 0 < (1 + b ^ 2) * ((1 + b ^ 2) * (c - f)) := by positivity
    have a4 : 0 < b ^ 2 * c * c ^ 2 := by positivity
    linarith
  have al : 0 ≤ (1 + c ^ 2) * -e + b * (1 + c * f) := by
    rcases F with ⟨f0, -⟩ | ⟨f0, h⟩
    · have := mul_pos p f0; have := mul_pos J0 ha; linarith
    · refine le_of_mul_le_mul_left (?_ : (1 + b ^ 2) * 0 ≤ (1 + b ^ 2) * _) H0
      have := mul_le_mul_of_nonneg_left h hb.le
      have := mul_pos H0 (mul_pos c2 ha); linarith
  -- choice of `l`, `m`
  obtain ⟨R, hR⟩ : ∃ R, R = c / b + (1 + c ^ 2) * -e / (c - f) + (1 + c ^ 2) * ((1 + c ^ 2) * -e + b * (1 + c * f)) / ((1 + b ^ 2 + c ^ 2) * (c - f)) := ⟨_, rfl⟩
  have r1 : 0 < c / b := by positivity
  have r2 : 0 < (1 + c ^ 2) * -e / (c - f) := by positivity
  have r3 : 0 ≤ (1 + c ^ 2) * ((1 + c ^ 2) * -e + b * (1 + c * f)) / ((1 + b ^ 2 + c ^ 2) * (c - f)) := by positivity
  have R0 : 0 < R := by linarith
  obtain ⟨l, hl, l1⟩ : ∃ l, max (max t (b * c - (1 + c ^ 2) / R)) (max ((1 + b ^ 2) * f / (b - e)) ((1 + b ^ 2) * ((1 + b ^ 2) * f - c * (1 + b * e)) / ((1 + b ^ 2 + c ^ 2) * (b - e)))) < l ∧ l < b * c := by
    refine exists_between (max_lt (max_lt tbc ?_) (max_lt ?_ ?_))
    · have : 0 < (1 + c ^ 2) / R := by positivity
      linarith
    · rw [div_lt_iff₀ g]; exact Q1
    · rw [div_lt_iff₀ (by positivity)]; exact Q3
  have l2 := ((le_max_left _ _).trans (le_max_left _ _)).trans hl.le
  have l3 := ((le_max_right _ _).trans (le_max_left _ _)).trans hl.le
  have l4 := ((le_max_left _ _).trans (le_max_right _ _)).trans hl.le
  have l5 := ((le_max_right _ _).trans (le_max_right _ _)).trans hl.le
  rw [div_le_iff₀ g] at l4
  rw [div_le_iff₀ (by positivity)] at l5
  have dl : 0 < b * c - l := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (1 + c ^ 2) * (1 + b ^ 2 + c ^ 2 + b * c * l) / ((1 + b ^ 2 + c ^ 2) * (b * c - l)) := ⟨_, rfl⟩
  have hm' : m * ((1 + b ^ 2 + c ^ 2) * (b * c - l)) = (1 + c ^ 2) * (1 + b ^ 2 + c ^ 2 + b * c * l) := by rw [hm]; exact div_mul_cancel₀ _ (by positivity)
  have l0 : 0 < l := by linarith
  have Rm : R ≤ m := by
    have a1 : R * (b * c - l) ≤ 1 + c ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : b * c - l ≤ (1 + c ^ 2) / R) R0.le
      rwa [mul_div_cancel₀ _ R0.ne'] at this
    rw [hm, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left a1 N0.le; have : 0 < (1 + c ^ 2) * (b * c * l) := by positivity
    linarith
  exact Zero.left_of k y0 y1 y2 y3 y4 hb hc bc fc g t0 y6 l m l2 l1 hm' ((div_le_iff₀ hb).1 (by linarith)) ((div_le_iff₀ cf).1 (by linarith)) ((div_le_iff₀ (by positivity)).1 (by linarith)) e0.le al l4 q2 (by linarith)

end FirstTypes
