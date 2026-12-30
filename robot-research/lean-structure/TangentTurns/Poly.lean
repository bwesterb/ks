import TangentTurns.Tangent

/-!
# The scalar inequalities behind the matrix bound

`V + J/6` splits into one summand for each active entry; every summand is a polynomial in `a, d, f` that is convex in `d`
and in `f`, so nine corners and inequalities in one variable remain.  This replaces the subdivision into 2224 and 15249
boxes of the text.

(Shared with the library `MarkedComparisons` (042c): written there, copied here because 040c comes first.)
-/

namespace TangentTurns

/-- A cubic with nonnegative leading coefficients on an interval is bounded by its values at the ends. -/
theorem cvx {P : ℝ → ℝ} (α β γ δ : ℝ) (hP : ∀ t, P t = β * t ^ 3 + α * t ^ 2 + γ * t + δ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    {l h t c : ℝ} (hl : 0 ≤ l) (hlh : l < h) (h1 : l ≤ t) (h2 : t ≤ h) (hPl : P l ≤ c) (hPh : P h ≤ c) : P t ≤ c := by
  have k1 := mul_le_mul_of_nonneg_left hPl (sub_nonneg.2 h2)
  have k2 := mul_le_mul_of_nonneg_left hPh (sub_nonneg.2 h1)
  have k3 : 0 ≤ (t - l) * (h - t) * (h - l) * (α + β * (t + l + h)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (by linarith))
      (add_nonneg ha (mul_nonneg hb (by linarith)))
  rw [hP] at k1 k2 ⊢
  have : (h - l) * (β * t ^ 3 + α * t ^ 2 + γ * t + δ) ≤ (h - l) * c := by linarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- A bound for a function on `[0,1]²`, convex on both sides of 1/3 in each variable, from the nine corners. -/
theorem corners {P : ℝ → ℝ → ℝ → ℝ → ℝ} {c u : ℝ} (hu : 1 / 3 < u)
    (cd : ∀ e e' f, 0 ≤ f → f ≤ 1 → ∃ α β γ δ, 0 ≤ α ∧ 0 ≤ β ∧ ∀ t, P e e' t f = β * t ^ 3 + α * t ^ 2 + γ * t + δ)
    (cf : ∀ e e' d, 0 ≤ d → d ≤ 1 → ∃ α β γ δ, 0 ≤ α ∧ 0 ≤ β ∧ ∀ t, P e e' d t = β * t ^ 3 + α * t ^ 2 + γ * t + δ)
    (hu1 : u ≤ 1)
    (h00 : P 0 0 0 0 ≤ c) (h01 : P 0 0 0 (1 / 3) ≤ c) (h02 : P 0 1 0 u ≤ c)
    (h10 : P 0 0 (1 / 3) 0 ≤ c) (h11 : P 0 0 (1 / 3) (1 / 3) ≤ c) (h12 : P 0 1 (1 / 3) u ≤ c)
    (h20 : P 1 0 u 0 ≤ c) (h21 : P 1 0 u (1 / 3) ≤ c) (h22 : P 1 1 u u ≤ c)
    (s1 : ∀ e d, P e 1 d (1 / 3) = P e 0 d (1 / 3)) (s2 : ∀ e f, P 1 e (1 / 3) f = P 0 e (1 / 3) f)
    {d f : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ u) (hf : 0 ≤ f) (hf1 : f ≤ u) :
    ∃ e e', (e = 0 ∨ e = 1 ∧ 1 / 3 ≤ d) ∧ (e' = 0 ∨ e' = 1 ∧ 1 / 3 ≤ f) ∧ P e e' d f ≤ c := by
  have F : ∀ e e' f, 0 ≤ f → f ≤ 1 → ∀ {l h t : ℝ}, 0 ≤ l → l < h → l ≤ t → t ≤ h → P e e' l f ≤ c → P e e' h f ≤ c →
      P e e' t f ≤ c := by
    intro e e' f h0 h1 l h t hl hlh h2 h3 h4 h5
    obtain ⟨α, β, γ, δ, ha, hb, hP⟩ := cd e e' f h0 h1
    exact cvx (P := fun t => P e e' t f) α β γ δ hP ha hb hl hlh h2 h3 h4 h5
  have F' : ∀ e e' d, 0 ≤ d → d ≤ 1 → ∀ {l h t : ℝ}, 0 ≤ l → l < h → l ≤ t → t ≤ h → P e e' d l ≤ c → P e e' d h ≤ c →
      P e e' d t ≤ c := by
    intro e e' d h0 h1 l h t hl hlh h2 h3 h4 h5
    obtain ⟨α, β, γ, δ, ha, hb, hP⟩ := cf e e' d h0 h1
    exact cvx (P := fun t => P e e' d t) α β γ δ hP ha hb hl hlh h2 h3 h4 h5
  have t0 : (0 : ℝ) < 1 / 3 := by norm_num
  have t1 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have t2 : (1 / 3 : ℝ) ≤ 1 := by norm_num
  have u0 : 0 ≤ u := by linarith
  rcases le_total d (1 / 3) with hd3 | hd3 <;> rcases le_total f (1 / 3) with hf3 | hf3
  · refine ⟨0, 0, Or.inl rfl, Or.inl rfl, F 0 0 f hf (hf3.trans t2) le_rfl t0 hd hd3 ?_ ?_⟩
    · exact F' 0 0 0 le_rfl zero_le_one le_rfl t0 hf hf3 h00 h01
    · exact F' 0 0 (1 / 3) t1 t2 le_rfl t0 hf hf3 h10 h11
  · refine ⟨0, 1, Or.inl rfl, Or.inr ⟨rfl, hf3⟩, F 0 1 f hf (hf1.trans hu1) le_rfl t0 hd hd3 ?_ ?_⟩
    · exact F' 0 1 0 le_rfl zero_le_one t1 hu hf3 hf1 (by rw [s1]; exact h01) h02
    · exact F' 0 1 (1 / 3) t1 t2 t1 hu hf3 hf1 (by rw [s1]; exact h11) h12
  · refine ⟨1, 0, Or.inr ⟨rfl, hd3⟩, Or.inl rfl, F 1 0 f hf (hf3.trans t2) t1 hu hd3 hd1 ?_ ?_⟩
    · rw [s2]; exact F' 0 0 (1 / 3) t1 t2 le_rfl t0 hf hf3 h10 h11
    · exact F' 1 0 u u0 hu1 le_rfl t0 hf hf3 h20 h21
  · refine ⟨1, 1, Or.inr ⟨rfl, hd3⟩, Or.inr ⟨rfl, hf3⟩, F 1 1 f hf (hf1.trans hu1) t1 hu hd3 hd1 ?_ ?_⟩
    · rw [s2]; exact F' 0 1 (1 / 3) t1 t2 t1 hu hf3 hf1 (by rw [s1]; exact h11) h12
    · exact F' 1 1 u u0 hu1 t1 hu hf3 hf1 (by rw [s1]; exact h21) h22

/-- `109/100 (d - 1/3)₊`, the linear part of the penalty. -/
noncomputable def lin (d : ℝ) : ℝ := max 0 (109 / 100 * (d - 1 / 3))

theorem lin_ge {e d : ℝ} (h : e = 0 ∨ e = 1 ∧ 1 / 3 ≤ d) : e * (109 / 100 * (d - 1 / 3)) ≤ lin d := by
  rcases h with rfl | ⟨rfl, -⟩
  · rw [zero_mul]; exact le_max_left _ _
  · rw [one_mul]; exact le_max_right _ _

/-- The coefficient of `d²` in `GG`. -/
theorem lead {a f : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (_hf : 0 ≤ f) :
    0 ≤ (1 - a ^ 2) ^ 2 / 2 + (1 + (a ^ 2) ^ 2) * (1 + f ^ 2) / 4 - 3 / 2 * a ^ 2 * (1 - f ^ 2) := by
  have h1 : a ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg f), mul_nonneg (sq_nonneg (a ^ 2)) (sq_nonneg f), sq_nonneg f, sq_nonneg a]

/-- One polynomial for all cases: `K GG(a, d, f, ± ...) + (terms linear in a, d, f, d², f²) - (linear penalties)`. -/
noncomputable def PP (K A0 A1 Ad Af B : ℝ) (σ τ : ℝ) (a e e' d f : ℝ) : ℝ :=
  K * GG a d f (σ * (d * f) + τ * (d ^ 3 * f)) + A0 + A1 * a + Ad * d + Af * f + B * (d ^ 2 + f ^ 2)
    - e * (109 / 100 * (d - 1 / 3)) - e' * (109 / 100 * (f - 1 / 3))

theorem PP_corners {K A0 A1 Ad Af B σ τ a c u : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hτ : 0 ≤ τ) (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hu : 1 / 3 < u) (hu1 : u ≤ 1)
    (h00 : PP K A0 A1 Ad Af B σ τ a 0 0 0 0 ≤ c) (h01 : PP K A0 A1 Ad Af B σ τ a 0 0 0 (1 / 3) ≤ c)
    (h02 : PP K A0 A1 Ad Af B σ τ a 0 1 0 u ≤ c) (h10 : PP K A0 A1 Ad Af B σ τ a 0 0 (1 / 3) 0 ≤ c)
    (h11 : PP K A0 A1 Ad Af B σ τ a 0 0 (1 / 3) (1 / 3) ≤ c) (h12 : PP K A0 A1 Ad Af B σ τ a 0 1 (1 / 3) u ≤ c)
    (h20 : PP K A0 A1 Ad Af B σ τ a 1 0 u 0 ≤ c) (h21 : PP K A0 A1 Ad Af B σ τ a 1 0 u (1 / 3) ≤ c)
    (h22 : PP K A0 A1 Ad Af B σ τ a 1 1 u u ≤ c) {d f : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ u) (hf : 0 ≤ f) (hf1 : f ≤ u) :
    K * GG a d f (σ * (d * f) + τ * (d ^ 3 * f)) + A0 + A1 * a + Ad * d + Af * f + B * (d ^ 2 + f ^ 2)
      ≤ c + lin d + lin f := by
  obtain ⟨e, e', he, he', h⟩ := corners (P := PP K A0 A1 Ad Af B σ τ a) (c := c) hu
    (fun e e' f hf _ => ⟨K * ((1 - a ^ 2) ^ 2 / 2 + (1 + (a ^ 2) ^ 2) * (1 + f ^ 2) / 4 - 3 / 2 * a ^ 2 * (1 - f ^ 2)) + B,
      K * (a * (1 + a ^ 2) * (τ * f)), K * (a * (1 + a ^ 2) * (σ * f)) + Ad - e * (109 / 100),
      PP K A0 A1 Ad Af B σ τ a e e' 0 f,
      add_nonneg (mul_nonneg hK (lead ha ha1 hf)) hB, mul_nonneg hK (by positivity), fun t => by unfold PP GG; ring⟩)
    (fun e e' d hd _ => ⟨K * ((1 - a ^ 2) ^ 2 / 2 + (1 + (a ^ 2) ^ 2) * (1 + d ^ 2) / 4 - 3 / 2 * a ^ 2 * (1 - d ^ 2)) + B,
      0, K * (a * (1 + a ^ 2) * (σ * d + τ * d ^ 3)) + Af - e' * (109 / 100),
      PP K A0 A1 Ad Af B σ τ a e e' d 0,
      add_nonneg (mul_nonneg hK (lead ha ha1 hd)) hB, le_rfl, fun t => by unfold PP GG; ring⟩)
    hu1 h00 h01 h02 h10 h11 h12 h20 h21 h22 (fun e d => by unfold PP; ring) (fun e f => by unfold PP; ring) hd hd1 hf hf1
  have := lin_ge he
  have := lin_ge he'
  unfold PP at h
  linarith

/-! ### The four inequalities -/

/-- Two active entries, the exact case: `ε = -1`, `d ≥ f ≥ 0`, `a ≤ 2/5`.  Equality almost at `a = 1/5`, `d = f = 1/3`. -/
theorem two_main {a d f : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 2 / 5) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    35 / 96 * GG a d f (-(1 - d ^ 2) * (d * f)) - 702 / 1000 * a - 649 / 1000 * (1 - d)
      + 649 / 1000 * a * (1 + (d + f) / 2) ≤ 139 / 1440 + lin d + lin f := by
  have h := PP_corners (K := 35 / 96) (A0 := -(649 / 1000)) (A1 := -(53 / 1000)) (Ad := 649 / 1000 + 649 / 2000 * a)
    (Af := 649 / 2000 * a) (B := 0) (σ := -1) (τ := 1) (a := a) (c := 139 / 1440) (u := 1) (by norm_num) le_rfl
    zero_le_one ha (by linarith) (by norm_num) le_rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd hd1 hf hf1
  · have e : GG a d f (-(1 - d ^ 2) * (d * f)) = GG a d f (-1 * (d * f) + 1 * (d ^ 3 * f)) := by congr 1; ring
    rw [e]; linarith
  all_goals unfold PP GG
  all_goals have b0 : 0 ≤ (2 / 5 - a) ^ 4 := by positivity
  all_goals have b1 : 0 ≤ a * (2 / 5 - a) ^ 3 := mul_nonneg ha (pow_nonneg (by linarith) 3)
  all_goals have b2 : 0 ≤ a ^ 2 * (2 / 5 - a) ^ 2 := by positivity
  all_goals have b3 : 0 ≤ a ^ 3 * (2 / 5 - a) := mul_nonneg (by positivity) (by linarith)
  all_goals have b4 : 0 ≤ a ^ 4 := by positivity
  case refine_5 =>
    have t0 : 0 ≤ (a - 1 / 5) ^ 2 * (2 / 5 - a) ^ 2 := by positivity
    have t1 : 0 ≤ (a - 1 / 5) ^ 2 * (a * (2 / 5 - a)) := mul_nonneg (sq_nonneg _) (mul_nonneg ha (by linarith))
    have t2 : 0 ≤ (a - 1 / 5) ^ 2 * a ^ 2 := by positivity
    nlinarith [sq_nonneg (a - 1 / 5), sq_nonneg (a - 199 / 1000), sq_nonneg (a - 201 / 1000)]
  all_goals nlinarith

/-- Two active entries, all other signs (`d ≥ f` is not needed). -/
theorem two_crude {a d f : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 2 / 5) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    35 / 96 * GG a d f (d * f) - 702 / 1000 * a - 649 / 1000 * (1 - d) + 649 / 1000 * a * (1 + d / 2)
      ≤ 139 / 1440 + lin d + lin f := by
  have h := PP_corners (K := 35 / 96) (A0 := -(649 / 1000)) (A1 := -(53 / 1000)) (Ad := 649 / 1000 + 649 / 2000 * a)
    (Af := 0) (B := 0) (σ := 1) (τ := 0) (a := a) (c := 139 / 1440) (u := 1) (by norm_num) le_rfl
    le_rfl ha (by linarith) (by norm_num) le_rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd hd1 hf hf1
  · have e : GG a d f (d * f) = GG a d f (1 * (d * f) + 0 * (d ^ 3 * f)) := by congr 1; ring
    rw [e]; linarith
  all_goals unfold PP GG
  all_goals have b0 : 0 ≤ (2 / 5 - a) ^ 4 := by positivity
  all_goals have b1 : 0 ≤ a * (2 / 5 - a) ^ 3 := mul_nonneg ha (pow_nonneg (by linarith) 3)
  all_goals have b2 : 0 ≤ a ^ 2 * (2 / 5 - a) ^ 2 := by positivity
  all_goals have b3 : 0 ≤ a ^ 3 * (2 / 5 - a) := mul_nonneg (by positivity) (by linarith)
  all_goals have b4 : 0 ≤ a ^ 4 := by positivity
  all_goals nlinarith

/-- Two active entries, one of them with `a ≥ 2/5`; then `d, f ≤ 1/3 + 20/109`. -/
theorem two_side {a d f : ℝ} (ha : 2 / 5 ≤ a) (ha1 : a ≤ 1 / 2) (hd : 0 ≤ d) (hd1 : d ≤ 1 / 3 + 20 / 109) (hf : 0 ≤ f)
    (hf1 : f ≤ 1 / 3 + 20 / 109) :
    35 / 48 * GG a d f (d * f) - 2 * a - (1 - d) + a * (1 + (d + f) / 2) ≤ 317 / 360 - 11 / 16 + lin d + lin f := by
  have h := PP_corners (K := 35 / 48) (A0 := -1) (A1 := -1) (Ad := 1 + a / 2)
    (Af := a / 2) (B := 0) (σ := 1) (τ := 0) (a := a) (c := 317 / 360 - 11 / 16) (u := 1 / 3 + 20 / 109) (by norm_num) le_rfl
    le_rfl (by linarith) ha1 (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd hd1 hf hf1
  · have e : GG a d f (d * f) = GG a d f (1 * (d * f) + 0 * (d ^ 3 * f)) := by congr 1; ring
    rw [e]; linarith
  all_goals unfold PP GG
  all_goals have b0 : 0 ≤ (1 / 2 - a) ^ 4 := by positivity
  all_goals have b1 : 0 ≤ (a - 2 / 5) * (1 / 2 - a) ^ 3 := mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)
  all_goals have b2 : 0 ≤ (a - 2 / 5) ^ 2 * (1 / 2 - a) ^ 2 := by positivity
  all_goals have b3 : 0 ≤ (a - 2 / 5) ^ 3 * (1 / 2 - a) := mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  all_goals have b4 : 0 ≤ (a - 2 / 5) ^ 4 := by positivity
  all_goals nlinarith

/-- Three active entries: one third for each. -/
theorem three_one {a d f : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    35 / 144 * GG a d f (d * f) - 3 / 5 * a - 7 / 20 * ((1 - a) * (2 - d ^ 2 - f ^ 2))
      ≤ (317 / 360 - 27 / 16) / 3 + lin d + lin f := by
  have h := PP_corners (K := 35 / 144) (A0 := -(7 / 10)) (A1 := 1 / 10) (Ad := 0)
    (Af := 0) (B := 7 / 20 * (1 - a)) (σ := 1) (τ := 0) (a := a) (c := (317 / 360 - 27 / 16) / 3) (u := 1) (by norm_num)
    (by linarith) le_rfl ha ha1 (by norm_num) le_rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd hd1 hf hf1
  · have e : GG a d f (d * f) = GG a d f (1 * (d * f) + 0 * (d ^ 3 * f)) := by congr 1; ring
    rw [e]; linarith
  all_goals unfold PP GG
  all_goals have b0 : 0 ≤ (1 / 2 - a) ^ 4 := by positivity
  all_goals have b1 : 0 ≤ a * (1 / 2 - a) ^ 3 := mul_nonneg ha (pow_nonneg (by linarith) 3)
  all_goals have b2 : 0 ≤ a ^ 2 * (1 / 2 - a) ^ 2 := by positivity
  all_goals have b3 : 0 ≤ a ^ 3 * (1 / 2 - a) := mul_nonneg (by positivity) (by linarith)
  all_goals have b4 : 0 ≤ a ^ 4 := by positivity
  all_goals nlinarith

/-- One active entry. -/
theorem one_one {a d f : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    35 / 48 * GG a d f (d * f) - 2 * a ≤ 317 / 360 + 5 / 16 + lin d + lin f := by
  have h := PP_corners (K := 35 / 48) (A0 := 0) (A1 := -2) (Ad := 0)
    (Af := 0) (B := 0) (σ := 1) (τ := 0) (a := a) (c := 317 / 360 + 5 / 16) (u := 1) (by norm_num) le_rfl
    le_rfl ha ha1 (by norm_num) le_rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd hd1 hf hf1
  · have e : GG a d f (d * f) = GG a d f (1 * (d * f) + 0 * (d ^ 3 * f)) := by congr 1; ring
    rw [e]; linarith
  all_goals unfold PP GG
  all_goals have b0 : 0 ≤ (1 / 2 - a) ^ 4 := by positivity
  all_goals have b1 : 0 ≤ a * (1 / 2 - a) ^ 3 := mul_nonneg ha (pow_nonneg (by linarith) 3)
  all_goals have b2 : 0 ≤ a ^ 2 * (1 / 2 - a) ^ 2 := by positivity
  all_goals have b3 : 0 ≤ a ^ 3 * (1 / 2 - a) := mul_nonneg (by positivity) (by linarith)
  all_goals have b4 : 0 ≤ a ^ 4 := by positivity
  all_goals nlinarith

end TangentTurns
