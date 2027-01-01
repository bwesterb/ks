import FirstTypes.ZeroFar

/-! # The coordinates of 064x, section 1: `B = (1,0,0)`, `C = (p,k,0)`, `A = (a,r,-1)` with `R(A,B,C)` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes

namespace PairTypes

/-- The numbers of 064x: `p = B·C`, `k² = 1 - p²`, `rs = p`, and the parameter `t` of the missed base. -/
structure Num (p k a r s t : ℝ) : Prop where
  p0 : 0 < p
  k0 : 0 < k
  a0 : 0 < a
  r0 : 0 < r
  s0 : 0 < s
  t0 : 0 < t
  pk : p ^ 2 + k ^ 2 = 1
  rs : r * s = p
  ak : a * k = s * (1 + r ^ 2)
  rt : r < t
  tt : p ^ 2 * (1 + r ^ 2) * (1 + t ^ 2) = k ^ 2 * r * (t - r)

/-- Coordinates of the blockers and of the axes. -/
structure Co {V : Type} (y : V → E) (z : Fin 5 → V) (ax : Fin 3 → V) (p k a r t : ℝ) : Prop where
  yA : y (z 0) = !₂[a, r, -1]
  yB : y (z 1) = !₂[1, 0, 0]
  yC : y (z 2) = !₂[p, k, 0]
  fA : ∃ κ f : ℝ, κ ≠ 0 ∧ 0 < f ∧ f * k = p * (1 + t ^ 2) ∧ a * f = t - r ∧ y (ax 0) = κ • !₂[f, 1, t]
  fB : ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[0, -t, 1]
  fC : ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[k, -p, -(p * t)]

namespace Num

variable {p k a r s t : ℝ} (h : Num p k a r s t)
include h

/-- Equation (1) of the text, multiplied by `rt`. -/
theorem eq1 : k ^ 2 * (r * t) = r ^ 2 + p ^ 2 + p ^ 2 * (1 + r ^ 2) * t ^ 2 := by
  linear_combination (-1 : ℝ) * h.tt + r ^ 2 * h.pk

theorem k1 : k < 1 := by
  by_contra n; have := pow_le_pow_left₀ zero_le_one (not_lt.1 n) 2; have := h.pk; have := pow_pos h.p0 2; linarith

/-- `p² H t < k² r`. -/
theorem ht : p ^ 2 * (1 + r ^ 2) * t < k ^ 2 * r := by
  refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) h.t0.le
  have := h.eq1; have := pow_pos h.r0 2; have := pow_pos h.p0 2; linarith

/-- `T > s`, that is `pst < 1`. -/
theorem pst : p * s * t < 1 := by
  refine lt_of_mul_lt_mul_left (?_ : r * _ < r * _) h.r0.le
  have a1 := h.ht; have a2 := h.k1; have := h.k0; have := h.r0
  have a3 : k ^ 2 * r < 1 * r := mul_lt_mul_of_pos_right (pow_lt_one₀ h.k0.le a2 two_ne_zero) h.r0
  have a4 : r * (p * s * t) = p ^ 2 * t := by rw [← h.rs]; ring
  have := mul_pos (mul_pos (pow_pos h.p0 2) (pow_pos h.r0 2)) h.t0
  rw [a4]; linarith

theorem h1 : p ^ 2 * (1 + r ^ 2) < k ^ 2 := by
  refine lt_of_mul_lt_mul_right (?_ : _ * r < _ * r) h.r0.le
  have a1 := h.ht; have := mul_lt_mul_of_pos_left h.rt (mul_pos (pow_pos h.p0 2) (by positivity : 0 < 1 + r ^ 2)); linarith

/-- The arithmetic-geometric mean bound. -/
theorem am : 4 * (r ^ 2 + p ^ 2) * (p ^ 2 * (1 + r ^ 2)) ≤ (k ^ 2 * r) ^ 2 := by
  have t2 := pow_pos h.t0 2
  refine le_of_mul_le_mul_right (?_ : _ * t ^ 2 ≤ _ * t ^ 2) t2
  have e : (k ^ 2 * r) ^ 2 * t ^ 2 = (k ^ 2 * (r * t)) ^ 2 := by ring
  rw [e, h.eq1]; have := sq_nonneg (r ^ 2 + p ^ 2 - p ^ 2 * (1 + r ^ 2) * t ^ 2); linarith

theorem p3 : 3 * p ≤ 1 := by
  have q : (2 * (p * (r * (1 + p)))) ^ 2 ≤ (k ^ 2 * r) ^ 2 := by
    refine le_trans ?_ h.am
    have := mul_nonneg (sq_nonneg p) (sq_nonneg (r ^ 2 - p)); linarith
  have q := le_of_sq_le_sq q (by have := h.r0; positivity)
  have q1 : 2 * p * (1 + p) ≤ k ^ 2 := le_of_mul_le_mul_right (by linarith) h.r0
  have q2 : (1 + p) * (3 * p) ≤ (1 + p) * 1 := by have := h.pk; linarith
  exact le_of_mul_le_mul_left q2 (by have := h.p0; linarith)

/-- `4p²H ≤ k²`. -/
theorem h4 : 4 * (p ^ 2 * (1 + r ^ 2)) ≤ k ^ 2 := by
  have r2 := pow_pos h.r0 2; have p2 := pow_pos h.p0 2; have k2 := pow_pos h.k0 2
  have H : 0 < 1 + r ^ 2 := by positivity
  have q : r ^ 2 * (4 * (p ^ 2 * (1 + r ^ 2))) ≤ r ^ 2 * (k ^ 2 * k ^ 2) := by
    have := h.am; have := mul_pos p2 (mul_pos p2 H); linarith
  have q := le_of_mul_le_mul_left q r2
  have : k ^ 2 * k ^ 2 ≤ k ^ 2 * 1 := mul_le_mul_of_nonneg_left (by have := h.pk; linarith) k2.le
  linarith

/-- `a² - a²/H = a² r²/H ≤ 1/4`. -/
theorem a4 : 4 * (a ^ 2 * r ^ 2) ≤ 1 + r ^ 2 := by
  have k2 := pow_pos h.k0 2
  have H : 0 < 1 + r ^ 2 := by positivity
  refine le_of_mul_le_mul_right (?_ : _ * k ^ 2 ≤ _ * k ^ 2) k2
  have e : 4 * (a ^ 2 * r ^ 2) * k ^ 2 = 4 * (p ^ 2 * (1 + r ^ 2)) * (1 + r ^ 2) := by rw [← h.rs]; linear_combination 4 * r ^ 2 * (a * k + s * (1 + r ^ 2)) * h.ak
  rw [e]; have := mul_le_mul_of_nonneg_right h.h4 H.le; linarith

/-- The exchange of `B` and `C`. -/
theorem swap : Num p k (a * p + r * k) s r (1 / (p * t)) := by
  have p0 := h.p0; have k0 := h.k0; have a0 := h.a0; have r0 := h.r0; have s0 := h.s0; have t0 := h.t0
  have e : (a * p + r * k) * k = r * (1 + s ^ 2) := by
    linear_combination p * h.ak + r * h.pk + (r * p - s) * h.rs
  refine ⟨p0, k0, by positivity, s0, r0, by positivity, h.pk, by rw [mul_comm]; exact h.rs, e, by rw [lt_div_iff₀ (by positivity)]; have := h.pst; linarith, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 1 / (p * t) := ⟨_, rfl⟩
  have T1 : p * t * T = 1 := by rw [hT]; field_simp
  rw [← hT]
  have n : r ^ 2 * (p * t) ^ 2 ≠ 0 := by positivity
  refine mul_left_cancel₀ n ?_
  calc r ^ 2 * (p * t) ^ 2 * (p ^ 2 * (1 + s ^ 2) * (1 + T ^ 2)) = p ^ 2 * (r ^ 2 + (r * s) ^ 2) * ((p * t) ^ 2 + (p * t * T) ^ 2) := by ring
    _ = k ^ 2 * (r * (r * s) * (p * t) * (p * t * T) - (r * s) ^ 2 * (p * t) ^ 2) := by
      rw [h.rs, T1]; linear_combination (-p ^ 2) * h.eq1 + p ^ 4 * t ^ 2 * h.pk
    _ = _ := by ring

end Num

/-- Rescaling of the five rays; the axes stay. -/
theorem rescale {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax) (ε : Fin 5 → ℝ) (e0 : ∀ n, ε n ≠ 0) :
    ∃ (y : V → E) (l : V → ℝ), Same x y l ∧ (∀ n, y (z n) = ε n • x (z n)) ∧ ∀ j, y (ax j) = x (ax j) := by
  classical
  let l : V → ℝ := fun v => if h : ∃ n, z n = v then ε h.choose else 1
  have hl : ∀ n, l (z n) = ε n := fun n => by
    have h : ∃ m, z m = z n := ⟨n, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos h]; congr 1
    by_contra e; exact k.inj _ _ e h.choose_spec
  have hl' : ∀ j, l (ax j) = 1 := fun j => by
    change dite _ _ _ = _
    rw [dif_neg]; rintro ⟨p, h⟩; exact k.off single_two p (by rw [h]; exact k.mem j)
  refine ⟨fun v => l v • x v, l, ⟨fun v => ?_, fun v w => by rw [real_inner_smul_left, real_inner_smul_right]; ring⟩, fun n => by change l _ • _ = _; rw [hl], fun j => by change l _ • _ = _; rw [hl', one_smul]⟩
  change dite _ _ _ ≠ 0; split_ifs; exacts [e0 _, one_ne_zero]

/-- The word `R(A,B,C)` gives the coordinates; the rays `D`, `E` can be multiplied freely. -/
theorem coordinates {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax) (rA : R x (z 0) (z 1) (z 2)) :
    ∃ (y : V → E) (p k' a r s t : ℝ), Five y F t₀ single z ax ∧ (∀ u v w, R y u v w ↔ R x u v w) ∧ Num p k' a r s t ∧ Co y z ax p k' a r t := by
  obtain ⟨y, l, b, c, same, hb, hc, y0, y1, y2, -, -⟩ := normal k.sys.rays (k.non 0 1 (by decide)) (k.non 0 2 (by decide)) (k.inj 0 1 (by decide)) (k.inj 0 2 (by decide)) rA
  have k1 := k.same same
  obtain ⟨t, t0, tt, ⟨κ₀, κ00, a0⟩, ⟨κ₁, κ10, a1⟩, κ₂, κ20, a2⟩ := axes k1 hb hc y0 y1 y2
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have n0 : 0 < b ^ 2 + c ^ 2 * (1 + b ^ 2) := by positivity
  obtain ⟨h, h0, hh⟩ : ∃ h, 0 < h ∧ h ^ 2 = 1 + b ^ 2 := ⟨√_, Real.sqrt_pos.2 H0, Real.sq_sqrt H0.le⟩
  obtain ⟨j, j0, hj⟩ : ∃ j, 0 < j ∧ j ^ 2 = 1 + c ^ 2 := ⟨√_, Real.sqrt_pos.2 J0, Real.sq_sqrt J0.le⟩
  obtain ⟨n, n0, hn⟩ : ∃ n, 0 < n ∧ n ^ 2 = b ^ 2 + c ^ 2 * (1 + b ^ 2) := ⟨√_, Real.sqrt_pos.2 n0, Real.sq_sqrt n0.le⟩
  let y' : V → E := fun v => !₂[(y v 0 + b * y v 1) / h, (b ^ 2 * y v 0 - b * y v 1 + c * (1 + b ^ 2) * y v 2) / (h * n), (-(b * c) * y v 0 + c * y v 1 + b * y v 2) / n]
  have iso : ∀ u0 u1 u2 v0 v1 v2 : ℝ, (u0 + b * u1) / h * ((v0 + b * v1) / h) + (b ^ 2 * u0 - b * u1 + c * (1 + b ^ 2) * u2) / (h * n) * ((b ^ 2 * v0 - b * v1 + c * (1 + b ^ 2) * v2) / (h * n)) + (-(b * c) * u0 + c * u1 + b * u2) / n * ((-(b * c) * v0 + c * v1 + b * v2) / n) = u0 * v0 + u1 * v1 + u2 * v2 := fun u0 u1 u2 v0 v1 v2 => by
    have e1 : ∀ p q : ℝ, p / h * (q / h) = p * q / (1 + b ^ 2) := fun p q => by rw [← hh]; field_simp
    have e2 : ∀ p q : ℝ, p / (h * n) * (q / (h * n)) = p * q / ((1 + b ^ 2) * (b ^ 2 + c ^ 2 * (1 + b ^ 2))) := fun p q => by rw [← hn, ← hh]; field_simp
    have e3 : ∀ p q : ℝ, p / n * (q / n) = p * q / (b ^ 2 + c ^ 2 * (1 + b ^ 2)) := fun p q => by rw [← hn]; field_simp
    rw [e1, e2, e3]; field_simp; ring
  have same' : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by
    rw [one_mul, one_mul]; change ⟪(!₂[_, _, _] : E), !₂[_, _, _]⟫_ℝ = _
    rw [ip3, iso, inner_eq]⟩
  have k2 := k1.same same'
  have tb : t < b * c := by refine lt_of_mul_lt_mul_right (?_ : t * t < b * c * t) t0.le; linarith
  have g0 : 0 < c * (1 + b ^ 2) - b * t := by have := mul_lt_mul_of_pos_left tb hb; linarith
  have bt : 0 < b + c * t := by positivity
  obtain ⟨y'', l'', same'', h5, h6⟩ := rescale k2 ![n / (b * c), 1 / h, 1 / j, 1, 1] (by intro n'; fin_cases n'; exacts [(by positivity : n / (b * c) ≠ 0), (by positivity : 1 / h ≠ 0), (by positivity : 1 / j ≠ 0), one_ne_zero, one_ne_zero])
  have v3 : ∀ a b c a' b' c' : ℝ, a = a' → b = b' → c = c' → (!₂[a, b, c] : E) = !₂[a', b', c'] := by rintro a b c _ _ _ rfl rfl rfl; rfl
  have ev : ∀ v p q r, y v = !₂[p, q, r] → y' v = !₂[(p + b * q) / h, (b ^ 2 * p - b * q + c * (1 + b ^ 2) * r) / (h * n), (-(b * c) * p + c * q + b * r) / n] := fun v p q r h => by change !₂[_, _, _] = _; rw [h]; simp
  have hj' := hj; have hh' := hh; have hn' := hn
  obtain ⟨g, hg⟩ : ∃ g, g = c * (1 + b ^ 2) - b * t := ⟨_, rfl⟩
  rw [← hg] at g0
  have gt : t * g = b + c * t := by rw [hg]; linear_combination b * tt
  have tg : 1 + (h * (b + c * t) / g) ^ 2 = b * t * n ^ 2 / g := by
    field_simp; rw [hh, hn, hg]; linear_combination (-(b ^ 2 + c ^ 2 * (1 + b ^ 2)) * (1 + b ^ 2)) * tt
  have kr : n ^ 2 = b ^ 2 + c ^ 2 * h ^ 2 := by rw [hn, hh]
  have tr : h * (b + c * t) / g - b / (c * h) = t * n ^ 2 / (g * c * h) := by field_simp; rw [kr, hg, hh]; ring
  have N : Num (1 / (h * j)) (n / (h * j)) (n / (b * c * h)) (b / (c * h)) (c / (b * j)) (h * (b + c * t) / g) := by
    refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, ?_, by field_simp, ?_, ?_, ?_⟩
    · field_simp; rw [hn, hh, hj]; ring
    · field_simp; rw [kr]; ring
    · have : 0 < t * n ^ 2 / (g * c * h) := by positivity
      linarith
    · rw [tr, tg]; field_simp; rw [kr]; ring
  refine ⟨y'', _, _, _, _, _, _, k2.same same'', fun u v w => same''.R.trans (same'.R.trans same.R), N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h5]; change (n / (b * c)) • y' (z 0) = _; rw [ev _ _ _ _ y0, smv]; apply v3
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
  · rw [h5]; change (1 / h) • y' (z 1) = _; rw [ev _ _ _ _ y1, smv]; apply v3
    · field_simp; rw [hh]
    · field_simp; ring
    · field_simp; ring
  · rw [h5]; change (1 / j) • y' (z 2) = _; rw [ev _ _ _ _ y2, smv]; apply v3
    · field_simp; ring
    · field_simp; rw [hn]; ring
    · field_simp; ring
  · refine ⟨κ₀ * (g / (h * n)), b * t * n / g, by positivity, by positivity, ?_, ?_, ?_⟩
    · rw [tg]; field_simp
    · rw [tr]; field_simp
    · rw [h6, ev _ _ _ _ (a0.trans (smv _ _ _ _)), smv]; apply v3
      · field_simp; ring
      · rw [hg]; field_simp; ring
      · field_simp; ring
  · refine ⟨-κ₁ * (g / n), mul_ne_zero (neg_ne_zero.2 κ10) (by positivity), ?_⟩
    rw [h6, ev _ _ _ _ (a1.trans (smv _ _ _ _)), smv]; apply v3
    · field_simp; ring
    · field_simp; rw [hh]; ring
    · rw [hg]; field_simp; ring
  · refine ⟨κ₂ * ((b + c * t) * j / n), by positivity, ?_⟩
    rw [h6, ev _ _ _ _ (a2.trans (smv _ _ _ _)), smv]; apply v3
    · field_simp; ring
    · field_simp; ring
    · field_simp; linear_combination (-g * c) * tt - (b + c * t) * gt

end PairTypes
