import PairTypes.FiveEnd

/-! # Type 6: coordinates in both charts and the three two-star tests (064z, section 1) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ChainOfThree

/-- The `B` chart: `D = (1,0,ky)`, `E = (-m,h,1)`, `m = (y-ph)/k`. -/
def Bch (p k a r s t y h : ℝ) : Prop := ∃ (V : Type) (Y : V → E) (F : Finset (Finset V)) (t₀ : Finset V) (z : Fin 5 → V) (ax : Fin 3 → V), Five Y F t₀ single z ax ∧ Num p k a r s t ∧ Co Y z ax p k a r t ∧
  Y (z 3) = !₂[1, 0, k * y] ∧ Y (z 4) = !₂[-((y - p * h) / k), h, 1]

/-- The `C` chart: the places 1, 2 are `C`, `B`, the places 3, 4 are `E = (e,-y,1)`, `D = (p,k,ky)`, `ke = h-py`. -/
def Cch (p k b s r T y h : ℝ) : Prop := ∃ (V : Type) (Y : V → E) (F : Finset (Finset V)) (t₀ : Finset V) (z : Fin 5 → V) (ax : Fin 3 → V), Five Y F t₀ single z ax ∧ Num p k b s r T ∧ Co Y z ax p k b s T ∧
  Y (z 3) = !₂[(h - p * y) / k, -y, 1] ∧ Y (z 4) = !₂[p, k, k * y]

theorem Bch.toC {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) : Cch p k (a * p + r * k) s r (1 / (p * t)) y h := by
  obtain ⟨V, Y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := H
  have k0 := n.k0.ne'
  obtain ⟨y', z', ax', k', co', -, hz, hy⟩ := exchange k₁ n co
  have ev : ∀ v a b c, Y v = !₂[a, b, c] → y' v = !₂[p * a + k * b, k * a - p * b, c] := fun v a b c h => by rw [hy, h]; simp
  refine ⟨V, y', F, t₀, z', ax', k', n.swap, co', ?_, ?_⟩
  · rw [hz]; change y' (z 4) = _; rw [ev _ _ _ _ h4]; exact v3 (by field_simp; linear_combination h * n.pk) (by field_simp; ring) rfl
  · rw [hz]; change y' (z 3) = _; rw [ev _ _ _ _ h3]; exact v3 (by ring) (by ring) rfl

theorem Bch.num {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) : Num p k a r s t := by
  obtain ⟨V, Y, F, t₀, z, ax, k₁, n, -⟩ := H; exact n

/-- **Drop `B, D`** with the axis blocked by `B`. -/
theorem Bch.bd {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) (h0 : h ≠ 0) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (A1 : 1 ≤ n₁ * r) (A2 : 1 + a * (k * y) ≤ n₂ * r) (A3 : -(1 + a * (k * y)) ≤ l₂ * r) (C2 : p * y ≤ n₂) (C3 : -(p * y) ≤ l₂)
    (E1 : -n₁ * h ^ 2 ≤ h) (E2 : h ≤ l₁ * h ^ 2) (E3 : -n₂ * h ^ 2 ≤ (1 + y ^ 2 - p * y * h) * h) (E4 : (1 + y ^ 2 - p * y * h) * h ≤ l₂ * h ^ 2) (f2 : 1 ≤ n₂ * t)
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + (k * y) ^ 2) (c12 : n₁ * l₂ < 1 + (k * y) ^ 2) (c21 : n₂ * l₁ < 1 + (k * y) ^ 2) : False := by
  obtain ⟨V, Y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := H
  have k0 := n.k0; have r0 := n.r0; have t0 := n.t0
  have f1 : 1 ≤ n₁ * t := A1.trans (mul_le_mul_of_nonneg_left n.rt.le hn₁)
  obtain ⟨m, hm⟩ : ∃ m, m = (y - p * h) / k := ⟨_, rfl⟩
  have km : k * m = y - p * h := by rw [hm]; field_simp
  rw [← hm] at h4
  obtain ⟨κ, κ0, hB⟩ := co.fB
  refine drop_bounds k₁ (m := 1) (n := 3) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[0, 1, 0]) (w₁ := !₂[0, 0, 1]) (w₂ := !₂[-(k * y), 0, 1])
    (fun h => by have := congrArg (fun v : E => v 1) h; simp at this) (fun h => by have := congrArg (fun v : E => v 2) h; simp at this) (fun h => by have := congrArg (fun v : E => v 2) h; simp at this)
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [co.yB, ip3]; ring) (by rw [h3, ip3]; ring) (by rw [co.yB, ip3]; ring) (by rw [h3, ip3]; ring) (by rw [ip3]; norm_num) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith)
  have r2 := pow_pos r0 2; have k2 := pow_pos k0 2; have t2 := pow_pos t0 2
  have sc : ∀ c u v : ℝ, 0 < c → u ≤ v → c * u ≤ c * v := fun c u v h h' => mul_le_mul_of_nonneg_left h' h.le
  rintro q (⟨q, q0, q1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases q
    · change Bd _ _ _ _ _ _ _ (Y (z 0)); rw [co.yA]; unfold Bd; rw [ip3, ip3, ip3]
      have a1 := sc r _ _ r0 A1; have a2 := sc r _ _ r0 A2; have a3 := sc r _ _ r0 A3; have a4 := mul_nonneg hl₁ r2.le
      refine ⟨by simpa using r0.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (q0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (Y (z 2)); rw [co.yC]; unfold Bd; rw [ip3, ip3, ip3]
      have a2 := sc _ _ _ k2 C2; have a3 := sc _ _ _ k2 C3; have a4 := mul_nonneg hl₁ k2.le; have a5 := mul_nonneg hn₁ k2.le
      refine ⟨by simpa using k0.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (q1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (Y (z 4)); rw [h4]; unfold Bd
      have x1 : ⟪(!₂[-m, h, 1] : E), !₂[0, 1, 0]⟫_ℝ = h := by rw [ip3]; ring
      have x2 : ⟪(!₂[-m, h, 1] : E), !₂[0, 0, 1]⟫_ℝ = 1 := by rw [ip3]; ring
      have x3 : ⟪(!₂[-m, h, 1] : E), !₂[-(k * y), 0, 1]⟫_ℝ = 1 + y ^ 2 - p * y * h := by rw [ip3]; linear_combination y * km
      rw [x1, x2, x3]
      refine ⟨h0, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [Set.mem_singleton_iff.1 hj, hB]; unfold Bd; simp only [real_inner_smul_left, ip3]
    have κ2 : 0 < κ ^ 2 := by positivity
    have W := mul_pos κ2 t0
    have a1 := sc _ _ _ W f1; have a2 := sc _ _ _ W f2; have a3 := mul_nonneg hl₁ (mul_pos κ2 t2).le; have a4 := mul_nonneg hl₂ (mul_pos κ2 t2).le
    refine ⟨mul_ne_zero κ0 (by simpa using t0.ne'), ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Drop `C, D`** with the axis blocked by `C`, for positive `y`; `v₁ = rG + py(1+sy)`. -/
theorem Cch.cd {p k b s r T y h : ℝ} (H : Cch p k b s r T y h) (y0 : 0 < y) (h0 : 0 ≤ h) (t1 : p * r < k ^ 2 * (y * (1 + s * y))) (t2 : (h - p * y) * (r * (1 + y ^ 2) + p * y * (1 + s * y)) < (1 + s * y) * (1 + (k * y) ^ 2)) : False := by
  obtain ⟨V, Y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := H
  have p0 := n.p0; have k0 := n.k0; have s0 := n.r0; have r0 := n.s0; have T0 := n.t0; have bk := n.ak; have rs := n.rs; have pk := n.pk; have sT := n.rt
  obtain ⟨e, he⟩ : ∃ e, e = (h - p * y) / k := ⟨_, rfl⟩
  have ke : k * e = h - p * y := by rw [he]; field_simp
  rw [← he] at h3; rw [← ke] at t2
  obtain ⟨κ, κ0, hB⟩ := co.fB
  obtain ⟨G, hG⟩ : ∃ G, G = 1 + y ^ 2 := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  have q0 : 0 < 1 + s * y := by positivity
  have J0 : 0 < 1 + (k * y) ^ 2 := by positivity
  rw [← hG] at t2
  obtain ⟨v, hv⟩ : ∃ v, v * (1 + s * y) = r * G + p * y * (1 + s * y) := ⟨_, div_mul_cancel₀ _ q0.ne'⟩
  have vp : p * y ≤ v := by refine le_of_mul_le_mul_right (?_ : _ * (1 + s * y) ≤ _ * (1 + s * y)) q0; rw [hv]; have := mul_pos r0 G0; linarith
  have py := mul_pos p0 y0
  have v0 : 0 < v := by linarith
  have a1 : p * v < y * (1 + (k * y) ^ 2) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + s * y) < _ * (1 + s * y)) q0.le
    have e1 : p * v * (1 + s * y) = p * (r * G + p * y * (1 + s * y)) := by rw [← hv]; ring
    have i1 := mul_lt_mul_of_pos_right t1 G0
    have e2 : y * (1 + (k * y) ^ 2) * (1 + s * y) - p * (r * G + p * y * (1 + s * y)) = G * (k ^ 2 * (y * (1 + s * y))) - G * (p * r) := by rw [hG]; linear_combination (-(y * (1 + s * y))) * pk
    rw [e1]; linarith
  have a2 : k * e * v < 1 + (k * y) ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + s * y) < _ * (1 + s * y)) q0.le
    have e1 : k * e * v * (1 + s * y) = k * e * (r * G + p * y * (1 + s * y)) := by rw [← hv]; ring
    rw [e1]; linarith
  obtain ⟨g, hg⟩ : ∃ g, g * (1 + s * y) = y - s := ⟨_, div_mul_cancel₀ _ q0.ne'⟩
  obtain ⟨l, hl⟩ : ∃ l, l = max 0 g := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; exact le_max_left _ _
  have gl : g ≤ l := by rw [hl]; exact le_max_right _ _
  have ly : l < y := by
    rw [hl]; refine max_lt y0 ?_
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + s * y) < _ * (1 + s * y)) q0.le
    rw [hg]; have := mul_pos s0 (mul_pos y0 y0); linarith
  obtain ⟨n₂, hn⟩ : ∃ n₂, n₂ = max (p / y) (k * e) := ⟨_, rfl⟩
  have m1 : p ≤ n₂ * y := by rw [← div_le_iff₀ y0, hn]; exact le_max_left _ _
  have m2 : k * e ≤ n₂ := by rw [hn]; exact le_max_right _ _
  have n0 : 0 < n₂ := (mul_pos_iff_of_pos_right y0).1 (by linarith)
  have c22 : n₂ * v < 1 + (k * y) ^ 2 := by
    rw [hn]; rcases max_choice (p / y) (k * e) with w | w <;> rw [w]
    · rw [div_mul_eq_mul_div, div_lt_iff₀ y0]; linarith
    · exact a2
  have gl' := mul_le_mul_of_nonneg_right gl q0.le
  rw [hg] at gl'
  have eN : ⟪(!₂[0, -y, 1] : E), !₂[0, -y, 1]⟫_ℝ = G := by rw [ip3, hG]; ring
  have e11 : ⟪(!₂[0, 1, y] : E), !₂[0, 1, y]⟫_ℝ = G := by rw [ip3, hG]; ring
  have e22 : ⟪(!₂[-(k * G), p, p * y] : E), !₂[-(k * G), p, p * y]⟫_ℝ = G * (1 + (k * y) ^ 2) := by rw [ip3, hG]; linear_combination (1 + y ^ 2) * pk
  have e12 : ⟪(!₂[0, 1, y] : E), !₂[-(k * G), p, p * y]⟫_ℝ = p * G := by rw [ip3, hG]; ring
  have GG := mul_pos G0 G0
  have iy : 1 / y * y = 1 := by field_simp
  have iy0 : 0 < 1 / y := by positivity
  have c11 : 1 / y * l < 1 := by rw [one_div_mul_eq_div, div_lt_one y0]; exact ly
  have c12 : 1 / y * v * p < 1 + (k * y) ^ 2 := by rw [show 1 / y * v * p = p * v / y by ring, div_lt_iff₀ y0]; linarith
  have c21 : n₂ * l * p < 1 + (k * y) ^ 2 := by
    have i1 : l * p ≤ v := by have := mul_le_mul_of_nonneg_right ly.le p0.le; linarith
    have := mul_le_mul_of_nonneg_left i1 n0.le; linarith
  refine drop_bounds k₁ (m := 1) (n := 4) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[0, -y, 1]) (w₁ := !₂[0, 1, y]) (w₂ := !₂[-(k * G), p, p * y])
    (fun h => by have := congrArg (fun v : E => v 2) h; simp at this) (fun h => by have := congrArg (fun v : E => v 1) h; simp at this) (fun h => by have := congrArg (fun v : E => v 1) h; simp [p0.ne'] at this)
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [co.yB, ip3]; ring) (by rw [h4, ip3]; ring) (by rw [co.yB, ip3]; ring) (by rw [h4, ip3, hG]; ring) (by rw [e12]; positivity) l (1 / y) v n₂ l0 v0.le ?_
    (by rw [eN, e11]; have := mul_lt_mul_of_pos_right c11 G0; linarith) (by rw [eN, e22]; have := mul_lt_mul_of_pos_right c22 G0; linarith)
    (by rw [eN, e11, e22, e12]; have := mul_lt_mul_of_pos_right c12 GG; linarith) (by rw [eN, e11, e22, e12]; have := mul_lt_mul_of_pos_right c21 GG; linarith)
  have sc : ∀ c u v : ℝ, 0 < c → u ≤ v → c * u ≤ c * v := fun c u v h h' => mul_le_mul_of_nonneg_left h' h.le
  have k2 := pow_pos k0 2
  have y2 := pow_pos y0 2
  rintro q (⟨q, q1, q4, rfl⟩ | ⟨j', hj, rfl⟩)
  · fin_cases q
    · change Bd _ _ _ _ _ _ _ (Y (z 0)); rw [co.yA]; unfold Bd
      have x1 : ⟪(!₂[b, s, -1] : E), !₂[0, -y, 1]⟫_ℝ = -(1 + s * y) := by rw [ip3]; ring
      have x2 : ⟪(!₂[b, s, -1] : E), !₂[0, 1, y]⟫_ℝ = -(y - s) := by rw [ip3]; ring
      have x3 : ⟪(!₂[b, s, -1] : E), !₂[-(k * G), p, p * y]⟫_ℝ = -(v * (1 + s * y)) := by rw [hv, ip3, hG]; linear_combination (-(1 + y ^ 2)) * bk - s * (1 + y ^ 2) * rs
      rw [x1, x2, x3]
      have i1 : -(1 / y) * (1 + s * y) ≤ y - s := by have : 1 / y * (1 + s * y) = 1 / y + s * (1 / y * y) := by ring
                                                     rw [neg_mul, this, iy]; linarith
      have a1 := sc _ _ _ q0 i1; have a2 := sc _ _ _ q0 gl'
      have a3 : 0 < (v + n₂) * (1 + s * y) ^ 2 := by positivity
      refine ⟨neg_ne_zero.2 q0.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (q1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (Y (z 2)); rw [co.yC]; unfold Bd
      have x1 : ⟪(!₂[p, k, 0] : E), !₂[0, -y, 1]⟫_ℝ = -(k * y) := by rw [ip3]; ring
      have x2 : ⟪(!₂[p, k, 0] : E), !₂[0, 1, y]⟫_ℝ = k := by rw [ip3]; ring
      have x3 : ⟪(!₂[p, k, 0] : E), !₂[-(k * G), p, p * y]⟫_ℝ = -(k * (p * y ^ 2)) := by rw [ip3, hG]; ring
      rw [x1, x2, x3]
      have ky := mul_pos k2 y2
      have a1 : -(1 / y) * (-(k * y)) ^ 2 = k * -(k * y) := by field_simp
      have a2 := sc _ _ _ ky vp
      have a3 : 0 ≤ l * (-(k * y)) ^ 2 := by positivity
      have a4 : 0 < n₂ * (k ^ 2 * y ^ 2) := by positivity
      have a5 : 0 < k ^ 2 * y := by positivity
      have a6 : 0 < k ^ 2 * y ^ 2 * (p * y) := by positivity
      refine ⟨neg_ne_zero.2 (mul_pos k0 y0).ne', a1.le, ?_, ?_, ?_⟩ <;> linarith
    · change Bd _ _ _ _ _ _ _ (Y (z 3)); rw [h3]; unfold Bd
      have x1 : ⟪(!₂[e, -y, 1] : E), !₂[0, -y, 1]⟫_ℝ = G := by rw [ip3, hG]; ring
      have x2 : ⟪(!₂[e, -y, 1] : E), !₂[0, 1, y]⟫_ℝ = 0 := by rw [ip3]; ring
      have x3 : ⟪(!₂[e, -y, 1] : E), !₂[-(k * G), p, p * y]⟫_ℝ = -(k * e * G) := by rw [ip3]; ring
      rw [x1, x2, x3]
      have a3 := sc _ _ _ GG m2
      have a1 : 0 < 1 / y * G ^ 2 := by positivity
      have a2 : 0 ≤ l * G ^ 2 := by positivity
      refine ⟨G0.ne', by linarith, by linarith, by linarith, ?_⟩
      have a4 := sc _ _ _ GG (by linarith : -(k * e) ≤ v); linarith
    · exact (q4 rfl).elim
  · rw [Set.mem_singleton_iff.1 hj, hB]; unfold Bd
    have x1 : ⟪κ • (!₂[0, -T, 1] : E), !₂[0, -y, 1]⟫_ℝ = κ * (1 + T * y) := by rw [real_inner_smul_left, ip3]; ring
    have x2 : ⟪κ • (!₂[0, -T, 1] : E), !₂[0, 1, y]⟫_ℝ = κ * (y - T) := by rw [real_inner_smul_left, ip3]; ring
    have x3 : ⟪κ • (!₂[0, -T, 1] : E), !₂[-(k * G), p, p * y]⟫_ℝ = κ * (p * (y - T)) := by rw [real_inner_smul_left, ip3]; ring
    rw [x1, x2, x3]
    have κ2 : 0 < κ ^ 2 := by positivity
    have q1 : 0 < 1 + T * y := by positivity
    have W := mul_pos κ2 q1
    have i1 : -(1 / y) * (1 + T * y) ≤ y - T := by have : 1 / y * (1 + T * y) = 1 / y + T * (1 / y * y) := by ring
                                                   rw [neg_mul, this, iy]; linarith
    have i2 : y - T ≤ l * (1 + T * y) := by
      refine le_of_mul_le_mul_right (?_ : _ * (1 + s * y) ≤ _ * (1 + s * y)) q0
      have j1 := mul_le_mul_of_nonneg_right gl' q1.le
      have j2 := mul_pos (by linarith : 0 < T - s) (by positivity : 0 < 1 + y ^ 2); linarith
    have i3 : -n₂ * (1 + T * y) ≤ p * (y - T) := by
      have j1 := mul_le_mul_of_nonneg_left m1 T0.le; have := mul_pos p0 y0; linarith
    have i4 : p * (y - T) ≤ v * (1 + T * y) := by
      have j1 := mul_le_mul_of_nonneg_right vp q1.le; have : 0 < p * y * (T * y) := by positivity
      have := mul_pos p0 T0; linarith
    have a1 := sc _ _ _ W i1; have a2 := sc _ _ _ W i2; have a3 := sc _ _ _ W i3; have a4 := sc _ _ _ W i4
    refine ⟨mul_ne_zero κ0 q1.ne', ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Drop `C, E`** with the axis blocked by `C`; `ke = h - py`, `ε` the sign of `e`. -/
theorem Cch.ce {p k b s r T y h : ℝ} (H : Cch p k b s r T y h) (e : ℝ) (ke : k * e = h - p * y) (ys : y < s) (ε : ℝ) (e2 : ε ^ 2 = 1) (εe : 0 ≤ ε * e) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (B1 : -n₁ ≤ -y) (B2 : -y ≤ l₁) (B3 : -n₂ * k ≤ -ε * (p * (1 + y ^ 2) + k * (e * y))) (B4 : -ε * (p * (1 + y ^ 2) + k * (e * y)) ≤ l₂ * k) (D3 : -n₂ * k ≤ -ε * p) (D4 : -ε * p ≤ l₂ * k)
    (A1 : -n₁ * (s - y) ≤ -(1 + s * y)) (A2 : -(1 + s * y) ≤ l₁ * (s - y)) (A3 : -n₂ * (s - y) ≤ -ε * (b * (1 + y ^ 2) + e * (1 + s * y))) (A4 : -ε * (b * (1 + y ^ 2) + e * (1 + s * y)) ≤ l₂ * (s - y))
    (f1 : -n₁ * (T - y) ≤ -(1 + T * y)) (f2 : -(1 + T * y) ≤ l₁ * (T - y)) (f3 : -n₂ * (T - y) ≤ -ε * (e * (1 + T * y))) (f4 : -ε * (e * (1 + T * y)) ≤ l₂ * (T - y))
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + y ^ 2 + e ^ 2) (c12 : n₁ * l₂ * (ε * e) < 1 + y ^ 2 + e ^ 2) (c21 : n₂ * l₁ * (ε * e) < 1 + y ^ 2 + e ^ 2) : False := by
  obtain ⟨V, Y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := H
  have p0 := n.p0; have k0 := n.k0; have sT := n.rt
  have he : e = (h - p * y) / k := by field_simp; linarith
  rw [← he] at h3
  have ε0 : ε ≠ 0 := by rintro rfl; norm_num at e2
  obtain ⟨κ, κ0, hB⟩ := co.fB
  obtain ⟨G, hG⟩ : ∃ G, G = 1 + y ^ 2 := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  have sy : 0 < s - y := by linarith
  have Ty : 0 < T - y := by linarith
  rw [← hG] at B3 B4 A3 A4 c22 c12 c21
  have GG := mul_pos G0 G0
  have eN : ⟪(!₂[0, 1, y] : E), !₂[0, 1, y]⟫_ℝ = G := by rw [ip3, hG]; ring
  have e11 : ⟪(!₂[0, -y, 1] : E), !₂[0, -y, 1]⟫_ℝ = G := by rw [ip3, hG]; ring
  have e22 : ⟪(!₂[ε * -G, ε * -(e * y), ε * e] : E), !₂[ε * -G, ε * -(e * y), ε * e]⟫_ℝ = G * (G + e ^ 2) := by rw [ip3, hG]; linear_combination ((1 + y ^ 2) ^ 2 + e ^ 2 * (1 + y ^ 2)) * e2
  have e12 : ⟪(!₂[0, -y, 1] : E), !₂[ε * -G, ε * -(e * y), ε * e]⟫_ℝ = G * (ε * e) := by rw [ip3, hG]; ring
  refine drop_bounds k₁ (m := 1) (n := 3) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[0, 1, y]) (w₁ := !₂[0, -y, 1]) (w₂ := !₂[ε * -G, ε * -(e * y), ε * e])
    (fun h => by have := congrArg (fun v : E => v 1) h; simp at this) (fun h => by have := congrArg (fun v : E => v 2) h; simp at this) (fun h => by have := congrArg (fun v : E => v 0) h; simp [ε0, G0.ne'] at this)
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [co.yB, ip3]; ring) (by rw [h3, ip3]; ring) (by rw [co.yB, ip3]; ring) (by rw [h3, ip3, hG]; ring) (by rw [e12]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [eN, e11]; have := mul_lt_mul_of_pos_right c11 G0; linarith) (by rw [eN, e22]; have := mul_lt_mul_of_pos_right c22 G0; linarith)
    (by rw [eN, e11, e22, e12]; have := mul_lt_mul_of_pos_right c12 GG; linarith) (by rw [eN, e11, e22, e12]; have := mul_lt_mul_of_pos_right c21 GG; linarith)
  have sc : ∀ c u v : ℝ, 0 < c → u ≤ v → c * u ≤ c * v := fun c u v h h' => mul_le_mul_of_nonneg_left h' h.le
  have k2 := pow_pos k0 2
  rintro q (⟨q, q1, q3, rfl⟩ | ⟨j', hj, rfl⟩)
  · fin_cases q
    · change Bd _ _ _ _ _ _ _ (Y (z 0)); rw [co.yA]; unfold Bd
      have x1 : ⟪(!₂[b, s, -1] : E), !₂[0, 1, y]⟫_ℝ = s - y := by rw [ip3]; ring
      have x2 : ⟪(!₂[b, s, -1] : E), !₂[0, -y, 1]⟫_ℝ = -(1 + s * y) := by rw [ip3]; ring
      have x3 : ⟪(!₂[b, s, -1] : E), !₂[ε * -G, ε * -(e * y), ε * e]⟫_ℝ = -ε * (b * G + e * (1 + s * y)) := by rw [ip3]; ring
      rw [x1, x2, x3]
      have a1 := sc _ _ _ sy A1; have a2 := sc _ _ _ sy A2; have a3 := sc _ _ _ sy A3; have a4 := sc _ _ _ sy A4
      refine ⟨sy.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (q1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (Y (z 2)); rw [co.yC]; unfold Bd
      have x1 : ⟪(!₂[p, k, 0] : E), !₂[0, 1, y]⟫_ℝ = k := by rw [ip3]; ring
      have x2 : ⟪(!₂[p, k, 0] : E), !₂[0, -y, 1]⟫_ℝ = k * -y := by rw [ip3]; ring
      have x3 : ⟪(!₂[p, k, 0] : E), !₂[ε * -G, ε * -(e * y), ε * e]⟫_ℝ = -ε * (p * G + k * (e * y)) := by rw [ip3]; ring
      rw [x1, x2, x3]
      have a1 := sc _ _ _ k2 B1; have a2 := sc _ _ _ k2 B2; have a3 := sc _ _ _ k0 B3; have a4 := sc _ _ _ k0 B4
      refine ⟨k0.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (q3 rfl).elim
    · change Bd _ _ _ _ _ _ _ (Y (z 4)); rw [h4]; unfold Bd
      have x1 : ⟪(!₂[p, k, k * y] : E), !₂[0, 1, y]⟫_ℝ = k * G := by rw [ip3, hG]; ring
      have x2 : ⟪(!₂[p, k, k * y] : E), !₂[0, -y, 1]⟫_ℝ = 0 := by rw [ip3]; ring
      have x3 : ⟪(!₂[p, k, k * y] : E), !₂[ε * -G, ε * -(e * y), ε * e]⟫_ℝ = -ε * p * G := by rw [ip3]; ring
      rw [x1, x2, x3]
      have W := mul_pos k0 GG
      have a3 := sc _ _ _ W D3; have a4 := sc _ _ _ W D4
      have a1 : 0 ≤ n₁ * (k * G) ^ 2 := by positivity
      have a2 : 0 ≤ l₁ * (k * G) ^ 2 := by positivity
      refine ⟨(mul_pos k0 G0).ne', ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [Set.mem_singleton_iff.1 hj, hB]; unfold Bd
    have x1 : ⟪κ • (!₂[0, -T, 1] : E), !₂[0, 1, y]⟫_ℝ = -(κ * (T - y)) := by rw [real_inner_smul_left, ip3]; ring
    have x2 : ⟪κ • (!₂[0, -T, 1] : E), !₂[0, -y, 1]⟫_ℝ = -(κ * -(1 + T * y)) := by rw [real_inner_smul_left, ip3]; ring
    have x3 : ⟪κ • (!₂[0, -T, 1] : E), !₂[ε * -G, ε * -(e * y), ε * e]⟫_ℝ = -(κ * (-ε * (e * (1 + T * y)))) := by rw [real_inner_smul_left, ip3]; ring
    rw [x1, x2, x3]
    have κ2 : 0 < κ ^ 2 := by positivity
    have W := mul_pos κ2 Ty
    have a1 := sc _ _ _ W f1; have a2 := sc _ _ _ W f2; have a3 := sc _ _ _ W f3; have a4 := sc _ _ _ W f4
    refine ⟨neg_ne_zero.2 (mul_ne_zero κ0 Ty.ne'), ?_, ?_, ?_, ?_⟩ <;> linarith

end ChainOfThree
