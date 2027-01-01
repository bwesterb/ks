import PairTypes.Middle

/-! # Type 5 is impossible (064x): `R(A,B,C)`, `R(B,C,D)`, `R(C,B,E)` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes

namespace PairTypes

/-- The exchange of `B` and `C` in coordinates: reflection to the basis of `C`. -/
theorem exchange {V : Type} {y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k₁ : Five y F t₀ single z ax) {p k a r s t : ℝ} (n : Num p k a r s t) (co : Co y z ax p k a r t) :
    ∃ (y' : V → E) (z' : Fin 5 → V) (ax' : Fin 3 → V), Five y' F t₀ single z' ax' ∧ Co y' z' ax' p k (a * p + r * k) s (1 / (p * t)) ∧ (∀ u v w, R y' u v w ↔ R y u v w) ∧ (∀ i, z' i = z (![0, 2, 1, 4, 3] i)) ∧
      ∀ v, y' v = !₂[p * y v 0 + k * y v 1, k * y v 0 - p * y v 1, y v 2] := by
  have p0 := n.p0; have k0 := n.k0; have a0 := n.a0; have r0 := n.r0; have s0 := n.s0; have t0 := n.t0
  have pk := n.pk; have rs := n.rs; have ak := n.ak
  let y' : V → E := fun v => !₂[p * y v 0 + k * y v 1, k * y v 0 - p * y v 1, y v 2]
  have same : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by
    rw [inner_eq, inner_eq]; simp [y']; linear_combination (y v 0 * y w 0 + y v 1 * y w 1) * pk⟩
  have k' := (k₁.same same).perm (pat' := single) (σ := ![0, 2, 1, 4, 3]) (τ := ![0, 2, 1]) (by decide) (by decide) (by decide) (by decide)
  have ev : ∀ v a b c, y v = !₂[a, b, c] → y' v = !₂[p * a + k * b, k * a - p * b, c] := fun v a b c h => by change !₂[_, _, _] = _; rw [h]; simp
  obtain ⟨κ, f, κ0, f0, fk, af, hA⟩ := co.fA
  obtain ⟨κ₁, κ10, hB⟩ := co.fB
  obtain ⟨κ₂, κ20, hC⟩ := co.fC
  refine ⟨y', _, _, k', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun u v w => same.R, fun i => rfl, fun v => rfl⟩
  · change y' (z 0) = _; rw [ev _ _ _ _ co.yA]; exact v3 (by ring) (by linear_combination ak + r * rs) rfl
  · change y' (z 2) = _; rw [ev _ _ _ _ co.yC]; exact v3 (by linear_combination pk) (by ring) rfl
  · change y' (z 1) = _; rw [ev _ _ _ _ co.yB]; exact v3 (by ring) (by ring) rfl
  · refine ⟨κ * (p * t ^ 2), (p * f + k) / (p * t ^ 2), by positivity, by positivity, ?_, ?_, ?_⟩
    · field_simp; linear_combination p * fk + pk
    · field_simp
      refine mul_left_cancel₀ r0.ne' ?_
      have e1 := n.eq1
      linear_combination (r * p ^ 2) * af + (r * p) * ak + r ^ 2 * p * fk + (r ^ 2 + 0) * pk + (-1 : ℝ) * e1 + (r * t) * pk + (p * (1 + r ^ 2) + p * t ^ 2) * rs
    · change y' (ax 0) = _
      rw [ev _ _ _ _ (hA.trans (smv _ _ _ _)), smv]; exact v3 (by field_simp) (by linear_combination κ * fk) (by field_simp)
  · refine ⟨-κ₂ * (p * t), mul_ne_zero (neg_ne_zero.2 κ20) (by positivity), ?_⟩
    change y' (ax 2) = _
    rw [ev _ _ _ _ (hC.trans (smv _ _ _ _)), smv]; exact v3 (by ring) (by field_simp; linear_combination pk) (by ring)
  · refine ⟨-κ₁ * t, mul_ne_zero (neg_ne_zero.2 κ10) t0.ne', ?_⟩
    change y' (ax 1) = _
    rw [ev _ _ _ _ (hB.trans (smv _ _ _ _)), smv]; exact v3 (by ring) (by ring) (by field_simp)

/-- The coordinates of type 5. -/
def Fifth (p k a r s t x y : ℝ) : Prop := ∃ (V : Type) (Y : V → E) (F : Finset (Finset V)) (t₀ : Finset V) (z : Fin 5 → V) (ax : Fin 3 → V), Five Y F t₀ single z ax ∧ Num p k a r s t ∧ Co Y z ax p k a r t ∧
  Y (z 3) = !₂[1, 0, k * y] ∧ Y (z 4) = !₂[p, k, k * x]

theorem Fifth.swap {p k a r s t x y : ℝ} (h : Fifth p k a r s t x y) : Fifth p k (a * p + r * k) s r (1 / (p * t)) y x := by
  obtain ⟨V, Y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := h
  obtain ⟨y', z', ax', k', co', -, hz, hy⟩ := exchange k₁ n co
  have ev : ∀ v a b c, Y v = !₂[a, b, c] → y' v = !₂[p * a + k * b, k * a - p * b, c] := fun v a b c h => by rw [hy, h]; simp
  refine ⟨V, y', F, t₀, z', ax', k', n.swap, co', ?_, ?_⟩
  · rw [hz]; change y' (z 4) = _; rw [ev _ _ _ _ h4]; exact v3 (by linear_combination n.pk) (by ring) rfl
  · rw [hz]; change y' (z 3) = _; rw [ev _ _ _ _ h3]; exact v3 (by ring) (by ring) rfl

/-- **First test of section 2**: drop `B`, `D`. -/
theorem Fifth.bd {p k a r s t x y : ℝ} (h : Fifth p k a r s t x y) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (A1 : 1 ≤ n₁ * r) (A2 : 1 + a * (k * y) ≤ n₂ * r) (A3 : -(1 + a * (k * y)) ≤ l₂ * r) (C2 : p * y ≤ n₂) (C3 : -(p * y) ≤ l₂)
    (E1 : -n₁ ≤ x) (E2 : x ≤ l₁) (E3 : -n₂ ≤ x - p * y) (E4 : x - p * y ≤ l₂) (f1 : 1 ≤ n₁ * t) (f2 : 1 ≤ n₂ * t)
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < 1 + (k * y) ^ 2) (c12 : n₁ * l₂ < 1 + (k * y) ^ 2) (c21 : n₂ * l₁ < 1 + (k * y) ^ 2) : False := by
  obtain ⟨V, Y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := h
  have k0 := n.k0; have r0 := n.r0; have t0 := n.t0
  obtain ⟨κ, κ0, hB⟩ := co.fB
  have J0 : 0 < 1 + (k * y) ^ 2 := by positivity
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
    · change Bd _ _ _ _ _ _ _ (Y (z 4)); rw [h4]; unfold Bd; rw [ip3, ip3, ip3]
      have a1 := sc _ _ _ k2 E1; have a2 := sc _ _ _ k2 E2; have a3 := sc _ _ _ k2 E3; have a4 := sc _ _ _ k2 E4
      refine ⟨by simpa using k0.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [Set.mem_singleton_iff.1 hj, hB]; unfold Bd; simp only [real_inner_smul_left, ip3]
    have κ2 : 0 < κ ^ 2 := by positivity
    have W := mul_pos κ2 t0
    have a1 := sc _ _ _ W f1; have a2 := sc _ _ _ W f2; have a3 := mul_nonneg hl₁ (mul_pos κ2 t2).le; have a4 := mul_nonneg hl₂ (mul_pos κ2 t2).le
    refine ⟨mul_ne_zero κ0 (by simpa using t0.ne'), ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Second test of section 2**: drop `B`, `C`, for negative `x`, `y`. -/
theorem Fifth.bc {p k a r s t x y : ℝ} (h : Fifth p k a r s t x y) (x0 : x < 0) (y0 : y < 0) (n₁ l₂ : ℝ) (A1 : t ≤ n₁) (A2 : s ≤ l₂) (D1 : 1 ≤ l₂ * -y) (E1 : 1 ≤ n₁ * -x)
    (c22 : p * t * l₂ < 1) (c12 : n₁ * l₂ * p < 1) : False := by
  obtain ⟨V, Y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := h
  have k0 := n.k0; have r0 := n.r0; have t0 := n.t0; have p0 := n.p0; have s0 := n.s0; have pk := n.pk; have rt := n.rt
  have es : k * a - p * r = s := by linear_combination n.ak + r * n.rs
  obtain ⟨κ, κ0, hB⟩ := co.fB
  refine drop_bounds k₁ (m := 1) (n := 2) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[0, 0, 1]) (w₁ := !₂[0, 1, 0]) (w₂ := !₂[-k, p, 0])
    (fun h => by have := congrArg (fun v : E => v 2) h; simp at this) (fun h => by have := congrArg (fun v : E => v 1) h; simp at this) (fun h => by have := congrArg (fun v : E => v 1) h; simp at this; exact p0.ne' this)
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [co.yB, ip3]; ring) (by rw [co.yC, ip3]; ring) (by rw [co.yB, ip3]; ring) (by rw [co.yC, ip3]; ring) (by rw [ip3]; linarith) 0 n₁ l₂ (p * t) le_rfl (by linarith) ?_
    (by rw [ip3, ip3]; norm_num) (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith) (by rw [ip3, ip3, ip3, ip3]; linarith)
  have sc : ∀ c u v : ℝ, 0 < c → u ≤ v → c * u ≤ c * v := fun c u v h h' => mul_le_mul_of_nonneg_left h' h.le
  have pt := mul_pos p0 t0
  have k2 := pow_pos k0 2
  rintro q (⟨q, q0, q1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases q
    · change Bd _ _ _ _ _ _ _ (Y (z 0)); rw [co.yA]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (q0 rfl).elim
    · exact (q1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (Y (z 3)); rw [h3]; unfold Bd; rw [ip3, ip3, ip3]
      have hy : 0 < -y := by linarith
      have a1 := sc _ _ _ (mul_pos k2 hy) D1
      have a2 : 0 < (p * t) * (k ^ 2 * (-y) ^ 2) := by positivity
      have a3 : 0 < n₁ * (k ^ 2 * (-y) ^ 2) := mul_pos (by linarith) (by positivity)
      have a4 := mul_pos k2 hy
      refine ⟨by have := mul_pos k0 hy; intro e; linarith, ?_, ?_, ?_, ?_⟩ <;> linarith
    · change Bd _ _ _ _ _ _ _ (Y (z 4)); rw [h4]; unfold Bd; rw [ip3, ip3, ip3]
      have hx : 0 < -x := by linarith
      have a1 := sc _ _ _ (mul_pos k2 hx) E1
      have a2 : 0 < (p * t) * (k ^ 2 * (-x) ^ 2) := by positivity
      have a3 : 0 < l₂ * (k ^ 2 * (-x) ^ 2) := mul_pos (by linarith) (by positivity)
      have a4 := mul_pos k2 hx
      refine ⟨by have := mul_pos k0 hx; intro e; linarith, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [Set.mem_singleton_iff.1 hj, hB]; unfold Bd; simp only [real_inner_smul_left, ip3]
    have κ2 : 0 < κ ^ 2 := by positivity
    have a1 := sc _ _ _ κ2 A1; have a2 := mul_pos κ2 pt; have a3 := mul_pos κ2 t0; have a4 := mul_pos κ2 (by linarith : 0 < l₂)
    refine ⟨mul_ne_zero κ0 (by norm_num), ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Section 4**: `x ≥ r`, `y > s`; closed right-angle sectors. -/
theorem Fifth.sect {p k a r s t x y : ℝ} (h : Fifth p k a r s t x y) (hx : r ≤ x) (hy : s < y) : False := by
  obtain ⟨V, Y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := h
  have k0 := n.k0; have r0 := n.r0; have t0 := n.t0; have p0 := n.p0; have s0 := n.s0; have pk := n.pk; have rs := n.rs; have a0 := n.a0
  have rt := n.rt
  have es : k * a - p * r = s := by linear_combination n.ak + r * n.rs
  obtain ⟨κ, f, κ0, f0, fk, af, hA⟩ := co.fA
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have pst := n.pst
  let c' : Fin 3 → V := ![z 0, z 1, z 2]
  let P : Set V := {z 3, z 4, ax 0}
  let e : Fin 3 → E := ![!₂[0, 1, r], !₂[0, 1, r], !₂[-(s * k), s * p, 1]]
  let g : Fin 3 → E := ![!₂[k, -p, s], !₂[0, -r, 1], !₂[k, -p, s]]
  have ne0 : ∀ a b c : ℝ, (b ≠ 0 ∨ c ≠ 0) → (!₂[a, b, c] : E) ≠ 0 := fun a b c h e => by
    have e1 := congrArg (fun v : E => v 1) e; have e2 := congrArg (fun v : E => v 2) e; simp at e1 e2
    rcases h with h | h; exacts [h e1, h e2]
  have offt := k₁.off single_two
  refine k₁.refute single_two (sectors k₁.sys.rays (c := c') (P := P) (e := e) (f := g) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (fun q => ?_) (Or.inl ⟨0, Or.inr (Or.inr rfl)⟩)
  · intro i j
    by_cases ij : i = j
    · subst ij; exact (self_pos k₁.sys.rays _).ne'
    · have m1 := k₁.non
      fin_cases i <;> fin_cases j
      exacts [(ij rfl).elim, m1 0 1 (by decide), m1 0 2 (by decide), m1 1 0 (by decide), (ij rfl).elim, m1 1 2 (by decide), m1 2 0 (by decide), m1 2 1 (by decide), (ij rfl).elim]
  · have w1 := k₁.non 3 4 (by decide)
    have b2 : ∀ p : Fin 5, single p ≠ some 0 → ⟪Y (z p), Y (ax 0)⟫_ℝ ≠ 0 := fun p h e => h ((k₁.block p 0).1 e)
    have w2 := b2 3 (by decide); have w3 := b2 4 (by decide)
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) n
    exacts [(n rfl).elim, w1, w2, fun e => w1 (isy e), (n rfl).elim, w3, fun e => w2 (isy e), fun e => w3 (isy e), (n rfl).elim]
  · have g : ∀ p : Fin 5, p ≠ 3 → p ≠ 4 → z p ∉ P := by
      rintro p p2 p3 (h | h | h)
      exacts [k₁.inj _ _ p2 h, k₁.inj _ _ p3 h, offt p (by rw [h]; exact k₁.mem 0)]
    intro i; fin_cases i; exacts [g 0 (by decide) (by decide), g 1 (by decide) (by decide), g 2 (by decide) (by decide)]
  · intro i; fin_cases i; exacts [ne0 _ _ _ (Or.inl one_ne_zero), ne0 _ _ _ (Or.inl one_ne_zero), ne0 _ _ _ (Or.inr one_ne_zero)]
  · intro i; fin_cases i; exacts [ne0 _ _ _ (Or.inr s0.ne'), ne0 _ _ _ (Or.inr one_ne_zero), ne0 _ _ _ (Or.inr s0.ne')]
  · intro i; fin_cases i
    · change ⟪Y (z 0), !₂[(0:ℝ), 1, r]⟫_ℝ = 0; rw [co.yA, ip3]; ring
    · change ⟪Y (z 1), !₂[(0:ℝ), 1, r]⟫_ℝ = 0; rw [co.yB, ip3]; ring
    · change ⟪Y (z 2), !₂[-(s * k), s * p, 1]⟫_ℝ = 0; rw [co.yC, ip3]; ring
  · intro i; fin_cases i
    · change ⟪Y (z 0), !₂[k, -p, s]⟫_ℝ = 0; rw [co.yA, ip3]; linarith
    · change ⟪Y (z 1), !₂[0, -r, 1]⟫_ℝ = 0; rw [co.yB, ip3]; ring
    · change ⟪Y (z 2), !₂[k, -p, s]⟫_ℝ = 0; rw [co.yC, ip3]; ring
  · intro i; fin_cases i
    · change ⟪(!₂[(0:ℝ), 1, r] : E), !₂[k, -p, s]⟫_ℝ = 0; rw [ip3]; linarith
    · change ⟪(!₂[(0:ℝ), 1, r] : E), !₂[0, -r, 1]⟫_ℝ = 0; rw [ip3]; ring
    · change ⟪(!₂[-(s * k), s * p, 1] : E), !₂[k, -p, s]⟫_ℝ = 0; rw [ip3]; linear_combination (-s) * pk
  · have sg : ∀ (e' f' : E) (u v : ℝ), 0 < u → 0 ≤ v → ⟪e', !₂[f, 1, t]⟫_ℝ = u → ⟪f', !₂[f, 1, t]⟫_ℝ = v → (0 < ⟪e', Y (ax 0)⟫_ℝ ∧ 0 ≤ ⟪f', Y (ax 0)⟫_ℝ) ∨ (⟪e', Y (ax 0)⟫_ℝ < 0 ∧ ⟪f', Y (ax 0)⟫_ℝ ≤ 0) := fun e' f' u v hu hv h h' => by
      rw [hA, real_inner_smul_right, real_inner_smul_right, h, h']
      rcases lt_or_gt_of_ne κ0 with g | g
      · exact Or.inr ⟨mul_neg_of_neg_of_pos g hu, mul_nonpos_of_nonpos_of_nonneg g.le hv⟩
      · exact Or.inl ⟨mul_pos g hu, mul_nonneg g.le hv⟩
    have a1 := mul_pos k0 y0; have a2 := mul_pos k0 x0; have a3 := mul_pos r0 a1; have a4 := mul_pos r0 a2; have a5 := mul_pos s0 a1; have a6 := mul_pos s0 a2
    have a7 := mul_nonneg k0.le (sub_nonneg.2 hx); have a8 := mul_pos k0 (sub_pos.2 hy); have a9 := mul_pos r0 t0; have a10 := mul_pos s0 t0
    have a11 : 0 < p * t ^ 2 := by positivity
    intro i; fin_cases i
    · change ∀ q ∈ P, (0 < ⟪(!₂[0, 1, r] : E), Y q⟫_ℝ ∧ 0 ≤ ⟪(!₂[k, -p, s] : E), Y q⟫_ℝ) ∨ (⟪(!₂[0, 1, r] : E), Y q⟫_ℝ < 0 ∧ ⟪(!₂[k, -p, s] : E), Y q⟫_ℝ ≤ 0)
      rintro q (rfl | rfl | rfl)
      · left; rw [h3, ip3, ip3]; constructor <;> linarith
      · left; rw [h4, ip3, ip3]; constructor <;> linarith
      · exact sg _ _ (1 + r * t) (p * t ^ 2 + s * t) (by positivity) (by positivity) (by rw [ip3]; ring) (by rw [ip3]; linear_combination fk)
    · change ∀ q ∈ P, (0 < ⟪(!₂[0, 1, r] : E), Y q⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, -r, 1] : E), Y q⟫_ℝ) ∨ (⟪(!₂[0, 1, r] : E), Y q⟫_ℝ < 0 ∧ ⟪(!₂[0, -r, 1] : E), Y q⟫_ℝ ≤ 0)
      rintro q (rfl | rfl | rfl)
      · left; rw [h3, ip3, ip3]; constructor <;> linarith
      · left; rw [h4, ip3, ip3]; constructor <;> linarith
      · exact sg _ _ (1 + r * t) (t - r) (by positivity) (by linarith) (by rw [ip3]; ring) (by rw [ip3]; ring)
    · change ∀ q ∈ P, (0 < ⟪(!₂[-(s * k), s * p, 1] : E), Y q⟫_ℝ ∧ 0 ≤ ⟪(!₂[k, -p, s] : E), Y q⟫_ℝ) ∨ (⟪(!₂[-(s * k), s * p, 1] : E), Y q⟫_ℝ < 0 ∧ ⟪(!₂[k, -p, s] : E), Y q⟫_ℝ ≤ 0)
      rintro q (rfl | rfl | rfl)
      · left; rw [h3, ip3, ip3]; constructor <;> linarith
      · left; rw [h4, ip3, ip3]; constructor <;> linarith
      · exact sg _ _ (t * (1 - p * s * t)) (p * t ^ 2 + s * t) (mul_pos t0 (by linarith)) (by positivity) (by rw [ip3]; linear_combination (-s) * fk) (by rw [ip3]; linear_combination fk)
  · have sy : ∀ i j, (0 < ⟪e i, e j⟫_ℝ ∧ 0 ≤ ⟪e i, g j⟫_ℝ ∧ 0 ≤ ⟪g i, e j⟫_ℝ ∧ 0 ≤ ⟪g i, g j⟫_ℝ) → (0 < ⟪e j, e i⟫_ℝ ∧ 0 ≤ ⟪e j, g i⟫_ℝ ∧ 0 ≤ ⟪g j, e i⟫_ℝ ∧ 0 ≤ ⟪g j, g i⟫_ℝ) := fun i j ⟨h1, h2, h3, h4⟩ =>
      ⟨by rw [real_inner_comm]; exact h1, by rw [real_inner_comm]; exact h3, by rw [real_inner_comm]; exact h2, by rw [real_inner_comm]; exact h4⟩
    have b1 := mul_pos p0 r0; have b2 := mul_pos s0 p0; have b3 := sq_nonneg r; have b4 := sq_nonneg s; have b5 := sq_nonneg k; have b6 := sq_nonneg p
    have b7 : r * (s * p) = p ^ 2 := by rw [← rs]; ring
    have b8 : s * (p ^ 2 + k ^ 2) = s := by rw [pk, mul_one]
    have c01 : 0 < ⟪e 0, e 1⟫_ℝ ∧ 0 ≤ ⟪e 0, g 1⟫_ℝ ∧ 0 ≤ ⟪g 0, e 1⟫_ℝ ∧ 0 ≤ ⟪g 0, g 1⟫_ℝ := by
      change 0 < ⟪(!₂[0, 1, r] : E), !₂[0, 1, r]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, 1, r] : E), !₂[0, -r, 1]⟫_ℝ ∧ 0 ≤ ⟪(!₂[k, -p, s] : E), !₂[0, 1, r]⟫_ℝ ∧ 0 ≤ ⟪(!₂[k, -p, s] : E), !₂[0, -r, 1]⟫_ℝ
      rw [ip3, ip3, ip3, ip3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have c02 : 0 < ⟪e 0, e 2⟫_ℝ ∧ 0 ≤ ⟪e 0, g 2⟫_ℝ ∧ 0 ≤ ⟪g 0, e 2⟫_ℝ ∧ 0 ≤ ⟪g 0, g 2⟫_ℝ := by
      change 0 < ⟪(!₂[0, 1, r] : E), !₂[-(s * k), s * p, 1]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, 1, r] : E), !₂[k, -p, s]⟫_ℝ ∧ 0 ≤ ⟪(!₂[k, -p, s] : E), !₂[-(s * k), s * p, 1]⟫_ℝ ∧ 0 ≤ ⟪(!₂[k, -p, s] : E), !₂[k, -p, s]⟫_ℝ
      rw [ip3, ip3, ip3, ip3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have c12 : 0 < ⟪e 1, e 2⟫_ℝ ∧ 0 ≤ ⟪e 1, g 2⟫_ℝ ∧ 0 ≤ ⟪g 1, e 2⟫_ℝ ∧ 0 ≤ ⟪g 1, g 2⟫_ℝ := by
      change 0 < ⟪(!₂[0, 1, r] : E), !₂[-(s * k), s * p, 1]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, 1, r] : E), !₂[k, -p, s]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, -r, 1] : E), !₂[-(s * k), s * p, 1]⟫_ℝ ∧ 0 ≤ ⟪(!₂[0, -r, 1] : E), !₂[k, -p, s]⟫_ℝ
      rw [ip3, ip3, ip3, ip3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    intro i j ij; left
    fin_cases i <;> fin_cases j
    exacts [(ij rfl).elim, c01, c02, sy _ _ c01, (ij rfl).elim, c12, sy _ _ c02, sy _ _ c12, (ij rfl).elim]
  · by_cases h2 : q = 3
    · exact Or.inl (Or.inl (by rw [h2]))
    by_cases h3 : q = 4
    · exact Or.inl (Or.inr (Or.inl (by rw [h3])))
    have : ∀ p : Fin 5, p = 3 ∨ p = 4 ∨ p = 0 ∨ p = 1 ∨ p = 2 := by decide
    rcases this q with h | h | h | h | h
    exacts [(h2 h).elim, (h3 h).elim, Or.inr ⟨0, by rw [h]; rfl⟩, Or.inr ⟨1, by rw [h]; rfl⟩, Or.inr ⟨2, by rw [h]; rfl⟩]

end PairTypes
