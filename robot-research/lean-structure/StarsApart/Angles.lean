import StarsApart.Select

/-! # Angles between rays; the chain forces; the numbers in equation (1) (proofs) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace StarsApart

/-! ### Angles between rays -/

theorem rayAngle_comm (u v : E) : rayAngle u v = rayAngle v u := by unfold rayAngle; rw [real_inner_comm, mul_comm]

theorem rayAngle_nonneg (u v : E) : 0 ≤ rayAngle u v := Real.arccos_nonneg _

theorem rayAngle_le (u v : E) : rayAngle u v ≤ Real.pi / 2 := by rw [rayAngle, Real.arccos_le_pi_div_two]; positivity

/-- It is the smaller one of the two angles between the lines. -/
theorem rayAngle_eq_min (u v : E) : rayAngle u v = min (InnerProductGeometry.angle u v) (Real.pi - InnerProductGeometry.angle u v) := by
  unfold rayAngle InnerProductGeometry.angle
  rw [← Real.arccos_neg]
  have hd : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  rcases le_total 0 ⟪u, v⟫_ℝ with h | h
  · have := div_nonneg h hd
    rw [abs_of_nonneg h, min_eq_left (Real.arccos_le_arccos (by linarith))]
  · have := div_nonpos_of_nonpos_of_nonneg h hd
    rw [abs_of_nonpos h, neg_div, min_eq_right (Real.arccos_le_arccos (by linarith))]

theorem rayAngle_smul (u v : E) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) : rayAngle (r • u) (s • v) = rayAngle u v := by
  unfold rayAngle
  congr 1
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have := abs_pos.2 hr
  have := abs_pos.2 hs
  rw [show |r| * (|s| * |⟪u, v⟫_ℝ|) = (|r| * |s|) * |⟪u, v⟫_ℝ| by ring, show |r| * ‖u‖ * (|s| * ‖v‖) = (|r| * |s|) * (‖u‖ * ‖v‖) by ring]
  exact mul_div_mul_left _ _ (by positivity)

theorem rayAngle_triangle (u v w : E) : rayAngle u w ≤ rayAngle u v + rayAngle v w := by
  have le : ∀ a b : E, rayAngle a b ≤ InnerProductGeometry.angle a b := fun a b => by rw [rayAngle_eq_min]; exact min_le_left _ _
  have pick : ∀ a b : E, ∃ e : ℝ, e ≠ 0 ∧ InnerProductGeometry.angle (e • a) b = rayAngle a b := fun a b => by
    rcases min_choice (InnerProductGeometry.angle a b) (Real.pi - InnerProductGeometry.angle a b) with h | h
    · exact ⟨1, one_ne_zero, by rw [one_smul, rayAngle_eq_min, h]⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_smul, InnerProductGeometry.angle_neg_left, rayAngle_eq_min, h]⟩
  obtain ⟨e, e0, he⟩ := pick u v
  obtain ⟨d, d0, hd⟩ := pick w v
  rw [← rayAngle_smul u w e0 d0, ← he, rayAngle_comm v w, ← hd, InnerProductGeometry.angle_comm (d • w) v]
  exact (le _ _).trans (InnerProductGeometry.angle_le_angle_add_angle _ _ _)

theorem rayAngle_orth {u v : E} (h : ⟪u, v⟫_ℝ = 0) : rayAngle u v = Real.pi / 2 := by
  rw [rayAngle, h, abs_zero, zero_div, Real.arccos_zero]

theorem rayAngle_pos {u v : E} (hu : u ≠ 0) (h : ∀ r : ℝ, v ≠ r • u) : 0 < rayAngle u v := by
  rw [rayAngle, Real.arccos_pos]
  have e : |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖) = |⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)| := by rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖u‖ * ‖v‖)]
  rw [e]
  refine lt_of_le_of_ne (abs_real_inner_div_norm_mul_norm_le_one u v) fun k => ?_
  obtain ⟨-, r, -, e⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff u v).1 k
  exact h r e

theorem cos_rayAngle (u v : E) : Real.cos (rayAngle u v) = |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖) := by
  have h0 : 0 ≤ |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖) := by positivity
  exact Real.cos_arccos (by linarith) (div_le_one_of_le₀ (abs_real_inner_le_norm u v) (by positivity))

theorem cos_half_sq (u v : E) : Real.cos (rayAngle u v / 2) ^ 2 = (1 + |⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖)) / 2 := by
  rw [Real.cos_sq, mul_div_cancel₀ _ (two_ne_zero), cos_rayAngle]; ring

/-- `cos² > (1+p)/2`: strictly within half the angle. -/
theorem lt_half {X Y f B : E} (h : (1 + |⟪X, Y⟫_ℝ| / (‖X‖ * ‖Y‖)) / 2 * (‖f‖ * ‖B‖) ^ 2 < ⟪f, B⟫_ℝ ^ 2) : rayAngle f B < rayAngle X Y / 2 := by
  by_contra k
  have k := Real.cos_le_cos_of_nonneg_of_le_pi (by have := rayAngle_nonneg X Y; linarith) ((rayAngle_le f B).trans (by linarith [Real.pi_pos])) (not_lt.1 k)
  have k0 : 0 ≤ Real.cos (rayAngle f B) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [rayAngle_nonneg f B, Real.pi_pos]) (rayAngle_le f B)
  have k2 := pow_le_pow_left₀ k0 k 2
  rw [cos_half_sq, cos_rayAngle, div_pow, sq_abs] at k2
  have hn : 0 < (‖f‖ * ‖B‖) ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) fun e => ?_
    rw [← e, mul_zero] at h
    have h1 : ‖f‖ * ‖B‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 e.symm
    have := abs_real_inner_le_norm f B
    rw [h1] at this
    have : ⟪f, B⟫_ℝ = 0 := abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    rw [this] at h; norm_num at h
  rw [div_le_iff₀ hn] at k2
  linarith

/-- `bisector X Y` makes half the angle of the rays with `X` (and, by symmetry, with `Y`). -/
theorem bisector_half {X Y : E} (hX : X ≠ 0) (hY : Y ≠ 0) : rayAngle X (bisector X Y) = rayAngle X Y / 2 ∧ rayAngle Y (bisector X Y) = rayAngle X Y / 2 := by
  have hx := norm_pos_iff.2 hX
  have hy := norm_pos_iff.2 hY
  set q := |⟪X, Y⟫_ℝ| / (‖X‖ * ‖Y‖) with hq
  have q0 : 0 ≤ q := by positivity
  have hB := bisector_norm hX hY
  have eq : |⟪X, Y⟫_ℝ| = q * (‖X‖ * ‖Y‖) := by rw [hq]; field_simp
  have main : ∀ Z : E, |⟪Z, bisector X Y⟫_ℝ| = ‖Z‖ * (‖X‖ * ‖Y‖) * (1 + q) → 0 < ‖Z‖ → rayAngle Z (bisector X Y) = rayAngle X Y / 2 := by
    intro Z h hz
    have hb : 0 < ‖bisector X Y‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun e => ?_
      rw [← e] at hB
      have : 0 < 2 * (‖X‖ * ‖Y‖) ^ 2 * (1 + q) := by positivity
      rw [zero_pow two_ne_zero, ← hq] at hB; linarith
    have c0 : 0 ≤ Real.cos (rayAngle X Y / 2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [rayAngle_nonneg X Y, Real.pi_pos])
      (by linarith [rayAngle_le X Y, Real.pi_pos])
    have : |⟪Z, bisector X Y⟫_ℝ| / (‖Z‖ * ‖bisector X Y‖) = Real.cos (rayAngle X Y / 2) := by
      rw [← abs_of_nonneg c0, ← abs_of_nonneg (by positivity : 0 ≤ |⟪Z, bisector X Y⟫_ℝ| / (‖Z‖ * ‖bisector X Y‖))]
      refine (sq_eq_sq_iff_abs_eq_abs _ _).1 ?_
      rw [cos_half_sq, div_pow, h, mul_pow ‖Z‖ ‖bisector X Y‖, hB, ← hq]
      field_simp
    rw [rayAngle, this, Real.arccos_cos (by linarith [rayAngle_nonneg X Y]) (by linarith [rayAngle_le X Y, Real.pi_pos])]
  constructor
  · refine main X ?_ hx
    unfold bisector
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    split_ifs with h
    · rw [abs_of_nonneg h] at eq
      rw [eq, abs_of_nonneg (by positivity)]; ring
    · rw [abs_of_neg (not_le.1 h)] at eq
      rw [show ‖Y‖ * ‖X‖ ^ 2 + -‖X‖ * ⟪X, Y⟫_ℝ = ‖Y‖ * ‖X‖ ^ 2 + ‖X‖ * -⟪X, Y⟫_ℝ by ring, eq, abs_of_nonneg (by positivity)]; ring
  · refine main Y ?_ hy
    unfold bisector
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm X Y]
    split_ifs with h
    · rw [abs_of_nonneg h] at eq
      rw [eq, abs_of_nonneg (by positivity)]; ring
    · rw [abs_of_neg (not_le.1 h)] at eq
      rw [show ‖Y‖ * ⟪X, Y⟫_ℝ + -‖X‖ * ‖Y‖ ^ 2 = -(‖Y‖ * -⟪X, Y⟫_ℝ + ‖X‖ * ‖Y‖ ^ 2) by ring, eq, abs_neg, abs_of_nonneg (by positivity)]; ring

/-! ### The chain forces -/

variable {V : Type} {x : V → E} {X Y f : V} {T : Set (Finset V)} {H U W : E}

theorem alt_mem_or {k : ℕ} : alt X Y k = X ∨ alt X Y k = Y := by unfold alt; split_ifs <;> simp

/-- If `f` is 1 and `X = Y = 0`, every leaf of the chain is 1. -/
theorem chain_on (S : Stars x X Y T) {c : Set V} (nr : NoRightAngle x c) (hf : f ∈ c) (hX : X ∉ c) (hY : Y ∉ c) (mt : ∀ t ∈ T, ∃ a ∈ t, a ∈ c) :
    ∀ k n, HasChain x T X Y f n → k < n → ∃ a ∈ c, ∃ r : ℝ, r ≠ 0 ∧ x a = r • chain (x X) (x Y) (x f) k := by
  intro k n h hk
  -- the previous member of `c`
  obtain ⟨g, hg, hgo⟩ : ∃ g ∈ c, ∀ b, ⟪x (alt X Y k), x b⟫_ℝ = 0 → ⟪chain (x X) (x Y) (x f) k, x b⟫_ℝ = 0 → ⟪x g, x b⟫_ℝ = 0 := by
    cases k with
    | zero => exact ⟨f, hf, fun b h1 h2 => by rw [alt_even (by decide)] at h1; rwa [chain, flat_inner _ h1] at h2⟩
    | succ k =>
      obtain ⟨g, hg, r, -, hr⟩ := chain_on S nr hf hX hY mt k n h (by omega)
      refine ⟨g, hg, fun b h1 h2 => ?_⟩
      have e : alt (x X) (x Y) (k + 1) = x (alt X Y (k + 1)) := by unfold alt; split_ifs <;> rfl
      rw [chain, e, flat_inner _ h1] at h2
      rw [hr, real_inner_smul_left, h2, mul_zero]
  obtain ⟨t, ht, hZ, a, ha, r, r0, hr⟩ := h k hk
  have B := S.base t ht
  have e : alt (x X) (x Y) k = x (alt X Y k) := by unfold alt; split_ifs <;> rfl
  have haZ : ⟪x a, x (alt X Y k)⟫_ℝ = 0 := by
    have := chain_perp (f := x f) (S.rays.ne_zero X) (S.rays.ne_zero Y) k
    rw [e] at this
    rw [hr, real_inner_smul_left, this, mul_zero]
  have na : a ≠ alt X Y k := by intro h; rw [h] at haZ; exact S.rays.ne_zero _ (inner_self_eq_zero.1 haZ)
  obtain ⟨b, hb, b1, b2, b3⟩ := split B hZ ha na.symm
  obtain ⟨w, hw, hwc⟩ := mt t ht
  rcases b3 w hw with rfl | rfl | rfl
  · rcases alt_mem_or (X := X) (Y := Y) (k := k) with h | h <;> rw [h] at hwc
    exacts [absurd hwc hX, absurd hwc hY]
  · exact ⟨w, hwc, r, r0, hr⟩
  · have o := hgo w (base_orth B hZ hb b1.symm) (by
      have := base_orth B ha hb b2.symm
      rw [hr, real_inner_smul_left] at this
      exact (mul_eq_zero.1 this).resolve_left r0)
    exact absurd o (nr g hg w hwc (by rintro rfl; exact S.rays.ne_zero _ (inner_self_eq_zero.1 o)))

theorem not_select (S : Stars x X Y T) {k : ℕ} (h : HasChain x T X Y f (k + 1)) (o : ⟪x f, chain (x X) (x Y) (x f) k⟫_ℝ = 0) : ¬CanSelect x T X Y f := by
  rintro ⟨c, nr, hf, hX, hY, mt⟩
  obtain ⟨a, ha, r, -, hr⟩ := chain_on S nr hf hX hY mt k _ h (Nat.lt_succ_self k)
  have : ⟪x f, x a⟫_ℝ = 0 := by rw [hr, real_inner_smul_right, o, mul_zero]
  exact nr f hf a ha (by rintro rfl; exact S.rays.ne_zero _ (inner_self_eq_zero.1 this)) this

/-! ### The numbers -/

/-- In the equation (1) nothing is 0. -/
theorem numbers (hx : IsRays x) (A : Axes (x X) (x Y) H U W) (fX : f ≠ X) (fY : f ≠ Y) (hc' : ⟪U, W⟫_ℝ ≠ 0 ∨ ⟪x f, H⟫_ℝ ≠ 0) {k : ℕ}
    (e : ⟪x f, H⟫_ℝ ^ 2 + ⟪U, W⟫_ℝ ^ k * (⟪x f, U⟫_ℝ * ⟪x f, W⟫_ℝ) = 0) (hk : ¬Even k) :
    0 < ⟪U, W⟫_ℝ ∧ ⟪x f, H⟫_ℝ ≠ 0 ∧ ⟪x f, U⟫_ℝ * ⟪x f, W⟫_ℝ < 0 := by
  have k0 : k ≠ 0 := by rintro rfl; exact hk (by decide)
  have n1 : ⟪x f, H⟫_ℝ = 0 → ⟪x f, U⟫_ℝ ≠ 0 := by
    intro hc hs
    obtain ⟨r, h⟩ := BowTies.third (ne_of_unit A.nU) (ne_of_unit A.nH) (hx.ne_zero X) A.UH (sy A.XU) (sy A.XH) hs hc
    exact fX (eq_of_smul hx h).symm
  have n2 : ⟪x f, H⟫_ℝ = 0 → ⟪x f, W⟫_ℝ ≠ 0 := by
    intro hc hs
    obtain ⟨r, h⟩ := BowTies.third (ne_of_unit A.nW) (ne_of_unit A.nH) (hx.ne_zero Y) A.WH (sy A.YW) (sy A.YH) hs hc
    exact fY (eq_of_smul hx h).symm
  have p0 : 0 < ⟪U, W⟫_ℝ := by
    rcases A.pos.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow k0, zero_mul, add_zero] at e
      rcases hc' with k | k
      exacts [absurd h.symm k, absurd (pow_eq_zero_iff two_ne_zero |>.1 e) k]
  have hc : ⟪x f, H⟫_ℝ ≠ 0 := by
    intro hc
    rw [hc, zero_pow two_ne_zero, zero_add] at e
    exact mul_ne_zero (pow_pos p0 k).ne' (mul_ne_zero (n1 hc) (n2 hc)) e
  refine ⟨p0, hc, ?_⟩
  by_contra h
  have h1 := mul_nonneg (pow_pos p0 k).le (not_lt.1 h)
  have : 0 < ⟪x f, H⟫_ℝ ^ 2 := by positivity
  linarith

/-- (1) for `k = 2m-1` has at most one solution `m`. -/
theorem order_unique {p c q : ℝ} (p0 : 0 < p) (p1 : p < 1) (hq : q < 0) {k j : ℕ} (e : c ^ 2 + p ^ k * q = 0) (e' : c ^ 2 + p ^ j * q = 0) : k = j :=
  pow_right_injective₀ p0 p1.ne (mul_right_cancel₀ hq.ne (by linarith))

/-- The different projections in one plane are neither parallel nor perpendicular. -/
theorem chain_sep (S : Stars x X Y T) (A : Axes (x X) (x Y) H U W) (p0 : 0 < ⟪U, W⟫_ℝ) (hc : ⟪x f, H⟫_ℝ ≠ 0) (hs : ⟪x f, U⟫_ℝ ≠ 0) {i j : ℕ}
    (hij : Even i ↔ Even j) :
    0 < ⟪chain (x X) (x Y) (x f) i, chain (x X) (x Y) (x f) j⟫_ℝ ∧
      (∀ r : ℝ, chain (x X) (x Y) (x f) i = r • chain (x X) (x Y) (x f) j → i = j) := by
  have x0 := S.rays.ne_zero X
  have y0 := S.rays.ne_zero Y
  have p1 := A.lt_one x0 y0 (ray_ne S.rays S.ne)
  obtain ⟨h1, h2⟩ := A.chain x0 y0 (x f) i
  obtain ⟨g1, g2⟩ := A.chain x0 y0 (x f) j
  have hp := chain_perp (f := x f) x0 y0 i
  have e : alt U W i = alt U W j := by unfold alt; by_cases h : Even i <;> simp [h, ← hij]
  constructor
  · have : ⟪chain (x X) (x Y) (x f) i, chain (x X) (x Y) (x f) j⟫_ℝ =
        ⟪x f, H⟫_ℝ ^ 2 + ⟪U, W⟫_ℝ ^ i * ⟪U, W⟫_ℝ ^ j * ⟪x f, U⟫_ℝ ^ 2 := by
      rw [e] at h2
      by_cases h : Even i
      · rw [alt_even h] at hp
        rw [alt_even (hij.1 h)] at h2 g2
        rw [A.innerX x0 hp, h1, h2, g1, g2]; ring
      · rw [alt_odd h] at hp
        rw [alt_odd (fun k => h (hij.2 k))] at h2 g2
        rw [A.innerY y0 hp, h1, h2, g1, g2]; ring
    rw [this]; positivity
  · intro r hr
    have r1 : r = 1 := by
      rw [hr, real_inner_smul_left, g1] at h1
      exact mul_right_cancel₀ hc (by rw [h1, one_mul])
    rw [r1, one_smul] at hr
    rw [hr, e, g2] at h2
    exact (pow_right_injective₀ p0 p1.ne (mul_right_cancel₀ hs h2)).symm

/-- The chain needs `m` different bases at each centre. -/
theorem chain_card (S : Stars x X Y T) (A : Axes (x X) (x Y) H U W) (p0 : 0 < ⟪U, W⟫_ℝ) (hc : ⟪x f, H⟫_ℝ ≠ 0) (hs : ⟪x f, U⟫_ℝ ≠ 0) {m : ℕ}
    (h : HasChain x T X Y f (2 * m)) (e : ℕ) (he : e < 2) : ∃ F : Finset (Finset V), (F : Set (Finset V)) ⊆ T ∧ F.card = m ∧ ∀ t ∈ F, alt X Y e ∈ t := by
  classical
  have ev : ∀ i, Even (2 * i + e) ↔ Even e := fun i => by simp [Nat.even_add]
  have ea : ∀ i, alt X Y (2 * i + e) = alt X Y e := fun i => by unfold alt; simp only [ev]
  choose g g1 g2 a a1 r r0 hr using fun i : Fin m => h (2 * i.1 + e) (by have := i.2; omega)
  have inj : Function.Injective g := by
    intro i j hij
    have o : ⟪x (a i), x (a j)⟫_ℝ ≠ 0 := by
      rw [hr, hr, real_inner_smul_left, real_inner_smul_right]
      exact mul_ne_zero (r0 i) (mul_ne_zero (r0 j) (chain_sep S A p0 hc hs (by rw [ev, ev])).1.ne')
    have hj := a1 j
    rw [← hij] at hj
    have : a i = a j := by by_contra n; exact o (base_orth (S.base _ (g1 i)) (a1 i) hj n)
    have h1 := hr i
    rw [this, hr j] at h1
    have h2 : chain (x X) (x Y) (x f) (2 * i.1 + e) = ((r i)⁻¹ * r j) • chain (x X) (x Y) (x f) (2 * j.1 + e) := by
      rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ (r0 i), one_smul]
    have := (chain_sep S A p0 hc hs (by rw [ev, ev])).2 _ h2
    exact Fin.ext (by omega)
  refine ⟨Finset.univ.image g, ?_, by rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin], ?_⟩
  · intro t ht
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ht
    obtain ⟨i, rfl⟩ := ht; exact g1 i
  · intro t ht
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ht
    obtain ⟨i, rfl⟩ := ht; have := g2 i; rwa [ea] at this

/-- **(1) puts `f` strictly within half the angle.** -/
theorem half_of_eq (hX : x X ≠ 0) (hY : x Y ≠ 0) (A : Axes (x X) (x Y) H U W) (p0 : 0 < ⟪U, W⟫_ℝ) (p1 : ⟪U, W⟫_ℝ < 1) (hc : ⟪x f, H⟫_ℝ ≠ 0)
    {k : ℕ} (e : ⟪x f, H⟫_ℝ ^ 2 + ⟪U, W⟫_ℝ ^ k * (⟪x f, U⟫_ℝ * ⟪x f, W⟫_ℝ) = 0) :
    rayAngle (x f) (bisector (x X) (x Y)) < rayAngle (x X) (x Y) / 2 := by
  have hB : 0 < ‖bisector (x X) (x Y)‖ ^ 2 := by
    rw [bisector_norm hX hY]
    have := norm_pos_iff.2 hX
    have := norm_pos_iff.2 hY
    positivity
  have b := A.bisect hX hY p0 (x f)
  apply lt_half
  rw [← A.cos hX hY]
  set p := ⟪U, W⟫_ℝ
  set c := ⟪x f, H⟫_ℝ
  have c2 : 0 < c ^ 2 := by positivity
  have pk : 0 < p ^ k := pow_pos p0 k
  have pk1 : p ^ k ≤ 1 := pow_le_one₀ p0.le p1.le
  have h1 : c ^ 2 ≤ -(⟪x f, U⟫_ℝ * ⟪x f, W⟫_ℝ) := by
    have hq : 0 < -(⟪x f, U⟫_ℝ * ⟪x f, W⟫_ℝ) := by by_contra n; nlinarith [mul_nonneg pk.le (by linarith : 0 ≤ ⟪x f, U⟫_ℝ * ⟪x f, W⟫_ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right pk1 hq.le]
  have h2 : (1 + p) / 2 * ‖x f‖ ^ 2 < ⟪x f, bisector (x X) (x Y)⟫_ℝ ^ 2 / ‖bisector (x X) (x Y)‖ ^ 2 := by nlinarith [mul_pos (sub_pos.2 p1) c2]
  rw [lt_div_iff₀ hB] at h2
  rw [mul_pow]; linarith

end StarsApart
