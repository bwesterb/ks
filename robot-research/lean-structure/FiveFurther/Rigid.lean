import FiveFurther.Matching

/-! # Rigidity of the example (091n, section 5) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases ThreeBases

namespace FiveFurther

/-- **The algebra of section 5.**  `i`, `j` are the inverses of the slopes `u`, `v`; the three families of equations are `P ⟂ Q`, `P ⟂ R`, `Q ⟂ R`. -/
theorem slopes {x u i y v j : Bool → ℝ} {p : ℝ} (hx : x true * x false = -1) (hy : y true * y false = -1) (hi : ∀ s, u s * i s = 1) (hj : ∀ t, v t * j t = 1)
    (nu : u true ≠ u false) (nv : v true ≠ v false)
    (PQ : ∀ s t, 1 - p ^ 2 + x (!s) * -i (!s) + -j (!t) * y (!t) - p * (x (!s) * y (!t) + -j (!t) * -i (!s)) = 0)
    (PR : ∀ s t, 1 - p ^ 2 + x (!s) * u s + -j (!t) * v t - p * (x (!s) * v t + -j (!t) * u s) = 0)
    (QR : ∀ s t, 1 - p ^ 2 + -i (!s) * u s + y (!t) * v t - p * (-i (!s) * v t + y (!t) * u s) = 0) :
    p = 0 ∧ (x true = 1 ∨ x true = -1) ∧ (y true = 1 ∨ y true = -1) ∧ x false = -x true ∧ y false = -y true ∧ (∀ s, u s = 2 * x s) ∧ ∀ t, v t = 2 * y t := by
  have a1 := PQ true true; have a2 := PQ true false; have a3 := PQ false true; have a4 := PQ false false
  have b1 := PR true true; have b2 := PR true false; have b3 := PR false true; have b4 := PR false false
  have c1 := QR true true; have c2 := QR true false; have c3 := QR false true; have c4 := QR false false
  have i1 := hi true; have i2 := hi false; have j1 := hj true; have j2 := hj false
  simp only [Bool.not_true, Bool.not_false] at a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  simp only [Bool.forall_bool]
  generalize x true = x1 at *; generalize x false = x2 at *; generalize y true = y1 at *; generalize y false = y2 at *
  generalize u true = u1 at *; generalize u false = u2 at *; generalize v true = v1 at *; generalize v false = v2 at *
  generalize i true = i1' at *; generalize i false = i2' at *; generalize j true = j1' at *; generalize j false = j2' at *
  have nx : x2 - x1 ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hx; nlinarith
  have ny : y2 - y1 ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hy; nlinarith
  have nv' := sub_ne_zero.2 nv
  have p0 : p = 0 := by
    by_contra p0
    have e1 : (x2 - x1) * (y2 - y1) + (j1' - j2') * (i1' - i2') = 0 := (mul_eq_zero.1 (by linear_combination -a1 + a2 + a3 - a4 : p * ((x2 - x1) * (y2 - y1) + (j1' - j2') * (i1' - i2')) = 0)).resolve_left p0
    have e2 : (x2 - x1) * (v1 - v2) + (j1' - j2') * (u1 - u2) = 0 := (mul_eq_zero.1 (by linear_combination -b1 + b2 + b3 - b4 : p * ((x2 - x1) * (v1 - v2) + (j1' - j2') * (u1 - u2)) = 0)).resolve_left p0
    have e3 : (i1' - i2') * (v1 - v2) + (y2 - y1) * (u1 - u2) = 0 := (mul_eq_zero.1 (by linear_combination -c1 + c2 + c3 - c4 : p * ((i1' - i2') * (v1 - v2) + (y2 - y1) * (u1 - u2)) = 0)).resolve_left p0
    have : (v1 - v2) * ((x2 - x1) * (y2 - y1)) = 0 := by linear_combination (v1 - v2) / 2 * e1 + (y2 - y1) / 2 * e2 - (j1' - j2') / 2 * e3
    exact mul_ne_zero nv' (mul_ne_zero nx ny) this
  subst p0
  have m : x2 * u1 = -2 := by
    have q : (x2 * u1) * (x2 * u1 + 2) = 0 := by
      have e1 : 1 + x2 * u1 = j2' * v1 := by linear_combination b1
      have e2 : 1 + x2 * u1 = j1' * v2 := by linear_combination b2
      linear_combination (1 + x2 * u1) * e1 + j2' * v1 * e2 + v2 * j2' * j1 + j2
    rcases mul_eq_zero.1 q with h | h
    · exact absurd (by linear_combination -v2 * b1 + v2 * h - v1 * j2 : v1 = v2) nv
    · linarith
  have n : y2 * v1 = -2 := by
    have q : (y2 * v1) * (y2 * v1 + 2) = 0 := by
      have e1 : 1 + y2 * v1 = i2' * u1 := by linear_combination c1
      have e2 : 1 + y2 * v1 = i1' * u2 := by linear_combination c3
      linear_combination (1 + y2 * v1) * e1 + i2' * u1 * e2 + u2 * i2' * i1 + i2
    rcases mul_eq_zero.1 q with h | h
    · exact absurd (by linear_combination -u2 * c1 + u2 * h - u1 * i2 : u1 = u2) nu
    · linarith
  have v21 : v2 = -v1 := by linear_combination -v2 * b1 + v2 * m - v1 * j2
  have u21 : u2 = -u1 := by linear_combination -u2 * c1 + u2 * n - u1 * i2
  have u1e : u1 = 2 * x1 := by linear_combination -x1 * m + u1 * hx
  have v1e : v1 = 2 * y1 := by linear_combination -y1 * n + v1 * hy
  have m' : x1 * u2 = -2 := by
    have e : 1 + x1 * u2 = j2' * v1 := by linear_combination b3
    linear_combination e - b1 + m
  have n' : y1 * v2 = -2 := by
    have e : 1 + y1 * v2 = i2' * u1 := by linear_combination c2
    linear_combination e - c1 + n
  have xx : (x1 - 1) * (x1 + 1) = 0 := by rw [u21, u1e] at m'; linear_combination -m' / 2
  have yy : (y1 - 1) * (y1 + 1) = 0 := by rw [v21, v1e] at n'; linear_combination -n' / 2
  have x2e : x2 = -x1 := by linear_combination x1 * hx - x2 * xx
  have y2e : y2 = -y1 := by linear_combination y1 * hy - y2 * yy
  refine ⟨rfl, ?_, ?_, x2e, y2e, ⟨by rw [u21, u1e, x2e]; ring, u1e⟩, by rw [v21, v1e, y2e]; ring, v1e⟩
  · rcases mul_eq_zero.1 xx with h | h
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  · rcases mul_eq_zero.1 yy with h | h
    exacts [Or.inl (by linarith), Or.inr (by linarith)]

/-- The vectors are on the same ray. -/
def Par (a b : E) : Prop := ∃ c : ℝ, c ≠ 0 ∧ a = c • b

/-- A leaf and its partner. -/
theorem leaf {Z W U w w' : E} (F : IsFrame Z W U) (w0 : w ≠ 0) (w0' : w' ≠ 0) (o : ⟪w, W⟫_ℝ = 0) (o' : ⟪w', W⟫_ℝ = 0) (ww : ⟪w, w'⟫_ℝ = 0) (n : ∀ c : ℝ, w ≠ c • Z) (n' : ∀ c : ℝ, w' ≠ c • Z) :
    ∃ m m' : ℝ, m * m' = -1 ∧ Par w (m • U + Z) ∧ Par w' (m' • U + Z) := by
  have r := F.repr w; have r' := F.repr w'
  rw [o, zero_smul, add_zero] at r; rw [o', zero_smul, add_zero] at r'
  have i := frame_inner F w w'
  rw [o, ww] at i
  have u0 : ⟪w, U⟫_ℝ ≠ 0 := fun h => n _ (by rw [h, zero_smul, add_zero] at r; exact r)
  have u0' : ⟪w', U⟫_ℝ ≠ 0 := fun h => n' _ (by rw [h, zero_smul, add_zero] at r'; exact r')
  have z0 : ⟪w, Z⟫_ℝ ≠ 0 := fun h => by rw [h] at i; exact mul_ne_zero u0 u0' (by linarith)
  have z0' : ⟪w', Z⟫_ℝ ≠ 0 := fun h => by rw [h] at i; exact mul_ne_zero u0 u0' (by linarith)
  refine ⟨⟪w, U⟫_ℝ / ⟪w, Z⟫_ℝ, ⟪w', U⟫_ℝ / ⟪w', Z⟫_ℝ, by field_simp; linarith, ⟨_, z0, ?_⟩, ⟨_, z0', ?_⟩⟩
  · rw [smul_add, smul_smul, mul_div_cancel₀ _ z0, add_comm]; exact r
  · rw [smul_add, smul_smul, mul_div_cancel₀ _ z0', add_comm]; exact r'

theorem Par.zero {a b v : E} (h : Par a b) (o : ⟪v, a⟫_ℝ = 0) : ⟪v, b⟫_ℝ = 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  rw [real_inner_smul_right] at o; exact (mul_eq_zero.1 o).resolve_left c0

/-- A slot at right angles to a leaf on each axis. -/
theorem slot {Z W U V G a b : E} {m m' n n' : ℝ} (F : IsFrame Z W U) (ZV : ⟪Z, V⟫_ℝ = 0) (WV : ⟪W, V⟫_ℝ ≠ 0) (G0 : G ≠ 0) (mm : m * m' = -1) (nn : n * n' = -1)
    (ha : Par a (m • U + Z)) (hb : Par b (n • V + Z)) (Ga : ⟪G, a⟫_ℝ = 0) (Gb : ⟪G, b⟫_ℝ = 0) :
    ∃ h, Par G (h + Z) ∧ ⟪h, Z⟫_ℝ = 0 ∧ ⟪h, U⟫_ℝ = m' ∧ ⟪h, V⟫_ℝ = n' := by
  have ga := ha.zero Ga; have gb := hb.zero Gb
  rw [inner_add_right, real_inner_smul_right] at ga gb
  have m0 : m ≠ 0 := fun h => by rw [h] at mm; norm_num at mm
  have n0 : n ≠ 0 := fun h => by rw [h] at nn; norm_num at nn
  have g0 : ⟪G, Z⟫_ℝ ≠ 0 := by
    intro z
    rw [z, add_zero] at ga gb
    have gu := (mul_eq_zero.1 ga).resolve_left m0
    have gv := (mul_eq_zero.1 gb).resolve_left n0
    rw [frame_inner F G V, z, gu] at gv
    have gw : ⟪G, W⟫_ℝ = 0 := (mul_eq_zero.1 (by rw [real_inner_comm V W]; linarith : ⟪G, W⟫_ℝ * ⟪W, V⟫_ℝ = 0)).resolve_right WV
    exact G0 (by rw [F.repr G, z, gu, gw]; simp)
  have ZZ := inner_self_one F.1
  have ZU := F.2.2.2.2.1
  refine ⟨(⟪G, Z⟫_ℝ)⁻¹ • G - Z, ⟨_, g0, by rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ g0, one_smul]⟩, ?_, ?_, ?_⟩
  · rw [inner_sub_left, real_inner_smul_left, inv_mul_cancel₀ g0, ZZ, sub_self]
  · rw [inner_sub_left, real_inner_smul_left, ZU, sub_zero]; field_simp; linear_combination -m' * ga + ⟪G, U⟫_ℝ * mm
  · rw [inner_sub_left, real_inner_smul_left, ZV, sub_zero]; field_simp; linear_combination -n' * gb + ⟪G, V⟫_ℝ * nn

/-- Two perpendicular slots give an equation between their coordinates. -/
theorem slots {Z W U V G H h k : E} (F : IsFrame Z W U) (nV : ‖V‖ = 1) (ZV : ⟪Z, V⟫_ℝ = 0) (hG : Par G (h + Z)) (hH : Par H (k + Z)) (hz : ⟪h, Z⟫_ℝ = 0) (kz : ⟪k, Z⟫_ℝ = 0) (o : ⟪G, H⟫_ℝ = 0) :
    1 - ⟪U, V⟫_ℝ ^ 2 + ⟪h, U⟫_ℝ * ⟪k, U⟫_ℝ + ⟪h, V⟫_ℝ * ⟪k, V⟫_ℝ - ⟪U, V⟫_ℝ * (⟪h, U⟫_ℝ * ⟪k, V⟫_ℝ + ⟪h, V⟫_ℝ * ⟪k, U⟫_ℝ) = 0 := by
  have o := hG.zero (sy (hH.zero o))
  rw [inner_add_left, inner_add_right, inner_add_right, inner_self_one F.1, sy hz, kz, real_inner_comm, frame_inner F h k, hz, kz] at o
  have hV := frame_inner F h V; have kV := frame_inner F k V; have VV := frame_inner F V V
  rw [inner_self_one nV] at VV
  rw [sy ZV, real_inner_comm U V] at hV kV VV
  rw [hz] at hV; rw [kz] at kV
  rw [hV, kV]
  generalize ⟪h, U⟫_ℝ = a at *; generalize ⟪k, U⟫_ℝ = c at *; generalize ⟪h, W⟫_ℝ = b at *; generalize ⟪k, W⟫_ℝ = d at *; generalize ⟪U, V⟫_ℝ = p at *; generalize ⟪V, W⟫_ℝ = q at *
  linear_combination (1 - p ^ 2) * o - b * d * VV

/-- The sign. -/
def sg (s : Bool) : ℝ := bif s then 1 else -1

/-- **Section 5**: the right angles of section 1 force the displayed geometry, even without the right angle between the centres `A` and `B`.
`x s, u s, u' s` stand for `U(s), U(2s), U(-1/(2s))`, and `y t, v t, v' t` for `V(t), V(2t), V(-1/(2t))`. -/
theorem rigid {X A B : E} {x u u' y v v' : Bool → E} {P Q R : Bool → Bool → E} (X0 : X ≠ 0) (A0 : A ≠ 0) (B0 : B ≠ 0)
    (n0 : ∀ s, x s ≠ 0 ∧ u s ≠ 0 ∧ u' s ≠ 0 ∧ y s ≠ 0 ∧ v s ≠ 0 ∧ v' s ≠ 0) (s0 : ∀ s t, P s t ≠ 0 ∧ Q s t ≠ 0 ∧ R s t ≠ 0)
    -- different rays
    (AB : ∀ c : ℝ, B ≠ c • A) (leafX : ∀ s, ∀ c : ℝ, x s ≠ c • X ∧ u s ≠ c • X ∧ u' s ≠ c • X ∧ y s ≠ c • X ∧ v s ≠ c • X ∧ v' s ≠ c • X)
    (uu : ∀ c : ℝ, u true ≠ c • u false) (vv : ∀ c : ℝ, v true ≠ c • v false)
    -- the stars
    (XA : ⟪X, A⟫_ℝ = 0) (XB : ⟪X, B⟫_ℝ = 0) (hA : ∀ s, ⟪x s, A⟫_ℝ = 0 ∧ ⟪u s, A⟫_ℝ = 0 ∧ ⟪u' s, A⟫_ℝ = 0) (hB : ∀ t, ⟪y t, B⟫_ℝ = 0 ∧ ⟪v t, B⟫_ℝ = 0 ∧ ⟪v' t, B⟫_ℝ = 0)
    (xx : ⟪x true, x false⟫_ℝ = 0) (yy : ⟪y true, y false⟫_ℝ = 0) (uu' : ∀ s, ⟪u s, u' s⟫_ℝ = 0) (vv' : ∀ t, ⟪v t, v' t⟫_ℝ = 0)
    -- the four bases
    (PQ : ∀ s t, ⟪P s t, Q s t⟫_ℝ = 0) (PR : ∀ s t, ⟪P s t, R s t⟫_ℝ = 0) (QR : ∀ s t, ⟪Q s t, R s t⟫_ℝ = 0)
    -- the contacts
    (hP : ∀ s t, ⟪P s t, x s⟫_ℝ = 0 ∧ ⟪P s t, v (!t)⟫_ℝ = 0) (hQ : ∀ s t, ⟪Q s t, u (!s)⟫_ℝ = 0 ∧ ⟪Q s t, y t⟫_ℝ = 0) (hR : ∀ s t, ⟪R s t, u' s⟫_ℝ = 0 ∧ ⟪R s t, v' t⟫_ℝ = 0) :
    ∃ e₁ e₂ Z : E, IsFrame e₁ e₂ Z ∧ Par X Z ∧ Par A e₂ ∧ Par B e₁ ∧
      (∀ s, Par (x s) (sg s • e₁ + Z) ∧ Par (u s) ((2 * sg s) • e₁ + Z) ∧ Par (u' s) (-(sg s / 2) • e₁ + Z)) ∧
      (∀ t, Par (y t) (sg t • e₂ + Z) ∧ Par (v t) ((2 * sg t) • e₂ + Z) ∧ Par (v' t) (-(sg t / 2) • e₂ + Z)) ∧
      ∀ s t, Par (P s t) (-sg s • e₁ + (sg t / 2) • e₂ + Z) ∧ Par (Q s t) ((sg s / 2) • e₁ + -sg t • e₂ + Z) ∧ Par (R s t) ((2 * sg s) • e₁ + (2 * sg t) • e₂ + Z) := by
  have pn : ∀ {w : E}, w ≠ 0 → w = ‖w‖ • nz w := fun h => by rw [nz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  have pn' : ∀ {w : E}, w ≠ 0 → Par w (nz w) := fun h => ⟨_, norm_ne_zero_iff.2 h, pn h⟩
  have tn : ∀ {w a : E}, ⟪w, a⟫_ℝ = 0 → ⟪w, nz a⟫_ℝ = 0 := fun h => by unfold nz; rw [real_inner_smul_right, h, mul_zero]
  have FA := frame_cr (norm_nz X0) (norm_nz A0) (inner_nz_zero XA)
  have FB := frame_cr (norm_nz X0) (norm_nz B0) (inner_nz_zero XB)
  have hZ : ∀ {w : E}, (∀ c : ℝ, w ≠ c • X) → ∀ c : ℝ, w ≠ c • nz X := fun h c e => h (c * ‖X‖⁻¹) (by rw [e, nz, smul_smul])
  have pX := pn' X0
  generalize nz X = Z at *
  generalize cr Z (nz A) = U at *; generalize cr Z (nz B) = V at *
  have ZV := FB.2.2.2.2.1
  have nV := FB.2.2.1
  have WV : ⟪nz A, V⟫_ℝ ≠ 0 := by
    intro h
    have VV := frame_inner FA V V
    rw [inner_self_one nV, sy ZV, sy h] at VV
    have BV := frame_inner FA B V
    rw [sy (by rw [pn B0, real_inner_smul_right, sy FB.2.2.2.2.2, mul_zero] : ⟪V, B⟫_ℝ = 0), sy ZV, sy h] at BV
    have V0 : ⟪V, U⟫_ℝ ≠ 0 := fun k => by rw [k] at VV; norm_num at VV
    have BU : ⟪B, U⟫_ℝ = 0 := (mul_eq_zero.1 (by linarith : ⟪B, U⟫_ℝ * ⟪V, U⟫_ℝ = 0)).resolve_right V0
    have BZ : ⟪B, Z⟫_ℝ = 0 := pX.zero (sy XB)
    have r := FA.repr B
    rw [BU, BZ, zero_smul, zero_smul, zero_add, add_zero, nz, smul_smul] at r
    exact AB _ r
  -- the slopes
  obtain ⟨x1, x2, hx, px1, px2⟩ := leaf FA (n0 true).1 (n0 false).1 (tn (hA _).1) (tn (hA _).1) xx (hZ fun c => (leafX true c).1) (hZ fun c => (leafX false c).1)
  obtain ⟨y1, y2, hy, py1, py2⟩ := leaf FB (n0 true).2.2.2.1 (n0 false).2.2.2.1 (tn (hB _).1) (tn (hB _).1) yy (hZ fun c => (leafX true c).2.2.2.1) (hZ fun c => (leafX false c).2.2.2.1)
  have lu := fun s => leaf FA (n0 s).2.1 (n0 s).2.2.1 (tn (hA _).2.1) (tn (hA _).2.2) (uu' s) (hZ fun c => (leafX s c).2.1) (hZ fun c => (leafX s c).2.2.1)
  have lv := fun s => leaf FB (n0 s).2.2.2.2.1 (n0 s).2.2.2.2.2 (tn (hB _).2.1) (tn (hB _).2.2) (vv' s) (hZ fun c => (leafX s c).2.2.2.2.1) (hZ fun c => (leafX s c).2.2.2.2.2)
  choose mu mu' hu pu pu' using lu
  choose mv mv' hv pv pv' using lv
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Bool → ℝ, ξ = fun s => bif s then x1 else x2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : Bool → ℝ, η = fun s => bif s then y1 else y2 := ⟨_, rfl⟩
  have px : ∀ s, Par (x s) (ξ s • U + Z) := by rw [hξ]; rintro (_ | _); exacts [px2, px1]
  have py : ∀ s, Par (y s) (η s • V + Z) := by rw [hη]; rintro (_ | _); exacts [py2, py1]
  have hx' : ∀ s, ξ s * ξ (!s) = -1 := by rw [hξ]; rintro (_ | _); exacts [(mul_comm _ _).trans hx, hx]
  have hy' : ∀ s, η s * η (!s) = -1 := by rw [hη]; rintro (_ | _); exacts [(mul_comm _ _).trans hy, hy]
  have sP := fun s t => slot FA ZV WV (s0 s t).1 (hx' s) (hv (!t)) (px s) (pv (!t)) (hP s t).1 (hP s t).2
  have sQ := fun s t => slot FA ZV WV (s0 s t).2.1 (hu (!s)) (hy' t) (pu (!s)) (py t) (hQ s t).1 (hQ s t).2
  have sR := fun s t => slot FA ZV WV (s0 s t).2.2 ((mul_comm _ _).trans (hu s)) ((mul_comm _ _).trans (hv t)) (pu' s) (pv' t) (hR s t).1 (hR s t).2
  choose hp p1 p2 p3 p4 using sP
  choose hq q1 q2 q3 q4 using sQ
  choose hr r1 r2 r3 r4 using sR
  have ePQ := fun s t => slots FA nV ZV (p1 s t) (q1 s t) (p2 s t) (q2 s t) (PQ s t)
  have ePR := fun s t => slots FA nV ZV (p1 s t) (r1 s t) (p2 s t) (r2 s t) (PR s t)
  have eQR := fun s t => slots FA nV ZV (q1 s t) (r1 s t) (q2 s t) (r2 s t) (QR s t)
  simp only [p3, p4, q3, q4, r3, r4] at ePQ ePR eQR
  have diff : ∀ {m m' : ℝ} {D : E} {a b : E}, Par a (m • D + Z) → Par b (m' • D + Z) → (∀ c : ℝ, a ≠ c • b) → m ≠ m' := by
    rintro m _ D a b ⟨c, c0, rfl⟩ ⟨c', c0', rfl⟩ h rfl
    exact h (c * c'⁻¹) (by rw [smul_smul, inv_mul_cancel_right₀ c0'])
  obtain ⟨p0, e1, e2, f1, f2, g1, g2⟩ := slopes (x := ξ) (u := mu) (i := fun s => -mu' s) (y := η) (v := mv) (j := fun s => -mv' s) (p := ⟪U, V⟫_ℝ) (hx' true) (hy' true)
    (fun s => by linear_combination -hu s) (fun s => by linear_combination -hv s) (diff (pu true) (pu false) uu) (diff (pv true) (pv false) vv)
    (fun s t => by simp only [neg_neg]; exact ePQ s t) (fun s t => by simp only [neg_neg]; exact ePR s t) (fun s t => by simp only [neg_neg]; exact eQR s t)
  have ε2 : ξ true * ξ true = 1 := by rcases e1 with h | h <;> rw [h] <;> norm_num
  have δ2 : η true * η true = 1 := by rcases e2 with h | h <;> rw [h] <;> norm_num
  have gx : ∀ s, ξ s = sg s * ξ true := by rintro (_ | _) <;> simp [sg, f1]
  have gy : ∀ s, η s = sg s * η true := by rintro (_ | _) <;> simp [sg, f2]
  have ss : ∀ s, sg s * sg s = 1 := by rintro (_ | _) <;> simp [sg]
  have sn : ∀ s, sg (!s) = -sg s := by rintro (_ | _) <;> simp [sg]
  have gu' : ∀ s, mu' s = -(sg s / 2) * ξ true := fun s => by
    have h := hu s
    rw [g1, gx] at h
    linear_combination (sg s * ξ true / 2) * h - mu' s * (ξ true * ξ true) * ss s - mu' s * ε2
  have gv' : ∀ s, mv' s = -(sg s / 2) * η true := fun s => by
    have h := hv s
    rw [g2, gy] at h
    linear_combination (sg s * η true / 2) * h - mv' s * (η true * η true) * ss s - mv' s * δ2
  generalize ξ true = ε at *; generalize η true = δ at *
  have UU := inner_self_one FA.2.2.1
  have VV := inner_self_one nV
  have ZU := FA.2.2.2.2.1
  have nU := FA.2.2.1
  have n1 : ‖ε • U‖ = 1 := by rw [norm_smul, nU]; rcases e1 with h | h <;> rw [h] <;> simp
  have n2 : ‖δ • V‖ = 1 := by rw [norm_smul, nV]; rcases e2 with h | h <;> rw [h] <;> simp
  have F : IsFrame (ε • U) (δ • V) Z := ⟨n1, n2, FA.1, by rw [real_inner_smul_left, real_inner_smul_right, p0]; ring, by rw [real_inner_smul_left, sy ZU, mul_zero], by rw [real_inner_smul_left, sy ZV, mul_zero]⟩
  have hor : ∀ {h : E}, ⟪h, Z⟫_ℝ = 0 → h = (⟪h, U⟫_ℝ * ε) • ε • U + (⟪h, V⟫_ℝ * δ) • δ • V := fun {h} z => by
    have r := F.repr h
    rw [z, zero_smul, add_zero, real_inner_smul_right, real_inner_smul_right, mul_comm ε, mul_comm δ] at r; exact r
  have par : ∀ {w k k' : E}, Par w (k + Z) → k = k' → Par w (k' + Z) := fun h e => e ▸ h
  have AU : ⟪A, U⟫_ℝ = 0 := by rw [pn A0, real_inner_smul_left, FA.2.2.2.2.2, mul_zero]
  have BV : ⟪B, V⟫_ℝ = 0 := by rw [pn B0, real_inner_smul_left, FB.2.2.2.2.2, mul_zero]
  have AZ : ⟪A, Z⟫_ℝ = 0 := pX.zero (sy XA)
  have BZ : ⟪B, Z⟫_ℝ = 0 := pX.zero (sy XB)
  refine ⟨ε • U, δ • V, Z, F, pX, ?_, ?_, fun s => ⟨?_, ?_, ?_⟩, fun t => ⟨?_, ?_, ?_⟩, fun s t => ⟨?_, ?_, ?_⟩⟩
  · have r := hor AZ
    rw [AU, zero_mul, zero_smul, zero_add] at r
    exact ⟨_, fun h => A0 (by rw [r, h, zero_smul]), r⟩
  · have r := hor BZ
    rw [BV, zero_mul, zero_smul, add_zero] at r
    exact ⟨_, fun h => B0 (by rw [r, h, zero_smul]), r⟩
  · exact par (px s) (by rw [smul_smul, gx])
  · exact par (pu s) (by rw [smul_smul, g1, gx, mul_assoc])
  · exact par (pu' s) (by rw [smul_smul, gu'])
  · exact par (py t) (by rw [smul_smul, gy])
  · exact par (pv t) (by rw [smul_smul, g2, gy, mul_assoc])
  · exact par (pv' t) (by rw [smul_smul, gv'])
  · refine par (p1 s t) ((hor (p2 s t)).trans ?_)
    rw [p3, p4, gx, gv', sn, sn]
    congr 2
    · linear_combination -sg s * ε2
    · linear_combination sg t / 2 * δ2
  · refine par (q1 s t) ((hor (q2 s t)).trans ?_)
    rw [q3, q4, gu', gy, sn, sn]
    congr 2
    · linear_combination sg s / 2 * ε2
    · linear_combination -sg t * δ2
  · refine par (r1 s t) ((hor (r2 s t)).trans ?_)
    rw [r3, r4, g1, gx, g2, gy]
    congr 2
    · linear_combination 2 * sg s * ε2
    · linear_combination 2 * sg t * δ2

end FiveFurther
