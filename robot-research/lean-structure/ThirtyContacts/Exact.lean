import ThirtyContacts.Signs

/-!
# Section 4 of 056bp21, "Two exact contradictions": the two graphs have no real placement

READ THIS.  `normal_form`: two bases with one right angle between them, in the coordinates of the text.  `no_first`, `no_second`: the two graphs do not occur among real rays.  Nothing is assumed.
-/

open scoped InnerProductSpace
open TriangleRules SignField

namespace ThirtyContacts

/-- Two vectors at right angles to the same two independent vectors are parallel. -/
theorem parallel {a b v w : E} (ab : LinearIndependent ℝ ![a, b]) (w0 : w ≠ 0) (va : ⟪v, a⟫_ℝ = 0) (vb : ⟪v, b⟫_ℝ = 0) (wa : ⟪w, a⟫_ℝ = 0) (wb : ⟪w, b⟫_ℝ = 0) : ∃ r : ℝ, v = r • w := by
  set K := Submodule.span ℝ (Set.range ![a, b]) with hK
  have k2 : Module.finrank ℝ K = 2 := by rw [hK, finrank_span_eq_card ab]; rfl
  have k1 : Module.finrank ℝ Kᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal K
    rw [k2, show Module.finrank ℝ E = 3 from finrank_euclideanSpace_fin] at this; omega
  have mem : ∀ {z : E}, ⟪z, a⟫_ℝ = 0 → ⟪z, b⟫_ℝ = 0 → z ∈ Kᗮ := fun {z} h1 h2 => by
    rw [Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨i, rfl⟩ := hu; fin_cases i; exacts [h1, h2]
    | zero => exact inner_zero_right _
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨w, mem wa wb⟩ : Kᗮ) (fun e => w0 (congrArg Subtype.val e))).1 k1 ⟨v, mem va vb⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- The metric of the text (a common factor `C` stays): `d(c, c') = C (x y (1+x) c₁c₁' + x c₂c₂' + c₃c₃')`. -/
structure Axes (X Y Z : E) (x y C : ℝ) : Prop where
  xpos : 0 < x
  ypos : 0 < y
  Cpos : 0 < C
  XX : ⟪X, X⟫_ℝ = x * y * (1 + x) * C
  YY : ⟪Y, Y⟫_ℝ = x * C
  ZZ : ⟪Z, Z⟫_ℝ = C
  XY : ⟪X, Y⟫_ℝ = 0
  XZ : ⟪X, Z⟫_ℝ = 0
  YZ : ⟪Y, Z⟫_ℝ = 0

variable {X Y Z : E} {x y C : ℝ}

/-- The vector with coordinates `(a, b, c)`. -/
def pt (X Y Z : E) (a b c : ℝ) : E := a • X + b • Y + c • Z

theorem Axes.dot (h : Axes X Y Z x y C) (a b c a' b' c' : ℝ) : ⟪pt X Y Z a b c, pt X Y Z a' b' c'⟫_ℝ = C * (x * y * (1 + x) * a * a' + x * b * b' + c * c') := by
  simp only [pt, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h.XX, h.YY, h.ZZ, h.XY, h.XZ, h.YZ, real_inner_comm X Y ▸ h.XY, real_inner_comm X Z ▸ h.XZ, real_inner_comm Y Z ▸ h.YZ]
  ring

theorem Axes.ne (h : Axes X Y Z x y C) {a b c : ℝ} (k : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : pt X Y Z a b c ≠ 0 := fun e => by
  have hx := h.xpos; have hy := h.ypos; have hC := h.Cpos
  have s := h.dot a b c a b c
  rw [e, inner_zero_left] at s
  have : 0 < x * y * (1 + x) * a * a + x * b * b + c * c := by
    rcases k with k | k | k
    · have := mul_self_pos.2 k
      have : 0 < x * y * (1 + x) * (a * a) := by positivity
      nlinarith [mul_nonneg hx.le (mul_self_nonneg b), mul_self_nonneg c]
    · have := mul_self_pos.2 k
      have h1 : 0 < x * (b * b) := by positivity
      have h2 : 0 ≤ x * y * (1 + x) * (a * a) := by have := mul_self_nonneg a; positivity
      nlinarith [mul_self_nonneg c]
    · have h1 := mul_self_pos.2 k
      have h2 : 0 ≤ x * y * (1 + x) * (a * a) := by have := mul_self_nonneg a; positivity
      nlinarith [mul_nonneg hx.le (mul_self_nonneg b)]
  exact (mul_pos hC this).ne s

/-- The ray `v` has the coordinates `(a, b, c)`, up to a factor. -/
def At (X Y Z v : E) (a b c : ℝ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ v = r • pt X Y Z a b c

theorem Axes.zero (h : Axes X Y Z x y C) {v w : E} {a b c a' b' c' : ℝ} (hv : At X Y Z v a b c) (hw : At X Y Z w a' b' c') (z : ⟪v, w⟫_ℝ = 0) : x * y * (1 + x) * a * a' + x * b * b' + c * c' = 0 := by
  obtain ⟨r, r0, rfl⟩ := hv; obtain ⟨s, s0, rfl⟩ := hw
  rw [real_inner_smul_left, real_inner_smul_right, h.dot] at z
  simpa [r0, s0, h.Cpos.ne'] using z

/-- **One construction step**: a ray at right angles to two known different rays. -/
theorem Axes.step (h : Axes X Y Z x y C) {u v w : E} {a b c a' b' c' : ℝ} (a'' b'' c'' : ℝ) (hv : At X Y Z v a b c) (hw : At X Y Z w a' b' c') (u0 : u ≠ 0) (vw : LinearIndependent ℝ ![v, w])
    (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) (n : a'' ≠ 0 ∨ b'' ≠ 0 ∨ c'' ≠ 0) (e1 : x * y * (1 + x) * a'' * a + x * b'' * b + c'' * c = 0) (e2 : x * y * (1 + x) * a'' * a' + x * b'' * b' + c'' * c' = 0) :
    At X Y Z u a'' b'' c'' := by
  obtain ⟨r, r0, rfl⟩ := hv; obtain ⟨s, s0, rfl⟩ := hw
  obtain ⟨t, rfl⟩ := parallel vw (h.ne n) uv uw (by rw [real_inner_smul_right, h.dot, e1, mul_zero, mul_zero]) (by rw [real_inner_smul_right, h.dot, e2, mul_zero, mul_zero])
  exact ⟨t, fun e => u0 (by rw [e, zero_smul]), rfl⟩

variable {V : Type} {p : V → E} {r : Fin 26 → V}

/-- Real rays: nonzero, on different lines. -/
theorem indep (n0 : ∀ v, p v ≠ 0) (ln : ∀ v w, v ≠ w → ∀ r : ℝ, p w ≠ r • p v) {v w : V} (h : v ≠ w) : LinearIndependent ℝ ![p v, p w] := by
  rw [LinearIndependent.pair_iff' (n0 v)]
  exact fun a e => ln v w h a e.symm

/-- The normal form after scaling: `8 = Y + Z`, `9 ~ X + Y + g Z`, `10 ~ -X + y Y + z Z`. -/
theorem axes_of {g y z : ℝ} (X0 : X ≠ 0) (Y0 : Y ≠ 0) (Z0 : Z ≠ 0) (XY : ⟪X, Y⟫_ℝ = 0) (XZ : ⟪X, Z⟫_ℝ = 0) (YZ : ⟪Y, Z⟫_ℝ = 0) (h1 : ⟪Y + Z, X + Y + g • Z⟫_ℝ = 0) (h2 : ⟪Y + Z, -X + y • Y + z • Z⟫_ℝ = 0)
    (h3 : ⟪X + Y + g • Z, -X + y • Y + z • Z⟫_ℝ = 0) : Axes X Y Z (-g) y ⟪Z, Z⟫_ℝ ∧ z = -(-g * y) := by
  have p0 : 0 < ⟪Y, Y⟫_ℝ := real_inner_self_pos.2 Y0
  have p1 : 0 < ⟪X, X⟫_ℝ := real_inner_self_pos.2 X0
  have p2 : 0 < ⟪Z, Z⟫_ℝ := real_inner_self_pos.2 Z0
  have YX : ⟪Y, X⟫_ℝ = 0 := by rw [real_inner_comm]; exact XY
  have ZX : ⟪Z, X⟫_ℝ = 0 := by rw [real_inner_comm]; exact XZ
  have ZY : ⟪Z, Y⟫_ℝ = 0 := by rw [real_inner_comm]; exact YZ
  simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right, XY, XZ, YZ, YX, ZX, ZY] at h1 h2 h3
  generalize hB : ⟪Y, Y⟫_ℝ = B at *; generalize hA : ⟪X, X⟫_ℝ = A at *; generalize hC : ⟪Z, Z⟫_ℝ = C at *
  have b : B = -g * C := by linear_combination h1
  have gp : 0 < -g := by
    by_contra k
    have : -g * C ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 k) p2.le
    linarith
  have zz : z = -(-g * y) := by
    have : (z - g * y) * C = 0 := by linear_combination h2 - y * b
    have := (mul_eq_zero.1 this).resolve_right p2.ne'
    linear_combination this
  have a : A = -g * y * (1 + -g) * C := by rw [zz] at h3; linear_combination -h3 + y * b
  have yp : 0 < y := by
    by_contra k
    have : -g * (1 + -g) * C * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 k)
    linarith
  exact ⟨⟨gp, yp, p2, hA.trans a, hB.trans b, hC, XY, XZ, YZ⟩, zz⟩

/-- **The normal form.**  The bases `0, 1, 2` and `8, 9, 10`, and `1 ⟂ 8`: axes along the rays 1, 0, 2 with `8 = (0,1,1)`, `9 = (1,1,-x)`, `10 = (-1,y,-xy)`, and `x, y > 0`. -/
theorem normal_form {v0 v1 v2 v8 v9 v10 : E} (n0 : v0 ≠ 0) (n1 : v1 ≠ 0) (n2 : v2 ≠ 0) (h10 : ⟪v1, v0⟫_ℝ = 0) (h12 : ⟪v1, v2⟫_ℝ = 0) (h02 : ⟪v0, v2⟫_ℝ = 0)
    (h89 : ⟪v8, v9⟫_ℝ = 0) (h8t : ⟪v8, v10⟫_ℝ = 0) (h9t : ⟪v9, v10⟫_ℝ = 0) (h18 : ⟪v1, v8⟫_ℝ = 0) (m80 : ⟪v8, v0⟫_ℝ ≠ 0) (m82 : ⟪v8, v2⟫_ℝ ≠ 0) (m91 : ⟪v9, v1⟫_ℝ ≠ 0) (m90 : ⟪v9, v0⟫_ℝ ≠ 0)
    (mt : ⟪v10, v1⟫_ℝ ≠ 0) : ∃ X Y Z x y C, Axes X Y Z x y C ∧ At X Y Z v1 1 0 0 ∧ At X Y Z v0 0 1 0 ∧ At X Y Z v2 0 0 1 ∧ At X Y Z v8 0 1 1 ∧ At X Y Z v9 1 1 (-x) ∧ At X Y Z v10 (-1) y (-(x * y)) := by
  have s0 : ⟪v0, v0⟫_ℝ ≠ 0 := fun e => n0 (inner_self_eq_zero.1 e)
  have s1 : ⟪v1, v1⟫_ℝ ≠ 0 := fun e => n1 (inner_self_eq_zero.1 e)
  have s2 : ⟪v2, v2⟫_ℝ ≠ 0 := fun e => n2 (inner_self_eq_zero.1 e)
  -- coordinates along the three axes
  have co : ∀ v : E, v = (⟪v, v1⟫_ℝ / ⟪v1, v1⟫_ℝ) • v1 + (⟪v, v0⟫_ℝ / ⟪v0, v0⟫_ℝ) • v0 + (⟪v, v2⟫_ℝ / ⟪v2, v2⟫_ℝ) • v2 := fun v => by
    refine ext_inner_right ℝ fun z => ?_
    rw [OneFailure.parseval n1 n0 n2 h10 h12 h02 v z, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    ring
  obtain ⟨b8, hb8⟩ : ∃ b, b = ⟪v8, v0⟫_ℝ / ⟪v0, v0⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨c8, hc8⟩ : ∃ b, b = ⟪v8, v2⟫_ℝ / ⟪v2, v2⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨a9, ha9⟩ : ∃ b, b = ⟪v9, v1⟫_ℝ / ⟪v1, v1⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨b9, hb9⟩ : ∃ b, b = ⟪v9, v0⟫_ℝ / ⟪v0, v0⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨c9, hc9⟩ : ∃ b, b = ⟪v9, v2⟫_ℝ / ⟪v2, v2⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ b, b = ⟪v10, v1⟫_ℝ / ⟪v1, v1⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b, b = ⟪v10, v0⟫_ℝ / ⟪v0, v0⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ b, b = ⟪v10, v2⟫_ℝ / ⟪v2, v2⟫_ℝ := ⟨_, rfl⟩
  have e8 := co v8; have e9 := co v9; have et := co v10
  rw [real_inner_comm v1 v8, h18, zero_div, zero_smul, zero_add, ← hb8, ← hc8] at e8
  rw [← ha9, ← hb9, ← hc9] at e9
  rw [← ha0, ← hb0, ← hc0] at et
  have b8n : b8 ≠ 0 := hb8 ▸ div_ne_zero m80 s0
  have c8n : c8 ≠ 0 := hc8 ▸ div_ne_zero m82 s2
  have a9n : a9 ≠ 0 := ha9 ▸ div_ne_zero m91 s1
  have b9n : b9 ≠ 0 := hb9 ▸ div_ne_zero m90 s0
  have a0n : a0 ≠ 0 := ha0 ▸ div_ne_zero mt s1
  clear hb8 hc8 ha9 hb9 hc9 ha0 hb0 hc0 co
  obtain ⟨β, hβ⟩ : ∃ β, β = b9 / b8 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -(a0 * β / a9) := ⟨_, rfl⟩
  have βn : β ≠ 0 := hβ ▸ div_ne_zero b9n b8n
  have τn : τ ≠ 0 := hτ ▸ neg_ne_zero.2 (div_ne_zero (mul_ne_zero a0n βn) a9n)
  have g9 : v9 = β • ((a9 / β) • v1 + b8 • v0 + (c9 / (c8 * β)) • c8 • v2) := by
    rw [e9, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 3
    · field_simp
    · rw [hβ]; field_simp
    · field_simp
  have gt : v10 = τ • (-((a9 / β) • v1) + (b0 / (b8 * τ)) • b8 • v0 + (c0 / (c8 * τ)) • c8 • v2) := by
    rw [et, smul_add, smul_add, smul_neg, ← neg_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 3
    · rw [hτ]; field_simp
    · field_simp
    · field_simp
  rw [e8, g9, real_inner_smul_right, mul_eq_zero, or_iff_right βn] at h89
  rw [e8, gt, real_inner_smul_right, mul_eq_zero, or_iff_right τn] at h8t
  rw [g9, gt, real_inner_smul_right, real_inner_smul_left, mul_eq_zero, or_iff_right τn, mul_eq_zero, or_iff_right βn] at h9t
  have aβ := div_ne_zero a9n βn
  have two : ∀ {u v : E} (c d : ℝ), ⟪u, v⟫_ℝ = 0 → ⟪c • u, d • v⟫_ℝ = 0 := fun c d e => by rw [real_inner_smul_left, real_inner_smul_right, e, mul_zero, mul_zero]
  obtain ⟨A, z⟩ := axes_of (smul_ne_zero aβ n1) (smul_ne_zero b8n n0) (smul_ne_zero c8n n2) (two _ _ h10) (two _ _ h12) (two _ _ h02) h89 h8t h9t
  refine ⟨_, _, _, _, _, _, A, ⟨(a9 / β)⁻¹, inv_ne_zero aβ, ?_⟩, ⟨b8⁻¹, inv_ne_zero b8n, ?_⟩, ⟨c8⁻¹, inv_ne_zero c8n, ?_⟩, ⟨1, one_ne_zero, ?_⟩, ⟨β, βn, ?_⟩, ⟨τ, τn, ?_⟩⟩
  · rw [pt, one_smul, zero_smul, zero_smul, add_zero, add_zero, inv_smul_smul₀ aβ]
  · rw [pt, one_smul, zero_smul, zero_smul, add_zero, zero_add, inv_smul_smul₀ b8n]
  · rw [pt, one_smul, zero_smul, zero_smul, add_zero, zero_add, inv_smul_smul₀ c8n]
  · rw [pt, one_smul, one_smul, one_smul, zero_smul, zero_add]; exact e8
  · rw [pt, one_smul, one_smul, neg_neg]; exact g9
  · rw [pt, neg_one_smul, ← z]; exact gt

theorem inner_of_adj {v w : V} (h : (orthGraph p).Adj v w) : ⟪p v, p w⟫_ℝ = 0 := h.2

/-- A number whose opposite is positive is not zero. -/
theorem neg_ne {s : ℝ} (h : 0 < -s) : s ≠ 0 := (neg_pos.1 h).ne

/-- The first six rays of both graphs in normal form. -/
theorem start (n0 : ∀ v, p v ≠ 0) (ln : ∀ v w, v ≠ w → ∀ r : ℝ, p w ≠ r • p v) (inj : Function.Injective r)
    (adj : ∀ q ∈ [((1 : Fin 26), (0 : Fin 26)), (1, 2), (0, 2), (8, 9), (8, 10), (9, 10), (1, 8)], (orthGraph p).Adj (r q.1) (r q.2)) :
    ∃ X Y Z x y C, Axes X Y Z x y C ∧ At X Y Z (p (r 1)) 1 0 0 ∧ At X Y Z (p (r 0)) 0 1 0 ∧ At X Y Z (p (r 2)) 0 0 1 ∧ At X Y Z (p (r 8)) 0 1 1 ∧ At X Y Z (p (r 9)) 1 1 (-x) ∧
      At X Y Z (p (r 10)) (-1) y (-(x * y)) := by
  have z : ∀ i j, (i, j) ∈ [((1 : Fin 26), (0 : Fin 26)), (1, 2), (0, 2), (8, 9), (8, 10), (9, 10), (1, 8)] → ⟪p (r i), p (r j)⟫_ℝ = 0 := fun i j m => inner_of_adj (adj (i, j) m)
  -- two rays at right angles to `a` and `b`, and to each other: the third of the base is the only common normal
  have no : ∀ i a b c, ⟪p (r i), p (r a)⟫_ℝ = 0 → ⟪p (r i), p (r b)⟫_ℝ = 0 → ⟪p (r c), p (r a)⟫_ℝ = 0 → ⟪p (r c), p (r b)⟫_ℝ = 0 → a ≠ b → i ≠ c → False := fun i a b c h1 h2 h3 h4 ab ic => by
    obtain ⟨s, e⟩ := parallel (indep n0 ln (inj.ne ab)) (n0 _) h1 h2 h3 h4
    exact ln _ _ (inj.ne ic.symm) s e
  have sw : ∀ {i j}, ⟪p (r i), p (r j)⟫_ℝ = 0 → ⟪p (r j), p (r i)⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have a10 := z 1 0 (by decide); have a12 := z 1 2 (by decide); have a02 := z 0 2 (by decide); have a89 := z 8 9 (by decide); have a8t := z 8 10 (by decide); have a9t := z 9 10 (by decide); have a18 := z 1 8 (by decide)
  exact normal_form (n0 _) (n0 _) (n0 _) a10 a12 a02 a89 a8t a9t a18 (fun e => no 8 1 0 2 (sw a18) e (sw a12) (sw a02) (by decide) (by decide)) (fun e => no 8 1 2 0 (sw a18) e (sw a10) a02 (by decide) (by decide))
    (fun e => no 1 8 9 10 a18 (sw e) (sw a8t) (sw a9t) (by decide) (by decide)) (fun e => no 1 8 0 9 a18 a10 (sw a89) e (by decide) (by decide)) (fun e => no 1 8 10 9 a18 (sw e) (sw a89) a9t (by decide) (by decide))

/-- **The first graph has no real placement**: no real rays (nonzero, on different lines) have the right angles listed in `first`. -/
theorem no_first (n0 : ∀ v, p v ≠ 0) (ln : ∀ v w, v ≠ w → ∀ r : ℝ, p w ≠ r • p v) (h : HasGraph (orthGraph p) r first) : False := by
  obtain ⟨inj, adj⟩ := h
  have z : ∀ i j, (i, j) ∈ [(1, 0), (1, 2), (0, 2), (8, 9), (8, 10), (9, 10), (1, 8)] ++ first → ⟪p (r i), p (r j)⟫_ℝ = 0 := fun i j m => inner_of_adj (adj (i, j) m)
  have li : ∀ i j, i ≠ j → LinearIndependent ℝ ![p (r i), p (r j)] := fun i j k => indep n0 ln (inj.ne k)
  obtain ⟨X, Y, Z, x, y, C, A, h1, h0, h2, h8, h9, h10⟩ := start n0 ln inj fun q m => adj q (List.mem_append_left _ m)
  have xp := A.xpos; have yp := A.ypos
  have h3 : At X Y Z (p (r 3)) (-1) 0 (-(y*(x+1))) := A.step _ _ _ h0 h9 (n0 _) (li 0 9 (by decide)) (z 3 0 (by decide)) (z 3 9 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have h4 : At X Y Z (p (r 4)) (-1) 0 x := A.step _ _ _ h0 h3 (n0 _) (li 0 3 (by decide)) (z 4 0 (by decide)) (z 4 3 (by decide)) (Or.inr (Or.inr ((by positivity : (0:ℝ) < x).ne'))) (by ring) (by ring)
  have h24 : At X Y Z (p (r 24)) 1 ((x+1)*(y+1)) (y*(x+1)) := A.step _ _ _ h10 h4 (n0 _) (li 10 4 (by decide)) (z 24 10 (by decide)) (z 24 4 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have h23 : At X Y Z (p (r 23)) (-(y+1)) y 0 := A.step _ _ _ h2 h24 (n0 _) (li 2 24 (by decide)) (z 23 2 (by decide)) (z 23 24 (by decide)) (Or.inr (Or.inl ((by positivity : (0:ℝ) < y).ne'))) (by ring) (by ring)
  have h25 : At X Y Z (p (r 25)) (-y) (-(y*(x+1)*(y+1))) (x*((x+1)*(y+1)^2+y)) := A.step _ _ _ h24 h23 (n0 _) (li 24 23 (by decide)) (z 25 24 (by decide)) (z 25 23 (by decide)) (Or.inr (Or.inr ((by positivity : (0:ℝ) < (x*((x+1)*(y+1)^2+y))).ne'))) (by ring) (by ring)
  have h7 : At X Y Z (p (r 7)) ((x+1)*(y+1)^2+y) 0 (y^2*(x+1)) := A.step _ _ _ h0 h25 (n0 _) (li 0 25 (by decide)) (z 7 0 (by decide)) (z 7 25 (by decide)) (Or.inl ((by positivity : (0:ℝ) < ((x+1)*(y+1)^2+y)).ne')) (by ring) (by ring)
  have h22 : At X Y Z (p (r 22)) (x*y+x+2*y+1) (-(y*(x+1)^2*(y+1)^2)) (-(y^2*(x+1)*(x*y+x+y))) := A.step _ _ _ h9 h25 (n0 _) (li 9 25 (by decide)) (z 22 9 (by decide)) (z 22 25 (by decide)) (Or.inl ((by positivity : (0:ℝ) < (x*y+x+2*y+1)).ne')) (by ring) (by ring)
  have h5 : At X Y Z (p (r 5)) y (-(x*(x+1)*(y+1)^2)+y) (-(x*((x+1)*(y+1)^2+y))) := A.step _ _ _ h10 h7 (n0 _) (li 10 7 (by decide)) (z 5 10 (by decide)) (z 5 7 (by decide)) (Or.inl ((by positivity : (0:ℝ) < y).ne')) (by ring) (by ring)
  have h20 : At X Y Z (p (r 20)) ((x+1)*(y+1)^2) (x*y+x+2*y+1) 0 := A.step _ _ _ h2 h22 (n0 _) (li 2 22 (by decide)) (z 20 2 (by decide)) (z 20 22 (by decide)) (Or.inl ((by positivity : (0:ℝ) < ((x+1)*(y+1)^2)).ne')) (by ring) (by ring)
  have h21 : At X Y Z (p (r 21)) (-(x*y+x+2*y+1)) (y*(x+1)^2*(y+1)^2) (-(y*(x+1)*(x*y+x+2*y+1))) := A.step _ _ _ h4 h20 (n0 _) (li 4 20 (by decide)) (z 21 4 (by decide)) (z 21 20 (by decide)) (Or.inr (Or.inl ((by positivity : (0:ℝ) < (y*(x+1)^2*(y+1)^2)).ne'))) (by ring) (by ring)
  have h6 : At X Y Z (p (r 6)) (-(y*(x*y+x+2*y+1))) (y^2*(x+1)^2*(y+1)^2) (x*(x*y+x+2*y+1)*((x+1)*(y+1)^2+y)) := A.step _ _ _ h7 h20 (n0 _) (li 7 20 (by decide)) (z 6 7 (by decide)) (z 6 20 (by decide)) (Or.inr (Or.inl ((by positivity : (0:ℝ) < (y^2*(x+1)^2*(y+1)^2)).ne'))) (by ring) (by ring)
  have e21_22 := A.zero h21 h22 (z 21 22 (by decide))
  have e6_5 := A.zero h6 h5 (z 6 5 (by decide))
  have : 0 < x ^ 2 * (x + 1) * (y + 1) * ((x + 1) * (y + 1) ^ 2 + y) ^ 3 := by positivity
  exact this.ne' (by linear_combination x * y * e21_22 - (2 * y + 1) * (x + 1) * e6_5)

/-- **The second graph has no real placement**: no real rays (nonzero, on different lines) have the right angles listed in `second`. -/
theorem no_second (n0 : ∀ v, p v ≠ 0) (ln : ∀ v w, v ≠ w → ∀ r : ℝ, p w ≠ r • p v) (h : HasGraph (orthGraph p) r second) : False := by
  obtain ⟨inj, adj⟩ := h
  have z : ∀ i j, (i, j) ∈ [(1, 0), (1, 2), (0, 2), (8, 9), (8, 10), (9, 10), (1, 8)] ++ second → ⟪p (r i), p (r j)⟫_ℝ = 0 := fun i j m => inner_of_adj (adj (i, j) m)
  have li : ∀ i j, i ≠ j → LinearIndependent ℝ ![p (r i), p (r j)] := fun i j k => indep n0 ln (inj.ne k)
  obtain ⟨X, Y, Z, x, y, C, A, h1, h0, h2, h8, h9, h10⟩ := start n0 ln inj fun q m => adj q (List.mem_append_left _ m)
  have xp := A.xpos; have yp := A.ypos
  have h3 : At X Y Z (p (r 3)) (-1) 0 (-(y*(x+1))) := A.step _ _ _ h0 h9 (n0 _) (li 0 9 (by decide)) (z 3 0 (by decide)) (z 3 9 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have h4 : At X Y Z (p (r 4)) (-1) 0 x := A.step _ _ _ h0 h3 (n0 _) (li 0 3 (by decide)) (z 4 0 (by decide)) (z 4 3 (by decide)) (Or.inr (Or.inr ((by positivity : (0:ℝ) < x).ne'))) (by ring) (by ring)
  have h21 : At X Y Z (p (r 21)) 1 ((x+1)*(y+1)) (y*(x+1)) := A.step _ _ _ h10 h4 (n0 _) (li 10 4 (by decide)) (z 21 10 (by decide)) (z 21 4 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have h20 : At X Y Z (p (r 20)) (-(y+1)) y 0 := A.step _ _ _ h2 h21 (n0 _) (li 2 21 (by decide)) (z 20 2 (by decide)) (z 20 21 (by decide)) (Or.inr (Or.inl ((by positivity : (0:ℝ) < y).ne'))) (by ring) (by ring)
  have h5 : At X Y Z (p (r 5)) (-1) (-((x+1)*(y+1))) (x*(x+1)*(y+1)) := A.step _ _ _ h8 h20 (n0 _) (li 8 20 (by decide)) (z 5 8 (by decide)) (z 5 20 (by decide)) (Or.inr (Or.inr ((by positivity : (0:ℝ) < (x*(x+1)*(y+1))).ne'))) (by ring) (by ring)
  have h7 : At X Y Z (p (r 7)) (y+1) 0 y := A.step _ _ _ h0 h5 (n0 _) (li 0 5 (by decide)) (z 7 0 (by decide)) (z 7 5 (by decide)) (Or.inl ((by positivity : (0:ℝ) < (y+1)).ne')) (by ring) (by ring)
  have h25 : At X Y Z (p (r 25)) 1 (-((x+1)*(x*y+x+y))) (-(x*(x+1)*(y+1))) := A.step _ _ _ h9 h7 (n0 _) (li 9 7 (by decide)) (z 25 9 (by decide)) (z 25 7 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have h23 : At X Y Z (p (r 23)) (x*y+x+y) y 0 := A.step _ _ _ h2 h25 (n0 _) (li 2 25 (by decide)) (z 23 2 (by decide)) (z 23 25 (by decide)) (Or.inr (Or.inl ((by positivity : (0:ℝ) < y).ne'))) (by ring) (by ring)
  have h24 : At X Y Z (p (r 24)) 1 (-y) (y*(x+1)) := A.step _ _ _ h4 h25 (n0 _) (li 4 25 (by decide)) (z 24 4 (by decide)) (z 24 25 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have e24_23 := A.zero h24 h23 (z 24 23 (by decide))
  have : 0 < x ^ 2 * y * (x * y + x + 2 * y + 1) := by positivity
  exact this.ne' (by linear_combination e24_23)

end ThirtyContacts
