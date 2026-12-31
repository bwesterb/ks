import SignedOrders.Rules

/-!
# Octants, relations, normals and sides
-/

open scoped InnerProductSpace
open TriangleRules

namespace SignedOrders

variable {b : Frame} {x y : E} {c d : Fin 4}

theorem sgn_sq (c : Fin 4) (a : Fin 3) : sgn c a = 1 ∨ sgn c a = -1 := by revert c a; decide

theorem InOctant.interior (h : InOctant b x c) : Interior b x := fun a k => by
  obtain ⟨s, h⟩ := h; have := h a; rw [k] at this; simp at this

/-- The sign of a product of two coordinates. -/
theorem InOctant.prod (h : InOctant b x c) (a a' : Fin 3) : 0 < (sgn c a * sgn c a' : ℤ) * (co b x a * co b x a') := by
  obtain ⟨s, h⟩ := h
  have p := mul_pos (h a) (h a')
  have e : s * (sgn c a * co b x a) * (s * (sgn c a' * co b x a')) = s ^ 2 * ((sgn c a * sgn c a' : ℤ) * (co b x a * co b x a')) := by push_cast; ring
  rw [e] at p
  exact pos_of_mul_pos_right p (sq_nonneg s)

theorem prod_sign {p q : ℝ} {m n : ℤ} (hm : 0 < m * p) (hn : 0 < n * q) (e : m * n = -1) : p * q < 0 := by
  have h := mul_pos hm hn
  have : (m : ℝ) * p * (n * q) = (m * n : ℤ) * (p * q) := by push_cast; ring
  rw [this, e] at h; push_cast at h; linarith

/-- **The exceptional coordinate from the octants.** -/
theorem exc_of (hx : InOctant b x c) (hy : InOctant b y d) {i : Fin 3} (e : i.val + 1 = c.val ^^^ d.val) : Exc b i x y := by
  have key : ∀ (c d : Fin 4) (i : Fin 3), i.val + 1 = c.val ^^^ d.val → sgn c i * sgn c (i + 1) * (sgn d i * sgn d (i + 1)) = -1 ∧ sgn c i * sgn c (i + 2) * (sgn d i * sgn d (i + 2)) = -1 := by decide
  obtain ⟨k1, k2⟩ := key c d i e
  constructor
  · have := prod_sign (hx.prod i (i + 1)) (hy.prod i (i + 1)) k1; linarith
  · have := prod_sign (hx.prod i (i + 2)) (hy.prod i (i + 2)) k2; linarith

theorem no_three {p q r : ℝ} (h1 : p * q < 0) (h2 : p * r < 0) (h3 : q * r < 0) : False := by
  have h := mul_pos_of_neg_of_neg h1 h2
  have e : p * q * (p * r) = p ^ 2 * (q * r) := by ring
  rw [e] at h
  have := pos_of_mul_pos_right h (sq_nonneg p); linarith

theorem exc_unique {i i' : Fin 3} (h : Exc b i x y) (h' : Exc b i' x y) : i' = i := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  rcases three i i' with rfl | rfl | rfl
  · rfl
  · rw [show i + 1 + 1 = i + 2 by omega] at h3; exact (no_three h1 h2 h3).elim
  · rw [show i + 2 + 2 = i + 1 by omega] at h4; exact (no_three h2 h1 h4).elim

theorem octant_exists (h : Interior b x) : ∃! c, InOctant b x c := by
  have un : ∀ c d : Fin 4, InOctant b x c → InOctant b x d → c = d := fun c d h1 h2 => by
    have key : ∀ c d : Fin 4, (∀ a a' : Fin 3, sgn c a * sgn c a' = sgn d a * sgn d a') → c = d := by decide
    refine key c d fun a a' => ?_
    have p := h1.prod a a'; have q := h2.prod a a'
    have s : ∀ c : Fin 4, sgn c a * sgn c a' = 1 ∨ sgn c a * sgn c a' = -1 := fun c => by rcases sgn_sq c a with e | e <;> rcases sgn_sq c a' with f | f <;> rw [e, f] <;> simp
    rcases s c with e | e <;> rcases s d with f | f <;> rw [e] at p ⊢ <;> rw [f] at q ⊢ <;> push_cast at p q <;> linarith
  have ex : ∃ c, InOctant b x c := by
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have mk : ∀ (c : Fin 4) (s : ℝ), 0 < s * (sgn c 0 * co b x 0) → 0 < s * (sgn c 1 * co b x 1) → 0 < s * (sgn c 2 * co b x 2) → ∃ c, InOctant b x c := fun c s k0 k1 k2 => ⟨c, s, fun a => by fin_cases a <;> assumption⟩
    rcases lt_or_gt_of_ne h0 with k0 | k0 <;> rcases lt_or_gt_of_ne h1 with k1 | k1 <;> rcases lt_or_gt_of_ne h2 with k2 | k2
    · apply mk 0 (-1) <;> simp [sgn] <;> linarith
    · apply mk 3 (-1) <;> simp [sgn] <;> linarith
    · apply mk 2 (-1) <;> simp [sgn] <;> linarith
    · apply mk 1 1 <;> simp [sgn] <;> linarith
    · apply mk 1 (-1) <;> simp [sgn] <;> linarith
    · apply mk 2 1 <;> simp [sgn] <;> linarith
    · apply mk 3 1 <;> simp [sgn] <;> linarith
    · apply mk 0 1 <;> simp [sgn] <;> linarith
  obtain ⟨c, hc⟩ := ex
  exact ⟨c, hc, fun d hd => un d c hd hc⟩

/-- Rays of the same octant are not perpendicular. -/
theorem not_perp (hx : InOctant b x c) (hy : InOctant b y c) : ⟪x, y⟫_ℝ ≠ 0 := by
  obtain ⟨s, h⟩ := hx; obtain ⟨t, k⟩ := hy
  have p : ∀ a, 0 < s * t * (co b x a * co b y a) := fun a => by
    have := mul_pos (h a) (k a)
    rcases sgn_sq c a with e | e <;> rw [e] at this <;> push_cast at this <;> linarith
  intro o; rw [inner_co b] at o
  have := p 0; have := p 1; have := p 2
  have : s * t * (co b x 0 * co b y 0 + co b x 1 * co b y 1 + co b x 2 * co b y 2) = 0 := by rw [o, mul_zero]
  linarith

theorem octantRule : OctantRule := by
  refine ⟨fun b v h => octant_exists h, fun b x y c d hx hy => ⟨hx.interior, hy.interior, fun o => ?_⟩⟩
  have ne : c ≠ d := fun e => by subst e; exact not_perp hx hy o
  obtain ⟨i, e⟩ : ∃ i : Fin 3, i.val + 1 = c.val ^^^ d.val := by clear hx hy; revert c d; decide
  exact ⟨ne, i, e, fun i' => ⟨exc_unique (exc_of hx hy e), fun k => k ▸ exc_of hx hy e⟩⟩

theorem excOf_spec {i : Fin 3} (h : excOf c d = some i) : i.val + 1 = c.val ^^^ d.val := by revert c d i; decide

/-- The sign `σ_a` from the octant. -/
theorem sg_eq (h : InOctant b x c) (a : Fin 3) : sg b a x = ((sgn c (a + 1) * sgn c (a + 2) : ℤ) : ℝ) := by
  have p := h.prod (a + 1) (a + 2)
  have s : sgn c (a + 1) * sgn c (a + 2) = 1 ∨ sgn c (a + 1) * sgn c (a + 2) = -1 := by rcases sgn_sq c (a + 1) with e | e <;> rcases sgn_sq c (a + 2) with f | f <;> rw [e, f] <;> simp
  rw [sg]
  rcases s with e | e <;> rw [e] at p ⊢ <;> push_cast at p ⊢
  · rw [sign_pos (by linarith)]; simp
  · rw [sign_neg (by linarith)]; simp

theorem rule2 : Rule2 := fun b a x y c d hx hy => by
  have key : ∀ (c d : Fin 4) (a : Fin 3), (sgn c (a + 1) * sgn c (a + 2) = 1 ∨ sgn c (a + 1) * sgn c (a + 2) = -1) ∧
      sgn d (a + 1) * sgn d (a + 2) = if c.val ^^^ d.val = 0 ∨ c.val ^^^ d.val = a.val + 1 then sgn c (a + 1) * sgn c (a + 2) else -(sgn c (a + 1) * sgn c (a + 2)) := by decide
  obtain ⟨k1, k2⟩ := key c d a
  rw [vv, vv, sg_eq hx, sg_eq hy, k2]
  split_ifs <;> rcases k1 with k1 | k1 <;> rw [k1] <;> push_cast <;> constructor <;> intro h <;> linarith

/-! ### Normals and sides -/

/-- `v_a(x) = v_a(y)` in coordinates: the two projections are on the same line or at a right angle. -/
theorem vv_iff (hx : Interior b x) (hy : Interior b y) (a : Fin 3) :
    vv b a x = vv b a y ↔ co b x (a + 1) * co b y (a + 2) = co b x (a + 2) * co b y (a + 1) ∨ co b x (a + 1) * co b y (a + 1) + co b x (a + 2) * co b y (a + 2) = 0 := by
  have x1 := hx (a + 1); have x2 := hx (a + 2); have y1 := hy (a + 1); have y2 := hy (a + 2)
  simp only [vv, sg, l]
  generalize co b x (a + 1) = p at *; generalize co b x (a + 2) = q at *; generalize co b y (a + 1) = r at *; generalize co b y (a + 2) = s at *
  have P : ∀ {p q : ℝ}, q ≠ 0 → p * q = p / q * q ^ 2 := fun {p q} h => by field_simp
  have S : ∀ {p q : ℝ}, p ≠ 0 → q ≠ 0 → (SignType.sign (p * q) : SignType) = SignType.sign (p / q) := fun {p q} _ h => by rw [P h, sign_mul, sign_pos (by positivity : 0 < q ^ 2), mul_one]
  rw [S x1 x2, S y1 y2]
  have e1 : p * s = q * r ↔ p / q = r / s := by rw [div_eq_div_iff x2 y2, mul_comm q r]
  have e2 : p * r + q * s = 0 ↔ p / q * (r / s) = -1 := by
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero x2 y2)]; constructor <;> intro h <;> linarith
  rw [e1, e2]
  have m0 := div_ne_zero x1 x2; have n0 := div_ne_zero y1 y2
  generalize p / q = m at *; generalize r / s = n at *
  have inj : ∀ {u v : ℝ}, u ≠ 0 → v ≠ 0 → (Real.log |u| = Real.log |v| ↔ |u| = |v|) := fun {u v} hu hv => ⟨fun h => Real.log_injOn_pos (abs_pos.2 hu) (abs_pos.2 hv) h, fun h => by rw [h]⟩
  have inv : ∀ {u v : ℝ}, u ≠ 0 → v ≠ 0 → (Real.log |u| = -Real.log |v| ↔ |u| * |v| = 1) := fun {u v} hu hv => by
    rw [← Real.log_inv, ← abs_inv, inj hu (inv_ne_zero hv), abs_inv, ← mul_eq_one_iff_eq_inv₀ (abs_ne_zero.2 hv)]
  rcases lt_or_gt_of_ne m0 with hm | hm <;> rcases lt_or_gt_of_ne n0 with hn | hn
  · have := mul_pos_of_neg_of_neg hm hn
    simp only [sign_neg hm, sign_neg hn, SignType.coe_neg_one, neg_mul, one_mul, neg_inj]
    rw [inj m0 n0, abs_of_neg hm, abs_of_neg hn, neg_inj]; exact ⟨Or.inl, fun k => k.resolve_right (by linarith)⟩
  · have := inv m0 n0
    simp only [sign_neg hm, sign_pos hn, SignType.coe_neg_one, SignType.coe_one, neg_mul, one_mul]
    rw [neg_eq_iff_eq_neg, this, abs_of_neg hm, abs_of_pos hn]
    exact ⟨fun k => Or.inr (by linarith), fun k => k.elim (fun k => by linarith) fun k => by linarith⟩
  · have := inv m0 n0
    simp only [sign_pos hm, sign_neg hn, SignType.coe_neg_one, SignType.coe_one, neg_mul, one_mul]
    rw [this, abs_of_pos hm, abs_of_neg hn]
    exact ⟨fun k => Or.inr (by linarith), fun k => k.elim (fun k => by linarith) fun k => by linarith⟩
  · have := mul_pos hm hn
    simp only [sign_pos hm, sign_pos hn, SignType.coe_one, one_mul]
    rw [inj m0 n0, abs_of_pos hm, abs_of_pos hn]; exact ⟨Or.inl, fun k => k.resolve_right (by linarith)⟩

theorem co_ext {v w : E} (h : ∀ a, co b v a = co b w a) : v = w := b.repr.injective (by ext a; simpa [co, b.repr_apply_apply] using h a)

/-- A normal in the plane is a multiple of the turned projection. -/
theorem normal_co {n : E} {a : Fin 3} (n0 : n ≠ 0) (na : co b n a = 0) (hx : Interior b x) (o : ⟪n, x⟫_ℝ = 0) : ∃ r : ℝ, r ≠ 0 ∧ co b n (a + 1) = r * co b x (a + 2) ∧ co b n (a + 2) = -(r * co b x (a + 1)) := by
  rw [inner_cyc b a, na, zero_mul, zero_add] at o
  have x1 := hx (a + 1); have x2 := hx (a + 2)
  refine ⟨co b n (a + 1) / co b x (a + 2), ?_, by field_simp, by field_simp; linarith⟩
  intro k
  have k1 : co b n (a + 1) = 0 := by simpa [x2] using k
  have k2 : co b n (a + 2) = 0 := by rw [k1] at o; simpa [x2] using o
  refine n0 (co_ext (b := b) fun c => ?_)
  rcases three a c with rfl | rfl | rfl <;> simp [*, co] <;> simpa [co] using by assumption

theorem normalRule : NormalRule := fun b a x y n m X Y n0 m0 na ma nx my => by
  obtain ⟨r, r0, r1, r2⟩ := normal_co n0 na X nx; obtain ⟨s, s0, s1, s2⟩ := normal_co m0 ma Y my
  rw [vv_iff X Y]
  refine or_congr ⟨fun h => ?_, fun ⟨t, h⟩ => ?_⟩ ?_
  · refine ⟨s * co b y (a + 2) / (r * co b x (a + 2)), co_ext (b := b) fun c => ?_⟩
    have sm : ∀ (t : ℝ) (c), co b (t • n) c = t * co b n c := fun t c => real_inner_smul_right _ _ _
    have x2 := X (a + 2)
    rw [sm]
    rcases three a c with rfl | rfl | rfl
    · rw [na, ma, mul_zero]
    · rw [r1, s1]; field_simp
    · rw [r2, s2]; field_simp; linarith
  · have sm : ∀ c, co b m c = t * co b n c := fun c => by rw [h]; exact real_inner_smul_right _ _ _
    have h1 := sm (a + 1); have h2 := sm (a + 2)
    rw [r1, s1] at h1; rw [r2, s2] at h2
    have : s * (co b x (a + 1) * co b y (a + 2) - co b x (a + 2) * co b y (a + 1)) = 0 := by linear_combination co b x (a + 1) * h1 + co b x (a + 2) * h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left s0)
  · rw [inner_cyc b a n m, na, r1, r2, s1, s2]
    have e : 0 * co b m a + r * co b x (a + 2) * (s * co b y (a + 2)) + -(r * co b x (a + 1)) * -(s * co b y (a + 1)) = r * s * (co b x (a + 1) * co b y (a + 1) + co b x (a + 2) * co b y (a + 2)) := by ring
    rw [e]; simp [r0, s0]

theorem sideRule : SideRule := fun b a x y n X Y n0 na nx ny o => by
  have rel := (normalRule b a x y n n X Y n0 n0 na na nx ny).2 (Or.inl ⟨1, (one_smul _ _).symm⟩)
  refine ⟨?_, rel⟩
  obtain ⟨r, r0, r1, r2⟩ := normal_co n0 na X nx
  rw [inner_cyc b a, na, zero_mul, zero_add, r1, r2] at ny
  have x1 := X (a + 1); have x2 := X (a + 2); have y1 := Y (a + 1); have y2 := Y (a + 2)
  have e : co b x (a + 2) * co b y (a + 1) = co b x (a + 1) * co b y (a + 2) := by
    have : r * (co b x (a + 2) * co b y (a + 1) - co b x (a + 1) * co b y (a + 2)) = 0 := by linear_combination ny
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left r0)
  rw [inner_cyc b a] at o
  have pos : 0 < (co b x (a + 1) * co b y (a + 1)) * (co b x (a + 2) * co b y (a + 2)) := by
    have : (co b x (a + 1) * co b y (a + 1)) * (co b x (a + 2) * co b y (a + 2)) = (co b x (a + 1) * co b y (a + 2)) ^ 2 := by linear_combination co b x (a + 1) * co b y (a + 2) * e
    rw [this]; positivity
  have q1 := mul_ne_zero x1 y1; have q2 := mul_ne_zero x2 y2
  have o' : co b x a * co b y a = -(co b x (a + 1) * co b y (a + 1) + co b x (a + 2) * co b y (a + 2)) := by linarith
  rw [Exc, o']
  constructor
  · have := sq_pos_of_ne_zero q1; nlinarith
  · have := sq_pos_of_ne_zero q2; nlinarith

end SignedOrders
