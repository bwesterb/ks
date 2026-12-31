import StrongLinks.Table

/-!
# 056bp29, section 4: the two patterns are rigid

READ THIS.  `placed`: real rays with exactly the right angles of pattern A or B are, up to an orthogonal map, the 24 rays of `coord`, in integer coordinates along axes with squared lengths 1, 2, 2 (A) and
2, 2, 1 (B).  Nothing is assumed.  The first part of each proof is that of the text (letters `a b c d`, `H P Q`); the signs of `a`, `b` go into the axes.  Written by `search/gen_rigid.py`.
-/

open scoped InnerProductSpace
open TriangleRules ThirtyContacts Finset SevenAndThree

namespace StrongLinks

variable {V : Type} {x : V → E}

/-- The ray `3 i + a` is `e i a`. -/
def ray (x : V → E) (e : Fin 8 → Fin 3 → V) (n : Fin 24) : E := x (e ⟨n.val / 3, by omega⟩ ⟨n.val % 3, by omega⟩)

/-- The right angles of a table, for numbered rays. -/
def edge8 (T : Table 8) (n k : Fin 24) : Bool :=
  let i : Fin 8 := ⟨n.val / 3, by omega⟩
  let j : Fin 8 := ⟨k.val / 3, by omega⟩
  let a : Fin 3 := ⟨n.val % 3, by omega⟩
  let b : Fin 3 := ⟨k.val % 3, by omega⟩
  if i = j then decide (a ≠ b) else decide (T i j = some a) && decide (T j i = some b)

theorem ray_edge (hx : RealRays x) {e : Fin 8 → Fin 3 → V} {T : Table 8} (ex : Exactly x e T) (n k : Fin 24) : ⟪ray x e n, ray x e k⟫_ℝ = 0 ↔ edge8 T n k = true := by
  unfold ray edge8
  dsimp only
  split_ifs with h
  · rw [decide_eq_true_eq, h]
    refine ⟨fun z ab => ?_, fun ab => ex.base _ _ _ ab⟩
    rw [ab] at z; exact hx.1 _ (inner_self_eq_zero.1 z)
  · rw [ex.contact _ _ h, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

theorem ray_li (hx : RealRays x) {e : Fin 8 → Fin 3 → V} {T : Table 8} (ex : Exactly x e T) (n k : Fin 24) (h : n ≠ k) : LinearIndependent ℝ ![ray x e n, ray x e k] := by
  refine indep hx.1 hx.2 fun q => h ?_
  obtain ⟨h1, h2⟩ := ex.disjoint _ _ _ _ q
  have h1 := congrArg Fin.val h1; have h2 := congrArg Fin.val h2
  dsimp only at h1 h2
  exact Fin.ext (by omega)

/-- Coordinates of any vector along three orthogonal axes. -/
theorem at_axes {u0 u1 u2 : E} (n0 : u0 ≠ 0) (n1 : u1 ≠ 0) (n2 : u2 ≠ 0) (h01 : ⟪u0, u1⟫_ℝ = 0) (h02 : ⟪u0, u2⟫_ℝ = 0) (h12 : ⟪u1, u2⟫_ℝ = 0) :
    ∃ X Y Z, Axes X Y Z 1 (1 / 2) 1 ∧ At X Y Z u0 1 0 0 ∧ At X Y Z u1 0 1 0 ∧ At X Y Z u2 0 0 1 ∧
      ∀ v : E, ∃ p q r, (p = 0 ↔ ⟪v, u0⟫_ℝ = 0) ∧ (q = 0 ↔ ⟪v, u1⟫_ℝ = 0) ∧ (r = 0 ↔ ⟪v, u2⟫_ℝ = 0) ∧ At X Y Z v p q r := by
  have m0 := norm_ne_zero_iff.2 n0; have m1 := norm_ne_zero_iff.2 n1; have m2 := norm_ne_zero_iff.2 n2
  have sq : ∀ {u : E}, ‖u‖ ≠ 0 → ⟪‖u‖⁻¹ • u, ‖u‖⁻¹ • u⟫_ℝ = 1 := fun {u} h => by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have zr : ∀ {u v : E}, ⟪u, v⟫_ℝ = 0 → ⟪‖u‖⁻¹ • u, ‖v‖⁻¹ • v⟫_ℝ = 0 := fun h => by rw [real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]
  refine ⟨‖u0‖⁻¹ • u0, ‖u1‖⁻¹ • u1, ‖u2‖⁻¹ • u2, ⟨by norm_num, by norm_num, by norm_num, by rw [sq m0]; norm_num, by rw [sq m1]; norm_num, sq m2, zr h01, zr h02, zr h12⟩,
    ⟨‖u0‖, m0, ?_⟩, ⟨‖u1‖, m1, ?_⟩, ⟨‖u2‖, m2, ?_⟩, fun v => ⟨⟪v, u0⟫_ℝ / ‖u0‖, ⟪v, u1⟫_ℝ / ‖u1‖, ⟪v, u2⟫_ℝ / ‖u2‖, by simp [m0], by simp [m1], by simp [m2], 1, one_ne_zero, ?_⟩⟩
  · rw [pt, one_smul, zero_smul, zero_smul, add_zero, add_zero, smul_inv_smul₀ m0]
  · rw [pt, one_smul, zero_smul, zero_smul, add_zero, zero_add, smul_inv_smul₀ m1]
  · rw [pt, one_smul, zero_smul, zero_smul, zero_add, zero_add, smul_inv_smul₀ m2]
  · refine ext_inner_right ℝ fun z => ?_
    rw [OneFailure.parseval n0 n1 n2 h01 h02 h12 v z, one_smul, pt, inner_add_left, inner_add_left]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp

/-- Another scale of the coordinates. -/
theorem at_scale {X Y Z v : E} {a b c : ℝ} (h : At X Y Z v a b c) {k : ℝ} (k0 : k ≠ 0) {a' b' c' : ℝ} (e1 : a = k * a') (e2 : b = k * b') (e3 : c = k * c') : At X Y Z v a' b' c' := by
  obtain ⟨r, r0, rfl⟩ := h
  exact ⟨r * k, mul_ne_zero r0 k0, by rw [e1, e2, e3, pt, pt]; module⟩

/-- Other axes on the same lines. -/
theorem at_axis {X Y Z v : E} {a b c : ℝ} (h : At X Y Z v a b c) {α β γ k : ℝ} (k0 : k ≠ 0) {a' b' c' : ℝ} (e1 : a = k * (α * a')) (e2 : b = k * (β * b')) (e3 : c = k * (γ * c')) :
    At (α • X) (β • Y) (γ • Z) v a' b' c' := by
  obtain ⟨r, r0, rfl⟩ := h
  exact ⟨r * k, mul_ne_zero r0 k0, by rw [e1, e2, e3, pt, pt]; module⟩

/-- The axes with squared lengths `α²`, `β²`, `γ²`. -/
theorem axes_scale {X Y Z : E} (A : Axes X Y Z 1 (1 / 2) 1) {α β γ s t C : ℝ} (s0 : 0 < s) (t0 : 0 < t) (C0 : 0 < C) (h1 : α ^ 2 = s * t * (1 + s) * C) (h2 : β ^ 2 = s * C) (h3 : γ ^ 2 = C) :
    Axes (α • X) (β • Y) (γ • Z) s t C := by
  have a := A.XX; have b := A.YY; have c := A.ZZ
  refine ⟨s0, t0, C0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [real_inner_smul_left, real_inner_smul_right]
  · rw [a, ← h1]; ring
  · rw [b, ← h2]; ring
  · rw [c, ← h3]; ring
  · rw [A.XY]; ring
  · rw [A.XZ]; ring
  · rw [A.YZ]; ring

/-- Integer coordinates in the form of `Placed`. -/
theorem to_ray {X : Fin 3 → E} {v : E} {p : Fin 3 → ℤ} {a b c : ℝ} (h : At (X 0) (X 1) (X 2) v a b c) (e1 : (p 0 : ℝ) = a) (e2 : (p 1 : ℝ) = b) (e3 : (p 2 : ℝ) = c) :
    ∃ r : ℝ, r ≠ 0 ∧ v = r • ∑ k, (p k : ℝ) • X k := by
  obtain ⟨r, r0, h⟩ := h
  exact ⟨r, r0, by rw [h, Fin.sum_univ_three, e1, e2, e3, pt]⟩

theorem plane0 {X Y Z v : E} {p q r : ℝ} (h : At X Y Z v p q r) (p0 : p = 0) (q0 : q ≠ 0) (r0 : r ≠ 0) : ∃ a, a ≠ 0 ∧ At X Y Z v 0 1 a :=
  ⟨r / q, div_ne_zero r0 q0, at_scale h q0 (by rw [p0]; ring) (by ring) (by field_simp)⟩
theorem plane1 {X Y Z v : E} {p q r : ℝ} (h : At X Y Z v p q r) (p0 : p ≠ 0) (q0 : q = 0) (r0 : r ≠ 0) : ∃ a, a ≠ 0 ∧ At X Y Z v a 0 1 :=
  ⟨p / r, div_ne_zero p0 r0, at_scale h r0 (by field_simp) (by rw [q0]; ring) (by ring)⟩
theorem plane2 {X Y Z v : E} {p q r : ℝ} (h : At X Y Z v p q r) (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r = 0) : ∃ a, a ≠ 0 ∧ At X Y Z v 1 a 0 :=
  ⟨q / p, div_ne_zero q0 p0, at_scale h p0 (by ring) (by field_simp) (by rw [r0]; ring)⟩

set_option maxHeartbeats 2000000 in
/-- **Pattern A.** -/
theorem placed_A (hx : RealRays x) {e' : Fin 8 → Fin 3 → V} (ex : Exactly x e' (pattern 0)) : ∃ X C, Placed 0 x e' X C := by
  have n0 : ∀ n, ray x e' n ≠ 0 := fun n => hx.1 _
  have li := ray_li hx ex
  have e : ∀ n k, edge8 (pattern 0) n k = true → ⟪ray x e' n, ray x e' k⟫_ℝ = 0 := fun n k => (ray_edge hx ex n k).2
  have no : ∀ n k, edge8 (pattern 0) n k = false → ⟪ray x e' n, ray x e' k⟫_ℝ ≠ 0 := fun n k h z => by rw [(ray_edge hx ex n k).1 z] at h; exact absurd h (by decide)
  have back : ∀ X : Fin 3 → E, (∀ n : Fin 24, ∃ r : ℝ, r ≠ 0 ∧ ray x e' n = r • ∑ k, (coord 0 n k : ℝ) • X k) → ∀ (i : Fin 8) (a : Fin 3), ∃ r : ℝ, r ≠ 0 ∧ x (e' i a) = r • ∑ k, (coord 0 ⟨3 * i.val + a.val, by omega⟩ k : ℝ) • X k := fun X h i a => by
    have := h ⟨3 * i.val + a.val, by omega⟩
    have h1 : (⟨(3 * i.val + a.val) / 3, by omega⟩ : Fin 8) = i := Fin.ext (show (3 * i.val + a.val) / 3 = i.val by omega)
    have h2 : (⟨(3 * i.val + a.val) % 3, by omega⟩ : Fin 3) = a := Fin.ext (show (3 * i.val + a.val) % 3 = a.val by omega)
    unfold ray at this; dsimp only at this; rw [h1, h2] at this; exact this
  generalize ray x e' = R at *
  obtain ⟨X, Y, Z, A, uX, uY, uZ, co⟩ := at_axes (n0 6) (n0 7) (n0 8) (e _ _ (by decide)) (e _ _ (by decide)) (e _ _ (by decide))
  obtain ⟨a, a0, H0⟩ := (fun ⟨p, q, r, hp, hq, hr, h⟩ => plane0 h (hp.2 (e _ _ (by decide))) (mt hq.1 (no _ _ (by decide))) (mt hr.1 (no _ _ (by decide))) : (∃ p q r, (p = 0 ↔ ⟪R 0, R 6⟫_ℝ = 0) ∧ (q = 0 ↔ ⟪R 0, R 7⟫_ℝ = 0) ∧ (r = 0 ↔ ⟪R 0, R 8⟫_ℝ = 0) ∧ At X Y Z (R 0) p q r) → _) (co _)
  obtain ⟨b, b0, H3⟩ := (fun ⟨p, q, r, hp, hq, hr, h⟩ => plane1 h (mt hp.1 (no _ _ (by decide))) (hq.2 (e _ _ (by decide))) (mt hr.1 (no _ _ (by decide))) : (∃ p q r, (p = 0 ↔ ⟪R 11, R 6⟫_ℝ = 0) ∧ (q = 0 ↔ ⟪R 11, R 7⟫_ℝ = 0) ∧ (r = 0 ↔ ⟪R 11, R 8⟫_ℝ = 0) ∧ At X Y Z (R 11) p q r) → _) (co _)
  obtain ⟨c, c0, H5⟩ := (fun ⟨p, q, r, hp, hq, hr, h⟩ => plane2 h (mt hp.1 (no _ _ (by decide))) (mt hq.1 (no _ _ (by decide))) (hr.2 (e _ _ (by decide))) : (∃ p q r, (p = 0 ↔ ⟪R 17, R 6⟫_ℝ = 0) ∧ (q = 0 ↔ ⟪R 17, R 7⟫_ℝ = 0) ∧ (r = 0 ↔ ⟪R 17, R 8⟫_ℝ = 0) ∧ At X Y Z (R 17) p q r) → _) (co _)
  obtain ⟨d, d0, H6⟩ := (fun ⟨p, q, r, hp, hq, hr, h⟩ => plane1 h (mt hp.1 (no _ _ (by decide))) (hq.2 (e _ _ (by decide))) (mt hr.1 (no _ _ (by decide))) : (∃ p q r, (p = 0 ↔ ⟪R 19, R 6⟫_ℝ = 0) ∧ (q = 0 ↔ ⟪R 19, R 7⟫_ℝ = 0) ∧ (r = 0 ↔ ⟪R 19, R 8⟫_ℝ = 0) ∧ At X Y Z (R 19) p q r) → _) (co _)
  have H1 : At X Y Z (R 3) 0 (-a) 1 := A.step _ _ _ uX H0 (n0 _) (li 6 0 (by decide)) (e 3 6 (by decide)) (e 3 0 (by decide)) (Or.inr (Or.inr one_ne_zero)) (by ring) (by ring)
  have H4 : At X Y Z (R 12) 1 0 (-b) := A.step _ _ _ uY H3 (n0 _) (li 7 11 (by decide)) (e 12 7 (by decide)) (e 12 11 (by decide)) (Or.inl one_ne_zero) (by ring) (by ring)
  have H7 : At X Y Z (R 23) (-c) 1 0 := A.step _ _ _ uZ H5 (n0 _) (li 8 17 (by decide)) (e 23 8 (by decide)) (e 23 17 (by decide)) (Or.inr (Or.inl one_ne_zero)) (by ring) (by ring)
  have P0 : At X Y Z (R 1) b (-a) 1 := A.step _ _ _ H4 H0 (n0 _) (li 12 0 (by decide)) (e 1 12 (by decide)) (e 1 0 (by decide)) (Or.inr (Or.inr one_ne_zero)) (by ring) (by ring)
  have Q0 : At X Y Z (R 2) (1+a^2) (a*b) (-b) := A.step _ _ _ H0 P0 (n0 _) (li 0 1 (by decide)) (e 2 0 (by decide)) (e 2 1 (by decide)) (Or.inr (Or.inr (neg_ne_zero.2 b0))) (by ring) (by ring)
  have P4 : At X Y Z (R 13) (a*b) 1 a := A.step _ _ _ H1 H4 (n0 _) (li 3 12 (by decide)) (e 13 3 (by decide)) (e 13 12 (by decide)) (Or.inr (Or.inl one_ne_zero)) (by ring) (by ring)
  have Q5 : At X Y Z (R 16) (-c) 1 a := A.step _ _ _ H1 H5 (n0 _) (li 3 17 (by decide)) (e 16 3 (by decide)) (e 16 17 (by decide)) (Or.inr (Or.inl one_ne_zero)) (by ring) (by ring)
  have Q7 : At X Y Z (R 22) (-1) (-c) b := A.step _ _ _ H3 H7 (n0 _) (li 11 23 (by decide)) (e 22 11 (by decide)) (e 22 23 (by decide)) (Or.inl (by norm_num)) (by ring) (by ring)
  have P7 : At X Y Z (R 21) b (b*c) (c^2+1) := A.step _ _ _ H7 Q7 (n0 _) (li 23 22 (by decide)) (e 21 23 (by decide)) (e 21 22 (by decide)) (Or.inl b0) (by ring) (by ring)
  have P6 : At X Y Z (R 18) (-a) (d-b) (a*d) := A.step _ _ _ P0 H6 (n0 _) (li 1 19 (by decide)) (e 18 1 (by decide)) (e 18 19 (by decide)) (Or.inl (neg_ne_zero.2 a0)) (by ring) (by ring)
  have Q6 : At X Y Z (R 20) 1 (a*(d-b)) (-d) := A.step _ _ _ P4 H6 (n0 _) (li 13 19 (by decide)) (e 20 13 (by decide)) (e 20 19 (by decide)) (Or.inl one_ne_zero) (by ring) (by ring)
  have z1 := A.zero H3 Q5 (e 11 16 (by decide))
  have z2 := A.zero P4 H7 (e 13 23 (by decide))
  have z3 := A.zero Q0 P7 (e 2 21 (by decide))
  have z4 := A.zero P6 Q6 (e 18 20 (by decide))
  have ab : a = b * c := by linear_combination z1
  have abc : a * b * c = 1 := by linear_combination -z2
  have a2 : a ^ 2 = 1 := by rw [ab] at abc ⊢; linear_combination abc
  have c2 : c ^ 2 = 2 := by
    have : b * (a ^ 2 + a * b * c - c ^ 2) = 0 := by linear_combination z3
    have := (mul_eq_zero.1 this).resolve_left b0
    linear_combination -this + a2 + abc
  have b2 : b ^ 2 = 1 / 2 := by rw [ab] at a2; linear_combination a2 / 2 - b ^ 2 / 2 * c2
  have dd : d = -b / 2 := by
    have : a * (b ^ 2 - 2 * b * d - 1) = 0 := by linear_combination z4
    have := (mul_eq_zero.1 this).resolve_left a0
    have : b * (d + b / 2) = 0 := by linear_combination -this / 2 + b2
    linear_combination (mul_eq_zero.1 this).resolve_left b0
  have f1 := abc; have f2 := ab; have f3 := ab
  -- the integer coordinates
  obtain ⟨X', hX⟩ : ∃ X', X' = (1 : ℝ) • X := ⟨_, rfl⟩
  obtain ⟨Y', hY⟩ : ∃ Y', Y' = c • Y := ⟨_, rfl⟩
  obtain ⟨Z', hZ⟩ : ∃ Z', Z' = b⁻¹ • Z := ⟨_, rfl⟩
  have A' : Axes X' Y' Z' 1 (1 / 4) 2 := by
    rw [hX, hY, hZ]; exact axes_scale A (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [c2]; norm_num) (by rw [inv_pow, b2]; norm_num)
  have r6 : At X' Y' Z' (R 6) (1) (0) (0) := by rw [hX, hY, hZ]; exact at_axis uX (k := 1 / (1 * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r7 : At X' Y' Z' (R 7) (0) (1) (0) := by rw [hX, hY, hZ]; exact at_axis uY (k := 1 / (c * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r8 : At X' Y' Z' (R 8) (0) (0) (1) := by rw [hX, hY, hZ]; exact at_axis uZ (k := 1 / (b⁻¹ * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r0 : At X' Y' Z' (R 0) (0) (1) (1) := by rw [hX, hY, hZ]; exact at_axis H0 (k := 1 / (c * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r3 : At X' Y' Z' (R 3) (0) (1) (-1) := by rw [hX, hY, hZ]; exact at_axis H1 (k := (-a) / (c * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r11 : At X' Y' Z' (R 11) (1) (0) (1) := by rw [hX, hY, hZ]; exact at_axis H3 (k := b / (1 * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r12 : At X' Y' Z' (R 12) (2) (0) (-1) := by rw [hX, hY, hZ]; exact at_axis H4 (k := 1 / (1 * (2))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r17 : At X' Y' Z' (R 17) (1) (1) (0) := by rw [hX, hY, hZ]; exact at_axis H5 (k := 1 / (1 * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r23 : At X' Y' Z' (R 23) (2) (-1) (0) := by rw [hX, hY, hZ]; exact at_axis H7 (k := (-c) / (1 * (2))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r19 : At X' Y' Z' (R 19) (1) (0) (-2) := by rw [hX, hY, hZ]; exact at_axis H6 (k := d / (1 * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r1 : At X' Y' Z' (R 1) (1) (-1) (1) := A'.step _ _ _ r0 r12 (n0 _) (li 0 12 (by decide)) (e 1 0 (by decide)) (e 1 12 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r2 : At X' Y' Z' (R 2) (4) (1) (-1) := A'.step _ _ _ r0 r1 (n0 _) (li 0 1 (by decide)) (e 2 0 (by decide)) (e 2 1 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r4 : At X' Y' Z' (R 4) (4) (1) (1) := A'.step _ _ _ r3 r19 (n0 _) (li 3 19 (by decide)) (e 4 3 (by decide)) (e 4 19 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r5 : At X' Y' Z' (R 5) (1) (-1) (-1) := A'.step _ _ _ r3 r4 (n0 _) (li 3 4 (by decide)) (e 5 3 (by decide)) (e 5 4 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r9 : At X' Y' Z' (R 9) (2) (1) (-1) := A'.step _ _ _ r0 r11 (n0 _) (li 0 11 (by decide)) (e 9 0 (by decide)) (e 9 11 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r10 : At X' Y' Z' (R 10) (2) (-3) (-1) := A'.step _ _ _ r11 r4 (n0 _) (li 11 4 (by decide)) (e 10 11 (by decide)) (e 10 4 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r13 : At X' Y' Z' (R 13) (1) (1) (1) := A'.step _ _ _ r3 r12 (n0 _) (li 3 12 (by decide)) (e 13 3 (by decide)) (e 13 12 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r14 : At X' Y' Z' (R 14) (2) (-3) (2) := A'.step _ _ _ r12 r13 (n0 _) (li 12 13 (by decide)) (e 14 12 (by decide)) (e 14 13 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r15 : At X' Y' Z' (R 15) (2) (-1) (3) := A'.step _ _ _ r17 r2 (n0 _) (li 17 2 (by decide)) (e 15 17 (by decide)) (e 15 2 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r16 : At X' Y' Z' (R 16) (2) (-1) (-1) := A'.step _ _ _ r3 r11 (n0 _) (li 3 11 (by decide)) (e 16 3 (by decide)) (e 16 11 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r18 : At X' Y' Z' (R 18) (4) (3) (1) := A'.step _ _ _ r19 r1 (n0 _) (li 19 1 (by decide)) (e 18 19 (by decide)) (e 18 1 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r20 : At X' Y' Z' (R 20) (4) (-3) (1) := A'.step _ _ _ r19 r9 (n0 _) (li 19 9 (by decide)) (e 20 19 (by decide)) (e 20 9 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r21 : At X' Y' Z' (R 21) (1) (1) (3) := A'.step _ _ _ r23 r2 (n0 _) (li 23 2 (by decide)) (e 21 23 (by decide)) (e 21 2 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r22 : At X' Y' Z' (R 22) (2) (2) (-1) := A'.step _ _ _ r11 r23 (n0 _) (li 11 23 (by decide)) (e 22 11 (by decide)) (e 22 23 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have key : ∀ n : Fin 24, ∃ r : ℝ, r ≠ 0 ∧ R n = r • ∑ k, (coord 0 n k : ℝ) • ![X', Y', Z'] k := by
    intro n; fin_cases n
    · exact to_ray (X := ![X', Y', Z']) r0 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r1 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r2 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r3 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r4 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r5 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r6 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r7 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r8 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r9 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r10 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r11 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r12 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r13 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r14 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r15 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r16 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r17 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r18 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r19 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r20 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r21 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r22 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r23 (by simp [coord]) (by simp [coord]) (by simp [coord])
  refine ⟨![X', Y', Z'], 1, one_pos, fun i j => ?_, back _ key⟩
  have s1 := A'.XY; have s2 := A'.XZ; have s3 := A'.YZ
  have s4 : ⟪Y', X'⟫_ℝ = 0 := by rw [real_inner_comm]; exact s1
  have s5 : ⟪Z', X'⟫_ℝ = 0 := by rw [real_inner_comm]; exact s2
  have s6 : ⟪Z', Y'⟫_ℝ = 0 := by rw [real_inner_comm]; exact s3
  fin_cases i <;> fin_cases j
  exacts [A'.XX.trans (by norm_num [metric]), s1.trans (by norm_num), s2.trans (by norm_num), s4.trans (by norm_num), A'.YY.trans (by norm_num [metric]), s3.trans (by norm_num), s5.trans (by norm_num),
    s6.trans (by norm_num), A'.ZZ.trans (by norm_num [metric])]

set_option maxHeartbeats 2000000 in
/-- **Pattern B.** -/
theorem placed_B (hx : RealRays x) {e' : Fin 8 → Fin 3 → V} (ex : Exactly x e' (pattern 1)) : ∃ X C, Placed 1 x e' X C := by
  have n0 : ∀ n, ray x e' n ≠ 0 := fun n => hx.1 _
  have li := ray_li hx ex
  have e : ∀ n k, edge8 (pattern 1) n k = true → ⟪ray x e' n, ray x e' k⟫_ℝ = 0 := fun n k => (ray_edge hx ex n k).2
  have no : ∀ n k, edge8 (pattern 1) n k = false → ⟪ray x e' n, ray x e' k⟫_ℝ ≠ 0 := fun n k h z => by rw [(ray_edge hx ex n k).1 z] at h; exact absurd h (by decide)
  have back : ∀ X : Fin 3 → E, (∀ n : Fin 24, ∃ r : ℝ, r ≠ 0 ∧ ray x e' n = r • ∑ k, (coord 1 n k : ℝ) • X k) → ∀ (i : Fin 8) (a : Fin 3), ∃ r : ℝ, r ≠ 0 ∧ x (e' i a) = r • ∑ k, (coord 1 ⟨3 * i.val + a.val, by omega⟩ k : ℝ) • X k := fun X h i a => by
    have := h ⟨3 * i.val + a.val, by omega⟩
    have h1 : (⟨(3 * i.val + a.val) / 3, by omega⟩ : Fin 8) = i := Fin.ext (show (3 * i.val + a.val) / 3 = i.val by omega)
    have h2 : (⟨(3 * i.val + a.val) % 3, by omega⟩ : Fin 3) = a := Fin.ext (show (3 * i.val + a.val) % 3 = a.val by omega)
    unfold ray at this; dsimp only at this; rw [h1, h2] at this; exact this
  generalize ray x e' = R at *
  obtain ⟨X, Y, Z, A, uX, uY, uZ, co⟩ := at_axes (n0 3) (n0 4) (n0 5) (e _ _ (by decide)) (e _ _ (by decide)) (e _ _ (by decide))
  obtain ⟨a, a0, H0⟩ := (fun ⟨p, q, r, hp, hq, hr, h⟩ => plane0 h (hp.2 (e _ _ (by decide))) (mt hq.1 (no _ _ (by decide))) (mt hr.1 (no _ _ (by decide))) : (∃ p q r, (p = 0 ↔ ⟪R 0, R 3⟫_ℝ = 0) ∧ (q = 0 ↔ ⟪R 0, R 4⟫_ℝ = 0) ∧ (r = 0 ↔ ⟪R 0, R 5⟫_ℝ = 0) ∧ At X Y Z (R 0) p q r) → _) (co _)
  obtain ⟨b, b0, H2⟩ := (fun ⟨p, q, r, hp, hq, hr, h⟩ => plane1 h (mt hp.1 (no _ _ (by decide))) (hq.2 (e _ _ (by decide))) (mt hr.1 (no _ _ (by decide))) : (∃ p q r, (p = 0 ↔ ⟪R 7, R 3⟫_ℝ = 0) ∧ (q = 0 ↔ ⟪R 7, R 4⟫_ℝ = 0) ∧ (r = 0 ↔ ⟪R 7, R 5⟫_ℝ = 0) ∧ At X Y Z (R 7) p q r) → _) (co _)
  obtain ⟨c, c0, H3⟩ := (fun ⟨p, q, r, hp, hq, hr, h⟩ => plane2 h (mt hp.1 (no _ _ (by decide))) (mt hq.1 (no _ _ (by decide))) (hr.2 (e _ _ (by decide))) : (∃ p q r, (p = 0 ↔ ⟪R 9, R 3⟫_ℝ = 0) ∧ (q = 0 ↔ ⟪R 9, R 4⟫_ℝ = 0) ∧ (r = 0 ↔ ⟪R 9, R 5⟫_ℝ = 0) ∧ At X Y Z (R 9) p q r) → _) (co _)
  obtain ⟨d, d0, H7⟩ := (fun ⟨p, q, r, hp, hq, hr, h⟩ => plane2 h (mt hp.1 (no _ _ (by decide))) (mt hq.1 (no _ _ (by decide))) (hr.2 (e _ _ (by decide))) : (∃ p q r, (p = 0 ↔ ⟪R 21, R 3⟫_ℝ = 0) ∧ (q = 0 ↔ ⟪R 21, R 4⟫_ℝ = 0) ∧ (r = 0 ↔ ⟪R 21, R 5⟫_ℝ = 0) ∧ At X Y Z (R 21) p q r) → _) (co _)
  have H4 : At X Y Z (R 12) 0 (-a) 1 := A.step _ _ _ uX H0 (n0 _) (li 3 0 (by decide)) (e 12 3 (by decide)) (e 12 0 (by decide)) (Or.inr (Or.inr one_ne_zero)) (by ring) (by ring)
  have H5 : At X Y Z (R 16) 1 0 (-b) := A.step _ _ _ uY H2 (n0 _) (li 4 7 (by decide)) (e 16 4 (by decide)) (e 16 7 (by decide)) (Or.inl one_ne_zero) (by ring) (by ring)
  have H6 : At X Y Z (R 19) (-c) 1 0 := A.step _ _ _ uZ H3 (n0 _) (li 5 9 (by decide)) (e 19 5 (by decide)) (e 19 9 (by decide)) (Or.inr (Or.inl one_ne_zero)) (by ring) (by ring)
  have P2 : At X Y Z (R 6) 1 c (-b) := A.step _ _ _ H6 H2 (n0 _) (li 19 7 (by decide)) (e 6 19 (by decide)) (e 6 7 (by decide)) (Or.inl one_ne_zero) (by ring) (by ring)
  have Q3 : At X Y Z (R 11) (-c) 1 a := A.step _ _ _ H4 H3 (n0 _) (li 12 9 (by decide)) (e 11 12 (by decide)) (e 11 9 (by decide)) (Or.inr (Or.inl one_ne_zero)) (by ring) (by ring)
  have P3 : At X Y Z (R 10) (a*c) (-a) (c^2+1) := A.step _ _ _ H3 Q3 (n0 _) (li 9 11 (by decide)) (e 10 9 (by decide)) (e 10 11 (by decide)) (Or.inr (Or.inl (neg_ne_zero.2 a0))) (by ring) (by ring)
  have P5 : At X Y Z (R 15) (-b) a (-1) := A.step _ _ _ H0 H5 (n0 _) (li 0 16 (by decide)) (e 15 0 (by decide)) (e 15 16 (by decide)) (Or.inr (Or.inl a0)) (by ring) (by ring)
  have Q5 : At X Y Z (R 17) (a*b) (b^2+1) a := A.step _ _ _ H5 P5 (n0 _) (li 16 15 (by decide)) (e 17 16 (by decide)) (e 17 15 (by decide)) (Or.inr (Or.inr a0)) (by ring) (by ring)
  have Q6 : At X Y Z (R 20) 1 c (a*c-b) := A.step _ _ _ P5 H6 (n0 _) (li 15 19 (by decide)) (e 20 15 (by decide)) (e 20 19 (by decide)) (Or.inl one_ne_zero) (by ring) (by ring)
  have P4 : At X Y Z (R 13) a (-b) (-(a*b)) := A.step _ _ _ H2 H4 (n0 _) (li 7 12 (by decide)) (e 13 7 (by decide)) (e 13 12 (by decide)) (Or.inl a0) (by ring) (by ring)
  have Q4 : At X Y Z (R 14) d (-1) (-a) := A.step _ _ _ H7 H4 (n0 _) (li 21 12 (by decide)) (e 14 21 (by decide)) (e 14 12 (by decide)) (Or.inr (Or.inl (by norm_num))) (by ring) (by ring)
  have z1 := A.zero H0 P2 (e 0 6 (by decide))
  have z2 := A.zero P3 Q5 (e 10 17 (by decide))
  have z3 := A.zero P4 Q6 (e 13 20 (by decide))
  have z4 := A.zero P4 Q4 (e 13 14 (by decide))
  have ab : c = a * b := by linear_combination z1
  have a2 : a ^ 2 = 1 / 2 := by
    have : a * (a * b * c - b ^ 2 + c ^ 2) = 0 := by linear_combination z2
    have := (mul_eq_zero.1 this).resolve_left a0
    have : b ^ 2 * (a ^ 2 - 1 / 2) = 0 := by rw [ab] at this; linear_combination this / 2
    linear_combination (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 b0)
  have b2 : b ^ 2 = 2 := by
    have : a * (1 - a ^ 2 * b ^ 2) = 0 := by rw [ab] at z3; linear_combination z3
    have := (mul_eq_zero.1 this).resolve_left a0
    linear_combination -2 * this - 2 * b ^ 2 * a2
  have c2 : c ^ 2 = 1 := by rw [ab]; linear_combination b ^ 2 * a2 + b2 / 2
  have dd : d = -3 * (a * b) := by
    have : a * (d + 3 * (a * b)) = 0 := by linear_combination z4 + 2 * b * a2
    linear_combination (mul_eq_zero.1 this).resolve_left a0
  have f1 : a * b * c = 1 := by rw [ab]; linear_combination b ^ 2 * a2 + b2 / 2
  have f2 := ab
  have f3 : a * b * d = -3 := by rw [dd]; linear_combination -3 * b ^ 2 * a2 - 3 / 2 * b2
  -- the integer coordinates
  obtain ⟨X', hX⟩ : ∃ X', X' = b • X := ⟨_, rfl⟩
  obtain ⟨Y', hY⟩ : ∃ Y', Y' = a⁻¹ • Y := ⟨_, rfl⟩
  obtain ⟨Z', hZ⟩ : ∃ Z', Z' = (1 : ℝ) • Z := ⟨_, rfl⟩
  have A' : Axes X' Y' Z' 2 (1 / 3) 1 := by
    rw [hX, hY, hZ]; exact axes_scale A (by norm_num) (by norm_num) (by norm_num) (by rw [b2]; norm_num) (by rw [inv_pow, a2]; norm_num) (by norm_num)
  have r3 : At X' Y' Z' (R 3) (1) (0) (0) := by rw [hX, hY, hZ]; exact at_axis uX (k := 1 / (b * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r4 : At X' Y' Z' (R 4) (0) (1) (0) := by rw [hX, hY, hZ]; exact at_axis uY (k := 1 / (a⁻¹ * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r5 : At X' Y' Z' (R 5) (0) (0) (1) := by rw [hX, hY, hZ]; exact at_axis uZ (k := 1 / (1 * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r0 : At X' Y' Z' (R 0) (0) (1) (1) := by rw [hX, hY, hZ]; exact at_axis H0 (k := 1 / (a⁻¹ * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r12 : At X' Y' Z' (R 12) (0) (1) (-2) := by rw [hX, hY, hZ]; exact at_axis H4 (k := (-a) / (a⁻¹ * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r7 : At X' Y' Z' (R 7) (1) (0) (1) := by rw [hX, hY, hZ]; exact at_axis H2 (k := b / (b * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r16 : At X' Y' Z' (R 16) (1) (0) (-2) := by rw [hX, hY, hZ]; exact at_axis H5 (k := 1 / (b * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r9 : At X' Y' Z' (R 9) (1) (1) (0) := by rw [hX, hY, hZ]; exact at_axis H3 (k := 1 / (b * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r19 : At X' Y' Z' (R 19) (1) (-1) (0) := by rw [hX, hY, hZ]; exact at_axis H6 (k := (-c) / (b * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r21 : At X' Y' Z' (R 21) (1) (-3) (0) := by rw [hX, hY, hZ]; exact at_axis H7 (k := 1 / (b * (1))) (by simp [a0, b0, c0, d0]) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3)) (by first | ring1 | (field_simp; done) | (rw [dd]; field_simp; done) | (field_simp; first | linear_combination a2 | linear_combination -a2 | linear_combination b2 | linear_combination -b2 | linear_combination c2 | linear_combination -c2 | linear_combination 2 * a2 | linear_combination -2 * a2 | linear_combination 2 * b2 | linear_combination -2 * b2 | linear_combination f1 | linear_combination -f1 | linear_combination f2 | linear_combination -f2 | linear_combination f3 | linear_combination -f3))
  have r1 : At X' Y' Z' (R 1) (1) (-1) (2) := A'.step _ _ _ r0 r9 (n0 _) (li 0 9 (by decide)) (e 1 0 (by decide)) (e 1 9 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r2 : At X' Y' Z' (R 2) (3) (1) (-2) := A'.step _ _ _ r0 r21 (n0 _) (li 0 21 (by decide)) (e 2 0 (by decide)) (e 2 21 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r6 : At X' Y' Z' (R 6) (1) (1) (-2) := A'.step _ _ _ r0 r7 (n0 _) (li 0 7 (by decide)) (e 6 0 (by decide)) (e 6 7 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r8 : At X' Y' Z' (R 8) (1) (-3) (-2) := A'.step _ _ _ r7 r6 (n0 _) (li 7 6 (by decide)) (e 8 7 (by decide)) (e 8 6 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r10 : At X' Y' Z' (R 10) (1) (-1) (4) := A'.step _ _ _ r9 r8 (n0 _) (li 9 8 (by decide)) (e 10 9 (by decide)) (e 10 8 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r11 : At X' Y' Z' (R 11) (1) (-1) (-1) := A'.step _ _ _ r9 r12 (n0 _) (li 9 12 (by decide)) (e 11 9 (by decide)) (e 11 12 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r13 : At X' Y' Z' (R 13) (1) (-2) (-2) := A'.step _ _ _ r7 r12 (n0 _) (li 7 12 (by decide)) (e 13 7 (by decide)) (e 13 12 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r14 : At X' Y' Z' (R 14) (3) (1) (1) := A'.step _ _ _ r12 r21 (n0 _) (li 12 21 (by decide)) (e 14 12 (by decide)) (e 14 21 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r15 : At X' Y' Z' (R 15) (2) (-1) (2) := A'.step _ _ _ r0 r16 (n0 _) (li 0 16 (by decide)) (e 15 0 (by decide)) (e 15 16 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r17 : At X' Y' Z' (R 17) (1) (3) (1) := A'.step _ _ _ r16 r10 (n0 _) (li 16 10 (by decide)) (e 17 16 (by decide)) (e 17 10 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r18 : At X' Y' Z' (R 18) (1) (1) (4) := A'.step _ _ _ r19 r2 (n0 _) (li 19 2 (by decide)) (e 18 19 (by decide)) (e 18 2 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r20 : At X' Y' Z' (R 20) (1) (1) (-1) := A'.step _ _ _ r19 r13 (n0 _) (li 19 13 (by decide)) (e 20 19 (by decide)) (e 20 13 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r22 : At X' Y' Z' (R 22) (3) (1) (4) := A'.step _ _ _ r21 r6 (n0 _) (li 21 6 (by decide)) (e 22 21 (by decide)) (e 22 6 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have r23 : At X' Y' Z' (R 23) (3) (1) (-5) := A'.step _ _ _ r21 r15 (n0 _) (li 21 15 (by decide)) (e 23 21 (by decide)) (e 23 15 (by decide)) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have key : ∀ n : Fin 24, ∃ r : ℝ, r ≠ 0 ∧ R n = r • ∑ k, (coord 1 n k : ℝ) • ![X', Y', Z'] k := by
    intro n; fin_cases n
    · exact to_ray (X := ![X', Y', Z']) r0 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r1 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r2 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r3 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r4 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r5 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r6 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r7 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r8 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r9 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r10 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r11 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r12 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r13 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r14 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r15 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r16 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r17 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r18 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r19 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r20 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r21 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r22 (by simp [coord]) (by simp [coord]) (by simp [coord])
    · exact to_ray (X := ![X', Y', Z']) r23 (by simp [coord]) (by simp [coord]) (by simp [coord])
  refine ⟨![X', Y', Z'], 1, one_pos, fun i j => ?_, back _ key⟩
  have s1 := A'.XY; have s2 := A'.XZ; have s3 := A'.YZ
  have s4 : ⟪Y', X'⟫_ℝ = 0 := by rw [real_inner_comm]; exact s1
  have s5 : ⟪Z', X'⟫_ℝ = 0 := by rw [real_inner_comm]; exact s2
  have s6 : ⟪Z', Y'⟫_ℝ = 0 := by rw [real_inner_comm]; exact s3
  fin_cases i <;> fin_cases j
  exacts [A'.XX.trans (by norm_num [metric]), s1.trans (by norm_num), s2.trans (by norm_num), s4.trans (by norm_num), A'.YY.trans (by norm_num [metric]), s3.trans (by norm_num), s5.trans (by norm_num),
    s6.trans (by norm_num), A'.ZZ.trans (by norm_num [metric])]

/-- **Rigidity of both patterns** (056bp29, section 4). -/
theorem placed (hx : RealRays x) {e : Fin 8 → Fin 3 → V} {m : Fin 2} (ex : Exactly x e (pattern m)) : ∃ X C, Placed m x e X C := by
  fin_cases m
  exacts [placed_A hx ex, placed_B hx ex]

end StrongLinks
