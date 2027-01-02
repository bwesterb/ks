import FieldRecovered.Two

/-! # Sections 1 and 2: the squared coordinates of the blockers are unchanged -/

open scoped InnerProductSpace
open TriangleRules OneFailure

namespace FieldRecovered

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- The squared coordinates of all blockers are the same in both placements. -/
def Kept (S : Set V) (a b : V → Fin 3 → ℝ) : Prop := ∀ s ∈ S, ∀ i, a s i = 0 → ∀ j, b s j ^ 2 = a s j ^ 2

/-- The two placements of `S` differ by an isometry. -/
def Same (S : Set V) (a b : V → Fin 3 → ℝ) : Prop := ∃ d : Fin 3 → ℝ, (∀ i, d i ^ 2 = 1) ∧ ∀ s ∈ S, ∃ r : ℝ, ∀ i, b s i = r * (d i * a s i)

theorem Same.flip {d : Fin 3 → ℝ} (hd : ∀ i, d i ^ 2 = 1) (h : Same S a fun v i => d i * b v i) : Same S a b := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨fun i => d i * e i, fun i => by rw [mul_pow, hd, he]; norm_num, fun s hs => ?_⟩
  obtain ⟨r, hr⟩ := h s hs
  exact ⟨r, fun i => by linear_combination (d i) * hr i - (b s i) * hd i⟩

/-- **One sign for each plane.** -/
theorem eta (T : Two G F S a b) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (pr : ∀ s ∈ S, a s i = 0 → (b s j * b s k) ^ 2 = (a s j * a s k) ^ 2)
    (cr : ∀ s ∈ S, ∀ t ∈ S, a s i = 0 → a t i = 0 → b s j * b t j * (b s k * b t k) = a s j * a t j * (a s k * a t k)) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ ∀ s ∈ S, a s i = 0 → b s j * b s k = e * (a s j * a s k) := by
  obtain ⟨t, ht, -, -, -, t0, -⟩ := T.pair i
  have n := mul_ne_zero (T.side ht ij t0) (T.side ht ik t0)
  refine ⟨b t j * b t k / (a t j * a t k), by rw [div_pow, pr t ht t0, div_self (pow_ne_zero 2 n)], fun s hs s0 => ?_⟩
  have c := cr s hs t ht s0 t0
  have n' : b t j * b t k ≠ 0 := fun k => n (by have := pr t ht t0; rw [k] at this; exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith))
  have p := pr t ht t0
  rw [div_mul_eq_mul_div, eq_div_iff n]
  refine mul_right_cancel₀ n' ?_
  linear_combination (a t j * a t k) * c - (a s j * a s k) * p

theorem Kept.cross (K : Kept S a b) (T : Two G F S a b) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {s t : V} (hs : s ∈ S) (ht : t ∈ S) (s0 : a s i = 0) (t0 : a t i = 0) :
    b s j * b t j * (b s k * b t k) = a s j * a t j * (a s k * a t k) := by
  have q := T.sq s hs t ht
  rw [dt3 _ _ ij ik jk, dt3 _ _ ij ik jk, s0, (T.zero hs i).2 s0] at q
  have h1 : (b s j * b t j) ^ 2 = (a s j * a t j) ^ 2 := by rw [mul_pow, mul_pow, K s hs i s0, K t ht i t0]
  have h2 : (b s k * b t k) ^ 2 = (a s k * a t k) ^ 2 := by rw [mul_pow, mul_pow, K s hs i s0, K t ht i t0]
  linear_combination (1 / 2) * q - (1 / 2) * h1 - (1 / 2) * h2

/-- After a choice of the directions of the axes: the products of the two coordinates of the blockers are unchanged in the planes 0 and 1, and multiplied by `r` in the plane 2. -/
structure Nor (S : Set V) (a b : V → Fin 3 → ℝ) (r : ℝ) : Prop where
  kept : Kept S a b
  k0 : ∀ s ∈ S, a s 0 = 0 → b s 1 * b s 2 = a s 1 * a s 2
  k1 : ∀ s ∈ S, a s 1 = 0 → b s 2 * b s 0 = a s 2 * a s 0
  k2 : ∀ s ∈ S, a s 2 = 0 → b s 0 * b s 1 = r * (a s 0 * a s 1)

theorem exists_nor (T : Two G F S a b) (K : Kept S a b) : ∃ d : Fin 3 → ℝ, (∀ i, d i ^ 2 = 1) ∧ ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ Nor S a (fun v i => d i * b v i) r := by
  have pr : ∀ i j k : Fin 3, ∀ s ∈ S, a s i = 0 → (b s j * b s k) ^ 2 = (a s j * a s k) ^ 2 := fun i j k s hs s0 => by rw [mul_pow, mul_pow, K s hs i s0, K s hs i s0]
  obtain ⟨e0, h0, k0⟩ := eta T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (pr 0 1 2) fun s hs t ht => K.cross T (by decide) (by decide) (by decide) hs ht
  obtain ⟨e1, h1, k1⟩ := eta T (i := 1) (j := 2) (k := 0) (by decide) (by decide) (pr 1 2 0) fun s hs t ht => K.cross T (by decide) (by decide) (by decide) hs ht
  obtain ⟨e2, h2, k2⟩ := eta T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (pr 2 0 1) fun s hs t ht => K.cross T (by decide) (by decide) (by decide) hs ht
  have d2 : ∀ i, (![e1, e0, 1] : Fin 3 → ℝ) i ^ 2 = 1 := fun i => by fin_cases i <;> simp [h0, h1]
  refine ⟨![e1, e0, 1], d2, e0 * e1 * e2, sq_eq_sq_iff_eq_or_eq_neg.1 ?_, ⟨fun s hs i s0 j => by show (_ * _) ^ 2 = _; rw [mul_pow, d2, one_mul, K s hs i s0], fun s hs s0 => ?_, fun s hs s0 => ?_, fun s hs s0 => ?_⟩⟩
  · rw [mul_pow, mul_pow, h0, h1, h2]; norm_num
  · simp only [Matrix.cons_val]; linear_combination e0 * k0 s hs s0 + (a s 1 * a s 2) * h0
  · simp only [Matrix.cons_val]; linear_combination e1 * k1 s hs s0 + (a s 2 * a s 0) * h1
  · simp only [Matrix.cons_val]; linear_combination e0 * e1 * k2 s hs s0

/-- **The two vectors `U = t - T`, `V = t + T`** of a member `t` of `S`. -/
structure Mv (S : Set V) (a b : V → Fin 3 → ℝ) (r : ℝ) (t : V) (u w : Fin 3 → ℝ) : Prop where
  perp : dt u w = 0
  sum : ∀ i, u i + w i = 2 * a t i
  dif : ∀ i j, (w i - u i) * (w j - u j) = 4 * (b t i * b t j)
  p0 : ∀ s ∈ S, a s 0 = 0 → (a s 1 * u 1 + a s 2 * u 2) * (a s 1 * w 1 + a s 2 * w 2) = 0
  p1 : ∀ s ∈ S, a s 1 = 0 → (a s 2 * u 2 + a s 0 * u 0) * (a s 2 * w 2 + a s 0 * w 0) = 0
  p2 : r = 1 → ∀ s ∈ S, a s 2 = 0 → (a s 0 * u 0 + a s 1 * u 1) * (a s 0 * w 0 + a s 1 * w 1) = 0
  p2' : r = -1 → ∀ s ∈ S, a s 2 = 0 → (a s 0 * u 0 + a s 1 * w 1) * (a s 0 * w 0 + a s 1 * u 1) = 0

theorem Mv.swap {r : ℝ} {t : V} {u w : Fin 3 → ℝ} (m : Mv S a b r t u w) : Mv S a b r t w u :=
  ⟨by rw [dt_comm]; exact m.perp, fun i => by rw [add_comm]; exact m.sum i, fun i j => by rw [← m.dif i j]; ring, fun s hs h => by rw [mul_comm]; exact m.p0 s hs h,
    fun s hs h => by rw [mul_comm]; exact m.p1 s hs h, fun e s hs h => by rw [mul_comm]; exact m.p2 e s hs h, fun e s hs h => by rw [mul_comm]; exact m.p2' e s hs h⟩

theorem Nor.mv {r : ℝ} (N : Nor S a b r) (T : Two G F S a b) {t : V} (ht : t ∈ S) : Mv S a b r t (fun i => a t i - b t i) fun i => a t i + b t i := by
  have q : ∀ s ∈ S, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → a s i = 0 → (b s j * b t j + b s k * b t k) ^ 2 = (a s j * a t j + a s k * a t k) ^ 2 := fun s hs i j k ij ik jk s0 => by
    have := T.sq s hs t ht
    rw [dt3 _ _ ij ik jk, dt3 _ _ ij ik jk, s0, (T.zero hs i).2 s0] at this
    linear_combination this
  refine ⟨?_, fun i => by ring, fun i j => by ring, fun s hs s0 => ?_, fun s hs s0 => ?_, fun e s hs s0 => ?_, fun e s hs s0 => ?_⟩
  · have h1 := T.A.unit t; have h2 := T.B.unit t
    unfold dt at *; linear_combination h1 - h2
  · have := q s hs 0 1 2 (by decide) (by decide) (by decide) s0
    linear_combination -this + (b t 1) ^ 2 * N.kept s hs 0 s0 1 + (b t 2) ^ 2 * N.kept s hs 0 s0 2 + 2 * b t 1 * b t 2 * N.k0 s hs s0
  · have := q s hs 1 2 0 (by decide) (by decide) (by decide) s0
    linear_combination -this + (b t 2) ^ 2 * N.kept s hs 1 s0 2 + (b t 0) ^ 2 * N.kept s hs 1 s0 0 + 2 * b t 2 * b t 0 * N.k1 s hs s0
  · have := q s hs 2 0 1 (by decide) (by decide) (by decide) s0
    have k := N.k2 s hs s0; rw [e] at k
    linear_combination -this + (b t 0) ^ 2 * N.kept s hs 2 s0 0 + (b t 1) ^ 2 * N.kept s hs 2 s0 1 + 2 * b t 0 * b t 1 * k
  · have := q s hs 2 0 1 (by decide) (by decide) (by decide) s0
    have k := N.k2 s hs s0; rw [e] at k
    linear_combination -this + (b t 0) ^ 2 * N.kept s hs 2 s0 0 + (b t 1) ^ 2 * N.kept s hs 2 s0 1 + 2 * b t 0 * b t 1 * k

/-! ### All coordinates of `U` and `V` are nonzero; two blockers in each plane -/

theorem kill {ux uy uz wx wy wz qz qx : ℝ} (h1 : uy = 0) (h2 : uz = 0) (h : ux * wx + uy * wy + uz * wz = 0) (nz : qz ≠ 0) (nx : qx ≠ 0)
    (b : (qz * uz + qx * ux) * (qz * wz + qx * wx) = 0) (n : ux ≠ 0 ∨ uy ≠ 0 ∨ uz ≠ 0) (s : uz + wz ≠ 0) : False := by
  have n' : ux ≠ 0 := by rcases n with n | n | n; exacts [n, absurd h1 n, absurd h2 n]
  have w0 : wx = 0 := by rw [h1, h2, zero_mul, zero_mul, add_zero, add_zero] at h; exact (mul_eq_zero.1 h).resolve_left n'
  rw [h2, w0, mul_zero, mul_zero, zero_add, add_zero] at b
  rcases mul_eq_zero.1 b with b | b
  · exact mul_ne_zero nx n' b
  · exact s (by rw [h2, (mul_eq_zero.1 b).resolve_left nz, zero_add])

theorem para2 {p q p' q' y z : ℝ} (h : p * y + q * z = 0) (h' : p' * y + q' * z = 0) (n : p * q' ≠ q * p') : y = 0 ∧ z = 0 := by
  have n' : p * q' - q * p' ≠ 0 := sub_ne_zero.2 n
  exact ⟨mul_left_cancel₀ n' (by linear_combination q' * h - q * h'), mul_left_cancel₀ n' (by linear_combination p * h' - p' * h)⟩

/-- `U` is not zero and `V` is not zero. -/
def Moves (u w : Fin 3 → ℝ) : Prop := (u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0) ∧ (w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0)

theorem Mv.ne {r : ℝ} {t : V} {u w : Fin 3 → ℝ} (m : Mv S a b r t u w) (T : Two G F S a b) (int : ∀ i, a t i ≠ 0) (mo : Moves u w) : (∀ i, u i ≠ 0) ∧ ∀ i, w i ≠ 0 := by
  have sn : ∀ i, u i + w i ≠ 0 := fun i => by rw [m.sum]; exact mul_ne_zero two_ne_zero (int i)
  obtain ⟨s, hs, s', hs', n, s0, s0'⟩ := T.pair 0
  obtain ⟨q, hq, q', hq', n', q0, q0'⟩ := T.pair 1
  have s1 := T.side hs (by decide : (0 : Fin 3) ≠ 1) s0; have s2 := T.side hs (by decide : (0 : Fin 3) ≠ 2) s0
  have s1' := T.side hs' (by decide : (0 : Fin 3) ≠ 1) s0'; have s2' := T.side hs' (by decide : (0 : Fin 3) ≠ 2) s0'
  have p2 := T.side hq (by decide : (1 : Fin 3) ≠ 2) q0; have p0 := T.side hq (by decide : (1 : Fin 3) ≠ 0) q0
  have p2' := T.side hq' (by decide : (1 : Fin 3) ≠ 2) q0'; have p0' := T.side hq' (by decide : (1 : Fin 3) ≠ 0) q0'
  have d : a s 1 * a s' 2 ≠ a s 2 * a s' 1 := fun e => n (T.A.para (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) s0 s0' e)
  have d' : a q 2 * a q' 0 ≠ a q 0 * a q' 2 := fun e => n' (T.A.para (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) q0 q0' e)
  have pp := m.perp; have pp' := m.swap.perp
  unfold dt at pp pp'
  have A : ¬(u 1 = 0 ∧ u 2 = 0) := fun ⟨h1, h2⟩ => kill h1 h2 pp p2 p0 (m.p1 q hq q0) mo.1 (sn 2)
  have A' : ¬(w 1 = 0 ∧ w 2 = 0) := fun ⟨h1, h2⟩ => kill h1 h2 pp' p2 p0 (m.swap.p1 q hq q0) mo.2 (by rw [add_comm]; exact sn 2)
  have B : ¬(u 2 = 0 ∧ u 0 = 0) := fun ⟨h1, h2⟩ => kill (ux := u 1) (uy := u 0) (uz := u 2) (wx := w 1) (wy := w 0) (wz := w 2) h2 h1 (by linear_combination pp) s2 s1 (by linear_combination m.p0 s hs s0)
    (by tauto) (sn 2)
  have B' : ¬(w 2 = 0 ∧ w 0 = 0) := fun ⟨h1, h2⟩ => kill (ux := w 1) (uy := w 0) (uz := w 2) (wx := u 1) (wy := u 0) (wz := u 2) h2 h1 (by linear_combination pp) s2 s1 (by linear_combination m.p0 s hs s0)
    (by tauto) (by rw [add_comm]; exact sn 2)
  -- one blocker for `u`, the other for `w`
  have iff : ∀ {p q y z : ℝ}, p ≠ 0 → q ≠ 0 → p * y + q * z = 0 → (y = 0 ↔ z = 0) := fun {p q y z} hp hq h =>
    ⟨fun k => by rw [k, mul_zero, zero_add] at h; exact (mul_eq_zero.1 h).resolve_left hq, fun k => by rw [k, mul_zero, add_zero] at h; exact (mul_eq_zero.1 h).resolve_left hp⟩
  have E1 : (u 1 = 0 ↔ u 2 = 0) ∧ (w 1 = 0 ↔ w 2 = 0) := by
    rcases mul_eq_zero.1 (m.p0 s hs s0) with h | h <;> rcases mul_eq_zero.1 (m.p0 s' hs' s0') with h' | h'
    exacts [absurd (para2 h h' d) A, ⟨iff s1 s2 h, iff s1' s2' h'⟩, ⟨iff s1' s2' h', iff s1 s2 h⟩, absurd (para2 h h' d) A']
  have E2 : (u 2 = 0 ↔ u 0 = 0) ∧ (w 2 = 0 ↔ w 0 = 0) := by
    rcases mul_eq_zero.1 (m.p1 q hq q0) with h | h <;> rcases mul_eq_zero.1 (m.p1 q' hq' q0') with h' | h'
    exacts [absurd (para2 h h' d') B, ⟨iff p2 p0 h, iff p2' p0' h'⟩, ⟨iff p2' p0' h', iff p2 p0 h⟩, absurd (para2 h h' d') B']
  have f : ∀ v : Fin 3 → ℝ, (v 1 = 0 ↔ v 2 = 0) → (v 2 = 0 ↔ v 0 = 0) → ¬(v 1 = 0 ∧ v 2 = 0) → ∀ i, v i ≠ 0 := fun v h1 h2 h3 i => by
    have n2 : v 2 ≠ 0 := fun k => h3 ⟨h1.2 k, k⟩
    fin_cases i
    exacts [fun k => n2 (h2.2 k), fun k => n2 (h1.1 k), n2]
  exact ⟨f u E1.1 E2.1 A, f w E1.2 E2.2 A'⟩

/-- **Exactly two blockers**: one of each kind. -/
theorem exact (T : Two G F S a b) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {y X y' X' : ℝ} (hy : y ≠ 0) (hy' : y' ≠ 0)
    (h : ∀ s ∈ S, a s i = 0 → (a s j * y + a s k * X) * (a s j * y' + a s k * X') = 0) :
    ∃ s ∈ S, ∃ s' ∈ S, s ≠ s' ∧ a s i = 0 ∧ a s' i = 0 ∧ a s j * y + a s k * X = 0 ∧ a s' j * y' + a s' k * X' = 0 ∧ ∀ r ∈ S, a r i = 0 → r = s ∨ r = s' := by
  have uq : ∀ {y X : ℝ}, y ≠ 0 → ∀ {s t : V}, a s i = 0 → a t i = 0 → a s j * y + a s k * X = 0 → a t j * y + a t k * X = 0 → s = t := fun {y X} hy {s t} s0 t0 h1 h2 =>
    T.A.para ij ik jk s0 t0 (mul_right_cancel₀ hy (by linear_combination a t k * h1 - a s k * h2))
  obtain ⟨s, hs, s', hs', n, s0, s0'⟩ := T.pair i
  rcases mul_eq_zero.1 (h s hs s0) with h1 | h1 <;> rcases mul_eq_zero.1 (h s' hs' s0') with h2 | h2
  · exact absurd (uq hy s0 s0' h1 h2) n
  · exact ⟨s, hs, s', hs', n, s0, s0', h1, h2, fun r hr r0 => (mul_eq_zero.1 (h r hr r0)).imp (fun k => uq hy r0 s0 k h1) fun k => uq hy' r0 s0' k h2⟩
  · exact ⟨s', hs', s, hs, n.symm, s0', s0, h2, h1, fun r hr r0 => (mul_eq_zero.1 (h r hr r0)).imp (fun k => uq hy r0 s0' k h2) fun k => uq hy' r0 s0 k h1⟩
  · exact absurd (uq hy' s0 s0' h1 h2) n

/-- Zero or opposite: if `U` or `V` is zero, then `T = ±t`. -/
theorem not_moves {t : V} (h : ¬Moves (fun i => a t i - b t i) fun i => a t i + b t i) : ∃ r : ℝ, r ^ 2 = 1 ∧ ∀ i, b t i = r * a t i := by
  unfold Moves at h
  rcases not_and_or.1 h with h | h <;> push Not at h
  · exact ⟨1, by norm_num, fun i => by fin_cases i; exacts [by simpa using (sub_eq_zero.1 h.1).symm, by simpa using (sub_eq_zero.1 h.2.1).symm, by simpa using (sub_eq_zero.1 h.2.2).symm]⟩
  · have := h.1; have := h.2.1; have := h.2.2
    exact ⟨-1, by norm_num, fun i => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith⟩

/-! ### All three planes keep their signs: impossible -/

/-- The unit vectors along `u`, `w` and their vector product. -/
theorem exists_frame {u w : Fin 3 → ℝ} (hu : 0 < dt u u) (hw : 0 < dt w w) (uw : dt u w = 0) : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧
    (∀ c, ⟪e 0, vec c⟫_ℝ = 0 ↔ dt u c = 0) ∧ (∀ c, ⟪e 1, vec c⟫_ℝ = 0 ↔ dt w c = 0) ∧
    ∀ c, ⟪e 2, vec c⟫_ℝ = 0 ↔ (u 1 * w 2 - u 2 * w 1) * c 0 + (u 2 * w 0 - u 0 * w 2) * c 1 + (u 0 * w 1 - u 1 * w 0) * c 2 = 0 := by
  let n : Fin 3 → ℝ := ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]
  have un : dt u n = 0 := by simp only [dt, n, Matrix.cons_val]; ring
  have wn : dt w n = 0 := by simp only [dt, n, Matrix.cons_val]; ring
  have nn : dt n n = dt u u * dt w w := by
    have : dt n n = dt u u * dt w w - dt u w ^ 2 := by simp only [dt, n, Matrix.cons_val]; ring
    rw [this, uw]; ring
  have hn : 0 < dt n n := nn ▸ mul_pos hu hw
  let g : Fin 3 → Fin 3 → ℝ := ![u, w, n]
  have gp : ∀ i, 0 < dt (g i) (g i) := fun i => by fin_cases i; exacts [hu, hw, hn]
  have go : ∀ i j, i ≠ j → dt (g i) (g j) = 0 := fun i j ij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact uw | exact un | exact wn | (rw [dt_comm]; first | exact uw | exact un | exact wn)
  have sc : ∀ i c, ⟪((√(dt (g i) (g i)))⁻¹ : ℝ) • vec (g i), vec c⟫_ℝ = 0 ↔ dt (g i) c = 0 := fun i c => by
    rw [real_inner_smul_left, inner_vec, mul_eq_zero, or_iff_right (inv_ne_zero (Real.sqrt_ne_zero'.2 (gp i)))]
  refine ⟨fun i => ((√(dt (g i) (g i)))⁻¹ : ℝ) • vec (g i), ⟨fun i => ?_, fun i j ij => ?_⟩, sc 0, sc 1, fun c => (sc 2 c).trans ?_⟩
  · have h : ‖vec (g i)‖ = √(dt (g i) (g i)) := by rw [norm_eq_sqrt_real_inner, inner_vec]
    rw [norm_smul, h, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (gp i))]
  · show ⟪_, _⟫_ℝ = 0
    rw [real_inner_smul_right, (sc i _).2 (go i j ij), mul_zero]
  · show dt n c = 0 ↔ _
    simp only [dt, n, Matrix.cons_val]

/-- Two of the three relations "proportional in the plane `i`" give proportional vectors. -/
theorem prop_of {x u : Fin 3 → ℝ} (hu : ∀ i, u i ≠ 0)
    (h : (x 1 * u 2 = x 2 * u 1 ∧ x 2 * u 0 = x 0 * u 2) ∨ (x 1 * u 2 = x 2 * u 1 ∧ x 0 * u 1 = x 1 * u 0) ∨ (x 2 * u 0 = x 0 * u 2 ∧ x 0 * u 1 = x 1 * u 0)) : ∃ r : ℝ, ∀ i, x i = r * u i := by
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
  rcases h with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
  · exact ⟨x 2 / u 2, fun i => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> field_simp <;> linarith⟩
  · exact ⟨x 1 / u 1, fun i => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> field_simp <;> linarith⟩
  · exact ⟨x 0 / u 0, fun i => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> field_simp <;> linarith⟩

theorem not_one (T : Two G F S a b) (N : Nor S a b 1) (mov : ¬Same S a b) : False := by
  -- some interior moves
  obtain ⟨t, ht, int, mo⟩ : ∃ t ∈ S, (∀ i, a t i ≠ 0) ∧ Moves (fun i => a t i - b t i) fun i => a t i + b t i := by
    by_contra no
    push Not at no
    refine mov ⟨fun _ => 1, fun _ => by norm_num, fun s hs => ?_⟩
    simp only [one_mul]
    by_cases i : ∀ i, a s i ≠ 0
    · obtain ⟨r, -, h⟩ := not_moves (no s hs i); exact ⟨r, h⟩
    push Not at i
    obtain ⟨i, s0⟩ := i
    have key : ∀ j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → b s j * b s k = a s j * a s k → ∃ r : ℝ, ∀ i, b s i = r * a s i := fun j k ij ik jk e => by
      have nj := T.side hs ij s0
      have bj : b s j ≠ 0 := fun h => nj ((T.zero hs j).1 h)
      refine ⟨b s j / a s j, fun m => ?_⟩
      rcases all3 ij ik jk m with rfl | rfl | rfl
      · rw [s0, (T.zero hs m).2 s0, mul_zero]
      · field_simp
      · have q := N.kept s hs i s0 j
        field_simp
        refine mul_right_cancel₀ bj ?_
        linear_combination (a s j) * e - (a s m) * q
    fin_cases i
    exacts [key 1 2 (by decide) (by decide) (by decide) (N.k0 s hs s0), key 2 0 (by decide) (by decide) (by decide) (N.k1 s hs s0), key 0 1 (by decide) (by decide) (by decide) (by rw [N.k2 s hs s0, one_mul])]
  have m := N.mv T ht
  generalize hu : (fun i => a t i - b t i) = u at m mo
  generalize hw : (fun i => a t i + b t i) = w at m mo
  obtain ⟨un, wn⟩ := m.ne T int mo
  obtain ⟨s0, hs0, r0, hr0, -, z0, z0', s0u, r0w, all0⟩ := exact T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (un 1) (wn 1) m.p0
  obtain ⟨s1, hs1, r1, hr1, -, z1, z1', s1u, r1w, all1⟩ := exact T (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) (un 2) (wn 2) m.p1
  obtain ⟨s2, hs2, r2, hr2, -, z2, z2', s2u, r2w, all2⟩ := exact T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) (un 0) (wn 0) (m.p2 rfl)
  have du : ∀ {s : V}, s ∈ S → ∀ i, a s i = 0 → dt u (a s) = 0 ∨ dt w (a s) = 0 := fun {s} hs i s0 => by
    unfold dt
    fin_cases i
    · exact (mul_eq_zero.1 (m.p0 s hs s0)).imp (fun h => by rw [show a s 0 = 0 from s0]; linarith) fun h => by rw [show a s 0 = 0 from s0]; linarith
    · exact (mul_eq_zero.1 (m.p1 s hs s0)).imp (fun h => by rw [show a s 1 = 0 from s0]; linarith) fun h => by rw [show a s 1 = 0 from s0]; linarith
    · exact (mul_eq_zero.1 (m.p2 rfl s hs s0)).imp (fun h => by rw [show a s 2 = 0 from s0]; linarith) fun h => by rw [show a s 2 = 0 from s0]; linarith
  have pos : ∀ {c : Fin 3 → ℝ}, c 0 ≠ 0 → 0 < dt c c := fun {c} h => by
    have : 0 < c 0 ^ 2 := by positivity
    unfold dt; nlinarith [sq_nonneg (c 1), sq_nonneg (c 2)]
  obtain ⟨e, he, e0, e1, e2⟩ := exists_frame (pos (un 0)) (pos (wn 0)) m.perp
  -- a vector orthogonal to the blocker `s` of this plane is proportional to `u` there
  have two : ∀ (x : Fin 3 → ℝ), (∀ s ∈ S, a s 0 = 0 → a s 1 * x 1 + a s 2 * x 2 = 0 → x 1 * u 2 = x 2 * u 1 ∨ x 1 * w 2 = x 2 * w 1) ∧
      (∀ s ∈ S, a s 1 = 0 → a s 2 * x 2 + a s 0 * x 0 = 0 → x 2 * u 0 = x 0 * u 2 ∨ x 2 * w 0 = x 0 * w 2) ∧
      ∀ s ∈ S, a s 2 = 0 → a s 0 * x 0 + a s 1 * x 1 = 0 → x 0 * u 1 = x 1 * u 0 ∨ x 0 * w 1 = x 1 * w 0 := fun x => by
    have c : ∀ {p q y z y' z' : ℝ}, p ≠ 0 → p * y + q * z = 0 → p * y' + q * z' = 0 → y * z' = z * y' := fun {p q y z y' z'} hp h h' =>
      mul_left_cancel₀ hp (by linear_combination z' * h - z * h')
    refine ⟨fun s hs z h => ?_, fun s hs z h => ?_, fun s hs z h => ?_⟩
    · exact (mul_eq_zero.1 (m.p0 s hs z)).imp (c (T.side hs (by decide) z) h) (c (T.side hs (by decide) z) h)
    · exact (mul_eq_zero.1 (m.p1 s hs z)).imp (c (T.side hs (by decide) z) h) (c (T.side hs (by decide) z) h)
    · exact (mul_eq_zero.1 (m.p2 rfl s hs z)).imp (c (T.side hs (by decide) z) h) (c (T.side hs (by decide) z) h)
  have near : ∀ x : Fin 3 → ℝ, (∃ s ∈ S, a s 0 = 0 ∧ a s 1 * x 1 + a s 2 * x 2 = 0) → (∃ s ∈ S, a s 1 = 0 ∧ a s 2 * x 2 + a s 0 * x 0 = 0) → (∃ s ∈ S, a s 2 = 0 ∧ a s 0 * x 0 + a s 1 * x 1 = 0) →
      (∃ r : ℝ, ∀ i, x i = r * u i) ∨ ∃ r : ℝ, ∀ i, x i = r * w i := fun x ⟨p, hp, p0, hp'⟩ ⟨q, hq, q0, hq'⟩ ⟨r, hr, r0, hr'⟩ => by
    have h0 := (two x).1 p hp p0 hp'; have h1 := (two x).2.1 q hq q0 hq'; have h2 := (two x).2.2 r hr r0 hr'
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    exacts [Or.inl (prop_of un (Or.inl ⟨h0, h1⟩)), Or.inl (prop_of un (Or.inl ⟨h0, h1⟩)), Or.inl (prop_of un (Or.inr (Or.inl ⟨h0, h2⟩))), Or.inr (prop_of wn (Or.inr (Or.inr ⟨h1, h2⟩))),
      Or.inl (prop_of un (Or.inr (Or.inr ⟨h1, h2⟩))), Or.inr (prop_of wn (Or.inr (Or.inl ⟨h0, h2⟩))), Or.inr (prop_of wn (Or.inl ⟨h0, h1⟩)), Or.inr (prop_of wn (Or.inl ⟨h0, h1⟩))]
  -- every member of `S` is in a coordinate plane of the frame
  have planes : ∀ v ∈ S, dt u (a v) = 0 ∨ dt w (a v) = 0 ∨ (u 1 * w 2 - u 2 * w 1) * a v 0 + (u 2 * w 0 - u 0 * w 2) * a v 1 + (u 0 * w 1 - u 1 * w 0) * a v 2 = 0 := fun v hv => by
    by_cases i : ∀ i, a v i ≠ 0
    · have m' := N.mv T hv
      by_cases mo' : Moves (fun i => a v i - b v i) fun i => a v i + b v i
      · obtain ⟨u', w', m', un', wn'⟩ : ∃ u' w', Mv S a b 1 v u' w' ∧ (∀ i, u' i ≠ 0) ∧ ∀ i, w' i ≠ 0 := ⟨_, _, m', m'.ne T i mo'⟩
        have sm := m'.sum
        obtain ⟨p0, hp0, q0, hq0, -, y0, y0', h0, h0', -⟩ := exact T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (un' 1) (wn' 1) m'.p0
        obtain ⟨p1, hp1, q1, hq1, -, y1, y1', h1, h1', -⟩ := exact T (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) (un' 2) (wn' 2) m'.p1
        obtain ⟨p2, hp2, q2, hq2, -, y2, y2', h2, h2', -⟩ := exact T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) (un' 0) (wn' 0) (m'.p2 rfl)
        have D : ∀ x : Fin 3 → ℝ, ((∃ r : ℝ, ∀ i, x i = r * u i) ∨ ∃ r : ℝ, ∀ i, x i = r * w i) → (u 1 * w 2 - u 2 * w 1) * x 0 + (u 2 * w 0 - u 0 * w 2) * x 1 + (u 0 * w 1 - u 1 * w 0) * x 2 = 0 := by
          rintro x (⟨r, h⟩ | ⟨r, h⟩) <;> rw [h 0, h 1, h 2] <;> ring
        have d1 := D u' (near u' ⟨p0, hp0, y0, h0⟩ ⟨p1, hp1, y1, h1⟩ ⟨p2, hp2, y2, h2⟩)
        have d2 := D w' (near w' ⟨q0, hq0, y0', h0'⟩ ⟨q1, hq1, y1', h1'⟩ ⟨q2, hq2, y2', h2'⟩)
        refine Or.inr (Or.inr ?_)
        linear_combination (1 / 2) * d1 + (1 / 2) * d2 - (1 / 2) * (u 1 * w 2 - u 2 * w 1) * sm 0 - (1 / 2) * (u 2 * w 0 - u 0 * w 2) * sm 1 - (1 / 2) * (u 0 * w 1 - u 1 * w 0) * sm 2
      · obtain ⟨r, r2, hr⟩ := not_moves mo'
        have q := T.sq v hv t ht
        have e1 : dt (b v) (b t) = r * dt (a v) (b t) := by unfold dt; rw [hr 0, hr 1, hr 2]; ring
        rw [e1, mul_pow, r2, one_mul] at q
        have : dt u (a v) * dt w (a v) = 0 := by
          rw [← hu, ← hw]; unfold dt at q ⊢; linear_combination -q
        rcases mul_eq_zero.1 this with k | k
        exacts [Or.inl k, Or.inr (Or.inl k)]
    · push Not at i
      obtain ⟨i, h⟩ := i
      rcases du hv i h with k | k
      exacts [Or.inl k, Or.inr (Or.inl k)]
  -- but no member is on an axis of the frame
  have su : dt (a s0) u = 0 := by unfold dt; rw [z0]; linarith
  have sw : dt (a r0) w = 0 := by unfold dt; rw [z0']; linarith
  have side : ∀ v ∈ S, ∃ i, SignField.Side (fun m => ⟪e m, vec (a v)⟫_ℝ) i := fun v hv => by
    have al : ∀ x : Fin 3 → ℝ, dt u x = 0 → dt w x = 0 → ∀ i, x i * ((u 1 * w 2 - u 2 * w 1) ^ 2 + (u 2 * w 0 - u 0 * w 2) ^ 2 + (u 0 * w 1 - u 1 * w 0) ^ 2) =
        ((u 1 * w 2 - u 2 * w 1) * x 0 + (u 2 * w 0 - u 0 * w 2) * x 1 + (u 0 * w 1 - u 1 * w 0) * x 2) * (![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0] : Fin 3 → ℝ) i := by
      intro x h1 h2 i
      unfold dt at h1 h2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
      · linear_combination (w 2 * (u 2 * w 0 - u 0 * w 2) - w 1 * (u 0 * w 1 - u 1 * w 0)) * (-h1) + (u 2 * (u 2 * w 0 - u 0 * w 2) - u 1 * (u 0 * w 1 - u 1 * w 0)) * h2
      · linear_combination (w 0 * (u 0 * w 1 - u 1 * w 0) - w 2 * (u 1 * w 2 - u 2 * w 1)) * (-h1) + (u 0 * (u 0 * w 1 - u 1 * w 0) - u 2 * (u 1 * w 2 - u 2 * w 1)) * h2
      · linear_combination (w 1 * (u 1 * w 2 - u 2 * w 1) - w 0 * (u 2 * w 0 - u 0 * w 2)) * (-h1) + (u 1 * (u 1 * w 2 - u 2 * w 1) - u 0 * (u 2 * w 0 - u 0 * w 2)) * h2
    have nn : 0 < (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 2 * w 0 - u 0 * w 2) ^ 2 + (u 0 * w 1 - u 1 * w 0) ^ 2 := by
      have h1 := mul_pos (pos (un 0)) (pos (wn 0)); have h2 := m.perp
      have : (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 2 * w 0 - u 0 * w 2) ^ 2 + (u 0 * w 1 - u 1 * w 0) ^ 2 = dt u u * dt w w - dt u w ^ 2 := by unfold dt; ring
      rw [this, h2]; linarith
    -- `v` is not at right angles to two of `u`, `w` and their product
    have n1 : ¬(dt u (a v) = 0 ∧ dt w (a v) = 0) := fun ⟨h1, h2⟩ => T.free hv ht (by
      have : 2 * dt (a v) (a t) = dt u (a v) + dt w (a v) := by rw [← hu, ← hw]; unfold dt; ring
      rw [h1, h2] at this; linarith)
    -- orthogonal to `w` and the product: along `u`
    have along : ∀ {p q : Fin 3 → ℝ}, 0 < dt p p → dt p q = 0 → ∀ {s : V}, s ∈ S → dt (a s) p = 0 → dt q (a v) = 0 →
        (p 1 * q 2 - p 2 * q 1) * a v 0 + (p 2 * q 0 - p 0 * q 2) * a v 1 + (p 0 * q 1 - p 1 * q 0) * a v 2 = 0 → 0 < dt q q → False := by
      intro p q pp pq s hs sp h1 h2 qq
      refine T.free hs hv ?_
      -- `|p|²|q|² v = (v·p)|q|² p`
      have e : ∀ i, dt p p * dt q q * a v i = dt p (a v) * dt q q * p i := fun i => by
        unfold dt at pq h1 ⊢
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · linear_combination (p 1 * q 2 - p 2 * q 1) * h2 + (q 0 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) * h1 + (q 0 * (p 0 * a v 0 + p 1 * a v 1 + p 2 * a v 2) * (-1) - (p 0 * (q 0 * a v 0 + q 1 * a v 1 + q 2 * a v 2)) + a v 0 * (p 0 * q 0 + p 1 * q 1 + p 2 * q 2)) * pq
        · linear_combination (p 2 * q 0 - p 0 * q 2) * h2 + (q 1 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) * h1 + (q 1 * (p 0 * a v 0 + p 1 * a v 1 + p 2 * a v 2) * (-1) - (p 1 * (q 0 * a v 0 + q 1 * a v 1 + q 2 * a v 2)) + a v 1 * (p 0 * q 0 + p 1 * q 1 + p 2 * q 2)) * pq
        · linear_combination (p 0 * q 1 - p 1 * q 0) * h2 + (q 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) * h1 + (q 2 * (p 0 * a v 0 + p 1 * a v 1 + p 2 * a v 2) * (-1) - (p 2 * (q 0 * a v 0 + q 1 * a v 1 + q 2 * a v 2)) + a v 2 * (p 0 * q 0 + p 1 * q 1 + p 2 * q 2)) * pq
      refine (mul_eq_zero.1 (?_ : dt p p * dt q q * dt (a s) (a v) = 0)).resolve_left (mul_pos pp qq).ne'
      have := e 0; have := e 1; have := e 2
      unfold dt at sp ⊢
      unfold dt at e
      linear_combination (a s 0) * e 0 + (a s 1) * e 1 + (a s 2) * e 2 + ((p 0 * a v 0 + p 1 * a v 1 + p 2 * a v 2) * (q 0 * q 0 + q 1 * q 1 + q 2 * q 2)) * sp
    have n2 : ¬(dt w (a v) = 0 ∧ (u 1 * w 2 - u 2 * w 1) * a v 0 + (u 2 * w 0 - u 0 * w 2) * a v 1 + (u 0 * w 1 - u 1 * w 0) * a v 2 = 0) := fun ⟨h1, h2⟩ =>
      along (pos (un 0)) m.perp hs0 su h1 h2 (pos (wn 0))
    have n3 : ¬(dt u (a v) = 0 ∧ (u 1 * w 2 - u 2 * w 1) * a v 0 + (u 2 * w 0 - u 0 * w 2) * a v 1 + (u 0 * w 1 - u 1 * w 0) * a v 2 = 0) := fun ⟨h1, h2⟩ =>
      along (pos (wn 0)) (by rw [dt_comm]; exact m.perp) hr0 sw h1 (by linear_combination -h2) (pos (un 0))
    rcases planes v hv with h | h | h
    · refine ⟨0, (e0 _).2 h, fun j hj => ?_⟩
      fin_cases j
      exacts [absurd rfl hj, fun k => n1 ⟨h, (e1 _).1 k⟩, fun k => n3 ⟨h, (e2 _).1 k⟩]
    · refine ⟨1, (e1 _).2 h, fun j hj => ?_⟩
      fin_cases j
      exacts [fun k => n1 ⟨(e0 _).1 k, h⟩, absurd rfl hj, fun k => n2 ⟨h, (e2 _).1 k⟩]
    · refine ⟨2, (e2 _).2 h, fun j hj => ?_⟩
      fin_cases j
      exacts [fun k => n3 ⟨(e0 _).1 k, h⟩, fun k => n2 ⟨(e1 _).1 k, h⟩, absurd rfl hj]
  -- the axis `F 0` is at right angles to neither `u` nor `w`
  obtain ⟨k, hk⟩ := frame_is_base T.A T.nc T.fail he side 0
  have d : ∀ c : Fin 3 → ℝ, c 0 ≠ 0 → dt c (a (F 0)) ≠ 0 := fun c h q => by
    have q : dt (a (F 0)) c = 0 := by rw [dt_comm]; exact q
    have e : dt (a (F 0)) c = a (F 0) 0 * c 0 := by unfold dt; rw [T.A.ax 0 1 (by decide), T.A.ax 0 2 (by decide)]; ring
    rw [e] at q
    exact h ((mul_eq_zero.1 q).resolve_left (T.A.axis_ne 0))
  by_cases k0 : k = 0
  · exact d w (wn 0) ((e1 _).1 (hk 1 (by rw [k0]; decide)))
  · exact d u (un 0) ((e0 _).1 (hk 0 (Ne.symm k0)))

end FieldRecovered
