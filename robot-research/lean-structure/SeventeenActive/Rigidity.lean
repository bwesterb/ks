import SeventeenActive.Table
import SeventeenActive.Statement

/-! # Every placement of the graph with sixteen active rays has the same coordinates

Not in the text of 030.  Take the base 0, 2, 4 as axes, with lengths such that the state is
`(1, 1, 1)`.  One ray more, 6, brings one number `s`; the right angles 5-12, 9-13 and 14-7 give the
three lengths and `3 s² = s + 1`. -/

open scoped InnerProductSpace
open TriangleRules FifteenActive

namespace SeventeenActive

/-- Three pairwise orthogonal vectors with squared lengths `f0`, `f1`, `f2`. -/
structure Frame (e : Fin 3 → E) (f0 f1 f2 : ℝ) : Prop where
  pos0 : 0 < f0
  pos1 : 0 < f1
  pos2 : 0 < f2
  n0 : ⟪e 0, e 0⟫_ℝ = f0
  n1 : ⟪e 1, e 1⟫_ℝ = f1
  n2 : ⟪e 2, e 2⟫_ℝ = f2
  o01 : ⟪e 0, e 1⟫_ℝ = 0
  o02 : ⟪e 0, e 2⟫_ℝ = 0
  o12 : ⟪e 1, e 2⟫_ℝ = 0

/-- The vector with coordinates `a`, `b`, `c`. -/
noncomputable def W (e : Fin 3 → E) (a b c : ℝ) : E := a • e 0 + b • e 1 + c • e 2

theorem smul_W (e : Fin 3 → E) (r a b c : ℝ) : r • W e a b c = W e (r * a) (r * b) (r * c) := by
  simp only [W, smul_add, smul_smul]

variable {e : Fin 3 → E} {f0 f1 f2 : ℝ}

theorem Frame.inner (h : Frame e f0 f1 f2) (a b c a' b' c' : ℝ) :
    ⟪W e a b c, W e a' b' c'⟫_ℝ = f0 * a * a' + f1 * b * b' + f2 * c * c' := by
  have o10 := symm0 h.o01
  have o20 := symm0 h.o02
  have o21 := symm0 h.o12
  simp only [W, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h.n0,
    h.n1, h.n2, h.o01, h.o02, h.o12, o10, o20, o21]
  ring

theorem Frame.ne (h : Frame e f0 f1 f2) {a b c : ℝ} (h' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : W e a b c ≠ 0 := by
  intro h0
  have h1 := h.inner a b c a b c
  rw [h0, inner_zero_left] at h1
  have p0 := h.pos0
  have p1 := h.pos1
  have p2 := h.pos2
  have q0 : 0 ≤ f0 * a * a := by nlinarith [mul_nonneg p0.le (mul_self_nonneg a)]
  have q1 : 0 ≤ f1 * b * b := by nlinarith [mul_nonneg p1.le (mul_self_nonneg b)]
  have q2 : 0 ≤ f2 * c * c := by nlinarith [mul_nonneg p2.le (mul_self_nonneg c)]
  have z0 : f0 * a * a = 0 := by linarith
  have z1 : f1 * b * b = 0 := by linarith
  have z2 : f2 * c * c = 0 := by linarith
  simp only [mul_eq_zero, p0.ne', p1.ne', p2.ne', false_or, or_self] at z0 z1 z2
  tauto

/-- Coordinates of a vector. -/
theorem coords {e : Fin 3 → E} (h0 : ∀ i, e i ≠ 0) (ho : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0) (u : E) :
    ∃ a b c, u = W e a b c := by
  have := mem_span_base (x := e) h0 (t := Finset.univ) ⟨by simp, fun a _ b _ h => ho a b h⟩ u
  rw [Finset.coe_univ, Set.image_univ, Submodule.mem_span_range_iff_exists_fun] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c 0, c 1, c 2, by rw [← hc, Fin.sum_univ_three]; rfl⟩

/-- A ray at right angles to two known rays that are at a right angle to one another. -/
theorem Frame.step (h : Frame e f0 f1 f2) {u v w : E} {a b c a' b' c' : ℝ} (m0 m1 m2 : ℝ)
    (hu : Dir u (W e a b c)) (hv : Dir v (W e a' b' c')) (nu : u ≠ 0) (nv : v ≠ 0) (nw : w ≠ 0)
    (uv : ⟪u, v⟫_ℝ = 0) (wu : ⟪w, u⟫_ℝ = 0) (wv : ⟪w, v⟫_ℝ = 0) (hm : m0 ≠ 0 ∨ m1 ≠ 0 ∨ m2 ≠ 0)
    (e1 : f0 * m0 * a + f1 * m1 * b + f2 * m2 * c = 0)
    (e2 : f0 * m0 * a' + f1 * m1 * b' + f2 * m2 * c' = 0) : Dir w (W e m0 m1 m2) :=
  dir_perp nu nv uv nw (h.ne hm) wu wv ((Dir.refl _).inner hu |>.2 (by rw [h.inner, e1]))
    ((Dir.refl _).inner hv |>.2 (by rw [h.inner, e2]))

/-- The partner of a known ray in a context of two rays; the state is `(1, 1, 1)`. -/
theorem Frame.mate (h : Frame e f0 f1 f2) {u v : E} {a b c : ℝ} (hu : Dir u (W e a b c))
    (nu : u ≠ 0) (uv : ⟪u, v⟫_ℝ = 0) (hv : ⟪v, W e 1 1 1⟫_ℝ ≠ 0)
    (hs : W e 1 1 1 ∈ Submodule.span ℝ {u, v}) {N P : ℝ}
    (hN : f0 * a * a + f1 * b * b + f2 * c * c = N) (hP : f0 * a + f1 * b + f2 * c = P) :
    Dir v (W e (N - P * a) (N - P * b) (N - P * c)) := by
  obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.1 hs
  obtain ⟨q, hq, rfl⟩ := hu
  have hN0 : N ≠ 0 := by
    rw [← hN, ← h.inner]; exact inner_self_ne_zero.2 (fun e => nu (by rw [e, smul_zero]))
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hrs
    apply hv
    rw [← hrs, real_inner_smul_right, real_inner_comm, uv, mul_zero]
  have k : P = r * q * N := by
    have h1 : ⟪W e 1 1 1, W e a b c⟫_ℝ = r * q * N := by
      rw [← hrs, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        h.inner, hN]
      rw [real_inner_smul_left] at uv
      rw [real_inner_comm, (mul_eq_zero.1 uv).resolve_left hq]; ring
    rw [h.inner] at h1; linarith
  refine ⟨(N * s)⁻¹, inv_ne_zero (mul_ne_zero hN0 hs0), ?_⟩
  rw [eq_inv_smul_iff₀ (mul_ne_zero hN0 hs0)]
  have h2 : s • v = W e 1 1 1 - (r * q) • W e a b c := by rw [← hrs, smul_smul]; abel
  rw [mul_smul, h2, k]
  simp only [W]
  module

/-- What the rigidity proof yields: the frame, and the first seven rays. -/
structure First (z : ℕ → E) (p : E) (e : Fin 3 → E) (s : ℝ) : Prop where
  state : p = W e 1 1 1
  d0 : Dir (z 0) (W e 1 0 0)
  d1 : Dir (z 1) (W e 0 1 1)
  d2 : Dir (z 2) (W e 0 1 0)
  d3 : Dir (z 3) (W e 1 0 1)
  d4 : Dir (z 4) (W e 0 0 1)
  d5 : Dir (z 5) (W e 1 1 0)
  d6 : Dir (z 6) (W e 0 (-s) 1)

theorem Placement16.first {z : ℕ → E} {p : E} (h : Placement16 z p)
    (hact : ∀ i ∈ Finset.range 16, ⟪z i, p⟫_ℝ ≠ 0) :
    ∃ e s m, 0 < m ∧ 0 < s ∧ 3 * s ^ 2 = s + 1 ∧
      Frame e (m * (s * (1 - s))) (m * (s ^ 2 - s + 1)) (m * ((s ^ 2 - s + 1) * (1 - s))) ∧
      First z p e s := by
  have ne : ∀ i, i < 16 → z i ≠ 0 := fun i hi => h.ne_zero i (Finset.mem_range.2 hi)
  have np : ∀ i j, i < 16 → j < 16 → i ≠ j → ¬Dir (z j) (z i) := by
    rintro i j hi hj hij ⟨r, -, e⟩
    exact h.not_parallel i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) hij r e
  have T : ∀ t ∈ triples16, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪z i, z j⟫_ℝ = 0 := h.triple
  have R : ∀ t ∈ pairs16, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪z i, z j⟫_ℝ = 0 := h.pair
  have sp : ∀ i j, ({i, j} : Finset ℕ) ∈ pairs16 → p ∈ Submodule.span ℝ {z i, z j} := by
    intro i j hp
    have := h.spans _ hp
    rwa [Finset.coe_pair, Set.image_pair] at this
  have o02 := T {0, 2, 4} (by decide) 0 (by decide) 2 (by decide) (by decide)
  have o04 := T {0, 2, 4} (by decide) 0 (by decide) 4 (by decide) (by decide)
  have o24 := T {0, 2, 4} (by decide) 2 (by decide) 4 (by decide) (by decide)
  -- the axes
  obtain ⟨a, b, c, hp⟩ := coords (e := ![z 0, z 2, z 4])
    (by intro i; fin_cases i; exacts [ne 0 (by norm_num), ne 2 (by norm_num), ne 4 (by norm_num)])
    (by
      have o20 := symm0 o02
      have o40 := symm0 o04
      have o42 := symm0 o24
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption) p
  simp only [W, Matrix.cons_val] at hp
  have ha : a ≠ 0 := by
    rintro rfl; apply hact 0 (by simp)
    rw [hp]; simp [inner_add_right, real_inner_smul_right, o02, o04]
  have hb : b ≠ 0 := by
    rintro rfl; apply hact 2 (by simp)
    rw [hp]; simp [inner_add_right, real_inner_smul_right, symm0 o02, o24]
  have hc : c ≠ 0 := by
    rintro rfl; apply hact 4 (by simp)
    rw [hp]; simp [inner_add_right, real_inner_smul_right, symm0 o04, symm0 o24]
  let e : Fin 3 → E := ![a • z 0, b • z 2, c • z 4]
  have hpe : p = W e 1 1 1 := by rw [hp]; simp [W, e]
  have e0 : e 0 ≠ 0 := smul_ne_zero ha (ne 0 (by norm_num))
  have e1 : e 1 ≠ 0 := smul_ne_zero hb (ne 2 (by norm_num))
  have e2 : e 2 ≠ 0 := smul_ne_zero hc (ne 4 (by norm_num))
  have p01 : ⟪e 0, e 1⟫_ℝ = 0 := by simp [e, real_inner_smul_left, real_inner_smul_right, o02]
  have p02 : ⟪e 0, e 2⟫_ℝ = 0 := by simp [e, real_inner_smul_left, real_inner_smul_right, o04]
  have p12 : ⟪e 1, e 2⟫_ℝ = 0 := by simp [e, real_inner_smul_left, real_inner_smul_right, o24]
  obtain ⟨n, hn⟩ : ∃ n, ⟪e 0, e 0⟫_ℝ = n := ⟨_, rfl⟩
  have hn0 : 0 < n := hn ▸ real_inner_self_pos.2 e0
  obtain ⟨Q, hQ⟩ : ∃ Q, ⟪e 1, e 1⟫_ℝ = n * Q := ⟨⟪e 1, e 1⟫_ℝ / n, by field_simp⟩
  obtain ⟨R', hR⟩ : ∃ R', ⟪e 2, e 2⟫_ℝ = n * R' := ⟨⟪e 2, e 2⟫_ℝ / n, by field_simp⟩
  have hQ0 : 0 < Q := (mul_pos_iff_of_pos_left hn0).1 (hQ ▸ real_inner_self_pos.2 e1)
  have hR0 : 0 < R' := (mul_pos_iff_of_pos_left hn0).1 (hR ▸ real_inner_self_pos.2 e2)
  have F : Frame e n (n * Q) (n * R') :=
    ⟨hn0, mul_pos hn0 hQ0, mul_pos hn0 hR0, hn, hQ, hR, p01, p02, p12⟩
  have cancel : ∀ {X : ℝ}, n * X = 0 → X = 0 := fun h => (mul_eq_zero.1 h).resolve_left hn0.ne'
  have d0 : Dir (z 0) (W e 1 0 0) := ⟨a⁻¹, inv_ne_zero ha, by simp [W, e, smul_smul, ha]⟩
  have d2 : Dir (z 2) (W e 0 1 0) := ⟨b⁻¹, inv_ne_zero hb, by simp [W, e, smul_smul, hb]⟩
  have d4 : Dir (z 4) (W e 0 0 1) := ⟨c⁻¹, inv_ne_zero hc, by simp [W, e, smul_smul, hc]⟩
  have scale : ∀ {u : E} {a b c : ℝ} (r a' b' c' : ℝ), Dir u (W e a b c) → r ≠ 0 → a = r * a' →
      b = r * b' → c = r * c' → Dir u (W e a' b' c') := by
    rintro u a b c r a' b' c' h hr rfl rfl rfl
    exact h.trans ⟨r, hr, by rw [smul_W]⟩
  have hs : ∀ j < 16, ⟪z j, W e 1 1 1⟫_ℝ ≠ 0 := fun j hj => by
    rw [← hpe]; exact hact j (Finset.mem_range.2 hj)
  have mate : ∀ i j, i < 16 → j < 16 → i ≠ j → ({i, j} : Finset ℕ) ∈ pairs16 → ∀ {a b c N P : ℝ},
      Dir (z i) (W e a b c) → n * a * a + n * Q * b * b + n * R' * c * c = N →
      n * a + n * Q * b + n * R' * c = P → Dir (z j) (W e (N - P * a) (N - P * b) (N - P * c)) :=
    fun i j hi hj hij hpr _ _ _ _ _ d hN hP => F.mate d (ne i hi)
      (R _ hpr i (by simp) j (by simp) hij) (hs j hj) (hpe ▸ sp i j hpr) hN hP
  have d1 : Dir (z 1) (W e 0 1 1) :=
    scale n _ _ _ (mate 0 1 (by norm_num) (by norm_num) (by norm_num) (by decide) d0 rfl rfl)
      hn0.ne' (by ring) (by ring) (by ring)
  have d3 : Dir (z 3) (W e 1 0 1) :=
    scale (n * Q) _ _ _ (mate 2 3 (by norm_num) (by norm_num) (by norm_num) (by decide) d2 rfl rfl)
      (mul_pos hn0 hQ0).ne' (by ring) (by ring) (by ring)
  have d5 : Dir (z 5) (W e 1 1 0) :=
    scale (n * R') _ _ _ (mate 4 5 (by norm_num) (by norm_num) (by norm_num) (by decide) d4 rfl rfl)
      (mul_pos hn0 hR0).ne' (by ring) (by ring) (by ring)
  have all : ∀ u, ∃ x y w, u = W e x y w := coords
    (by intro i; fin_cases i <;> assumption)
    (by
      have o20 := symm0 p01
      have o40 := symm0 p02
      have o42 := symm0 p12
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption)
  -- 6 = (0, t, 1)
  obtain ⟨t, d6⟩ : ∃ t, Dir (z 6) (W e 0 t 1) := by
    obtain ⟨x, y, w, h6⟩ := all (z 6)
    have h1 := T {0, 6, 10} (by decide) 6 (by decide) 0 (by decide) (by decide)
    rw [(Dir.refl _).inner d0, h6, F.inner] at h1
    have hx : x = 0 := cancel (by linarith)
    subst hx
    have hw : w ≠ 0 := by
      rintro rfl
      have hy : y ≠ 0 := by rintro rfl; exact ne 6 (by norm_num) (by rw [h6]; simp [W])
      exact np 2 6 (by norm_num) (by norm_num) (by norm_num)
        (Dir.trans ⟨y, hy, by rw [h6, smul_W]; simp⟩ d2.symm)
    exact ⟨y / w, w, hw, by rw [h6, smul_W, mul_div_cancel₀ _ hw]; simp⟩
  have d10 : Dir (z 10) (W e 0 R' (-(Q * t))) := F.step _ _ _ d0 d6 (ne 0 (by norm_num))
    (ne 6 (by norm_num)) (ne 10 (by norm_num))
    (T {0, 6, 10} (by decide) 0 (by decide) 6 (by decide) (by decide))
    (T {0, 6, 10} (by decide) 10 (by decide) 0 (by decide) (by decide))
    (T {0, 6, 10} (by decide) 10 (by decide) 6 (by decide) (by decide))
    (by right; left; exact hR0.ne') (by ring) (by ring)
  -- 11 = (-R, t, 1)
  have d11 : Dir (z 11) (W e (-R') t 1) := by
    obtain ⟨x, y, w, h11⟩ := all (z 11)
    have h1 := T {3, 8, 11} (by decide) 11 (by decide) 3 (by decide) (by decide)
    have h2 := T {10, 11, 12} (by decide) 11 (by decide) 10 (by decide) (by decide)
    rw [(Dir.refl _).inner d3, h11, F.inner] at h1
    rw [(Dir.refl _).inner d10, h11, F.inner] at h2
    have hx : x = w * -R' := by
      have := cancel (X := x + R' * w) (by linear_combination h1); linarith
    have hy : y = w * t := by
      have := cancel (X := (Q * R') * (y - w * t)) (by linear_combination h2)
      have := (mul_eq_zero.1 this).resolve_left (mul_pos hQ0 hR0).ne'
      linarith
    subst hx hy
    refine ⟨w, ?_, by rw [h11, smul_W, mul_one]⟩
    rintro rfl; exact ne 11 (by norm_num) (by rw [h11]; simp [W])
  have d12 : Dir (z 12) (W e (Q * t ^ 2 + R') (R' * t) R') := F.step _ _ _ d10 d11
    (ne 10 (by norm_num)) (ne 11 (by norm_num)) (ne 12 (by norm_num))
    (T {10, 11, 12} (by decide) 10 (by decide) 11 (by decide) (by decide))
    (T {10, 11, 12} (by decide) 12 (by decide) 10 (by decide) (by decide))
    (T {10, 11, 12} (by decide) 12 (by decide) 11 (by decide) (by decide))
    (by right; right; exact hR0.ne') (by ring) (by ring)
  -- the right angle 5-12
  have E1 : Q * t ^ 2 + R' + Q * R' * t = 0 := by
    have := T {5, 12, 13} (by decide) 12 (by decide) 5 (by decide) (by decide)
    rw [d12.inner d5, F.inner] at this
    exact cancel (by linear_combination this)
  have d8 : Dir (z 8) (W e (R' * Q * t) (R' * (R' + 1)) (-(Q * t))) := F.step _ _ _ d3 d11
    (ne 3 (by norm_num)) (ne 11 (by norm_num)) (ne 8 (by norm_num))
    (T {3, 8, 11} (by decide) 3 (by decide) 11 (by decide) (by decide))
    (T {3, 8, 11} (by decide) 8 (by decide) 3 (by decide) (by decide))
    (T {3, 8, 11} (by decide) 8 (by decide) 11 (by decide) (by decide))
    (by right; left; positivity) (by ring) (by ring)
  have d13 : Dir (z 13) (W e (-(Q * R')) R' (-(Q * t * (1 + Q)))) := F.step _ _ _ d5 d12
    (ne 5 (by norm_num)) (ne 12 (by norm_num)) (ne 13 (by norm_num))
    (T {5, 12, 13} (by decide) 5 (by decide) 12 (by decide) (by decide))
    (T {5, 12, 13} (by decide) 13 (by decide) 5 (by decide) (by decide))
    (T {5, 12, 13} (by decide) 13 (by decide) 12 (by decide) (by decide))
    (by right; left; exact hR0.ne') (by ring) (by linear_combination (-(n * Q * R')) * E1)
  have d9 := mate 8 9 (by norm_num) (by norm_num) (by norm_num) (by decide) d8 rfl rfl
  -- the right angle 9-13
  have E2 : R' = Q * (1 + t) := by
    have h1 := T {9, 13, 14} (by decide) 9 (by decide) 13 (by decide) (by decide)
    rw [d9.inner d13, F.inner] at h1
    have h2 : (n ^ 2 * Q ^ 2 * R' ^ 3 * (R' + 1)) * ((Q * (1 + t) - R') * (Q * t + 1 + t)) = 0 := by
      linear_combination h1 + (Q ^ 2 * R' ^ 2 * n ^ 2 * (Q + 1) * (R' + 1) * (t + 1)) * E1
    have h3 := (mul_eq_zero.1 h2).resolve_left (by positivity)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exfalso
      have h5 : t * (Q * t - R') = 0 := by linear_combination E1 - R' * h4
      rcases mul_eq_zero.1 h5 with h6 | h6
      · subst h6; linarith
      · nlinarith
  -- from here on `s = -t`
  obtain ⟨s, rfl⟩ : ∃ s, t = -s := ⟨-t, by ring⟩
  have hs1 : 0 < 1 - s := by
    have : 0 < Q * (1 - s) := by rw [sub_eq_add_neg, ← E2]; exact hR0
    exact (mul_pos_iff_of_pos_left hQ0).1 this
  have hw0 : 0 < s ^ 2 - s + 1 := by nlinarith [sq_nonneg (s - 1)]
  have E3 : Q * (s * (1 - s)) = s ^ 2 - s + 1 := by
    have : Q * (s ^ 2 - s + 1 - Q * (s * (1 - s))) = 0 := by
      linear_combination E1 - (1 - Q * s) * E2
    linarith [(mul_eq_zero.1 this).resolve_left hQ0.ne']
  have hs0 : 0 < s := by
    have h1 : 0 < (Q * (1 - s)) * s := by linarith
    exact (mul_pos_iff_of_pos_left (mul_pos hQ0 hs1)).1 h1
  have hRs : R' * s = s ^ 2 - s + 1 := by rw [E2]; linear_combination E3
  have hss : 0 < s * (1 - s) := mul_pos hs0 hs1
  obtain ⟨m, hm⟩ : ∃ m, n = m * (s * (1 - s)) := ⟨n / (s * (1 - s)), by field_simp⟩
  have hm0 : 0 < m := (mul_pos_iff_of_pos_right hss).1 (hm ▸ hn0)
  have g1 : n * Q = m * (s ^ 2 - s + 1) := by rw [hm]; linear_combination m * E3
  have g2 : n * R' = m * ((s ^ 2 - s + 1) * (1 - s)) := by
    rw [hm]; linear_combination m * (1 - s) * hRs
  rw [g1, g2, hm] at F
  rw [g1, g2, hm] at mate
  have d6' : Dir (z 6) (W e 0 (-s) 1) := d6
  have k11 : Dir (z 11) (W e (-(s ^ 2 - s + 1)) (-s ^ 2) s) :=
    scale s⁻¹ _ _ _ d11 (inv_ne_zero hs0.ne') (by rw [← hRs]; field_simp) (by field_simp)
      (by field_simp)
  have k10 : Dir (z 10) (W e 0 (1 - s) s) := F.step _ _ _ d0 d6' (ne 0 (by norm_num))
    (ne 6 (by norm_num)) (ne 10 (by norm_num))
    (T {0, 6, 10} (by decide) 0 (by decide) 6 (by decide) (by decide))
    (T {0, 6, 10} (by decide) 10 (by decide) 0 (by decide) (by decide))
    (T {0, 6, 10} (by decide) 10 (by decide) 6 (by decide) (by decide))
    (by right; left; exact hs1.ne') (by ring) (by ring)
  have k12 : Dir (z 12) (W e (-(s ^ 2 - s + 1)) (s * (1 - s)) (s - 1)) := F.step _ _ _ k10 k11
    (ne 10 (by norm_num)) (ne 11 (by norm_num)) (ne 12 (by norm_num))
    (T {10, 11, 12} (by decide) 10 (by decide) 11 (by decide) (by decide))
    (T {10, 11, 12} (by decide) 12 (by decide) 10 (by decide) (by decide))
    (T {10, 11, 12} (by decide) 12 (by decide) 11 (by decide) (by decide))
    (by right; left; exact hss.ne') (by ring) (by ring)
  have k13 : Dir (z 13) (W e ((1 - s) * (s ^ 2 - s + 1)) (-(s * (1 - s) ^ 2)) (-s)) :=
    F.step _ _ _ d5 k12 (ne 5 (by norm_num)) (ne 12 (by norm_num)) (ne 13 (by norm_num))
    (T {5, 12, 13} (by decide) 5 (by decide) 12 (by decide) (by decide))
    (T {5, 12, 13} (by decide) 13 (by decide) 5 (by decide) (by decide))
    (T {5, 12, 13} (by decide) 13 (by decide) 12 (by decide) (by decide))
    (by right; right; exact neg_ne_zero.2 hs0.ne') (by ring) (by ring)
  have k8 : Dir (z 8) (W e (-(s * (s ^ 2 - s + 1))) ((1 - s) * (s ^ 2 + 1)) (s ^ 2)) :=
    F.step _ _ _ d3 k11 (ne 3 (by norm_num)) (ne 11 (by norm_num)) (ne 8 (by norm_num))
    (T {3, 8, 11} (by decide) 3 (by decide) 11 (by decide) (by decide))
    (T {3, 8, 11} (by decide) 8 (by decide) 3 (by decide) (by decide))
    (T {3, 8, 11} (by decide) 8 (by decide) 11 (by decide) (by decide))
    (by right; right; positivity) (by ring) (by ring)
  have k7 : Dir (z 7) (W e (s ^ 2 - s + 1) ((1 - s) * (1 + s)) (s * (s + 1))) :=
    scale (m * (s ^ 2 - s + 1)) _ _ _ (mate 6 7 (by norm_num) (by norm_num) (by norm_num) (by decide) d6' rfl rfl)
      (by positivity) (by ring) (by ring) (by ring)
  have k9 : Dir (z 9) (W e (-((s + 1) * (s ^ 2 - s + 1))) (-s ^ 3) (s - 1)) :=
    scale (-(m * (1 - s) * (s ^ 2 + 1) * (s ^ 2 - s + 1))) _ _ _ (mate 8 9 (by norm_num) (by norm_num) (by norm_num) (by decide) k8 rfl rfl)
      (neg_ne_zero.2 (by positivity)) (by ring) (by ring) (by ring)
  have k14 : Dir (z 14) (W e (-((2 * s - 1) * (s ^ 2 - s + 1))) ((1 - s) * (2 * s ^ 2 - s + 1))
      (-(s * (1 - s)))) := F.step _ _ _ k9 k13
    (ne 9 (by norm_num)) (ne 13 (by norm_num)) (ne 14 (by norm_num))
    (T {9, 13, 14} (by decide) 9 (by decide) 13 (by decide) (by decide))
    (T {9, 13, 14} (by decide) 14 (by decide) 9 (by decide) (by decide))
    (T {9, 13, 14} (by decide) 14 (by decide) 13 (by decide) (by decide))
    (by right; right; exact neg_ne_zero.2 hss.ne') (by ring) (by ring)
  -- the right angle 14-7
  have E4 : 3 * s ^ 2 = s + 1 := by
    have h1 := T {7, 14, 15} (by decide) 14 (by decide) 7 (by decide) (by decide)
    rw [k14.inner k7, F.inner] at h1
    have h2 : (m * (1 - s) * (s ^ 2 - s + 1) ^ 2) * (3 * s ^ 2 - s - 1) = 0 := by
      linear_combination (-1) * h1
    linarith [(mul_eq_zero.1 h2).resolve_left (by positivity)]
  exact ⟨e, s, m, hm0, hs0, E4, F, hpe, d0, d1, d2, d3, d4, d5, d6'⟩

/-! ### The coordinates in whole numbers `a + b θ` -/

theorem theta_sq : theta ^ 2 = theta + 3 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  simp only [theta]; linear_combination h / 4

theorem theta_gt : 2 < theta := by
  have : (3 : ℝ) < Real.sqrt 13 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simp only [theta]; linarith

theorem Zt.val_eq_zero {x : Zt} : x.val = 0 ↔ x = ⟨0, 0⟩ := by
  constructor
  · intro h
    obtain ⟨a, b⟩ := x
    have hirr : Irrational (Real.sqrt 13) := by
      have := Nat.Prime.irrational_sqrt (show Nat.Prime 13 by norm_num); simpa using this
    simp only [Zt.val, theta] at h
    have hb : b = 0 := by
      by_contra hb
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      apply hirr
      refine ⟨-(2 * a + b : ℚ) / b, ?_⟩
      push_cast
      field_simp
      linarith
    subst hb
    simp at h
    rw [h]
  · rintro rfl; simp [Zt.val]

def Zt.add (x y : Zt) : Zt := ⟨x.a + y.a, x.b + y.b⟩
def Zt.mul (x y : Zt) : Zt := ⟨x.a * y.a + 3 * (x.b * y.b), x.a * y.b + x.b * y.a + x.b * y.b⟩

theorem Zt.val_add (x y : Zt) : (x.add y).val = x.val + y.val := by
  simp only [Zt.val, Zt.add]; push_cast; ring
theorem Zt.val_mul (x y : Zt) : (x.mul y).val = x.val * y.val := by
  simp only [Zt.val, Zt.mul]; push_cast; linear_combination (-(x.b * y.b) : ℝ) * theta_sq

/-- The form `3 x x' + 6 θ y y' + (4 θ - 6) z z'`. -/
def dotT (u v : Fin 3 → Zt) : Zt :=
  (((⟨3, 0⟩ : Zt).mul ((u 0).mul (v 0))).add ((⟨0, 6⟩ : Zt).mul ((u 1).mul (v 1)))).add
    ((⟨-6, 4⟩ : Zt).mul ((u 2).mul (v 2)))

/-- The table is the table of the coordinates. -/
theorem rowsG_fact : ∀ i ∈ Finset.range 25, ∀ j ∈ Finset.range 25,
    (dotT (grZ i) (grZ j) = ⟨0, 0⟩ ↔ bit rowsG i j = true) := by decide +kernel

theorem grZ_ne : ∀ i ∈ Finset.range 25, grZ i 0 ≠ ⟨0, 0⟩ ∨ grZ i 1 ≠ ⟨0, 0⟩ ∨ grZ i 2 ≠ ⟨0, 0⟩ := by
  decide +kernel

/-- The rays of the table in a given frame. -/
noncomputable def gr (e : Fin 3 → E) (i : ℕ) : E := W e (grZ i 0).val (grZ i 1).val (grZ i 2).val

/-- A frame with squared lengths `3 m`, `6 θ m`, `(4 θ - 6) m`. -/
def GFrame (e : Fin 3 → E) (m : ℝ) : Prop :=
  0 < m ∧ Frame e (m * 3) (m * (6 * theta)) (m * (4 * theta - 6))

theorem gr_zero {e : Fin 3 → E} {m : ℝ} (h : GFrame e m) {i j : ℕ} (hi : i < 25) (hj : j < 25) :
    ⟪gr e i, gr e j⟫_ℝ = 0 ↔ bit rowsG i j = true := by
  rw [← rowsG_fact i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj), ← Zt.val_eq_zero, gr, gr,
    h.2.inner]
  have : m * 3 * (grZ i 0).val * (grZ j 0).val + m * (6 * theta) * (grZ i 1).val * (grZ j 1).val +
      m * (4 * theta - 6) * (grZ i 2).val * (grZ j 2).val = m * (dotT (grZ i) (grZ j)).val := by
    simp only [dotT, Zt.val_add, Zt.val_mul]
    simp only [show Zt.val ⟨3, 0⟩ = 3 by simp [Zt.val], show Zt.val ⟨0, 6⟩ = 6 * theta by simp [Zt.val],
      show Zt.val ⟨-6, 4⟩ = 4 * theta - 6 by simp [Zt.val]; ring]
    ring
  rw [this, mul_eq_zero]
  exact or_iff_right h.1.ne'

theorem gr_ne {e : Fin 3 → E} {m : ℝ} (h : GFrame e m) {i : ℕ} (hi : i < 25) : gr e i ≠ 0 :=
  h.2.ne (by simpa only [Ne, Zt.val_eq_zero] using grZ_ne i (Finset.mem_range.2 hi))

/-- **Rigidity of the graph with sixteen active rays** (not in the text).  Every placement whose rays
are active is, up to lengths, the table `grZ` in some orthogonal frame with squared lengths
proportional to `3`, `6 θ`, `4 θ - 6`. -/
theorem Placement16.rigid {z : ℕ → E} {p : E} (h : Placement16 z p)
    (hact : ∀ i ∈ Finset.range 16, ⟪z i, p⟫_ℝ ≠ 0) :
    ∃ e m, GFrame e m ∧ p = gr e 21 ∧ ∀ i ∈ Finset.range 16, Dir (z i) (gr e i) := by
  obtain ⟨e, s, m, hm, hs, hss, F, hd⟩ := h.first hact
  have hst : 3 * s = theta := by
    have h1 : (3 * s - theta) * (3 * s + theta - 1) = 0 := by linear_combination 3 * hss - theta_sq
    have := theta_gt
    linarith [(mul_eq_zero.1 h1).resolve_right (by linarith)]
  have hG : GFrame e (m * (2 * theta - 3) / 27) := by
    refine ⟨by have := theta_gt; have : 0 < 2 * theta - 3 := by linarith
               positivity, ?_⟩
    convert F using 1
    · rw [← hst]; linear_combination (m / 3) * hss
    · rw [← hst]; linear_combination (m) * hss
    · have h3 : s ^ 3 = (s ^ 2 + s) / 3 := by linear_combination (s / 3) * hss
      rw [← hst]; ring_nf; rw [h3]; ring_nf; linear_combination (m / 3) * hss
  have hp : p = gr e 21 := by rw [hd.state]; simp [gr, grZ, Zt.val]
  refine ⟨e, _, hG, hp, ?_⟩
  have ne : ∀ i, i < 16 → z i ≠ 0 := fun i hi => h.ne_zero i (Finset.mem_range.2 hi)
  have T : ∀ t ∈ triples16, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪z i, z j⟫_ℝ = 0 := h.triple
  have R : ∀ t ∈ pairs16, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪z i, z j⟫_ℝ = 0 := h.pair
  -- a right angle of the table between a table ray and a known ray
  have o : ∀ {k i}, k < 25 → i < 16 → bit rowsG k i = true → Dir (z i) (gr e i) →
      ⟪gr e k, z i⟫_ℝ = 0 := fun hk hi hb d =>
    ((Dir.refl _).inner d).2 ((gr_zero hG hk (by omega)).2 hb)
  have step : ∀ i j k, i < 16 → j < 16 → k < 16 → i ≠ j → k ≠ i → k ≠ j →
      ({i, j, k} : Finset ℕ) ∈ triples16 → bit rowsG k i = true → bit rowsG k j = true →
      Dir (z i) (gr e i) → Dir (z j) (gr e j) → Dir (z k) (gr e k) :=
    fun i j k hi hj hk hij hki hkj ht b1 b2 di dj =>
      dir_perp (ne i hi) (ne j hj) (T _ ht i (by simp) j (by simp) hij) (ne k hk)
        (gr_ne hG (by omega)) (T _ ht k (by simp) i (by simp) hki)
        (T _ ht k (by simp) j (by simp) hkj) (o (by omega) hi b1 di) (o (by omega) hj b2 dj)
  -- the partner of `i`, with the third ray `c` of the base
  have mate : ∀ i j c, i < 16 → j < 16 → c < 25 → i ≠ j → ({i, j} : Finset ℕ) ∈ pairs16 →
      bit rowsG c i = true → bit rowsG c 21 = true → bit rowsG j i = true → bit rowsG j c = true →
      Dir (z i) (gr e i) → Dir (z j) (gr e j) := by
    intro i j c hi hj hc hij hpr b1 b2 b3 b4 di
    have ci := o hc hi b1 di
    have hs := h.spans _ hpr
    rw [Finset.coe_pair, Set.image_pair] at hs
    obtain ⟨r, q, hrq⟩ := Submodule.mem_span_pair.1 hs
    have oij := R _ hpr i (by simp) j (by simp) hij
    have hq : q ≠ 0 := by
      rintro rfl
      apply hact j (Finset.mem_range.2 hj)
      rw [← hrq, zero_smul, add_zero, real_inner_smul_right, symm0 oij, mul_zero]
    have cj : ⟪z j, gr e c⟫_ℝ = 0 := by
      have h1 : ⟪gr e c, p⟫_ℝ = 0 := by rw [hp]; exact (gr_zero hG hc (by norm_num)).2 b2
      rw [← hrq, inner_add_right, real_inner_smul_right, real_inner_smul_right, ci, mul_zero,
        zero_add] at h1
      exact symm0 ((mul_eq_zero.1 h1).resolve_left hq)
    exact dir_perp (ne i hi) (gr_ne hG hc) (symm0 ci) (ne j hj) (gr_ne hG (by omega)) (symm0 oij) cj
      (o (by omega) hi b3 di) ((gr_zero hG (by omega) hc).2 b4)
  have ex : ∀ {u : E} {a b c : ℝ} {i : ℕ} (r : ℝ), r ≠ 0 → Dir u (W e a b c) → a = r * (grZ i 0).val →
      b = r * (grZ i 1).val → c = r * (grZ i 2).val → Dir u (gr e i) := by
    rintro u a b c i r hr d rfl rfl rfl
    exact d.trans ⟨r, hr, by rw [gr, smul_W]⟩
  have d0 : Dir (z 0) (gr e 0) := ex 1 one_ne_zero hd.d0 (by simp [grZ, Zt.val])
    (by simp [grZ, Zt.val]) (by simp [grZ, Zt.val])
  have d1 : Dir (z 1) (gr e 1) := ex 1 one_ne_zero hd.d1 (by simp [grZ, Zt.val])
    (by simp [grZ, Zt.val]) (by simp [grZ, Zt.val])
  have d2 : Dir (z 2) (gr e 2) := ex 1 one_ne_zero hd.d2 (by simp [grZ, Zt.val])
    (by simp [grZ, Zt.val]) (by simp [grZ, Zt.val])
  have d3 : Dir (z 3) (gr e 3) := ex 1 one_ne_zero hd.d3 (by simp [grZ, Zt.val])
    (by simp [grZ, Zt.val]) (by simp [grZ, Zt.val])
  have d4 : Dir (z 4) (gr e 4) := ex 1 one_ne_zero hd.d4 (by simp [grZ, Zt.val])
    (by simp [grZ, Zt.val]) (by simp [grZ, Zt.val])
  have d5 : Dir (z 5) (gr e 5) := ex 1 one_ne_zero hd.d5 (by simp [grZ, Zt.val])
    (by simp [grZ, Zt.val]) (by simp [grZ, Zt.val])
  have d6 : Dir (z 6) (gr e 6) := ex (1 / 3) (by norm_num) hd.d6 (by simp [grZ, Zt.val])
    (by simp [grZ, Zt.val]; linarith) (by simp [grZ, Zt.val])
  have d10 : Dir (z 10) (gr e 10) := by
    apply step 0 6 10 <;> first | assumption | decide +kernel
  have d11 : Dir (z 11) (gr e 11) := dir_perp' (ne 10 (by norm_num))
    (h.not_parallel 10 (by decide) 3 (by decide) (by decide)) (ne 11 (by norm_num))
    (gr_ne hG (by norm_num)) (T {3, 8, 11} (by decide) 11 (by decide) 3 (by decide) (by decide))
    (T {10, 11, 12} (by decide) 11 (by decide) 10 (by decide) (by decide))
    (o (by norm_num) (by norm_num) (by decide +kernel) d3)
    (o (by norm_num) (by norm_num) (by decide +kernel) d10)
  have d8 : Dir (z 8) (gr e 8) := by
    apply step 3 11 8 <;> first | assumption | decide +kernel
  have d12 : Dir (z 12) (gr e 12) := by
    apply step 10 11 12 <;> first | assumption | decide +kernel
  have d13 : Dir (z 13) (gr e 13) := by
    apply step 5 12 13 <;> first | assumption | decide +kernel
  have d9 : Dir (z 9) (gr e 9) := by
    apply mate 8 9 20 <;> first | assumption | decide +kernel
  have d7 : Dir (z 7) (gr e 7) := by
    apply mate 6 7 19 <;> first | assumption | decide +kernel
  have d14 : Dir (z 14) (gr e 14) := by
    apply step 9 13 14 <;> first | assumption | decide +kernel
  have d15 : Dir (z 15) (gr e 15) := by
    apply step 7 14 15 <;> first | assumption | decide +kernel
  intro i hi
  have hi := Finset.mem_range.1 hi
  interval_cases i <;> assumption

/-- The right angle 1-15 of the text follows from the twelve contexts. -/
theorem Placement16.extra {z : ℕ → E} {p : E} (h : Placement16 z p)
    (hact : ∀ i ∈ Finset.range 16, ⟪z i, p⟫_ℝ ≠ 0) : ⟪z 1, z 15⟫_ℝ = 0 := by
  obtain ⟨e, m, hG, -, d⟩ := h.rigid hact
  exact ((d 1 (by decide)).inner (d 15 (by decide))).2
    ((gr_zero hG (by norm_num) (by norm_num)).2 (by decide +kernel))

end SeventeenActive
