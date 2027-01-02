import SixUntouched.Statement

/-! # Five marks that two rays cannot cause (math-model 107w, section 2) -/

open scoped InnerProductSpace
open TriangleRules Finset

namespace FourMarksNine

/-- Coordinates with respect to three orthonormal vectors. -/
theorem expand {e : Fin 3 → E} (he : Orthonormal ℝ e) (y : E) : y = ∑ j, ⟪e j, y⟫_ℝ • e j := by
  let b₀ := basisOfOrthonormalOfCardEqFinrank he (by simp)
  have hb : ⇑b₀ = e := coe_basisOfOrthonormalOfCardEqFinrank he (by simp)
  let b := b₀.toOrthonormalBasis (by rw [hb]; exact he)
  have hb' : ∀ j, b j = e j := fun j => by rw [Module.Basis.coe_toOrthonormalBasis, hb]
  have := b.sum_repr' y
  simp only [hb'] at this; exact this.symm

theorem inner_expand {e : Fin 3 → E} (he : Orthonormal ℝ e) (y z : E) : ⟪y, z⟫_ℝ = ∑ j, ⟪e j, y⟫_ℝ * ⟪e j, z⟫_ℝ := by
  conv_lhs => rw [expand he y]
  rw [sum_inner]; exact sum_congr rfl fun j _ => by rw [real_inner_smul_left]

/-- **The five marks**: `s`, `p`, `q` orthonormal; `n` three vectors with equal products, the same product with `s`, not zero, and only the zero vector is orthogonal to all three. -/
structure Marks (s p q : E) (n : Fin 3 → E) (c m : ℝ) : Prop where
  frame : Orthonormal ℝ ![s, p, q]
  c0 : c ≠ 0
  ns : ∀ i, ⟪s, n i⟫_ℝ = c
  nn : ∀ i j, i ≠ j → ⟪n i, n j⟫_ℝ = m
  ne : ∀ i j, i ≠ j → n i ≠ n j
  span : ∀ w : E, (∀ i, ⟪w, n i⟫_ℝ = 0) → w = 0

variable {s p q : E} {n : Fin 3 → E} {c m : ℝ}

theorem Marks.swap (h : Marks s p q n c m) : Marks s q p n c m := by
  refine ⟨?_, h.c0, h.ns, h.nn, h.ne, h.span⟩
  have := h.frame.comp (Equiv.swap (1 : Fin 3) 2) (Equiv.injective _)
  convert this using 1; ext i : 1; fin_cases i <;> rfl

theorem Marks.ex (h : Marks s p q n c m) (y z : E) : ⟪y, z⟫_ℝ = ⟪s, y⟫_ℝ * ⟪s, z⟫_ℝ + ⟪p, y⟫_ℝ * ⟪p, z⟫_ℝ + ⟪q, y⟫_ℝ * ⟪q, z⟫_ℝ := by
  have := inner_expand h.frame y z
  simpa [Fin.sum_univ_three] using this

theorem Marks.zero (h : Marks s p q n c m) {y : E} (a : ⟪s, y⟫_ℝ = 0) (b : ⟪p, y⟫_ℝ = 0) (d : ⟪q, y⟫_ℝ = 0) : y = 0 := by
  have := h.ex y y; rw [a, b, d] at this; exact inner_self_eq_zero.1 (this.trans (by ring))

/-- If `u` is orthogonal to `n i`, `n j`, `p`, and `v` to `n k`, `q`, then `v` is a multiple of `p`. -/
theorem Marks.core (h : Marks s p q n c m) {u v : E} (u0 : u ≠ 0) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (ui : ⟪u, n i⟫_ℝ = 0) (uj : ⟪u, n j⟫_ℝ = 0) (up : ⟪p, u⟫_ℝ = 0)
    (vk : ⟪v, n k⟫_ℝ = 0) (vq : ⟪q, v⟫_ℝ = 0) : ∃ r : ℝ, v = r • p := by
  have a1 := h.ex u (n i); have a2 := h.ex u (n j)
  rw [ui, up, h.ns] at a1; rw [uj, up, h.ns] at a2
  have uq : ⟪q, u⟫_ℝ ≠ 0 := fun e => by
    rw [e] at a1
    have : ⟪s, u⟫_ℝ = 0 := by have := h.c0; have q : ⟪s, u⟫_ℝ * c = 0 := by linarith
                              exact (mul_eq_zero.1 q).resolve_right this
    exact u0 (h.zero this up e)
  have dq : ⟪q, n i⟫_ℝ = ⟪q, n j⟫_ℝ := mul_left_cancel₀ uq (by linarith)
  have b1 := h.ex (n i) (n k); have b2 := h.ex (n j) (n k)
  rw [h.nn i k ik, h.ns, h.ns] at b1; rw [h.nn j k jk, h.ns, h.ns, ← dq] at b2
  have dp : ⟪p, n i⟫_ℝ ≠ ⟪p, n j⟫_ℝ := fun e => h.ne i j ij (sub_eq_zero.1 (h.zero (by rw [inner_sub_right, h.ns, h.ns, sub_self]) (by rw [inner_sub_right, e, sub_self]) (by rw [inner_sub_right, dq, sub_self])))
  have pk : ⟪p, n k⟫_ℝ = 0 := by
    have : (⟪p, n i⟫_ℝ - ⟪p, n j⟫_ℝ) * ⟪p, n k⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 dp)
  have c1 := h.ex v (n k)
  rw [vk, pk, vq, h.ns] at c1
  have vs : ⟪s, v⟫_ℝ = 0 := (mul_eq_zero.1 (show ⟪s, v⟫_ℝ * c = 0 by linarith)).resolve_right h.c0
  have pp : ⟪p, p⟫_ℝ = 1 := by have := h.frame.1 1; simp at this; rw [real_inner_self_eq_norm_sq, this]; norm_num
  have ps : ⟪s, p⟫_ℝ = 0 := by have := h.frame.2 (show (0 : Fin 3) ≠ 1 by decide); simpa using this
  have pq : ⟪q, p⟫_ℝ = 0 := by have := h.frame.2 (show (2 : Fin 3) ≠ 1 by decide); simpa using this
  refine ⟨⟪p, v⟫_ℝ, sub_eq_zero.1 (h.zero ?_ ?_ ?_)⟩ <;> rw [inner_sub_right, real_inner_smul_right]
  · rw [vs, ps]; ring
  · rw [pp]; ring
  · rw [vq, pq]; ring

/-- `u` takes two of the three `n`, `v` the third. -/
theorem Marks.two (h : Marks s p q n c m) {u v : E} (u0 : u ≠ 0) (v0 : v ≠ 0) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (ui : ⟪u, n i⟫_ℝ = 0) (uj : ⟪u, n j⟫_ℝ = 0) (vk : ⟪v, n k⟫_ℝ = 0)
    (hp : ⟪p, u⟫_ℝ = 0 ∨ ⟪p, v⟫_ℝ = 0) (hq : ⟪q, u⟫_ℝ = 0 ∨ ⟪q, v⟫_ℝ = 0) : ∃ r : ℝ, v = r • p ∨ v = r • q := by
  have both : ∀ w : E, w ≠ 0 → ∀ k, ⟪w, n k⟫_ℝ = 0 → ⟪p, w⟫_ℝ = 0 → ⟪q, w⟫_ℝ = 0 → False := fun w w0 k a b d => by
    have := h.ex w (n k); rw [a, b, d, h.ns] at this
    exact w0 (h.zero ((mul_eq_zero.1 (show ⟪s, w⟫_ℝ * c = 0 by linarith)).resolve_right h.c0) b d)
  rcases hp with a | a <;> rcases hq with b | b
  · exact (both u u0 i ui a b).elim
  · obtain ⟨r, e⟩ := h.core u0 ij ik jk ui uj a vk b; exact ⟨r, Or.inl e⟩
  · obtain ⟨r, e⟩ := h.swap.core u0 ij ik jk ui uj b vk a; exact ⟨r, Or.inr e⟩
  · exact (both v v0 k vk a b).elim

/-- **Section 2**: if each of the five marks is orthogonal to `u` or to `v`, then one of the two is a multiple of `p` or of `q`. -/
theorem Marks.section_two (h : Marks s p q n c m) {u v : E} (u0 : u ≠ 0) (v0 : v ≠ 0) (hn : ∀ i, ⟪u, n i⟫_ℝ = 0 ∨ ⟪v, n i⟫_ℝ = 0) (hp : ⟪p, u⟫_ℝ = 0 ∨ ⟪p, v⟫_ℝ = 0) (hq : ⟪q, u⟫_ℝ = 0 ∨ ⟪q, v⟫_ℝ = 0) :
    ∃ r : ℝ, (u = r • p ∨ u = r • q) ∨ v = r • p ∨ v = r • q := by
  have A := fun {i j k : Fin 3} ij ik jk a b d => h.two (i := i) (j := j) (k := k) u0 v0 ij ik jk a b d hp hq
  have B := fun {i j k : Fin 3} ij ik jk a b d => h.two (i := i) (j := j) (k := k) v0 u0 ij ik jk a b d hp.symm hq.symm
  have a' : (∃ r : ℝ, v = r • p ∨ v = r • q) → ∃ r : ℝ, (u = r • p ∨ u = r • q) ∨ v = r • p ∨ v = r • q := fun ⟨r, e⟩ => ⟨r, Or.inr e⟩
  have b' : (∃ r : ℝ, u = r • p ∨ u = r • q) → ∃ r : ℝ, (u = r • p ∨ u = r • q) ∨ v = r • p ∨ v = r • q := fun ⟨r, e⟩ => ⟨r, Or.inl e⟩
  rcases hn 0 with x0 | x0 <;> rcases hn 1 with x1 | x1 <;> rcases hn 2 with x2 | x2
  · exact absurd (h.span u fun i => by fin_cases i <;> assumption) u0
  · exact a' (A (by decide) (by decide) (by decide) x0 x1 x2)
  · exact a' (A (by decide) (by decide) (by decide) x0 x2 x1)
  · exact b' (B (by decide) (by decide) (by decide) x1 x2 x0)
  · exact a' (A (by decide) (by decide) (by decide) x1 x2 x0)
  · exact b' (B (by decide) (by decide) (by decide) x0 x2 x1)
  · exact b' (B (by decide) (by decide) (by decide) x0 x1 x2)
  · exact absurd (h.span v fun i => by fin_cases i <;> assumption) v0

/-! ### The two stars -/

/-- `t = (√5 - 3) / 2`. -/
noncomputable def gt : ℝ := (Real.sqrt 5 - 3) / 2

theorem gt_sq : gt ^ 2 + 3 * gt + 1 = 0 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num); unfold gt; nlinarith

theorem gt_lt : gt < 0 ∧ -1 < gt := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num); have := Real.sqrt_nonneg 5
  unfold gt; constructor <;> nlinarith

/-- `α e i + β e (i+1) + γ e (i+2)`. -/
noncomputable def cyc (e : Fin 3 → E) (a b c : ℝ) (i : Fin 3) : E := a • e i + b • e (i + 1) + c • e (i + 2)

theorem inner_cyc {e : Fin 3 → E} (a b c : ℝ) (i : Fin 3) (y : E) : ⟪cyc e a b c i, y⟫_ℝ = a * ⟪e i, y⟫_ℝ + b * ⟪e (i + 1), y⟫_ℝ + c * ⟪e (i + 2), y⟫_ℝ := by
  unfold cyc; rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]

theorem coord_cyc {e : Fin 3 → E} (he : Orthonormal ℝ e) (a b c : ℝ) (i : Fin 3) :
    ⟪e i, cyc e a b c i⟫_ℝ = a ∧ ⟪e (i + 1), cyc e a b c i⟫_ℝ = b ∧ ⟪e (i + 2), cyc e a b c i⟫_ℝ = c := by
  have h1 : ∀ i, ⟪e i, e i⟫_ℝ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, he.1 i]; norm_num
  have h0 : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j ij => he.2 ij
  refine ⟨?_, ?_, ?_⟩ <;> rw [real_inner_comm, inner_cyc]
  · rw [h1, h0 (i + 1) i (by revert i; decide), h0 (i + 2) i (by revert i; decide)]; ring
  · rw [h1, h0 i (i + 1) (by revert i; decide), h0 (i + 2) (i + 1) (by revert i; decide)]; ring
  · rw [h1, h0 i (i + 2) (by revert i; decide), h0 (i + 1) (i + 2) (by revert i; decide)]; ring

theorem eq_of_coords {e : Fin 3 → E} (he : Orthonormal ℝ e) {y z : E} (i : Fin 3) (a : ⟪e i, y⟫_ℝ = ⟪e i, z⟫_ℝ) (b : ⟪e (i + 1), y⟫_ℝ = ⟪e (i + 1), z⟫_ℝ) (c : ⟪e (i + 2), y⟫_ℝ = ⟪e (i + 2), z⟫_ℝ) : y = z := by
  rw [expand he y, expand he z]; refine sum_congr rfl fun j _ => ?_
  have : j = i ∨ j = i + 1 ∨ j = i + 2 := (by decide : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2) i j
  rcases this with rfl | rfl | rfl
  exacts [by rw [a], by rw [b], by rw [c]]

/-- The third ray of the pair `(1, t, 1+t)`, `(1, 1, -1)`. -/
theorem third {e : Fin 3 → E} (he : Orthonormal ℝ e) (i : Fin 3) {y : E} (h1 : ⟪cyc e 1 gt (1 + gt) i, y⟫_ℝ = 0) (h2 : ⟪cyc e 1 1 (-1) i, y⟫_ℝ = 0) :
    y = (⟪e (i + 2), y⟫_ℝ / (1 - gt)) • cyc e (-1 - 2 * gt) (2 + gt) (1 - gt) i := by
  rw [inner_cyc] at h1 h2
  obtain ⟨c0, c1, c2⟩ := coord_cyc he (-1 - 2 * gt) (2 + gt) (1 - gt) i
  have t0 : 1 - gt ≠ 0 := by have := gt_lt; linarith [this.1]
  refine eq_of_coords he i ?_ ?_ ?_ <;> rw [real_inner_smul_right]
  · rw [c0]; field_simp; linear_combination (-gt) * h2 + h1
  · rw [c1]; field_simp; linear_combination h2 - h1
  · rw [c2]; field_simp

theorem circulant {a b c y0 y1 y2 : ℝ} (S : 0 < a + b + c) (n : a ≠ b) (h0 : a * y0 + b * y1 + c * y2 = 0) (h1 : c * y0 + a * y1 + b * y2 = 0) (h2 : b * y0 + c * y1 + a * y2 = 0) :
    y0 = 0 ∧ y1 = 0 ∧ y2 = 0 := by
  have D : 0 < (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) := mul_pos S (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 n), sq_nonneg (b - c), sq_nonneg (c - a)])
  refine ⟨?_, ?_, ?_⟩ <;> refine (mul_eq_zero.1 ?_).resolve_left D.ne'
  · linear_combination (a ^ 2 - b * c) * h0 + (c ^ 2 - a * b) * h1 + (b ^ 2 - a * c) * h2
  · linear_combination (b ^ 2 - a * c) * h0 + (a ^ 2 - b * c) * h1 + (c ^ 2 - a * b) * h2
  · linear_combination (c ^ 2 - a * b) * h0 + (b ^ 2 - a * c) * h1 + (a ^ 2 - b * c) * h2

/-- **The five marks of the two stars.** -/
theorem marks_of_stars {e : Fin 3 → E} (he : Orthonormal ℝ e) {s p q : E} (hf : Orthonormal ℝ ![s, p, q]) {r : ℝ} (r0 : r ≠ 0) (hs : s = r • cyc e 1 1 1 0) :
    Marks s p q (fun i => cyc e (-1 - 2 * gt) (2 + gt) (1 - gt) i) (r * (2 - 2 * gt)) ((-1 - 2 * gt) * (2 + gt) + (2 + gt) * (1 - gt) + (1 - gt) * (-1 - 2 * gt)) := by
  have g := gt_lt; have g2 := gt_sq
  have C := fun i => coord_cyc he (-1 - 2 * gt) (2 + gt) (1 - gt) i
  have v0 := C 0; have v1 := C 1; have v2 := C 2
  simp only [show (0 : Fin 3) + 1 = 1 by rfl, show (0 : Fin 3) + 2 = 2 by rfl, show (1 : Fin 3) + 1 = 2 by rfl, show (1 : Fin 3) + 2 = 0 by rfl, show (2 : Fin 3) + 1 = 0 by rfl, show (2 : Fin 3) + 2 = 1 by rfl] at v0 v1 v2
  have ip : ∀ w y : E, ⟪w, y⟫_ℝ = ⟪e 0, w⟫_ℝ * ⟪e 0, y⟫_ℝ + ⟪e 1, w⟫_ℝ * ⟪e 1, y⟫_ℝ + ⟪e 2, w⟫_ℝ * ⟪e 2, y⟫_ℝ := fun w y => by rw [inner_expand he, Fin.sum_univ_three]
  refine ⟨hf, mul_ne_zero r0 (by intro k; linarith [g.1]), fun i => ?_, fun i j ij => ?_, fun i j ij k => ?_, fun w hw => ?_⟩
  · rw [hs, real_inner_smul_left, inner_cyc]; simp only [show (0 : Fin 3) + 1 = 1 by rfl, show (0 : Fin 3) + 2 = 2 by rfl]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v0, v1, v2] <;> ring
  · rw [ip]; fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v0, v1, v2] <;> ring)
  · have a := congrArg (fun y => ⟪e 0, y⟫_ℝ) k; have b := congrArg (fun y => ⟪e 1, y⟫_ℝ) k
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v0, v1, v2] at a b; linarith [g.1, g.2])
  · have a := hw 0; have b := hw 1; have c := hw 2
    rw [ip, v0.1, v0.2.1, v0.2.2] at a; rw [ip, v1.1, v1.2.1, v1.2.2] at b; rw [ip, v2.1, v2.2.1, v2.2.2] at c
    have k := circulant (a := -1 - 2 * gt) (b := 2 + gt) (c := 1 - gt) (by linarith [g.1]) (by intro k; linarith [g.2]) (y0 := ⟪e 0, w⟫_ℝ) (y1 := ⟪e 1, w⟫_ℝ) (y2 := ⟪e 2, w⟫_ℝ) (by linarith) (by linarith) (by linarith)
    refine eq_of_coords he 0 ?_ ?_ ?_ <;> rw [inner_zero_right]
    exacts [k.1, k.2.1, k.2.2]

end FourMarksNine
