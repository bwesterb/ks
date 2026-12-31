import ExceptionalProducts.CosField
import EqualProducts.Geometry
/-!
# Section 1 of 050c: the shapes, if the pairs in bases have equal products
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

theorem equalPair_iff {p q : E} : EqualPair b p q ↔ EqProd (co b p) (co b q) := Iff.rfl

theorem equalPair_D {p q : E} {i j k : Fin 3} (d : D i j k) :
    EqualPair b p q ↔ absProd b p q i = absProd b p q j ∨ absProd b p q i = absProd b p q k ∨ absProd b p q j = absProd b p q k := by
  have key : ∀ f : Fin 3 → ℝ, (f 0 = f 1 ∨ f 0 = f 2 ∨ f 1 = f 2) ↔ (f i = f j ∨ f i = f k ∨ f j = f k) := by
    intro f
    revert d; unfold D
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> constructor <;> rintro (h | h | h) <;> simp [h]
  exact key _

theorem orth_co {p q : E} : ⟪p, q⟫_ℝ = 0 ↔ EqualProducts.dot (co b p) (co b q) = 0 := orth_iff b p q

theorem EqualPair.symm' {p q : E} (h : EqualPair b p q) : EqualPair b q p := by
  unfold EqualPair absProd at h ⊢; simpa only [mul_comm] using h

theorem Exceptional.symm' {p q : E} (h : Exceptional b p q) : Exceptional b q p :=
  ⟨h.2.1, h.1, by rw [real_inner_comm]; exact h.2.2.1, fun e => h.2.2.2 (EqualPair.symm' b e)⟩

/-- An exceptional right angle is one with a split different from 1/2 (the definition of 050b). -/
theorem exceptional_iff {p q : E} (hp : Interior b p) (hq : Interior b q) (h : ⟪p, q⟫_ℝ = 0) : Exceptional b p q ↔ split b p q ≠ 1 / 2 := by
  have := twoEqual_iff (x := fun t : Bool => cond t p q) b
  constructor
  · rintro ⟨-, -, -, n⟩ e
    apply n
    obtain ⟨-, -, i, j, k, d, e1, e2, -⟩ := split_spec b hp hq h
    rw [e] at e1 e2
    have k' : absProd b p q i = absProd b p q j := by rw [e1, e2]; norm_num
    revert d k'; unfold D EqualPair
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp (config := { contextual := true }) [eq_comm]
  · intro n
    refine ⟨hp, hq, h, fun e => n ?_⟩
    obtain ⟨q', r, s, d, e1, e2⟩ := label (v := co b p) (w := co b q) hp hq ((orth_co b).1 h) ((equalPair_iff b).1 e)
    have hr : co b p r * co b q r ≠ 0 := mul_ne_zero (hp r) (hq r)
    have a1 : absProd b p q r = absProd b p q s := by rw [absProd_co, absProd_co, e1]
    have a2 : absProd b p q q' = 2 * absProd b p q r := by rw [absProd_co, absProd_co, e2, abs_mul]; norm_num
    have pos : 0 < absProd b p q r := by rw [absProd_co]; exact abs_pos.2 hr
    rw [split_eq b d.r1 a1.le (by rw [← a1, a2]; linarith), a2]; field_simp

/-- The three kinds of rays for the vectors of a system. -/
theorem kind {p : E} (h : p ≠ 0) : (∃ i, Ax i (co b p)) ∨ (∃ i, Pl i (co b p)) ∨ Interior b p := kinds (co_ne b h)

theorem isX_iff {p : E} {i : Fin 3} : (∃ u, IsX b p i u) ↔ InI i (co b p) := by
  obtain ⟨j, k, d⟩ := ex_D i
  constructor
  · rintro ⟨u, hu, c, hc, e1, e2⟩
    refine ⟨fun l => abs_pos.1 ?_, fun l m hl hm => by rw [e2 l hl, e2 m hm]⟩
    by_cases h : l = i
    · subst h; rw [e1]; positivity
    · rw [e2 l h]; exact hc
  · intro h
    have pj := abs_pos.2 (h.1 j)
    exact ⟨|co b p i| / |co b p j|, div_pos (abs_pos.2 (h.1 i)) pj, |co b p j|, pj, by field_simp, fun l hl => h.2 l j hl d.1.symm⟩

theorem IsX.interior {p : E} {i : Fin 3} {u : ℝ} (h : IsX b p i u) : Interior b p := ((isX_iff b).1 ⟨u, h⟩).1

/-- The parameter is the ratio. -/
theorem IsX.param {p : E} {i j : Fin 3} {u : ℝ} (h : IsX b p i u) (hj : j ≠ i) : |co b p i| / |co b p j| = u := by
  obtain ⟨-, c, hc, e1, e2⟩ := h; rw [e1, e2 j hj]; field_simp

/-- **Bases through an interior ray**: the two other rays are both interior, or one is interior and the other is a plane ray. -/
theorem base_kinds (h0 : ∀ v, x v ≠ 0) {v u w : V} (hv : Interior b (x v)) (vu : ⟪x v, x u⟫_ℝ = 0) (vw : ⟪x v, x w⟫_ℝ = 0) (uw : ⟪x u, x w⟫_ℝ = 0) :
    (Interior b (x u) ∧ Interior b (x w)) ∨ (Interior b (x u) ∧ ∃ i, Pl i (co b (x w))) ∨ (Interior b (x w) ∧ ∃ i, Pl i (co b (x u))) := by
  rw [orth_co b] at vu vw uw
  rcases kind b (h0 u) with ⟨l, ku⟩ | ⟨l, ku⟩ | ku
  · exact absurd vu (in_ax hv ku)
  · rcases kind b (h0 w) with ⟨m, kw⟩ | ⟨m, kw⟩ | kw
    · exact absurd vw (in_ax hv kw)
    · have := pl_pl ku kw uw; subst this
      obtain ⟨j, k, d⟩ := ex_D m
      rw [EqualProducts.dot_comm, d.dot, ku.1] at vu; rw [EqualProducts.dot_comm, d.dot, kw.1] at vw; rw [d.dot, ku.1] at uw
      exact (flat3 (a := co b (x w) j) (c := co b (x v) j) (d := co b (x v) k) (y := co b (x u) k) (kw.2 k d.2.1.symm) (hv k) (ku.2 j d.1.symm)
        (by linarith) (by linarith) (by linarith)).elim
    · exact .inr (.inr ⟨kw, l, ku⟩)
  · rcases kind b (h0 w) with ⟨m, kw⟩ | ⟨m, kw⟩ | kw
    · exact absurd vw (in_ax hv kw)
    · exact .inr (.inl ⟨ku, m, kw⟩)
    · exact .inl ⟨ku, kw⟩

/-- **Side bases**: the plane ray is a diagonal, and the two interiors are `Xᵢ(u)` and `Xᵢ(2/u)` with the index of the plane. -/
theorem side_base (he : EqualInBases b x) {v w n : V} {i : Fin 3} (hn : Pl i (co b (x n))) (hv : Interior b (x v)) (hw : Interior b (x w))
    (vw : ⟪x v, x w⟫_ℝ = 0) (vn : ⟪x v, x n⟫_ℝ = 0) (wn : ⟪x w, x n⟫_ℝ = 0) :
    (∀ j k, j ≠ i → k ≠ i → |co b (x n) j| = |co b (x n) k|) ∧ ∃ u, IsX b (x v) i u ∧ IsX b (x w) i (2 / u) := by
  obtain ⟨j, k, d⟩ := ex_D i
  have e := (equalPair_iff b).1 (he v w n hv hw vw vn wn)
  rw [orth_co b] at vw vn wn
  have nv := vn; have nw := wn
  rw [EqualProducts.dot_comm] at nv nw
  obtain ⟨p1, p2⟩ := base_plane d hn hv hw nv nw vw e
  have iv := InI.of d hv p1; have iw := InI.of d hw p2
  have z := pl_diag d hn iv nv
  have nj := hn.2 j d.1.symm; have nk := hn.2 k d.2.1.symm
  have a := (ex_zero_iff nj nk).1 z
  refine ⟨fun l m hl hm => ?_, ?_⟩
  · rcases d.cov l with rfl | rfl | rfl <;> rcases d.cov m with rfl | rfl | rfl <;> first | rfl | exact a | exact a.symm | exact absurd rfl hl | exact absurd rfl hm
  · obtain ⟨s, hs⟩ := (isX_iff b).2 iv
    obtain ⟨t, ht⟩ := (isX_iff b).2 iw
    refine ⟨s, hs, ?_⟩
    have : t = 2 / s := by
      obtain ⟨s0, c, c0, e1, e2⟩ := hs
      obtain ⟨t0, c', c0', f1, f2⟩ := ht
      -- the products at `j` and `k` have the same sign
      rw [d.dot, hn.1] at nv nw
      have p : co b (x v) j * co b (x w) k = co b (x v) k * co b (x w) j := by
        have : co b (x n) j * (co b (x v) j * co b (x w) k - co b (x v) k * co b (x w) j) = 0 := by
          linear_combination co b (x w) k * nv - co b (x v) k * nw
        have := (mul_eq_zero.1 this).resolve_left nj; linarith
      have sq1 : (co b (x v) j * co b (x w) j) = co b (x v) k * co b (x w) k := by
        have a1 : co b (x v) j ^ 2 = co b (x v) k ^ 2 := by rw [← sq_abs, ← sq_abs (co b (x v) k), e2 j d.1.symm, e2 k d.2.1.symm]
        have : co b (x v) j * (co b (x v) j * co b (x w) j - co b (x v) k * co b (x w) k) = 0 := by linear_combination co b (x w) j * a1 - co b (x v) k * p
        have := (mul_eq_zero.1 this).resolve_left (hv j); linarith
      rw [d.dot] at vw
      have m1 : |co b (x v) i * co b (x w) i| = 2 * |co b (x v) j * co b (x w) j| := by
        rw [show co b (x v) i * co b (x w) i = -2 * (co b (x v) j * co b (x w) j) by linarith, abs_mul]; norm_num
      rw [abs_mul, abs_mul, e1, f1, e2 j d.1.symm, f2 j d.1.symm] at m1
      have : s * t = 2 := by
        have : (s * t - 2) * (c * c') = 0 := by linear_combination m1
        have := (mul_eq_zero.1 this).resolve_right (by positivity); linarith
      field_simp; linarith
    rw [← this]; exact ht

/-- The products of two rays `Xᵢ(u)`, `Xᵢ(v)` with the same index at a right angle: `u v = 2`, and the angle is not exceptional. -/
theorem edge_same {p q : E} {i : Fin 3} {u v : ℝ} (hp : IsX b p i u) (hq : IsX b q i v) (h : ⟪p, q⟫_ℝ = 0) : u * v = 2 ∧ EqualPair b p q := by
  obtain ⟨j, k, d⟩ := ex_D i
  have ip := hp.interior; have iq := hq.interior
  obtain ⟨u0, c, c0, e1, e2⟩ := hp
  obtain ⟨v0, c', c0', f1, f2⟩ := hq
  have o := orth_D b d h
  have a1 : |co b p i * co b q i| = u * v * (c * c') := by rw [abs_mul, e1, f1]; ring
  have a2 : |co b p j * co b q j| = c * c' := by rw [abs_mul, e2 j d.1.symm, f2 j d.1.symm]
  have a3 : |co b p k * co b q k| = c * c' := by rw [abs_mul, e2 k d.2.1.symm, f2 k d.2.1.symm]
  have m : 0 < c * c' := by positivity
  constructor
  · rcases abs_eq_abs.1 (a2.trans a3.symm) with e | e
    · have : |co b p i * co b q i| = 2 * (c * c') := by
        rw [show co b p i * co b q i = -2 * (co b p j * co b q j) by linarith, abs_mul, a2]; norm_num
      exact mul_right_cancel₀ m.ne' (a1.symm.trans this)
    · exact absurd (by linarith : co b p i * co b q i = 0) (mul_ne_zero (ip i) (iq i))
  · have e : absProd b p q j = absProd b p q k := a2.trans a3.symm
    revert d e; unfold D EqualPair
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp (config := { contextual := true }) [eq_comm]

/-- **Equation (1)**, two different indices: the three products are `u`, `v`, `1` (times a factor) and one is the sum of the two others. -/
theorem edge_diff {p q : E} {i j : Fin 3} (ne : i ≠ j) {u v : ℝ} (hp : IsX b p i u) (hq : IsX b q j v) (h : ⟪p, q⟫_ℝ = 0) :
    (u + v = 1 ∨ |u - v| = 1) ∧ (EqualPair b p q ↔ u = v ∨ u = 1 ∨ v = 1) := by
  obtain ⟨k, d⟩ := ex_D2 ne
  obtain ⟨u0, c, c0, e1, e2⟩ := hp
  obtain ⟨v0, c', c0', f1, f2⟩ := hq
  have o := orth_D b d h
  have m : 0 < c * c' := by positivity
  have a1 : |co b p i * co b q i| = u * (c * c') := by rw [abs_mul, e1, f2 i d.1]; ring
  have a2 : |co b p j * co b q j| = v * (c * c') := by rw [abs_mul, f1, e2 j d.1.symm]; ring
  have a3 : |co b p k * co b q k| = 1 * (c * c') := by rw [abs_mul, e2 k d.2.1.symm, f2 k d.2.2.symm]; ring
  constructor
  · have can : ∀ {s t : ℝ}, s * (c * c') = t * (c * c') → s = t := fun h => mul_right_cancel₀ m.ne' h
    rcases abs_choice (co b p i * co b q i) with g1 | g1 <;> rcases abs_choice (co b p j * co b q j) with g2 | g2 <;>
      rcases abs_choice (co b p k * co b q k) with g3 | g3 <;> rw [g1] at a1 <;> rw [g2] at a2 <;> rw [g3] at a3
    · exact absurd (can (s := u + v + 1) (t := 0) (by linarith)) (by positivity)
    · exact .inl (can (by linarith))
    · exact .inr (by rw [can (s := u - v) (t := -1) (by linarith)]; norm_num)
    · exact .inr (by rw [can (s := u - v) (t := 1) (by linarith)]; norm_num)
    · exact .inr (by rw [can (s := u - v) (t := 1) (by linarith)]; norm_num)
    · exact .inr (by rw [can (s := u - v) (t := -1) (by linarith)]; norm_num)
    · exact .inl (can (by linarith))
    · exact absurd (can (s := u + v + 1) (t := 0) (by linarith)) (by positivity)
  · have c1 : absProd b p q i = absProd b p q j ↔ u = v := by
      rw [absProd_co, absProd_co, a1, a2]; exact ⟨fun h => mul_right_cancel₀ m.ne' h, fun h => by rw [h]⟩
    have c2 : absProd b p q i = absProd b p q k ↔ u = 1 := by
      rw [absProd_co, absProd_co, a1, a3]; exact ⟨fun h => mul_right_cancel₀ m.ne' h, fun h => by rw [h]⟩
    have c3 : absProd b p q j = absProd b p q k ↔ v = 1 := by
      rw [absProd_co, absProd_co, a2, a3]; exact ⟨fun h => mul_right_cancel₀ m.ne' h, fun h => by rw [h]⟩
    rw [← c1, ← c2, ← c3]; exact equalPair_D b d

/-- **Exceptional right angles**: different indices, `u + v = 1` or `|u - v| = 1`, and `u`, `v`, `1` all different. -/
theorem exceptional_params {p q : E} {i j : Fin 3} {u v : ℝ} (hp : IsX b p i u) (hq : IsX b q j v) (h : Exceptional b p q) :
    i ≠ j ∧ (u + v = 1 ∨ |u - v| = 1) ∧ u ≠ v ∧ u ≠ 1 ∧ v ≠ 1 := by
  have ne : i ≠ j := by rintro rfl; exact h.2.2.2 (edge_same b hp hq h.2.2.1).2
  obtain ⟨a, c⟩ := edge_diff b ne hp hq h.2.2.1
  have := mt c.2 h.2.2.2
  push Not at this
  exact ⟨ne, a, this⟩

/-- Two interiors with parameter 1 are never orthogonal. -/
theorem unit_not_orth {p q : E} {i j : Fin 3} (hp : IsX b p i 1) (hq : IsX b q j 1) : ⟪p, q⟫_ℝ ≠ 0 := by
  intro h
  by_cases e : i = j
  · subst e; have := (edge_same b hp hq h).1; norm_num at this
  · have := (edge_diff b e hp hq h).1; norm_num at this

/-- **Bases of three interiors** are `X₀(1/2), X₁(1/2), X₂(1/2)` in some order. -/
theorem interior_base (he : EqualInBases b x) {u v w : V} (hu : Interior b (x u)) (hv : Interior b (x v)) (hw : Interior b (x w))
    (uv : ⟪x u, x v⟫_ℝ = 0) (uw : ⟪x u, x w⟫_ℝ = 0) (vw : ⟪x v, x w⟫_ℝ = 0) :
    ∃ i j k, D i j k ∧ IsX b (x u) i (1 / 2) ∧ IsX b (x v) j (1 / 2) ∧ IsX b (x w) k (1 / 2) := by
  have sy : ∀ {p q : E}, ⟪p, q⟫_ℝ = 0 → ⟪q, p⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have main : ∀ {u v w : V}, Interior b (x u) → Interior b (x v) → Interior b (x w) → ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 →
      ∃ i, IsX b (x u) i (1 / 2) := by
    intro u v w hu hv hw uv uw vw
    obtain ⟨i, h1, h2⟩ := base_int (u := co b (x u)) (v := co b (x v)) (w := co b (x w)) hu hv hw ((orth_co b).1 uv) ((orth_co b).1 uw) ((orth_co b).1 vw) (he u v w hu hv uv uw vw)
      (he u w v hu hw uw uv (sy vw)) (he v w u hv hw vw (sy uv) (sy uw))
    obtain ⟨j, k, d⟩ := ex_D i
    obtain ⟨t, ht⟩ := (isX_iff b).2 h1
    refine ⟨i, ?_⟩
    have := ex_abs (v := co b (x u)) (h1.1 i) (h1.1 j)
    rw [h2 j d.1.symm] at this
    have e : t = 1 / 2 := by
      rw [← ht.param b d.1.symm, this, Real.rpow_neg lam_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.sq_sqrt (by positivity)]
      have := abs_pos.2 (h1.1 j); push_cast; field_simp
    rw [← e]; exact ht
  obtain ⟨i, hi⟩ := main hu hv hw uv uw vw
  obtain ⟨j, hj⟩ := main hv hu hw (sy uv) vw uw
  obtain ⟨k, hk⟩ := main hw hu hv (sy uw) (sy vw) uv
  have ne : ∀ {p q : E} {i j : Fin 3}, IsX b p i (1 / 2) → IsX b q j (1 / 2) → ⟪p, q⟫_ℝ = 0 → i ≠ j := by
    rintro p q i j hp hq h rfl
    have := (edge_same b hp hq h).1; norm_num at this
  exact ⟨i, j, k, ⟨ne hi hj uv, ne hi hk uw, ne hj hk vw⟩, hi, hj, hk⟩

/-- **Every interior ray** of a system in which every ray is needed is an `Xᵢ(u)`. -/
theorem interior_isX [Fintype V] (hx : IsKS x) (hn : ∀ q, Needed (orthGraph x) q) (he : EqualInBases b x) {v : V} (hv : Interior b (x v)) :
    ∃ i u, IsX b (x v) i u := by
  obtain ⟨p, q, vp, vq, pq⟩ := Critical.in_triangle ⟨hx.uncol, hn⟩ v
  have sy : ∀ {p q : E}, ⟪p, q⟫_ℝ = 0 → ⟪q, p⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  rcases base_kinds b hx.ne_zero hv vp.2 vq.2 pq.2 with ⟨hp, hq⟩ | ⟨hp, i, hq⟩ | ⟨hq, i, hp⟩
  · obtain ⟨i, _, _, -, h, -⟩ := interior_base b he hv hp hq vp.2 vq.2 pq.2; exact ⟨i, _, h⟩
  · obtain ⟨-, u, h, -⟩ := side_base b he hq hv hp vp.2 vq.2 pq.2; exact ⟨i, u, h⟩
  · obtain ⟨-, u, h, -⟩ := side_base b he hp hv hq vq.2 vp.2 (sy pq.2); exact ⟨i, u, h⟩

end ExceptionalProducts
