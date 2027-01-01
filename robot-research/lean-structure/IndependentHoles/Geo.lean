import IndependentHoles.Statement
import IndependentHoles.Relabel

/-!
# The position of a bridge (062f section 2, 062g section 1)
-/

open Finset TriangleRules SeventyTwo FrameCover
open scoped InnerProductSpace
namespace IndependentHoles

/-! ### Real numbers -/

theorem half0 {p q a b c d : ℝ} (hp : 1 / 2 ≤ p) (h0 : 0 ≤ q) (hq : q < 1) (ha : a < 1) (hb : -1 < b) (hb' : b < 1) (hc : -1 < c) (hd : -1 < d)
    (hd' : d < 1) (ha0 : 0 ≤ a) (h1 : p + q * a + b = 0) (h2 : p + q * c + d = 0) (h3 : 1 + a * c + b * d = 0) : False := by
  have qa := mul_nonneg h0 ha0
  have b0 : b < 0 := by linarith
  rcases le_or_gt 0 c with c0 | c0
  · have := mul_nonneg h0 c0
    have d0 : d < 0 := by linarith
    nlinarith [mul_pos_of_neg_of_neg b0 d0, mul_nonneg ha0 c0]
  · have acc : -a ≤ a * c := by nlinarith
    have d0 : 0 < d := by
      by_contra k
      push Not at k
      nlinarith [mul_nonneg_of_nonpos_of_nonpos b0.le k]
    have dq : d ≤ q - p := by nlinarith
    have bd : -d < b * d := by nlinarith
    have : 1 < a + q - p := by linarith
    have q0 : 1 / 2 < q := by linarith
    nlinarith [mul_pos (by linarith : (0 : ℝ) < q) (by linarith : 0 < a + q - p - 1)]

theorem half1 {p q a b c d : ℝ} (hq : |q| < 1) (ha : |a| < 1) (hb : |b| < 1) (hc : |c| < 1) (hd : |d| < 1)
    (h1 : p + q * a + b = 0) (h2 : p + q * c + d = 0) (h3 : 1 + a * c + b * d = 0) : p < 1 / 2 := by
  by_contra hp
  push Not at hp
  rw [abs_lt] at *
  -- both `a`, `c` of one sign is impossible; then the one with the sign of `q` goes first
  have bd : -1 < b * d := by nlinarith [mul_pos (by linarith : 0 < 1 + b) (by linarith : 0 < 1 + d), mul_pos (by linarith : 0 < 1 - b) (by linarith : 0 < 1 - d)]
  have ac : a * c < 0 := by linarith
  rcases le_or_gt 0 q with q0 | q0
  · rcases le_or_gt 0 a with a0 | a0
    · exact half0 hp q0 hq.2 ha.2 hb.1 hb.2 hc.1 hd.1 hd.2 a0 h1 h2 h3
    · have c0 : 0 ≤ c := by by_contra k; push Not at k; nlinarith [mul_pos_of_neg_of_neg a0 k]
      exact half0 hp q0 hq.2 hc.2 hd.1 hd.2 ha.1 hb.1 hb.2 c0 h2 h1 (by linarith)
  · rcases le_or_gt 0 a with a0 | a0
    · have c0 : 0 ≤ -c := by by_contra k; push Not at k; nlinarith [mul_nonneg a0 (by linarith : 0 ≤ c)]
      exact half0 hp (by linarith : 0 ≤ -q) (by linarith) (by linarith : -c < 1) hd.1 hd.2 (by linarith : -1 < -a) hb.1 hb.2 c0 (by linarith) (by linarith) (by linarith)
    · exact half0 hp (by linarith : 0 ≤ -q) (by linarith) (by linarith : -a < 1) hb.1 hb.2 (by linarith : -1 < -c) hd.1 hd.2 (by linarith) (by linarith) (by linarith) (by linarith)

/-- **062g section 1**: in a base `x f g`, `f` and `g` with largest coordinate first, `x` with largest coordinate last: `2 |x₁| < |x₃|`. -/
theorem half {x1 x2 x3 f1 f2 f3 g1 g2 g3 : ℝ} (hx2 : |x2| < |x3|) (hf2 : |f2| < |f1|) (hf3 : |f3| < |f1|)
    (hg2 : |g2| < |g1|) (hg3 : |g3| < |g1|) (h1 : x1 * f1 + x2 * f2 + x3 * f3 = 0) (h2 : x1 * g1 + x2 * g2 + x3 * g3 = 0)
    (h3 : f1 * g1 + f2 * g2 + f3 * g3 = 0) : 2 * |x1| < |x3| := by
  have px := (abs_nonneg _).trans_lt hx2
  have pf := (abs_nonneg _).trans_lt hf2
  have pg := (abs_nonneg _).trans_lt hg2
  have nx := abs_pos.1 px
  have nf := abs_pos.1 pf
  have ng := abs_pos.1 pg
  have e1 : x1 / x3 + x2 / x3 * (f2 / f1) + f3 / f1 = 0 := by field_simp; linarith
  have e2 : x1 / x3 + x2 / x3 * (g2 / g1) + g3 / g1 = 0 := by field_simp; linarith
  have e3 : 1 + f2 / f1 * (g2 / g1) + f3 / f1 * (g3 / g1) = 0 := by field_simp; linarith
  have b1 : |x2 / x3| < 1 := by rw [abs_div, div_lt_one px]; exact hx2
  have b2 : |f2 / f1| < 1 := by rw [abs_div, div_lt_one pf]; exact hf2
  have b3 : |f3 / f1| < 1 := by rw [abs_div, div_lt_one pf]; exact hf3
  have b4 : |g2 / g1| < 1 := by rw [abs_div, div_lt_one pg]; exact hg2
  have b5 : |g3 / g1| < 1 := by rw [abs_div, div_lt_one pg]; exact hg3
  have k1 := half1 b1 b2 b3 b4 b5 e1 e2 e3
  have k2 := half1 (p := -(x1 / x3)) (q := -(x2 / x3)) (a := f2 / f1) (b := -(f3 / f1)) (c := g2 / g1) (d := -(g3 / g1))
    (by rwa [abs_neg]) b2 (by rwa [abs_neg]) b4 (by rwa [abs_neg]) (by linarith) (by linarith) (by linarith)
  have : |x1 / x3| < 1 / 2 := abs_lt.2 ⟨by linarith, k1⟩
  rw [abs_div, div_lt_iff₀ px] at this
  linarith

/-- The two other bases of a bridge do not point to different indices. -/
theorem same_index {x1 x2 x3 y1 y2 y3 : ℝ} (hx1 : 2 * |x1| < |x3|) (hx2 : |x2| < |x3|) (hy1 : |y1| < |y3|) (hy2 : 2 * |y2| < |y3|)
    (h : x1 * y1 + x2 * y2 + x3 * y3 = 0) : False := by
  have e : |x3| * |y3| ≤ |x1| * |y1| + |x2| * |y2| := by
    rw [← abs_mul, ← abs_mul, ← abs_mul, show x3 * y3 = -(x1 * y1 + x2 * y2) by linarith, abs_neg]; exact abs_add_le _ _
  have := abs_nonneg x1; have := abs_nonneg x2; have := abs_nonneg y1; have := abs_nonneg y2
  nlinarith [mul_le_mul hx1.le hy1.le (abs_nonneg _) (abs_nonneg _), mul_lt_mul'' hx2 hy2 (abs_nonneg _) (by positivity)]

set_option maxHeartbeats 800000 in
/-- The common perpendicular `z` of `x` and `y` has its largest coordinate first. -/
theorem normal_first {x1 x2 x3 y1 y2 y3 z1 z2 z3 : ℝ} (hx1 : 2 * |x1| < |x3|) (hx2 : |x2| < |x3|) (hy1 : 2 * |y1| < |y3|) (hy2 : |y2| < |y3|)
    (h : x1 * y1 + x2 * y2 + x3 * y3 = 0) (h1 : x1 * z1 + x2 * z2 + x3 * z3 = 0) (h2 : y1 * z1 + y2 * z2 + y3 * z3 = 0)
    (hz : z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) : |z2| < |z1| ∧ |z3| < |z1| := by
  have px := (abs_nonneg _).trans_lt hx2
  have py := (abs_nonneg _).trans_lt hy2
  have nx := abs_pos.1 px
  have ny := abs_pos.1 py
  obtain ⟨p, hp⟩ : ∃ p, p = x1 / x3 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x2 / x3 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = y1 / y3 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y2 / y3 := ⟨_, rfl⟩
  have e0 : p * u + q * v + 1 = 0 := by rw [hp, hq, hu, hv]; field_simp; linarith
  have e1 : p * z1 + q * z2 + z3 = 0 := by rw [hp, hq]; field_simp; linarith
  have e2 : u * z1 + v * z2 + z3 = 0 := by rw [hu, hv]; field_simp; linarith
  have bp : |p| < 1 / 2 := by rw [hp, abs_div, div_lt_iff₀ px]; linarith
  have bq : |q| < 1 := by rw [hq, abs_div, div_lt_one px]; exact hx2
  have bu : |u| < 1 / 2 := by rw [hu, abs_div, div_lt_iff₀ py]; linarith
  have bv : |v| < 1 := by rw [hv, abs_div, div_lt_one py]; exact hy2
  clear hp hq hu hv
  rw [abs_lt] at bp bq bu bv
  have pu : -(1 / 4) < p * u ∧ p * u < 1 / 4 := by
    constructor <;> nlinarith [mul_pos (by linarith : 0 < 1 / 2 + p) (by linarith : 0 < 1 / 2 + u), mul_pos (by linarith : 0 < 1 / 2 - p) (by linarith : 0 < 1 / 2 - u),
      mul_pos (by linarith : 0 < 1 / 2 + p) (by linarith : 0 < 1 / 2 - u), mul_pos (by linarith : 0 < 1 / 2 - p) (by linarith : 0 < 1 / 2 + u)]
  have qv : 3 / 2 < |q - v| := by
    have : q * v < -(3 / 4) := by linarith
    rw [lt_abs]
    rcases le_or_gt 0 q with q0 | q0
    · left
      have : v < 0 := by by_contra k; push Not at k; nlinarith [mul_nonneg q0 k]
      nlinarith
    · right
      have : 0 < v := by by_contra k; push Not at k; nlinarith [mul_nonneg_of_nonpos_of_nonpos q0.le k]
      nlinarith
  have b1 : |p - u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have b2 : |p * v - q * u| ≤ 1 := by
    have a1 : |p * v| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg p, abs_nonneg v, (abs_lt.2 bp : |p| < 1 / 2), (abs_lt.2 bv : |v| < 1)]
    have a2 : |q * u| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg q, abs_nonneg u, (abs_lt.2 bu : |u| < 1 / 2), (abs_lt.2 bq : |q| < 1)]
    have := abs_sub (p * v) (q * u)
    linarith
  have m1 : |q - v| * |z2| = |p - u| * |z1| := by
    rw [← abs_mul, ← abs_mul, show (q - v) * z2 = -((p - u) * z1) by linarith, abs_neg]
  have m2 : |q - v| * |z3| = |p * v - q * u| * |z1| := by
    rw [← abs_mul, ← abs_mul, show (q - v) * z3 = (p * v - q * u) * z1 by linear_combination q * e2 - v * e1]
  have k2 : 3 / 2 * |z2| ≤ |z1| := by
    have := mul_le_mul_of_nonneg_right qv.le (abs_nonneg z2)
    have := mul_le_mul_of_nonneg_right b1 (abs_nonneg z1)
    linarith
  have k3 : 3 / 2 * |z3| ≤ |z1| := by
    have := mul_le_mul_of_nonneg_right qv.le (abs_nonneg z3)
    have := mul_le_mul_of_nonneg_right b2 (abs_nonneg z1)
    linarith
  have z0 : 0 < |z1| := by
    rcases hz with k | k | k
    · exact abs_pos.2 k
    · have := abs_pos.2 k; linarith
    · have := abs_pos.2 k; linarith
  constructor <;> linarith [abs_nonneg z2, abs_nonneg z3]

/-- Two orthogonal vectors do not both have more than half of their square at the same index. -/
theorem not_both {x1 x2 x3 y1 y2 y3 : ℝ} (hx : x1 ^ 2 + x2 ^ 2 < x3 ^ 2) (hy : y1 ^ 2 + y2 ^ 2 < y3 ^ 2)
    (h : x1 * y1 + x2 * y2 + x3 * y3 = 0) : False := by
  have c : (x1 * y1 + x2 * y2) ^ 2 ≤ (x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2) := by nlinarith [sq_nonneg (x1 * y2 - x2 * y1)]
  have e : (x1 * y1 + x2 * y2) ^ 2 = x3 ^ 2 * y3 ^ 2 := by rw [show x1 * y1 + x2 * y2 = -(x3 * y3) by linarith]; ring
  have := mul_lt_mul'' hx hy (by positivity) (by positivity)
  linarith

/-! ### Frames -/

variable {e : Fin 3 → E}

theorem top_iff {u : E} (hu : u ≠ 0) {i : Fin 3} : Top e u i ↔ ∀ k, k ≠ i → |⟪u, e k⟫_ℝ| < |⟪u, e i⟫_ℝ| := by
  unfold Top ab
  simp only [div_lt_div_iff_of_pos_right (norm_pos_iff.2 hu)]

theorem Top.uniq {u : E} {i k : Fin 3} (h : Top e u i) (h' : Top e u k) : i = k := by
  by_contra n
  exact lt_asymm (h k (fun e => n e.symm)) (h' i n)

theorem dot (he : Orthonormal ℝ e) {i j k : Fin 3} (d : D3 i j k) {u v : E} (h : ⟪u, v⟫_ℝ = 0) :
    ⟪u, e i⟫_ℝ * ⟪v, e i⟫_ℝ + ⟪u, e j⟫_ℝ * ⟪v, e j⟫_ℝ + ⟪u, e k⟫_ℝ * ⟪v, e k⟫_ℝ = 0 := by
  rw [d.sum fun i => ⟪u, e i⟫_ℝ * ⟪v, e i⟫_ℝ, ← h, inner_sum he u v]

/-- The three rays of a base do not have the same label. -/
theorem no_mono (he : Orthonormal ℝ e) {u v w : E} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0)
    (vw : ⟪v, w⟫_ℝ = 0) {k : Fin 3} (tu : Top e u k) (tv : Top e v k) (tw : Top e w k) : False := by
  have T : Tri ![u, v, w] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> assumption
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> first | assumption | rwa [real_inner_comm]
  have c := col_sum he T (i := 0) (j := 1) (k := 2) (by unfold D3; decide) k
  obtain ⟨i, j, d⟩ := ex_D3 k
  have third : ∀ z : E, z ≠ 0 → Top e z k → 1 / 3 < ab e z k ^ 2 := fun z hz t => by
    have r := row_sum he hz d
    have a1 := pow_lt_pow_left₀ (t i d.1.symm) (ab_nonneg e z i) two_ne_zero
    have a2 := pow_lt_pow_left₀ (t j d.2.1.symm) (ab_nonneg e z j) two_ne_zero
    linarith
  have := third u hu tu; have := third v hv tv; have := third w hw tw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at c
  linarith

/-- **Two orthogonal rays with the same label**: one has all coordinates below `1/√2`. -/
theorem one_small (he : Orthonormal ℝ e) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (uv : ⟪u, v⟫_ℝ = 0) {k : Fin 3} (tu : Top e u k) (tv : Top e v k)
    (gu : ∀ i, ab e u i ^ 2 ≠ 1 / 2) (gv : ∀ i, ab e v i ^ 2 ≠ 1 / 2) : Gp (ab e u) ∨ Gp (ab e v) := by
  obtain ⟨i, j, d⟩ := ex_D3 k
  have big : ∀ z : E, z ≠ 0 → Top e z k → (∀ i, ab e z i ^ 2 ≠ 1 / 2) → Gp (ab e z) ∨ ⟪z, e i⟫_ℝ ^ 2 + ⟪z, e j⟫_ℝ ^ 2 < ⟪z, e k⟫_ℝ ^ 2 := fun z hz t g => by
    have r := row_sum he hz d
    rcases lt_or_gt_of_ne (g k) with l | l
    · left; intro n
      by_cases hn : n = k
      · rw [hn]; exact l
      · exact (pow_lt_pow_left₀ (t n hn) (ab_nonneg e z n) two_ne_zero).trans l
    · right
      have : ab e z i ^ 2 + ab e z j ^ 2 < ab e z k ^ 2 := by linarith
      rw [ab_sq, ab_sq, ab_sq, ← add_div, div_lt_div_iff_of_pos_right (by have := norm_pos_iff.2 hz; positivity)] at this
      exact this
  rcases big u hu tu gu with a | a
  · exact Or.inl a
  rcases big v hv tv gv with b | b
  · exact Or.inr b
  have D := dot he (i := i) (j := j) (k := k) (by obtain ⟨d1, d2, d3⟩ := d; exact ⟨d3, d1.symm, d2.symm⟩) uv
  exact (not_both a b D).elim

/-- **The labels in a bridge** (062g section 1): `f`, `h` and the common perpendicular of `x` and `y` have the same label. -/
theorem bridge_labels (he : Orthonormal ℝ e) {x y f g h j : E} (x0 : x ≠ 0) (y0 : y ≠ 0) (f0 : f ≠ 0) (g0 : g ≠ 0) (h0 : h ≠ 0) (j0 : j ≠ 0)
    (xy : ⟪x, y⟫_ℝ = 0) (fg : ⟪f, g⟫_ℝ = 0) (hj : ⟪h, j⟫_ℝ = 0) (xf : ⟪x, f⟫_ℝ = 0) (xg : ⟪x, g⟫_ℝ = 0) (yh : ⟪y, h⟫_ℝ = 0) (yj : ⟪y, j⟫_ℝ = 0)
    {k l l' : Fin 3} (tx : Top e x k) (ty : Top e y k) (tf : Top e f l) (tg : Top e g l) (th : Top e h l') (tj : Top e j l') :
    l = l' ∧ ∀ z, z ≠ 0 → ⟪x, z⟫_ℝ = 0 → ⟪y, z⟫_ℝ = 0 → Top e z l := by
  have lk : l ≠ k := fun q => no_mono he x0 f0 g0 xf xg fg tx (q ▸ tf) (q ▸ tg)
  have lk' : l' ≠ k := fun q => no_mono he y0 h0 j0 yh yj hj ty (q ▸ th) (q ▸ tj)
  have half' : ∀ {u p q : E} {l : Fin 3}, u ≠ 0 → p ≠ 0 → q ≠ 0 → ⟪u, p⟫_ℝ = 0 → ⟪u, q⟫_ℝ = 0 → ⟪p, q⟫_ℝ = 0 → Top e u k → Top e p l → Top e q l →
      l ≠ k → 2 * |⟪u, e l⟫_ℝ| < |⟪u, e k⟫_ℝ| := fun {u p q l} u0 p0 q0 up uq pq tu tp tq n => by
    obtain ⟨m, d1, d2, d3⟩ := ex_D3' n
    have d : D3 l m k := ⟨d2, d1, d3.symm⟩
    rw [top_iff u0] at tu; rw [top_iff p0] at tp; rw [top_iff q0] at tq
    exact half (tu m d.2.2) (tp m d.1.symm) (tp k n.symm) (tq m d.1.symm) (tq k n.symm) (dot he d up) (dot he d uq) (dot he d pq)
  have hx := half' x0 f0 g0 xf xg fg tx tf tg lk
  have hy := half' y0 h0 j0 yh yj hj ty th tj lk'
  obtain ⟨m, d1, d2, d3⟩ := ex_D3' lk
  have d : D3 l m k := ⟨d2, d1, d3.symm⟩
  rw [top_iff x0] at tx
  rw [top_iff y0] at ty
  have ll : l = l' := by
    rcases d.all l' with q | q | q
    · exact q.symm
    · subst q; exact (same_index hx (tx _ d.2.2) (ty l lk) hy (dot he d xy)).elim
    · exact absurd q lk'
  subst ll
  refine ⟨rfl, fun z z0 xz yz => ?_⟩
  have nz : ⟪z, e l⟫_ℝ ≠ 0 ∨ ⟪z, e m⟫_ℝ ≠ 0 ∨ ⟪z, e k⟫_ℝ ≠ 0 := by
    by_contra q
    push Not at q
    have := d.sum fun i => ⟪z, e i⟫_ℝ * ⟪z, e i⟫_ℝ
    rw [← inner_sum he z z, q.1, q.2.1, q.2.2] at this
    exact z0 (inner_self_eq_zero.1 (by rw [← this]; ring))
  have r := normal_first hx (tx m d.2.2) hy (ty m d.2.2) (dot he d xy) (dot he d xz) (dot he d yz) nz
  rw [top_iff z0]
  intro i hi
  rcases d.all i with q | q | q
  · exact absurd q hi
  · rw [q]; exact r.1
  · rw [q]; exact r.2

end IndependentHoles
