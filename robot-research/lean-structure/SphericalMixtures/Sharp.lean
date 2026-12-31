import SphericalMixtures.Rules
import SphericalMixtures.Statement

/-! # Sharpness: the examples of 084, section 3

Coordinates are `a + b φ + c r + d φ r` with whole numbers `a, b, c, d`, the golden ratio `φ` and `r = √(2φ)`; the kernel multiplies them with whole numbers. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares Finset
open SevenAndThree (RealRays)

namespace SphericalMixtures

/-- `(a, b, c, d)` stands for `a + b φ + c r + d φ r`. -/
abbrev Num := ℤ × ℤ × ℤ × ℤ

namespace Num

noncomputable def phi : ℝ := (1 + √5) / 2
noncomputable def rt : ℝ := √(2 * phi)

theorem phi_sq : phi ^ 2 = phi + 1 := by unfold phi; linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
theorem phi_bounds : 1.6180 < phi ∧ phi < 1.6181 := by
  have h1 : (2.2360 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √5 < 2.2362 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold phi; constructor <;> linarith
theorem rt_sq : rt ^ 2 = 2 * phi := Real.sq_sqrt (by linarith [phi_bounds.1])
theorem rt_bounds : 1.7988 < rt ∧ rt < 1.7991 :=
  ⟨Real.lt_sqrt_of_sq_lt (by linarith [phi_bounds.1]), (Real.sqrt_lt' (by norm_num)).2 (by linarith [phi_bounds.2])⟩
theorem prod_bounds : 2.9104 < phi * rt ∧ phi * rt < 2.9112 := by
  obtain ⟨a, b⟩ := phi_bounds; obtain ⟨c, d⟩ := rt_bounds
  constructor <;> nlinarith

noncomputable def ev (x : Num) : ℝ := x.1 + x.2.1 * phi + x.2.2.1 * rt + x.2.2.2 * (phi * rt)

def add (x y : Num) : Num := (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
def neg (x : Num) : Num := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)
def mul (x y : Num) : Num :=
  (x.1 * y.1 + x.2.1 * y.2.1 + 2 * (x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1 + x.2.2.2 * y.2.2.2),
   x.1 * y.2.1 + x.2.1 * y.1 + x.2.1 * y.2.1 + 2 * (x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2) + 2 * (x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1 + x.2.2.2 * y.2.2.2),
   x.1 * y.2.2.1 + x.2.1 * y.2.2.2 + (x.2.2.1 * y.1 + x.2.2.2 * y.2.1),
   x.1 * y.2.2.2 + x.2.1 * y.2.2.1 + x.2.1 * y.2.2.2 + (x.2.2.1 * y.2.1 + x.2.2.2 * y.1 + x.2.2.2 * y.2.1))

theorem ev_add (x y : Num) : ev (add x y) = ev x + ev y := by unfold ev add; push_cast; ring
theorem ev_neg (x : Num) : ev (neg x) = -ev x := by unfold ev neg; push_cast; ring
theorem ev_mul (x y : Num) : ev (mul x y) = ev x * ev y := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨e, f, g, h⟩ := y
  unfold ev mul; push_cast
  linear_combination -((b : ℝ) * f + (b * h + d * f) * rt + d * h * rt ^ 2) * phi_sq - ((c : ℝ) * g + (c * h + d * g) * phi + d * h * (phi + 1)) * rt_sq - 2 * ((c : ℝ) * h + d * g + d * h) * phi_sq

/-- A lower bound in units of 1/10000. -/
def low (x : Num) : ℤ := 10000 * x.1 + min (16180 * x.2.1) (16181 * x.2.1) + min (17988 * x.2.2.1) (17991 * x.2.2.1) + min (29104 * x.2.2.2) (29112 * x.2.2.2)

theorem low_le (x : Num) : (low x : ℝ) ≤ 10000 * ev x := by
  have key : ∀ (c : ℤ) (l h t : ℝ), l < t → t < h → min (l * c) (h * c) ≤ t * c := fun c l h t h1 h2 => by
    rcases le_total 0 (c : ℝ) with k | k
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1.le k)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2.le k)
  have a := key x.2.1 16180 16181 (10000 * phi) (by linarith [phi_bounds.1]) (by linarith [phi_bounds.2])
  have b := key x.2.2.1 17988 17991 (10000 * rt) (by linarith [rt_bounds.1]) (by linarith [rt_bounds.2])
  have c := key x.2.2.2 29104 29112 (10000 * (phi * rt)) (by linarith [prod_bounds.1]) (by linarith [prod_bounds.2])
  unfold low ev; push_cast; linarith

/-- Certainly not zero. -/
def ne0 (x : Num) : Bool := 0 < low x || 0 < low (neg x)
theorem ne_of_ne0 {x : Num} (h : ne0 x = true) : ev x ≠ 0 := by
  unfold ne0 at h
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  intro e
  rcases h with h | h
  · have := low_le x; rw [e] at this; have : (0 : ℝ) < low x := by exact_mod_cast h
    linarith
  · have := low_le (neg x); rw [ev_neg, e] at this; have : (0 : ℝ) < low (neg x) := by exact_mod_cast h
    linarith

abbrev Vec := Fin 3 → Num
noncomputable def toE (v : Vec) : E := !₂[ev (v 0), ev (v 1), ev (v 2)]
def dot (v w : Vec) : Num := add (add (mul (v 0) (w 0)) (mul (v 1) (w 1))) (mul (v 2) (w 2))
theorem inner_toE (v w : Vec) : ⟪toE v, toE w⟫_ℝ = ev (dot v w) := by
  unfold dot; simp only [ev_add, ev_mul, toE, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

/-- A two by two minor. -/
def minor (v w : Vec) (i j : Fin 3) : Num := add (mul (v i) (w j)) (neg (mul (v j) (w i)))

theorem ev_zero : ev (0, 0, 0, 0) = 0 := by simp [ev]

/-- Different lines, checked with minors. -/
theorem rays {n : ℕ} (v : Fin n → Vec) (h : ∀ a, ∃ i, ne0 (v a i) = true) (h' : ∀ a b, a ≠ b → ∃ i j, ne0 (minor (v a) (v b) i j) = true) : RealRays fun a => toE (v a) := by
  have c : ∀ (w : Vec) i, toE w i = ev (w i) := fun w i => by fin_cases i <;> simp [toE]
  refine ⟨fun a e => ?_, fun a b ab r e => ?_⟩
  · obtain ⟨i, hi⟩ := h a
    dsimp only at e
    refine ne_of_ne0 hi ?_
    rw [← c, e]; rfl
  · obtain ⟨i, j, hij⟩ := h' a b ab
    dsimp only at e
    refine ne_of_ne0 hij ?_
    have e' : ∀ k, ev (v b k) = r * ev (v a k) := fun k => by rw [← c, ← c, e]; rfl
    unfold minor; rw [ev_add, ev_neg, ev_mul, ev_mul, e', e']; ring

theorem adj {n : ℕ} (v : Fin n → Vec) {a b : Fin n} (h : a ≠ b ∧ dot (v a) (v b) = (0, 0, 0, 0)) : (orthGraph fun a => toE (v a)).Adj a b :=
  ⟨h.1, by rw [inner_toE, h.2, ev_zero]⟩

theorem covered {n : ℕ} (v : Fin n → Vec) (h : ∀ a, ∃ b c, (a ≠ b ∧ dot (v a) (v b) = (0, 0, 0, 0)) ∧ (a ≠ c ∧ dot (v a) (v c) = (0, 0, 0, 0)) ∧ b ≠ c ∧ dot (v b) (v c) = (0, 0, 0, 0)) :
    Covered (orthGraph fun a => toE (v a)) := fun a => by
  obtain ⟨b, c, h1, h2, h3⟩ := h a
  exact ⟨{a, b, c}, SimpleGraph.is3Clique_iff.2 ⟨a, b, c, adj v h1, adj v h2, adj v h3, rfl⟩, by simp⟩

theorem cosSq_toE (v w : Vec) : cosSq (toE v) (toE w) = ev (dot v w) ^ 2 / (ev (dot v v) * ev (dot w w)) := by
  unfold cosSq; rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_toE, inner_toE, inner_toE]

end Num
open Num

/-! ### Eight rays: the regular pentagon -/

/-- Five rays round the axis `(0, 1, φ)`, each at a right angle to the next, and the common normals of three pairs. -/
def eight : Fin 8 → Vec :=
  ![![(0, 0, 0, 0), (0, -2, 1, 0), (2, 0, 0, 1)],
    ![(-1, 2, 0, 0), (1, 1, 1, 0), (0, -1, 0, 1)],
    ![(-2, -1, 0, 0), (-1, 0, 1, 0), (-1, 1, 0, 1)],
    ![(2, 1, 0, 0), (-1, 0, 1, 0), (-1, 1, 0, 1)],
    ![(1, -2, 0, 0), (1, 1, 1, 0), (0, -1, 0, 1)],
    ![(0, 0, -5, -5), (-2, 4, 2, 1), (4, 2, 1, -2)],
    ![(0, 0, 0, 0), (-2, 4, 2, 6), (4, 2, -4, -2)],
    ![(0, 0, 5, 5), (-2, 4, 2, 1), (4, 2, 1, -2)]]
def axis : Vec := ![(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0)]

theorem eight_rays : RealRays fun a => toE (eight a) := rays eight (by decide +kernel) (by decide +kernel)
theorem eight_covered : Covered (orthGraph fun a => toE (eight a)) := covered eight (by decide +kernel)

theorem root : √5 = ev (-1, 2, 0, 0) := by simp [ev, phi]; ring

/-- **For the axis the five squared projections sum to `√5`**: the pentagon bound is attained. -/
theorem eight_sum : ∑ i : Fin 5, cosSq (toE axis) (toE (eight (i.castLE (by norm_num)))) = √5 := by
  have r0 : √5 ≠ 0 := by positivity
  have h : ∀ i : Fin 5, cosSq (toE axis) (toE (eight (i.castLE (by norm_num)))) = 1 / √5 := fun i => by
    have e : mul (-1, 2, 0, 0) (mul (dot axis (eight (i.castLE (by norm_num)))) (dot axis (eight (i.castLE (by norm_num))))) =
        mul (dot axis axis) (dot (eight (i.castLE (by norm_num))) (eight (i.castLE (by norm_num)))) := by revert i; decide +kernel
    have n1 : ev (dot axis axis) ≠ 0 := ne_of_ne0 (by decide +kernel)
    have n2 : ev (dot (eight (i.castLE (by norm_num))) (eight (i.castLE (by norm_num)))) ≠ 0 := ne_of_ne0 (by revert i; decide +kernel)
    have e' := congrArg ev e
    rw [ev_mul, ev_mul, ev_mul, ← root] at e'
    rw [cosSq_toE, div_eq_div_iff (mul_ne_zero n1 n2) r0]; linear_combination e'
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  field_simp; push_cast; linarith

theorem ne_zero_of {v : Vec} (h : ne0 (dot v v) = true) : toE v ≠ 0 := fun e => ne_of_ne0 h (by rw [← inner_toE, e, inner_zero_left])

theorem eight_sharp {s : ℝ} (h : Works (fun a => toE (eight a)) s) : s ≤ 1 / (3 * √5 - 5) := by
  have R := (rules_of_mixture (h.2.2 (toE axis) (ne_zero_of (by decide +kernel)))).pentagon (fun i => i.castLE (show 5 ≤ 8 by norm_num)) (Fin.castLE_injective (show 5 ≤ 8 by norm_num))
    fun i => adj eight (by revert i; decide +kernel)
  unfold noisy at R
  rw [sum_add_distrib, ← mul_sum, eight_sum] at R
  simp at R
  have r2 : 2 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [le_div_iff₀ (by linarith)]; linarith

/-! ### Ten rays: Clifton's gadget -/

/-- A vector of whole numbers. -/
def whole (a b c : ℤ) : Vec := ![(a, 0, 0, 0), (b, 0, 0, 0), (c, 0, 0, 0)]

/-- The ten rays of the text, in its order. -/
def ten : Fin 10 → Vec := ![whole 1 1 1, whole (-1) 1 1, whole 0 1 0, whole 0 0 1, whole 1 1 0, whole (-1) 0 (-1), whole 1 (-1) 0, whole (-1) 0 1, whole 1 1 (-2), whole (-1) 1 (-2)]

theorem ten_rays : RealRays fun a => toE (ten a) := rays ten (by decide +kernel) (by decide +kernel)
theorem ten_covered : Covered (orthGraph fun a => toE (ten a)) := covered ten (by decide +kernel)

theorem ev_whole (a : ℤ) : ev (a, 0, 0, 0) = a := by simp [ev]

/-- The rays 0 and 1 are the terminals. -/
theorem ten_clifton : IsClifton (orthGraph fun a => toE (ten a)) 0 1 7 5 2 6 4 3 :=
  ⟨⟨adj ten (by decide +kernel), adj ten (by decide +kernel), adj ten (by decide +kernel)⟩, ⟨adj ten (by decide +kernel), adj ten (by decide +kernel), adj ten (by decide +kernel)⟩, by decide,
    ⟨adj ten (by decide +kernel), adj ten (by decide +kernel)⟩, ⟨adj ten (by decide +kernel), adj ten (by decide +kernel)⟩, adj ten (by decide +kernel)⟩

/-- **In the direction `A + B` the two squared projections sum to 4/3.** -/
theorem ten_sum : cosSq (toE (whole 0 1 1)) (toE (ten 0)) + cosSq (toE (whole 0 1 1)) (toE (ten 1)) = 4 / 3 := by
  rw [cosSq_toE, cosSq_toE, show dot (whole 0 1 1) (ten 0) = (2, 0, 0, 0) by decide +kernel, show dot (whole 0 1 1) (ten 1) = (2, 0, 0, 0) by decide +kernel,
    show dot (whole 0 1 1) (whole 0 1 1) = (2, 0, 0, 0) by decide +kernel, show dot (ten 0) (ten 0) = (3, 0, 0, 0) by decide +kernel, show dot (ten 1) (ten 1) = (3, 0, 0, 0) by decide +kernel,
    ev_whole, ev_whole]
  norm_num

theorem ten_sharp {s : ℝ} (h : Works (fun a => toE (ten a)) s) : s ≤ 1 / 2 := by
  have R := (rules_of_mixture (h.2.2 (toE (whole 0 1 1)) (ne_zero_of (by decide +kernel)))).clifton _ _ _ _ _ _ _ _ ten_clifton
  have := ten_sum
  unfold noisy at R; nlinarith

/-! ### Eleven rays: an implication -/

/-- The eight rays of the gadget with `(1,1,-2)`, `E = (0,-1,1)`, `F = (2,1,1)`. -/
def eleven : Fin 11 → Vec :=
  ![whole 1 1 1, whole (-1) 1 1, whole 0 1 0, whole 0 0 1, whole 1 1 0, whole (-1) 0 (-1), whole 1 (-1) 0, whole (-1) 0 1, whole 1 1 (-2), whole 0 (-1) 1, whole 2 1 1]

theorem eleven_rays : RealRays fun a => toE (eleven a) := rays eleven (by decide +kernel) (by decide +kernel)
theorem eleven_covered : Covered (orthGraph fun a => toE (eleven a)) := covered eleven (by decide +kernel)

theorem eleven_clifton : IsClifton (orthGraph fun a => toE (eleven a)) 0 1 7 5 2 6 4 3 :=
  ⟨⟨adj eleven (by decide +kernel), adj eleven (by decide +kernel), adj eleven (by decide +kernel)⟩, ⟨adj eleven (by decide +kernel), adj eleven (by decide +kernel), adj eleven (by decide +kernel)⟩,
    by decide, ⟨adj eleven (by decide +kernel), adj eleven (by decide +kernel)⟩, ⟨adj eleven (by decide +kernel), adj eleven (by decide +kernel)⟩, adj eleven (by decide +kernel)⟩

/-- **The implication**: a colouring of the eleven rays that selects `A` (ray 0) selects `F` (ray 10). -/
theorem implication {c : Finset (Fin 11)} (hc : IsColouring (orthGraph fun a => toE (eleven a)) c) (h : 0 ∈ c) : 10 ∈ c := by
  have R := rules_of_mixture ⟨_, mix_single hc⟩
  have a := R.clifton _ _ _ _ _ _ _ _ eleven_clifton
  have b := ind_pair hc (adj eleven (a := 0) (b := 9) (by decide +kernel))
  have d := ind_base hc (adj eleven (a := 1) (b := 9) (by decide +kernel)) (adj eleven (a := 1) (b := 10) (by decide +kernel)) (adj eleven (a := 9) (b := 10) (by decide +kernel))
  rw [ind_of_mem h] at a b
  by_contra hn
  rw [ind_of_not hn] at d
  linarith

/-- It is not vacuous: some colouring selects `A`. -/
theorem eleven_selects : ∃ c, IsColouring (orthGraph fun a => toE (eleven a)) c ∧ 0 ∈ c := by
  have iff : ∀ a b, (orthGraph fun a => toE (eleven a)).Adj a b ↔ a ≠ b ∧ (dot (eleven a) (eleven b)).1 = 0 := fun a b => by
    have e : dot (eleven a) (eleven b) = ((dot (eleven a) (eleven b)).1, 0, 0, 0) := by revert a b; decide +kernel
    rw [orthGraph_adj, inner_toE, e, ev_whole]; simp
  refine ⟨{0, 2, 4, 10}, ⟨fun v hv w hw => ?_, fun t ht => ?_⟩, by decide⟩
  · rw [iff]; revert v w; decide +kernel
  · obtain ⟨u, v, w, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    rw [iff] at h1 h2 h3
    clear ht
    revert u v w; decide +kernel

theorem eleven_sharp {s : ℝ} (h : Works (fun a => toE (eleven a)) s) : s ≤ 0 := by
  obtain ⟨μ, M⟩ := h.2.2 (toE (eleven 0)) (eleven_rays.1 0)
  have le : noisy (fun a => toE (eleven a)) s (toE (eleven 0)) 0 ≤ noisy (fun a => toE (eleven a)) s (toE (eleven 0)) 10 := by
    rw [M.marginal, M.marginal]
    refine sum_le_sum fun c _ => ?_
    by_cases h0 : μ c = 0
    · rw [h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (M.nonneg c)
      by_cases h1 : 0 ∈ c
      · rw [ind_of_mem h1, ind_of_mem (implication (M.support c h0) h1)]
      · rw [ind_of_not h1]; exact ind_nonneg _ _
  unfold noisy at le
  rw [cosSq_toE, cosSq_toE, show dot (eleven 0) (eleven 0) = (3, 0, 0, 0) by decide +kernel, show dot (eleven 0) (eleven 10) = (4, 0, 0, 0) by decide +kernel,
    show dot (eleven 10) (eleven 10) = (6, 0, 0, 0) by decide +kernel, ev_whole, ev_whole, ev_whole] at le
  norm_num at le; linarith

end SphericalMixtures
