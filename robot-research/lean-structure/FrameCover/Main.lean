import FrameCover.Volume
import FrameCover.Exists

/-!
# Three missing labels in the space of frames; spinning a frame (math-model 062, 062b): the main theorems

Definitions: `Statement.lean`.  `Islands.Uncolourable x T`: nonzero vectors `x v`, a finite list `T` of orthogonal triples of them, no
colouring for these triples.  Different `v` may lie on one line, unless `BowTies.IsRays x` is assumed.
-/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules

namespace FrameCover

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-! ### 062, item 1 -/

/-- **Item 1.**  In every generic frame there are for the three labels `i` a listed base `B i` in which no ray has the label `i`, and a gap `w i`
in it with inequality (1) for `i`, hence `|x_i| > √2-1`; the three pairs `(w i, B i)` are different. -/
theorem item1 (hU : Islands.Uncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) (hg : Generic x T e) :
    ∃ (w : Fin 3 → V) (B : Fin 3 → Finset V), (∀ i, B i ∈ T ∧ w i ∈ B i ∧ (∀ u ∈ B i, ¬Label e (x u) i) ∧ Gp (ab e (x (w i))) ∧
      One (ab e (x (w i))) i ∧ √2 - 1 < ab e (x (w i)) i) ∧ Function.Injective fun i => (w i, B i) := three_labels hU he hg

/-! ### 062, item 2 -/

/-- **Item 2.**  If `v` is the only gap among the rays in bases: at least three bases go through it, all three inequalities (1) hold, its bases
span more than `δ = arcsin ((√2-1)/2)`, and for the label `k` of a smallest coordinate of `v` there is a base through `v`, without the label
`k`, with no ray in any coordinate plane. -/
theorem item2 (hU : Islands.Uncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) (hg : Generic x T e) {v : V}
    (h1 : ∀ u ∈ rays T, Gp (ab e (x u)) → u = v) :
    3 ≤ r T v ∧ (∀ i, One (ab e (x v)) i) ∧ ¬SpanLe x T v δ ∧
      ∀ k, (∀ i, ab e (x v) k ≤ ab e (x v) i) → ∃ t ∈ T, v ∈ t ∧ (∀ u ∈ t, ¬Label e (x u) k) ∧ ∀ u ∈ t, ∀ i, ⟪x u, e i⟫_ℝ ≠ 0 :=
  single_gap hU he hg h1

/-- `δ` is more than 11.95 degrees. -/
theorem δ_gt : 11.95 * (Real.pi / 180) < δ := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have g : 1.41421 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have l := s2_lt
  set y := 11.95 * (Real.pi / 180) / 3 with hy
  have y1 : 0.069522 < y := by rw [hy]; linarith
  have y2 : y < 0.069523 := by rw [hy]; linarith
  have b := (abs_le.1 (Real.sin_bound (x := y) (by rw [abs_of_pos (by linarith)]; linarith))).2
  rw [abs_of_pos (by linarith)] at b
  have y3 : 0.069522 ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) y1.le 3
  have y4 : y ^ 5 ≤ 0.069523 ^ 5 := pow_le_pow_left₀ (by linarith) y2.le 5
  have s1 : Real.sin y < 0.06947 := by norm_num at y3 y4 ⊢; linarith
  have s0 : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have t : Real.sin (3 * y) < (√2 - 1) / 2 := by
    rw [Real.sin_three_mul]
    have : 3 * Real.sin y - 4 * Real.sin y ^ 3 ≤ 3 * 0.06947 - 4 * 0.06947 ^ 3 := by
      nlinarith [mul_pos s0 s0, mul_nonneg (sub_nonneg.2 s1.le) (by nlinarith [mul_pos s0 s0] : (0:ℝ) ≤ 3 - 4 * (0.06947 ^ 2 + 0.06947 * Real.sin y + Real.sin y ^ 2))]
    refine this.trans_lt ?_
    norm_num; linarith
  have e : 11.95 * (Real.pi / 180) = 3 * y := by rw [hy]; ring
  rw [e]
  exact (Real.lt_arcsin_iff_sin_lt ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 t

/-! ### 062, item 3 -/

/-- **Item 3.**  For any rotation-invariant random frame (`Uniform μ`; such `μ` exist: `exists_uniform`) and any fixed ray: it is a gap with
probability `3/√2 - 2`, and a gap satisfying the three inequalities (1) with probability `1 - 3√2 log 2/π`. -/
theorem item3 {μ : Measure (Fin 3 → E)} (h : Uniform μ) {u : E} (hu : u ≠ 0) :
    μ.real {e | Gp (ab e u)} = 3 / √2 - 2 ∧
    μ.real {e | Gp (ab e u) ∧ ∀ i, One (ab e u) i} = 1 - 3 * √2 * Real.log 2 / Real.pi := by
  refine ⟨?_, by rw [h.prob_good hu, b_eq]⟩
  rw [h.prob_gap hu]; unfold StarBases.g StarBases.c45
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one]; ring

/-- `b = 0.063922…` -/
theorem b_num : 0.063922 < b ∧ b < 0.063923 := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  have g : 1.414213 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have g1 : 1.41421356 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have g2 : √2 < 1.41421357 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have π0 := Real.pi_pos
  have a1 : √2 * Real.log 2 < 1.41421357 * 0.6931471808 := mul_lt_mul'' g2 l2 (by positivity) (by linarith)
  have a2 : 1.41421356 * 0.6931471803 < √2 * Real.log 2 := mul_lt_mul'' g1 l1 (by norm_num) (by norm_num)
  rw [b_eq]
  have c1 : 3 * √2 * Real.log 2 / Real.pi < 0.936078 := by rw [div_lt_iff₀ π0]; nlinarith
  have c2 : 0.936077 < 3 * √2 * Real.log 2 / Real.pi := by rw [lt_div_iff₀ π0]; nlinarith
  constructor <;> linarith

/-! ### 062, section 4 -/

/-- **The two covering inequalities**, `n` rays in bases, `m` in at least two, `h` in at least three that span more than `δ`:
`2 ≤ g n + b h` and `3 ≤ g (n + m) + b h`. -/
theorem covering' (hU : Islands.Uncolourable x T) :
    2 ≤ StarBases.g * (rays T).card + b * (wide x T).card ∧
    3 ≤ StarBases.g * ((rays T).card + (shared T).card) + b * (wide x T).card := by
  obtain ⟨μ, h⟩ := exists_uniform; exact covering hU h

/-- Without a ray that can be the single gap: `n + m ≥ 25`. -/
theorem covering_25 (hU : Islands.Uncolourable x T) (h0 : wide x T = ∅) : 25 ≤ (rays T).card + (shared T).card := by
  obtain ⟨μ, h⟩ := exists_uniform; exact double_covering hU h h0

/-! ### 062b -/

open Classical in
/-- **062b, (1), (2), (3)**, every unit pole `v`, every choice `S` within the pairs of ties. -/
theorem pole_tests (hx : BowTies.IsRays x) (hU : Islands.Uncolourable x T) {v : E} (hv : ‖v‖ = 1) {S : Finset V} (hS : TextSelection x T v S) :
    (2 ≤ D x T v + ∑ u ∈ P x T v, A (ht x v u) + ∑ u ∈ K x T v S, B (ht x v u)) ∧
    (3 ≤ ∑ u ∈ ties x T v \ S, ((min 2 (r T u) : ℕ) : ℝ) + ∑ u ∈ P x T v, ((min 2 (r T u) : ℕ) : ℝ) * A (ht x v u) +
      ∑ u ∈ K x T v S, B (ht x v u)) ∧
    (((M T S).card + 2 : ℕ) ≤ ∑ u ∈ ties x T v \ S, ((min ((M T S).card + 2) (r T u) : ℕ) : ℝ) +
      ∑ u ∈ P x T v, ((min ((M T S).card + 2) (r T u) : ℕ) : ℝ) * A (ht x v u)) := by
  exact pole hx hU hv hS

/-- **The weights** `A` and `B` of the text (`u t` is its `u(t)`), on `0 ≤ t < 1/√2`. -/
theorem weights {t : ℝ} (h0 : 0 ≤ t) (h : t ^ 2 < 1 / 2) :
    A t = 2 / Real.pi * Real.arcsin (t ^ 2 / (1 - t ^ 2)) ∧ (t ≤ √2 - 1 → B t = 0) ∧
    (√2 - 1 < t → t ≤ 1 / 2 → B t = 2 / Real.pi * Real.arccos (√2 / (1 + t))) ∧
    (1 / 2 < t → B t = 2 / Real.pi * Real.arcsin (1 - 2 * u t ^ 2 / (1 - t ^ 2))) :=
  ⟨A_eq h, B_zero h0, fun h1 h2 => B_low h1.le h2, fun h1 => B_high h1 h⟩

/-- **Double covering at every spin**: no ties and `K` empty.  Then at every spin, generic or not, at least two rays of `P` have both other
squared coordinates at most `1/2`. -/
theorem double_cover (hU : Islands.Uncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) {S : Finset V} (hS : Selection x T (e 0) S)
    (ht : ties x T (e 0) = ∅) (hK : K x T (e 0) S = ∅) (θ : ℝ) :
    2 ≤ Set.ncard {v | v ∈ P x T (e 0) ∧ ∀ i, ab (spin e θ) (x v) i ^ 2 ≤ 1 / 2} := by
  classical
  have h := (spin_all hU he hS θ).1
  rw [ht, hK] at h
  simp only [Finset.empty_sdiff, Finset.card_empty, Finset.filter_empty, zero_add, add_zero] at h
  refine h.trans (le_of_eq ?_)
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp

end FrameCover
