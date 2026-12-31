import ExceptionalProducts.Rigid
import ExceptionalProducts.Linear
import EqualProducts.Corollaries
/-!
# Section 2: the relation that fails at 1/2; section 3: all ratios from the splits
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-! ### The logarithms of a system -/

/-- Base-two logarithm of the absolute value of a coordinate. -/
noncomputable def lg (x : V → E) (v : V) (i : Fin 3) : ℝ := Real.logb 2 |co b (x v) i|

theorem lg_add {v w : V} {i : Fin 3} (h : co b (x v) i * co b (x w) i ≠ 0) :
    lg b x v i + lg b x w i = Real.logb 2 (absProd b (x v) (x w) i) := by
  rw [absProd_co, abs_mul, Real.logb_mul (abs_ne_zero.2 (left_ne_zero_of_mul h)) (abs_ne_zero.2 (right_ne_zero_of_mul h))]; rfl

theorem absProd_two {v w : V} (h0 : ⟪x v, x w⟫_ℝ = 0) {i j k : Fin 3} (d : D i j k) (pk : co b (x v) k * co b (x w) k = 0) :
    absProd b (x v) (x w) i = absProd b (x v) (x w) j := by
  have := orth_D b d h0
  rw [pk, add_zero] at this
  rw [absProd_co, absProd_co, eq_neg_of_add_eq_zero_left this, abs_neg]

theorem lg_two {v w : V} (h0 : ⟪x v, x w⟫_ℝ = 0) {i j k : Fin 3} (d : D i j k) (pk : co b (x v) k * co b (x w) k = 0)
    (pi : co b (x v) i * co b (x w) i ≠ 0) : lg b x v i + lg b x w i = lg b x v j + lg b x w j := by
  have e := absProd_two b h0 d pk
  have pj : co b (x v) j * co b (x w) j ≠ 0 := by
    intro pj; rw [absProd_co, absProd_co, pj, abs_zero, abs_eq_zero] at e; exact pi e
  rw [lg_add b pi, lg_add b pj, e]

/-- Difference of the logarithms in a three-term equation. -/
theorem lg_three {v w : V} (hv : Interior b (x v)) (hw : Interior b (x w)) {i k : Fin 3} {r : ℝ} (hr : 0 < r)
    (e : absProd b (x v) (x w) i = r * absProd b (x v) (x w) k) : lg b x v i + lg b x w i = lg b x v k + lg b x w k + Real.logb 2 r := by
  have p : absProd b (x v) (x w) k ≠ 0 := abs_ne_zero.2 (mul_ne_zero (hv k) (hw k))
  rw [lg_add b (mul_ne_zero (hv i) (hw i)), lg_add b (mul_ne_zero (hv k) (hw k)), e, Real.logb_mul hr.ne' p, add_comm]

theorem lg_half : Real.logb 2 (1 / 2) = -1 := by
  rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]

/-- The right sides: `-1 = log₂ (1/2)`, and `log₂ a`, `log₂ (1-a)` for the exceptional values. -/
noncomputable def rhs (A : Set ℝ) : Option (A × Bool) → ℝ
  | none => -1
  | some (a, false) => Real.logb 2 a
  | some (a, true) => Real.logb 2 (1 - a)

/-- **The equations (3)** hold for the logarithms of a system. -/
theorem logSol : LogSol b x (lg b x) (rhs (Exc b x)) where
  two := fun v w h0 i j k d pk pi => lg_two b h0 d pk pi
  three := fun v w h0 hv hw i j k d e => by
    obtain ⟨s0, s1, -⟩ := split_spec b hv hw h0
    by_cases hs : split b (x v) (x w) = 1 / 2
    · refine ⟨none, ?_⟩
      rw [rhs, ← lg_half]
      apply lg_three b hv hw (by norm_num)
      rcases split_any b hv hw d e with ⟨-, e, -⟩ | ⟨-, -, e⟩ <;> rw [e, hs]; norm_num
    · have m : split b (x v) (x w) ∈ Exc b x := ⟨hs, v, w, hv, hw, h0, rfl⟩
      rcases split_any b hv hw d e with ⟨-, e, -⟩ | ⟨-, -, e⟩
      · exact ⟨some (⟨_, m⟩, false), lg_three b hv hw s0 e⟩
      · exact ⟨some (⟨_, m⟩, true), lg_three b hv hw (by linarith) e⟩

/-! ### Relation (1) -/

theorem sum_rhs {A : Set ℝ} (hA : A.Finite) [Fintype A] (z : Option (A × Bool) → ℤ) (F : Option (A × Bool) → ℝ) (p q : ℝ → ℤ)
    (hp : ∀ a : A, p a = z (some (a, false))) (hq : ∀ a : A, q a = z (some (a, true))) (G G' : ℝ → ℝ)
    (h1 : ∀ a : A, F (some (a, false)) = G a) (h2 : ∀ a : A, F (some (a, true)) = G' a) :
    ∑ c, (z c : ℝ) * F c = z none * F none + ∑ a ∈ hA.toFinset, (p a * G a + q a * G' a) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_subtype (p := fun a => a ∈ A) hA.toFinset (fun a => by simp) (fun a => (p a * G a + q a * G' a : ℝ))]
  exact Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_bool, h1, h2, hp, hq]; ring

theorem logb_zpow' {r : ℝ} (h : 0 < r) (n : ℤ) : Real.logb 2 (r ^ n) = n * Real.logb 2 r := by
  rw [← Real.rpow_intCast, Real.logb_rpow_eq_mul_logb_of_pos h]

theorem log_prod {A : Finset ℝ} (hA : ∀ a ∈ A, 0 < a ∧ a < 1) (p q : ℝ → ℤ) :
    Real.logb 2 (∏ a ∈ A, a ^ p a * (1 - a) ^ q a) = ∑ a ∈ A, (p a * Real.logb 2 a + q a * Real.logb 2 (1 - a)) := by
  rw [Real.logb_prod]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have := hA a ha
    have a0 : a ≠ 0 := this.1.ne'
    have a1 : 1 - a ≠ 0 := by linarith
    rw [Real.logb_mul (zpow_ne_zero _ a0) (zpow_ne_zero _ a1), logb_zpow' this.1, logb_zpow' (by linarith)]
  · intro a ha
    have := hA a ha
    exact mul_ne_zero (zpow_ne_zero _ this.1.ne') (zpow_ne_zero _ (by linarith))

/-- The equation in (1) with logarithms. -/
theorem prod_iff {A : Finset ℝ} (hA : ∀ a ∈ A, 0 < a ∧ a < 1) (p q : ℝ → ℤ) (s : ℤ) :
    ∏ a ∈ A, a ^ p a * (1 - a) ^ q a = 2 ^ s ↔ ∑ a ∈ A, (p a * Real.logb 2 a + q a * Real.logb 2 (1 - a)) = s := by
  have pos : 0 < ∏ a ∈ A, a ^ p a * (1 - a) ^ q a := Finset.prod_pos fun a ha => by
    have := hA a ha
    exact mul_pos (zpow_pos this.1 _) (zpow_pos (by linarith) _)
  have e : Real.logb 2 ((2 : ℝ) ^ s) = s := by rw [logb_zpow' two_pos, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [← log_prod hA, ← e]
  exact ⟨fun h => by rw [h], fun h => Real.logb_injOn_pos (by norm_num) pos (zpow_pos two_pos s : (0 : ℝ) < 2 ^ s) h⟩

/-- **Section 2, any system, any frame.**  Either relation (1) holds between the exceptional values, or there are vectors `y v` with
the same signs and zeros of the coordinates, all absolute values rational powers of 2, that keep all right angles. -/
theorem relation_or_image [Finite V] (h0 : ∀ v, x v ≠ 0) : Relation (Exc b x) ∨
    ∃ y : V → E, (∀ v, y v ≠ 0) ∧ (∀ v w, ⟪x v, x w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0) ∧
      (∀ v i, SignType.sign (co b (y v) i) = SignType.sign (co b (x v) i)) ∧
      ∀ v i, co b (x v) i ≠ 0 → ∃ q : ℚ, |co b (y v) i| = 2 ^ (q : ℝ) := by
  classical
  have hA := exc_finite (x := x) b
  have : Fintype (Exc b x) := hA.fintype
  by_cases H : ∀ z : Option (Exc b x × Bool) → ℤ, ∑ i, (z i : ℚ) • rhs (Exc b x) i = 0 → ∑ i, (z i : ℚ) * (-1 : ℚ) = 0
  · right
    obtain ⟨f, hf⟩ := exists_functional (rhs (Exc b x)) (fun _ => -1) H
    obtain ⟨y, y0, yo, ys, yp⟩ := (logSol b (x := x)).image b f hf h0
    exact ⟨y, y0, yo, ys, fun v i hi => ⟨_, yp v i hi⟩⟩
  · left
    push Not at H
    obtain ⟨z, h1, h2⟩ := H
    let p : ℝ → ℤ := fun a => if h : a ∈ Exc b x then z (some (⟨a, h⟩, false)) else 0
    let q : ℝ → ℤ := fun a => if h : a ∈ Exc b x then z (some (⟨a, h⟩, true)) else 0
    have hp : ∀ a : Exc b x, p a = z (some (a, false)) := fun a => by simp [p]
    have hq : ∀ a : Exc b x, q a = z (some (a, true)) := fun a => by simp [q]
    refine ⟨hA, p, q, z none, ?_, ?_⟩
    · rw [prod_iff fun a ha => by have := exc_range b (hA.mem_toFinset.1 ha); exact ⟨this.1, by linarith⟩]
      have := sum_rhs hA z (rhs _) p q hp hq (Real.logb 2) (fun a => Real.logb 2 (1 - a)) (fun _ => rfl) (fun _ => rfl)
      simp only [Rat.smul_def, Rat.cast_intCast] at h1
      rw [h1, rhs] at this; linarith
    · intro e
      apply h2
      have := sum_rhs hA z (fun _ => 1) p q hp hq (fun _ => 1) (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
      have e : (z none : ℝ) + ∑ a ∈ hA.toFinset, ((p a : ℝ) + q a) = 0 := by exact_mod_cast e
      simp only [mul_one] at this
      rw [e] at this
      have : ∑ i, (z i : ℚ) = 0 := by exact_mod_cast this
      rw [← Finset.sum_mul, this, zero_mul]

/-- The image satisfies condition (1) of 050. -/
theorem image_twoEqual {y : V → E} (h : ∀ v i, co b (y v) i ≠ 0 → ∃ q : ℚ, |co b (y v) i| = 2 ^ (q : ℝ)) : TwoEqual b y := by
  refine twoEqual_of_powers b fun v i j hi hj => ?_
  obtain ⟨p, hp⟩ := h v i hi; obtain ⟨q, hq⟩ := h v j hj
  refine ⟨p - q, ?_⟩
  have hp : |⟪b i, y v⟫_ℝ| = 2 ^ (p : ℝ) := hp
  have hq : |⟪b j, y v⟫_ℝ| = 2 ^ (q : ℝ) := hq
  rw [abs_div, hp, hq, ← Real.rpow_sub two_pos]; push_cast; rfl

theorem sign_ne {r s : ℝ} (h : SignType.sign r = SignType.sign s) : r ≠ 0 ↔ s ≠ 0 := by
  rw [← sign_ne_zero, h, sign_ne_zero]

/-- **At most 30 rays: relation (1) holds, in every frame.** -/
theorem relation_30 [Fintype V] (hx : IsKS x) (h30 : Fintype.card V ≤ 30) : Relation (Exc b x) := by
  rcases relation_or_image b hx.ne_zero with h | ⟨y, y0, yo, ys, yp⟩
  · exact h
  · obtain ⟨W, _, f, hf, hk, -⟩ := image_ks hx y0 yo
    have := at_least_31 b hk (image_twoEqual b fun w i hi => yp (f w) i ((sign_ne (ys _ _)).1 hi))
    have := Fintype.card_le_of_injective f hf
    omega

/-- In (1) some exponent on an exceptional value is not zero. -/
theorem Relation.nontrivial {A : Set ℝ} (h : Relation A) : ∃ (hA : A.Finite) (p q : ℝ → ℤ) (s : ℤ),
    ∏ a ∈ hA.toFinset, a ^ p a * (1 - a) ^ q a = 2 ^ s ∧ s + ∑ a ∈ hA.toFinset, (p a + q a) ≠ 0 ∧ ∃ a ∈ A, p a ≠ 0 ∨ q a ≠ 0 := by
  obtain ⟨hA, p, q, s, h1, h2⟩ := h
  refine ⟨hA, p, q, s, h1, h2, ?_⟩
  by_contra no
  push Not at no
  have z : ∀ a ∈ hA.toFinset, p a = 0 ∧ q a = 0 := fun a ha => no a (hA.mem_toFinset.1 ha)
  rw [Finset.prod_congr rfl (g := fun _ => 1) fun a ha => by rw [(z a ha).1, (z a ha).2]; simp, Finset.prod_const_one] at h1
  rw [Finset.sum_congr rfl (g := fun _ => 0) fun a ha => by rw [(z a ha).1, (z a ha).2]; simp, Finset.sum_const_zero, add_zero] at h2
  have := zpow_right_injective₀ (two_pos (α := ℝ)) (by norm_num) (show (2 : ℝ) ^ (0 : ℤ) = 2 ^ s by rw [zpow_zero, h1])
  exact h2 this.symm

/-- `k ≥ 1`. -/
theorem Relation.pos {A : Set ℝ} (h : Relation A) : 1 ≤ A.ncard := by
  obtain ⟨hA, -, -, -, -, -, a, ha, -⟩ := h.nontrivial
  exact (Set.ncard_pos hA).2 ⟨a, ha⟩

/-- **Inequality (4)**, for the exponents of a relation (1): some exceptional value is at most `(1/2)·2^(-|s + ∑(p+q)| / P)`,
`P = ∑ (|p a| + |q a|) > 0`. -/
theorem quantitative {A : Set ℝ} (hA : A.Finite) (h01 : ∀ a ∈ A, 0 < a ∧ a < 1 / 2) (p q : ℝ → ℤ) (s : ℤ)
    (h1 : ∏ a ∈ hA.toFinset, a ^ p a * (1 - a) ^ q a = 2 ^ s) (h2 : s + ∑ a ∈ hA.toFinset, (p a + q a) ≠ 0) :
    0 < ∑ a ∈ hA.toFinset, (|p a| + |q a|) ∧ ∃ a ∈ A, a ≤ 1 / 2 *
      2 ^ (-(|((s + ∑ a ∈ hA.toFinset, (p a + q a) : ℤ) : ℝ)| / ((∑ a ∈ hA.toFinset, (|p a| + |q a|) : ℤ) : ℝ))) := by
  obtain ⟨-, p', q', s', -⟩ := Relation.nontrivial ⟨hA, p, q, s, h1, h2⟩
  have P0 : 0 < ∑ a ∈ hA.toFinset, (|p a| + |q a|) := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => by positivity) fun e => ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => by positivity).1 e.symm
    have z : ∀ a ∈ hA.toFinset, p a = 0 ∧ q a = 0 := fun a ha => by
      have := z a ha; have := abs_nonneg (p a); have := abs_nonneg (q a)
      exact ⟨abs_eq_zero.1 (by omega), abs_eq_zero.1 (by omega)⟩
    rw [Finset.prod_congr rfl (g := fun _ => 1) fun a ha => by rw [(z a ha).1, (z a ha).2]; simp, Finset.prod_const_one] at h1
    rw [Finset.sum_congr rfl (g := fun _ => 0) fun a ha => by rw [(z a ha).1, (z a ha).2]; simp, Finset.sum_const_zero, add_zero] at h2
    exact h2 (zpow_right_injective₀ (two_pos (α := ℝ)) (by norm_num) (show (2 : ℝ) ^ (0 : ℤ) = 2 ^ s by rw [zpow_zero, h1])).symm
  refine ⟨P0, ?_⟩
  by_contra no
  push Not at no
  have P0' : (0 : ℝ) < ((∑ a ∈ hA.toFinset, (|p a| + |q a|) : ℤ) : ℝ) := by exact_mod_cast P0
  set P : ℝ := ((∑ a ∈ hA.toFinset, (|p a| + |q a|) : ℤ) : ℝ) with hP
  set D : ℝ := ((s + ∑ a ∈ hA.toFinset, (p a + q a) : ℤ) : ℝ) with hD
  -- the change of each logarithm is less than `|D| / P`
  have small : ∀ a ∈ hA.toFinset, |Real.logb 2 a + 1| < |D| / P ∧ |Real.logb 2 (1 - a) + 1| < |D| / P := by
    intro a ha
    have m := hA.mem_toFinset.1 ha
    obtain ⟨a0, a1⟩ := h01 a m
    have l := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) (no a m)
    rw [Real.logb_mul (by norm_num) (by positivity), lg_half, Real.logb_rpow (by norm_num) (by norm_num)] at l
    have u : Real.logb 2 a < -1 := by rw [← lg_half]; exact Real.logb_lt_logb (by norm_num) a0 a1
    have v : -1 < Real.logb 2 (1 - a) := by rw [← lg_half]; exact Real.logb_lt_logb (by norm_num) (by norm_num) (by linarith)
    have w : Real.logb 2 a + Real.logb 2 (1 - a) ≤ -2 := by
      rw [← Real.logb_mul a0.ne' (by linarith), Real.logb_le_iff_le_rpow (by norm_num) (mul_pos a0 (by linarith)),
        show ((2 : ℝ) ^ (-2 : ℝ)) = 1 / 4 by rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num]
      nlinarith [sq_nonneg (a - 1 / 2)]
    rw [abs_of_neg (show Real.logb 2 a + 1 < 0 by linarith), abs_of_pos (show 0 < Real.logb 2 (1 - a) + 1 by linarith)]
    constructor <;> linarith
  have e := (prod_iff (fun a ha => by have := h01 a (hA.mem_toFinset.1 ha); exact ⟨this.1, by linarith⟩) p q s).1 h1
  have De : D = ∑ a ∈ hA.toFinset, (p a * (Real.logb 2 a + 1) + q a * (Real.logb 2 (1 - a) + 1)) := by
    rw [hD]; push_cast; rw [← e, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have ne : ∃ a ∈ hA.toFinset, 0 < |p a| + |q a| := by
    by_contra n; push Not at n; exact absurd (Finset.sum_nonpos n) (by omega)
  have : |D| < ∑ a ∈ hA.toFinset, (|(p a : ℝ)| + |(q a : ℝ)|) * (|D| / P) := by
    have bd : ∀ a ∈ hA.toFinset, |(p a * (Real.logb 2 a + 1) + q a * (Real.logb 2 (1 - a) + 1) : ℝ)| ≤
        |(p a : ℝ)| * |Real.logb 2 a + 1| + |(q a : ℝ)| * |Real.logb 2 (1 - a) + 1| := fun a _ => by
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    nth_rewrite 1 [De]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (Finset.sum_lt_sum (fun a ha => (bd a ha).trans ?_) ?_)
    · obtain ⟨s1, s2⟩ := small a ha
      have := mul_le_mul_of_nonneg_left s1.le (abs_nonneg (p a : ℝ)); have := mul_le_mul_of_nonneg_left s2.le (abs_nonneg (q a : ℝ))
      linarith
    · obtain ⟨a, ha, pq⟩ := ne
      refine ⟨a, ha, (bd a ha).trans_lt ?_⟩
      obtain ⟨s1, s2⟩ := small a ha
      have := mul_le_mul_of_nonneg_left s1.le (abs_nonneg (p a : ℝ)); have := mul_le_mul_of_nonneg_left s2.le (abs_nonneg (q a : ℝ))
      rcases lt_or_ge 0 |p a| with h | h
      · have := mul_lt_mul_of_pos_left s1 (show (0 : ℝ) < |(p a : ℝ)| by exact_mod_cast h); linarith
      · have := mul_lt_mul_of_pos_left s2 (show (0 : ℝ) < |(q a : ℝ)| by exact_mod_cast (by omega : 0 < |q a|)); linarith
  rw [← Finset.sum_mul] at this
  have PP : ∑ a ∈ hA.toFinset, (|(p a : ℝ)| + |(q a : ℝ)|) = P := by rw [hP]; push_cast; rfl
  rw [PP, mul_div_cancel₀ _ P0'.ne'] at this
  exact lt_irrefl _ this

/-! ### Section 3: the ratios -/

/-- The space spanned over `ℚ` by the logarithms of the numbers in (2). -/
noncomputable def splitSpan (A : Set ℝ) : Submodule ℚ ℝ := Submodule.span ℚ (Set.range (rhs A))

/-- **(2) with logarithms**: `log₂ |pᵢ/pⱼ|` is a rational combination of `1`, `log₂ a`, `log₂ (1-a)`, `a` exceptional. -/
theorem ratio_mem_span (S : Stiff x) (v : V) (i j : Fin 3) (hi : co b (x v) i ≠ 0) (hj : co b (x v) j ≠ 0) :
    Real.logb 2 |co b (x v) i / co b (x v) j| ∈ splitSpan (Exc b x) := by
  by_contra no
  obtain ⟨f, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem no inferInstance
  have h2 : ∀ c, f (rhs (Exc b x) c) = 0 := fun c => by
    have : f (rhs (Exc b x) c) ∈ (splitSpan (Exc b x)).map f := ⟨_, Submodule.subset_span ⟨c, rfl⟩, rfl⟩
    rwa [h2, Submodule.mem_bot] at this
  have := homog_const b S ((logSol b (x := x)).homog b f h2) v i j hi hj
  have : f (lg b x v i) = f (lg b x v j) := by exact_mod_cast this
  apply h1
  rw [abs_div, Real.logb_div (abs_ne_zero.2 hi) (abs_ne_zero.2 hj), map_sub]
  exact sub_eq_zero.2 this

/-- **(2)**: every absolute ratio of two nonzero coordinates of a ray is a product of rational powers of `2`, `a`, `1-a`. -/
theorem ratio_powers [Finite V] (S : Stiff x) (v : V) (i j : Fin 3) (hi : co b (x v) i ≠ 0) (hj : co b (x v) j ≠ 0) :
    ∃ (r : ℚ) (p q : ℝ → ℚ), |co b (x v) i / co b (x v) j| =
      2 ^ (r : ℝ) * ∏ a ∈ (exc_finite (x := x) b).toFinset, a ^ (p a : ℝ) * (1 - a) ^ (q a : ℝ) := by
  classical
  have hA := exc_finite (x := x) b
  have : Fintype (Exc b x) := hA.fintype
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (ratio_mem_span b S v i j hi hj)
  rw [Fintype.sum_option, Fintype.sum_prod_type] at hc
  let p : ℝ → ℚ := fun a => if h : a ∈ Exc b x then c (some (⟨a, h⟩, false)) else 0
  let q : ℝ → ℚ := fun a => if h : a ∈ Exc b x then c (some (⟨a, h⟩, true)) else 0
  refine ⟨-c none, p, q, ?_⟩
  have rg : ∀ a ∈ hA.toFinset, 0 < a ∧ 0 < 1 - a := fun a ha => by
    have := exc_range b (hA.mem_toFinset.1 ha); exact ⟨this.1, by linarith⟩
  have pp : ∀ a ∈ hA.toFinset, 0 < a ^ (p a : ℝ) * (1 - a) ^ (q a : ℝ) := fun a ha =>
    mul_pos (Real.rpow_pos_of_pos (rg a ha).1 _) (Real.rpow_pos_of_pos (rg a ha).2 _)
  have t0 := Real.rpow_pos_of_pos (two_pos (α := ℝ)) ((-c none : ℚ) : ℝ)
  apply Real.logb_injOn_pos (b := 2) (by norm_num) (abs_pos.2 (div_ne_zero hi hj)) (mul_pos t0 (Finset.prod_pos pp))
  rw [Real.logb_mul t0.ne' (Finset.prod_pos pp).ne', Real.logb_rpow (by norm_num) (by norm_num), Real.logb_prod _ _ fun a ha => (pp a ha).ne', ← hc,
    Finset.sum_subtype (p := fun a => a ∈ Exc b x) hA.toFinset (fun a => by simp)]
  congr 1
  · rw [rhs, Rat.smul_def]; push_cast; ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨a0, a1⟩ := rg a (by simp)
    rw [Real.logb_mul (Real.rpow_pos_of_pos a0 _).ne' (Real.rpow_pos_of_pos a1 _).ne', Real.logb_rpow_eq_mul_logb_of_pos a0,
      Real.logb_rpow_eq_mul_logb_of_pos a1, Fintype.sum_bool, rhs, rhs, Rat.smul_def, Rat.smul_def]
    simp [p, q]; ring

/-- **No further freedom**: a stiff system is determined by signs, zeros and the ratios of the products at its right angles.  `y` need not be
stiff, and may have more right angles. -/
theorem placement_unique (S : Stiff x) {y : V → E} (hs : ∀ v i, SignType.sign (co b (y v) i) = SignType.sign (co b (x v) i))
    (hr : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ∀ i k, co b (x v) i * co b (x w) i ≠ 0 → co b (x v) k * co b (x w) k ≠ 0 →
      absProd b (y v) (y w) i * absProd b (x v) (x w) k = absProd b (x v) (x w) i * absProd b (y v) (y w) k) : SameRays x y := by
  have ne : ∀ v i, co b (x v) i ≠ 0 → co b (y v) i ≠ 0 := fun v i h => (sign_ne (hs v i)).2 h
  have hh : Homog b x fun v i => lg b y v i - lg b x v i := by
    intro v w h0 i k pi pk
    have p : ∀ i, co b (x v) i * co b (x w) i ≠ 0 → co b (y v) i * co b (y w) i ≠ 0 := fun i h =>
      mul_ne_zero (ne v i (left_ne_zero_of_mul h)) (ne w i (right_ne_zero_of_mul h))
    have a1 := lg_add b pi; have a2 := lg_add b pk; have a3 := lg_add b (p i pi); have a4 := lg_add b (p k pk)
    have z : ∀ {p q : E} {i}, co b p i * co b q i ≠ 0 → absProd b p q i ≠ 0 := fun h => abs_ne_zero.2 h
    have := congrArg (Real.logb 2) (hr v w h0 i k pi pk)
    rw [Real.logb_mul (z (p i pi)) (z pk), Real.logb_mul (z pi) (z (p k pk)), ← a1, ← a2, ← a3, ← a4] at this
    show lg b y v i - lg b x v i + (lg b y w i - lg b x w i) = lg b y v k - lg b x v k + (lg b y w k - lg b x w k)
    linarith
  intro v
  obtain ⟨i, hi⟩ : ∃ i, co b (x v) i ≠ 0 := by
    by_contra no; push Not at no; exact co_ne b (S.ne_zero v) (funext no)
  have hr : 0 < co b (y v) i / co b (x v) i := by
    rcases lt_or_gt_of_ne hi with h | h
    · have := hs v i; rw [sign_neg h, sign_eq_neg_one_iff] at this; exact div_pos_of_neg_of_neg this h
    · have := hs v i; rw [sign_pos h, sign_eq_one_iff] at this; exact div_pos this h
  refine ⟨co b (y v) i / co b (x v) i, hr.ne', co_eq b ?_⟩
  ext j
  rw [co_smul]
  by_cases hj : co b (x v) j = 0
  · rw [hj, mul_zero]; by_contra n; exact (sign_ne (hs v j)).1 n hj
  have c : lg b y v i - lg b x v i = lg b y v j - lg b x v j := homog_const b S hh v i j hi hj
  have hr' : 0 < co b (y v) j / co b (x v) j := by
    rcases lt_or_gt_of_ne hj with h | h
    · have := hs v j; rw [sign_neg h, sign_eq_neg_one_iff] at this; exact div_pos_of_neg_of_neg this h
    · have := hs v j; rw [sign_pos h, sign_eq_one_iff] at this; exact div_pos this h
  have q : ∀ k, co b (x v) k ≠ 0 → lg b y v k - lg b x v k = Real.logb 2 (co b (y v) k / co b (x v) k) := by
    intro k hk
    rw [Real.logb_div (ne v k hk) hk, ← Real.logb_abs 2 (co b (y v) k), ← Real.logb_abs 2 (co b (x v) k)]; rfl
  rw [q i hi, q j hj] at c
  have := Real.logb_injOn_pos (b := 2) (by norm_num) hr hr' c
  rw [this]; field_simp

end ExceptionalProducts
