import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic

/-!
# Paths of lines on the sphere (any real inner product space)

`om u v` is the angle between the lines of two unit vectors, between 0 and 90 degrees.
`Seq m s`: a closed sequence of `m` unit vectors, consecutive ones orthogonal, written with period `m` on `ℕ`.
-/

open scoped InnerProductSpace
open Finset

namespace OddRings
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The angle between the lines of `u` and `v` (unit vectors). -/
noncomputable def om (u v : F) : ℝ := Real.arccos |⟪u, v⟫_ℝ|

lemma om_nonneg (u v : F) : 0 ≤ om u v := Real.arccos_nonneg _
lemma om_le (u v : F) : om u v ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 (abs_nonneg _)
lemma om_comm (u v : F) : om u v = om v u := by rw [om, om, real_inner_comm]
lemma om_orth {u v : F} (h : ⟪u, v⟫_ℝ = 0) : om u v = Real.pi / 2 := by simp [om, h]

lemma angle_unit {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : InnerProductGeometry.angle u v = Real.arccos ⟪u, v⟫_ℝ := by
  simp [InnerProductGeometry.angle, hu, hv]

lemma sign_abs (a : ℝ) : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ t * a = |a| := by
  rcases le_total 0 a with h | h
  · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h]; ring⟩

lemma norm_sign {t : ℝ} (ht : t = 1 ∨ t = -1) {v : F} (hv : ‖v‖ = 1) : ‖t • v‖ = 1 := by
  rcases ht with rfl | rfl <;> simp [hv]

/-- Representatives of the second and third line with both scalar products nonnegative. -/
lemma lift3 {u v w : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ a * ⟪u, v⟫_ℝ = |⟪u, v⟫_ℝ| ∧ a * b * ⟪v, w⟫_ℝ = |⟪v, w⟫_ℝ| ∧
      Real.arccos (b * ⟪u, w⟫_ℝ) ≤ om u v + om v w := by
  obtain ⟨a, ha, ea⟩ := sign_abs ⟪u, v⟫_ℝ
  obtain ⟨c, hc, ec⟩ := sign_abs ⟪v, w⟫_ℝ
  have aa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hb : a * c = 1 ∨ a * c = -1 := by rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num
  have e : a * (a * c) * ⟪v, w⟫_ℝ = |⟪v, w⟫_ℝ| := by rw [← mul_assoc a a c, aa, one_mul, ec]
  refine ⟨a, a * c, ha, hb, ea, e, ?_⟩
  have h := InnerProductGeometry.angle_le_angle_add_angle u (a • v) ((a * c) • w)
  rw [angle_unit hu (norm_sign hb hw), angle_unit hu (norm_sign ha hv), angle_unit (norm_sign ha hv) (norm_sign hb hw),
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, ea, ← mul_assoc, e] at h
  exact h

lemma om_triangle {u v w : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : om u w ≤ om u v + om v w := by
  obtain ⟨a, b, -, hb, -, -, h⟩ := lift3 hu hv hw
  refine le_trans (Real.arccos_le_arccos ?_) h
  rcases hb with rfl | rfl
  · rw [one_mul]; exact le_abs_self _
  · rw [neg_one_mul]; exact neg_le_abs _

/-- Two steps shorter than a quarter-turn together: the signs of the scalar products multiply. -/
lemma sign_triangle {u v w : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : om u v + om v w < Real.pi / 2) :
    0 < ⟪u, v⟫_ℝ * ⟪v, w⟫_ℝ * ⟪u, w⟫_ℝ := by
  obtain ⟨a, b, ha, hb, e1, e2, k⟩ := lift3 hu hv hw
  have p : 0 < b * ⟪u, w⟫_ℝ := Real.arccos_lt_pi_div_two.1 (k.trans_lt h)
  have p1 : 0 < |⟪u, v⟫_ℝ| := Real.arccos_lt_pi_div_two.1 (lt_of_le_of_lt (le_add_of_nonneg_right (om_nonneg v w)) h)
  have p2 : 0 < |⟪v, w⟫_ℝ| := Real.arccos_lt_pi_div_two.1 (lt_of_le_of_lt (le_add_of_nonneg_left (om_nonneg u v)) h)
  rw [← e1] at p1; rw [← e2] at p2
  have := mul_pos (mul_pos p1 p2) p
  have s : (a * ⟪u, v⟫_ℝ) * (a * b * ⟪v, w⟫_ℝ) * (b * ⟪u, w⟫_ℝ) = (a * a) * (b * b) * (⟪u, v⟫_ℝ * ⟪v, w⟫_ℝ * ⟪u, w⟫_ℝ) := by ring
  rw [s] at this
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simpa using this

lemma om_same {u v w : F} {t : ℝ} (ht : t = 1 ∨ t = -1) (h : v = t • w) : om u v = om u w := by
  rcases ht with rfl | rfl <;> simp [om, h]

/-- Angle zero: the same line. -/
lemma eq_of_om_zero {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : om u v = 0) : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ v = t • u := by
  have h1 : 1 ≤ |⟪u, v⟫_ℝ| := Real.arccos_eq_zero.1 h
  obtain ⟨t, ht, e⟩ := sign_abs ⟪u, v⟫_ℝ
  have h2 : |⟪u, v⟫_ℝ| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
  have h3 : ⟪u, t • v⟫_ℝ = 1 := by rw [real_inner_smul_right, e]; linarith
  have := (inner_eq_one_iff_of_norm_eq_one hu (norm_sign ht hv)).1 h3
  refine ⟨t, ht, ?_⟩
  rw [this, smul_smul]; rcases ht with rfl | rfl <;> simp

/-! ### Closed sequences -/

/-- A closed sequence of `m` unit vectors, consecutive ones orthogonal. -/
structure Seq (m : ℕ) (s : ℕ → F) : Prop where
  per : ∀ i, s (i + m) = s i
  unit : ∀ i, ‖s i‖ = 1
  orth : ∀ i, ⟪s i, s (i + 1)⟫_ℝ = 0

/-- The signed diagonal at the pivot `i + 1`. -/
noncomputable def D (s : ℕ → F) (i : ℕ) : ℝ := ⟪s i, s (i + 2)⟫_ℝ

/-- The turn at the pivot `i + 1`. -/
noncomputable def W (s : ℕ → F) (i : ℕ) : ℝ := om (s i) (s (i + 2))

variable {m n : ℕ} {s : ℕ → F}

lemma Seq.shift (h : Seq m s) (k : ℕ) : Seq m fun i => s (i + k) :=
  ⟨fun i => by rw [show i + m + k = i + k + m by ring, h.per], fun i => h.unit _, fun i => by
    have := h.orth (i + k); rwa [show i + k + 1 = i + 1 + k by ring] at this⟩

lemma D_shift (k i : ℕ) : D (fun i => s (i + k)) i = D s (i + k) := by simp only [D]; congr 2; ring
lemma W_shift (k i : ℕ) : W (fun i => s (i + k)) i = W s (i + k) := by simp only [W]; congr 2; ring
lemma Seq.D_per (h : Seq m s) (i : ℕ) : D s (i + m) = D s i := by
  simp only [D]; rw [h.per, show i + m + 2 = i + 2 + m by ring, h.per]
lemma Seq.W_per (h : Seq m s) (i : ℕ) : W s (i + m) = W s i := by
  simp only [W]; rw [h.per, show i + m + 2 = i + 2 + m by ring, h.per]
lemma Seq.D_abs (h : Seq m s) (i : ℕ) : |D s i| ≤ 1 := by
  simpa [D, h.unit] using abs_real_inner_le_norm (s i) (s (i + 2))
lemma W_eq (i : ℕ) : W s i = Real.arccos |D s i| := rfl
lemma cos_W (h : Seq m s) (i : ℕ) : Real.cos (W s i) = |D s i| :=
  Real.cos_arccos (by have : 0 ≤ |⟪s i, s (i + 2)⟫_ℝ| := abs_nonneg _; linarith) (h.D_abs i)

lemma sum_shift {M : Type*} [AddCommMonoid M] {f : ℕ → M} (hf : ∀ i, f (i + m) = f i) (k : ℕ) :
    ∑ i ∈ range m, f (i + k) = ∑ i ∈ range m, f i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    have a := sum_range_succ (fun i => f (i + k)) m
    have b := sum_range_succ' (fun i => f (i + k)) m
    rw [a] at b
    simp only [zero_add] at b
    rw [show m + k = k + m by ring, hf] at b
    cases m with
    | zero => simp
    | succ q =>
      rw [sum_range_succ, sum_range_succ']
      congr 1
      · exact sum_congr rfl fun i _ => by congr 1; ring
      · rw [show q + (k + 1) = k + (q + 1) by ring, hf, zero_add]

lemma prod_shift {f : ℕ → ℝ} (hf : ∀ i, f (i + m) = f i) (k : ℕ) : ∏ i ∈ range m, f (i + k) = ∏ i ∈ range m, f i :=
  sum_shift (M := Additive ℝ) (f := f) hf k

lemma sum_even_odd (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2 * n + 1), f i = ∑ j ∈ range (n + 1), f (2 * j) + ∑ j ∈ range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ _ (n + 1), sum_range_succ (fun j => f (2 * j + 1)) n,
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; ring

/-- Every other ray: a path of lines. -/
lemma Seq.path (h : Seq m s) (a k : ℕ) : k ≠ 0 → om (s a) (s (a + 2 * k)) ≤ ∑ j ∈ range k, W s (a + 2 * j) := by
  induction k with
  | zero => exact fun h => absurd rfl h
  | succ k ih =>
    intro _
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [W]
    · exact (om_triangle (h.unit _) (h.unit (a + 2 * k)) (h.unit _)).trans (add_le_add (ih hk.ne') le_rfl)

lemma Seq.pos (h : Seq m s) (hm : Odd m) : ∃ n, m = 2 * n + 1 ∧ 1 ≤ n := by
  obtain ⟨n, rfl⟩ := hm
  refine ⟨n, rfl, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | k
  · have a := h.orth 0
    have p : s (0 + 1) = s 0 := h.per 0
    rw [p, real_inner_self_eq_norm_sq, h.unit] at a; norm_num at a
  · exact k

lemma three_orth_zero (h : Seq m s) (hm : Odd m) (h0 : D s 0 = 0) : 3 * Real.pi / 2 ≤ ∑ i ∈ range m, W s i := by
  obtain ⟨n, rfl, hn⟩ := h.pos hm
  rw [sum_even_odd, sum_range_succ']
  have a := h.path 2 n (by omega)
  have b := h.path 1 n (by omega)
  rw [show 2 + 2 * n = 1 + (2 * n + 1) by ring, h.per, om_comm, om_orth (h.orth 1)] at a
  rw [show 1 + 2 * n = 0 + (2 * n + 1) by ring, h.per, om_comm, om_orth (h.orth 0)] at b
  have c : W s (2 * 0) = Real.pi / 2 := om_orth h0
  have e1 : ∑ j ∈ range n, W s (2 * (j + 1)) = ∑ j ∈ range n, W s (2 + 2 * j) := sum_congr rfl fun j _ => by congr 1; ring
  have e2 : ∑ j ∈ range n, W s (2 * j + 1) = ∑ j ∈ range n, W s (1 + 2 * j) := sum_congr rfl fun j _ => by congr 1; ring
  rw [c, e1, e2]; linarith

/-- **A right diagonal costs 270 degrees**: three rays of the ring are then orthogonal two by two. -/
theorem three_orth (h : Seq m s) (hm : Odd m) {i : ℕ} (h0 : D s i = 0) : 3 * Real.pi / 2 ≤ ∑ i ∈ range m, W s i := by
  have := three_orth_zero (h.shift i) hm (by rw [D_shift, zero_add]; exact h0)
  simp only [W_shift] at this
  rwa [sum_shift h.W_per i] at this

/-! ### Signs that make all diagonals nonnegative -/

/-- Signs along the two paths of every other ray. -/
def signs (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | i + 2 => signs e i * e i

lemma signs_pm {e : ℕ → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) : ∀ i, signs e i = 1 ∨ signs e i = -1
  | 0 => .inl rfl
  | 1 => .inl rfl
  | i + 2 => by
    rw [signs]; rcases signs_pm he i with a | a <;> rcases he i with b | b <;> simp [a, b]

lemma signs_mul (e : ℕ → ℝ) (i : ℕ) : signs e i * signs e (i + 1) = ∏ j ∈ range i, e j := by
  induction i with
  | zero => simp [signs]
  | succ i ih => rw [prod_range_succ, ← ih, signs]; ring

lemma signs_per {e : ℕ → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) (per : ∀ i, e (i + m) = e i) (hp : ∏ j ∈ range m, e j = 1) :
    ∀ i, signs e (i + m) = signs e m * signs e i
  | 0 => by simp [signs]
  | 1 => by
    have h := signs_mul e m
    rw [hp] at h
    rw [add_comm 1 m]
    rcases signs_pm he m with a | a <;> rw [a] at h ⊢ <;> simp only [signs] <;> linarith
  | i + 2 => by
    rw [show i + 2 + m = i + m + 2 by ring, signs, signs, signs_per he per hp i, per]; ring

/-- **Lift**: if the product of the signed diagonals is positive, representatives can be chosen with all diagonals positive. -/
theorem exists_lift (h : Seq m s) (hm : Odd m) (hp : 0 < ∏ i ∈ range m, D s i) :
    ∃ t : ℕ → ℝ, (∀ i, t i = 1 ∨ t i = -1) ∧ (∀ i, t (i + m) = t i) ∧ Seq m (fun i => t i • s i) ∧
      ∀ i, D (fun i => t i • s i) i = |D s i| := by
  have hne : ∀ i, D s i ≠ 0 := by
    intro i hi
    have := prod_shift (m := m) h.D_per i
    rw [← this] at hp
    refine hp.ne' (prod_eq_zero (i := 0) (mem_range.2 hm.pos) ?_)
    rw [zero_add]; exact hi
  let e : ℕ → ℝ := fun i => D s i / |D s i|
  have he : ∀ i, e i = 1 ∨ e i = -1 := by
    intro i
    rcases lt_or_gt_of_ne (hne i) with k | k
    · right; simp only [e]; rw [abs_of_neg k, div_neg, div_self (hne i)]
    · left; simp only [e]; rw [abs_of_pos k, div_self (hne i)]
  have eD : ∀ i, e i * D s i = |D s i| := by
    intro i
    have := abs_pos.2 (hne i)
    simp only [e]; rw [div_mul_eq_mul_div, div_eq_iff this.ne', abs_mul_abs_self]
  have ep : ∏ j ∈ range m, e j = 1 := by
    simp only [e]; rw [prod_div_distrib, ← abs_prod, abs_of_pos hp, div_self hp.ne']
  have eper : ∀ i, e (i + m) = e i := fun i => by simp only [e, h.D_per]
  have E := signs_per he eper ep
  set c := signs e m with hc
  have c1 : c = 1 ∨ c = -1 := signs_pm he m
  have cc : c * c = 1 := by rcases c1 with k | k <;> rw [k] <;> norm_num
  have cm : c ^ m * c = 1 := by rcases c1 with k | k <;> rw [k] <;> simp [hm.neg_one_pow]
  let t : ℕ → ℝ := fun i => c ^ i * signs e i
  have ht : ∀ i, t i = 1 ∨ t i = -1 := by
    intro i
    have : c ^ i = 1 ∨ c ^ i = -1 := by
      rcases c1 with k | k <;> rw [k]
      · simp
      · exact neg_one_pow_eq_or ℝ i
    rcases this with a | a <;> rcases signs_pm he i with b | b <;> simp [t, a, b]
  have tper : ∀ i, t (i + m) = t i := fun i => by
    simp only [t]; rw [E, pow_add]; linear_combination (c ^ i * signs e i) * cm
  refine ⟨t, ht, tper, ⟨fun i => by rw [tper, h.per], fun i => norm_sign (ht i) (h.unit i), fun i => ?_⟩, fun i => ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, h.orth]; ring
  · have q : t i * t (i + 2) = e i := by
      have : signs e i * signs e i = 1 := by rcases signs_pm he i with b | b <;> rw [b] <;> norm_num
      have p2 : c ^ i * c ^ i = 1 := by rw [← mul_pow, cc, one_pow]
      simp only [t]; rw [signs, pow_add, pow_two]
      linear_combination e i * (c ^ i * c ^ i) * (c * c) * this + e i * (c * c) * p2 + e i * cc
    have : D (fun i => t i • s i) i = t i * t (i + 2) * D s i := by
      simp only [D]; rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [this, q, eD]

/-! ### The path of differences -/

/-- The unit vectors `± (sᵢ - sᵢ₊₁)/√2`. -/
noncomputable def diff (s : ℕ → F) (i : ℕ) : F := ((-1) ^ i * (√2)⁻¹) • (s i - s (i + 1))

lemma sqrt_two_inv : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma diff_norm (h : Seq m s) (i : ℕ) : ‖diff s i‖ = 1 := by
  have : ‖diff s i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, diff, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      h.orth, real_inner_comm (s i) (s (i + 1)), h.orth, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h.unit, h.unit]
    have p : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    linear_combination 2 * (√2)⁻¹ * (√2)⁻¹ * p + 2 * sqrt_two_inv
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

lemma diff_inner (h : Seq m s) (i : ℕ) : ⟪diff s i, diff s (i + 1)⟫_ℝ = (1 + D s i) / 2 := by
  rw [diff, diff, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      h.orth, h.orth, real_inner_self_eq_norm_sq, h.unit]
  have p : ((-1 : ℝ) ^ i) * (-1) ^ (i + 1) = -1 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have : ⟪s i, s (i + 1 + 1)⟫_ℝ = D s i := rfl
  rw [this]
  linear_combination (√2)⁻¹ * (√2)⁻¹ * (-D s i - 1) * p + (1 + D s i) * sqrt_two_inv

lemma diff_end (h : Seq m s) (hm : Odd m) (i : ℕ) : diff s (i + m) = -diff s i := by
  rw [diff, diff, h.per, show i + m + 1 = i + 1 + m by ring, h.per, pow_add, hm.neg_one_pow, ← neg_smul]; congr 1; ring

/-- The angle along a path of unit vectors. -/
lemma angle_path {p : ℕ → F} (a k : ℕ) (hk : k ≠ 0) :
    InnerProductGeometry.angle (p a) (p (a + k)) ≤ ∑ j ∈ range k, InnerProductGeometry.angle (p (a + j)) (p (a + j + 1)) := by
  induction k with
  | zero => exact absurd rfl hk
  | succ k ih =>
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp
    · exact (InnerProductGeometry.angle_le_angle_add_angle _ (p (a + k)) _).trans (add_le_add (ih h.ne') le_rfl)

lemma diff_angle (h : Seq m s) (i : ℕ) : InnerProductGeometry.angle (diff s i) (diff s (i + 1)) = Real.arccos ((1 + D s i) / 2) := by
  rw [angle_unit (diff_norm h _) (diff_norm h _), diff_inner h]

/-- **The path of differences** for a ring with given signs: no condition on the diagonals. -/
theorem signed_bound (h : Seq m s) (hm : Odd m) : Real.pi ≤ ∑ i ∈ range m, Real.arccos ((1 + D s i) / 2) := by
  have a := angle_path (p := diff s) 0 m hm.pos.ne'
  have n0 : diff s 0 ≠ 0 := fun k => by have := diff_norm h 0; rw [k, norm_zero] at this; norm_num at this
  rw [diff_end h hm, InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self n0, sub_zero] at a
  simpa only [zero_add, diff_angle h] using a

/-- **Bound (1), positive product.** -/
theorem positive_bound (h : Seq m s) (hm : Odd m) (hp : 0 < ∏ i ∈ range m, D s i) :
    Real.pi ≤ ∑ i ∈ range m, Real.arccos ((1 + |D s i|) / 2) := by
  obtain ⟨t, -, -, ht, e⟩ := exists_lift h hm hp
  have := signed_bound ht hm
  simpa only [e] using this

end OddRings
