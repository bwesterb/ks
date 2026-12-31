import EveryDirection.Cyl

/-!
# Even polynomial densities: exact means over the sphere, a cap and a gap

A polynomial density is a list `k` of rational coefficients: `K(t) = ∑ kₙ t²ⁿ = pq k (t²)`, and `dens k p q = K(p·q)`
for the directions `q`.  Its integral over the cap of 45 degrees of `x` is a polynomial in `(p·x)²` with coefficients in
`ℚ + ℚ/√2`, computed by `capK` (`cap_dens`).
-/

open MeasureTheory Set TriangleRules
open Polygon StarBases PatternRule
open scoped InnerProductSpace ENNReal

namespace EveryDirection

/-! ### Lists of rational coefficients -/

/-- `∑ cᵢ yⁱ`. -/
noncomputable def pq : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, y => c + y * pq cs y

def addq : List ℚ → List ℚ → List ℚ
  | [], d => d
  | c, [] => c
  | c :: cs, d :: ds => (c + d) :: addq cs ds

def smq (r : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => (r * c) :: smq r cs

/-- times `yᵐ` -/
def shq : ℕ → List ℚ → List ℚ
  | 0, l => l
  | m + 1, l => 0 :: shq m l

/-- `(1 - y)ᵏ` -/
def omq : ℕ → List ℚ
  | 0 => [1]
  | k + 1 => addq (omq k) (0 :: smq (-1) (omq k))

/-- `f 0 + … + f (n-1)` -/
def sumq (f : ℕ → List ℚ) : ℕ → List ℚ
  | 0 => []
  | n + 1 => addq (sumq f n) (f n)

lemma addq_pq (c d : List ℚ) (y : ℝ) : pq (addq c d) y = pq c y + pq d y := by
  induction c generalizing d with
  | nil => simp [addq, pq]
  | cons c cs ih =>
    cases d with
    | nil => simp [addq, pq]
    | cons d ds => simp only [addq, pq, ih]; push_cast; ring

lemma smq_pq (r : ℚ) (c : List ℚ) (y : ℝ) : pq (smq r c) y = r * pq c y := by
  induction c with
  | nil => simp [smq, pq]
  | cons c cs ih => simp only [smq, pq, ih]; push_cast; ring

lemma shq_pq (m : ℕ) (c : List ℚ) (y : ℝ) : pq (shq m c) y = y ^ m * pq c y := by
  induction m with
  | zero => simp [shq]
  | succ m ih => simp only [shq, pq, ih]; push_cast; ring

lemma omq_pq (k : ℕ) (y : ℝ) : pq (omq k) y = (1 - y) ^ k := by
  induction k with
  | zero => simp [omq, pq]
  | succ k ih => simp only [omq, addq_pq, pq, smq_pq, ih]; push_cast; ring

lemma sumq_pq (f : ℕ → List ℚ) (n : ℕ) (y : ℝ) : pq (sumq f n) y = ∑ k ∈ Finset.range n, pq (f k) y := by
  induction n with
  | zero => simp [sumq, pq]
  | succ n ih => rw [sumq, addq_pq, ih, Finset.sum_range_succ]

lemma pq_cont (c : List ℚ) : Continuous (pq c) := by
  induction c with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)

/-- `∑ kₙ J (m + n)` -/
noncomputable def lin (J : ℕ → ℝ) : List ℚ → ℕ → ℝ
  | [], _ => 0
  | c :: cs, m => c * J m + lin J cs (m + 1)

lemma pq_lin (c : List ℚ) (y : ℝ) (m : ℕ) : y ^ m * pq c y = lin (fun n => y ^ n) c m := by
  induction c generalizing m with
  | nil => simp [pq, lin]
  | cons c cs ih => simp only [pq, lin, ← ih]; ring

/-- The mean of `K` over the sphere. -/
def tot : List ℚ → ℕ → ℚ
  | [], _ => 0
  | c :: cs, m => c / (2 * m + 1) + tot cs (m + 1)

/-! ### The two parts of the integrals over the height -/

def IA : ℕ → ℕ → ℚ
  | m, 0 => 1 / (2 * m + 1)
  | m, k + 1 => IA m k - IA (m + 1) k

def IB : ℕ → ℕ → ℚ
  | m, 0 => 1 / (2 ^ m * (2 * m + 1))
  | m, k + 1 => IB m k - IB (m + 1) k

lemma II_zero (τ : ℝ) (m : ℕ) : II τ m 0 = (1 - τ ^ (2 * m + 1)) / (2 * m + 1) := by
  unfold II
  simp only [pow_zero, mul_one, ← pow_mul]
  rw [integral_pow]; push_cast; simp

lemma II_succ (τ : ℝ) (m k : ℕ) : II τ m (k + 1) = II τ m k - II τ (m + 1) k := by
  unfold II
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun z _ => ?_
  ring

lemma II_c45 (m k : ℕ) : II c45 m k = IA m k - c45 * IB m k := by
  induction k generalizing m with
  | zero =>
    rw [II_zero, pow_succ, pow_mul, c45_sq, IA, IB]; push_cast
    have : (2 * (m:ℝ) + 1) ≠ 0 := by positivity
    field_simp
    rw [one_div, inv_pow]; field_simp
  | succ k ih => rw [II_succ, ih, ih, IA, IB]; push_cast; ring

/-- The integral of `(p·q)²ⁿ` over a cap as a polynomial in `(p·x)²` (rational part or part with `1/√2`). -/
def capL (X : ℕ → ℕ → ℚ) (n : ℕ) : List ℚ :=
  sumq (fun k => smq ((2 * n).choose (2 * k) * wq (2 * k) * X (n - k) k) (shq (n - k) (omq k))) (n + 1)

def capK (X : ℕ → ℕ → ℚ) : List ℚ → ℕ → List ℚ
  | [], _ => []
  | c :: cs, m => addq (smq c (capL X m)) (capK X cs (m + 1))

lemma capL_pq (X : ℕ → ℕ → ℚ) (n : ℕ) (y : ℝ) : pq (capL X n) y =
    ∑ k ∈ Finset.range (n + 1), ((2 * n).choose (2 * k) * wq (2 * k) : ℚ) * (y ^ (n - k) * (1 - y) ^ k * X (n - k) k) := by
  rw [capL, sumq_pq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smq_pq, shq_pq, omq_pq]; push_cast; ring

/-- The integral of `K(p·q)` over a cap at `(p·x)² = s`. -/
noncomputable def sel (k : List ℚ) (s : ℝ) : ℝ := pq (capK IA k 0) s - c45 * pq (capK IB k 0) s

/-- `K(p·q)` for a unit vector `p` and a direction `q`. -/
noncomputable def dens (k : List ℚ) (p q : E) : ℝ := pq k (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2)

lemma sq_mem {p : E} (hp : ‖p‖ = 1) (q : E) : ⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2 ∈ Icc (0:ℝ) 1 := by
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  have := abs_real_inner_le_norm p q
  rw [hp, one_mul] at this
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2

lemma dens_int (k : List ℚ) {p : E} (hp : ‖p‖ = 1) : Integrable (dens k p) dir := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn (pq_cont k).continuousOn
  exact Integrable.of_bound (((pq_cont k).measurable.comp (by fun_prop)).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun q => hC _ (sq_mem hp q))

lemma pow_int (n : ℕ) {p : E} (hp : ‖p‖ = 1) : Integrable (fun q : E => (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ^ n) dir := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (Filter.Eventually.of_forall fun q => ?_)
  have := sq_mem hp q
  rw [Real.norm_of_nonneg (pow_nonneg this.1 _)]; exact pow_le_one₀ this.1 this.2

lemma dens_lin (k : List ℚ) {p : E} (hp : ‖p‖ = 1) (S : Set E) (m : ℕ) :
    ∫ q in S, (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ^ m * dens k p q ∂dir =
      lin (fun n => ∫ q in S, (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ^ n ∂dir) k m ∧
    Integrable (fun q => (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ^ m * dens k p q) dir := by
  induction k generalizing m with
  | nil => simp [dens, pq, lin]
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := ih (m + 1)
    have e : ∀ q, (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ^ m * dens (c :: cs) p q =
        c * (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ^ m + (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ^ (m + 1) * dens cs p q := fun q => by
      unfold dens; rw [pq]; ring
    simp only [e]
    have i1 := (pow_int m hp).const_mul (c:ℝ)
    refine ⟨?_, i1.add h2⟩
    rw [integral_add i1.integrableOn h2.integrableOn, h1, integral_const_mul, lin]

lemma capK_lin (X : ℕ → ℕ → ℚ) (k : List ℚ) (y : ℝ) (m : ℕ) : pq (capK X k m) y = lin (fun n => pq (capL X n) y) k m := by
  induction k generalizing m with
  | nil => simp [capK, pq, lin]
  | cons c cs ih => rw [capK, addq_pq, smq_pq, ih, lin]

lemma lin_sub (J J' : ℕ → ℝ) (r : ℝ) (k : List ℚ) (m : ℕ) :
    lin (fun n => J n - r * J' n) k m = lin J k m - r * lin J' k m := by
  induction k generalizing m with
  | nil => simp [lin]
  | cons c cs ih => simp only [lin, ih]; ring

lemma lin_congr {J J' : ℕ → ℝ} (h : ∀ n, J n = J' n) (k : List ℚ) (m : ℕ) : lin J k m = lin J' k m := by
  rw [show J = J' from funext h]

lemma cap_eq_capT {x : E} (hx : ‖x‖ = 1) : StarBases.cap x = capT c45 x := by
  rw [cap_unit hx]; unfold capT; rw [c45_sq]

lemma c45_mem : 0 ≤ c45 ∧ c45 ≤ 1 := ⟨by linarith [c45_gt], by linarith [c45_lt]⟩

/-- **The integral of `K(p·q)` over a cap of 45 degrees.** -/
theorem cap_dens (k : List ℚ) {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    ∫ q in StarBases.cap x, dens k p q ∂dir = sel k (⟪p, x⟫_ℝ ^ 2) := by
  have h := (dens_lin k hp (StarBases.cap x) 0).1
  simp only [pow_zero, one_mul] at h
  rw [h, sel, capK_lin, capK_lin, ← lin_sub]
  refine lin_congr (fun n => ?_) k 0
  rw [cap_eq_capT hx, cap_pow hx hp n c45_mem.1 c45_mem.2, capL_pq, capL_pq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [II_c45]; ring

lemma capT_zero (p : E) (hp : ‖p‖ = 1) : (capT 0 p : Set E) =ᵐ[dir] univ := by
  have p0 : p ≠ 0 := by rintro rfl; simp at hp
  have null : dir {q : E | ⟪q, p⟫_ℝ = 0} = 0 := by
    refine TakeOver.dir_ac ?_
    have : {q : E | ⟪q, p⟫_ℝ = 0} = ((ℝ ∙ p)ᗮ : Submodule ℝ E) := by
      ext q; simp [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [this]
    refine Measure.addHaar_submodule _ _ fun ht => p0 ?_
    have : p ∈ (ℝ ∙ p)ᗮ := ht ▸ Submodule.mem_top
    simpa using Submodule.mem_orthogonal_singleton_iff_inner_left.1 this
  have : ∀ᵐ q ∂dir, ⟪q, p⟫_ℝ ≠ 0 := by rw [ae_iff]; simpa using null
  filter_upwards [this] with q hq
  apply propext
  show (0:ℝ) ^ 2 * ‖q‖ ^ 2 < ⟪q, p⟫_ℝ ^ 2 ↔ True
  simp only [iff_true]; rw [zero_pow two_ne_zero, zero_mul]; positivity

/-- **Heights above `τ`.** -/
lemma top_pow {p : E} (hp : ‖p‖ = 1) (n : ℕ) {τ : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1) :
    ∫ q in capT τ p, (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2) ^ n ∂dir = (1 - τ ^ (2 * n + 1)) / (2 * n + 1) := by
  rw [cap_pow hp hp n t0 t1, real_inner_self_eq_norm_sq, hp, Finset.sum_eq_single 0]
  · simp [wq, II_zero]
  · intro k _ hk; simp [hk]
  · simp

lemma tot_lin (k : List ℚ) (m : ℕ) : lin (fun n => 1 / (2 * (n:ℝ) + 1)) k m = tot k m := by
  induction k generalizing m with
  | nil => simp [lin, tot]
  | cons c cs ih => rw [lin, ih, tot]; push_cast; ring

/-- **The mean over the sphere.** -/
theorem mean_dens (k : List ℚ) {p : E} (hp : ‖p‖ = 1) : ∫ q, dens k p q ∂dir = tot k 0 := by
  have h := (dens_lin k hp (capT 0 p) 0).1
  simp only [pow_zero, one_mul] at h
  rw [setIntegral_congr_set (capT_zero p hp), setIntegral_univ] at h
  rw [h, ← tot_lin]
  refine lin_congr (fun n => ?_) k 0
  rw [top_pow hp n le_rfl zero_le_one]; simp

end EveryDirection
