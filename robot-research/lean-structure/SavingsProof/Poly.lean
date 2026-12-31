import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Polynomials with whole coefficients, and two tests for their sign that the kernel can run

`pe l T = l₀ + l₁ T + l₂ T² + …`.  `tayOK`: `l` is nonnegative on `[a/m, (a+1)/m]`, by the Taylor coefficients at `a/m`.  `low`: a lower bound on `[a/m, b/m]`, by
Horner's rule.
-/

namespace SavingsProof

/-- The value of the polynomial with the coefficients `l`. -/
def pe : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: l, T => c + T * pe l T

@[simp] lemma pe_nil (T : ℝ) : pe [] T = 0 := rfl
@[simp] lemma pe_cons (c : ℤ) (l : List ℤ) (T : ℝ) : pe (c :: l) T = c + T * pe l T := rfl

def padd : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: padd l m

lemma pe_add : ∀ (l m : List ℤ) (T : ℝ), pe (padd l m) T = pe l T + pe m T
  | [], m, T => by simp [padd]
  | a :: l, [], T => by simp [padd]
  | a :: l, b :: m, T => by simp only [padd, pe_cons, pe_add l m T]; push_cast; ring

def psm (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: l => k * a :: psm k l

lemma pe_sm (k : ℤ) : ∀ (l : List ℤ) (T : ℝ), pe (psm k l) T = k * pe l T
  | [], T => by simp [psm]
  | a :: l, T => by simp only [psm, pe_cons, pe_sm k l T]; push_cast; ring

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => padd (psm a m) (0 :: pmul l m)

lemma pe_mul : ∀ (l m : List ℤ) (T : ℝ), pe (pmul l m) T = pe l T * pe m T
  | [], m, T => by simp [pmul]
  | a :: l, m, T => by simp only [pmul, pe_add, pe_sm, pe_cons, pe_mul l m T]; push_cast; ring

/-- The derivative, from the coefficient of `T^k` on. -/
def dfrom : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, a :: l => (k : ℤ) * a :: dfrom (k + 1) l

def der : List ℤ → List ℤ
  | [] => []
  | _ :: l => dfrom 1 l

lemma hasDerivAt_pow_pe (T : ℝ) : ∀ (l : List ℤ) (k : ℕ), HasDerivAt (fun T => T ^ (k + 1) * pe l T) (T ^ k * pe (dfrom (k + 1) l) T) T
  | [], k => by simpa [dfrom] using hasDerivAt_const T (0:ℝ)
  | a :: l, k => by
    have h := ((hasDerivAt_pow (k + 1) T).mul_const (a : ℝ)).add (hasDerivAt_pow_pe T l (k + 1))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · simp only [dfrom, pe_cons, Nat.add_sub_cancel]; push_cast; ring
    · simp only [pe_cons, Pi.add_apply]; ring

lemma hasDerivAt_pe (l : List ℤ) (T : ℝ) : HasDerivAt (pe l) (pe (der l) T) T := by
  cases l with
  | nil => exact hasDerivAt_const T (0:ℝ)
  | cons a l =>
    have h := (hasDerivAt_pow_pe T l 0).const_add (a : ℝ)
    simp only [zero_add, pow_one, pow_zero, one_mul] at h
    exact h

/-! ### The sign by Taylor coefficients -/

/-- `m^(degree) p(X/m)`. -/
def hom (m : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: l => c * (m : ℤ) ^ l.length :: hom m l

lemma pe_hom (m : ℕ) (T : ℝ) : ∀ l : List ℤ, (m : ℝ) * pe (hom m l) (m * T) = (m : ℝ) ^ l.length * pe l T
  | [] => by simp [hom]
  | c :: l => by
    have h := pe_hom m T l
    simp only [hom, pe_cons, List.length_cons]; push_cast
    linear_combination (m * T) * h

/-- `p(a + X)`. -/
def shi (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => let q := shi a l; padd (c :: q) (psm a q)

lemma pe_shi (a : ℤ) (X : ℝ) : ∀ l : List ℤ, pe (shi a l) X = pe l (a + X)
  | [] => rfl
  | c :: l => by simp only [shi, pe_add, pe_sm, pe_cons, pe_shi a X l]; ring

def neg : List ℤ → ℤ
  | [] => 0
  | c :: l => min c 0 + neg l

lemma neg_le : ∀ (l : List ℤ), neg l ≤ 0
  | [] => le_rfl
  | c :: l => by have := neg_le l; have := min_le_right c 0; simp only [neg]; omega

lemma neg_pe {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1) : ∀ l : List ℤ, (neg l : ℝ) ≤ pe l X
  | [] => by simp [neg]
  | c :: l => by
    have h := neg_pe h0 h1 l
    have n : (neg l : ℝ) ≤ 0 := by exact_mod_cast neg_le l
    have a : ((min c 0 : ℤ) : ℝ) ≤ c := by exact_mod_cast min_le_left c 0
    simp only [neg, pe_cons]; push_cast at a ⊢
    nlinarith

/-- `0 ≤ l` on `[a/m, (a+1)/m]`. -/
def tayOK (m : ℕ) (l : List ℤ) (a : ℕ) : Bool :=
  match shi a (hom m l) with
  | [] => true
  | c :: q => decide (0 ≤ c + neg q)

lemma tay_sound {m : ℕ} (hm : 0 < m) {l : List ℤ} {a : ℕ} (h : tayOK m l a = true) {T : ℝ} (h0 : (a:ℝ) / m ≤ T) (h1 : T ≤ (a + 1) / m) : 0 ≤ pe l T := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ m0] at h0; rw [le_div_iff₀ m0] at h1
  have X0 : 0 ≤ m * T - a := by linarith
  have X1 : m * T - a ≤ 1 := by linarith
  have k : 0 ≤ pe (hom m l) (m * T) := by
    have e := pe_shi (a : ℤ) (m * T - a) (hom m l)
    rw [Int.cast_natCast, add_sub_cancel] at e
    rw [← e]
    unfold tayOK at h
    split at h
    · next h' => rw [h']; simp
    · next c q h' =>
      rw [h', pe_cons]
      have h := of_decide_eq_true h
      have h : (0:ℝ) ≤ c + neg q := by exact_mod_cast h
      have n := neg_pe X0 X1 q
      have n' : (neg q : ℝ) ≤ 0 := by exact_mod_cast neg_le q
      nlinarith
  have e := pe_hom m T l
  have : 0 ≤ (m : ℝ) ^ l.length * pe l T := by rw [← e]; positivity
  exact nonneg_of_mul_nonneg_right this (by positivity)

/-- Every `T` of `[0, n/m)` lies in a cell. -/
lemma cell {m n : ℕ} (hm : 0 < m) {T : ℝ} (h0 : 0 ≤ T) (h1 : T * m < n) : ∃ i < n, (i:ℝ) / m ≤ T ∧ T ≤ (i + 1) / m := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have p : 0 ≤ T * m := by positivity
  refine ⟨⌊T * m⌋₊, (Nat.floor_lt p).2 h1, ?_, ?_⟩
  · rw [div_le_iff₀ m0]; exact Nat.floor_le p
  · rw [le_div_iff₀ m0]; exact (Nat.lt_floor_add_one _).le

lemma tay_all {m n : ℕ} (hm : 0 < m) {l : List ℤ} (h : ((List.range n).all (tayOK m l)) = true) {T : ℝ} (h0 : 0 ≤ T) (h1 : T * m < n) : 0 ≤ pe l T := by
  obtain ⟨i, hi, a, b⟩ := cell hm h0 h1
  exact tay_sound hm (List.all_eq_true.1 h i (List.mem_range.2 hi)) a b

/-! ### A lower bound by Horner's rule -/

def low (m a b : ℕ) : List ℤ → ℤ
  | [] => 0
  | c :: l => let r := low m a b l; c + if 0 ≤ r then a * r / m else b * r / m

lemma low_le {m a b : ℕ} (hm : 0 < m) {T : ℝ} (t0 : 0 ≤ T) (h0 : (a:ℝ) / m ≤ T) (h1 : T ≤ b / m) : ∀ l : List ℤ, (low m a b l : ℝ) ≤ pe l T
  | [] => by simp [low]
  | c :: l => by
    have m0 : (0:ℝ) < m := by exact_mod_cast hm
    have h := low_le hm t0 h0 h1 l
    simp only [low, pe_cons]
    have fl : ∀ x : ℤ, ((x / (m:ℤ) : ℤ) : ℝ) ≤ x / m := fun x => by
      rw [le_div_iff₀ m0]; exact_mod_cast Int.ediv_mul_le x (by omega)
    push_cast
    gcongr
    split_ifs with hr
    · have r0 : (0:ℝ) ≤ low m a b l := by exact_mod_cast hr
      refine (fl _).trans ?_
      push_cast
      rw [mul_div_right_comm]
      exact mul_le_mul h0 h r0 t0
    · have r0 : (low m a b l : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hr).le
      refine (fl _).trans ?_
      push_cast
      rw [mul_div_right_comm]
      nlinarith

/-- **From the derivative to the function.** -/
lemma mono_bound {M : ℝ} {F F' : ℝ → ℝ} {l : List ℤ} {c : ℝ} (d : ∀ T ∈ Set.Icc 0 M, HasDerivAt F (F' T) T) (h0 : c * F 0 ≤ pe l 0)
    (h : ∀ T ∈ Set.Icc 0 M, c * F' T ≤ pe (der l) T) {T : ℝ} (hT : T ∈ Set.Icc 0 M) : c * F T ≤ pe l T := by
  have dd : ∀ T ∈ Set.Icc 0 M, HasDerivAt (fun T => pe l T - c * F T) (pe (der l) T - c * F' T) T := fun T hT => (hasDerivAt_pe l T).sub ((d T hT).const_mul c)
  have mo : MonotoneOn (fun T => pe l T - c * F T) (Set.Icc 0 M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 M) (fun T hT => (dd T hT).continuousAt.continuousWithinAt)
      (fun T hT => (dd T (interior_subset hT)).differentiableAt.differentiableWithinAt) fun T hT => ?_
    rw [(dd T (interior_subset hT)).deriv]; linarith [h T (interior_subset hT)]
  have := mo ⟨le_rfl, hT.1.trans hT.2⟩ hT hT.1
  simp only at this; linarith

end SavingsProof
