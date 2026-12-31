import AveragedFrames.Data
import AveragedFrames.Legendre

/-!
# Section 4: one quadratic form for each degree

`L n (a/b) · n! bⁿ` is a whole number given by a recurrence (`sq3`); `flo` is `10²⁰ P_n(a/b)` rounded down.  `F_ge`: for each even degree the inequality (8) of 085 for `(v, w, m)` with `w² ≤ v m`.
-/

namespace AveragedFrames

/-- `(P_n n! bⁿ, P_{n+1} (n+1)! bⁿ⁺¹, n! bⁿ)` at `a/b`. -/
def sq3 (a b : ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, a, 1)
  | n + 1 => let z := sq3 a b n
    (z.2.1, (2 * n + 3) * a * z.2.1 - (n + 1) ^ 2 * b ^ 2 * z.1, z.2.2 * ((n + 1) * b))

lemma sq3_ok (a : ℤ) {b : ℤ} (hb : 0 < b) (n : ℕ) : 0 < (sq3 a b n).2.2 ∧ ((sq3 a b n).1 : ℝ) = L n (a / b) * (sq3 a b n).2.2 ∧
    ((sq3 a b n).2.1 : ℝ) = L (n + 1) (a / b) * ((sq3 a b n).2.2 * ((n + 1) * b)) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  induction n with
  | zero => simp [sq3]; field_simp
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨by simp only [sq3]; positivity, by simp only [sq3]; rw [h2]; push_cast; ring, ?_⟩
    simp only [sq3]; push_cast
    rw [h1, h2]
    have r := L_rec n ((a : ℝ) / b)
    have e : L (n + 1 + 1) ((a : ℝ) / b) = ((2 * n + 3) * ((a : ℝ) / b * L (n + 1) (a / b)) - (n + 1) * L n (a / b)) / (n + 2) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [e]; field_simp; ring

/-- `10²⁰ P_n(a/b)`, rounded down. -/
def flo (z : ℤ × ℤ × ℤ) : ℤ := z.1 * 10 ^ 20 / z.2.2

lemma flo_ok (a : ℤ) {b : ℤ} (hb : 0 < b) (n : ℕ) : (flo (sq3 a b n) : ℝ) ≤ L n (a / b) * 10 ^ 20 ∧ L n (a / b) * 10 ^ 20 ≤ flo (sq3 a b n) + 1 := by
  obtain ⟨h0, h1, -⟩ := sq3_ok a hb n
  have h0' : (0 : ℝ) < (sq3 a b n).2.2 := by exact_mod_cast h0
  unfold flo
  set z := sq3 a b n
  have e : L n ((a : ℝ) / b) * 10 ^ 20 = ((z.1 * 10 ^ 20 : ℤ) : ℝ) / (z.2.2 : ℝ) := by rw [eq_div_iff h0'.ne']; push_cast; rw [h1]; ring
  have d := Int.ediv_mul_le (z.1 * 10 ^ 20) h0.ne'
  have d' := Int.lt_ediv_add_one_mul_self (z.1 * 10 ^ 20) h0
  rw [e]
  constructor
  · rw [le_div_iff₀ h0']; exact_mod_cast d
  · rw [div_le_iff₀ h0']; exact_mod_cast d'.le

/-- `√D_n(a/b) ≤ B/10⁶`, for `n = (state)`. -/
def dok (a b : ℤ) (n : ℕ) (B : ℤ) : Bool :=
  let z := sq3 a b n
  let k := (n + 1) * b
  decide (a ^ 2 < b ^ 2) && decide (0 ≤ B) &&
  decide (((z.1 * k) ^ 2 * (b ^ 2 - a ^ 2) + (z.2.1 * b - a * (z.1 * k)) ^ 2) * 10 ^ 12 ≤ B ^ 2 * ((z.2.2 * k) ^ 2 * (b ^ 2 - a ^ 2)))

lemma dok_ok {a b : ℤ} (hb : 0 < b) {n : ℕ} {B : ℤ} (h : dok a b n B = true) {l : ℕ} (hl : n ≤ l) : |L l ((a : ℝ) / b)| ≤ B / 10 ^ 6 := by
  simp only [dok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨p, e1, e2⟩ := sq3_ok a hb n
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have p' : (0 : ℝ) < (sq3 a b n).2.2 := by exact_mod_cast p
  have h1' : (a : ℝ) ^ 2 < b ^ 2 := by exact_mod_cast h1
  have h3 := (Int.cast_le (R := ℝ)).2 h3
  push_cast at h3
  rw [e1, e2] at h3
  have x1 : ((a : ℝ) / b) ^ 2 < 1 := by rw [div_pow, div_lt_one (by positivity)]; exact h1'
  refine abs_L_le hl x1 (div_nonneg (by exact_mod_cast h2) (by norm_num)) ?_
  unfold Dn
  set z : ℝ := ((sq3 a b n).2.2 : ℝ)
  set u := L n ((a : ℝ) / b)
  set v := L (n + 1) ((a : ℝ) / b)
  have q : (0 : ℝ) < b ^ 2 - a ^ 2 := by linarith
  have f : u ^ 2 + (v - a / b * u) ^ 2 / (1 - ((a : ℝ) / b) ^ 2) = (u ^ 2 * (b ^ 2 - a ^ 2) + (b * v - a * u) ^ 2) / (b ^ 2 - a ^ 2) := by
    have : 1 - ((a : ℝ) / b) ^ 2 = (b ^ 2 - a ^ 2) / b ^ 2 := by field_simp
    rw [this]; field_simp
  rw [f, div_pow, div_le_div_iff₀ q (by positivity)]
  have k : 0 < (z * ((n + 1) * b)) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ k
  linarith [h3]

/-! ### The bends -/

/-- `10¹¹`. -/
def ZS : ℤ := 10 ^ 11
/-- The four bends: distance and weight, in units of `10⁻¹¹`. -/
def bends : List (ℤ × ℤ) := [(99852352200, 2849951654), (99778824800, 2504167276), (99469571400, 272857273), (99336981500, 6020016729)]
/-- The numerator of `2s² - 1` over `10²²`. -/
def tw (k : ℤ) : ℤ := 2 * k ^ 2 - 10 ^ 22

/-- `F_n` of 085. -/
noncomputable def Fw (n : ℕ) : ℝ := L n 0 + (bends.map fun z => (z.2 : ℝ) / 10 ^ 11 * (2 * L n (z.1 / 10 ^ 11) - L n (tw z.1 / 10 ^ 22) - 1)).sum

/-- A lower bound for `10³¹ F_n`. -/
def Flow (n : ℕ) : ℤ := 10 ^ 11 * flo (sq3 0 1 n) + (bends.map fun z => z.2 * (2 * flo (sq3 z.1 (10 ^ 11) n) - (flo (sq3 (tw z.1) (10 ^ 22) n) + 1) - 10 ^ 20)).sum

lemma Flow_ok (n : ℕ) : (Flow n : ℝ) ≤ 10 ^ 31 * Fw n := by
  have h0 := (flo_ok 0 (b := 1) (by norm_num) n).1
  have h : ∀ z ∈ bends, (0 : ℝ) ≤ z.2 ∧ (flo (sq3 z.1 (10 ^ 11) n) : ℝ) ≤ L n (z.1 / 10 ^ 11) * 10 ^ 20 ∧ L n (tw z.1 / 10 ^ 22) * 10 ^ 20 ≤ flo (sq3 (tw z.1) (10 ^ 22) n) + 1 := by
    intro z hz
    have a := (flo_ok z.1 (b := 10 ^ 11) (by norm_num) n).1
    have b := (flo_ok (tw z.1) (b := 10 ^ 22) (by norm_num) n).2
    rw [Int.cast_pow] at a b
    refine ⟨?_, by exact_mod_cast a, by exact_mod_cast b⟩
    have : ∀ z ∈ bends, 0 ≤ z.2 := by decide
    exact_mod_cast this z hz
  unfold Flow Fw
  have s : ∀ l : List (ℤ × ℤ), (∀ z ∈ l, z ∈ bends) → (((l.map fun z => z.2 * (2 * flo (sq3 z.1 (10 ^ 11) n) - (flo (sq3 (tw z.1) (10 ^ 22) n) + 1) - 10 ^ 20)).sum : ℤ) : ℝ) ≤
      10 ^ 31 * (l.map fun z => (z.2 : ℝ) / 10 ^ 11 * (2 * L n (z.1 / 10 ^ 11) - L n (tw z.1 / 10 ^ 22) - 1)).sum := by
    intro l; induction l with
    | nil => intro _; simp
    | cons z l ih =>
      intro hl
      have := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
      obtain ⟨a, b, c⟩ := h z (hl z List.mem_cons_self)
      simp only [List.map_cons, List.sum_cons]
      have k : (z.2 : ℝ) * (2 * flo (sq3 z.1 (10 ^ 11) n) - (flo (sq3 (tw z.1) (10 ^ 22) n) + 1) - 10 ^ 20) ≤
        10 ^ 31 * ((z.2 : ℝ) / 10 ^ 11 * (2 * L n (z.1 / 10 ^ 11) - L n (tw z.1 / 10 ^ 22) - 1)) := by
        calc _ ≤ (z.2 : ℝ) * (2 * (L n (z.1 / 10 ^ 11) * 10 ^ 20) - L n (tw z.1 / 10 ^ 22) * 10 ^ 20 - 10 ^ 20) := mul_le_mul_of_nonneg_left (by linarith) a
          _ = _ := by ring
      rw [mul_add]; push_cast at this ⊢; linarith
  have := s bends fun _ h => h
  rw [mul_add]
  simp only [Int.cast_zero, zero_div] at h0
  push_cast at this ⊢
  linarith

/-- The two diagonal entries and the determinant, for a lower bound `F` (units `10⁻³¹`). -/
def psd (F : ℤ) (z : ℤ × ℤ × ℤ) : Bool :=
  let a := F + 10 ^ 20 * (z.1 - ZT)
  let b := z.1 - z.2.2
  decide (0 ≤ a) && decide (0 ≤ b) && decide ((2 * z.1 + z.2.1) ^ 2 * 10 ^ 20 ≤ 4 * a * b)

lemma form_nonneg {a b c v w m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ^ 2 ≤ 4 * a * b) (hv : 0 ≤ v) (hm : 0 ≤ m) (hw : w ^ 2 ≤ v * m) : 0 ≤ a * v - c * w + b * m := by
  have h1 : (c * w) ^ 2 ≤ (a * v + b * m) ^ 2 := by
    calc (c * w) ^ 2 = c ^ 2 * w ^ 2 := by ring
      _ ≤ 4 * a * b * (v * m) := mul_le_mul h hw (sq_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (a * v - b * m)]
  have := abs_le_of_sq_le_sq' h1 (by positivity)
  linarith [this.2]

lemma psd_ok {F : ℤ} {z : ℤ × ℤ × ℤ} (h : psd F z = true) {G : ℝ} (hG : (F : ℝ) ≤ 10 ^ 31 * G) {v w m : ℝ} (hv : 0 ≤ v) (hm : 0 ≤ m) (hw : w ^ 2 ≤ v * m) :
    (ZT / 10 ^ 11 : ℝ) * v - z.1 / 10 ^ 11 * (v - 2 * w + m) + z.2.1 / 10 ^ 11 * w + z.2.2 / 10 ^ 11 * m ≤ G * v := by
  simp only [psd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 := (Int.cast_le (R := ℝ)).2 h1
  have h2 := (Int.cast_le (R := ℝ)).2 h2
  have h3 := (Int.cast_le (R := ℝ)).2 h3
  push_cast at h1 h2 h3
  have g : (F : ℝ) / 10 ^ 31 ≤ G := by rw [div_le_iff₀ (by positivity)]; linarith
  have := form_nonneg (a := (F : ℝ) / 10 ^ 31 - ZT / 10 ^ 11 + z.1 / 10 ^ 11) (b := (z.1 : ℝ) / 10 ^ 11 - z.2.2 / 10 ^ 11) (c := (2 * z.1 + z.2.1 : ℝ) / 10 ^ 11)
    (v := v) (w := w) (m := m) ?_ ?_ ?_ hv hm hw
  · have := mul_le_mul_of_nonneg_right g hv
    nlinarith
  · have : (F : ℝ) / 10 ^ 31 - ZT / 10 ^ 11 + z.1 / 10 ^ 11 = (F + 10 ^ 20 * (z.1 - ZT)) / 10 ^ 31 := by ring
    rw [this]; exact div_nonneg (by linarith) (by positivity)
  · rw [← sub_div]; exact div_nonneg (by linarith) (by positivity)
  · have e : 4 * ((F : ℝ) / 10 ^ 31 - ZT / 10 ^ 11 + z.1 / 10 ^ 11) * ((z.1 : ℝ) / 10 ^ 11 - z.2.2 / 10 ^ 11) = 4 * (F + 10 ^ 20 * (z.1 - ZT)) * (z.1 - z.2.2) / 10 ^ 42 := by ring
    rw [e, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### All degrees -/

/-- Bounds for `10⁶ √D₂₄₀` at the nine places. -/
def TB : List (ℤ × ℤ × ℤ) := [(99852352200, 218477, 156833), (99778824800, 196873, 140816), (99469571400, 158939, 113413), (99336981500, 150883, 107763)]
/-- The bound at 0. -/
def T0 : ℤ := 51450

lemma chk_low : ∀ m : ℕ, m < 120 → 1 ≤ m → psd (Flow (2 * m)) (row m) = true := by decide +kernel
lemma chk_D : dok 0 1 240 T0 = true ∧ (∀ z ∈ TB, dok z.1 (10 ^ 11) 240 z.2.1 = true ∧ dok (tw z.1) (10 ^ 22) 240 z.2.2 = true) ∧ TB.map (·.1) = bends.map (·.1) := by decide +kernel
/-- The lower bound for all large degrees. -/
def Fhigh : ℤ := -10 ^ 25 * T0 - ((TB.zip bends).map fun z => z.2.2 * (2 * z.1.2.1 + z.1.2.2 + 10 ^ 6) * 10 ^ 14).sum
lemma chk_high : psd Fhigh (0, Zu, Zr) = true := by decide +kernel

lemma Fhigh_ok {l : ℕ} (hl : 240 ≤ l) : (Fhigh : ℝ) ≤ 10 ^ 31 * Fw l := by
  obtain ⟨h0, h1, -⟩ := chk_D
  have a0 := (abs_le.1 (dok_ok (by norm_num) h0 hl)).1
  have h : ∀ z ∈ TB, |L l ((z.1 : ℝ) / 10 ^ 11)| ≤ z.2.1 / 10 ^ 6 ∧ |L l ((tw z.1 : ℝ) / 10 ^ 22)| ≤ z.2.2 / 10 ^ 6 := fun z hz => by
    have a := dok_ok (by norm_num) (h1 z hz).1 hl
    have b := dok_ok (by norm_num) (h1 z hz).2 hl
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  simp only [TB, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at h
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4, b4⟩ := h
  rw [abs_le] at a1 a2 a3 a4 b1 b2 b3 b4
  simp only [Int.cast_zero, zero_div] at a0
  simp only [Fhigh, Fw, bends, TB, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast at a0 a1 a2 a3 a4 b1 b2 b3 b4 ⊢
  linarith [a1.1, a2.1, a3.1, a4.1, b1.2, b2.2, b3.2, b4.2]

/-- **(8) of 085**, for every positive even degree `2m`. -/
theorem F_ge {m : ℕ} (hm : 1 ≤ m) {v w y : ℝ} (hv : 0 ≤ v) (hy : 0 ≤ y) (hw : w ^ 2 ≤ v * y) :
    (ZT / 10 ^ 11 : ℝ) * v - (row m).1 / 10 ^ 11 * (v - 2 * w + y) + (row m).2.1 / 10 ^ 11 * w + (row m).2.2 / 10 ^ 11 * y ≤ Fw (2 * m) * v := by
  rcases lt_or_ge m 120 with h | h
  · exact psd_ok (chk_low m h hm) (Flow_ok _) hv hy hw
  · have e : row m = (0, Zu, Zr) := by
      unfold row; rw [List.getD_eq_default]; simp only [rows, List.length_cons, List.length_nil]; omega
    rw [e]
    exact psd_ok chk_high (Fhigh_ok (by omega)) hv hy hw

end AveragedFrames
