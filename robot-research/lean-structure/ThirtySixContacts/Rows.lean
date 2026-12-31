import ThirtySixContacts.Delete
import ThirtySixContacts.Table

/-!
# The four rows of 057v, section 2, checked in the kernel

Tables of `f` (`TenRequired`), `K` (`TwoAverages`) and of the cosine (`TenRequired`) at the pitch `π/480`, piecewise linear
interpolation with the explicit second derivatives.  No program is trusted: `BT` is checked entry by entry.
-/

open Set Real

namespace ThirtySixContacts

open TwoWinners (gapF)
open TwoAverages (h0 K kv kT K_table K_interp K_convex K_far h0_num cell)
open TenRequired (gapf hD hD_pos cosI cosI_ok FI Fv gapf_le gapf_interp)
open ExceptionalTurn (price)

/-! ### The price of one mark -/

lemma EE_eq (t : ℝ) : EE t = 1065.625 + 1803.125 * cos (4 * t) + 256.25 * cos (8 * t) := by
  have a := cos_sq (2 * t)
  have b := cos_sq (4 * t)
  rw [show 2 * (2 * t) = 4 * t by ring] at a
  rw [show 2 * (4 * t) = 8 * t by ring] at b
  unfold EE price XX ExceptionalTurn.JXY
  rw [a]
  linear_combination (2050 / 4) * b

lemma EE_sym (t : ℝ) : EE (π / 2 - t) = EE t := by
  rw [EE_eq, EE_eq, show 4 * (π / 2 - t) = 2 * π - 4 * t by ring, show 8 * (π / 2 - t) = (2:ℕ) * (2 * π) - 8 * t by push_cast; ring,
    cos_two_pi_sub, cos_nat_mul_two_pi_sub]

lemma EE_le (t : ℝ) : EE t ≤ 3125 := by
  rw [EE_eq]; linarith [cos_le_one (4 * t), cos_le_one (8 * t)]

lemma cos_int (m a h w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |cos (m * (a + w * h)) - ((1 - w) * cos (m * a) + w * cos (m * (a + h)))| ≤ m ^ 2 / 8 * h ^ 2 := by
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => m * x) m x := fun x => by simpa using (hasDerivAt_id x).const_mul m
  refine WeightedWinners.interp (f := fun x => cos (m * x)) (f' := fun x => -(m * sin (m * x))) (f'' := fun x => -(m ^ 2 * cos (m * x)))
    (fun x => ?_) (fun x => ?_) (fun x => ?_) a h w w0 w1
  · exact ((hasDerivAt_cos _).comp x (hl x)).congr_deriv (by ring)
  · exact (((hasDerivAt_sin _).comp x (hl x)).const_mul m).neg.congr_deriv (by ring)
  · rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg m)]
    exact mul_le_of_le_one_right (sq_nonneg m) (abs_cos_le_one _)

/-! ### Values at the grid -/

/-- `10¹⁸ E` at `j π/480`. -/
def eI (j : ℕ) : ℤ := 1065625 * 10 ^ 15 + 1803125 * cosI (4 * j) + 256250 * cosI (8 * j)

lemma eI_ok (j : ℕ) : |10 ^ 18 * EE (j * hD) - eI j| ≤ 5 * 10 ^ 9 := by
  have a := abs_le.1 (cosI_ok (4 * j))
  have b := abs_le.1 (cosI_ok (8 * j))
  rw [show ((4 * j : ℕ) : ℝ) * hD = 4 * (j * hD) by push_cast; ring] at a
  rw [show ((8 * j : ℕ) : ℝ) * hD = 8 * (j * hD) by push_cast; ring] at b
  rw [EE_eq, abs_le]; unfold eI; push_cast
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- `10⁶ f - 37000 d + E`. -/
noncomputable def bf (t : ℝ) : ℝ := 10 ^ 6 * gapf t - 37000 * dd t + EE t

noncomputable def bv (j : ℕ) : ℝ := (BT.getD j 0 : ℤ) / 10 ^ 4

def bOne (j : ℕ) : Bool :=
  decide (FI.getD j 0 * 10 ^ 14 - 37 * 10 ^ 9 * (2 * (kT.getD j 0 - 20000) - if 2 * j ≤ 240 then kT.getD (2 * j) 0 + 20000 else 0)
    + eI j + 5 * 10 ^ 9 ≤ 10 ^ 14 * BT.getD j 0)

theorem b_checked : ∀ j < 241, bOne j = true := by decide +kernel

lemma q_eq : 240 * hD = π / 2 := by unfold hD; ring

lemma grid_le {j : ℕ} (hj : j ≤ 240) : (j:ℝ) * hD ≤ π / 2 := by
  rw [← q_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hD_pos.le

lemma b_grid {j : ℕ} (hj : j ≤ 240) : bf (j * hD) ≤ bv j := by
  have hπ := pi_pos
  have hp := hD_pos
  have two : K (j * hD) / π ≤ if 2 * j ≤ 240 then kv (2 * j) + 2 / 10 ^ 8 else 0 := by
    split_ifs with h
    · have := (abs_le.1 (K_table h)).2
      rw [show ((2 * j : ℕ) : ℝ) * (hD / 2) = j * hD by push_cast; ring] at this
      linarith
    · have i1 : (120:ℝ) ≤ j := by exact_mod_cast (show 120 ≤ j by omega)
      rw [K_far (by have := mul_le_mul_of_nonneg_right i1 hp.le; linarith [q_eq]) (grid_le hj)]; simp
  have one := (abs_le.1 (K_table hj)).1
  have g := gapf_le hj
  have e := (abs_le.1 (eI_ok j)).2
  have c := b_checked j (by omega)
  simp only [bOne, decide_eq_true_eq] at c
  have c' := (Int.cast_le (R := ℝ)).2 c
  unfold bf bv
  rw [dd_eq (by positivity) (grid_le hj), show (j:ℝ) * hD / 2 = j * (hD / 2) by ring, sub_div, mul_div_assoc]
  unfold Fv at g
  unfold kv at one two
  split_ifs at c' two <;> push_cast at c' <;> linarith

lemma small : hD ^ 2 ≤ 4.2838 / 10 ^ 5 ∧ hD ^ 2 / π ≤ 1.36355 / 10 ^ 5 := by
  have := pi_lt_d4
  have hπ := pi_pos
  constructor
  · unfold hD; rw [div_pow]; have : π ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ hπ.le this.le 2
    linarith
  · have : hD ^ 2 / π = π / 230400 := by unfold hD; field_simp; norm_num
    rw [this]; linarith

lemma E_cell (j : ℕ) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    |EE ((j + w) * hD) - ((1 - w) * EE (j * hD) + w * EE ((j + 1 : ℕ) * hD))| ≤ 0.2424 := by
  have a := abs_le.1 (cos_int 4 (j * hD) hD w w0 w1)
  have b := abs_le.1 (cos_int 8 (j * hD) hD w w0 w1)
  have s := small.1
  rw [show (j:ℝ) * hD + hD = (j + 1 : ℕ) * hD by push_cast; ring, show (j:ℝ) * hD + w * hD = (j + w) * hD by ring] at a b
  rw [EE_eq, EE_eq, EE_eq, abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma f_cell {j : ℕ} (hj : j < 240) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    10 ^ 6 * gapf ((j + w) * hD) ≤ (1 - w) * (10 ^ 6 * Fv j) + w * (10 ^ 6 * Fv (j + 1)) + 0.8523 := by
  have hπ := pi_pos
  have a := gapf_interp (j * hD) hD w w0 w1
  have a1 := mul_le_mul_of_nonneg_left (gapf_le hj.le) (sub_nonneg.2 w1)
  have a2 := mul_le_mul_of_nonneg_left (gapf_le (show j + 1 ≤ 240 by omega)) w0
  rw [show (j:ℝ) * hD + hD = (j + 1 : ℕ) * hD by push_cast; ring, show (j:ℝ) * hD + w * hD = (j + w) * hD by ring,
    show 1 / (2 * π) / 8 * hD ^ 2 = 1 / 16 * (hD ^ 2 / π) by field_simp; ring] at a
  linarith [small.2]

lemma b_cell {j : ℕ} (hj : j < 240) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    bf ((j + w) * hD) ≤ (1 - w) * bv j + w * bv (j + 1) + 1.1313 := by
  have hπ := pi_pos
  have hp := hD_pos
  have a := gapf_interp (j * hD) hD w w0 w1
  have b := K_interp (x := j * (hD / 2)) (h := hD / 2) w0 w1
  have j1 := grid_le (show j + 1 ≤ 240 by omega)
  have c := K_convex.2 (x := j * hD) (y := (j + 1 : ℕ) * hD) ⟨by positivity, grid_le hj.le⟩ ⟨by positivity, j1⟩ (sub_nonneg.2 w1) w0 (by ring)
  simp only [smul_eq_mul] at c
  have e := (abs_le.1 (E_cell j w0 w1)).2
  have g1 := mul_le_mul_of_nonneg_left (b_grid hj.le) (sub_nonneg.2 w1)
  have g2 := mul_le_mul_of_nonneg_left (b_grid (show j + 1 ≤ 240 by omega)) w0
  have t1 : (j + w) * hD ≤ π / 2 := le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hp.le) j1
  unfold bf at g1 g2 ⊢
  rw [dd_eq (by positivity) (grid_le hj.le), show (j:ℝ) * hD / 2 = j * (hD / 2) by ring] at g1
  rw [dd_eq (by positivity) j1, show ((j + 1 : ℕ):ℝ) * hD / 2 = (j + 1 : ℕ) * (hD / 2) by ring] at g2
  rw [dd_eq (by positivity) t1]
  rw [show (j:ℝ) * hD + hD = (j + 1 : ℕ) * hD by push_cast; ring, show (j:ℝ) * hD + w * hD = (j + w) * hD by ring,
    show 1 / (2 * π) / 8 * hD ^ 2 = 1 / 16 * (hD ^ 2 / π) by field_simp; norm_num] at a
  rw [show (j:ℝ) * (hD / 2) + hD / 2 = (j + 1 : ℕ) * (hD / 2) by push_cast; ring,
    show (j:ℝ) * (hD / 2) + w * (hD / 2) = (j + w) * hD / 2 by ring] at b
  rw [show (1 - w) * (j * hD) + w * ((j + 1 : ℕ) * hD) = (j + w) * hD by push_cast; ring] at c
  have b' := div_le_div_of_nonneg_right b hπ.le
  have c' := div_le_div_of_nonneg_right c hπ.le
  rw [show ((1 - w) * K (j * (hD / 2)) + w * K ((j + 1 : ℕ) * (hD / 2)) - 1.155 / 8 * (hD / 2) ^ 2) / π =
    (1 - w) * (K (j * (hD / 2)) / π) + w * (K ((j + 1 : ℕ) * (hD / 2)) / π) - 1.155 / 32 * (hD ^ 2 / π) by ring] at b'
  rw [show ((1 - w) * K (j * hD) + w * K ((j + 1 : ℕ) * hD)) / π = (1 - w) * (K (j * hD) / π) + w * (K ((j + 1 : ℕ) * hD) / π) by ring] at c'
  have s := small.2
  rw [sub_div, mul_div_assoc] at g1 g2 ⊢
  linarith

lemma cell_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) : ∃ j < 240, ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ t = ((j:ℕ) + w) * hD := by
  obtain ⟨j, hj, w, w0, w1, e⟩ := cell (s := 2 * t) (by linarith) (by linarith)
  exact ⟨j, hj, w, w0, w1, by linarith⟩

/-! ### One mark -/

/-- The three rows of one angle at the grid: `10⁶/3 = 333333.33`, `37000 h₀ = 3304.7067`. -/
def rOne (j : ℕ) : Bool :=
  decide (10 ^ 14 * (BT.getD j 0 + BT.getD (240 - j) 0) - eI j ≤ 346016 * 10 ^ 18) &&
  decide (10 ^ 14 * (BT.getD j 0 + BT.getD (240 - j) 0) ≤ 345541 * 10 ^ 18) &&
  decide (2 * (10 ^ 14 * (BT.getD j 0 + BT.getD (240 - j) 0) - eI j) + 875 * 1000 * cosI (4 * j) ≤ 691147 * 10 ^ 18)

theorem r_checked : ∀ j < 241, rOne j = true := by decide +kernel

lemma Q1_eq {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ π / 2) : Q1 t = bf t + bf (π / 2 - t) - EE t - 10 ^ 6 / 3 + 37000 * h0 := by
  have hπ := pi_pos
  unfold Q1 bf
  rw [gapf_eq t0 (by linarith), gapf_eq (by linarith) (by linarith), EE_sym]; ring

lemma single {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ π / 2) :
    Q1 t ≤ 15990 ∧ Q1 t + 37000 * h0 + EE t ≤ 18820 ∧ 2 * Q1 t - 1750 * (1 - XX t) ≤ 30220 := by
  obtain ⟨j, hj, w, w0, w1, rfl⟩ := cell_half t0 t1
  have w2 := sub_nonneg.2 w1
  have q := Q1_eq t0 t1
  have a := b_cell hj w0 w1
  have b := b_cell (show 239 - j < 240 by omega) w2 (by linarith)
  have e : ((239 - j : ℕ) + (1 - w)) * hD = π / 2 - (j + w) * hD := by
    rw [Nat.cast_sub (by omega), ← q_eq]; push_cast; ring
  rw [e, show 239 - j + 1 = 240 - j by omega, sub_sub_cancel] at b
  have hh := abs_le.1 h0_num
  have E := abs_le.1 (E_cell j w0 w1)
  have E1 := mul_le_mul_of_nonneg_left (abs_le.1 (eI_ok j)).1 w2
  have E2 := mul_le_mul_of_nonneg_left (abs_le.1 (eI_ok (j + 1))).1 w0
  have c := (abs_le.1 (cos_int 4 (j * hD) hD w w0 w1)).2
  rw [show (j:ℝ) * hD + hD = (j + 1 : ℕ) * hD by push_cast; ring, show (j:ℝ) * hD + w * hD = (j + w) * hD by ring] at c
  have s := small.1
  have C1 := mul_le_mul_of_nonneg_left (abs_le.1 (cosI_ok (4 * j))).2 w2
  have C2 := mul_le_mul_of_nonneg_left (abs_le.1 (cosI_ok (4 * (j + 1)))).2 w0
  rw [show ((4 * j : ℕ) : ℝ) * hD = 4 * (j * hD) by push_cast; ring] at C1
  rw [show ((4 * (j + 1) : ℕ) : ℝ) * hD = 4 * ((j + 1 : ℕ) * hD) by push_cast; ring] at C2
  have X : XX ((j + w) * hD) = 1 / 2 + cos (4 * ((j + w) * hD)) / 2 := by
    unfold XX; rw [cos_sq]; congr 3; ring
  have r1 := r_checked j (by omega)
  have r2 := r_checked (j + 1) (by omega)
  simp only [rOne, Bool.and_eq_true, decide_eq_true_eq] at r1 r2
  rw [show 240 - (j + 1) = 239 - j by omega] at r2
  obtain ⟨⟨u1, u2⟩, u3⟩ := r1
  obtain ⟨⟨v1, v2⟩, v3⟩ := r2
  have U1 := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 u1) w2
  have U2 := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 u2) w2
  have U3 := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 u3) w2
  have V1 := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 v1) w0
  have V2 := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 v2) w0
  have V3 := mul_le_mul_of_nonneg_left ((Int.cast_le (R := ℝ)).2 v3) w0
  unfold bv at a b
  rw [X, q]
  push_cast at U1 U2 U3 V1 V2 V3 E1 E2 E a b C1 C2 c
  refine ⟨?_, ?_, ?_⟩
  · linarith [E.1]
  · linarith
  · linarith [E.1]

/-! ### Two marks -/

def rowOK (b : ℤ) : List ℤ → List ℤ → Bool
  | x :: xs, y :: ys => decide (b + x + y ≤ 3493306199) && rowOK b xs ys
  | _, _ => true

def allOK : List ℤ → List ℤ → Bool
  | b :: bs, F => rowOK b BT F && allOK bs F.tail
  | [], _ => true

theorem two_checked : allOK BT FI.reverse = true := by decide +kernel

lemma rowOK_get (b : ℤ) : ∀ xs ys : List ℤ, rowOK b xs ys = true → ∀ j, j < xs.length → j < ys.length →
    b + xs.getD j 0 + ys.getD j 0 ≤ 3493306199
  | [], _, _, j, h, _ => by simp at h
  | _ :: _, [], _, j, _, h => by simp at h
  | x :: xs, y :: ys, h, j, h1, h2 => by
      simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
      cases j with
      | zero => simpa using h.1
      | succ j => simpa using rowOK_get b xs ys h.2 j (by simpa using h1) (by simpa using h2)

lemma allOK_get : ∀ bs F : List ℤ, allOK bs F = true → ∀ i j, i < bs.length → j < BT.length → i + j < F.length →
    bs.getD i 0 + BT.getD j 0 + F.getD (i + j) 0 ≤ 3493306199
  | [], _, _, i, _, h, _, _ => by simp at h
  | b :: bs, F, h, i, j, h1, h2, h3 => by
      simp only [allOK, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using rowOK_get b BT F h.1 j h2 (by omega)
      | succ i =>
        have := allOK_get bs F.tail h.2 i j (by simpa using h1) h2 (by rw [List.length_tail]; omega)
        rw [List.getD_cons_succ]
        convert this using 2
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_tail]; congr 2; omega

lemma len_BT : BT.length = 241 := by decide +kernel
lemma len_FI : FI.length = 241 := by decide +kernel

lemma two_get {i j : ℕ} (h : i + j ≤ 240) : bv i + bv j + 10 ^ 6 * Fv (240 - i - j) ≤ 349330.6199 := by
  have := allOK_get BT FI.reverse two_checked i j (by rw [len_BT]; omega) (by rw [len_BT]; omega) (by rw [List.length_reverse, len_FI]; omega)
  have r : FI.reverse.getD (i + j) 0 = FI.getD (240 - i - j) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [len_FI]; omega), len_FI]
    congr 2; omega
  rw [r] at this
  have := (Int.cast_le (R := ℝ)).2 this
  unfold bv Fv
  push_cast at this
  linarith

lemma double {u v : ℝ} (u0 : 0 < u) (v0 : 0 < v) (h : u + v < π / 2) : Q2 u v ≤ 22610 := by
  have hπ := pi_pos
  have hp := hD_pos
  have e : Q2 u v = bf u + bf v + 10 ^ 6 * gapf (π / 2 - u - v) - 10 ^ 6 / 3 + 74000 * h0 := by
    unfold Q2 bf
    rw [gapf_eq u0.le (by linarith), gapf_eq v0.le (by linarith), gapf_eq (t := π / 2 - u - v) (by linarith) (by linarith)]; ring
  rw [e]
  obtain ⟨i, hi, s, s0, s1, rfl⟩ := cell_half u0.le (by linarith)
  obtain ⟨j, hj, t, t0, t1, rfl⟩ := cell_half v0.le (by linarith)
  have a := b_cell hi s0 s1
  have b := b_cell hj t0 t1
  have hh := abs_le.1 h0_num
  rw [← q_eq, ← add_mul] at h
  have lt := lt_of_mul_lt_mul_right h hp.le
  rcases le_total (s + t) 1 with st | st
  · have n : i + j < 240 := by
      have : ((i + j : ℕ) : ℝ) < 240 := by push_cast; linarith
      exact_mod_cast this
    have f := f_cell (show 239 - i - j < 240 by omega) (w := 1 - s - t) (by linarith) (by linarith)
    rw [show ((239 - i - j : ℕ) + (1 - s - t)) * hD = π / 2 - (i + s) * hD - (j + t) * hD by
      rw [Nat.sub_sub, Nat.cast_sub (by omega), ← q_eq]; push_cast; ring, show 239 - i - j + 1 = 240 - i - j by omega] at f
    have g1 := mul_le_mul_of_nonneg_left (two_get (i := i) (j := j) (by omega)) (show 0 ≤ 1 - s - t by linarith)
    have g2 := mul_le_mul_of_nonneg_left (two_get (i := i + 1) (j := j) (by omega)) s0
    have g3 := mul_le_mul_of_nonneg_left (two_get (i := i) (j := j + 1) (by omega)) t0
    rw [show 240 - (i + 1) - j = 239 - i - j by omega] at g2
    rw [show 240 - i - (j + 1) = 239 - i - j by omega] at g3
    linarith
  · have n : i + j < 239 := by
      have : ((i + j : ℕ) : ℝ) < 239 := by push_cast; linarith
      exact_mod_cast this
    have f := f_cell (show 238 - i - j < 240 by omega) (w := 2 - s - t) (by linarith) (by linarith)
    rw [show ((238 - i - j : ℕ) + (2 - s - t)) * hD = π / 2 - (i + s) * hD - (j + t) * hD by
      rw [Nat.sub_sub, Nat.cast_sub (by omega), ← q_eq]; push_cast; ring, show 238 - i - j + 1 = 239 - i - j by omega] at f
    have g1 := mul_le_mul_of_nonneg_left (two_get (i := i + 1) (j := j + 1) (by omega)) (show 0 ≤ s + t - 1 by linarith)
    have g2 := mul_le_mul_of_nonneg_left (two_get (i := i + 1) (j := j) (by omega)) (sub_nonneg.2 t1)
    have g3 := mul_le_mul_of_nonneg_left (two_get (i := i) (j := j + 1) (by omega)) (sub_nonneg.2 s1)
    rw [show 240 - (i + 1) - (j + 1) = 238 - i - j by omega] at g1
    rw [show 240 - (i + 1) - j = 239 - i - j by omega] at g2
    rw [show 240 - i - (j + 1) = 239 - i - j by omega] at g3
    linarith

/-- **The four rows of the table in section 2**: a theorem of the kernel, no hypothesis. -/
theorem fourRows : FourRows where
  one t h0 h1 := (single h0.le h1.le).1
  dup t h0 h1 := (single h0.le h1.le).2.1
  two u v hu hv h := double hu hv h
  perp t h0 h1 := (single h0.le h1.le).2.2

/-! ### The two increments -/

/-- A lower bound of `f(π/4)` (`0.174442…`). -/
lemma gap_low : 0.17444 ≤ gapF (π / 4) := by
  have hπ := pi_pos
  have hp := hD_pos
  unfold gapF
  rw [le_div_iff₀ hπ]
  have : 0.17444 * π / 2 ≤ arcsin (sin (π / 4 / 2) / √2) := by
    rw [le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩]
    set δ := 0.1344 * hD with hδ
    have e : 0.17444 * π / 2 = 42 * hD - δ := by rw [hδ]; unfold hD; ring
    have h1 : hD ≤ 0.00654501 := by unfold hD; linarith [pi_lt_d6]
    have h2 : 0.006544 ≤ hD := by unfold hD; linarith [pi_gt_d6]
    have c42 : (cos (42 * hD) : ℝ) ≥ 0.962 := by
      have := (abs_le.1 (cosI_ok 42)).1
      have k := (Int.cast_le (R := ℝ)).2 (show 962455236440000 ≤ cosI 42 by decide +kernel)
      push_cast at this k; linarith
    have s42 : sin (42 * hD) ≤ (cosI 198 + 2000) / 10 ^ 15 := by
      have := (abs_le.1 (cosI_ok 198)).2
      rw [show ((198:ℕ):ℝ) * hD = π / 2 - 42 * hD by rw [← q_eq]; push_cast; ring, cos_pi_div_two_sub] at this
      rw [le_div_iff₀ (by norm_num)]; linarith
    have s8 : ((cosI 180 : ℤ) - 2000 : ℝ) / 10 ^ 15 ≤ sin (π / 4 / 2) := by
      have := (abs_le.1 (cosI_ok 180)).1
      rw [show ((180:ℕ):ℝ) * hD = π / 2 - π / 4 / 2 by unfold hD; push_cast; ring, cos_pi_div_two_sub] at this
      rw [div_le_iff₀ (by norm_num)]; linarith
    have d0 : 0 < δ := by rw [hδ]; positivity
    have d1 : δ ≤ 1 := by rw [hδ]; linarith
    have sd := sin_gt_sub_cube d0
    have sp : 0.000879 ≤ sin δ := by
      have : δ ^ 3 ≤ 0.00089 ^ 3 := pow_le_pow_left₀ d0.le (by rw [hδ]; linarith) 3
      have : 0.0008795 ≤ δ := by rw [hδ]; linarith
      linarith
    have s0 : 0 ≤ sin (42 * hD) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [q_eq])
    have m1 := mul_le_of_le_one_right s0 (cos_le_one δ)
    have m2 := mul_le_mul c42 sp (by norm_num) (by linarith)
    rw [e, sin_sub, div_eq_mul_one_div]
    have r := TwoAverages.sqrt_two_num.1
    have m3 := mul_le_mul s8 r (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))
    have k1 := (Int.cast_le (R := ℝ)).2 (show cosI 198 ≤ 271440449870000 by decide +kernel)
    have k2 := (Int.cast_le (R := ℝ)).2 (show 382683432360000 ≤ cosI 180 by decide +kernel)
    push_cast at k1 k2
    norm_num at s42 m3 m2 ⊢
    linarith
  linarith

/-- "each further mark at most 8200" (`8191.8`). -/
lemma mark_step : 10 ^ 6 * (2 * gapF (π / 8) - gapF (π / 4)) + 37000 * h0 + 3125 ≤ 8200 := by
  have hπ := pi_pos
  have hp := hD_pos
  have hh := (abs_le.1 h0_num).2
  have up : gapF (π / 8) ≤ 0.0881024551 := by
    rw [gapf_eq (by positivity) (by linarith)]
    have := gapf_le (show 60 ≤ 240 by norm_num)
    rw [show ((60:ℕ):ℝ) * hD = π / 8 by unfold hD; push_cast; ring] at this
    have v : Fv 60 = 881024551 / 10 ^ 10 := by unfold Fv; rw [show FI.getD 60 0 = 881024551 by decide +kernel]; norm_num
    linarith
  have lo := gap_low
  linarith

/-- "each duplicate at most 6450" (`6429.7`). -/
lemma dup_step (t : ℝ) : 37000 * h0 + EE t ≤ 6450 := by
  have hh := (abs_le.1 h0_num).2
  linarith [EE_le t]

end ThirtySixContacts
