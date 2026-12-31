import AngularRecords.Statement
import OneFullTriple.Turns

/-!
# A checker for `FiniteCheck`, and its soundness

Heights in units of `1/1000`, angles in units of `10⁻⁵`.  A certificate cuts the region of the squared overlaps into boxes; for each box it lists how many turns are needed at least for each sum of angles
(`Thr`), and a number that encodes a tree of cuts of the six numbers of records.  All arithmetic is with natural numbers.
-/

open Real OneFullTriple

namespace AngularRecords

/-! ### Real lemmas -/

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem cos_le_poly' {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2) : cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  have h := sin_gt_sub_cube (x := t / 2) (by linarith)
  have e : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
    have := cos_sq' (t / 2)
    have h2 := cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith
  have l0 : 0 ≤ t / 2 - (t / 2) ^ 3 / 6 := by nlinarith [mul_nonneg h0.le (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0.le h0.le) (sub_nonneg.2 h1)]
  have := pow_le_pow_left₀ l0 h.le 2
  rw [e]
  nlinarith [pow_pos h0 6]

theorem pow_cos_mono {n k : ℕ} {σ : ℝ} (n0 : 0 < n) (hk : n ≤ k) (s0 : 0 < σ) (h : σ / n < π / 2) :
    σ / k < π / 2 ∧ cos (σ / n) ^ n ≤ cos (σ / k) ^ k := by
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have kr : (n : ℝ) ≤ k := by exact_mod_cast hk
  have lt : σ / k < π / 2 := (div_le_div_of_nonneg_left s0.le nr kr).trans_lt h
  refine ⟨lt, ?_⟩
  have := prod_cos_le (Finset.range n) (fun _ => σ / n) (n := k) (σ := σ) (by omega) (by simpa using hk) (fun _ _ => by positivity) (fun _ _ => h.le) s0 lt
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ nr.ne'])
  simpa using this

/-- More turns do no harm. -/
theorem Fits.mono {n k : ℕ} {M σ : ℝ} (h : Fits n M σ) (hk : n ≤ k) (M0 : 0 ≤ M) (s0 : 0 < σ) : Fits k M σ := by
  obtain ⟨n0, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := pow_cos_mono n0 hk s0 h1
  exact ⟨by omega, h3, h2.trans (mul_le_mul_of_nonneg_left h4 M0)⟩

/-! ### One threshold -/

/-- Sufficient that `n` turns do not suffice for the sum `s/10⁵` if `M² ≤ N/D`: either `s/10⁵ ≥ n π/2`, or `(N/D) P(t)^(2n) < 1` for `t = s/(10⁵ n)`, `P(t) = 1 - t²/2 + t⁴/24 ≥ cos t`. -/
def short (N D s n : ℕ) : Bool :=
  Nat.ble (n * 157080) s ||
    (Nat.ble (s * s) (2 * (n * 100000) ^ 2) &&
      Nat.blt ((24 * (n * 100000) ^ 4 + s ^ 4 - 12 * s ^ 2 * (n * 100000) ^ 2) ^ (2 * n) * N) ((24 * (n * 100000) ^ 4) ^ (2 * n) * D))

/-- At least `K` turns are needed. -/
def needs (N D s K : ℕ) : Bool := Nat.ble K 1 || short N D s (K - 1)

theorem short_sound {N D s n : ℕ} {M σ : ℝ} (h : short N D s n = true) (hD : 0 < D) (hM : M ^ 2 * D ≤ N) (hs : (s : ℝ) / 100000 ≤ σ) : ¬Fits n M σ := by
  rintro ⟨n0, h1, h2⟩
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  rw [short, Bool.or_eq_true] at h
  rcases h with h | h
  · have h : ((n * 157080 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.le_of_ble_eq_true h
    push_cast at h
    rw [div_lt_iff₀ nr] at h1
    have := pi_lt_d4
    nlinarith
  · obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h
    have h3 : ((s * s : ℕ) : ℝ) ≤ (2 * (n * 100000) ^ 2 : ℕ) := by exact_mod_cast Nat.le_of_ble_eq_true h3
    have h4 := lt_of_blt h4
    set t : ℝ := s / 100000 / n with ht
    have t0 : 0 ≤ t := by positivity
    have st : (s : ℝ) = t * (n * 100000) := by rw [ht]; field_simp
    have U0 : (0 : ℝ) < n * 100000 := by positivity
    have t2 : t ^ 2 ≤ 2 := by
      push_cast at h3
      rw [st] at h3
      have := pow_pos U0 2
      nlinarith
    have t2' : t ≤ 2 := by nlinarith
    have le : t ≤ σ / n := div_le_div_of_nonneg_right hs nr.le
    have c1 : cos (σ / n) ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := (cos_le_cos_of_nonneg_of_le_pi t0 (by linarith [pi_pos]) le).trans (cos_le_poly' t0 t2')
    have c0 : 0 ≤ cos (σ / n) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1.le⟩
    have sub : 12 * s ^ 2 * (n * 100000) ^ 2 ≤ 24 * (n * 100000) ^ 4 + s ^ 4 := by
      have : s * s ≤ 2 * (n * 100000) ^ 2 := by exact_mod_cast h3
      nlinarith [Nat.zero_le (s ^ 4)]
    have h4 : (((24 * (n * 100000) ^ 4 + s ^ 4 - 12 * s ^ 2 * (n * 100000) ^ 2) ^ (2 * n) * N : ℕ) : ℝ) < ((24 * (n * 100000) ^ 4) ^ (2 * n) * D : ℕ) := by exact_mod_cast h4
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub sub] at h4
    push_cast at h4
    have e : 24 * ((n : ℝ) * 100000) ^ 4 + (s : ℝ) ^ 4 - 12 * (s : ℝ) ^ 2 * (n * 100000) ^ 2 = (24 * (n * 100000) ^ 4) * (1 - t ^ 2 / 2 + t ^ 4 / 24) := by rw [st]; ring
    rw [e, mul_pow, mul_assoc] at h4
    have h5 := lt_of_mul_lt_mul_left h4 (by positivity)
    have dr : (0 : ℝ) < D := by exact_mod_cast hD
    -- `1 ≤ M² cos^(2n)`
    have q : 1 ≤ M ^ 2 * cos (σ / n) ^ (2 * n) := by
      rw [mul_comm 2 n, pow_mul, ← mul_pow]; exact one_le_pow₀ h2
    have q2 : cos (σ / n) ^ (2 * n) ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) ^ (2 * n) := pow_le_pow_left₀ c0 c1 _
    have q3 : 0 ≤ cos (σ / n) ^ (2 * n) := by positivity
    have : (D : ℝ) ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) ^ (2 * n) * N := by
      calc (D : ℝ) ≤ D * (M ^ 2 * cos (σ / n) ^ (2 * n)) := le_mul_of_one_le_right dr.le q
        _ = (M ^ 2 * D) * cos (σ / n) ^ (2 * n) := by ring
        _ ≤ N * cos (σ / n) ^ (2 * n) := mul_le_mul_of_nonneg_right hM q3
        _ ≤ N * (1 - t ^ 2 / 2 + t ^ 4 / 24) ^ (2 * n) := mul_le_mul_of_nonneg_left q2 (Nat.cast_nonneg _)
        _ = _ := mul_comm _ _
    linarith

theorem needs_sound {N D s K n : ℕ} {M σ : ℝ} (h : needs N D s K = true) (hD : 0 < D) (M0 : 0 ≤ M) (hM : M ^ 2 * D ≤ N) (hs : (s : ℝ) / 100000 ≤ σ) (s0 : 0 < σ) (hf : Fits n M σ) : K ≤ n := by
  rw [needs, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (Nat.le_of_ble_eq_true h).trans hf.1
  · by_contra hh
    exact short_sound h hD hM hs (hf.mono (by omega) M0 s0)

/-! ### Two roots -/

/-- The certificate for one pair of roots: the gap `g` satisfies `π/2 + x/10⁵ ≤ g ≤ π/2 + y/10⁵`; numbers of turns that are needed. -/
structure Thr where
  (x y k0 k1 k2 k3 w0 w1 w2 w3 : ℕ)

/-- The test of the numbers in `Thr` if the squared overlaps of the two roots lie in `[l, h]` and `[l', h']` (thousandths). -/
def thrOK (B l h l' h' : ℕ) (t : Thr) : Bool :=
  let N := (1000 - l) * (1000 - l')
  let D := l * l'
  Nat.ble t.x 100000 && Nat.ble t.y 100000 && Nat.blt 0 l && Nat.blt 0 l' && Nat.ble l 1000 && Nat.ble l' 1000 && Nat.ble h 1000 && Nat.ble h' 1000 &&
  Nat.ble ((96 * t.x * 100000 ^ 3 + 5 * t.x ^ 4 - 16 * t.x ^ 3 * 100000) ^ 2 * N) ((96 * 100000 ^ 4) ^ 2 * D) &&
  Nat.ble ((6 * 100000 ^ 3) ^ 2 * (h * h')) ((6 * t.y * 100000 ^ 2 - t.y ^ 3) ^ 2 * ((1000 - h) * (1000 - h'))) &&
  needs N D (157079 + t.x) t.k0 && needs N D (471238 - t.y) t.k1 && needs N D (471238 + t.x) t.k2 && needs N D (785398 - t.y) t.k3 &&
  short N D (785398 + t.x) (2 * B) && short N D (1099557 - t.y) (2 * B) &&
  needs (1000 - l) l (157079 + t.x) t.w0 && needs (1000 - l') l' (157079 + t.x) t.w1 && needs (1000 - l') l' (471238 - t.y) t.w2 && needs (1000 - l) l (471238 - t.y) t.w3

/-- Minimum of two numbers, for the kernel. -/
def mn (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

theorem mn_eq (a b : ℕ) : mn a b = min a b := by
  unfold mn
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, min_eq_left h]
  · rw [Bool.eq_false_iff.2 fun e => h (Nat.le_of_ble_eq_true e), Bool.cond_false, min_eq_right (by omega)]

/-- The bound for the number of common records; `p, q, p', q'` upper bounds, `m, m'` upper bounds for `p + q`, `p' + q'`. -/
def share (t : Thr) (p q p' q' m m' : ℕ) : ℕ :=
  (bif Nat.ble t.k0 (p + q') then 1 else 0) + (bif Nat.ble t.k1 (q + p') then 1 else 0) +
  mn p' (mn (p + m' + 1 - t.k2) (p + 1 - t.w0)) + mn q (mn (q' + m + 1 - t.k2) (q' + 1 - t.w1)) +
  mn p (mn (p' + m + 1 - t.k3) (p' + 1 - t.w2)) + mn q' (mn (q + m' + 1 - t.k3) (q + 1 - t.w3))

theorem len_sq {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) : len h ^ 2 = 1 / h - 1 := by
  unfold len
  rw [sq_sqrt]
  rw [sub_nonneg, le_div_iff₀ h0]; linarith

theorem len_sq_le {h : ℝ} {l : ℕ} (l0 : 0 < l) (hl : (l : ℝ) ≤ 1000 * h) (h1 : h ≤ 1) : len h ^ 2 * l ≤ (1000 - l : ℕ) := by
  have lr : (0 : ℝ) < l := by exact_mod_cast l0
  have h0 : 0 < h := by linarith
  have : l ≤ 1000 := by exact_mod_cast (by push_cast; linarith : (l : ℝ) ≤ (1000 : ℕ))
  rw [len_sq h0 h1, Nat.cast_sub this, sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  have : (l : ℝ) / h ≤ 1000 := by rw [div_le_iff₀ h0]; exact hl
  push_cast; linarith

theorem le_len_sq {h : ℝ} {u : ℕ} (h0 : 0 < h) (hu : 1000 * h ≤ u) (hu' : u ≤ 1000) : ((1000 - u : ℕ) : ℝ) ≤ len h ^ 2 * u := by
  have u1 : (u : ℝ) ≤ 1000 := by exact_mod_cast hu'
  rw [len_sq h0 (by linarith), Nat.cast_sub hu', sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  have : (1000 : ℝ) ≤ u / h := by rw [le_div_iff₀ h0]; exact hu
  push_cast; linarith

/-- The bounds for the gap. -/
theorem gap_bounds {R : ℝ} {x y N D N' D' U : ℕ} (U0 : 0 < U) (R0 : 0 < R) (hx : x ≤ U) (hy : y ≤ U) (hD : 0 < D) (hN : R ^ 2 * D ≤ N) (hN' : (N' : ℝ) ≤ R ^ 2 * D')
    (h1 : (96 * x * U ^ 3 + 5 * x ^ 4 - 16 * x ^ 3 * U) ^ 2 * N ≤ (96 * U ^ 4) ^ 2 * D)
    (h2 : (6 * U ^ 3) ^ 2 * D' ≤ (6 * y * U ^ 2 - y ^ 3) ^ 2 * N') (hD' : 0 < D') :
    π / 2 + x / U ≤ arccos (-1 / R) ∧ arccos (-1 / R) ≤ π / 2 + y / U := by
  have p3 := pi_gt_three
  have ur : (0 : ℝ) < U := by exact_mod_cast U0
  have dr : (0 : ℝ) < D := by exact_mod_cast hD
  have dr' : (0 : ℝ) < D' := by exact_mod_cast hD'
  have xr : (x : ℝ) ≤ U := by exact_mod_cast hx
  have yr : (y : ℝ) ≤ U := by exact_mod_cast hy
  set X : ℝ := x / U with hX
  set Y : ℝ := y / U with hY
  have ex : (x : ℝ) = X * U := by rw [hX]; field_simp
  have ey : (y : ℝ) = Y * U := by rw [hY]; field_simp
  have X0 : 0 ≤ X := by positivity
  have Y0 : 0 ≤ Y := by positivity
  have X1 : X ≤ 1 := by rw [hX, div_le_one ur]; exact xr
  have Y1 : Y ≤ 1 := by rw [hY, div_le_one ur]; exact yr
  constructor
  · -- `sin X ≤ 1/R`
    have s1 : sin X ≤ X - X ^ 3 / 6 + 5 * X ^ 4 / 96 := by
      have := (abs_le.1 (sin_bound (x := X) (by rw [abs_of_nonneg X0]; exact X1))).2
      rw [abs_of_nonneg X0] at this
      have := pow_le_pow_of_le_one X0 X1 (by norm_num : 4 ≤ 5)
      have : 0 ≤ X ^ 4 := by positivity
      linarith
    have s0 : 0 ≤ sin X := sin_nonneg_of_nonneg_of_le_pi X0 (by linarith)
    have sub : 16 * x ^ 3 * U ≤ 96 * x * U ^ 3 + 5 * x ^ 4 := by
      have : x ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hx 2
      have : 16 * x ^ 3 * U ≤ 96 * x * U ^ 3 := by
        calc 16 * x ^ 3 * U = 16 * x * U * x ^ 2 := by ring
          _ ≤ 16 * x * U * U ^ 2 := Nat.mul_le_mul_left _ this
          _ ≤ 96 * x * U ^ 3 := by nlinarith [Nat.zero_le (x * U ^ 3)]
      omega
    have h1 : (((96 * x * U ^ 3 + 5 * x ^ 4 - 16 * x ^ 3 * U) ^ 2 * N : ℕ) : ℝ) ≤ ((96 * U ^ 4) ^ 2 * D : ℕ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub sub] at h1
    push_cast at h1
    rw [ex, show 96 * (X * U) * U ^ 3 + 5 * (X * U) ^ 4 - 16 * (X * U) ^ 3 * U = (96 * U ^ 4) * (X - X ^ 3 / 6 + 5 * X ^ 4 / 96) by ring,
      mul_pow, mul_assoc] at h1
    have h1 := le_of_mul_le_mul_left h1 (by positivity)
    have k : (sin X * R) ^ 2 ≤ 1 := by
      have a := pow_le_pow_left₀ s0 s1 2
      have b : sin X ^ 2 * (R ^ 2 * D) ≤ D := by
        calc sin X ^ 2 * (R ^ 2 * D) ≤ sin X ^ 2 * N := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)
          _ ≤ D := h1
      rw [mul_pow]
      have : (sin X ^ 2 * R ^ 2) * D ≤ 1 * D := by linarith
      exact le_of_mul_le_mul_right this dr
    have k1 : sin X * R ≤ 1 := by nlinarith
    have : arccos (cos (π / 2 + X)) ≤ arccos (-1 / R) := by
      refine arccos_le_arccos ?_
      rw [add_comm, cos_add_pi_div_two, div_le_iff₀ R0]; linarith
    rwa [arccos_cos (by linarith) (by linarith)] at this
  · -- `1/R ≤ sin Y`
    have s1 : Y - Y ^ 3 / 6 ≤ sin Y := by
      rcases Y0.eq_or_lt with h | h
      · rw [← h]; simp
      · linarith [sin_gt_sub_cube h]
    have p0 : 0 ≤ Y - Y ^ 3 / 6 := by nlinarith [mul_nonneg Y0 (sub_nonneg.2 Y1), mul_nonneg (mul_nonneg Y0 Y0) (sub_nonneg.2 Y1)]
    have sub : y ^ 3 ≤ 6 * y * U ^ 2 := by
      have : y ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hy 2
      calc y ^ 3 = y * y ^ 2 := by ring
        _ ≤ y * U ^ 2 := Nat.mul_le_mul_left _ this
        _ ≤ 6 * y * U ^ 2 := by nlinarith [Nat.zero_le (y * U ^ 2)]
    have h2 : (((6 * U ^ 3) ^ 2 * D' : ℕ) : ℝ) ≤ ((6 * y * U ^ 2 - y ^ 3) ^ 2 * N' : ℕ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow (6 * y * U ^ 2 - y ^ 3), Nat.cast_sub sub] at h2
    push_cast at h2
    rw [ey, show 6 * (Y * U) * U ^ 2 - (Y * U) ^ 3 = (6 * U ^ 3) * (Y - Y ^ 3 / 6) by ring, mul_pow (6 * (U : ℝ) ^ 3), mul_assoc ((6 * (U : ℝ) ^ 3) ^ 2)] at h2
    have h2 := le_of_mul_le_mul_left h2 (by positivity)
    have k : 1 ≤ ((Y - Y ^ 3 / 6) * R) ^ 2 := by
      have b : (D' : ℝ) ≤ (Y - Y ^ 3 / 6) ^ 2 * (R ^ 2 * D') := h2.trans (mul_le_mul_of_nonneg_left hN' (sq_nonneg _))
      rw [mul_pow]
      have : 1 * (D' : ℝ) ≤ ((Y - Y ^ 3 / 6) ^ 2 * R ^ 2) * D' := by linarith
      exact le_of_mul_le_mul_right this dr'
    have k1 : 1 ≤ (Y - Y ^ 3 / 6) * R := by
      by_contra hh
      have := pow_lt_one₀ (mul_nonneg p0 R0.le) (not_le.1 hh) two_ne_zero
      linarith
    have : arccos (-1 / R) ≤ arccos (cos (π / 2 + Y)) := by
      refine arccos_le_arccos ?_
      rw [add_comm, cos_add_pi_div_two, le_div_iff₀ R0]
      have := mul_le_mul_of_nonneg_right s1 R0.le
      linarith
    rwa [arccos_cos (by linarith) (by linarith)] at this

theorem opp_le {k n K B : ℕ} {R g : ℝ} (h : OppShare k n R g) (h1 : Fits n R g → K ≤ n) (h2 : ¬Fits n R (g + 2 * π)) (_ : n ≤ 2 * B) :
    k ≤ bif Nat.ble K n then 1 else 0 := by
  rcases h with rfl | ⟨a, b⟩
  · exact Nat.zero_le _
  · rw [Nat.ble_eq_true_of_le (h1 a), Bool.cond_true]
    exact (b.resolve_right h2).le

theorem opp_mono {K n n' : ℕ} (h : n ≤ n') : (bif Nat.ble K n then 1 else 0) ≤ bif Nat.ble K n' then 1 else 0 := by
  by_cases hk : K ≤ n
  · rw [Nat.ble_eq_true_of_le hk, Nat.ble_eq_true_of_le (hk.trans h)]
  · rw [Bool.eq_false_iff.2 fun e => hk (Nat.le_of_ble_eq_true e)]; exact Nat.zero_le _

theorem eq_le {k p q m P Q M K W : ℕ} {L R g : ℝ} (h : EqShare k p q m L R g) (h1 : ∀ n, Fits n R (π + g) → K ≤ n) (h2 : ∀ n, Fits n L g → W ≤ n)
    (hp : p ≤ P) (hq : q ≤ Q) (hm : m ≤ M) : k ≤ mn Q (mn (P + M + 1 - K) (P + 1 - W)) := by
  rw [mn_eq, mn_eq]
  rcases h with rfl | ⟨a, b, c, d⟩
  · exact Nat.zero_le _
  · have := h1 _ d
    have := h2 _ c
    omega

/-- **Soundness for two roots.** -/
theorem share_sound {B l u l' u' : ℕ} {t : Thr} {h h' : ℝ} (ok : thrOK B l u l' u' t = true) (hl : (l : ℝ) ≤ 1000 * h) (hu : 1000 * h ≤ u) (hl' : (l' : ℝ) ≤ 1000 * h') (hu' : 1000 * h' ≤ u')
    {k p q p' q' P Q P' Q' M M' : ℕ} (hs : PairShare k p q p' q' h h') (hp : p ≤ P) (hq : q ≤ Q) (hp' : p' ≤ P') (hq' : q' ≤ Q') (hm : p + q ≤ M) (hm' : p' + q' ≤ M')
    (b1 : p + q ≤ B) (b2 : p' + q' ≤ B) : k ≤ share t P Q P' Q' M M' := by
  simp only [thrOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨x1, y1⟩, l0⟩, l0'⟩, l1⟩, l1'⟩, u1⟩, u1'⟩, cx⟩, cy⟩, t0⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, s0⟩, s1⟩, s2⟩, s3⟩ := ok
  have x1 := Nat.le_of_ble_eq_true x1
  have y1 := Nat.le_of_ble_eq_true y1
  have l0 := lt_of_blt l0
  have l0' := lt_of_blt l0'
  have u1 := Nat.le_of_ble_eq_true u1
  have u1' := Nat.le_of_ble_eq_true u1'
  have cx := Nat.le_of_ble_eq_true cx
  have cy := Nat.le_of_ble_eq_true cy
  have lr : (0 : ℝ) < l := by exact_mod_cast l0
  have lr' : (0 : ℝ) < l' := by exact_mod_cast l0'
  have ur : (u : ℝ) ≤ 1000 := by exact_mod_cast u1
  have ur' : (u' : ℝ) ≤ 1000 := by exact_mod_cast u1'
  have h0 : 0 < h := by linarith
  have h0' : 0 < h' := by linarith
  have a1 := len_sq_le l0 hl (by linarith)
  have a2 := len_sq_le l0' hl' (by linarith)
  have b1' := le_len_sq h0 hu u1
  have b2' := le_len_sq h0' hu' u1'
  have L0 : 0 ≤ len h := sqrt_nonneg _
  have L0' : 0 ≤ len h' := sqrt_nonneg _
  have uu : 0 < u * u' := by
    have : (0 : ℝ) < u := by linarith
    have : (0 : ℝ) < u' := by linarith
    exact Nat.mul_pos (by exact_mod_cast ‹(0 : ℝ) < u›) (by exact_mod_cast ‹(0 : ℝ) < u'›)
  have hN : (len h * len h') ^ 2 * (l * l' : ℕ) ≤ ((1000 - l) * (1000 - l') : ℕ) := by
    push_cast
    calc _ = (len h ^ 2 * l) * (len h' ^ 2 * l') := by ring
      _ ≤ _ := mul_le_mul a1 a2 (by positivity) (Nat.cast_nonneg _)
  have hN' : (((1000 - u) * (1000 - u') : ℕ) : ℝ) ≤ (len h * len h') ^ 2 * (u * u' : ℕ) := by
    push_cast
    calc _ ≤ (len h ^ 2 * u) * (len h' ^ 2 * u') := mul_le_mul b1' b2' (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have R0 : 0 < len h * len h' := by
    refine lt_of_le_of_ne (mul_nonneg L0 L0') fun e => ?_
    rw [← e] at hN'
    have z : ((1000 - u) * (1000 - u')) = 0 := by
      have : (((1000 - u) * (1000 - u') : ℕ) : ℝ) ≤ 0 := by simpa using hN'
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    rw [z, mul_zero] at cy
    have := Nat.mul_pos (by norm_num : 0 < (6 * 100000 ^ 3) ^ 2) uu
    omega
  obtain ⟨g1, g2⟩ := gap_bounds (by norm_num) R0 x1 y1 (Nat.mul_pos l0 l0') hN hN' cx cy uu
  have pg := pi_gt_d6
  have ga : gap h h' = arccos (-1 / (len h * len h')) := rfl
  rw [← ga] at g1 g2
  have ll := Nat.mul_pos l0 l0'
  have x0 : (0 : ℝ) ≤ t.x := Nat.cast_nonneg _
  have yr : (t.y : ℝ) ≤ 100000 := by exact_mod_cast y1
  have e1 : ((157079 + t.x : ℕ) : ℝ) / 100000 ≤ gap h h' := by push_cast; linarith
  have e2 : ((471238 - t.y : ℕ) : ℝ) / 100000 ≤ 2 * π - gap h h' := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have e3 : ((471238 + t.x : ℕ) : ℝ) / 100000 ≤ π + gap h h' := by push_cast; linarith
  have e4 : ((785398 - t.y : ℕ) : ℝ) / 100000 ≤ π + (2 * π - gap h h') := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have e5 : ((785398 + t.x : ℕ) : ℝ) / 100000 ≤ gap h h' + 2 * π := by push_cast; linarith
  have e6 : ((1099557 - t.y : ℕ) : ℝ) / 100000 ≤ 2 * π - gap h h' + 2 * π := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have g0 : 0 < gap h h' := by linarith
  have g0' : 0 < 2 * π - gap h h' := by linarith
  obtain ⟨k1, k2, k3, k4, k5, k6, hk, c1, c2, c3, c4, c5, c6⟩ := hs
  have no : ∀ {n σ s}, short ((1000 - l) * (1000 - l')) (l * l') s (2 * B) = true → n ≤ 2 * B → (s : ℕ) / (100000 : ℝ) ≤ σ → 0 < σ → ¬Fits n (len h * len h') σ :=
    fun hs hn he s0 hf => short_sound hs ll hN he (hf.mono hn R0.le s0)
  have r1 := opp_le (B := B) c1 (needs_sound t0 ll R0.le hN e1 g0) (no t4 (by omega) e5 (by linarith)) (by omega)
  have r2 := opp_le (B := B) c2 (needs_sound t1 ll R0.le hN e2 g0') (no t5 (by omega) e6 (by linarith)) (by omega)
  have r1 := r1.trans (opp_mono (add_le_add hp hq'))
  have r2 := r2.trans (opp_mono (add_le_add hq hp'))
  have r3 := eq_le c3 (fun n => needs_sound t2 ll R0.le hN e3 (by linarith)) (fun n => needs_sound s0 l0 L0 a1 e1 g0) hp hp' hm'
  have r4 := eq_le c4 (fun n => needs_sound t2 ll R0.le hN e3 (by linarith)) (fun n => needs_sound s1 l0' L0' a2 e1 g0) hq' hq hm
  have r5 := eq_le c5 (fun n => needs_sound t3 ll R0.le hN e4 (by linarith)) (fun n => needs_sound s2 l0' L0' a2 e2 g0') hp' hp hm
  have r6 := eq_le c6 (fun n => needs_sound t3 ll R0.le hN e4 (by linarith)) (fun n => needs_sound s3 l0 L0 a1 e2 g0') hq hq' hm'
  unfold share
  omega

/-! ### The numbers of records in one box -/

/-- Maximum of two numbers, for the kernel. -/
def mx (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, max_eq_right h]
  · rw [Bool.eq_false_iff.2 fun e => h (Nat.le_of_ble_eq_true e), Bool.cond_false, max_eq_left (by omega)]

/-- Lower and upper bounds for the six numbers of records. -/
structure Cnt where
  (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : ℕ)

/-- `p 0, q 0, p 1, q 1, p 2, q 2` lie between the bounds. -/
def Cnt.Has (s : Cnt) (p q p' q' p'' q'' : ℕ) : Prop :=
  (s.a0 ≤ p ∧ p ≤ s.b0) ∧ (s.a1 ≤ q ∧ q ≤ s.b1) ∧ (s.a2 ≤ p' ∧ p' ≤ s.b2) ∧ (s.a3 ≤ q' ∧ q' ≤ s.b3) ∧ (s.a4 ≤ p'' ∧ p'' ≤ s.b4) ∧ (s.a5 ≤ q'' ∧ q'' ≤ s.b5)

/-- The numbers of records in these bounds are impossible; `m, m', m''` are lower bounds for the three sums. -/
def closed (B m m' m'' : ℕ) (t t' t'' : Thr) (s : Cnt) : Bool :=
  let l := mx m (s.a0 + s.a1)
  let l' := mx m' (s.a2 + s.a3)
  let l'' := mx m'' (s.a4 + s.a5)
  let M := mn B (s.b0 + s.b1)
  let M' := mn B (s.b2 + s.b3)
  let M'' := mn B (s.b4 + s.b5)
  Nat.blt M l || (Nat.blt M' l' || (Nat.blt M'' l'' ||
    (let u := share t s.b0 s.b1 s.b2 s.b3 M M'
     let u' := share t' s.b2 s.b3 s.b4 s.b5 M' M''
     let u'' := share t'' s.b4 s.b5 s.b0 s.b1 M'' M
     Nat.blt (B + u) (l + l') || (Nat.blt (B + u') (l' + l'') || (Nat.blt (B + u'') (l'' + l) || Nat.blt (B + (u + u' + u'')) (l + l' + l''))))))

/-- Cut the interval of number `i` after `c`: the lower and the upper part. -/
def Cnt.low (s : Cnt) (i c : ℕ) : Cnt := match i with
  | 0 => { s with b0 := c } | 1 => { s with b1 := c } | 2 => { s with b2 := c } | 3 => { s with b3 := c } | 4 => { s with b4 := c } | _ => { s with b5 := c }
def Cnt.high (s : Cnt) (i c : ℕ) : Cnt := match i with
  | 0 => { s with a0 := c + 1 } | 1 => { s with a1 := c + 1 } | 2 => { s with a2 := c + 1 } | 3 => { s with a3 := c + 1 } | 4 => { s with a4 := c + 1 } | _ => { s with a5 := c + 1 }

/-- Follow the cuts that are encoded in the digits of `code` (base 128, digit `16 i + c + 1`), in preorder; the result is the rest of the code. -/
def run (f : Cnt → Bool) : ℕ → ℕ → Cnt → Option ℕ
  | 0, _, _ => none
  | n + 1, code, s => bif f s then some code else
      match run f n (code / 128) (s.low ((code % 128 - 1) / 16) ((code % 128 - 1) % 16)) with
      | none => none
      | some code' => run f n code' (s.high ((code % 128 - 1) / 16) ((code % 128 - 1) % 16))

theorem run_sound {f : Cnt → Bool} {p q p' q' p'' q'' : ℕ} (hf : ∀ s : Cnt, s.Has p q p' q' p'' q'' → f s = false) :
    ∀ n code s, s.Has p q p' q' p'' q'' → run f n code s = none := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro code s hs
    rw [run, hf s hs, Bool.cond_false]
    generalize (code % 128 - 1) / 16 = i
    generalize (code % 128 - 1) % 16 = c
    have : (s.low i c).Has p q p' q' p'' q'' ∨ (s.high i c).Has p q p' q' p'' q'' := by
      unfold Cnt.Has at *
      unfold Cnt.low Cnt.high
      split <;> simp only <;> omega
    rcases this with h | h
    · rw [ih _ _ h]
    · split
      · rfl
      · exact ih _ _ h

theorem closed_sound {B m m' m'' : ℕ} {t t' t'' : Thr} {p q p' q' p'' q'' u u' u'' : ℕ}
    (h1 : ∀ P Q P' Q' M M', p ≤ P → q ≤ Q → p' ≤ P' → q' ≤ Q' → p + q ≤ M → p' + q' ≤ M' → u ≤ share t P Q P' Q' M M')
    (h2 : ∀ P Q P' Q' M M', p' ≤ P → q' ≤ Q → p'' ≤ P' → q'' ≤ Q' → p' + q' ≤ M → p'' + q'' ≤ M' → u' ≤ share t' P Q P' Q' M M')
    (h3 : ∀ P Q P' Q' M M', p'' ≤ P → q'' ≤ Q → p ≤ P' → q ≤ Q' → p'' + q'' ≤ M → p + q ≤ M' → u'' ≤ share t'' P Q P' Q' M M')
    (b1 : p + q ≤ B) (b2 : p' + q' ≤ B) (b3 : p'' + q'' ≤ B) (m1 : m ≤ p + q) (m2 : m' ≤ p' + q') (m3 : m'' ≤ p'' + q'')
    (c1 : p + q + (p' + q') ≤ B + u) (c2 : p' + q' + (p'' + q'') ≤ B + u') (c3 : p'' + q'' + (p + q) ≤ B + u'') (c4 : p + q + (p' + q') + (p'' + q'') ≤ B + (u + u' + u''))
    (s : Cnt) (hs : s.Has p q p' q' p'' q'') : closed B m m' m'' t t' t'' s = false := by
  unfold Cnt.Has at hs
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := hs
  have M1 : p + q ≤ mn B (s.b0 + s.b1) := by rw [mn_eq]; omega
  have M2 : p' + q' ≤ mn B (s.b2 + s.b3) := by rw [mn_eq]; omega
  have M3 : p'' + q'' ≤ mn B (s.b4 + s.b5) := by rw [mn_eq]; omega
  have r1 := h1 s.b0 s.b1 s.b2 s.b3 _ _ (by omega) (by omega) (by omega) (by omega) M1 M2
  have r2 := h2 s.b2 s.b3 s.b4 s.b5 _ _ (by omega) (by omega) (by omega) (by omega) M2 M3
  have r3 := h3 s.b4 s.b5 s.b0 s.b1 _ _ (by omega) (by omega) (by omega) (by omega) M3 M1
  have L1 : mx m (s.a0 + s.a1) ≤ p + q := by rw [mx_eq]; omega
  have L2 : mx m' (s.a2 + s.a3) ≤ p' + q' := by rw [mx_eq]; omega
  have L3 : mx m'' (s.a4 + s.a5) ≤ p'' + q'' := by rw [mx_eq]; omega
  unfold closed
  simp only [Bool.or_eq_false_iff]
  have nb : ∀ {a b : ℕ}, b ≤ a → Nat.blt a b = false := fun h => Bool.eq_false_iff.2 fun e => absurd (lt_of_blt e) (by omega)
  refine ⟨nb (by omega), nb (by omega), nb (by omega), nb (by omega), nb (by omega), nb (by omega), nb (by omega)⟩

/-! ### Boxes of squared overlaps -/

/-- The certificate. -/
inductive Cert
  | empty
  /-- the largest squared overlap needs more than `B` records -/
  | high
  /-- cut the interval of the squared overlap `i` at `c/1000` -/
  | cut (i c : ℕ) (x y : Cert)
  /-- inside the box number `i` of a list of boxes that are settled -/
  | known (i : ℕ)
  /-- lower bounds for the three numbers of records, the numbers for the three pairs, the code of the cuts -/
  | leaf (m m' m'' : ℕ) (t t' t'' : Thr) (code : ℕ)

/-- Bounds, in thousandths, for the three squared overlaps. -/
structure Box where
  (l0 u0 l1 u1 l2 u2 : ℕ)

/-- Use that the sum is one, and that the squared overlaps decrease. -/
def Box.tight (b : Box) : Box :=
  let l0 := mx b.l0 (1000 - b.u1 - b.u2)
  let l1 := mx b.l1 (1000 - b.u2 - b.u0)
  let l2 := mx b.l2 (1000 - b.u0 - b.u1)
  let u0 := mn b.u0 (1000 - l1 - l2)
  let u1 := mn b.u1 (1000 - l2 - l0)
  let u2 := mn b.u2 (1000 - l0 - l1)
  let l1 := mx l1 l2
  let u1 := mn u1 u0
  ⟨mx l0 l1, u0, l1, u1, l2, mn u2 u1⟩

/-- The same four times. -/
def Box.norm (b : Box) : Box := b.tight.tight.tight.tight

/-- The squared overlap at least `l/1000` needs at least `m` records. -/
def least (l m : ℕ) : Bool := Nat.blt 0 l && Nat.ble l 1000 && needs ((1000 - l) ^ 2) (l ^ 2) 314159 (m + 1)

/-- `b` lies in `c`. -/
def Box.sub (b c : Box) : Bool := Nat.ble c.l0 b.l0 && Nat.ble b.u0 c.u0 && Nat.ble c.l1 b.l1 && Nat.ble b.u1 c.u1 && Nat.ble c.l2 b.l2 && Nat.ble b.u2 c.u2

/-- Test of a certificate for the box `b`; `L` is a list of boxes that are settled already. -/
def Cert.ok (B : ℕ) (L : List Box) : Cert → Box → Bool
  | .empty, b => Nat.blt b.u0 b.l0 || Nat.blt b.u1 b.l1 || Nat.blt b.u2 b.l2 || Nat.blt (b.u0 + b.u1 + b.u2) 1000 || Nat.blt 1000 (b.l0 + b.l1 + b.l2)
  | .high, b => least b.l0 (B + 1)
  | .cut i c x y, b => match i with
    | 0 => x.ok B L (Box.norm ({ b with u0 := c })) && y.ok B L (Box.norm ({ b with l0 := c }))
    | 1 => x.ok B L (Box.norm ({ b with u1 := c })) && y.ok B L (Box.norm ({ b with l1 := c }))
    | _ => x.ok B L (Box.norm ({ b with u2 := c })) && y.ok B L (Box.norm ({ b with l2 := c }))
  | .known i, b => match L[i]? with
    | none => false
    | some c => b.sub c
  | .leaf m m' m'' t t' t'' code, b =>
    least b.l0 m && least b.l1 m' && least b.l2 m'' && thrOK B b.l0 b.u0 b.l1 b.u1 t && thrOK B b.l1 b.u1 b.l2 b.u2 t' && thrOK B b.l2 b.u2 b.l0 b.u0 t'' &&
      (run (closed B m m' m'' t t' t'') 60 code ⟨0, B, 0, B, 0, B, 0, B, 0, B, 0, B⟩).isSome

/-- The three numbers lie in the box. -/
def Box.Has (b : Box) (x y z : ℝ) : Prop :=
  ((b.l0 : ℝ) ≤ 1000 * x ∧ 1000 * x ≤ b.u0) ∧ ((b.l1 : ℝ) ≤ 1000 * y ∧ 1000 * y ≤ b.u1) ∧ ((b.l2 : ℝ) ≤ 1000 * z ∧ 1000 * z ≤ b.u2)

theorem cast_mx_le {a b : ℕ} {x : ℝ} (h : (a : ℝ) ≤ x) (h' : (b : ℝ) ≤ x) : (mx a b : ℝ) ≤ x := by rw [mx_eq]; push_cast; exact max_le h h'
theorem le_cast_mn {a b : ℕ} {x : ℝ} (h : x ≤ a) (h' : x ≤ b) : x ≤ (mn a b : ℝ) := by rw [mn_eq]; push_cast; exact le_min h h'
theorem sub_cast_le {a b : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h : (1000 : ℝ) - a - b ≤ x) : ((1000 - a - b : ℕ) : ℝ) ≤ x := by
  by_cases h' : a + b ≤ 1000
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; exact_mod_cast h
  · rw [show 1000 - a - b = 0 by omega]; simpa using h0
theorem le_sub_cast {a b : ℕ} {x : ℝ} (h : x ≤ (1000 : ℝ) - a - b) (h0 : 0 ≤ x) : x ≤ ((1000 - a - b : ℕ) : ℝ) := by
  have : ((a + b : ℕ) : ℝ) ≤ (1000 : ℕ) := by push_cast; linarith
  have : a + b ≤ 1000 := by exact_mod_cast this
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; exact_mod_cast h

theorem Box.tight_has {b : Box} {x y z : ℝ} (h : b.Has x y z) (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (o1 : y ≤ x) (o2 : z ≤ y) (s : x + y + z = 1) : b.tight.Has x y z := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := h
  have a0 : (mx b.l0 (1000 - b.u1 - b.u2) : ℝ) ≤ 1000 * x := cast_mx_le h1 (sub_cast_le (by linarith) (by linarith))
  have a1 : (mx b.l1 (1000 - b.u2 - b.u0) : ℝ) ≤ 1000 * y := cast_mx_le h3 (sub_cast_le (by linarith) (by linarith))
  have a2 : (mx b.l2 (1000 - b.u0 - b.u1) : ℝ) ≤ 1000 * z := cast_mx_le h5 (sub_cast_le (by linarith) (by linarith))
  have c0 := le_cast_mn h2 (le_sub_cast (a := (mx b.l1 (1000 - b.u2 - b.u0))) (b := (mx b.l2 (1000 - b.u0 - b.u1))) (x := 1000 * x) (by linarith) (by linarith))
  have c1 := le_cast_mn h4 (le_sub_cast (a := (mx b.l2 (1000 - b.u0 - b.u1))) (b := (mx b.l0 (1000 - b.u1 - b.u2))) (x := 1000 * y) (by linarith) (by linarith))
  have c2 := le_cast_mn h6 (le_sub_cast (a := (mx b.l0 (1000 - b.u1 - b.u2))) (b := (mx b.l1 (1000 - b.u2 - b.u0))) (x := 1000 * z) (by linarith) (by linarith))
  have d1 := cast_mx_le a1 (a2.trans (by linarith : 1000 * z ≤ 1000 * y))
  have d2 := le_cast_mn c1 ((by linarith : 1000 * y ≤ 1000 * x).trans c0)
  exact ⟨⟨cast_mx_le a0 (d1.trans (by linarith)), c0⟩, ⟨d1, d2⟩, ⟨a2, le_cast_mn c2 ((by linarith : 1000 * z ≤ 1000 * y).trans d2)⟩⟩

theorem least_sound {l m n : ℕ} {h : ℝ} (ok : least l m = true) (hl : (l : ℝ) ≤ 1000 * h) (h1 : h < 1) (n2 : 2 ≤ n) (hb : h ≤ bound n) : m ≤ n := by
  rw [least, Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨l0, l1⟩, ok⟩ := ok
  have l0 := lt_of_blt l0
  have lr : (0 : ℝ) < l := by exact_mod_cast l0
  have h0 : 0 < h := by linarith
  have pp := p_pos n2
  have a := len_sq_le l0 hl h1.le
  have L0 : 0 ≤ len h ^ 2 := sq_nonneg _
  have pg := pi_gt_d6
  suffices Fits (n + 1) (len h ^ 2) π by
    have := needs_sound ok (Nat.pow_pos l0) L0 (by
      push_cast
      calc (len h ^ 2) ^ 2 * (l : ℝ) ^ 2 = (len h ^ 2 * l) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) a 2) (by norm_num; linarith) pi_pos this
    omega
  refine ⟨by omega, by push_cast; exact angle_small n2, ?_⟩
  have e : OneFullTriple.p n = cos (π / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by unfold OneFullTriple.p; push_cast; rfl
  rw [← e, len_sq h0 h1.le]
  rw [bound, le_div_iff₀ (by linarith)] at hb
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul, le_sub_iff_add_le, le_div_iff₀ h0]
  linarith

/-- **Soundness of the checker.** -/
theorem Cert.sound {B : ℕ} {h : Fin 3 → ℝ} {p q u : Fin 3 → ℕ} (h0 : ∀ i, 0 < h i) (o1 : h 1 ≤ h 0) (o2 : h 2 ≤ h 1) (s : h 0 + h 1 + h 2 = 1)
    (hb : ∀ i, 2 ≤ p i + q i ∧ h i ≤ bound (p i + q i)) (hB : ∀ i, p i + q i ≤ B)
    (hu : ∀ i, PairShare (u i) (p i) (q i) (p (i + 1)) (q (i + 1)) (h i) (h (i + 1)))
    (h2 : ∀ i, p i + q i + (p (i + 1) + q (i + 1)) ≤ B + u i) (h3 : p 0 + q 0 + (p 1 + q 1) + (p 2 + q 2) ≤ B + (u 0 + u 1 + u 2)) :
    ∀ (L : List Box), (∀ b ∈ L, ¬b.Has (h 0) (h 1) (h 2)) → ∀ (c : Cert) (b : Box), b.Has (h 0) (h 1) (h 2) → c.ok B L b = false := by
  have z0 := h0 0
  have z1 := h0 1
  have z2 := h0 2
  have ti : ∀ {b : Box}, b.Has (h 0) (h 1) (h 2) → b.norm.Has (h 0) (h 1) (h 2) := fun hb =>
    have T : ∀ {b : Box}, b.Has (h 0) (h 1) (h 2) → b.tight.Has (h 0) (h 1) (h 2) := fun hb => Box.tight_has hb z0 z1 z2 o1 o2 s
    T (T (T (T hb)))
  intro L hL c
  induction c with
  | empty =>
    rintro b ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
    have nb : ∀ {a b : ℕ}, b ≤ a → Nat.blt a b = false := fun h => Bool.eq_false_iff.2 fun e => absurd (lt_of_blt e) (by omega)
    simp only [Cert.ok, Bool.or_eq_false_iff]
    refine ⟨⟨⟨⟨nb ?_, nb ?_⟩, nb ?_⟩, nb ?_⟩, nb ?_⟩
    · exact_mod_cast h1.trans h2
    · exact_mod_cast h3.trans h4
    · exact_mod_cast h5.trans h6
    · have : ((1000 : ℕ) : ℝ) ≤ (b.u0 + b.u1 + b.u2 : ℕ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((b.l0 + b.l1 + b.l2 : ℕ) : ℝ) ≤ (1000 : ℕ) := by push_cast; linarith
      exact_mod_cast this
  | high =>
    rintro b ⟨h1, -⟩
    rw [Bool.eq_false_iff]
    intro ok
    have := least_sound ok h1.1 (by linarith) (hb 0).1 (hb 0).2
    have := hB 0
    omega
  | cut i c x y hx hy =>
    rintro b ⟨h1, h2, h3⟩
    unfold Cert.ok
    split <;> rw [Bool.and_eq_false_iff]
    · rcases le_total (1000 * h 0) c with h | h
      · exact Or.inl (hx _ (ti ⟨⟨h1.1, h⟩, h2, h3⟩))
      · exact Or.inr (hy _ (ti ⟨⟨h, h1.2⟩, h2, h3⟩))
    · rcases le_total (1000 * h 1) c with h | h
      · exact Or.inl (hx _ (ti ⟨h1, ⟨h2.1, h⟩, h3⟩))
      · exact Or.inr (hy _ (ti ⟨h1, ⟨h, h2.2⟩, h3⟩))
    · rcases le_total (1000 * h 2) c with h | h
      · exact Or.inl (hx _ (ti ⟨h1, h2, ⟨h3.1, h⟩⟩))
      · exact Or.inr (hy _ (ti ⟨h1, h2, ⟨h, h3.2⟩⟩))
  | known i =>
    rintro b ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
    rw [Bool.eq_false_iff]
    intro ok
    unfold Cert.ok at ok
    split at ok
    · exact absurd ok (by simp)
    · rename_i c hc
      simp only [Box.sub, Bool.and_eq_true] at ok
      obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := ok
      have le : ∀ {a b : ℕ}, Nat.ble a b = true → (a : ℝ) ≤ b := fun h => by exact_mod_cast Nat.le_of_ble_eq_true h
      exact hL c (List.mem_of_getElem? hc) ⟨⟨(le a1).trans h1, h2.trans (le a2)⟩, ⟨(le a3).trans h3, h4.trans (le a4)⟩, ⟨(le a5).trans h5, h6.trans (le a6)⟩⟩
  | leaf m m' m'' t t' t'' code =>
    rintro b ⟨h1, h2', h3'⟩
    rw [Bool.eq_false_iff]
    intro ok
    simp only [Cert.ok, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, t0⟩, t1⟩, t2⟩, r⟩ := ok
    have l0 := least_sound g0 h1.1 (by linarith) (hb 0).1 (hb 0).2
    have l1 := least_sound g1 h2'.1 (by linarith) (hb 1).1 (hb 1).2
    have l2 := least_sound g2 h3'.1 (by linarith) (hb 2).1 (hb 2).2
    have no := run_sound (f := closed B m m' m'' t t' t'') (p := p 0) (q := q 0) (p' := p 1) (q' := q 1) (p'' := p 2) (q'' := q 2)
      (closed_sound (u := u 0) (u' := u 1) (u'' := u 2)
        (fun P Q P' Q' M M' a1 a2 a3 a4 a5 a6 => share_sound t0 h1.1 h1.2 h2'.1 h2'.2 (hu 0) a1 a2 a3 a4 a5 a6 (hB 0) (hB 1))
        (fun P Q P' Q' M M' a1 a2 a3 a4 a5 a6 => share_sound t1 h2'.1 h2'.2 h3'.1 h3'.2 (hu 1) a1 a2 a3 a4 a5 a6 (hB 1) (hB 2))
        (fun P Q P' Q' M M' a1 a2 a3 a4 a5 a6 => share_sound t2 h3'.1 h3'.2 h1.1 h1.2 (hu 2) a1 a2 a3 a4 a5 a6 (hB 2) (hB 0))
        (hB 0) (hB 1) (hB 2) l0 l1 l2 (h2 0) (h2 1) (h2 2) h3)
      60 code ⟨0, B, 0, B, 0, B, 0, B, 0, B, 0, B⟩ (by
        have := hB 0; have := hB 1; have := hB 2
        unfold Cnt.Has; simp only; omega)
    rw [no] at r
    exact absurd r (by simp)

/-- **Valid certificates prove the finite check**: `L` is a list of boxes, each with a certificate of its own, and `c` a certificate for the whole region that uses them. -/
theorem Cert.finiteCheck {B : ℕ} (L : List Box) (hL : ∀ b ∈ L, ∃ c : Cert, c.ok B [] b = true) (c : Cert) (h : c.ok B L ⟨0, 1000, 0, 1000, 0, 1000⟩ = true) : FiniteCheck B := by
  intro x p q u h0 o1 o2 s hb hB hu h2 h3
  have z0 := h0 0
  have z1 := h0 1
  have z2 := h0 2
  have S := Cert.sound h0 o1 o2 s hb hB hu h2 h3
  have := S L (fun b hb' has => by
    obtain ⟨c, hc⟩ := hL b hb'
    rw [S [] (by simp) c b has] at hc
    exact absurd hc (by simp)) c ⟨0, 1000, 0, 1000, 0, 1000⟩
    ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  rw [this] at h
  exact absurd h (by simp)

end AngularRecords
