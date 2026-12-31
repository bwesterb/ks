import AveragedFrames.CellsM
import AveragedFrames.CellsH
import AveragedFrames.Legendre

/-!
# The lists of the table and the Legendre polynomials; the coefficient of a cap

`leg_eq`: `leg m` is `4ᵐ P_{2m}` in the square.  `int_L`: `(2n+3) ∫ P_{n+1} = P_{n+2} - P_n`.  `kap m = (4m+1) ∫_{1/√2}^1 P_{2m}`; `kap_eq`: `√2 · kap m = del m / 8ᵐ`.
`WL_eq`, `LL_eq`, `KL_eq`: the three polynomials of section 5.
-/

open Polynomial

namespace AveragedFrames

open OverlapIslands

lemma leg_eq : ∀ m : ℕ, m ≤ 21 → ∀ s : ℝ, L (2 * m) s = pe (leg m) (s ^ 2) / 4 ^ m ∧ L (2 * m + 1) s = s * pe (lgo m) (s ^ 2) / 4 ^ m := by
  intro m
  induction m with
  | zero =>
    intro _ s
    have a : leg 0 = [1] := by decide
    have b : lgo 0 = [1] := by decide
    simp [a, b]
  | succ m ih =>
    intro hm s
    obtain ⟨h0, h1⟩ := ih (by omega) s
    obtain ⟨k0, k1⟩ := leg_link m (by omega)
    have k0 := congrArg (fun l => pe l (s ^ 2)) k0
    have k1 := congrArg (fun l => pe l (s ^ 2)) k1
    simp only [sm_pe, add_pe, pe_cons] at k0 k1
    push_cast at k0 k1
    have r0 := L_rec (2 * m) s
    have r1 := L_rec (2 * m + 1) s
    push_cast at r0 r1
    have e0 : L (2 * (m + 1)) s = pe (leg (m + 1)) (s ^ 2) / 4 ^ (m + 1) := by
      have p : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      refine mul_left_cancel₀ p ?_
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, r0, h0, h1]
      rw [pow_succ (4 : ℝ) m]
      linear_combination -(((4 : ℝ) ^ m)⁻¹ / 4) * k0
    refine ⟨e0, ?_⟩
    have p : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    refine mul_left_cancel₀ p ?_
    have r1 : (2 * (m : ℝ) + 3) * L (2 * m + 1 + 2) s = (4 * m + 5) * (s * L (2 * m + 1 + 1) s) - (2 * m + 2) * L (2 * m + 1) s := by linarith
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, r1, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, e0, h1]
    rw [pow_succ (4 : ℝ) m]
    linear_combination -(s * ((4 : ℝ) ^ m)⁻¹ / 4) * k1

/-! ### The integral of a Legendre polynomial -/

/-- The derivative of `P_n`. -/
noncomputable def dL (n : ℕ) (x : ℝ) : ℝ := (derivative (lp n)).eval x

lemma dL_rec (n : ℕ) (x : ℝ) : ((n : ℝ) + 2) * dL (n + 2) x = (2 * n + 3) * (L (n + 1) x + x * dL (n + 1) x) - (n + 1) * dL n x := by
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [dL, L]
  rw [lp]
  simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, eval_mul, eval_C, eval_sub, eval_X, eval_add, zero_mul, zero_add, one_mul]
  field_simp

lemma dL_two (n : ℕ) (x : ℝ) : dL (n + 1) x = x * dL n x + (n + 1) * L n x ∧ x * dL (n + 1) x = dL n x + (n + 1) * L (n + 1) x := by
  induction n with
  | zero => simp [dL, lp]
  | succ n ih =>
    obtain ⟨a, b⟩ := ih
    have p : (n : ℝ) + 2 ≠ 0 := by positivity
    have r := dL_rec n x
    have r' := L_rec n x
    have a' : dL (n + 2) x = x * dL (n + 1) x + (n + 2) * L (n + 1) x := by
      refine mul_left_cancel₀ p ?_
      linear_combination r + (n + 1) * b
    push_cast
    refine ⟨by rw [show n + 1 + 1 = n + 2 from rfl, a']; ring, ?_⟩
    rw [show n + 1 + 1 = n + 2 from rfl, a']
    linear_combination x * b - a - r'

lemma dL_diff (n : ℕ) (x : ℝ) : dL (n + 2) x - dL n x = (2 * n + 3) * L (n + 1) x := by
  have a := (dL_two (n + 1) x).1
  have b := (dL_two n x).2
  push_cast at a
  rw [show n + 1 + 1 = n + 2 from rfl] at a
  linear_combination a + b

lemma int_L (n : ℕ) (c : ℝ) : (2 * n + 3) * ∫ t in c..1, L (n + 1) t = L n c - L (n + 2) c := by
  rw [← intervalIntegral.integral_const_mul]
  have h : ∀ t ∈ Set.uIcc c 1, HasDerivAt (fun t => L (n + 2) t - L n t) ((2 * n + 3) * L (n + 1) t) t := fun t _ => by
    rw [← dL_diff]
    exact ((lp (n + 2)).hasDerivAt t).sub ((lp n).hasDerivAt t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((continuous_const.mul (lp (n + 1)).continuous).intervalIntegrable _ _), L_at_one, L_at_one]
  ring

/-- `1/√2`. -/
noncomputable def cc : ℝ := √(1 / 2)
lemma cc_pos : 0 < cc := Real.sqrt_pos.2 (by norm_num)
lemma cc_sq : cc ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
lemma cc_lt : cc < 1 := by nlinarith [cc_pos, cc_sq]

/-- `(4m+1) ∫_{1/√2}^1 P_{2m}`. -/
noncomputable def kap (m : ℕ) : ℝ := (4 * m + 1) * ∫ t in cc..1, L (2 * m) t

lemma half_eq (l : List ℤ) : (half l : ℝ) * 2 = 2 ^ l.length * pe l (1 / 2) := by
  induction l with
  | nil => simp [half]
  | cons c l ih =>
    rw [half, pe_cons, List.length_cons, pow_succ]; push_cast
    linear_combination ih

lemma od_eq {m : ℕ} (hm : m ≤ 21) : L (2 * m + 1) cc = cc * od m / 8 ^ m := by
  rw [(leg_eq m hm cc).2, cc_sq]
  have h := half_eq (lgo m)
  have l : (lgo m).length = m + 1 := by simp [lgo]
  rw [l, pow_succ] at h
  have h : pe (lgo m) (1 / 2) = od m / 2 ^ m := by
    unfold od; rw [eq_div_iff (by positivity)]; linarith
  rw [h, show (8 : ℝ) ^ m = 2 ^ m * 4 ^ m by rw [← mul_pow]; norm_num]
  field_simp

/-- **The coefficient of a cap.** -/
lemma kap_eq {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ 21) : kap m = cc * del m / 8 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have h := int_L (2 * k + 1) cc
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, od_eq (by omega : k ≤ 21), od_eq hm] at h
  have : kap (k + 1) = cc * od k / 8 ^ k - cc * od (k + 1) / 8 ^ (k + 1) := by
    rw [← h]; unfold kap; push_cast; ring
  rw [this, del, Nat.add_sub_cancel, pow_succ]; push_cast
  field_simp

/-! ### The three polynomials -/

lemma comb_eq (f : ℕ → ℤ) (l : List ℕ) (hl : ∀ m ∈ l, m ≤ 21) (s : ℝ) : pe (comb f l) (s ^ 2) = (l.map fun m => (f m : ℝ) * 4 ^ m * L (2 * m) s).sum := by
  induction l with
  | nil => simp [comb]
  | cons m l ih =>
    simp only [comb, add_pe, sm_pe, List.map_cons, List.sum_cons]
    rw [ih fun k hk => hl k (List.mem_cons_of_mem _ hk), (leg_eq m (hl m List.mem_cons_self) s).1]
    field_simp

lemma sum_mul_list (l : List ℕ) (f g : ℕ → ℝ) (c : ℝ) (h : ∀ m ∈ l, f m = c * g m) : (l.map f).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h m List.mem_cons_self, ih fun k hk => h k (List.mem_cons_of_mem _ hk)]; ring

lemma I1_mem {m : ℕ} : m ∈ I1 ↔ 1 ≤ m ∧ m ≤ 20 := by
  simp only [I1, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
lemma I2_mem {m : ℕ} : m ∈ I2 ↔ 2 ≤ m ∧ m ≤ 20 := by
  simp only [I2, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨m - 2, by omega, by omega⟩

/-- Entries of the table as real numbers. -/
noncomputable def hr (m : ℕ) : ℝ := (row m).1 / 10 ^ 11
noncomputable def Ur (m : ℕ) : ℝ := (row m).2.1 / 10 ^ 11
noncomputable def Rr (m : ℕ) : ℝ := (row m).2.2 / 10 ^ 11
noncomputable def ur : ℝ := Zu / 10 ^ 11
noncomputable def rr : ℝ := Zr / 10 ^ 11

/-- `∑ (2l+1) h_l P_l`. -/
noncomputable def Wf (s : ℝ) : ℝ := (I1.map fun m => hr m * (4 * m + 1) * L (2 * m) s).sum
/-- `L` of section 5. -/
noncomputable def Lf (s : ℝ) : ℝ := (I2.map fun m => (Ur m - ur) * kap m * L (2 * m) s).sum
/-- `K` of section 5. -/
noncomputable def Kf (s : ℝ) : ℝ := (I2.map fun m => (Ur m + Rr m - ur - rr) * (kap m ^ 2 / (4 * m + 1)) * L (2 * m) s).sum

/-- **Two excess poles.** -/
lemma Wf_le {s : ℝ} (h : |s| ≤ 1) : Wf s ≤ ZCHI / 10 ^ 11 := by
  have w1 : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
  have a := pos_pe chk_W (by norm_num) (by norm_num) (sq_nonneg s) (by push_cast; linarith)
  rw [WL, add_pe, comb_eq _ _ (fun m hm => by have := I1_mem.1 hm; omega)] at a
  have e : (I1.map fun m => ((-((row m).1 * (4 * m + 1) * 4 ^ (20 - m)) : ℤ) : ℝ) * 4 ^ m * L (2 * m) s).sum = -(4 ^ 20 * 10 ^ 11) * Wf s := by
    refine sum_mul_list _ _ _ _ fun m hm => ?_
    have := I1_mem.1 hm
    have p : (4 : ℝ) ^ 20 = 4 ^ (20 - m) * 4 ^ m := by rw [← pow_add]; congr 1; omega
    unfold hr; push_cast; rw [p]; field_simp
  rw [e] at a
  simp only [pe_cons, pe_nil] at a
  push_cast at a
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ (4 : ℝ) ^ 20 * (ZCHI - Wf s * 10 ^ 11) := by linarith
  have := (mul_nonneg_iff_of_pos_left (by positivity)).1 this
  linarith

lemma LL_eq (s : ℝ) : cc * pe LL (s ^ 2) = 32 ^ 20 * 10 ^ 11 * Lf s := by
  rw [LL, comb_eq _ _ (fun m hm => by have := I2_mem.1 hm; omega), ← sum_mul_list _ _ _ cc fun m _ => rfl]
  refine sum_mul_list _ _ _ _ fun m hm => ?_
  have := I2_mem.1 hm
  have p : (32 : ℝ) ^ 20 = 32 ^ (20 - m) * (8 ^ m * 4 ^ m) := by rw [← mul_pow, show (8 : ℝ) * 4 = 32 by norm_num, ← pow_add]; congr 1; omega
  rw [kap_eq (by omega) (by omega)]
  unfold Ur ur; push_cast; rw [p]; field_simp

lemma SK_pos : (0 : ℝ) < SK := by
  have := chk_Z.2.1; unfold SK; push_cast; have : (0 : ℝ) < ZZ := by exact_mod_cast this
  positivity

lemma KL_eq (s : ℝ) : pe KL (s ^ 2) = SK * 10 ^ 11 * Kf s := by
  rw [KL, comb_eq _ _ (fun m hm => by have := I2_mem.1 hm; omega)]
  refine sum_mul_list _ _ _ _ fun m hm => ?_
  have := I2_mem.1 hm
  have p : (256 : ℝ) ^ 20 = 256 ^ (20 - m) * ((8 ^ m) ^ 2 * 4 ^ m) := by rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow, show (8 : ℝ) ^ 2 * 4 = 256 by norm_num, ← pow_add]; congr 1; omega
  have z : ((ZZ / (4 * m + 1) : ℤ) : ℝ) * (4 * m + 1) = ZZ := by exact_mod_cast chk_Z.1 m hm
  have q : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
  rw [kap_eq (by omega) (by omega)]
  unfold kc SK Ur Rr ur rr; push_cast; rw [show (2923003274661805836407369665432566039311865085952 : ℝ) = 2 * 256 ^ 20 by norm_num, p, ← z, div_pow, mul_pow, cc_sq]; field_simp

lemma L_two (s : ℝ) : L 2 s = (3 * s ^ 2 - 1) / 2 := by
  have := L_rec 0 s
  simp at this; rw [pow_two]; linarith

/-- The polynomial below the lens. -/
lemma QL_eq (s : ℝ) : pe QL (s ^ 2) = SK * 10 ^ 11 * (ZA0 / 10 ^ 11 + ZA2 / 10 ^ 11 * L 2 s - Kf s) := by
  have z : ((SK / 4 : ℤ) : ℝ) * 4 = SK := by exact_mod_cast chk_Z.2.2
  have l := (leg_eq 1 (by norm_num) s).1
  norm_num at l
  have l : pe (leg 1) (s ^ 2) = 4 * L 2 s := by linarith
  rw [QL, add_pe, add_pe, sm_pe, sm_pe, KL_eq, l]
  simp only [pe_cons, pe_nil]; push_cast
  linear_combination (ZA2 : ℝ) * L 2 s * z

lemma LL_ne : LL ≠ [] := by
  intro h
  have := congrArg List.length FM_eq
  rw [h] at this; revert this; decide

lemma miss_ge {z₀ z₁ z₂ : ℝ} (h1 : z₀ + z₁ + z₂ = 1) (a : z₀ ≤ 1 / 2) (b : z₁ ≤ 1 / 2) (c : z₂ ≤ 1 / 2) :
    (t1 * 32 ^ 20 : ℝ) ≤ pe LL z₀ + pe LL z₁ + pe LL z₂ := by
  have h := tri3_val (u := (0, 1, 1)) (v := (1, 0, 1)) (w := (1, 1, 0)) (t := t1 * 32 ^ 20) LL_ne (n := 20) (d := 12) (by rw [FM_eq]; exact FM_ok)
    (X := 1 - 2 * z₀) (Y := 1 - 2 * z₁) (Z := 1 - 2 * z₂) (by linarith) (by linarith) (by linarith) (by linarith)
  push_cast at h
  rw [show (0 * (1 - 2 * z₀) + 1 * (1 - 2 * z₁) + 1 * (1 - 2 * z₂)) / 2 = z₀ by linarith, show (1 * (1 - 2 * z₀) + 0 * (1 - 2 * z₁) + 1 * (1 - 2 * z₂)) / 2 = z₁ by linarith,
    show (1 * (1 - 2 * z₀) + 1 * (1 - 2 * z₁) + 0 * (1 - 2 * z₂)) / 2 = z₂ by linarith] at h
  linarith

lemma hit_ge {z₀ z₁ z₂ : ℝ} (h1 : z₀ + z₁ + z₂ = 1) (a : 1 / 2 ≤ z₀) (b : 0 ≤ z₁) (c : 0 ≤ z₂) :
    (t0 * 32 ^ 20 : ℝ) ≤ pe LL z₀ + pe LL z₁ + pe LL z₂ := by
  have h := tri3_val (u := (2, 1, 1)) (v := (0, 1, 0)) (w := (0, 0, 1)) (t := t0 * 32 ^ 20) LL_ne (n := 20) (d := 16) (by rw [FH_eq]; exact FH_ok)
    (X := 2 * z₀ - 1) (Y := 2 * z₁) (Z := 2 * z₂) (by linarith) (by linarith) (by linarith) (by linarith)
  push_cast at h
  rw [show (2 * (2 * z₀ - 1) + 1 * (2 * z₁) + 1 * (2 * z₂)) / 2 = z₀ by linarith, show (0 * (2 * z₀ - 1) + 1 * (2 * z₁) + 0 * (2 * z₂)) / 2 = z₁ by linarith,
    show (0 * (2 * z₀ - 1) + 0 * (2 * z₁) + 1 * (2 * z₂)) / 2 = z₂ by linarith] at h
  linarith

end AveragedFrames
