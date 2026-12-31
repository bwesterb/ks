import CaseTrees.Engine

/-! # The bit operations: what they compute -/

namespace CaseTrees

theorem tb_eq (n i : ℕ) : n TB i = n.testBit i := by
  have h : n.testBit i = decide (n / 2 ^ i % 2 = 1) := by rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [h]
  show Nat.beq ((n >>> i) &&& 1) 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  by_cases k : n / 2 ^ i % 2 = 1
  · rw [k]; simp
  · simp only [k, decide_false]; exact Bool.eq_false_iff.2 fun e => k (Nat.beq_eq ▸ e)
theorem tb_part (n i w x : ℕ) : part n i w TB x = (decide (x < w) && n TB (i + x)) := by
  rw [tb_eq, tb_eq]; show ((n >>> i) % 2 ^ w).testBit x = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
theorem tb_and (a b x : ℕ) : Nat.land a b TB x = (a TB x && b TB x) := by simp only [tb_eq]; exact Nat.testBit_and a b x
theorem tb_or (a b x : ℕ) : Nat.lor a b TB x = (a TB x || b TB x) := by simp only [tb_eq]; exact Nat.testBit_or a b x
theorem tb_xor (a b x : ℕ) : Nat.xor a b TB x = (a TB x ^^ b TB x) := by simp only [tb_eq]; exact Nat.testBit_xor a b x
theorem tb_minus (a b x : ℕ) : minus a b TB x = (a TB x && !b TB x) := by rw [minus, tb_xor, tb_and]; cases a TB x <;> cases b TB x <;> rfl
theorem tb_zero (x : ℕ) : 0 TB x = false := by rw [tb_eq]; exact Nat.zero_testBit x
theorem tb_pow (i x : ℕ) : Nat.pow 2 i TB x = decide (i = x) := by rw [tb_eq]; exact Nat.testBit_two_pow
theorem beq_iff {a b : ℕ} : (a =. b) = true ↔ a = b := by exact Nat.beq_eq ▸ Iff.rfl
theorem beq_false {a b : ℕ} : (a =. b) = false ↔ a ≠ b := by rw [Bool.eq_false_iff, Ne, beq_iff]
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by
  show Nat.ble (a + 1) b = true ↔ _
  rw [Nat.ble_eq]; exact Iff.rfl
theorem minus_zero {a b x : ℕ} (h : (minus a b =. 0) = true) (k : a TB x = true) : b TB x = true := by
  have := tb_minus a b x; rw [beq_iff.1 h, tb_zero, k] at this; simpa using this.symm
theorem ne_zero_of_tb {a x : ℕ} (h : a TB x = true) : (a =. 0) = false := beq_false.2 fun e => by rw [e, tb_zero] at h; cases h
theorem tb_compl {m x : ℕ} (hx : x < 256) (hm : m < 2 ^ 256) : (Nat.pow 2 256 -. 1 -. m) TB x = !m TB x := by
  rw [tb_eq, tb_eq]; show (2 ^ 256 - 1 - m).testBit x = _
  rw [Nat.sub_sub, Nat.add_comm 1 m, Nat.testBit_two_pow_sub_succ hm]; simp [hx]

/-! ### Rows -/

/-- The number with the rows `f 0, …, f (n - 1)` of 256 bits. -/
def stack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ (256 * n) * f n + stack f n

theorem stack_lt {f : ℕ → ℕ} (h : ∀ x, f x < 2 ^ 256) (n : ℕ) : stack f n < 2 ^ (256 * n) := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    rw [stack, show 256 * (n + 1) = 256 * n + 256 by ring, pow_add]
    have := h n
    calc _ < 2 ^ (256 * n) * f n + 2 ^ (256 * n) := by omega
      _ = 2 ^ (256 * n) * (f n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
theorem stack_tb {f : ℕ → ℕ} (h : ∀ x, f x < 2 ^ 256) (n q r : ℕ) (hr : r < 256) : (stack f n).testBit (256 * q + r) = (decide (q < n) && (f q).testBit r) := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    rw [stack, Nat.testBit_two_pow_mul_add _ (stack_lt h n)]
    by_cases k : 256 * q + r < 256 * n
    · rw [if_pos k, ih]; have : q < n := by omega
      simp [this, Nat.lt_succ_of_lt this]
    · rw [if_neg k]
      by_cases e : q = n
      · subst e; simp
      · have : n < q := by omega
        have l : (f n).testBit (256 * q + r - 256 * n) = false := Nat.testBit_lt_two_pow ((h n).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [l]; simp; intro; omega
theorem stack_ext {f : ℕ → ℕ} (h : ∀ x, f x < 2 ^ 256) (n a : ℕ) (ha : ∀ q r, r < 256 → a.testBit (256 * q + r) = (decide (q < n) && (f q).testBit r)) : a = stack f n := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have := ha (i / 256) (i % 256) (Nat.mod_lt _ (by norm_num))
  have k := stack_tb h n (i / 256) (i % 256) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at this k; rw [this, k]

theorem stack_mul (c : ℕ) (f : ℕ → ℕ) (n : ℕ) : stack f n * c = stack (fun x => f x * c) n := by
  induction n with
  | zero => simp [stack]
  | succ n ih => rw [stack, stack, ← ih]; ring
theorem stack_add (f g : ℕ → ℕ) (n : ℕ) : stack f n + stack g n = stack (fun x => f x + g x) n := by
  induction n with
  | zero => simp [stack]
  | succ n ih => rw [stack, stack, stack, ← ih]; ring
theorem stack_ones (n : ℕ) : stack (fun _ => 1) n * (2 ^ 256 - 1) = 2 ^ (256 * n) - 1 := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    have a : 1 ≤ 2 ^ (256 * n) := Nat.one_le_two_pow
    rw [stack, add_mul, ih, show 256 * (n + 1) = 256 * n + 256 by ring, pow_add, mul_one, Nat.mul_sub, mul_one]
    have : 2 ^ (256 * n) ≤ 2 ^ (256 * n) * 2 ^ 256 := Nat.le_mul_of_pos_right _ (by positivity)
    omega
set_option exponentiation.threshold 100000 in
theorem ones_eq : ones = stack (fun _ => 1) 254 := by
  have h := stack_ones 254
  have e : ones = (2 ^ (256 * 254) - 1) / (2 ^ 256 - 1) := rfl
  rw [e, ← h]; exact Nat.mul_div_cancel _ (by norm_num)

/-- Bits `g 0, …` collected. -/
theorem stack_mod (g : ℕ → Bool) (n : ℕ) (hn : n ≤ 254) : ∃ s, stack (fun x => (g x).toNat) n % (2 ^ 255 - 1) = s ∧ ∀ x, x < n → s.testBit x = g x := by
  have key : ∀ n, ∃ s, s < 2 ^ n ∧ stack (fun x => (g x).toNat) n ≡ s [MOD (2 ^ 255 - 1)] ∧ ∀ x, x < n → s.testBit x = g x := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp, by simp [stack]; rfl, fun x h => by omega⟩
    | succ n ih =>
      obtain ⟨s, h1, h2, h3⟩ := ih
      refine ⟨2 ^ n * (g n).toNat + s, ?_, ?_, fun x hx => ?_⟩
      · have : (g n).toNat ≤ 1 := Bool.toNat_le _
        calc _ < 2 ^ n * (g n).toNat + 2 ^ n := by omega
          _ ≤ 2 ^ n * 1 + 2 ^ n := by gcongr
          _ = _ := by rw [pow_succ]; ring
      · rw [stack]
        refine Nat.ModEq.add (Nat.ModEq.mul_right _ ?_) h2
        have one : 2 ^ 255 ≡ 1 [MOD (2 ^ 255 - 1)] := by
          have e : 2 ^ 255 = 1 + (2 ^ 255 - 1) := by norm_num
          exact (Nat.modEq_iff_dvd' (by norm_num)).2 (dvd_refl _) |>.symm
        calc 2 ^ (256 * n) = (2 ^ 255) ^ n * 2 ^ n := by rw [← pow_mul, ← pow_add]; congr 1; ring
          _ ≡ 1 ^ n * 2 ^ n [MOD (2 ^ 255 - 1)] := (one.pow n).mul_right _
          _ = 2 ^ n := by simp
      · rw [Nat.testBit_two_pow_mul_add _ h1]
        by_cases k : x < n
        · rw [if_pos k, h3 x k]
        · have : x = n := by omega
          subst this; simp; cases g x <;> rfl
  obtain ⟨s, h1, h2, h3⟩ := key n
  refine ⟨s, ?_, h3⟩
  rw [h2, Nat.mod_eq_of_lt]
  have : 2 ^ n ≤ 2 ^ 254 := Nat.pow_le_pow_right (by norm_num) hn
  have : 2 ^ 254 < 2 ^ 255 - 1 := by norm_num
  omega

theorem mul_eq (a b : ℕ) : a *. b = a * b := rfl
theorem sub_eq (a b : ℕ) : a -. b = a - b := rfl
theorem pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

theorem full_aux (o : ℕ) : o *. (Nat.pow 2 255 -. 1) = o * (2 ^ 255 - 1) := rfl
theorem full_eq : full = ones * (2 ^ 255 - 1) := by unfold full; exact full_aux ones
theorem tops_aux (o : ℕ) : o *. Nat.pow 2 255 = o * 2 ^ 255 := rfl
theorem tops_eq : tops = ones * 2 ^ 255 := by unfold tops; exact tops_aux ones
theorem meet_eq (R b : ℕ) : meet R b = ((((ones * (b % 2 ^ 255)) &&& R) + full &&& tops) >>> 255) % (2 ^ 255 - 1) := rfl
attribute [local irreducible] ones full tops meet

set_option exponentiation.threshold 300 in
set_option maxRecDepth 4000 in
/-- **What `meet` finds**: every `x < 254` whose row meets `b`. -/
theorem tb_meet {R b x y : ℕ} (hx : x < 254) (hy : y < 255) (hb : b TB y = true) (h : part R (256 * x) 256 TB y = true) : meet R b TB x = true := by
  set b' := b % 2 ^ 255 with hb'
  have b1 : b' < 2 ^ 255 := Nat.mod_lt _ (by positivity)
  let v : ℕ → ℕ := fun x => b' &&& part R (256 * x) 256
  have v1 : ∀ x, v x < 2 ^ 255 := fun x => (Nat.and_le_left).trans_lt b1
  have two : 2 ^ 256 = 2 ^ 255 + 2 ^ 255 := by norm_num
  have e1 : ones * b' = stack (fun _ => b') 254 := by rw [ones_eq, stack_mul]; simp
  have e2 : (ones * b') &&& R = stack v 254 := by
    refine stack_ext (fun x => (v1 x).trans (by norm_num)) _ _ fun q r hr => ?_
    have t := tb_part R (256 * q) 256 r
    rw [tb_eq, tb_eq] at t
    rw [Nat.testBit_and, e1, stack_tb (fun _ => b1.trans (by norm_num)) _ _ _ hr, Nat.testBit_and, t]
    simp [hr, Bool.and_assoc]
  have e3 : full = stack (fun _ => 2 ^ 255 - 1) 254 := by
    rw [full_eq, ones_eq, stack_mul]; simp only [one_mul]
  have e4 : tops = stack (fun _ => 2 ^ 255) 254 := by
    rw [tops_eq, ones_eq, stack_mul]; simp only [one_mul]
  let g : ℕ → Bool := fun x => decide (v x ≠ 0)
  have e5 : ((ones * b') &&& R) + full &&& tops = stack (fun x => (g x).toNat) 254 * 2 ^ 255 := by
    have l1 : ∀ x, v x + (2 ^ 255 - 1) < 2 ^ 256 := fun x => by have := v1 x; omega
    rw [e2, e3, stack_add, e4, stack_mul]
    refine stack_ext (fun x => ?_) _ _ fun q r hr => ?_
    · have := Bool.toNat_le (g x); calc _ ≤ 1 * 2 ^ 255 := Nat.mul_le_mul_right _ this
        _ < _ := by norm_num
    rw [Nat.testBit_and, stack_tb l1 _ _ _ hr, stack_tb (fun _ => by norm_num) _ _ _ hr, Nat.testBit_two_pow]
    by_cases r5 : 255 = r
    · subst r5
      have k : (v q + (2 ^ 255 - 1)).testBit 255 = g q := by
        by_cases z : v q = 0
        · have : g q = false := by simp [g, z]
          rw [this, z]; exact Nat.testBit_lt_two_pow (by norm_num)
        · have : g q = true := by simp [g, z]
          rw [this, show v q + (2 ^ 255 - 1) = 2 ^ 255 * 1 + (v q - 1) by omega, Nat.testBit_two_pow_mul_add _ (by have := v1 q; omega)]; simp
      rw [k]
      cases g q
      · simp
      · rw [Bool.toNat_true, one_mul, Nat.testBit_two_pow_self]; simp
    · have z : ((g q).toNat * 2 ^ 255).testBit r = false := by
        cases g q
        · simp
        · simp only [Bool.toNat_true, one_mul, Nat.testBit_two_pow]; simp [r5]
      rw [z]; simp [r5]
  obtain ⟨s, h1, h2⟩ := stack_mod g 254 le_rfl
  have e6 : meet R b = s := by
    rw [meet_eq, ← hb', e5, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity), h1]
  rw [tb_eq, e6, h2 x hx]
  refine decide_eq_true fun z => ?_
  have k : (v x).testBit y = true := by
    rw [tb_eq] at hb h
    rw [Nat.testBit_and, h, hb', Nat.testBit_mod_two_pow, hb]; simp [hy]
  rw [z] at k; simp at k

end CaseTrees
