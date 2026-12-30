import EqualProducts.Vec
import EqualProducts.Facts
/-! The 133 directions as real vectors, and the link between exact arithmetic in `ℤ[√2]` and the tables. -/
namespace EqualProducts

/-- Coordinate `i` of ray `n`: 0 if the number is 0, else `±(√2)^(cab n i - 1)`. -/
def cab (n : Nat) (i : Fin 3) : Nat := Nat.land (Nat.shiftRight (ent cvT 12 0xfff n) (Nat.mul 4 i.val)) 7
/-- The coordinate is negative. -/
def cng (n : Nat) (i : Fin 3) : Bool := bit (ent cvT 12 0xfff n) (Nat.add (Nat.mul 4 i.val) 3)

/-- Ray `n` of the 133. -/
noncomputable def gvec (n : Nat) : R3 := fun i =>
  if cab n i = 0 then 0 else (bif cng n i then -1 else 1) * (√2) ^ (cab n i - 1)

theorem gvec_zero {n : Nat} {i : Fin 3} : gvec n i = 0 ↔ cab n i = 0 := by
  unfold gvec
  by_cases h : cab n i = 0
  · simp [h]
  · have := pow_pos lam_pos (cab n i - 1)
    simp only [h, ite_false, iff_false]
    cases cng n i <;> simp

theorem gvec_log {n : Nat} {i : Fin 3} (h : cab n i ≠ 0) : Real.logb (√2) |gvec n i| = (cab n i : ℝ) - 1 := by
  have : |gvec n i| = (√2) ^ (cab n i - 1) := by
    unfold gvec; rw [ite_eq_right h, abs_mul, abs_of_pos (pow_pos lam_pos _)]
    cases cng n i <;> simp
  rw [this, Real.logb_pow, Real.logb_self_eq_one lam_one, mul_one, Nat.cast_sub (by omega)]; norm_num

theorem gvec_ex {n : Nat} {i j : Fin 3} (h : cab n i ≠ 0) (h' : cab n j ≠ 0) :
    ex (gvec n) i j = ((cab n i : ℤ) - (cab n j : ℤ) : ℤ) := by
  rw [ex_eq (gvec_zero.not.2 h) (gvec_zero.not.2 h'), gvec_log h, gvec_log h']; push_cast; ring

theorem gvec_sign {n : Nat} {i j : Fin 3} (h : cab n i ≠ 0) (h' : cab n j ≠ 0) :
    0 < gvec n i * gvec n j ↔ cng n i = cng n j := by
  unfold gvec; rw [ite_eq_right h, ite_eq_right h']
  have a := pow_pos lam_pos (cab n i - 1); have b := pow_pos lam_pos (cab n j - 1)
  have c := mul_pos a b
  generalize (√2) ^ (cab n i - 1) = x at *
  generalize (√2) ^ (cab n j - 1) = y at *
  cases cng n i <;> cases cng n j <;> simp <;> nlinarith

/-- `v` is on the line of ray `n`. -/
def G (v : R3) (n : Nat) : Prop := n < 133 ∧ ∃ r : ℝ, r ≠ 0 ∧ ∀ i, v i = r * gvec n i

namespace G
variable {v w : R3} {n m : Nat}
theorem zero (h : G v n) (i : Fin 3) : v i = 0 ↔ cab n i = 0 := by
  obtain ⟨-, r, hr, e⟩ := h; rw [e, mul_eq_zero, gvec_zero]; simp [hr]
theorem ex (h : G v n) {i j : Fin 3} (hi : cab n i ≠ 0) (hj : cab n j ≠ 0) :
    ex v i j = ((cab n i : ℤ) - (cab n j : ℤ) : ℤ) := by
  rw [← gvec_ex hi hj]; obtain ⟨-, r, hr, e⟩ := h
  unfold EqualProducts.ex; rw [e, e, abs_mul, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.2 hr)]
theorem sign (h : G v n) {i j : Fin 3} (hi : cab n i ≠ 0) (hj : cab n j ≠ 0) :
    0 < v i * v j ↔ cng n i = cng n j := by
  rw [← gvec_sign hi hj]; obtain ⟨-, r, hr, e⟩ := h
  rw [e, e, show r * gvec n i * (r * gvec n j) = r ^ 2 * (gvec n i * gvec n j) by ring]
  exact mul_pos_iff_of_pos_left (by positivity)

theorem intro (hn : n < 133) (z : ∀ i, v i = 0 ↔ cab n i = 0) {j : Fin 3} (hj : v j ≠ 0)
    (e : ∀ i, v i ≠ 0 → EqualProducts.ex v i j = ((cab n i : ℤ) - (cab n j : ℤ) : ℤ))
    (s : ∀ i, v i ≠ 0 → (0 < v i * v j ↔ cng n i = cng n j)) : G v n := by
  have cj : cab n j ≠ 0 := (z j).not.1 hj
  have gj : gvec n j ≠ 0 := gvec_zero.not.2 cj
  refine ⟨hn, v j / gvec n j, div_ne_zero hj gj, fun i => ?_⟩
  by_cases hi : v i = 0
  · rw [hi, gvec_zero.2 ((z i).1 hi), mul_zero]
  have ci : cab n i ≠ 0 := (z i).not.1 hi
  have gi : gvec n i ≠ 0 := gvec_zero.not.2 ci
  have a1 := ex_abs hi hj; have a2 := ex_abs gi gj
  rw [e i hi] at a1; rw [gvec_ex ci cj] at a2
  have a3 : |v i * gvec n j| = |v j * gvec n i| := by rw [abs_mul, abs_mul, a1, a2]; ring
  have sg := (s i hi).trans (gvec_sign ci cj).symm
  rw [div_mul_eq_mul_div, eq_div_iff gj]
  rcases abs_eq_abs.1 a3 with h | h
  · exact h
  exfalso
  have p : (v i * v j) * (gvec n i * gvec n j) = -(v j * gvec n i) ^ 2 := by linear_combination v j * gvec n i * h
  have q : 0 < (v j * gvec n i) ^ 2 := sq_pos_of_ne_zero' (mul_ne_zero hj gi)
  rcases lt_or_gt_of_ne (mul_ne_zero hi hj) with t | t
  · have : ¬0 < gvec n i * gvec n j := fun k => absurd (sg.2 k) (by linarith)
    nlinarith
  · have := sg.1 t; nlinarith
end G

/-! ### Right angles -/

/-- Part of the product of coordinates `i`: the terms `2^h (√2)^r` with sign `g`. -/
def tm (n m : Nat) (r : Nat) (g : Bool) (i : Fin 3) : Nat :=
  cond (Nat.beq (cab n i) 0) 0 <| cond (Nat.beq (cab m i) 0) 0 <|
  cond (Nat.beq (Nat.mod (Nat.add (cab n i) (cab m i)) 2) r) (cond (Bool.xor (Bool.xor (cng n i) (cng m i)) g) (Nat.pow 2 (Nat.div (Nat.sub (Nat.add (cab n i) (cab m i)) 2) 2)) 0) 0

def tot (n m r : Nat) (g : Bool) : Nat := Nat.add (tm n m r g 0) (Nat.add (tm n m r g 1) (tm n m r g 2))
/-- Rays `n` and `m` are orthogonal, by whole-number arithmetic. -/
def od (n m : Nat) : Bool := cond (Nat.beq (tot n m 0 true) (tot n m 0 false)) (Nat.beq (tot n m 1 true) (tot n m 1 false)) false

theorem tm_val (n m : Nat) (i : Fin 3) : gvec n i * gvec m i =
    ((tm n m 0 true i : ℤ) - (tm n m 0 false i : ℤ) : ℤ) + ((tm n m 1 true i : ℤ) - (tm n m 1 false i : ℤ) : ℤ) * √2 := by
  unfold gvec tm
  by_cases h1 : cab n i = 0
  · simp [h1]
  by_cases h2 : cab m i = 0
  · simp [h2]
  have b1 : Nat.beq (cab n i) 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
  have b2 : Nat.beq (cab m i) 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h2
  rw [ite_eq_right h1, ite_eq_right h2, b1, b2]
  obtain ⟨a, ha⟩ : ∃ a, cab n i = a + 1 := ⟨cab n i - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, cab m i = b + 1 := ⟨cab m i - 1, by omega⟩
  rw [ha, hb]
  have e1 : Nat.div (Nat.sub (Nat.add (a + 1) (b + 1)) 2) 2 = (a + b) / 2 := by
    show (a + 1 + (b + 1) - 2) / 2 = _; congr 1; omega
  have e2 : Nat.mod (Nat.add (a + 1) (b + 1)) 2 = (a + b) % 2 := by show (a + 1 + (b + 1)) % 2 = _; omega
  rw [e1, e2]
  have key : (√2) ^ (a + b) = (2 : ℝ) ^ ((a + b) / 2) * (√2) ^ ((a + b) % 2) := by
    conv_lhs => rw [← Nat.div_add_mod (a + b) 2, pow_add, pow_mul, Real.sq_sqrt (by norm_num)]
  have pr : ∀ x y : ℝ, x * (√2) ^ (a + 1 - 1) * (y * (√2) ^ (b + 1 - 1)) = x * y * ((2 : ℝ) ^ ((a + b) / 2) * (√2) ^ ((a + b) % 2)) := by
    intro x y; rw [← key, pow_add]; simp; ring
  rw [pr]
  have pw : Nat.pow 2 ((a + b) / 2) = 2 ^ ((a + b) / 2) := rfl
  rcases Nat.mod_two_eq_zero_or_one (a + b) with h | h <;> rw [h, pw] <;> cases cng n i <;> cases cng m i <;> simp

theorem dot_val (n m : Nat) : dot (gvec n) (gvec m) =
    ((tot n m 0 true : ℤ) - (tot n m 0 false : ℤ) : ℤ) + ((tot n m 1 true : ℤ) - (tot n m 1 false : ℤ) : ℤ) * √2 := by
  have e : ∀ r g, ((tot n m r g : ℕ) : ℤ) = (tm n m r g 0 : ℤ) + ((tm n m r g 1 : ℤ) + (tm n m r g 2 : ℤ)) := by
    intro r g; show ((tm n m r g 0 + (tm n m r g 1 + tm n m r g 2) : ℕ) : ℤ) = _; push_cast; ring
  unfold dot; rw [tm_val, tm_val, tm_val, e, e, e, e]; push_cast; ring

theorem od_iff (n m : Nat) : od n m = true ↔ dot (gvec n) (gvec m) = 0 := by
  rw [dot_val]; unfold od; rw [cnd, Nat.beq_eq, Nat.beq_eq]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
  · intro h
    have b0 : ((tot n m 1 true : ℤ) - (tot n m 1 false : ℤ) : ℤ) = 0 := by
      by_contra q
      have irr := irrational_sqrt_two
      refine irr ⟨-(((tot n m 0 true : ℤ) - (tot n m 0 false : ℤ) : ℤ) : ℚ) / (((tot n m 1 true : ℤ) - (tot n m 1 false : ℤ) : ℤ) : ℚ), ?_⟩
      have q' : (((tot n m 1 true : ℤ) - (tot n m 1 false : ℤ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast q
      rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff q']; linarith
    rw [b0] at h
    have a0 : ((tot n m 0 true : ℤ) - (tot n m 0 false : ℤ) : ℤ) = 0 := by
      have : (((tot n m 0 true : ℤ) - (tot n m 0 false : ℤ) : ℤ) : ℝ) = 0 := by simpa using h
      exact_mod_cast this
    constructor <;> omega

theorem G.od {v w : R3} {n m : Nat} (hv : G v n) (hw : G w m) : od n m = true ↔ dot v w = 0 := by
  rw [od_iff]; obtain ⟨-, r, hr, e⟩ := hv; obtain ⟨-, s, hs, f⟩ := hw
  have : dot v w = r * s * dot (gvec n) (gvec m) := by unfold dot; simp only [e, f]; ring
  rw [this]; simp [hr, hs]

/-! ### Facts about the 133 rays, by evaluation -/

theorem od_comm (n m : Nat) : od n m = od m n := by
  rw [Bool.eq_iff_iff, od_iff, od_iff, dot_comm]
theorem gvec_ne {n : Nat} (h : n < 133) : gvec n ≠ 0 := by
  have : ∀ n, n < 133 → ∃ i : Fin 3, cab n i ≠ 0 := by decide +kernel
  obtain ⟨i, hi⟩ := this n h
  exact fun e => gvec_zero.not.2 hi (congrFun e i)
theorem od_self {n : Nat} (h : n < 133) : ¬od n n = true := by
  rw [od_iff]; intro e
  apply gvec_ne h; unfold dot at e
  have : gvec n 0 = 0 ∧ gvec n 1 = 0 ∧ gvec n 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (gvec n 0), sq_nonneg (gvec n 1), sq_nonneg (gvec n 2)]
  ext i; fin_cases i <;> simp [this]

theorem all_not {n : Nat} {f : Nat → Bool} (h : Bool.not (all n fun b => Bool.not (f b)) = true) : ∃ b, b < n ∧ f b = true := by
  by_contra q; push Not at q
  have mk : ∀ n (f : Nat → Bool), (∀ i, i < n → f i = true) → all n f = true := by
    intro n f; induction n with
    | zero => intro _; rfl
    | succ n ih => intro h; show cond (f n) (all n f) false = true
                   rw [h n (by omega)]; exact ih fun i hi => h i (by omega)
  rw [mk _ _ fun i hi => by simpa using q i hi] at h; cases h

/-- Every right angle between two of the 133 rays is one of the 366. -/
theorem edge_index {n m : Nat} (hn : n < 133) (hm : m < 133) (h : od n m = true) :
    ∃ b, b < 366 ∧ ∀ x, bit (blk b) x = true ↔ x = n ∨ x = m := by
  have k : all 133 (fun n => all n fun m => cond (od n m) (Bool.not (all 366 fun b => Bool.not (Nat.beq (blk b) (Nat.lor (Nat.shiftLeft 1 n) (Nat.shiftLeft 1 m))))) true) = true := by
    decide +kernel
  have k' : ∀ n m, n < 133 → m < n → od n m = true → ∃ b, b < 366 ∧ ∀ x, bit (blk b) x = true ↔ x = n ∨ x = m := by
    intro n m hn hm h
    have q := all_iff (all_iff k n hn) m hm
    simp only [h, Bool.cond_true] at q
    obtain ⟨b, hb, e⟩ := all_not q
    rw [Nat.beq_eq] at e
    exact ⟨b, hb, fun x => by rw [e, bit_lor, bit_one, bit_one, eq_comm, @eq_comm _ m]⟩
  rcases lt_trichotomy n m with t | t | t
  · obtain ⟨b, hb, e⟩ := k' m n hm t (od_comm n m ▸ h)
    exact ⟨b, hb, fun x => (e x).trans or_comm⟩
  · exact absurd (t ▸ h) (od_self hm)
  · exact k' n m hn t h

theorem base_index_table : all 133 (fun n => all n fun m => cond (od n m) (all m fun l => cond (od n l) (cond (od m l) (Bool.not (all 440 fun b => Bool.not (cond (Nat.ble 366 b)
      (Nat.beq (blk b) (Nat.lor (Nat.shiftLeft 1 n) (Nat.lor (Nat.shiftLeft 1 m) (Nat.shiftLeft 1 l)))) false))) true) true) true) = true := by
    decide +kernel

theorem base_index' : ∀ n m l, n < 133 → m < n → l < m → od n m = true → od n l = true → od m l = true →
    ∃ b, 366 ≤ b ∧ b < 440 ∧ ∀ x, bit (blk b) x = true ↔ x = n ∨ x = m ∨ x = l := by
  intro n m l hn hm hl h1 h2 h3
  have k := base_index_table
  have q := all_iff (all_iff k n hn) m hm
  simp only [h1, Bool.cond_true] at q
  have q := all_iff q l hl
  simp only [h2, h3, Bool.cond_true] at q
  obtain ⟨b, hb, e⟩ := all_not q
  rw [cnd, Nat.ble_eq, Nat.beq_eq] at e
  exact ⟨b, e.1, hb, fun x => by rw [e.2, bit_lor, bit_lor, bit_one, bit_one, bit_one, eq_comm, @eq_comm _ m, @eq_comm _ l]⟩

set_option maxHeartbeats 1000000 in
/-- Every base among the 133 rays is one of the 74. -/
theorem base_index {n m l : Nat} (hn : n < 133) (hm : m < 133) (hl : l < 133) (h1 : od n m = true) (h2 : od n l = true) (h3 : od m l = true) :
    ∃ b, 366 ≤ b ∧ b < 440 ∧ ∀ x, bit (blk b) x = true ↔ x = n ∨ x = m ∨ x = l := by
  have k' := base_index'
  have c1 := od_comm n m ▸ h1; have c2 := od_comm n l ▸ h2; have c3 := od_comm m l ▸ h3
  rcases lt_trichotomy n m with a | a | a
  · rcases lt_trichotomy m l with b | b | b
    · obtain ⟨b, b1, b2, e⟩ := k' l m n hl b a c3 c2 c1; exact ⟨b, b1, b2, fun x => (e x).trans (by tauto)⟩
    · exact absurd (b ▸ h3) (od_self hl)
    · rcases lt_trichotomy n l with c | c | c
      · obtain ⟨b, b1, b2, e⟩ := k' m l n hm b c h3 c1 c2; exact ⟨b, b1, b2, fun x => (e x).trans (by tauto)⟩
      · exact absurd (c ▸ h2) (od_self hl)
      · obtain ⟨b, b1, b2, e⟩ := k' m n l hm a c c1 h3 h2; exact ⟨b, b1, b2, fun x => (e x).trans (by tauto)⟩
  · exact absurd (a ▸ h1) (od_self hm)
  · rcases lt_trichotomy m l with b | b | b
    · rcases lt_trichotomy n l with c | c | c
      · obtain ⟨b, b1, b2, e⟩ := k' l n m hl c a c2 c3 h1; exact ⟨b, b1, b2, fun x => (e x).trans (by tauto)⟩
      · exact absurd (c ▸ h2) (od_self hl)
      · obtain ⟨b, b1, b2, e⟩ := k' n l m hn c b h2 h1 c3; exact ⟨b, b1, b2, fun x => (e x).trans (by tauto)⟩
    · exact absurd (b ▸ h3) (od_self hl)
    · exact k' n m l hn a b h1 h2 h3

def bsk (b k : Nat) : Nat := Nat.land (Nat.shiftRight (ent bsT 24 0xffffff (Nat.sub b 366)) (Nat.mul 8 k)) 255
/-- The 74 bases are bases. -/
theorem base_rays {b : Nat} (h1 : 366 ≤ b) (h2 : b < 440) : ∃ p q r, p < 133 ∧ q < 133 ∧ r < 133 ∧
    od p q = true ∧ od p r = true ∧ od q r = true ∧ ∀ x, bit (blk b) x = true ↔ x = p ∨ x = q ∨ x = r := by
  have k : ∀ b, b < 440 → 366 ≤ b → bsk b 0 < 133 ∧ bsk b 1 < 133 ∧ bsk b 2 < 133 ∧ od (bsk b 0) (bsk b 1) = true ∧ od (bsk b 0) (bsk b 2) = true ∧ od (bsk b 1) (bsk b 2) = true ∧
      blk b = Nat.lor (Nat.shiftLeft 1 (bsk b 0)) (Nat.lor (Nat.shiftLeft 1 (bsk b 1)) (Nat.shiftLeft 1 (bsk b 2))) := by decide +kernel
  obtain ⟨a1, a2, a3, a4, a5, a6, e⟩ := k b h2 h1
  exact ⟨_, _, _, a1, a2, a3, a4, a5, a6, fun x => by rw [e, bit_lor, bit_lor, bit_one, bit_one, bit_one, eq_comm, @eq_comm _ (bsk b 1), @eq_comm _ (bsk b 2)]⟩

instance (i j k : Fin 3) : Decidable (D i j k) := by unfold D; infer_instance

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1000000
theorem axis_ray : ∀ i : Fin 3, cab i.val i ≠ 0 ∧ ∀ j, j ≠ i → cab i.val j = 0 := by decide +kernel
theorem plane_ray : ∀ i j k : Fin 3, D i j k → ∀ m, m < 5 → ∀ s : Bool, ∃ n, n < 133 ∧ cab n i = 0 ∧ cab n j = m + 1 ∧ cab n k = 1 ∧
    (cng n j == cng n k) = s := by decide +kernel
/-- Exponents `t - 2` for `t = 0, …, 6`. -/
theorem interior_ray : ∀ i j k : Fin 3, D i j k → ∀ t, t < 7 → ∀ s s' : Bool, ∃ n, n < 133 ∧ cab n i + 2 = cab n j + t ∧ cab n k = cab n j ∧ cab n i ≠ 0 ∧ cab n j ≠ 0 ∧
    (cng n i == cng n j) = s ∧ (cng n k == cng n j) = s' := by decide +kernel
/-- The numbers are normalised: least nonzero one 1, first nonzero one positive. -/
theorem ray_normal : ∀ n, n < 133 → (∃ i : Fin 3, cab n i = 1) ∧ (∀ i, cab n i = 0 → cng n i = false) ∧
    ∃ i : Fin 3, cab n i ≠ 0 ∧ cng n i = false ∧ ∀ j, j < i → cab n j = 0 := by decide +kernel
theorem ray_code : ∀ n, n < 133 → ∀ m, m < n → ¬(cab n 0 = cab m 0 ∧ cab n 1 = cab m 1 ∧ cab n 2 = cab m 2 ∧
    cng n 0 = cng m 0 ∧ cng n 1 = cng m 1 ∧ cng n 2 = cng m 2) := by decide +kernel
/-- No ray is listed twice. -/
theorem ray_unique {n m : Nat} (hn : n < 133) (hm : m < 133) (z : ∀ i : Fin 3, cab n i = 0 ↔ cab m i = 0)
    (e : ∀ i j : Fin 3, cab n i ≠ 0 → cab n j ≠ 0 → cab n i + cab m j = cab n j + cab m i ∧ (cng n i = cng n j ↔ cng m i = cng m j)) : n = m := by
  obtain ⟨⟨a, ha⟩, z1, f, f1, f2, f3⟩ := ray_normal n hn
  obtain ⟨⟨b, hb⟩, z2, g, g1, g2, g3⟩ := ray_normal m hm
  have fg : f = g := by
    rcases lt_trichotomy f g with h | h | h
    · exact absurd ((z f).2 (g3 f h)) f1
    · exact h
    · exact absurd ((z g).1 (f3 g h)) g1
  subst fg
  have c1 : ∀ i, cab n i = cab m i := by
    intro i
    by_cases h : cab n i = 0
    · rw [h, (z i).1 h]
    have h' := (z i).not.1 h
    have ma := (z a).not.1 (by omega); have nb := (z b).not.2 (by omega)
    have x := (e i a h (by omega)).1; have y := (e i b h nb).1
    omega
  have c2 : ∀ i, cng n i = cng m i := by
    intro i
    by_cases h : cab n i = 0
    · rw [z1 i h, z2 i ((z i).1 h)]
    have := (e i f h f1).2
    rw [f2, g2] at this
    cases p : cng n i <;> cases q : cng m i <;> simp_all
  have all : cab n 0 = cab m 0 ∧ cab n 1 = cab m 1 ∧ cab n 2 = cab m 2 ∧
    cng n 0 = cng m 0 ∧ cng n 1 = cng m 1 ∧ cng n 2 = cng m 2 := ⟨c1 _, c1 _, c1 _, c2 _, c2 _, c2 _⟩
  rcases lt_trichotomy n m with h | h | h
  · obtain ⟨p1, p2, p3, p4, p5, p6⟩ := all
    exact absurd ⟨p1.symm, p2.symm, p3.symm, p4.symm, p5.symm, p6.symm⟩ (ray_code m hm n h)
  · exact h
  · exact absurd all (ray_code n hn m h)
/-- Ranges of the exponents. -/
theorem ray_range : ∀ n, n < 133 → ∀ i j k : Fin 3, D i j k →
    (cab n i = 0 → cab n j ≤ cab n k + 4) ∧ (cab n i ≠ 0 → cab n j ≠ 0 → cab n k = cab n j → cab n j ≤ cab n i + 2 ∧ cab n i ≤ cab n j + 4) := by
  decide +kernel
/-- Beyond the first nine rays: no axis, no diagonal; `LV`: no plane ray of level 3 or 4. -/
theorem ray_late : ∀ n, n < 133 → 9 ≤ n → ∀ i j k : Fin 3, D i j k → cab n i = 0 → cab n j ≠ 0 ∧ cab n j ≠ cab n k ∧
    (bit LV n = true → cab n j ≤ cab n k + 2) := by
  decide +kernel
/-- The rule of a test at ray `n` for the parity bit `o`: not selected if the axis is `i`; if it is `j` selected iff `o = 1`; if it is `k` selected iff `o = 0`. -/
def ruleAt (M : Nat → Nat → Nat) (o n : Nat) (i j k : Fin 3) : Bool :=
  !(bit (M i o) n) && (bit (M j o) n == Nat.beq o 1) && (bit (M k o) n == Nat.beq o 0)
/-- Level 3 or 4, and the rule for both values of the parity bit. -/
def ruleOK (n : Nat) (i j k : Fin 3) : Bool :=
  (Nat.beq (cab n j) (cab n k + 3) && bit L3 n && ruleAt M3 0 n i j k && ruleAt M3 1 n i j k) ||
  (Nat.beq (cab n j) (cab n k + 4) && bit L4 n && ruleAt M4 0 n i j k && ruleAt M4 1 n i j k)
/-- The rule at the plane rays of levels 3 and 4: none in the plane `A`; elsewhere the parity bit decides whether the coordinate `A` is the larger one. -/
theorem ray_rule : ∀ n, n < 133 → ∀ i j k : Fin 3, D i j k → (cab n i = 0 ∧ cab n k ≠ 0 ∧ cab n k + 3 ≤ cab n j) → ruleOK n i j k = true := by
  decide +kernel

end EqualProducts
