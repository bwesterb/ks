import TwoPrimePentagons.Descent
import TwoPrimePentagons.Lift
import TwoPrimePentagons.Block

/-!
# The five kinds of position (math-model 110f, sections 1 and 2)
-/

open PrimeClearing

namespace TwoPrimePentagons

theorem p3 : Nat.Prime 3 := by norm_num
theorem p5 : Nat.Prime 5 := by norm_num

/-- The order at `q`. -/
noncomputable def o (q : ℕ) (x : ℚ) : ℤ := padicValRat q x

theorem o_norm {q : ℕ} (hq : q.Prime) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (h : padicNorm q x = padicNorm q y) : o q x = o q y := by
  have q1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx, padicNorm.eq_zpow_of_nonzero hy] at h
  have := zpow_right_injective₀ (by linarith) q1.ne' h
  unfold o; linarith

theorem o_val {q : ℕ} (hq : q.Prime) (c : ℕ) {m n : ℤ} (hm : ¬(q : ℤ) ∣ m) (hn : ¬(q : ℤ) ∣ n) : o q ((q : ℚ) ^ c * (m / n)) = c := by
  haveI := Fact.mk hq
  have m0 : (m : ℚ) ≠ 0 := by exact_mod_cast fun e : m = 0 => hm (e ▸ dvd_zero _)
  have n0 : (n : ℚ) ≠ 0 := by exact_mod_cast fun e : n = 0 => hn (e ▸ dvd_zero _)
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  unfold o
  rw [padicValRat.mul (pow_ne_zero _ q0) (div_ne_zero m0 n0), padicValRat.pow, padicValRat.div m0 n0, padicValRat.self hq.one_lt, padicValRat.of_int, padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd hm, padicValInt.eq_zero_of_not_dvd hn]; simp

theorem o_nonneg {q : ℕ} (hq : q.Prime) {x : ℚ} (hx : x ≠ 0) (h : At q x) : 0 ≤ o q x := by
  have q1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  rw [at_iff hq, padicNorm.eq_zpow_of_nonzero hx, ← zpow_zero (q : ℚ), zpow_le_zpow_iff_right₀ q1] at h
  unfold o; linarith

theorem ord_nat {q : ℕ} (hq : q.Prime) (q3 : 3 ≤ q) {k : ℕ} (hk : 0 < k) : Ord q k (o q k) := by
  haveI := Fact.mk hq
  have e : o q (k : ℚ) = (padicValNat q k : ℤ) := by unfold o; exact padicValRat.of_nat
  rw [e]
  have dv : q ^ padicValNat q k ∣ k := pow_padicValNat_dvd
  rcases Nat.lt_or_ge (padicValNat q k) 1 with h | h
  · left; omega
  have d1 : q ∣ k := (dvd_pow_self q (by omega)).trans dv
  have le := Nat.le_of_dvd hk dv
  rcases Nat.lt_or_ge (padicValNat q k) 2 with h2 | h2
  · right; left; exact ⟨by omega, by exact_mod_cast Nat.le_of_dvd hk d1, by exact_mod_cast d1⟩
  · right; right
    have g : ∀ v : ℕ, 2 ≤ v → 4 * v + 1 ≤ 3 ^ v ∧ 9 ≤ 3 ^ v := fun v hv => by
      induction v, hv using Nat.le_induction with
      | base => norm_num
      | succ v hv ih => rw [pow_succ]; omega
    have := (g _ h2); have m := Nat.pow_le_pow_left q3 (padicValNat q k)
    exact ⟨by omega, by omega, by omega, by exact_mod_cast d1⟩

/-- The rational part of the powers is given by `T`. -/
theorem pw_T {p d a0 b0 : ℤ} (pn : p ≠ 0) (n0 : a0 ^ 2 + d * b0 ^ 2 = p ^ 2) (k : ℕ) : 2 * ((pw d a0 b0 k).1 : ℚ) / (p : ℚ) ^ k = T (2 * a0 / p) k := by
  have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast pn
  have n0' : (a0 : ℚ) ^ 2 + d * b0 ^ 2 = p ^ 2 := by exact_mod_cast n0
  suffices h : 2 * ((pw d a0 b0 k).1 : ℚ) / (p : ℚ) ^ k = T (2 * a0 / p) k ∧ 2 * ((pw d a0 b0 (k + 1)).1 : ℚ) / (p : ℚ) ^ (k + 1) = T (2 * a0 / p) (k + 1) from h.1
  induction k with
  | zero => exact ⟨by rw [T_zero]; simp [pw], by rw [T_one]; simp [pw]⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [T_add, ← ih.1, ← ih.2]
    have e : ((pw d a0 b0 (k + 2)).1 : ℚ) = 2 * a0 * (pw d a0 b0 (k + 1)).1 - p ^ 2 * (pw d a0 b0 k).1 := by
      rw [← n0']; simp only [pw]; push_cast; ring
    rw [show k + 1 + 1 = k + 2 from rfl, e]; field_simp; ring

/-- A rational number whose square times one of the five lengths is an integer is an integer. -/
theorem int_of_sq {d : ℤ} (hd : d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 6) {m : ℚ} {z : ℤ} (h : (d : ℚ) * m ^ 2 = z) : ∃ n : ℤ, m = n := by
  refine ⟨m.num, ?_⟩
  have e : d * m.num ^ 2 = z * (m.den : ℤ) ^ 2 := by
    have n := Rat.mul_den_eq_num m
    have : (d : ℚ) * (m.num : ℚ) ^ 2 = z * (m.den : ℚ) ^ 2 := by rw [← n, ← h]; ring
    exact_mod_cast this
  have cop : IsCoprime ((m.den : ℤ) ^ 2) (m.num ^ 2) := (Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_comm]; simpa [Int.gcd] using m.reduced)).pow
  have dv : (m.den : ℤ) ^ 2 ∣ d := cop.dvd_of_dvd_mul_right ⟨z, by rw [e]; ring⟩
  have pos := m.den_pos
  have le := Int.le_of_dvd (by omega) dv
  have : m.den ≤ 2 := by
    by_contra k
    have k : (3 : ℤ) ≤ m.den := by exact_mod_cast not_le.1 k
    nlinarith [show d ≤ 6 by omega]
  have one : m.den = 1 := by
    have : m.den = 1 ∨ m.den = 2 := by omega
    rcases this with h | h
    · exact h
    · rw [h] at dv; norm_num at dv; omega
  exact ((Rat.den_eq_one_iff m).1 one).symm

/-- The trace is an integer: a quarter, a half, or three quarters. -/
def Quarter (t : ℚ) : Prop := t = 1 / 4 ∨ t = 1 / 2 ∨ t = 3 / 4

theorem quarter_of_int {t : ℚ} (t0 : 0 < t) (t1 : t < 1) {n : ℤ} (h : 4 * t - 2 = n) : Quarter t := by
  have a : n < 2 := by exact_mod_cast (show (n : ℚ) < 2 by linarith)
  have b : -2 < n := by exact_mod_cast (show (-2 : ℚ) < n by linarith)
  have : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  unfold Quarter
  rcases this with e | e | e <;> rw [e] at h <;> push_cast at h
  exacts [Or.inl (by linarith), Or.inr (Or.inl (by linarith)), Or.inr (Or.inr (by linarith))]

/-- A rational number integral away from `p` is an integer divided by a power of `p`, in lowest terms. -/
theorem prime_power {p : ℕ} (hp : p.Prime) {x : ℚ} (h : ∀ r : ℕ, r.Prime → r ≠ p → At r x) : ∃ (k : ℕ) (n : ℤ), x * (p : ℚ) ^ k = n ∧ (k ≠ 0 → ¬(p : ℤ) ∣ n) := by
  have pd : x.den = p ^ x.den.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd x.den_nz fun {r} hr d => by_contra fun e => h r hr e d
  refine ⟨x.den.primeFactorsList.length, x.num, ?_, fun k0 d => ?_⟩
  · have := Rat.mul_den_eq_num x; rw [pd] at this; exact_mod_cast this
  · have := Nat.dvd_gcd (Int.natCast_dvd.1 d) ((dvd_pow_self p k0).trans (dvd_of_eq pd.symm))
    rw [x.reduced.gcd_eq_one] at this; exact hp.one_lt.ne' (Nat.dvd_one.1 this)

/-- **Section 1**: a position with label `d` whose trace is integral away from `p`. -/
theorem shape {p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) {d : ℤ} (hd : d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 6) {t s : ℚ} (t0 : 0 < t) (t1 : t < 1) (ts : t * (1 - t) = d * s ^ 2) (h : ∀ r : ℕ, r.Prime → r ≠ p → At r (4 * t)) :
    Quarter t ∨ ∃ (k : ℕ) (a b : ℤ), 0 < k ∧ a ^ 2 + d * b ^ 2 = (p : ℤ) ^ (2 * k) ∧ ¬(p : ℤ) ∣ a ∧ (2 * t - 1) * (p : ℚ) ^ k = a := by
  obtain ⟨k, n, e, np⟩ := prime_power hp (x := 4 * t - 2) fun r hr ne => at_sub hr (h r hr ne) (by simpa using at_int hr 2)
  by_cases k0 : k = 0
  · subst k0; exact Or.inl (quarter_of_int t0 t1 (n := n) (by simpa using e))
  right
  have np := np k0
  have eq1 : (d : ℚ) * (4 * s * (p : ℚ) ^ k) ^ 2 = ((4 * (p : ℤ) ^ (2 * k) - n ^ 2 : ℤ) : ℚ) := by
    push_cast; rw [← e, pow_mul' (p : ℚ) 2 k]; linear_combination (-16 * ((p : ℚ) ^ k) ^ 2) * ts
  obtain ⟨m, hm⟩ := int_of_sq hd eq1
  rw [hm] at eq1
  have eq2 : n ^ 2 + d * m ^ 2 = 4 * (p : ℤ) ^ (2 * k) := by have : d * m ^ 2 = 4 * (p : ℤ) ^ (2 * k) - n ^ 2 := by exact_mod_cast eq1
                                                             linarith
  -- both even
  have ev : 2 ∣ n ∧ 2 ∣ m := by
    have z : ((n ^ 2 + d * m ^ 2 : ℤ) : ZMod 4) = 0 := by rw [eq2]; push_cast; rw [show (4 : ZMod 4) = 0 from rfl]; ring
    have dec : ∀ x y : ZMod 4, (x ^ 2 + 1 * y ^ 2 = 0 ∨ x ^ 2 + 2 * y ^ 2 = 0 ∨ x ^ 2 + 5 * y ^ 2 = 0 ∨ x ^ 2 + 6 * y ^ 2 = 0) → (x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2) := by decide
    have := dec n m (by push_cast at z; rcases hd with e | e | e | e <;> subst e <;> push_cast at z; exacts [Or.inl z, Or.inr (Or.inl z), Or.inr (Or.inr (Or.inl z)), Or.inr (Or.inr (Or.inr z))])
    have cv : ∀ x : ℤ, ((x : ZMod 4) = 0 ∨ (x : ZMod 4) = 2) → 2 ∣ x := fun x hx => by
      rcases hx with hx | hx
      · have := (ZMod.intCast_zmod_eq_zero_iff_dvd x 4).1 hx; omega
      · have : ((x - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hx]; ring
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 this; omega
    exact ⟨cv n this.1, cv m this.2⟩
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := ev
  refine ⟨k, a, b, Nat.pos_of_ne_zero k0, by linarith, fun q => np (q.mul_left _), ?_⟩
  push_cast at e; linarith

/-- The value of `t` at a position of label `d` with denominator `p ^ k`. -/
def Value (d p a0 b0 : ℤ) (k : ℕ) (t : ℚ) : Prop := ∃ u v : ℤ, u ^ 2 + d * v ^ 2 = 1 ∧ (2 * t - 1) * (p : ℚ) ^ k = ((u * (pw d a0 b0 k).1 - d * v * (pw d a0 b0 k).2 : ℤ) : ℚ)

/-- **Section 2 in one statement**: the orders at a position with a denominator, from the basic solution and its behaviour at the other prime. -/
theorem orders {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (p2 : p ≠ 2) (q2 : q ≠ 2) (pq : p ≠ q) {d a0 b0 : ℤ} (n0 : a0 ^ 2 + d * b0 ^ 2 = (p : ℤ) ^ 2) (ha : ¬(p : ℤ) ∣ a0) (hb : ¬(p : ℤ) ∣ b0) (hd : ¬(p : ℤ) ∣ d)
    (c : ℕ) {t : ℚ} (t0 : 0 < t) (t1 : t < 1) {k : ℕ} (k0 : 0 < k) {a b : ℤ} (ab : a ^ 2 + d * b ^ 2 = (p : ℤ) ^ (2 * k)) (na : ¬(p : ℤ) ∣ a) (ta : (2 * t - 1) * (p : ℚ) ^ k = a)
    (other : ∀ u v : ℤ, u ^ 2 + d * v ^ 2 = 1 → (q : ℤ) ∣ (p : ℤ) ^ k - (u * (pw d a0 b0 k).1 - d * v * (pw d a0 b0 k).2) →
      o q (((p : ℤ) ^ k - (u * (pw d a0 b0 k).1 - d * v * (pw d a0 b0 k).2) : ℤ) : ℚ) = c + 2 * o q k) :
    Value d p a0 b0 k t ∧ o p t = -k ∧ o p (1 - t) = -k ∧ 0 ≤ o q t ∧ (o q (1 - t) = 0 ∨ o q (1 - t) = c + 2 * o q k) := by
  haveI := Fact.mk hp; haveI := Fact.mk hq
  have hpZ := Nat.prime_iff_prime_int.1 hp
  have hqZ := Nat.prime_iff_prime_int.1 hq
  have two : ∀ {r : ℕ}, r.Prime → r ≠ 2 → ¬(r : ℤ) ∣ 2 := fun hr r2 h => r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (by exact_mod_cast h))
  have pQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have pk : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ pQ
  have q_pk : ¬(q : ℤ) ∣ (p : ℤ) ^ k := fun h => pq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (by exact_mod_cast hqZ.dvd_of_dvd_pow h)).symm
  obtain ⟨u, v, s, un, -, e1, -⟩ := descent hpZ (two hp p2) n0 ha hb hd k a b ab fun _ => na
  have p_pk : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self _ k0.ne'
  have et : t = (((p : ℤ) ^ k + a : ℤ) : ℚ) / ((2 * (p : ℤ) ^ k : ℤ) : ℚ) := by push_cast; rw [← ta]; field_simp; ring
  have et' : 1 - t = (((p : ℤ) ^ k - a : ℤ) : ℚ) / ((2 * (p : ℤ) ^ k : ℤ) : ℚ) := by push_cast; rw [← ta]; field_simp; ring
  have n1 : ((p : ℤ) ^ k + a : ℤ) ≠ 0 := fun e => by rw [e] at et; simp at et; linarith
  have n2 : ((p : ℤ) ^ k - a : ℤ) ≠ 0 := fun e => by rw [e] at et'; simp at et'; linarith
  have den : ((2 * (p : ℤ) ^ k : ℤ) : ℚ) ≠ 0 := by push_cast; positivity
  have ov : ∀ r : ℕ, r.Prime → ∀ {m : ℤ}, ¬(r : ℤ) ∣ m → o r (m : ℚ) = 0 := fun r hr m hm => by
    have := o_val hr 0 hm (n := 1) (fun h => hr.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h))); simpa using this
  have odiv : ∀ r : ℕ, r.Prime → ∀ {x y : ℚ}, x ≠ 0 → y ≠ 0 → o r (x / y) = o r x - o r y := fun r hr x y hx hy => by haveI := Fact.mk hr; exact padicValRat.div hx hy
  have denp : o p ((2 * (p : ℤ) ^ k : ℤ) : ℚ) = k := by
    have := o_val hp k (two hp p2) (n := 1) (fun h => hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h)))
    rw [← this]; congr 1; push_cast; ring
  have denq : o q ((2 * (p : ℤ) ^ k : ℤ) : ℚ) = 0 := ov q hq fun h => (hqZ.dvd_or_dvd h).elim (two hq q2) q_pk
  have cst : ∀ {m : ℤ}, m ≠ 0 → (m : ℚ) ≠ 0 := fun h => by exact_mod_cast h
  refine ⟨⟨u, v, un, by rw [← e1, ← ta]; push_cast; ring⟩, ?_, ?_, ?_, ?_⟩
  · rw [et, odiv p hp (cst n1) den, ov p hp (fun h => na ((dvd_add_right p_pk).1 h)), denp]; ring
  · rw [et', odiv p hp (cst n2) den, ov p hp (fun h => na ((dvd_sub_right p_pk).1 h)), denp]; ring
  · rw [et, odiv q hq (cst n1) den, denq, sub_zero]; exact o_nonneg hq (cst n1) (at_int hq _)
  · rw [et', odiv q hq (cst n2) den, denq, sub_zero]
    by_cases h : (q : ℤ) ∣ (p : ℤ) ^ k - a
    · right; rw [e1] at h ⊢; exact other u v un h
    · left; exact ov q hq h

/-- The order of `p ^ k - a` for the basic solution itself. -/
theorem lifted {p q : ℕ} (p0 : p ≠ 0) (hq : q.Prime) (q2 : q ≠ 2) (pq : ¬(q : ℤ) ∣ p) {d a0 b0 : ℤ} (n0 : a0 ^ 2 + d * b0 ^ 2 = (p : ℤ) ^ 2) (h35 : q = 3 ∨ q = 5) {c : ℕ} (c1 : 1 ≤ c) {m n : ℤ} (hm : ¬(q : ℤ) ∣ m) (hn : ¬(q : ℤ) ∣ n)
    (D : 2 - 2 * (a0 : ℚ) / p = (q : ℚ) ^ c * (m / n)) (h3 : q = 3 → padicNorm q (3 - (2 - 2 * (a0 : ℚ) / p)) = (q : ℚ)⁻¹) {k : ℕ} (k0 : 0 < k) :
    o q (((p : ℤ) ^ k - (pw d a0 b0 k).1 : ℤ) : ℚ) = c + 2 * o q k := by
  haveI := Fact.mk hq
  have q1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  have q0 : (q : ℚ) ≠ 0 := by positivity
  have pQ : (p : ℚ) ≠ 0 := by exact_mod_cast p0
  have m0 : (m : ℚ) ≠ 0 := by exact_mod_cast fun e : m = 0 => hm (e ▸ dvd_zero _)
  have n0' : (n : ℚ) ≠ 0 := by exact_mod_cast fun e : n = 0 => hn (e ▸ dvd_zero _)
  have D0 : 2 - 2 * (a0 : ℚ) / p ≠ 0 := by rw [D]; exact mul_ne_zero (pow_ne_zero _ q0) (div_ne_zero m0 n0')
  have oD : o q (2 - 2 * (a0 : ℚ) / p) = c := by rw [D]; exact o_val hq c hm hn
  have small : padicNorm q (2 - 2 * (a0 : ℚ) / p) ≤ (q : ℚ)⁻¹ := by
    rw [padicNorm.eq_zpow_of_nonzero D0, show padicValRat q (2 - 2 * (a0 : ℚ) / p) = c from oD, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ q1.le (by omega)
  have L := lift hq h35 small h3 k k0
  have pT := pw_T (p := (p : ℤ)) (by exact_mod_cast p0) n0 k
  push_cast at pT
  have kQ : (k : ℚ) ≠ 0 := by exact_mod_cast k0.ne'
  have e : (((p : ℤ) ^ k - (pw d a0 b0 k).1 : ℤ) : ℚ) = (p : ℚ) ^ k / 2 * (2 - T (2 * a0 / p) k) := by push_cast; rw [← pT]; field_simp
  have unit : padicNorm q ((p : ℚ) ^ k / 2) = 1 := by
    have a : ¬(q : ℤ) ∣ (p : ℤ) ^ k := fun h => pq ((Nat.prime_iff_prime_int.1 hq).dvd_of_dvd_pow h)
    have b : ¬(q : ℤ) ∣ 2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (by exact_mod_cast h))
    have a' := (padicNorm.int_eq_one_iff (p := q) _).2 a; have b' := (padicNorm.int_eq_one_iff (p := q) _).2 b
    push_cast at a' b'; rw [padicNorm.div, a', b']; norm_num
  have nk : padicNorm q k ≠ 0 := padicNorm.nonzero kQ
  have T0 : 2 - T (2 * a0 / p) k ≠ 0 := fun h => by
    rw [h, padicNorm.zero] at L; exact mul_ne_zero (padicNorm.nonzero D0) (pow_ne_zero 2 nk) L.symm
  rw [o_norm hq (y := (2 - 2 * (a0 : ℚ) / p) * (k : ℚ) ^ 2) (by rw [e]; exact mul_ne_zero (by positivity) T0) (mul_ne_zero D0 (pow_ne_zero 2 kQ))
    (by rw [e, padicNorm.mul, unit, one_mul, L, padicNorm.mul, pow_two, pow_two, padicNorm.mul])]
  unfold o at *
  rw [padicValRat.mul D0 (pow_ne_zero 2 kQ), padicValRat.pow, oD]; push_cast; ring
end TwoPrimePentagons
