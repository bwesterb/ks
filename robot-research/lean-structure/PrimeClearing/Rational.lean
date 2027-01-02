import PrimeClearing.Star
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Clearing primes for rational vectors (math-model 110e, section 1)
-/

open PrimeRetraction Matrix

namespace PrimeClearing

/-- The rational number `r` is integral at `q`: its denominator is not divisible by `q`. -/
def At (q : ℕ) (r : ℚ) : Prop := ¬q ∣ r.den

/-- Vectors with rational coordinates. -/
abbrev Q3 := Fin 3 → ℚ

/-- The ordinary dot product. -/
def dq (x y : Q3) : ℚ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- A vector is integral at `q`. -/
def AtV (q : ℕ) (x : Q3) : Prop := ∀ k, At q (x k)

theorem at_iff {q : ℕ} (hq : q.Prime) (r : ℚ) : At q r ↔ padicNorm q r ≤ 1 := by
  haveI := Fact.mk hq
  have d : padicNorm q r = padicNorm q r.num / padicNorm q r.den := by rw [← padicNorm.div]; congr 1; exact (Rat.num_div_den r).symm
  constructor
  · intro h
    rw [d, (padicNorm.nat_eq_one_iff r.den).2 h, div_one]; exact padicNorm.of_int _
  · intro h k
    have n : ¬(q : ℤ) ∣ r.num := fun n => by
      have := Nat.dvd_gcd (Int.natCast_dvd.1 n) k
      rw [r.reduced.gcd_eq_one] at this
      exact hq.one_lt.ne' (Nat.dvd_one.1 this)
    rw [d, (padicNorm.int_eq_one_iff _).2 n] at h
    have l := (padicNorm.nat_lt_one_iff (p := q) r.den).2 k
    have p : 0 < padicNorm q (r.den : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero (by exact_mod_cast r.den_nz)).symm
    rw [div_le_one p] at h
    linarith

section basic
variable {q : ℕ} (hq : q.Prime)
include hq

theorem at_mul {a b : ℚ} (ha : At q a) (hb : At q b) : At q (a * b) := by
  haveI := Fact.mk hq
  rw [at_iff hq] at *; rw [padicNorm.mul]; exact mul_le_one₀ ha (padicNorm.nonneg _) hb

theorem at_add {a b : ℚ} (ha : At q a) (hb : At q b) : At q (a + b) := by
  haveI := Fact.mk hq
  rw [at_iff hq] at *; exact padicNorm.nonarchimedean.trans (max_le ha hb)

theorem at_neg {a : ℚ} (ha : At q a) : At q (-a) := by
  rw [at_iff hq] at *; rwa [padicNorm.neg]

theorem at_sub {a b : ℚ} (ha : At q a) (hb : At q b) : At q (a - b) := by
  rw [sub_eq_add_neg]; exact at_add hq ha (at_neg hq hb)

theorem at_int (n : ℤ) : At q n := by
  haveI := Fact.mk hq
  rw [at_iff hq]; exact padicNorm.of_int n

theorem at_nat (n : ℕ) : At q n := by exact_mod_cast at_int hq n

theorem at_pow {a : ℚ} (ha : At q a) (n : ℕ) : At q (a ^ n) := by
  induction n with
  | zero => simpa using at_int hq 1
  | succ n ih => rw [pow_succ]; exact at_mul hq ih ha

theorem at_sq {a : ℚ} : At q (a ^ 2) ↔ At q a := by
  refine ⟨fun h => ?_, fun h => at_pow hq h 2⟩
  haveI := Fact.mk hq
  rw [at_iff hq] at *; rw [pow_two, padicNorm.mul] at h
  by_contra k; push Not at k; nlinarith

/-- A factor that is a unit at `q` can be cancelled. -/
theorem at_cancel {n : ℤ} (hn : ¬(q : ℤ) ∣ n) {a : ℚ} (h : At q (n * a)) : At q a := by
  haveI := Fact.mk hq
  rw [at_iff hq] at *; rwa [padicNorm.mul, (padicNorm.int_eq_one_iff n).2 hn, one_mul] at h

theorem at_div_pow {r : ℕ} (hr : r.Prime) (ne : q ≠ r) {a : ℚ} (h : At q a) (m : ℕ) : At q (a / (r : ℚ) ^ m) := by
  refine at_cancel hq (n := (r : ℤ) ^ m) (fun k => ne ?_) ?_
  · exact (Nat.prime_dvd_prime_iff_eq hq hr).1 (Int.natCast_dvd_natCast.1 ((Nat.prime_iff_prime_int.1 hq).dvd_of_dvd_pow k))
  · have : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
    push_cast; rwa [mul_div_cancel₀]; positivity

/-- An integer that is `q ^ n` times a number integral at `q`, up to a unit, is divisible by `q ^ n`. -/
theorem dvd_of_at {n : ℕ} {z : ℤ} {a : ℚ} (h : At q a) (e : (z : ℚ) = (q : ℚ) ^ n * a) : (q : ℤ) ^ n ∣ z := by
  haveI := Fact.mk hq
  have := (padicNorm.dvd_iff_norm_le (p := q) (n := n) (z := z)).2 (by
    have pw : ∀ n : ℕ, padicNorm q ((q : ℚ) ^ n) = (q : ℚ) ^ (-n : ℤ) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
        rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, ← _root_.zpow_neg_one, ← zpow_add₀ this]; congr 1; push_cast; ring
    rw [e, padicNorm.mul, pw]
    exact mul_le_of_le_one_right (by positivity) ((at_iff hq a).1 h))
  exact_mod_cast this

theorem at_dq {x y : Q3} (hx : AtV q x) (hy : AtV q y) : At q (dq x y) :=
  at_add hq (at_add hq (at_mul hq (hx 0) (hy 0)) (at_mul hq (hx 1) (hy 1))) (at_mul hq (hx 2) (hy 2))

theorem exists_level (x : Q3) : ∃ a : ℕ, AtV q ((q : ℚ) ^ a • x) := by
  have one : ∀ r : ℚ, ∃ a : ℕ, ∀ b, a ≤ b → At q ((q : ℚ) ^ b * r) := fun r => by
    refine ⟨r.den, fun b hb => ?_⟩
    obtain ⟨k, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd r.den_nz q hq.ne_one
    have kb : k ≤ b := by
      refine le_trans ?_ hb
      rw [e]; exact (Nat.lt_pow_self hq.one_lt).le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero q)))
    refine at_cancel hq (n := (m : ℤ)) (fun h => hm (Int.natCast_dvd_natCast.1 h)) ?_
    have d0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have : ((m : ℤ) : ℚ) * ((q : ℚ) ^ b * r) = ((q : ℤ) ^ (b - k) * r.num : ℤ) := by
      have e' : (r.den : ℚ) = (q : ℚ) ^ k * m := by exact_mod_cast e
      have s : (q : ℚ) ^ b = (q : ℚ) ^ (b - k) * (q : ℚ) ^ k := by rw [← pow_add]; congr 1; omega
      have n : (r.den : ℚ) * r = r.num := by rw [mul_comm]; exact Rat.mul_den_eq_num r
      push_cast; rw [s, ← n, e']; ring
    rw [this]; exact at_int hq _
  choose a ha using fun k => one (x k)
  exact ⟨a 0 + a 1 + a 2, fun k => ha k _ (by fin_cases k <;> simp <;> omega)⟩

end basic

open Classical in
/-- The **level** of a vector at `q`: the least `a` for which `q ^ a • x` is integral at `q`. -/
noncomputable def lev (q : ℕ) (x : Q3) : ℕ := if h : ∃ a : ℕ, AtV q ((q : ℚ) ^ a • x) then Nat.find h else 0

theorem lev_spec {q : ℕ} (hq : q.Prime) (x : Q3) : AtV q ((q : ℚ) ^ lev q x • x) := by
  classical
  have h := exists_level hq x
  rw [lev, dif_pos h]; exact Nat.find_spec h

theorem lev_le {q : ℕ} {x : Q3} {a : ℕ} (h : AtV q ((q : ℚ) ^ a • x)) : lev q x ≤ a := by
  classical
  rw [lev, dif_pos ⟨a, h⟩]; exact Nat.find_min' _ h

theorem lev_zero {q : ℕ} (hq : q.Prime) {x : Q3} : lev q x = 0 ↔ AtV q x := by
  refine ⟨fun h => ?_, fun h => Nat.le_zero.1 (lev_le (by simpa using h))⟩
  have := lev_spec hq x; rw [h] at this; simpa using this

/-- Integral multiples of the vectors `q ^ level • x`. -/
theorem integral_model {q : ℕ} (hq : q.Prime) {ι : Type} [Fintype ι] (x : ι → Q3) :
    ∃ N : ℤ, ¬(q : ℤ) ∣ N ∧ ∃ w : ι → Z3, (∀ i k, (w i k : ℚ) = N * ((q : ℚ) ^ lev q (x i) * x i k)) ∧ ∀ i, 0 < lev q (x i) → ¬Dvd q (w i) := by
  let D : ι → Fin 3 → ℕ := fun i k => ((q : ℚ) ^ lev q (x i) * x i k).den
  have hD : ∀ i k, ¬q ∣ D i k := fun i k => lev_spec hq (x i) k
  let N : ℕ := ∏ i, ∏ k, D i k
  have hN : ¬(q : ℤ) ∣ (N : ℤ) := fun h => by
    have h := Int.natCast_dvd_natCast.1 h
    obtain ⟨i, _, h⟩ := (Nat.prime_iff.1 hq).exists_mem_finset_dvd h
    obtain ⟨k, _, h⟩ := (Nat.prime_iff.1 hq).exists_mem_finset_dvd h
    exact hD i k h
  have dv : ∀ i k, D i k ∣ N := fun i k => (Finset.dvd_prod_of_mem (D i) (Finset.mem_univ k)).trans (Finset.dvd_prod_of_mem (fun i => ∏ k, D i k) (Finset.mem_univ i))
  have ex : ∀ i k, ∃ z : ℤ, (z : ℚ) = (N : ℤ) * ((q : ℚ) ^ lev q (x i) * x i k) := fun i k => by
    obtain ⟨c, hc⟩ := dv i k
    refine ⟨c * ((q : ℚ) ^ lev q (x i) * x i k).num, ?_⟩
    have n := Rat.mul_den_eq_num ((q : ℚ) ^ lev q (x i) * x i k)
    have hc' : ((N : ℤ) : ℚ) = ((q : ℚ) ^ lev q (x i) * x i k).den * c := by rw [Int.cast_natCast, hc, Nat.cast_mul]
    rw [hc']; push_cast; rw [← n]; ring
  choose w hw using ex
  refine ⟨N, hN, w, hw, fun i hi d => ?_⟩
  have := lev_le (q := q) (x := x i) (a := lev q (x i) - 1) fun k => by
    obtain ⟨c, hc⟩ := d k
    refine at_cancel hq hN ?_
    have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have e : ((N : ℤ) : ℚ) * (((q : ℚ) ^ (lev q (x i) - 1) • x i) k) = (c : ℤ) := by
      have h := hw i k
      rw [hc, show (q : ℚ) ^ lev q (x i) = q * (q : ℚ) ^ (lev q (x i) - 1) by rw [← pow_succ']; congr 1; omega] at h
      push_cast at h
      refine mul_left_cancel₀ q0 ?_
      rw [Pi.smul_apply, smul_eq_mul]; push_cast; linear_combination -h
    rw [e]; exact at_int hq _
  omega

/-- A rational change of orthonormal coordinates that is integral at all primes except `q`. -/
structure Turn (q : ℕ) (R : Matrix (Fin 3) (Fin 3) ℚ) : Prop where
  orth : R * Rᵀ = 1
  away : ∀ r : ℕ, r.Prime → r ≠ q → ∀ i j, At r (R i j)

/-- **Clearing one prime along one vector** of largest level. -/
theorem clear_one {q : ℕ} (hq : q.Prime) {ι : Type} [Fintype ι] (x : ι → Q3) (o : ι) (top : ∀ i, lev q (x i) ≤ lev q (x o)) (self : ∀ i, At q (dq (x i) (x i)))
    (cross : ∀ i, At q (dq (x i) (x o))) : ∃ R, Turn q R ∧ ∀ i, AtV q (R *ᵥ x i) := by
  obtain ⟨N, hN, w, hw, prim⟩ := integral_model hq x
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have dw : ∀ i j, ((dot (w i) (w j) : ℤ) : ℚ) = (q : ℚ) ^ (lev q (x i) + lev q (x j)) * (N * N * dq (x i) (x j)) := fun i j => by
    unfold dot dq; push_cast; rw [hw, hw, hw, hw, hw, hw, pow_add]; ring
  have NN : ∀ {a}, At q a → At q ((N : ℚ) * N * a) := fun h => at_mul hq (at_mul hq (at_int hq N) (at_int hq N)) h
  obtain ⟨C, m, CC, hC⟩ := star (Nat.prime_iff_prime_int.1 hq) (by exact_mod_cast hq.pos) o (lev q (x o)) w (fun i => lev q (x i)) rfl top prim
    (fun i => by rw [two_mul]; exact dvd_of_at hq (NN (self i)) (dw i i)) (fun i => dvd_of_at hq (NN (cross i)) (dw i o))
  have qm : (q : ℚ) ^ m ≠ 0 := pow_ne_zero _ q0
  refine ⟨Matrix.of fun i j => (C i j : ℚ) / (q : ℚ) ^ m, ⟨?_, fun r hr ne i j => at_div_pow hr hq ne (at_int hr _) m⟩, fun i k => ?_⟩
  · ext i j
    have h := congrFun (congrFun CC i) j
    rw [sc, Matrix.mul_apply, Fin.sum_univ_three] at h
    have h : C i 0 * C j 0 + C i 1 * C j 1 + C i 2 * C j 2 = if i = j then (q : ℤ) ^ (2 * m) else 0 := h
    have h' : (C i 0 : ℚ) * C j 0 + C i 1 * C j 1 + C i 2 * C j 2 = if i = j then (q : ℚ) ^ (2 * m) else 0 := by
      have := congrArg (Int.cast : ℤ → ℚ) h; push_cast at this; exact this
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    change (C i 0 : ℚ) / (q : ℚ) ^ m * (C j 0 / (q : ℚ) ^ m) + C i 1 / (q : ℚ) ^ m * (C j 1 / (q : ℚ) ^ m) + C i 2 / (q : ℚ) ^ m * (C j 2 / (q : ℚ) ^ m) = _
    have e : (C i 0 : ℚ) / (q : ℚ) ^ m * (C j 0 / (q : ℚ) ^ m) + C i 1 / (q : ℚ) ^ m * (C j 1 / (q : ℚ) ^ m) + C i 2 / (q : ℚ) ^ m * (C j 2 / (q : ℚ) ^ m) =
        (C i 0 * C j 0 + C i 1 * C j 1 + C i 2 * C j 2) / (q : ℚ) ^ (2 * m) := by rw [two_mul, pow_add]; field_simp
    rw [e, h']; split_ifs
    · exact div_self (pow_ne_zero _ q0)
    · exact zero_div _
  · obtain ⟨c, hc⟩ := hC i k
    have s : (C *ᵥ w i) k = C k 0 * w i 0 + C k 1 * w i 1 + C k 2 * w i 2 := by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [s] at hc
    have hc' : (C k 0 : ℚ) * w i 0 + C k 1 * w i 1 + C k 2 * w i 2 = (q : ℚ) ^ (m + lev q (x i)) * c := by exact_mod_cast hc
    rw [hw, hw, hw, pow_add] at hc'
    refine at_cancel hq hN ?_
    have e : (N : ℚ) * ((Matrix.of fun i j => (C i j : ℚ) / (q : ℚ) ^ m) *ᵥ x i) k = (c : ℤ) := by
      have s : ((Matrix.of fun i j => (C i j : ℚ) / (q : ℚ) ^ m) *ᵥ x i) k = C k 0 / (q : ℚ) ^ m * x i 0 + C k 1 / (q : ℚ) ^ m * x i 1 + C k 2 / (q : ℚ) ^ m * x i 2 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; rfl
      rw [s]
      refine mul_left_cancel₀ (mul_ne_zero qm (pow_ne_zero (lev q (x i)) q0)) ?_
      rw [← hc']; field_simp
    rw [e]; exact at_int hq _

theorem turn_one (q : ℕ) : Turn q 1 := ⟨by simp, fun r hr _ i j => by rw [Matrix.one_apply]; split_ifs; exacts [by simpa using at_int hr 1, by simpa using at_int hr 0]⟩

theorem mulVec_apply (R : Matrix (Fin 3) (Fin 3) ℚ) (x : Q3) (k : Fin 3) : (R *ᵥ x) k = R k 0 * x 0 + R k 1 * x 1 + R k 2 * x 2 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem dq_turn {R : Matrix (Fin 3) (Fin 3) ℚ} (h : R * Rᵀ = 1) (x y : Q3) : dq (R *ᵥ x) (R *ᵥ y) = dq x y := by
  have e := mul_eq_one_comm.1 h
  have en : ∀ i j, R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j = if i = j then 1 else 0 := fun i j => by
    rw [← Matrix.one_apply, ← e, Matrix.mul_apply, Fin.sum_univ_three]; rfl
  have a00 := en 0 0; have a01 := en 0 1; have a02 := en 0 2; have a11 := en 1 1; have a12 := en 1 2; have a22 := en 2 2
  simp only [ite_true, show ¬(0 : Fin 3) = 1 by decide, show ¬(0 : Fin 3) = 2 by decide, show ¬(1 : Fin 3) = 2 by decide, ite_false] at a00 a01 a02 a11 a12 a22
  unfold dq; simp only [mulVec_apply]
  linear_combination x 0 * y 0 * a00 + (x 0 * y 1 + x 1 * y 0) * a01 + (x 0 * y 2 + x 2 * y 0) * a02 + x 1 * y 1 * a11 + (x 1 * y 2 + x 2 * y 1) * a12 + x 2 * y 2 * a22

theorem at_turn {q r : ℕ} (hr : r.Prime) {R : Matrix (Fin 3) (Fin 3) ℚ} (h : ∀ i j, At r (R i j)) {x : Q3} (hx : AtV r x) : AtV r (R *ᵥ x) := fun k => by
  rw [mulVec_apply]; exact at_add hr (at_add hr (at_mul hr (h _ _) (hx _)) (at_mul hr (h _ _) (hx _))) (at_mul hr (h _ _) (hx _))

/-- **Clearing one prime for a whole family** with dot products integral at it. -/
theorem clear_all {q : ℕ} (hq : q.Prime) {ι : Type} [Fintype ι] (x : ι → Q3) (h : ∀ i j, At q (dq (x i) (x j))) : ∃ R, Turn q R ∧ ∀ i, AtV q (R *ᵥ x i) := by
  cases isEmpty_or_nonempty ι with
  | inl e => exact ⟨1, turn_one q, fun i => isEmptyElim i⟩
  | inr e =>
    obtain ⟨o, ho⟩ := Finite.exists_max fun i => lev q (x i)
    exact clear_one hq x o ho (fun i => h i i) fun i => h i o

/-- **The proposition of section 1**: a family of rational vectors can be turned into coordinates whose denominators have primes in `S` only, exactly when this holds for all dot products. -/
theorem proposition {ι : Type} [Fintype ι] (x : ι → Q3) (S : Set ℕ) :
    (∃ R : Matrix (Fin 3) (Fin 3) ℚ, R * Rᵀ = 1 ∧ ∀ q : ℕ, q.Prime → q ∉ S → ∀ i, AtV q (R *ᵥ x i)) ↔ ∀ q : ℕ, q.Prime → q ∉ S → ∀ i j, At q (dq (x i) (x j)) := by
  classical
  constructor
  · rintro ⟨R, o, h⟩ q hq hS i j
    rw [← dq_turn o]; exact at_dq hq (h q hq hS i) (h q hq hS j)
  · intro h
    -- the primes in some denominator
    let P : Finset ℕ := Finset.univ.biUnion fun i => Finset.univ.biUnion fun k => (x i k).den.primeFactors
    have hP : ∀ q : ℕ, q.Prime → q ∉ P → ∀ i, AtV q (x i) := fun q hq nq i k d => nq (by
      simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, k, Nat.mem_primeFactors.2 ⟨hq, d, (x i k).den_nz⟩⟩)
    have key : ∀ T : Finset ℕ, T ⊆ P → ∃ R : Matrix (Fin 3) (Fin 3) ℚ, R * Rᵀ = 1 ∧ ∀ q : ℕ, q.Prime → (q ∈ T ∧ q ∉ S ∨ q ∉ P) → ∀ i, AtV q (R *ᵥ x i) := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact fun _ => ⟨1, by simp, fun q hq h i => by rw [Matrix.one_mulVec]; exact hP q hq (h.resolve_left (by simp)) i⟩
      | insert p T pT ih =>
        intro sub
        obtain ⟨R, o, hR⟩ := ih ((Finset.subset_insert _ _).trans sub)
        by_cases c : p.Prime ∧ p ∉ S
        · obtain ⟨R', t, hR'⟩ := clear_all c.1 (fun i => R *ᵥ x i) fun i j => by rw [dq_turn o]; exact h p c.1 c.2 i j
          refine ⟨R' * R, by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, o, Matrix.one_mul, t.orth], fun q hq hh i => ?_⟩
          rw [← Matrix.mulVec_mulVec]
          by_cases e : q = p
          · subst e; exact hR' i
          · refine at_turn (q := p) hq (t.away q hq e) (hR q hq ?_ i)
            rcases hh with ⟨a, b⟩ | a
            exacts [Or.inl ⟨(Finset.mem_insert.1 a).resolve_left e, b⟩, Or.inr a]
        · refine ⟨R, o, fun q hq hh i => hR q hq ?_ i⟩
          rcases hh with ⟨a, b⟩ | a
          · rcases Finset.mem_insert.1 a with e | e
            exacts [absurd ⟨e ▸ hq, e ▸ b⟩ c, Or.inl ⟨e, b⟩]
          · exact Or.inr a
    obtain ⟨R, o, hR⟩ := key P subset_rfl
    exact ⟨R, o, fun q hq nS i => hR q hq (by by_cases e : q ∈ P; exacts [Or.inl ⟨e, nS⟩, Or.inr e]) i⟩

/-- The unavoidable primes, from the squared cosines and the squared lengths alone. -/
def bad {ι : Type} (x : ι → Q3) : Set ℕ := {q | q.Prime ∧ ∃ i j, ¬At q (dq (x i) (x i) * dq (x j) (x j) * (dq (x i) (x j) ^ 2 / (dq (x i) (x i) * dq (x j) (x j))))}

/-- A set of primes suffices exactly when it contains the unavoidable ones. -/
theorem bad_subset_iff {ι : Type} [Fintype ι] (x : ι → Q3) (h0 : ∀ i, x i ≠ 0) (S : Set ℕ) :
    (∃ R : Matrix (Fin 3) (Fin 3) ℚ, R * Rᵀ = 1 ∧ ∀ q : ℕ, q.Prime → q ∉ S → ∀ i, AtV q (R *ᵥ x i)) ↔ bad x ⊆ S := by
  have pos : ∀ i, dq (x i) (x i) ≠ 0 := fun i e => h0 i (by
    unfold dq at e
    have a : x i 0 = 0 := by nlinarith [mul_self_nonneg (x i 0), mul_self_nonneg (x i 1), mul_self_nonneg (x i 2)]
    have b : x i 1 = 0 := by nlinarith [mul_self_nonneg (x i 0), mul_self_nonneg (x i 1), mul_self_nonneg (x i 2)]
    have c : x i 2 = 0 := by nlinarith [mul_self_nonneg (x i 0), mul_self_nonneg (x i 1), mul_self_nonneg (x i 2)]
    ext k; fin_cases k; exacts [a, b, c])
  have e : ∀ q : ℕ, q.Prime → ∀ i j, (At q (dq (x i) (x i) * dq (x j) (x j) * (dq (x i) (x j) ^ 2 / (dq (x i) (x i) * dq (x j) (x j)))) ↔ At q (dq (x i) (x j))) := fun q hq i j => by
    rw [mul_div_cancel₀ _ (mul_ne_zero (pos i) (pos j)), at_sq hq]
  rw [proposition]
  constructor
  · rintro h q ⟨hq, i, j, n⟩
    by_contra nS; exact n ((e q hq i j).2 (h q hq nS i j))
  · intro h q hq nS i j
    by_contra n; exact nS (h ⟨hq, i, j, fun k => n ((e q hq i j).1 k)⟩)

/-- "The deficit is at least two": if the test fails, the denominator of the squared dot product is divisible by `q ^ 2`. -/
theorem deficit {q : ℕ} (a : ℚ) (h : ¬At q a) : q ^ 2 ∣ (a ^ 2).den := by
  rw [Rat.den_pow]; exact pow_dvd_pow_of_dvd (not_not.1 h) 2
end PrimeClearing
