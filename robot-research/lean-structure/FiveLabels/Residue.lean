import FiveLabels.Five
import FiveClasses.Metric

/-! # Whole-number rays: the residues modulo 8 (081c, section 1) -/

namespace FiveLabels

open FiveClasses

variable {V : Type}

theorem sqm (x : ℤ) : (x % 2 = 0 ∧ x ^ 2 % 4 = 0 ∧ 4 * x ^ 2 % 8 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 8 = 1 ∧ 4 * x ^ 2 % 8 = 4) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · left; obtain ⟨y, rfl⟩ := Int.dvd_of_emod_eq_zero h
    refine ⟨h, ?_, ?_⟩ <;> ring_nf <;> omega
  · right; obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 1 := ⟨x / 2, by omega⟩
    have e : y * (y + 1) % 2 = 0 := Int.even_iff.1 (Int.even_mul_succ_self y)
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero e
    have : (2 * y + 1) ^ 2 = 8 * k + 1 := by linear_combination 4 * hk
    refine ⟨h, ?_, ?_⟩ <;> rw [this] <;> omega

/-- The squared length modulo 8, from the number of odd coordinates. -/
theorem norm8 {z : Fin 3 → ℤ} (h : ∃ i, z i % 2 = 1) :
    normSq z % 4 = (z 0 % 2 + z 1 % 2 + z 2 % 2) ∧
    (normSq z % 8 = 1 ∨ normSq z % 8 = 5 ∨ normSq z % 8 = 2 ∨ normSq z % 8 = 6 ∨ normSq z % 8 = 3) := by
  have h' : z 0 % 2 = 1 ∨ z 1 % 2 = 1 ∨ z 2 % 2 = 1 := by
    obtain ⟨i, hi⟩ := h; fin_cases i
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
  have a := sqm (z 0); have b := sqm (z 1); have c := sqm (z 2)
  unfold normSq
  omega

/-- The rule AC, BD in normal form. -/
theorem uv_core {a s t v b c : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) (h : a * (2 * v) + 2 * s * b + 2 * t * c = 0) :
    (a ^ 2 + (2 * s) ^ 2 + (2 * t) ^ 2) % 8 = 1 ↔ ((2 * v) ^ 2 + b ^ 2 + c ^ 2) % 8 = 2 := by
  obtain ⟨a, rfl⟩ : ∃ y, a = 2 * y + 1 := ⟨a / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ y, b = 2 * y + 1 := ⟨b / 2, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ y, c = 2 * y + 1 := ⟨c / 2, by omega⟩
  have e : v + s + t = 2 * -(a * v + s * b + t * c) := by linarith
  have h1 := sqm (2 * a + 1); have h2 := sqm (2 * b + 1); have h3 := sqm (2 * c + 1)
  have h4 := sqm s; have h5 := sqm t; have h6 := sqm v
  rw [mul_pow, mul_pow, mul_pow]
  generalize a * v + s * b + t * c = k at e
  omega

/-- **AC or BD**: a ray with one odd coordinate and a ray with two at a right angle. -/
theorem uv_rule {x y : Fin 3 → ℤ} (hx : ∃ i, x i % 2 = 1) (hy : ∃ i, y i % 2 = 1) (h : dot x y = 0) (n1 : normSq x % 4 = 1)
    (n2 : normSq y % 4 = 2) : normSq x % 8 = 1 ↔ normSq y % 8 = 2 := by
  have p := (norm8 hx).1; have q := (norm8 hy).1
  have m : (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) % 2 = 0 := by rw [show x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0 from h]; rfl
  rw [Int.add_emod, Int.add_emod (x 0 * y 0), Int.mul_emod (x 0), Int.mul_emod (x 1), Int.mul_emod (x 2)] at m
  have go : ∀ a b c u v w : ℤ, a % 2 = 1 → b % 2 = 0 → c % 2 = 0 → u % 2 = 0 → v % 2 = 1 → w % 2 = 1 →
      a * u + b * v + c * w = 0 → ((a ^ 2 + b ^ 2 + c ^ 2) % 8 = 1 ↔ (u ^ 2 + v ^ 2 + w ^ 2) % 8 = 2) := by
    intro a b c u v w h1 h2 h3 h4 h5 h6 h7
    obtain ⟨b, rfl⟩ := Int.dvd_of_emod_eq_zero h2
    obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero h3
    obtain ⟨u, rfl⟩ := Int.dvd_of_emod_eq_zero h4
    exact uv_core h1 h5 h6 h7
  unfold dot at h
  unfold normSq
  rcases Int.emod_two_eq_zero_or_one (x 0) with a0 | a0 <;> rcases Int.emod_two_eq_zero_or_one (x 1) with a1 | a1 <;>
    rcases Int.emod_two_eq_zero_or_one (x 2) with a2 | a2 <;> try omega
  all_goals
    rcases Int.emod_two_eq_zero_or_one (y 0) with b0 | b0 <;> rcases Int.emod_two_eq_zero_or_one (y 1) with b1 | b1 <;>
      rcases Int.emod_two_eq_zero_or_one (y 2) with b2 | b2 <;> try omega
  all_goals rw [a0, a1, a2, b0, b1, b2] at m; norm_num at m
  · have := go _ _ _ _ _ _ a2 a0 a1 b2 b0 b1 (by linarith)
    rwa [show y 2 ^ 2 + y 0 ^ 2 + y 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 by ring,
      show x 2 ^ 2 + x 0 ^ 2 + x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 by ring] at this
  · have := go _ _ _ _ _ _ a1 a0 a2 b1 b0 b2 (by linarith)
    rwa [show y 1 ^ 2 + y 0 ^ 2 + y 2 ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 by ring,
      show x 1 ^ 2 + x 0 ^ 2 + x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 by ring] at this
  · exact go _ _ _ _ _ _ a0 a1 a2 b0 b1 b2 h

/-! ### Labels -/

theorem ne4 {n : ℤ} (h : n % 4 ≠ 0) : (n : ℚ) ≠ 0 := by
  intro e; have : n = 0 := by exact_mod_cast e
  omega

theorem odd_sq {n k : ℤ} (h : n = k ^ 2) (hn : n % 2 = 1) : n % 8 = 1 := by have := sqm k; omega

theorem even_sq {n m k : ℤ} (h : 4 * n = k ^ 2) (hn : n % 2 = 1) : n % 8 = 1 := by
  rcases sqm k with h' | h'
  · obtain ⟨j, rfl⟩ := Int.dvd_of_emod_eq_zero h'.1
    exact odd_sq (k := j) (by linarith) hn
  · omega

theorem mul8 {a b : ℤ} (h : a * b % 8 = 1) : (a % 8 = 1 ∧ b % 8 = 1) ∨ (a % 8 = 3 ∧ b % 8 = 3) ∨ (a % 8 = 5 ∧ b % 8 = 5) ∨
    (a % 8 = 7 ∧ b % 8 = 7) := by
  have := Int.mul_emod a b 8
  have a1 := Int.emod_nonneg a (show (8 : ℤ) ≠ 0 by decide); have a2 := Int.emod_lt_of_pos a (show (0 : ℤ) < 8 by decide)
  have b1 := Int.emod_nonneg b (show (8 : ℤ) ≠ 0 by decide); have b2 := Int.emod_lt_of_pos b (show (0 : ℤ) < 8 by decide)
  rw [h] at this
  generalize a % 8 = a at *; generalize b % 8 = b at *
  interval_cases a <;> interval_cases b <;> omega

/-- **Norm and squarefree label have the same residue modulo 8.** -/
theorem res8 {n m : ℤ} (hn : n % 4 ≠ 0) (hm : m % 4 ≠ 0) (h : cls n = cls m) : n % 8 = m % 8 := by
  obtain ⟨r, hr⟩ := (cls_eq (ne4 hn) (ne4 hm)).1 h
  obtain ⟨k, hk⟩ := int_sq (n := n * m) (by push_cast; exact hr)
  have r4 := res_eq hn hm h
  by_cases h2 : n % 2 = 1
  · have := mul8 (odd_sq hk (by rw [Int.mul_emod, h2, show m % 2 = 1 by omega]; rfl)); omega
  · obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, m = 2 * b := ⟨m / 2, by omega⟩
    have := mul8 (even_sq (m := 0) (n := a * b) (k := k) (by rw [← hk]; ring)
      (by rw [Int.mul_emod, show a % 2 = 1 by omega, show b % 2 = 1 by omega]; rfl)); omega

theorem sq3 {n m k : ℤ} (hn : n % 4 ≠ 0) (hm : m % 4 ≠ 0) (hk : k % 4 ≠ 0) (h : cls n * cls m = cls k) : ∃ j : ℤ, n * m * k = j ^ 2 := by
  rw [← cls_mul (ne4 hn) (ne4 hm)] at h
  obtain ⟨r, hr⟩ := (cls_eq (mul_ne_zero (ne4 hn) (ne4 hm)) (ne4 hk)).1 h
  exact int_sq (r := r) (by push_cast; exact hr)

theorem rv_ne {z : Fin 3 → ℤ} (h : ∃ i, z i % 2 = 1) : rv z ≠ 0 := by
  intro e
  obtain ⟨i, hi⟩ := h
  have : z i = 0 := by have := congrFun e i; simpa [rv] using this
  omega

/-- A D ray has no right angle to a ray if the product of the two labels is that of a number 1 modulo 8. -/
theorem dw_rule {x y : Fin 3 → ℤ} (hx : ∃ i, x i % 2 = 1) (hy : ∃ i, y i % 2 = 1) (h : dot x y = 0) (hd : normSq x % 8 = 6)
    {m : ℤ} (hm : m % 8 = 1) (e : lab 1 1 (rv x) * lab 1 1 (rv y) = cls m) : False := by
  have o : B 1 1 (rv x) (rv y) = 0 := by rw [B_rv, h]; rfl
  obtain ⟨r, n, hr, hn, hh⟩ := exists_primitive (cr_ne one_pos one_pos (rv_ne hx) (rv_ne hy) o)
  have l : lab 1 1 (rv n) = cls m := by
    rw [hh, lab_smul one_pos one_pos hr, lab_cr one_pos one_pos (rv_ne hx) (rv_ne hy) o, e]
  rw [lab_rv] at l
  have k := norm8 hn
  have r8 := res8 (by omega) (by omega) l
  have o' : dot n x = 0 := by
    have : B 1 1 (rv n) (rv x) = 0 := by rw [hh, B_smul', B_comm, B_cr_left, mul_zero]
    rw [B_rv] at this; exact_mod_cast this
  have := uv_rule hn hx o' (by omega) (by omega)
  omega

/-- The parity data give the number of odd coordinates. -/
theorem par_t (z : V → Fin 3 → ℤ) (h : ∀ v, ∃ i, z v i % 2 = 1) (v : V) : (((par z h).t v : ℕ) : ℤ) = normSq (z v) % 4 := by
  change ((ty (z v 0) (z v 1) (z v 2) : ℕ) : ℤ) = _
  rw [← val4, ty, normSq]; push_cast; rfl

/-- **The parity data modulo 8 of whole-number rays**, each with an odd coordinate. -/
noncomputable def par8 (z : V → Fin 3 → ℤ) (h : ∀ v, ∃ i, z v i % 2 = 1) :
    Par8 (fun v w => B 1 1 (rv (z v)) (rv (z w)) = 0) (fun v => lab 1 1 (rv (z v))) (cls 2) (cls 3) :=
  { par z h with
    e := fun v => decide (normSq (z v) % 8 = 1 ∨ normSq (z v) % 8 = 2)
    uv8 := fun v w hv tv tw => by
      have a := par_t z h v; have b := par_t z h w
      change (par z h).t v = 1 at tv; change (par z h).t w = 2 at tw
      rw [B_rv] at hv
      have := uv_rule (h v) (h w) (by exact_mod_cast hv) (by omega) (by omega)
      rw [decide_eq_decide]; omega
    same8 := fun v w e => by
      have := norm8 (h v); have := norm8 (h w)
      rw [lab_rv, lab_rv] at e
      have := res8 (by omega) (by omega) e
      rw [this]
    one8 := fun v e => by
      have := norm8 (h v)
      rw [lab_rv] at e
      have := res8 (n := normSq (z v)) (m := 1) (by omega) (by omega) (by rw [e]; simp [cls_one])
      rw [decide_eq_true_eq]; omega
    two8 := fun v e => by
      have := norm8 (h v)
      rw [lab_rv] at e
      have := res8 (n := normSq (z v)) (m := 2) (by omega) (by omega) (by rw [e]; simp)
      rw [decide_eq_true_eq]; omega
    uuu8 := fun u v w uv uw vw tu tv tw => by
      have m := (par z h).base u v w uv uw vw
      have a := par_t z h u; have b := par_t z h v; have c := par_t z h w
      change (par z h).t u = 1 at tu; change (par z h).t v = 1 at tv; change (par z h).t w = 1 at tw
      simp only [lab_rv] at m
      obtain ⟨j, hj⟩ := sq3 (by omega) (by omega) (by omega) m
      have a' := norm8 (h u); have b' := norm8 (h v); have c' := norm8 (h w)
      have k := odd_sq hj (by
        rw [Int.mul_emod, Int.mul_emod (normSq (z u)), show normSq (z u) % 2 = 1 by omega, show normSq (z v) % 2 = 1 by omega,
          show normSq (z w) % 2 = 1 by omega]; rfl)
      rw [Int.mul_emod, Int.mul_emod (normSq (z u))] at k
      have a1 : normSq (z u) % 8 = 1 ∨ normSq (z u) % 8 = 5 := by omega
      have b1 : normSq (z v) % 8 = 1 ∨ normSq (z v) % 8 = 5 := by omega
      have c1 : normSq (z w) % 8 = 1 ∨ normSq (z w) % 8 = 5 := by omega
      rcases a1 with a1 | a1 <;> rcases b1 with b1 | b1 <;> rcases c1 with c1 | c1 <;> rw [a1, b1, c1] at k ⊢ <;>
        first | rfl | (norm_num at k)
    wvv8 := fun u v w uv uw vw tu tv tw => by
      have m := (par z h).base u v w uv uw vw
      have a := par_t z h u; have b := par_t z h v; have c := par_t z h w
      change (par z h).t u = 3 at tu; change (par z h).t v = 2 at tv; change (par z h).t w = 2 at tw
      simp only [lab_rv] at m
      obtain ⟨j, hj⟩ := sq3 (by omega) (by omega) (by omega) m
      have a' := norm8 (h u); have b' := norm8 (h v); have c' := norm8 (h w)
      obtain ⟨p, hp⟩ : ∃ p, normSq (z v) = 2 * p := ⟨normSq (z v) / 2, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, normSq (z w) = 2 * q := ⟨normSq (z w) / 2, by omega⟩
      rw [hp, hq] at hj
      have pq : p * q % 2 = 1 := by rw [Int.mul_emod, show p % 2 = 1 by omega, show q % 2 = 1 by omega]; rfl
      have k := mul8 (even_sq (m := 0) (n := normSq (z u) * (p * q)) (k := j) (by rw [← hj]; ring)
        (by rw [Int.mul_emod, pq, show normSq (z u) % 2 = 1 by omega]; rfl))
      have k' : p * q % 4 = 3 := by omega
      have p4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have q4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rw [Int.mul_emod] at k'
      have : (p % 4 = 1 ∧ q % 4 = 3) ∨ (p % 4 = 3 ∧ q % 4 = 1) := by
        rcases p4 with p4 | p4 <;> rcases q4 with q4 | q4 <;> rw [p4, q4] at k' <;> first | (norm_num at k'; done) | omega
      rw [hp, hq, ← decide_not, decide_eq_decide]; omega
    dw := fun v w a b hv tv ev ta tb e => by
      have a1 := par_t z h v; have a2 := par_t z h a; have a3 := par_t z h b
      change (par z h).t v = 2 at tv; change (par z h).t a = 3 at ta; change (par z h).t b = 3 at tb
      rw [decide_eq_false_iff_not] at ev
      have b1 := norm8 (h v); have b2 := norm8 (h a); have b3 := norm8 (h b)
      rw [B_rv] at hv
      refine dw_rule (h v) (h w) (by exact_mod_cast hv) (by omega) (m := normSq (z a) * normSq (z b)) ?_ ?_
      · rw [Int.mul_emod, show normSq (z a) % 8 = 3 by omega, show normSq (z b) % 8 = 3 by omega]; rfl
      · rw [e, lab_rv, lab_rv, ← cls_mul (ne4 (by omega)) (ne4 (by omega))]; push_cast; rfl }

end FiveLabels
