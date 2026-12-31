import RigidFifteen.Copied

/-! # The number `t`, exact arithmetic in `ℤ[t]`, and rays with coordinates there -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares Polynomial
open SevenAndThree (RealRays NoSquare)

namespace RigidFifteen

variable {t : ℝ}

theorem exists_root : ∃ t : ℝ, IsRoot t := by
  have c : ContinuousOn (fun t : ℝ => t ^ 3 - t - 1) (Set.Icc 1 2) := by fun_prop
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by norm_num) c (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
  exact ⟨t, by linarith [ht.1], by simp only at e; linarith⟩

theorem IsRoot.gt_one (h : IsRoot t) : 1 < t := by
  obtain ⟨h0, h1⟩ := h
  by_contra n
  push Not at n
  nlinarith [mul_nonneg h0.le (sub_nonneg.2 n), mul_nonneg (mul_nonneg h0.le h0.le) (sub_nonneg.2 n)]

theorem tau_unique {s : ℝ} (h : IsRoot t) (h' : IsRoot s) : t = s := by
  have a := h.gt_one
  have b := h'.gt_one
  have : (t - s) * (t ^ 2 + t * s + s ^ 2 - 1) = 0 := by linear_combination h.2 - h'.2
  rcases mul_eq_zero.1 this with k | k
  · linarith
  · nlinarith

/-- `X³ - X - 1` has no rational root. -/
theorem no_rational (r : ℚ) : r ^ 3 - r - 1 ≠ 0 := by
  intro h
  have d0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have e : (r.num : ℚ) ^ 3 - r.num * r.den ^ 2 - r.den ^ 3 = 0 := by
    have hr : (r.num : ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
    rw [hr]; linear_combination (r.den : ℚ) ^ 3 * h
  have e' : r.num ^ 3 - r.num * (r.den : ℤ) ^ 2 - (r.den : ℤ) ^ 3 = 0 := by exact_mod_cast e
  have p := congrArg (fun z : ℤ => (z : ZMod 2)) e'
  push_cast at p
  have two : ∀ a b : ZMod 2, a ^ 3 - a * b ^ 2 - b ^ 3 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨p1, p2⟩ := two _ _ p
  have q1 : (2 : ℤ) ∣ r.num := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd r.num 2).1 p1
  have q2 : 2 ∣ r.den := (ZMod.natCast_eq_zero_iff _ _).1 p2
  have q := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.2 q1) q2
  rw [r.reduced] at q
  norm_num at q

theorem irreducible : Irreducible (X ^ 3 - X - 1 : ℚ[X]) := by
  have m : (X ^ 3 - X - 1 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [m]; norm_num) (by rw [m])]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => no_rational r ?_
  have := (Polynomial.mem_roots'.1 hr).2
  simpa [Polynomial.IsRoot] using this

theorem monic : (X ^ 3 - X - 1 : ℚ[X]).Monic := by monicity!

theorem aeval_root (h : IsRoot t) : aeval t (X ^ 3 - X - 1 : ℚ[X]) = 0 := by simp [h.2]

theorem minpoly_eq (h : IsRoot t) : minpoly ℚ t = X ^ 3 - X - 1 := (minpoly.eq_of_irreducible_of_monic irreducible (aeval_root h) monic).symm

/-- **`1, t, t²` are independent**: exact arithmetic decides whether a number is zero. -/
theorem ev_zero (h : IsRoot t) {p : Z3} : ev t p = 0 ↔ p = 0 := by
  constructor
  · intro e
    obtain ⟨a, b, c⟩ := p
    by_contra n
    let q : ℚ[X] := C (c : ℚ) * X ^ 2 + C (b : ℚ) * X + C (a : ℚ)
    have hq : aeval t q = 0 := by
      simp only [ev] at e
      simp only [q, map_add, map_mul, aeval_C, aeval_X, map_pow, eq_ratCast, Rat.cast_intCast]; linarith
    have q0 : q ≠ 0 := fun k => n (by
      have k0 := congrArg (fun p => p.coeff 0) k
      have k1 := congrArg (fun p => p.coeff 1) k
      have k2 := congrArg (fun p => p.coeff 2) k
      simp [q, coeff_X] at k0 k1 k2
      subst k0
      simp at k1 k2
      subst k1
      simp at k2
      simp [k2])
    have d := minpoly.degree_le_of_ne_zero ℚ t q0 hq
    rw [minpoly_eq h, show (X ^ 3 - X - 1 : ℚ[X]).degree = 3 by compute_degree!] at d
    exact absurd (d.trans (degree_quadratic_le (R := ℚ))) (by decide)
  · rintro rfl; simp [ev]

/-! ### Arithmetic -/

def mulZ (p q : Z3) : Z3 :=
  let c3 := p.2.1 * q.2.2 + p.2.2 * q.2.1
  let c4 := p.2.2 * q.2.2
  (p.1 * q.1 + c3, p.1 * q.2.1 + p.2.1 * q.1 + c3 + c4, p.1 * q.2.2 + p.2.1 * q.2.1 + p.2.2 * q.1 + c4)

theorem ev_mul (h : IsRoot t) (p q : Z3) : ev t (mulZ p q) = ev t p * ev t q := by
  have h4 : t ^ 4 = t ^ 2 + t := by linear_combination t * h.2
  simp only [ev, mulZ]; push_cast
  linear_combination (-(p.2.1 * q.2.2 + p.2.2 * q.2.1 : ℝ)) * h.2 - (p.2.2 * q.2.2 : ℝ) * h4

theorem ev_add (p q : Z3) : ev t (p + q) = ev t p + ev t q := by simp [ev]; ring
theorem ev_sub (p q : Z3) : ev t (p - q) = ev t p - ev t q := by simp [ev]; ring
theorem ev_t : ev t (0, 1, 0) = t := by simp [ev]

/-- The form `diag(1, t, 1)`. -/
def form (p q : Fin 3 → Z3) : Z3 := mulZ (p 0) (q 0) + mulZ (0, 1, 0) (mulZ (p 1) (q 1)) + mulZ (p 2) (q 2)

theorem inner_vec (h : IsRoot t) (p q : Fin 3 → Z3) : ⟪vec t p, vec t q⟫_ℝ = ev t (form p q) := by
  have s : √t * √t = t := Real.mul_self_sqrt h.1.le
  rw [inner_eq]
  simp only [form, ev_add, ev_mul h, ev_t]
  simp [vec]; linear_combination ev t (p 1) * ev t (q 1) * s

/-- The cross product of coordinates. -/
def crossZ (p q : Fin 3 → Z3) : Fin 3 → Z3 := ![mulZ (p 1) (q 2) - mulZ (p 2) (q 1), mulZ (p 2) (q 0) - mulZ (p 0) (q 2), mulZ (p 0) (q 1) - mulZ (p 1) (q 0)]

/-- The determinant of three coordinate vectors. -/
def detZ (p q r : Fin 3 → Z3) : Z3 := mulZ (crossZ p q 0) (r 0) + mulZ (crossZ p q 1) (r 1) + mulZ (crossZ p q 2) (r 2)

theorem inner_cr_vec (h : IsRoot t) (p q r : Fin 3 → Z3) : ⟪cr (vec t p) (vec t q), vec t r⟫_ℝ = √t * ev t (detZ p q r) := by
  rw [inner_eq]
  simp only [detZ, crossZ, ev_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ev_mul h, ev_sub]
  simp [vec, cr]; ring

/-- **Rays with coordinates in `ℤ[t]`: distinctness is decided exactly.** -/
theorem realRays_vec (h : IsRoot t) {V : Type} {z : V → Fin 3 → Z3} (h0 : ∀ v, ∃ i, z v i ≠ 0) (h1 : ∀ v w, v ≠ w → ∃ i, crossZ (z v) (z w) i ≠ 0) : RealRays fun v => vec t (z v) := by
  have s0 : √t ≠ 0 := (Real.sqrt_pos.2 h.1).ne'
  have co : ∀ p : Fin 3 → Z3, vec t p 0 = ev t (p 0) ∧ vec t p 1 = √t * ev t (p 1) ∧ vec t p 2 = ev t (p 2) := fun p => by simp [vec]
  refine ⟨fun v e => ?_, fun v w hvw r e => ?_⟩
  · obtain ⟨i, hi⟩ := h0 v
    refine hi ((ev_zero h).1 ?_)
    obtain ⟨c0, c1, c2⟩ := co (z v)
    simp only [e] at c0 c1 c2
    simp only [PiLp.zero_apply] at c0 c1 c2
    fin_cases i
    exacts [c0.symm, (mul_eq_zero.1 c1.symm).resolve_left s0, c2.symm]
  · obtain ⟨i, hi⟩ := h1 v w hvw
    refine hi ((ev_zero h).1 ?_)
    obtain ⟨c0, c1, c2⟩ := co (z v)
    obtain ⟨d0, d1, d2⟩ := co (z w)
    have e : vec t (z w) = r • vec t (z v) := e
    rw [e] at d0 d1 d2
    simp only [PiLp.smul_apply, smul_eq_mul, c0, c1, c2] at d0 d1 d2
    have d1 : ev t (z w 1) = r * ev t (z v 1) := mul_left_cancel₀ s0 (by rw [← d1]; ring)
    fin_cases i <;> simp only [crossZ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ev_sub, ev_mul h, ← d0, ← d2, d1] <;> ring

theorem orth_vec (h : IsRoot t) {V : Type} {z : V → Fin 3 → Z3} {i j : V} : (orthGraph fun v => vec t (z v)).Adj i j ↔ i ≠ j ∧ form (z i) (z j) = 0 := by
  change (i ≠ j ∧ ⟪vec t (z i), vec t (z j)⟫_ℝ = 0) ↔ _
  rw [inner_vec h, ev_zero h]

end RigidFifteen
