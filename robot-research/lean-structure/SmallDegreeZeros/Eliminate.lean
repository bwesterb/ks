import Mathlib

/-! Elimination: on the solutions `(t, x)` of `x_i ^ D + t q_i(x) + r_i(x) = 0` with `deg q_i ≤ D`
and `deg r_i < D` every polynomial in `x` is a root of a polynomial of degree at most `D ^ N`
whose coefficients are polynomials in `t`. -/

open Polynomial

namespace SmallDegreeZeros

variable {K : Type*} [Field K] [Algebra K ℝ] {N : ℕ}

/-- The value of the monomial with exponents `m` at `x`. -/
noncomputable def mon (m : Fin N →₀ ℕ) (x : Fin N → ℝ) : ℝ := ∏ i, x i ^ m i

/-- On `C`, a nonzero polynomial in `t` times `y` is a combination, with polynomials in `t` as
coefficients, of the monomials with all exponents below `D`. -/
def Red (K : Type*) [Field K] [Algebra K ℝ] (D : ℕ) (C : Set (ℝ × (Fin N → ℝ)))
    (y : ℝ → (Fin N → ℝ) → ℝ) : Prop :=
  ∃ (d : K[X]) (b : (Fin N → Fin D) → K[X]), d ≠ 0 ∧ ∀ t x, (t, x) ∈ C →
    aeval t d * y t x = ∑ e, aeval t (b e) * ∏ i, x i ^ (e i : ℕ)

variable {D : ℕ} {C : Set (ℝ × (Fin N → ℝ))}

theorem Red.congr {y z : ℝ → (Fin N → ℝ) → ℝ} (h : Red K D C y)
    (e : ∀ t x, (t, x) ∈ C → z t x = y t x) : Red K D C z := by
  obtain ⟨d, b, hd, hb⟩ := h
  exact ⟨d, b, hd, fun t x hx => by rw [e t x hx, hb t x hx]⟩

theorem Red.zero : Red K D C (fun _ _ => 0) :=
  ⟨1, 0, one_ne_zero, fun t x _ => by simp⟩

theorem Red.add {y z : ℝ → (Fin N → ℝ) → ℝ} (hy : Red K D C y) (hz : Red K D C z) :
    Red K D C (fun t x => y t x + z t x) := by
  obtain ⟨d, b, hd, hb⟩ := hy
  obtain ⟨d', b', hd', hb'⟩ := hz
  refine ⟨d * d', fun e => d' * b e + d * b' e, mul_ne_zero hd hd', fun t x hx => ?_⟩
  simp only [map_mul, map_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [← hb t x hx, ← hb' t x hx]; ring

theorem Red.mul {y : ℝ → (Fin N → ℝ) → ℝ} (hy : Red K D C y) (p : K[X]) :
    Red K D C (fun t x => aeval t p * y t x) := by
  obtain ⟨d, b, hd, hb⟩ := hy
  refine ⟨d, fun e => p * b e, hd, fun t x hx => ?_⟩
  simp only [map_mul, mul_assoc, ← Finset.mul_sum]
  rw [← hb t x hx]; ring

theorem Red.div {y : ℝ → (Fin N → ℝ) → ℝ} {p : K[X]} (hp : p ≠ 0)
    (hy : Red K D C (fun t x => aeval t p * y t x)) : Red K D C y := by
  obtain ⟨d, b, hd, hb⟩ := hy
  refine ⟨d * p, b, mul_ne_zero hd hp, fun t x hx => ?_⟩
  rw [← hb t x hx, map_mul]; ring

theorem Red.sum {ι : Type*} (s : Finset ι) {y : ι → ℝ → (Fin N → ℝ) → ℝ}
    (hy : ∀ i ∈ s, Red K D C (y i)) : Red K D C (fun t x => ∑ i ∈ s, y i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Red.zero
  | insert a s ha ih =>
    refine ((hy a (by simp)).add (ih fun i hi => hy i (by simp [hi]))).congr fun t x _ => ?_
    rw [Finset.sum_insert ha]

theorem aeval_eq_sum_mon (q : MvPolynomial (Fin N) K) (x : Fin N → ℝ) :
    MvPolynomial.aeval x q = ∑ m ∈ q.support, algebraMap K ℝ (q.coeff m) * mon m x := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']; rfl

/-- If all monomials of degree below `n` reduce, so do all polynomials of degree below `n`. -/
theorem red_poly {n : ℕ} (ih : ∀ m : Fin N →₀ ℕ, m.degree < n → Red K D C (fun _ x => mon m x))
    (q : MvPolynomial (Fin N) K) (hq : ∀ m ∈ q.support, m.degree < n) :
    Red K D C (fun _ x => MvPolynomial.aeval x q) := by
  refine (Red.sum q.support (y := fun m _ x => algebraMap K ℝ (q.coeff m) * mon m x)
    fun m hm => ?_).congr fun t x _ => aeval_eq_sum_mon q x
  simpa using (ih m (hq m hm)).mul (Polynomial.C (q.coeff m))

theorem det_one_add_ne_zero {T : Type*} [Fintype T] [DecidableEq T] (M : Matrix T T K) :
    (1 + (X : K[X]) • M.map (Polynomial.C : K → K[X])).det ≠ 0 := by
  intro h
  have h2 := congrArg (Polynomial.eval 0) h
  rw [_root_.eval_det_add_X_smul] at h2
  simp at h2

theorem mon_add (m m' : Fin N →₀ ℕ) (x : Fin N → ℝ) : mon (m + m') x = mon m x * mon m' x := by
  simp [mon, pow_add, Finset.prod_mul_distrib]

theorem mon_single (i : Fin N) (k : ℕ) (x : Fin N → ℝ) : mon (Finsupp.single i k) x = x i ^ k := by
  classical
  unfold mon
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Finsupp.single_apply, hj.symm]
  · simp

theorem aeval_monomial_one (m : Fin N →₀ ℕ) (x : Fin N → ℝ) :
    MvPolynomial.aeval x (MvPolynomial.monomial m (1 : K)) = mon m x := by
  rw [MvPolynomial.aeval_monomial]; simp [mon, Finsupp.prod_fintype]

/-- **Every monomial reduces to exponents below `D`**. -/
theorem red_mon (q r : Fin N → MvPolynomial (Fin N) K) (hq : ∀ i, (q i).totalDegree ≤ D)
    (hr : ∀ i, (r i).totalDegree < D)
    (hC : ∀ t x, (t, x) ∈ C → ∀ i, x i ^ D + t * MvPolynomial.aeval x (q i)
      + MvPolynomial.aeval x (r i) = 0) :
    ∀ n, ∀ m : Fin N →₀ ℕ, m.degree = n → Red K D C (fun _ x => mon m x) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have ih' : ∀ m : Fin N →₀ ℕ, m.degree < n → Red K D C (fun _ x => mon m x) :=
    fun m hm => ih _ hm m rfl
  let T := {m // m ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin N)) n}
  have hT : ∀ m : Fin N →₀ ℕ, m ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin N)) n ↔
      m.degree = n := by
    intro m
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  have row : ∀ m : T, ∃ c : T → K, Red K D C
      (fun t x => mon m.1 x + t * ∑ m' : T, algebraMap K ℝ (c m') * mon m'.1 x) := by
    intro m
    by_cases hm : ∀ i, m.1 i < D
    · refine ⟨0, 1, fun e => if e = fun i => ⟨m.1 i, hm i⟩ then 1 else 0, one_ne_zero,
        fun t x _ => ?_⟩
      simp [mon, apply_ite (aeval t), ite_mul]
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      obtain ⟨m0, hm0⟩ : ∃ m0, m.1 = Finsupp.single i D + m0 :=
        ⟨m.1 - Finsupp.single i D, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hi)).symm⟩
      have hdeg : D + m0.degree = n := by
        rw [← (hT m.1).1 m.2, hm0, map_add, Finsupp.degree_single]
      set Q := q i * MvPolynomial.monomial m0 (1 : K) with hQ
      set R := r i * MvPolynomial.monomial m0 (1 : K) with hR
      have dQ : ∀ m' ∈ Q.support, m'.degree ≤ n := by
        intro m' hm'
        have h1 := MvPolynomial.le_totalDegree hm'
        have h2 := MvPolynomial.totalDegree_mul (q i) (MvPolynomial.monomial m0 (1 : K))
        have h3 := MvPolynomial.totalDegree_monomial_le m0 (1 : K)
        have h4 := hq i
        rw [← hQ] at h2
        change m'.degree ≤ _ at h1
        have h3' : (MvPolynomial.monomial m0 (1 : K)).totalDegree ≤ m0.degree := h3
        omega
      have dR : ∀ m' ∈ R.support, m'.degree < n := by
        intro m' hm'
        have h1 := MvPolynomial.le_totalDegree hm'
        have h2 := MvPolynomial.totalDegree_mul (r i) (MvPolynomial.monomial m0 (1 : K))
        have h3 := MvPolynomial.totalDegree_monomial_le m0 (1 : K)
        have h4 := hr i
        rw [← hR] at h2
        change m'.degree ≤ _ at h1
        have h3' : (MvPolynomial.monomial m0 (1 : K)).totalDegree ≤ m0.degree := h3
        omega
      let low := {m' ∈ Q.support | m'.degree < n}
      refine ⟨fun m' => Q.coeff m'.1, ?_⟩
      have h1 := (red_poly ih' R dR).mul (Polynomial.C (-1))
      have h2 := (Red.sum low (y := fun m' _ x => algebraMap K ℝ (Q.coeff m') * mon m' x)
        fun m' hm' => by
          simpa using (ih' m' (Finset.mem_filter.1 hm').2).mul (Polynomial.C (Q.coeff m'))).mul
        (-Polynomial.X)
      refine (h1.add h2).congr fun t x hx => ?_
      have e1 : MvPolynomial.aeval x Q = ∑ m' : T, algebraMap K ℝ (Q.coeff m'.1) * mon m'.1 x
          + ∑ m' ∈ low, algebraMap K ℝ (Q.coeff m') * mon m' x := by
        rw [aeval_eq_sum_mon, ← Finset.sum_filter_add_sum_filter_not _ (fun m' => m'.degree < n),
          add_comm]
        congr 1
        rw [Finset.sum_coe_sort (Finset.finsuppAntidiag (Finset.univ : Finset (Fin N)) n)
          (fun m' => algebraMap K ℝ (Q.coeff m') * mon m' x)]
        refine Finset.sum_subset (fun m' hm' => ?_) fun m' h3 h4 => ?_
        · rw [Finset.mem_filter] at hm'
          exact (hT m').2 (le_antisymm (dQ _ hm'.1) (not_lt.1 hm'.2))
        · have : m' ∉ Q.support := fun h5 =>
            h4 (Finset.mem_filter.2 ⟨h5, not_lt.2 ((hT m').1 h3).ge⟩)
          rw [MvPolynomial.notMem_support_iff.1 this]; simp
      have e2 : MvPolynomial.aeval x Q = MvPolynomial.aeval x (q i) * mon m0 x := by
        rw [hQ, map_mul, aeval_monomial_one]
      have e3 : MvPolynomial.aeval x R = MvPolynomial.aeval x (r i) * mon m0 x := by
        rw [hR, map_mul, aeval_monomial_one]
      have e4 := hC t x hx i
      have e5 : mon m.1 x = x i ^ D * mon m0 x := by rw [hm0, mon_add, mon_single]
      simp only [aeval_C, map_neg, map_one, aeval_X]
      rw [e5, e3]
      have e6 : ∑ m' : T, algebraMap K ℝ (Q.coeff m'.1) * mon m'.1 x =
        MvPolynomial.aeval x (q i) * mon m0 x -
          ∑ m' ∈ low, algebraMap K ℝ (Q.coeff m') * mon m' x := by rw [← e2, e1]; ring
      rw [e6]
      linear_combination mon m0 x * e4
  choose M hM using row
  let A : Matrix T T K[X] := 1 + (X : K[X]) • (Matrix.of M).map Polynomial.C
  have hA : ∀ m : T, Red K D C (fun t x => ∑ m' : T, aeval t (A m m') * mon m'.1 x) := by
    intro m
    refine (hM m).congr fun t x _ => ?_
    simp only [A, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.of_apply, map_add, smul_eq_mul, map_mul, aeval_X, aeval_C, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single m (fun j _ hj => by simp [hj.symm]) (by simp)]; simp
  intro m hm
  have hd : A.det ≠ 0 := det_one_add_ne_zero _
  let k : T := ⟨m, (hT m).2 hm⟩
  refine Red.div hd ((Red.sum Finset.univ fun m' _ => (hA m').mul (A.adjugate k m')).congr
    fun t x _ => ?_)
  have h1 := congrFun (congrFun (Matrix.adjugate_mul A) k)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ j : T, ∑ i : T, aeval t (A.adjugate k i) * (aeval t (A i j) * mon j.1 x) =
      aeval t ((A.det • (1 : Matrix T T K[X])) k j) * mon j.1 x := by
    intro j
    rw [← h1 j, Matrix.mul_apply, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
  rw [Finset.sum_congr rfl fun j _ => h2 j]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Matrix.one_apply, hj.symm]) (by simp)]
  simp [k]

/-- **Elimination.** -/
theorem eliminate (hD : 0 < D) (q r : Fin N → MvPolynomial (Fin N) K)
    (hq : ∀ i, (q i).totalDegree ≤ D) (hr : ∀ i, (r i).totalDegree < D)
    (hC : ∀ t x, (t, x) ∈ C → ∀ i, x i ^ D + t * MvPolynomial.aeval x (q i)
      + MvPolynomial.aeval x (r i) = 0) (L : MvPolynomial (Fin N) K) :
    ∃ P : K[X][X], P ≠ 0 ∧ P.natDegree ≤ D ^ N ∧ ∀ t x, (t, x) ∈ C →
      Polynomial.eval₂ (aeval t : K[X] →ₐ[K] ℝ).toRingHom (MvPolynomial.aeval x L) P = 0 := by
  classical
  have hred : ∀ e : Fin N → Fin D, Red K D C
      (fun _ x => MvPolynomial.aeval x L * ∏ i, x i ^ (e i : ℕ)) := by
    intro e
    let m : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
    refine (red_poly (K := K) (D := D) (C := C)
      (n := (L * MvPolynomial.monomial m (1 : K)).totalDegree + 1)
      (fun m' _ => red_mon q r hq hr hC _ m' rfl) (L * MvPolynomial.monomial m (1 : K))
      fun m' hm' => ?_).congr fun t x _ => ?_
    · exact Nat.lt_succ_of_le (MvPolynomial.le_totalDegree hm')
    · rw [map_mul, aeval_monomial_one]; rfl
  choose d b hd hb using hred
  let A : Matrix (Fin N → Fin D) (Fin N → Fin D) K[X] := Matrix.diagonal d
  let B : Matrix (Fin N → Fin D) (Fin N → Fin D) K[X] := -Matrix.of b
  refine ⟨((X : K[X][X]) • A.map Polynomial.C + B.map Polynomial.C).det, ?_, ?_, ?_⟩
  · intro h
    have h2 := Polynomial.coeff_det_X_add_C_card A B
    rw [h, Matrix.det_diagonal] at h2
    exact Finset.prod_ne_zero_iff.2 (fun e _ => hd e) (by simpa using h2.symm)
  · refine (Polynomial.natDegree_det_X_add_C_le A B).trans ?_
    simp
  · intro t x hx
    rw [← Polynomial.coe_eval₂RingHom, RingHom.map_det]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun e => ∏ i, x i ^ (e i : ℕ), ?_, ?_⟩
    · intro h
      have := congrFun h fun _ => ⟨0, hD⟩
      simp at this
    · ext e
      have h1 := hb e t x hx
      have h2 : ∀ e', (Polynomial.eval₂RingHom (aeval t : K[X] →ₐ[K] ℝ).toRingHom
          (MvPolynomial.aeval x L)).mapMatrix
            ((X : K[X][X]) • A.map Polynomial.C + B.map Polynomial.C) e e' =
          (if e = e' then aeval t (d e) * MvPolynomial.aeval x L else 0) - aeval t (b e e') := by
        intro e'
        by_cases h : e = e'
        · subst h; simp [A, B]; ring
        · simp [A, B, h]
      simp only [Matrix.mulVec, dotProduct, h2, sub_mul, Finset.sum_sub_distrib, ← h1, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply]
      ring

end SmallDegreeZeros
