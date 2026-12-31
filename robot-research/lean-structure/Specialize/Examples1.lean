import Specialize.Main2
import Exchange.Examples
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.NumberTheory.Real.Irrational

/-!
# Controls for 069c

* `ck_all`: the 31 rays of Conway and Kochen meet the hypotheses; every ring map from their ring to `ℝ` gives a placement.
* `not_without`: the substitution theorem is false without "no colouring": three axes and one more ray, and a ring map that sends a
  squared cosine to a negative number.
* `formal_vector`: the example at the end of section 2, `(√2, i, 0)`: real squares, one of them negative.
-/

open scoped InnerProductSpace
open TriangleRules CosineField DyadicAngles

namespace Specialize.Examples

theorem ck_all : IsKS Exchange.Examples.ck ∧ Nonempty (angleRing Exchange.Examples.ck →+* ℝ) ∧
    ∀ φ : angleRing Exchange.Examples.ck →+* ℝ, ∃ y, IsPlacement Exchange.Examples.ck φ y ∧ Uncolourable y :=
  have h := Exchange.Examples.ck_isKS
  ⟨h, ⟨(angleRing _).subtype⟩, fun φ => by
    obtain ⟨y, -, hy⟩ := substitution h.ne_zero h.uncolourable φ
    exact ⟨y, hy, hy.uncolourable h.ne_zero h.uncolourable⟩⟩

/-- Three axes and a ray in a coordinate plane with squared coordinates `√2 - 1` and `2 - √2`. -/
noncomputable def four (i : Fin 4) : E :=
  WithLp.toLp 2 (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![√(√2 - 1), √(2 - √2), 0]] i)

theorem four_table : (∀ i, four i ≠ 0) ∧ (∀ i j, ∃ z : ℤ√2, Zsqrtd.toReal (by norm_num) z = cosSq (four i) (four j)) ∧
    cosSq (four 0) (four 3) = √2 - 1 := by
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have p := Real.sqrt_nonneg 2
  have a : (0 : ℝ) ≤ √2 - 1 := by nlinarith
  have b : (0 : ℝ) ≤ 2 - √2 := by nlinarith
  have a' := Real.mul_self_sqrt a
  have b' := Real.mul_self_sqrt b
  have ip : ∀ i j, ⟪four i, four j⟫_ℝ = ∑ k, (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![√(√2 - 1), √(2 - √2), 0]] : Fin 4 → Fin 3 → ℝ) j k *
      (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![√(√2 - 1), √(2 - √2), 0]] : Fin 4 → Fin 3 → ℝ) i k := fun i j => by
    simp [four, PiLp.inner_apply]
  have nm : ∀ i, ‖four i‖ ^ 2 = 1 := fun i => by
    rw [← real_inner_self_eq_norm_sq, ip, Fin.sum_univ_three]
    fin_cases i <;> simp <;> linarith
  have cs : ∀ i j, cosSq (four i) (four j) = ⟪four i, four j⟫_ℝ ^ 2 := fun i j => by
    rw [cosSq, nm, nm, one_mul, div_one]
  have e : ∀ z : ℤ√2, Zsqrtd.toReal (by norm_num) z = (z.re : ℝ) + z.im * √2 := fun z => by simp [Zsqrtd.toReal]
  refine ⟨fun i h => by have := nm i; rw [h] at this; simp at this, fun i j => ?_, ?_⟩
  · simp only [e, cs, ip, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [pow_two, a', b'] <;>
      first
      | (refine ⟨1, ?_⟩; simp; done)
      | (refine ⟨0, ?_⟩; simp; done)
      | (refine ⟨1, ?_⟩; simp; ring1)
      | (refine ⟨⟨-1, 1⟩, ?_⟩; push_cast; ring1)
      | (refine ⟨⟨2, -1⟩, ?_⟩; push_cast; ring1)
  · rw [cs, ip, Fin.sum_univ_three]; simp [pow_two, a']

/-- **False without the hypothesis**: this ring map comes from no placement. -/
theorem not_without : ∃ φ : angleRing four →+* ℝ, (∀ i, four i ≠ 0) ∧ φ (ang four 0 3) < 0 ∧ ¬∃ y, IsPlacement four φ y := by
  obtain ⟨h0, h1, h2⟩ := four_table
  let i : ℤ√2 →+* ℝ := Zsqrtd.toReal (by norm_num)
  have inj : Function.Injective i := Zsqrtd.toReal_injective (by norm_num) (fun n h => by
    have : n.natAbs * n.natAbs = 2 := by rw [← Int.natAbs_mul, ← h]; rfl
    have : n.natAbs ≤ 1 := by nlinarith
    interval_cases n.natAbs <;> omega)
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun inj)
  have le : angleRing four ≤ i.range := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨v, w, rfl⟩
    exact h1 v w
  let σ : ℤ√2 →+* ℝ := Zsqrtd.lift ⟨-√2, by rw [neg_mul_neg, Real.mul_self_sqrt (by norm_num)]; norm_num⟩
  let φ : angleRing four →+* ℝ := σ.comp ((e.symm : i.range →+* ℤ√2).comp (Subring.inclusion le))
  have val : φ (ang four 0 3) = -1 - √2 := by
    have k : e.symm (Subring.inclusion le (ang four 0 3)) = (⟨-1, 1⟩ : ℤ√2) := by
      rw [RingEquiv.symm_apply_eq]
      apply Subtype.ext
      change cosSq (four 0) (four 3) = i ⟨-1, 1⟩
      rw [h2]; simp [i, Zsqrtd.toReal]; ring
    change σ (e.symm (Subring.inclusion le (ang four 0 3))) = _
    rw [k]; simp [σ]; ring
  have neg : φ (ang four 0 3) < 0 := by rw [val]; have := Real.sqrt_nonneg 2; linarith
  exact ⟨φ, h0, neg, fun ⟨y, hy⟩ => absurd (hy.bounds 0 3).1 (not_le.2 neg)⟩

/-- **The formal unit vector `(√2, i, 0)`** and the three axes: a table of rank three with real squares that is not real. -/
theorem formal_vector : ∃ u : Fin 4 → Fin 3 → ℂ, Table (fun v w => ∑ i, u v i * u w i) ∧
    (∀ v w, ((∑ i, u v i * u w i) ^ 2).im = 0) ∧ ∃ v w, ((∑ i, u v i * u w i) ^ 2).re < 0 := by
  have s : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  let u : Fin 4 → Fin 3 → ℂ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![((√2 : ℝ) : ℂ), Complex.I, 0]]
  refine ⟨u, table_of_vectors u (fun _ _ => rfl) fun v => ?_, fun v w => ?_, 1, 3, ?_⟩
  · fin_cases v <;> simp [u, Fin.sum_univ_three, s]; norm_num
  · fin_cases v <;> fin_cases w <;> simp [u, Fin.sum_univ_three, s, pow_two] <;> norm_num
  · simp [u, Fin.sum_univ_three, pow_two]

end Specialize.Examples
