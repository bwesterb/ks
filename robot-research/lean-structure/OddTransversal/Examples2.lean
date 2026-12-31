import OddTransversal.Main2
import OddTransversal.Main3
import OddTransversal.Examples1
import DyadicAngles.Place

/-! # Controls for sections 2 and 3 of 070a and section 3 of 070 -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField SignField SevenPairs

namespace OddTransversal.Examples

/-! ### The root cannot be left out in section 2 -/

theorem over_tri {V : Type} {x : V → E} {S : Set V} {K : Subfield ℝ} (h : Over K x S) {p q r : V} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) : tri (x p) (x q) (x r) ∈ K := by
  obtain ⟨b, hb, bK, hS⟩ := h
  obtain ⟨s, s0, u, hu, eu⟩ := hS p hp; obtain ⟨s', s0', v, hv, ev⟩ := hS q hq; obtain ⟨s'', s0'', w, hw, ew⟩ := hS r hr
  have inn : ∀ {u v : Fin 3 → ℝ}, (∀ i, u i ∈ K) → (∀ i, v i ∈ K) → ⟪∑ i, u i • b i, ∑ i, v i • b i⟫_ℝ ∈ K := fun {u v} hu hv => by
    rw [sum_inner]
    refine sum_mem fun i _ => ?_
    rw [inner_sum]
    refine sum_mem fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    refine K.mul_mem (hu i) (K.mul_mem (hv j) ?_)
    by_cases ij : i = j
    · subst ij; rw [real_inner_self_eq_norm_sq]; exact bK i
    · rw [hb.orth i j ij]; exact K.zero_mem
  have a := inn hu hv; have a' := inn hv hw; have a'' := inn hw hu
  have n := inn hu hu; have n' := inn hv hv; have n'' := inn hw hw
  rw [← eu, ← ev] at a; rw [← ev, ← ew] at a'; rw [← ew, ← eu] at a''; rw [← eu] at n; rw [← ev] at n'; rw [← ew] at n''
  simp only [real_inner_smul_left, real_inner_smul_right] at a a' a'' n n' n''
  have := K.div_mem (K.mul_mem (K.mul_mem a a') a'') (K.mul_mem (K.mul_mem n n') n'')
  convert this using 1
  rw [tri, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  by_cases z : ‖x p‖ = 0
  · rw [z]; simp
  by_cases z' : ‖x q‖ = 0
  · rw [z']; simp
  by_cases z'' : ‖x r‖ = 0
  · rw [z'']; simp
  field_simp

/-- The rays `(1,0,0)`, `(0,1,0)`, `(1,1,0)`, `(0,1,1)`, `(1,0,√2)`. -/
noncomputable def five : Fin 5 → E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[1, 1, 0], !₂[0, 1, 1], !₂[1, 0, √2]]

def tab : Fin 5 → Fin 5 → ℚ := ![![1, 0, 1, 0, 1], ![0, 1, 1, 1, 0], ![1, 1, 4, 1, 1], ![0, 1, 1, 4, 2], ![1, 0, 1, 2, 9]]

theorem five_inner (i j : Fin 5) : ⟪five i, five j⟫_ℝ ^ 2 = (tab i j : ℝ) := by
  have s : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [inner_eq]; fin_cases i <;> fin_cases j <;> simp [five, tab, s, s2] <;> norm_num

/-- **Five different rays with a perpendicular pair and rational squared cosines that have no coordinates over `L = ℚ`.**  So the root in section 2 is needed. -/
theorem root_needed : (∀ i, five i ≠ 0) ∧ ⟪five 0, five 1⟫_ℝ = 0 ∧ ¬Over (partField five Set.univ) five Set.univ := by
  have nz : ∀ i, ⟪five i, five i⟫_ℝ ^ 2 ≠ 0 := fun i => by rw [five_inner]; fin_cases i <;> norm_num [tab]
  refine ⟨fun i e => nz i (by rw [e]; simp), by simp [five, PiLp.inner_apply, Fin.sum_univ_three], fun h => ?_⟩
  have le : partField five Set.univ ≤ (algebraMap ℚ ℝ).fieldRange := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨i, -, j, -, rfl⟩
    have nn : ∀ i, ∃ q : ℚ, (q : ℝ) = ‖five i‖ ^ 2 := fun i => by
      have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have s : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      refine ⟨![1, 1, 2, 2, 3] i, ?_⟩
      rw [← real_inner_self_eq_norm_sq, inner_eq]
      fin_cases i <;> simp [five, s, s2] <;> norm_num
    obtain ⟨a, ha⟩ := nn i; obtain ⟨b, hb⟩ := nn j
    refine ⟨tab i j / (a * b), ?_⟩
    rw [cosSq, five_inner, ← ha, ← hb]; simp
  obtain ⟨q, hq⟩ := le (over_tri h (Set.mem_univ 2) (Set.mem_univ 3) (Set.mem_univ 4))
  have t : tri (five 2) (five 3) (five 4) = √2 / 12 := by
    have s : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [tri, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_eq]
    simp [five, s]
    ring
  rw [t] at hq
  exact irrational_sqrt_two ⟨q * 12, by push_cast; rw [show (q : ℝ) = √2 / 12 from hq]; ring⟩

/-! ### The tests can be met -/

/-- **Conway and Kochen without one ray**: the 30 other rays meet every odd cycle and contain two forks, so `F = L`. -/
theorem tests_met : OneCut.RayCritical Exchange.Examples.ck ∧ MeetsOddCycles (orthGraph Exchange.Examples.ck) {(3 : Fin 31)}ᶜ ∧ TwoForks (orthGraph Exchange.Examples.ck) {(3 : Fin 31)}ᶜ ∧
    cosField Exchange.Examples.ck = partField Exchange.Examples.ck {(3 : Fin 31)}ᶜ := by
  have adj : ∀ i j, (orthGraph Exchange.Examples.ck).Adj i j ↔ (i ≠ j ∧ Exchange.Examples.dot (Exchange.Examples.z i) (Exchange.Examples.z j) = 0) := fun i j => by
    rw [orthGraph_adj, Exchange.Examples.ck_orth]
  have hc := met.1
  have m : MeetsOddCycles (orthGraph Exchange.Examples.ck) {(3 : Fin 31)}ᶜ := by
    refine odd_cycles_iff.2 ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    rintro ⟨v, hv⟩ ⟨w, hw⟩ (vw : (orthGraph Exchange.Examples.ck).Adj v w)
    rw [compl_compl] at hv hw
    exact absurd (hv.trans hw.symm) vw.1
  have t : TwoForks (orthGraph Exchange.Examples.ck) {(3 : Fin 31)}ᶜ := by
    -- `(0,0,1)` with neighbours `(1,-1,0)`, `(1,0,0)` and `(0,1,1)` with neighbours `(1,-1,1)`, `(1,0,0)`
    refine ⟨0, by simp, 4, by simp, by decide, by rw [adj]; decide, ⟨10, by simp, 15, by simp, by decide, by rw [adj]; decide, by rw [adj]; decide, by rw [adj]; decide⟩,
      ⟨11, by simp, 15, by simp, by decide, by rw [adj]; decide, by rw [adj]; decide, by rw [adj]; decide⟩⟩
  exact ⟨hc, m, t, odd_cycles_tests hc m (Or.inr (Or.inl t))⟩

/-! ### Poles -/

/-- The rays `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, `(1,1,0)`. -/
noncomputable def four : Fin 4 → E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 1, 0]]

/-- **The hypotheses of 070, section 3, can be met**: a valuation with residue field of two elements, a base, and a maximal pair (45 degrees, squared cosine `1/2`). -/
theorem poles_met : ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (ν : Valuation (cosField four) Γ), Binary ν ∧ MaxPair ν 0 3 ∧ OneFailure.Base (orthGraph four) 0 1 2 := by
  obtain ⟨O, hO, -⟩ := DyadicAngles.exists_over (A := (Int.castRingHom ℝ).range) (Ideal.span {2}) (by
    intro h
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := Ideal.mem_span_singleton'.1 (h ▸ Submodule.mem_top : (1 : (Int.castRingHom ℝ).range) ∈ Ideal.span {2})
    have : (n : ℝ) * 2 = 1 := congrArg Subtype.val hn
    have : n * 2 = 1 := by exact_mod_cast this
    omega) (Ideal.subset_span rfl)
  have two : O.valuation 2 < 1 := (ValuationSubring.mem_nonunits_iff _).1 hO
  have vals : ∀ i j, cosSq (four i) (four j) = 0 ∨ cosSq (four i) (four j) = 1 ∨ cosSq (four i) (four j) = 1 / 2 := fun i j => by
    rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_eq]
    fin_cases i <;> fin_cases j <;> simp [four] <;> norm_num
  have h03 : cosSq (four 0) (four 3) = 1 / 2 := by
    rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_eq]
    simp [four]; norm_num
  have half : 1 < O.valuation (1 / 2 : ℝ) := by
    rw [one_div, map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 two_ne_zero))).2 two
  refine ⟨_, inferInstance, O.valuation.comap (cosField four).subtype, fun t ht => ?_, ⟨?_, fun p q => ?_⟩, ?_⟩
  · -- every element of `F` is rational
    have rat : cosField four ≤ (algebraMap ℚ ℝ).fieldRange := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨i, j, rfl⟩
      rcases vals i j with e | e | e <;> rw [e]
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨1 / 2, by simp⟩]
    obtain ⟨q, hq⟩ := rat t.2
    change O.valuation (t : ℝ) ≤ 1 at ht
    show O.valuation (t : ℝ) < 1 ∨ O.valuation ((t : ℝ) - 1) < 1
    rw [show (t : ℝ) = (q : ℝ) from hq.symm] at ht ⊢
    have m := (O.valuation_le_one_iff _).1 ht
    have r := (DyadicAngles.reduces_iff.1 ((DyadicAngles.reduces_rat hO).2 (DyadicAngles.rat_den hO m))).2
    have r' : O.valuation ((q : ℝ) * (q - 1)) < 1 := by
      have := (ValuationSubring.mem_nonunits_iff _).1 r
      rwa [show (q : ℝ) ^ 2 - q = q * (q - 1) by ring] at this
    by_contra k
    push Not at k
    rw [map_mul] at r'
    exact absurd r' (not_lt.2 (one_le_mul_of_one_le_of_one_le k.1 k.2))
  · show 1 < O.valuation (cosSq (four 0) (four 3))
    rw [h03]; exact half
  · show O.valuation (cosSq (four p) (four q)) ≤ O.valuation (cosSq (four 0) (four 3))
    rw [h03]
    rcases vals p q with e | e | e <;> rw [e]
    · rw [map_zero]; exact zero_le
    · rw [map_one]; exact half.le
  · refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩ <;> simp [four, PiLp.inner_apply, Fin.sum_univ_three]

end OddTransversal.Examples
