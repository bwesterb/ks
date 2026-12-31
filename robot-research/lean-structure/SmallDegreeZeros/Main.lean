import SmallDegreeZeros.Statement
import SmallDegreeZeros.Eliminate
import SmallDegreeZeros.Minimum
import SmallDegreeZeros.Limit

/-! Main theorems of `SmallDegreeZeros`. -/

open Filter Topology

namespace SmallDegreeZeros

variable {K : Type*} [Field K] [Algebra K ℝ] {N : ℕ}

theorem totalDegree_pderiv_le (i : Fin N) (f : MvPolynomial (Fin N) K) {e : ℕ}
    (hf : f.totalDegree ≤ e + 1) : (MvPolynomial.pderiv i f).totalDegree ≤ e := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm))
  change Finsupp.degree _ ≤ _ at h1
  change Finsupp.degree _ ≤ _
  rw [map_add, Finsupp.degree_single] at h1
  omega

theorem totalDegree_shift_pow_sub_lt (i : Fin N) (c : K) {D : ℕ} (hD : 0 < D) :
    ((MvPolynomial.X i - MvPolynomial.C c) ^ D - MvPolynomial.X i ^ D :
      MvPolynomial (Fin N) K).totalDegree < D := by
  rw [← geom_sum₂_mul]
  have h1 : (MvPolynomial.X i - MvPolynomial.C c - MvPolynomial.X i : MvPolynomial (Fin N) K) =
      MvPolynomial.C (-c) := by rw [map_neg]; ring
  have hX : (MvPolynomial.X i : MvPolynomial (Fin N) K).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X i).le
  have hY : (MvPolynomial.X i - MvPolynomial.C c : MvPolynomial (Fin N) K).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_C]; simpa using hX
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) ?_
  rw [h1, MvPolynomial.totalDegree_C, add_zero]
  refine lt_of_le_of_lt (b := D - 1) ?_ (by omega)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  have hk' := Finset.mem_range.1 hk
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h2 := MvPolynomial.totalDegree_pow (MvPolynomial.X i - MvPolynomial.C c : MvPolynomial (Fin N) K) k
  have h3 := MvPolynomial.totalDegree_pow (MvPolynomial.X i : MvPolynomial (Fin N) K) (D - 1 - k)
  have h4 := Nat.mul_le_mul_left k hY
  have h5 := Nat.mul_le_mul_left (D - 1 - k) hX
  omega

/-- The general theorem for a finite list of polynomials. -/
theorem approx_finite {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d) (p : ι → MvPolynomial (Fin N) K)
    (hp : ∀ j, (p j).totalDegree ≤ d) (a : Fin N → ℝ) (ha : CommonZero p a) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Fin N → ℝ, CommonZero p b ∧ (∀ i, |b i - a i| < ε) ∧
      JointDegreeLE K b ((2 * d - 1) ^ N) := by
  classical
  have cz : CharZero K := (algebraMap K ℝ).charZero
  set f : MvPolynomial (Fin N) K := ∑ j, p j ^ 2 with hf
  have fval : ∀ x : Fin N → ℝ, MvPolynomial.aeval x f = ∑ j, MvPolynomial.aeval x (p j) ^ 2 := by
    intro x; simp [hf]
  have fnn : ∀ x : Fin N → ℝ, 0 ≤ MvPolynomial.aeval x f := fun x => by
    rw [fval]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have fz : ∀ x : Fin N → ℝ, MvPolynomial.aeval x f = 0 ↔ CommonZero p x := by
    intro x
    rw [fval, Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _]
    simp [CommonZero]
  have fdeg : f.totalDegree ≤ 2 * d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hp j))
  -- the rational point
  have hr : 0 < ε / 2 := half_pos hε
  obtain ⟨c, hc1, hc2⟩ : ∃ c : Fin N → ℚ, (∑ i, (a i - c i) ^ (2 * d) < (ε / 2) ^ (2 * d)) ∧
      ∀ i, |a i - c i| < ε / 2 := by
    have hU : IsOpen {y : Fin N → ℝ | (∑ i, (a i - y i) ^ (2 * d) < (ε / 2) ^ (2 * d)) ∧
        ∀ i, |a i - y i| < ε / 2} := by
      have h1 : IsOpen {y : Fin N → ℝ | ∑ i, (a i - y i) ^ (2 * d) < (ε / 2) ^ (2 * d)} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      have h2 : IsOpen {y : Fin N → ℝ | ∀ i, |a i - y i| < ε / 2} := by
        have h3 : {y : Fin N → ℝ | ∀ i, |a i - y i| < ε / 2} = ⋂ i, {y | |a i - y i| < ε / 2} := by
          ext y; simp
        rw [h3]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop)
      exact h1.inter h2
    have hdense : DenseRange (Pi.map fun _ : Fin N => ((↑) : ℚ → ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    obtain ⟨c, hc⟩ := hdense.exists_mem_open hU ⟨a, by
      have : 2 * d ≠ 0 := by omega
      simp [this, hr]⟩
    exact ⟨c, hc⟩
  let c' : Fin N → ℝ := fun i => c i
  have hcrit : ∀ k : ℕ, _ := fun k => exists_critical f fnn hd c' a ((fz a).2 ha) hr hc1
    (t := (k : ℝ) + 1) (by positivity)
  choose x hx1 hx2 hx3 using hcrit
  have hxmem : ∀ k, x k ∈ Metric.closedBall c' (ε / 2) := by
    intro k
    rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
    simpa [Real.dist_eq] using hx1 k
  obtain ⟨b, hb, φ, hφ, hlim⟩ := (isCompact_closedBall c' (ε / 2)).tendsto_subseq hxmem
  have ht : Tendsto (fun k => ((φ k : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [← fz]
    have h1 : Tendsto (fun k => MvPolynomial.aeval (x (φ k)) f) atTop
        (𝓝 (MvPolynomial.aeval b f)) := ((continuous_aeval f).tendsto b).comp hlim
    have h2 : Tendsto (fun k => (ε / 2) ^ (2 * d) / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      ht.const_div_atTop _
    refine le_antisymm (le_of_tendsto_of_tendsto' h1 h2 fun k => ?_) (fnn b)
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hx2 (φ k)
  · intro i
    rw [Metric.mem_closedBall, dist_pi_le_iff hr.le] at hb
    have h1 := hb i
    rw [Real.dist_eq] at h1
    have h2 := hc2 i
    rw [abs_lt] at h2 ⊢
    rw [abs_le] at h1
    simp only [c'] at h1
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · let D := 2 * d - 1
    have hD : 0 < D := by omega
    let q : Fin N → MvPolynomial (Fin N) K := fun i =>
      MvPolynomial.C ((2 * d : K)⁻¹) * MvPolynomial.pderiv i f
    let r : Fin N → MvPolynomial (Fin N) K := fun i =>
      (MvPolynomial.X i - MvPolynomial.C (c i : K)) ^ D - MvPolynomial.X i ^ D
    have hd0 : (2 * d : ℝ) ≠ 0 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    refine joint_degree b fun L => ?_
    obtain ⟨P, hP, hPd, hP0⟩ := eliminate (K := K)
      (C := {tx : ℝ × (Fin N → ℝ) | ∀ i, tx.2 i ^ D + tx.1 * MvPolynomial.aeval tx.2 (q i)
      + MvPolynomial.aeval tx.2 (r i) = 0}) hD q r (fun i => by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact totalDegree_pderiv_le i f (by omega))
      (fun i => totalDegree_shift_pow_sub_lt i _ hD) (fun t x h => h) L
    obtain ⟨P', h1, h2, h3⟩ := limit_root hP ht
      (((continuous_aeval L).tendsto b).comp hlim) fun k => hP0 _ _ (by
        intro i
        have h4 := hx3 (φ k) i
        have h5 : (x (φ k) i - c' i) ^ D + (((φ k : ℕ) : ℝ) + 1) *
            ((2 * d : ℝ)⁻¹ * MvPolynomial.aeval (x (φ k)) (MvPolynomial.pderiv i f)) = 0 := by
          field_simp
          linear_combination h4
        simp only [q, r, map_mul, map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          map_inv₀, map_natCast, map_ofNat, map_ratCast]
        simp only [Function.comp, c'] at h5 ⊢
        linear_combination h5)
    exact ⟨P', h1, h2.trans hPd, h3⟩

/-- **The general theorem**, any family of polynomials of degree at most `d ≥ 1`. -/
theorem approx {ι : Type*} {d : ℕ} (hd : 1 ≤ d) (p : ι → MvPolynomial (Fin N) K)
    (hp : ∀ j, (p j).totalDegree ≤ d) (a : Fin N → ℝ) (ha : CommonZero p a) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Fin N → ℝ, CommonZero p b ∧ (∀ i, |b i - a i| < ε) ∧
      JointDegreeLE K b ((2 * d - 1) ^ N) := by
  classical
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range p)).1
    (IsNoetherian.noetherian (Ideal.span (Set.range p)))
  have hmem : ∀ q : s, ∃ j, p j = q := fun q => hs q.2
  obtain ⟨b, h1, h2, h3⟩ := approx_finite hd (fun q : s => (q : MvPolynomial (Fin N) K))
    (fun q => by obtain ⟨j, hj⟩ := hmem q; rw [← hj]; exact hp j) a
    (fun q => by
      obtain ⟨j, hj⟩ := hmem q
      change MvPolynomial.aeval a (q : MvPolynomial (Fin N) K) = 0
      rw [← hj]; exact ha j) hε
  refine ⟨b, fun j => ?_, h2, h3⟩
  have h4 : Submodule.span (MvPolynomial (Fin N) K) (s : Set (MvPolynomial (Fin N) K)) ≤
      RingHom.ker (MvPolynomial.aeval b : MvPolynomial (Fin N) K →ₐ[K] ℝ) :=
    Submodule.span_le.2 fun q hq => h1 ⟨q, hq⟩
  exact h4 (hspan ▸ Submodule.subset_span ⟨j, rfl⟩)

theorem isolated {ι : Type*} {d : ℕ} (hd : 1 ≤ d) (p : ι → MvPolynomial (Fin N) K)
    (hp : ∀ j, (p j).totalDegree ≤ d) (a : Fin N → ℝ) (ha : IsolatedZero p a) :
    JointDegreeLE K a ((2 * d - 1) ^ N) := by
  obtain ⟨h0, ε, hε, h1⟩ := ha
  obtain ⟨b, h2, h3, h4⟩ := approx hd p hp a h0 hε
  rwa [h1 b h2 h3] at h4

theorem general_theorem : GeneralTheorem :=
  fun _ hd p hp a ha _ hε => approx hd p hp a ha hε

theorem quadratic_theorem : QuadraticTheorem :=
  fun _ _ _ p hp a ha _ hε => approx (by norm_num) p hp a ha hε

theorem quadratic_isolated_theorem : QuadraticIsolatedTheorem :=
  fun _ _ _ p hp a ha => isolated (by norm_num) p hp a ha

end SmallDegreeZeros
