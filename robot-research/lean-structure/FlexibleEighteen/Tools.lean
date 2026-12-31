import FlexibleEighteen.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-! # Tools for section 4: special fractions are dense, intermediate values, an irreducibility criterion -/

open Polynomial

namespace FlexibleEighteen

/-- **The fractions `n / (β γ^N)` with `n ≡ 1 (mod μ)` are dense.** -/
theorem dense_frac (μ β γ : ℕ) (hμ : 2 ≤ μ) (hβ : 0 < β) (hγ : 1 < γ) {u w : ℝ} (h : u < w) :
    ∃ (N : ℕ) (n : ℤ), n % μ = 1 ∧ u < n / (β * γ ^ N : ℝ) ∧ n / (β * γ ^ N : ℝ) < w := by
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  have hμ' : (2 : ℝ) ≤ μ := by exact_mod_cast hμ
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((μ + 1) / (β * (w - u))) (show (1 : ℝ) < γ by exact_mod_cast hγ)
  have B0 : (0 : ℝ) < β * γ ^ N := by positivity
  have big : (μ : ℝ) + 1 < β * γ ^ N * (w - u) := by
    rw [div_lt_iff₀ (by nlinarith)] at hN; linarith
  refine ⟨N, μ * ⌊β * γ ^ N * u / μ⌋ + μ + 1, ?_, ?_, ?_⟩
  · rw [show (μ : ℤ) * ⌊β * γ ^ N * u / μ⌋ + μ + 1 = 1 + μ * (⌊β * γ ^ N * u / μ⌋ + 1) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hμ)
  · rw [lt_div_iff₀ B0]
    have := Int.lt_floor_add_one (β * γ ^ N * u / μ)
    rw [div_lt_iff₀ (by linarith)] at this
    push_cast; linarith
  · rw [div_lt_iff₀ B0]
    have := Int.floor_le (β * γ ^ N * u / μ)
    rw [le_div_iff₀ (by linarith)] at this
    push_cast; linarith

/-- **Intermediate values**: a continuous function that is not constant on an interval takes a value in any dense set there. -/
theorem attain {φ : ℝ → ℝ} {t0 t1 : ℝ} (hc : ContinuousOn φ (Set.uIcc t0 t1)) (hne : φ t0 ≠ φ t1) (D : ℝ → Prop) (hD : ∀ u w : ℝ, u < w → ∃ c, D c ∧ u < c ∧ c < w) :
    ∃ t ∈ Set.uIcc t0 t1, D (φ t) := by
  obtain ⟨c, dc, c1, c2⟩ := hD (min (φ t0) (φ t1)) (max (φ t0) (φ t1)) (by rcases lt_or_gt_of_ne hne with k | k <;> simp [k])
  obtain ⟨t, ht, e⟩ := intermediate_value_uIcc hc (show c ∈ Set.uIcc (φ t0) (φ t1) from Set.mem_uIcc.2 (by
    rcases le_total (φ t0) (φ t1) with k | k
    · rw [min_eq_left k] at c1; rw [max_eq_right k] at c2; exact Or.inl ⟨c1.le, c2.le⟩
    · rw [min_eq_right k] at c1; rw [max_eq_left k] at c2; exact Or.inr ⟨c1.le, c2.le⟩))
  exact ⟨t, ht, e ▸ dc⟩

/-- A nonzero polynomial is nonzero somewhere in every interval to the right of `t0`. -/
theorem exists_ne_near {p : ℝ[X]} (hp : p ≠ 0) (t0 : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ t1, t0 < t1 ∧ t1 < t0 + ε ∧ p.eval t1 ≠ 0 := by
  obtain ⟨t1, h1, h2⟩ := (Set.Ioo_infinite (show t0 < t0 + ε by linarith)).exists_notMem_finset p.roots.toFinset
  exact ⟨t1, h1.1, h1.2, fun e => h2 (Multiset.mem_toFinset.2 ((mem_roots hp).2 e))⟩

/-- No factor of smaller positive degree (the argument of section 4, odd degree, without reversing the polynomial). -/
theorem no_factor {P g h : ℤ[X]} {p : ℕ} [hp : Fact p.Prime] (h0 : ¬(p : ℤ) ∣ P.coeff 0) (hn : ∀ n, 0 < n → (p : ℤ) ^ 2 ∣ P.coeff n) (hl : ¬(p : ℤ) ^ 3 ∣ P.leadingCoeff)
    (e : P = g * h) (hg : 0 < g.natDegree) (hgh : g.natDegree < h.natDegree) : False := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  let φ := Int.castRingHom (ZMod p)
  have dv : ∀ a : ℤ, φ a = 0 ↔ (p : ℤ) ∣ a := fun a => ZMod.intCast_zmod_eq_zero_iff_dvd a p
  have mapP : P.map φ = C (φ (P.coeff 0)) := by
    ext n
    rcases n with _ | n
    · simp
    · rw [coeff_map, coeff_C, if_neg (Nat.succ_ne_zero n), dv]
      exact (dvd_pow_self _ (by norm_num)).trans (hn _ (Nat.succ_pos n))
  have c0 : φ (P.coeff 0) ≠ 0 := fun k => h0 ((dv _).1 k)
  have prod : g.map φ * h.map φ = C (φ (P.coeff 0)) := by rw [← Polynomial.map_mul, ← e, mapP]
  have gn : g.map φ ≠ 0 := fun k => by rw [k, zero_mul] at prod; exact c0 (C_eq_zero.1 prod.symm)
  have hn' : h.map φ ≠ 0 := fun k => by rw [k, mul_zero] at prod; exact c0 (C_eq_zero.1 prod.symm)
  have deg := natDegree_mul gn hn'
  rw [prod, natDegree_C] at deg
  have A : ∀ n, 0 < n → (p : ℤ) ∣ g.coeff n := fun n hn => by
    rw [← dv, ← coeff_map]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  have B : ∀ n, 0 < n → (p : ℤ) ∣ h.coeff n := fun n hn => by
    rw [← dv, ← coeff_map]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  have g0 : ¬(p : ℤ) ∣ g.coeff 0 := fun k => h0 (by rw [e, mul_coeff_zero]; exact k.mul_right _)
  have hj : ¬(p : ℤ) ^ 2 ∣ h.coeff h.natDegree := fun k => hl (by
    rw [e, leadingCoeff_mul, pow_succ, mul_comm]
    exact mul_dvd_mul (A _ hg) k)
  have Pj := hn h.natDegree (by omega)
  rw [e, coeff_mul, ← Finset.add_sum_erase _ _ (show (0, h.natDegree) ∈ Finset.HasAntidiagonal.antidiagonal h.natDegree by simp)] at Pj
  have rest : (p : ℤ) ^ 2 ∣ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal h.natDegree).erase (0, h.natDegree), g.coeff x.1 * h.coeff x.2 := by
    refine Finset.dvd_sum fun x hx => ?_
    obtain ⟨ne, mem⟩ := Finset.mem_erase.1 hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at mem
    have x1 : 0 < x.1 := by
      rcases Nat.eq_zero_or_pos x.1 with k | k
      · exact absurd (Prod.ext k (by simp only; omega)) ne
      · exact k
    by_cases big : g.natDegree < x.1
    · rw [coeff_eq_zero_of_natDegree_lt big, zero_mul]; exact dvd_zero _
    · rw [sq]; exact mul_dvd_mul (A _ x1) (B _ (by omega))
  have last : (p : ℤ) ^ 2 ∣ g.coeff 0 * h.coeff h.natDegree := (dvd_add_left rest).1 Pj
  exact hj (((pp.irreducible.coprime_iff_not_dvd.2 g0).pow_left).dvd_of_dvd_mul_left last)

/-- **An irreducibility criterion** (section 4, odd degree): odd degree, constant term prime to `p`, every other coefficient divisible by `p²`, the leading one not by `p³`. -/
theorem irreducible_of_slope {P : ℤ[X]} (p : ℕ) [hp : Fact p.Prime] (hodd : Odd P.natDegree) (h0 : ¬(p : ℤ) ∣ P.coeff 0) (hn : ∀ n, 0 < n → (p : ℤ) ^ 2 ∣ P.coeff n)
    (hl : ¬(p : ℤ) ^ 3 ∣ P.leadingCoeff) (hprim : P.IsPrimitive) : Irreducible P := by
  obtain ⟨k, hk⟩ := hodd
  have P0 : P ≠ 0 := fun e => by rw [e, natDegree_zero] at hk; omega
  refine irreducible_iff.2 ⟨fun u => ?_, fun a b e => ?_⟩
  · have := natDegree_eq_zero_of_isUnit u; omega
  have a0 : a ≠ 0 := fun k => P0 (by rw [e, k, zero_mul])
  have b0 : b ≠ 0 := fun k => P0 (by rw [e, k, mul_zero])
  have deg := natDegree_mul a0 b0
  rw [← e] at deg
  have const : ∀ c : ℤ[X], c ∣ P → c.natDegree = 0 → IsUnit c := fun c hc hd => by
    rw [eq_C_of_natDegree_eq_zero hd] at hc ⊢
    exact isUnit_C.2 (hprim _ hc)
  rcases Nat.eq_zero_or_pos a.natDegree with ha | ha
  · exact Or.inl (const a ⟨b, e⟩ ha)
  rcases Nat.eq_zero_or_pos b.natDegree with hb | hb
  · exact Or.inr (const b ⟨a, by rw [e, mul_comm]⟩ hb)
  exfalso
  rcases lt_or_gt_of_ne (show a.natDegree ≠ b.natDegree by omega) with lt | lt
  · exact no_factor h0 hn hl e ha lt
  · exact no_factor h0 hn hl (e.trans (mul_comm a b)) hb lt

end FlexibleEighteen
