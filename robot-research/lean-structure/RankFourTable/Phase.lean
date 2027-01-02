import FiveLabels.Main
import FiveLabels.FourAngles
import IntegralTurns.Space
import PrimeClearing.Row

/-!
# Places of the real numbers over an odd prime, and turns of rank one

`Over p O`: the prime number `p` is not a unit in the valuation ring `O` of the real numbers.
-/

open scoped InnerProductSpace
open TriangleRules FiveClasses FiveLabels PrimeClearing

namespace RankFourTable

/-- The valuation ring lies over the prime number `p`. -/
def Over (p : ℕ) (O : ValuationSubring ℝ) : Prop := (p : ℝ) ∈ O.nonunits

/-- There is a valuation ring of the real numbers over every prime number. -/
theorem exists_over {p : ℕ} (hp : p.Prime) : ∃ O, Over p O := by
  let A := (Int.castRingHom ℝ).range
  let I : Ideal A := Ideal.span {(⟨(p : ℝ), (p : ℤ), by simp⟩ : A)}
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨⟨_, n, rfl⟩, h⟩
    have h : (1 : ℝ) = p * (n : ℝ) := congrArg Subtype.val h
    have h : (1 : ℤ) = p * n := by exact_mod_cast h
    have : (p : ℤ) ∣ 1 := ⟨n, h⟩
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  obtain ⟨O, -, k⟩ := I.image_subset_nonunits_valuationSubring hI
  exact ⟨O, k ⟨_, Ideal.mem_span_singleton_self _, rfl⟩⟩

section
variable {p : ℕ} (hp : p.Prime) {O : ValuationSubring ℝ} (hO : Over p O)
include hp hO

theorem val_p : O.valuation (p : ℝ) < 1 := (ValuationSubring.mem_nonunits_iff O).1 hO

/-- A whole number prime to `p` is a unit. -/
theorem val_int {n : ℤ} (hn : ¬(p : ℤ) ∣ n) : O.valuation (n : ℝ) = 1 := by
  have i : ∀ m : ℤ, O.valuation (m : ℝ) ≤ 1 := fun m => (O.valuation_le_one_iff _).2 (intCast_mem O m)
  refine le_antisymm (i n) ?_
  by_contra h
  push Not at h
  obtain ⟨a, b, e⟩ := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp)).2 hn
  have e' : (a : ℝ) * p + b * n = 1 := by exact_mod_cast e
  have : O.valuation ((a : ℝ) * p + b * n) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · rw [mul_comm]; exact mul_lt_one_of_lt_of_le (val_p hp hO) (i a)
    · rw [mul_comm]; exact mul_lt_one_of_lt_of_le h (i b)
  rw [e', map_one] at this; exact lt_irrefl _ this

/-- **A rational number is integral at a place over `p` exactly if its denominator is prime to `p`.** -/
theorem rat_mem (t : ℚ) : (t : ℝ) ∈ O ↔ At p t := by
  have i : ∀ m : ℤ, O.valuation (m : ℝ) ≤ 1 := fun m => (O.valuation_le_one_iff _).2 (intCast_mem O m)
  have d0 : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have e : (t : ℝ) * ((t.den : ℤ) : ℝ) = (t.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num t
  have v := congrArg O.valuation e
  rw [map_mul] at v
  rw [← O.valuation_le_one_iff]
  constructor
  · intro h k
    have n : ¬(p : ℤ) ∣ t.num := fun c => by
      have := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.2 c) k
      rw [Int.natAbs_natCast, t.reduced] at this; exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    rw [val_int hp hO n] at v
    obtain ⟨m, hm⟩ := k
    have : O.valuation ((t.den : ℤ) : ℝ) < 1 := by
      rw [hm]; push_cast; rw [map_mul]
      have := i m
      exact mul_lt_one_of_lt_of_le (val_p hp hO) (by exact_mod_cast this)
    exact absurd v (ne_of_lt ((mul_comm _ _).trans_lt (mul_lt_one_of_lt_of_le this h)))
  · intro h
    rw [val_int hp hO (n := t.den) (by exact_mod_cast h), mul_one] at v
    rw [v]; exact i _

/-- `p` odd: the squared cosine is integral exactly if twice the cosine of the double angle is. -/
theorem double_iff (p2 : p ≠ 2) (θ : ℝ) : Real.cos θ ^ 2 ∈ O ↔ 2 * Real.cos (2 * θ) ∈ O := by
  have e : 2 * Real.cos (2 * θ) = 4 * Real.cos θ ^ 2 - 2 := by rw [Real.cos_two_mul]; ring
  have u : O.valuation (4 : ℝ) = 1 := by
    have := val_int hp hO (n := 4) (fun h => by
      have h : p ∣ 2 ^ 2 := by exact_mod_cast h
      exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)))
    exact_mod_cast this
  have i : ∀ m : ℤ, (m : ℝ) ∈ O := intCast_mem O
  constructor
  · intro h; rw [e]; exact sub_mem (O.mul_mem _ _ (by exact_mod_cast i 4) h) (by exact_mod_cast i 2)
  · intro h
    have h4 : 4 * Real.cos θ ^ 2 ∈ O := by
      have := add_mem h (i 2); rw [e] at this; push_cast at this; rwa [sub_add_cancel] at this
    rw [← O.valuation_le_one_iff, map_mul, u, one_mul] at h4; exact (O.valuation_le_one_iff _).1 h4

end

/-- **Powers of a phase** ("trace denominators are raised to the corresponding powers"): `2 cos n φ` is integral exactly if `2 cos φ` is. -/
theorem power_iff (O : ValuationSubring ℝ) (φ : ℝ) {n : ℕ} (hn : 0 < n) : 2 * Real.cos (n * φ) ∈ O ↔ 2 * Real.cos φ ∈ O := by
  have two : (2 : ℝ) ∈ O := by exact_mod_cast natCast_mem O 2
  have rec' : ∀ n : ℕ, 2 * Real.cos ((n + 2 : ℕ) * φ) = 2 * Real.cos φ * (2 * Real.cos ((n + 1 : ℕ) * φ)) - 2 * Real.cos (n * φ) := fun n => by
    have h1 := Real.cos_add ((n + 1 : ℕ) * φ) φ
    have h2 := Real.cos_sub ((n + 1 : ℕ) * φ) φ
    rw [show ((n + 2 : ℕ) : ℝ) * φ = (n + 1 : ℕ) * φ + φ by push_cast; ring, show (n : ℝ) * φ = (n + 1 : ℕ) * φ - φ by push_cast; ring]
    rw [h1, h2]; ring
  constructor
  · intro h
    by_contra hc
    rw [← O.valuation_le_one_iff, not_le] at hc
    set v := O.valuation (2 * Real.cos φ) with hv
    have v0 : 0 < v := lt_trans zero_lt_one hc
    have key : ∀ n : ℕ, O.valuation (2 * Real.cos ((n + 1 : ℕ) * φ)) = v ^ (n + 1) ∧ O.valuation (2 * Real.cos (n * φ)) ≤ v ^ n := by
      intro n
      induction n with
      | zero => exact ⟨by simp [hv], by simpa using (O.valuation_le_one_iff _).2 two⟩
      | succ n ih =>
        refine ⟨?_, ih.1.le⟩
        have a : O.valuation (2 * Real.cos φ * (2 * Real.cos ((n + 1 : ℕ) * φ))) = v ^ (n + 2) := by rw [map_mul, ih.1, ← hv, ← pow_succ']
        rw [show n + 1 + 1 = n + 2 from rfl, rec', Valuation.map_sub_eq_of_lt_left _ (by rw [a]; exact ih.2.trans_lt (pow_lt_pow_right₀ hc (by omega))), a]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := (O.valuation_le_one_iff _).2 h
    rw [(key k).1] at this
    exact absurd this (not_le.2 (one_lt_pow₀ hc (by omega)))
  · intro h
    have key : ∀ n : ℕ, 2 * Real.cos ((n + 1 : ℕ) * φ) ∈ O ∧ 2 * Real.cos (n * φ) ∈ O := by
      intro n
      induction n with
      | zero => exact ⟨by simpa using h, by simpa using two⟩
      | succ n ih => exact ⟨by rw [show n + 1 + 1 = n + 2 from rfl, rec']; exact sub_mem (O.mul_mem _ _ h ih.1) ih.2, ih.1⟩
    exact (key n).2

/-- Two angles that are irrational in units of `π` and dependent modulo `π`: one squared cosine is integral exactly if the other is. -/
theorem dependent_iff {p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) {O : ValuationSubring ℝ} (hO : Over p O) {θ φ : ℝ} {m n : ℤ} (m0 : m ≠ 0) (n0 : n ≠ 0)
    (h : FiveClasses.RationalAngle (m * θ + n * φ)) : Real.cos θ ^ 2 ∈ O ↔ Real.cos φ ^ 2 ∈ O := by
  rw [double_iff hp hO p2, double_iff hp hO p2]
  obtain ⟨r, hr⟩ := h
  have d0 := r.den_pos
  have a0 : 0 < m.natAbs * r.den := Nat.mul_pos (Int.natAbs_pos.2 m0) d0
  have b0 : 0 < n.natAbs * r.den := Nat.mul_pos (Int.natAbs_pos.2 n0) d0
  rw [← power_iff O (2 * θ) a0, ← power_iff O (2 * φ) b0]
  have sgn : ∀ (m : ℤ) (ψ : ℝ), Real.cos ((m.natAbs * r.den : ℕ) * ψ) = Real.cos (m * (r.den * ψ)) := fun m ψ => by
    push_cast
    rw [show ((m.natAbs : ℕ) : ℝ) = ((|m| : ℤ) : ℝ) by rw [Int.abs_eq_natAbs]; rfl]
    rcases abs_choice m with e | e <;> rw [e]
    · congr 1; ring
    · rw [← Real.cos_neg]; congr 1; push_cast; ring
  have e : Real.cos (m * (r.den * (2 * θ))) = Real.cos (n * (r.den * (2 * φ))) := by
    have q : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
    have : (m : ℝ) * (r.den * (2 * θ)) = r.num * (2 * Real.pi) - n * (r.den * (2 * φ)) := by rw [← q]; linear_combination 2 * (r.den : ℝ) * hr
    rw [this, Real.cos_int_mul_two_pi_sub]
  rw [sgn, sgn, e]

/-- **Rank one at a label: one positive length suffices.**  If two turns of class `s` are irrational in units of `π` and the turns of this class have rank at most one, then both
squared cosines are integral at `O` or neither is. -/
theorem rank_iff {V : Type} {x : V → E} {s : ℕ} (h1 : turnRankAt x s ≤ 1) {p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) {O : ValuationSubring ℝ} (hO : Over p O) {v y z v' y' z' : V}
    (t : IsTurn x v y z) (c : InClass s (Real.tan (turnAngle x y z) ^ 2)) (n : ¬FiveClasses.RationalAngle (turnAngle x y z))
    (t' : IsTurn x v' y' z') (c' : InClass s (Real.tan (turnAngle x y' z') ^ 2)) (n' : ¬FiveClasses.RationalAngle (turnAngle x y' z')) :
    Real.cos (turnAngle x y z) ^ 2 ∈ O ↔ Real.cos (turnAngle x y' z') ^ 2 ∈ O := by
  have dep : ¬LinearIndependent ℚ ![(Submodule.span ℚ {Real.pi}).mkQ (turnAngle x y z), (Submodule.span ℚ {Real.pi}).mkQ (turnAngle x y' z')] := by
    intro li
    have r := rank_span li
    rw [Cardinal.mk_range_eq _ li.injective, Cardinal.mk_fin] at r
    have le : Module.rank ℚ (Submodule.span ℚ (Set.range ![(Submodule.span ℚ {Real.pi}).mkQ (turnAngle x y z), (Submodule.span ℚ {Real.pi}).mkQ (turnAngle x y' z')])) ≤ turnRankAt x s := by
      refine Submodule.rank_mono (Submodule.span_mono ?_)
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨_, ⟨v, y, z, t, c, rfl⟩, rfl⟩
      · exact ⟨_, ⟨v', y', z', t', c', rfl⟩, rfl⟩
    rw [r] at le
    exact absurd (by exact_mod_cast le.trans h1 : 2 ≤ 1) (by decide)
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, LinearIndependent.pair_iff] at dep
  push Not at dep
  obtain ⟨m, k, e, ne⟩ := dep
  rw [rational_iff] at n n'
  have m0 : m ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at e
    exact n' (int_smul (fun k0 => ne rfl k0) e)
  have k0 : k ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at e
    exact n (int_smul m0 e)
  refine dependent_iff hp p2 hO m0 k0 ((rational_iff _).2 ?_)
  rw [map_add, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul]; exact e

end RankFourTable
