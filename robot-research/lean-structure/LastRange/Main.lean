import LastRange.Range
import LastRange.TestThree

/-! # Type 4 is impossible; 064zzh from two open cases -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior ThirdWitness

namespace LastRange

/-- The variables of `Rest` turned into those of `Rng`. -/
theorem rng_of_rest {B K V l m : ℝ} (B0 : 0 < B) (l0 : 0 < l) (hB : B = K * l) (r : Rest B K V l m) : Rng B K V l ((1 - V) * m) (1 - (1 + K) * l * m) := by
  obtain ⟨V0, V1, m0, y0, K3, BK, bd, ab, cd, ce⟩ := r
  have K0 : 0 < K := by linarith
  have J0 : 0 < 1 + K := by linarith
  have L0 : 0 < 1 - V := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - (1 + K) * l * m := ⟨_, rfl⟩
  have hz : 1 - y = (1 + K) * l * m := by rw [hy]; ring
  have Js : (1 + K) * (1 - B * m) = 1 + K * y := by rw [hy, hB]; ring
  have p : 0 < (1 + K) * l * m := by positivity
  rw [← hy] at ab y0 ce ⊢
  refine ⟨K3, V0, V1, B0, l0, hB, y0, by linarith, by positivity, by rw [hz]; ring, BK, bd, ab, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left cd J0.le
    rw [hz, ← Js]; linarith
  · have a := mul_le_mul_of_nonneg_left ce J0.le
    have e1 : (1 + K) * (1 + B * ((1 - V) * m) ^ 2 + K * y ^ 2) = (1 + K * y) ^ 2 + K * (1 - y) ^ 2 + K * (1 - V) * (1 - y) * ((1 - V) * m) := by rw [hz, hB]; linear_combination K * (1 - y + (1 + K) * l * m) * hz
    have e2 : (1 + K) * ((1 - V) * (1 + B * ((1 - V) * m) ^ 2 + K * y ^ 2)) = (1 - V) * ((1 + K * y) ^ 2 + K * (1 - y) ^ 2 + K * (1 - V) * (1 - y) * ((1 - V) * m)) := by rw [← e1]; ring
    rw [e2] at a
    have e3 : (1 - y) * (1 + K * V) * (1 + K * y) = (1 + K) * (m * (1 + K * V) * (1 - B * m) * (1 + K) * l) := by rw [hz, ← Js]; ring
    rw [e3]; exact a

/-- **The last range of type 4 is empty** (064zk, section 7, with 064zzk): one of three tests 064zu always works. -/
theorem four_rest : SixForOneMiss.FourRest := by
  intro B K V l m h r
  obtain ⟨K0, l0, hB, -, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have g := rng_of_rest B0 l0 hB r
  obtain ⟨X, hX⟩ : ∃ X, X = (1 - V) * m := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - (1 + K) * l * m := ⟨_, rfl⟩
  rw [← hX, ← hy] at g
  obtain ⟨b, c, hb, hc, hBl, hb0, hc0, Y, v, F, t₀, z, ax, k, v0, v1, v2, v3, v4⟩ := h
  rw [← hc, show 1 + (1 + K) * l * -m = y by rw [hy]; ring, show (1 - V) * -m = -X by rw [hX]; ring, show b * -X = -(b * X) by ring] at v4
  obtain ⟨t, t0, tt, fA, fB, -⟩ := axes k hb0 hc0 v0 v1 v2
  have p : Pos b c V X y t v F t₀ z ax := ⟨k, hb0, hc0, t0, by linarith, v0, v1, v2, v3, v4, fA, fB, g.V0, g.V1, g.X0, g.y0, g.y1, by
    rw [← hb, ← hc, hB]; linear_combination K * g.r1⟩
  have z0 : 0 < 1 - y := by linarith [g.y1]
  have J0 : 0 < 1 + K := by linarith
  have L0 : 0 < 1 - V := by linarith [g.V1]
  have BX : (1 + K) * (B * X) = K * (1 - V) * (1 - y) := by rw [hB]; linear_combination K * g.r1
  have y0 := g.y0
  have V0 := g.V0
  have δ0 : 0 < 1 - B * X := by
    refine pos_of_mul_pos_right (?_ : 0 < (1 + K) * _) J0.le
    have e : (1 + K) * (1 - B * X) = 1 + K * V + K * (1 - V) * y := by rw [mul_sub, BX]; ring
    rw [e]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + B * X ^ 2 + K * y ^ 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 1 - B * X + K * V * y := ⟨_, rfl⟩
  have JT : (1 + K) * T = (1 + K * y) ^ 2 + K * (1 - y) ^ 2 + K * (1 - V) * (1 - y) * X := by rw [hT]; linear_combination X * BX
  have Je : (1 + K) * e = (1 + K * V) * (1 + K * y) := by rw [he]; linear_combination (-1) * BX
  have lX : (1 + K) * (l * X) = (1 - V) * (1 - y) := by rw [← g.r1]; ring
  have Jy : (1 + K) * y = 1 + K * y - (1 - y) := by ring
  by_cases c0 : y < (1 + B) * X ∧ B * (T + e * X) < K * (1 + B) * (V * T - e * y) ∧ B * (e * (1 + X)) < K * (1 + B) * (V * T - e * y)
  · obtain ⟨c1, c2, c3⟩ := c0
    have l1 : B < K * V * (1 + B) := by
      have := mul_lt_mul_of_pos_left g.lV K0; have := mul_pos (mul_pos K0 V0) B0; rw [hB] at this ⊢; linarith
    rw [hb] at c1 c2 c3 δ0 l1 hT he; rw [hc] at c2 c3 hT he l1
    exact p.bae rfl hT he δ0 l1 c1 c2 c3
  have bad : (1 + B) * X ≤ y ∨ Five' B K V l X y ∨ Six' B K V l X y := by
    by_contra d; push Not at d
    obtain ⟨d1, d2, d3⟩ := d
    have JJ : 0 < (1 + K) ^ 2 := by positivity
    refine c0 ⟨d1, ?_, ?_⟩
    · unfold Five' at d2; rw [not_le, ← JT] at d2
      have a : (1 + K) * l * ((1 + K) * T) + (1 + K * V) * (1 + K * y) * ((1 - V) * (1 - y) + (1 + B) * ((1 + K * y) - (1 - y))) = (1 + K) ^ 2 * (l * T + e * (l * X) + e * ((1 + B) * y)) := by rw [← Je, ← lX, ← Jy]; ring
      have a2 : (1 + B) * V * (1 + K) * ((1 + K) * T) = (1 + K) ^ 2 * ((1 + B) * (V * T)) := by ring
      rw [a, a2] at d2
      have := mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left d2 JJ.le) K0
      have b1 : B * (T + e * X) = K * (l * T + e * (l * X)) := by rw [hB]; ring
      rw [b1]; linarith
    · unfold Six' at d3; rw [not_le, ← JT] at d3
      have a : (1 + K * V) * (1 + K * y) * ((1 + K) * l + (1 - V) * (1 - y) + (1 + B) * ((1 + K * y) - (1 - y))) = (1 + K) ^ 2 * (e * l + e * (l * X) + e * ((1 + B) * y)) := by rw [← Je, ← lX, ← Jy]; ring
      have a2 : (1 + B) * V * (1 + K) * ((1 + K) * T) = (1 + K) ^ 2 * ((1 + B) * (V * T)) := by ring
      rw [a, a2] at d3
      have := mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left d3 JJ.le) K0
      have b1 : B * (e * (1 + X)) = K * (e * l + e * (l * X)) := by rw [hB]; ring
      rw [b1]; linarith
  have i1 := g.Xy bad
  have i3 := g.third (g.not_small bad) i1
  have QN := g.QN
  rcases lt_or_ge (t * (1 + B + K * V)) ((1 + B + K * V ^ 2) * (b * c)) with w | w
  · -- drop `B, D, C`
    have i : (1 + B) * y * (1 + B + K * V) < B * (1 + B + K * V ^ 2) * (1 + X) := by
      have a := mul_lt_mul_of_pos_left QN (by positivity : 0 < (1 + B) * y)
      have b' := mul_le_mul_of_nonneg_left g.ab (by positivity : 0 ≤ K * (1 + B + K * V ^ 2))
      have b1 : K * (1 + B + K * V ^ 2) * (l * (1 + X)) = B * (1 + B + K * V ^ 2) * (1 + X) := by rw [hB]; ring
      rw [b1] at b'; linarith
    rw [hb] at i w δ0; rw [hc] at i w
    exact p.bdc δ0.le i w
  · -- drop `A, E, C`
    have i2 : b ≤ c * V * t := by
      refine le_of_mul_le_mul_right (?_ : _ * (1 + B + K * V) ≤ _ * (1 + B + K * V)) (by positivity)
      have a := mul_le_mul_of_nonneg_left w (mul_pos hc0 V0).le
      have b1 := mul_lt_mul_of_pos_left QN hb0
      have b2 : c * V * ((1 + B + K * V ^ 2) * (b * c)) = b * (K * V * (1 + B + K * V ^ 2)) := by rw [hc]; ring
      rw [b2] at a; linarith
    rw [hb, hc] at i3; rw [hc] at i1
    exact p.aec i1 i2 i3

/-- **064zk: type 4 is impossible.** -/
theorem type_four {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 2)) (rB : R x (z 1) (z 0) (z 3)) (rC : R x (z 2) (z 3) (z 4)) : False := ThirdWitness.type_four k rA rB rC four_rest

/-- **064zzh from the two open cases**: type 17 and the double blocker. -/
theorem five_miss_two (h17 : SixForOneMiss.Seventeen) (hd : SixForOneMiss.DoubleBlocker) : FiveMissTwo := SixForOneMiss.five_miss_two four_rest h17 hd

/-- **096 from the same two cases.** -/
theorem fewer (h17 : SixForOneMiss.Seventeen) (hd : SixForOneMiss.DoubleBlocker) : FourMissThree ∧ ThreeMissFour := SixForOneMiss.fewer four_rest h17 hd

end LastRange
