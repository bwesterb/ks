import CycleOfBlockers.Acute

/-! # Type 12 with `T < 0 < u + T` (064zzb) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace CycleOfBlockers

variable {b u a T n l : ℝ}

/-- The numbers of 064zzb. -/
structure Mid (R u a d n g w q L Z U Δ J V : ℝ) : Prop where
  R0 : 0 < R
  u0 : 0 < u
  d0 : 0 < d
  g0 : 0 < g
  hg : g = u - d
  hd : d * (1 + a ^ 2) = u - a
  hw : w = u + R * d
  hn : (1 + R) * n = w
  hq : q = 1 + R * (n * d)
  hL : L = 1 + u ^ 2
  hZ : Z = L + R * d ^ 2
  hU : U = u ^ 2 + q
  hΔ : Δ = 1 + u * w
  hJ : J = 1 + n * w
  hV : V = 1 + R * n ^ 2

theorem Mid.facts {R u a d n g w q L Z U Δ J V : ℝ} (m : Mid R u a d n g w q L Z U Δ J V) : (0 < n ∧ 0 < w ∧ d < n ∧ n < u ∧ u < w ∧ a < u) ∧ (1 < L ∧ 0 < Z ∧ 0 < U ∧ 0 < Δ ∧ 1 < J ∧ 1 < q ∧ q < V) ∧
    (U * Δ - R * (u * n) * Z = L * J ∧ V + n ^ 2 = J ∧ (1 + R) * (n - d) = g ∧ (1 + R) * (u - n) = R * g) ∧ (Δ - Z = R * d * g ∧ u * Z - d * Δ = L * g ∧ U - Z = R * d * (n - d) ∧ n * (u - n) = V - q ∧ J = q + n * u) := by
  have R0 := m.R0; have u0 := m.u0; have d0 := m.d0; have g0 := m.g0
  have R1 : 0 < 1 + R := by linarith
  have w0 : 0 < w := by rw [m.hw]; positivity
  have n0 : 0 < n := pos_of_mul_pos_right (by rw [m.hn]; exact w0) R1.le
  obtain ⟨N1, N2, N3, N4⟩ := nums m.hn m.hw m.hq m.hL m.hZ m.hU m.hΔ m.hJ m.hV
  have N4' : (1 + R) * (u - n) = R * g := by rw [N4, m.hg]
  have N3' : (1 + R) * (n - d) = g := by rw [N3, m.hg]
  have nd : 0 < n - d := pos_of_mul_pos_right (by rw [N3']; exact g0) R1.le
  have un : 0 < u - n := pos_of_mul_pos_right (by rw [N4']; exact mul_pos R0 g0) R1.le
  have q1 : 1 < q := by rw [m.hq]; have : 0 < R * (n * d) := by positivity
                        linarith
  have L1 : 1 < L := by rw [m.hL]; have : 0 < u ^ 2 := by positivity
                        linarith
  have qV : V - q = R * n * (n - d) := by rw [m.hV, m.hq]; ring
  have qV0 : 0 < R * n * (n - d) := by positivity
  have p1 : 0 < R * d := by positivity
  have p2 : 0 < d * (1 + a ^ 2) := by positivity
  have p3 : 0 < n * w := by positivity
  have p4 : 0 < u * w := by positivity
  have L0 : 0 < L := by linarith
  have hd := m.hd; have hw := m.hw
  refine ⟨⟨n0, w0, by linarith, by linarith, by linarith, by linarith⟩, ⟨L1, by rw [m.hZ]; positivity, by rw [m.hU]; positivity, by rw [m.hΔ]; linarith, by rw [m.hJ]; linarith, q1, by linarith⟩, ⟨N1, N2, N3', N4'⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m.hΔ, m.hZ, m.hL, m.hw, m.hg]; ring
  · rw [m.hΔ, m.hZ, m.hL, m.hw, m.hg]; ring
  · rw [m.hU, m.hq, m.hZ, m.hL]; ring
  · rw [qV]; refine mul_left_cancel₀ R1.ne' ?_; linear_combination n * N4' - R * n * N3'
  · rw [m.hJ, m.hq, m.hw]; ring

/-- **Drop A, B, C** (064zzb §2). -/
theorem Cy.abcMid (h : Cy b u a T n l) {R d g w q L Z U Δ J V : ℝ} (hR : R = b ^ 2) (hT : T = -d) (m : Mid R u a d n g w q L Z U Δ J V) (ul : -u < l) (A : J * (l * g - 1) < u * w * Z) (B : 0 < (1 + R) * Z * L + R * (l * g - 1) * (Z - d * Δ * l)) : False := by
  obtain ⟨⟨n0, w0, nd, nu, uw, -⟩, ⟨L1, Z0, U0, Δ0, J1, q1, qV⟩, ⟨N1, N2, N3, N4⟩, E1, E2, E3, E4, E5⟩ := m.facts
  have R0 := m.R0; have u0 := m.u0; have d0 := m.d0; have g0 := m.g0
  have R1 : 0 < 1 + R := by linarith
  have gu : g < u := by rw [m.hg]; linarith
  have lu : 0 < l + u := by linarith
  have ww : u - b ^ 2 * T = w := by rw [m.hw, ← hR, hT]; ring
  have gg : u + T = g := by rw [m.hg, hT]; ring
  have U' : U = 1 + u ^ 2 - b ^ 2 * (n * T) := by rw [m.hU, m.hq, hT, ← hR]; ring
  have Z' : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2 := by rw [m.hZ, m.hL, ← hR, hT]; ring
  have eu : u = (1 + R) * n - R * d := by rw [m.hn, m.hw]; ring
  have J0 : 0 < J := by linarith
  have e2 : (1 - w * l) * (1 * (U + u * (T + n))) + (l + u) * (w * Z - 1 * g) = u * w * Z - J * (l * g - 1) := by
    rw [m.hU, m.hq, m.hZ, m.hJ, m.hL, m.hg, hT, ← m.hn, eu]; ring
  have e5 : (1 - l * u) * (1 * (U + u * (T + n))) + (l + u) * (w * Z - 1 * g) = u * w * Z - J * (l * g - 1) + l * (w - u) * (U + u * (n - d)) := by
    rw [← e2, hT]; ring
  have e6 : Z * ((1 - l * u) * (1 - w * l) + (1 + R) * (l + u) ^ 2) - l * L * ((1 + R) * (l + u) - w * (1 - w * l)) = (1 + R) * Z * L + R * (l * g - 1) * (Z - d * Δ * l) := by
    rw [m.hZ, m.hΔ, m.hg, m.hL, m.hw]; ring
  have wZ : g < w * (Z - u * (n - d)) := by
    have i1 : 1 ≤ Z - u * (n - d) := by
      rw [m.hZ, m.hL]; have : u * (n - d) ≤ u * u := mul_le_mul_of_nonneg_left (by linarith) u0.le
      have : 0 < R * d ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left i1 w0.le; linarith
  have und : 0 < u * (n - d) := mul_pos u0 (by linarith)
  have wZ' : g < w * Z := by have := mul_pos w0 und; linarith
  refine h.abc (σ := 1) (W := w) (N := n) (Z := Z) (U := U) (Or.inl rfl) (by rw [ww]; ring) (by ring) Z' U' u0 w0 n0 lu (by have : 0 < u * w := (by positivity); linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have : 0 < (w - u) * (l + u) := mul_pos (by linarith) lu
    have : 0 < u ^ 2 := by positivity
    linarith
  · have i1 : 0 < R * g * (l + u) := by positivity
    have i2 : 0 < R * u * (u - g) := mul_pos (by positivity) (by linarith)
    have e : 1 + (1 + b ^ 2) * (u ^ 2 + (u - n) * l) = 1 + u ^ 2 + R * u * (u - g) + R * g * (l + u) := by rw [← hR]; linear_combination l * N4
    rw [e]; positivity
  · have : 0 < n * (u ^ 2 + R * d ^ 2) := by positivity
    rw [m.hZ, m.hL, hT]; linarith
  · have i1 : 0 < n * Z - d * U := by
      have : n * Z - d * U = L * (n - d) := by rw [m.hZ, m.hU, m.hq, m.hL]; ring
      rw [this]; exact mul_pos (by linarith) (by linarith)
    have := mul_pos i1 u0
    have : 0 < d * U * (l + u) := by positivity
    rw [hT]; linarith
  · rw [ww, gg, e2]; linarith
  · rw [ww, ← hR]
    rcases le_or_gt l 0 with c | c
    · have i1 : 0 ≤ (-l) * u := mul_nonneg (by linarith) u0.le
      have i2 : 0 ≤ w * (-l) := mul_nonneg w0.le (by linarith)
      have i3 : 0 < (1 - l * u) * (1 - w * l) := mul_pos (by linarith) (by linarith)
      have : 0 < (1 + R) * (l + u) ^ 2 := by positivity
      linarith
    · have e : (1 - l * u) * (1 - w * l) + (1 + R) * (l + u) ^ 2 = 1 + l * R * (2 * u - d) + l ^ 2 * (u * w) + (1 + R) * (l ^ 2 + u ^ 2) := by rw [m.hw]; ring
      rw [e]; have : 0 < 2 * u - d := by linarith
      positivity
  · rw [ww, gg, hT]
    have := mul_pos lu (sub_pos.2 wZ)
    have : 0 < u * (n - d) * (1 + u * w) := by positivity
    linarith
  · rw [gg]
    rcases le_or_gt l 0 with c | c
    · have i1 : 0 ≤ (-l) * u := mul_nonneg (by linarith) u0.le
      have i2 : 0 < (1 - l * u) * (1 * (U + u * (T + n))) := mul_pos (by linarith) (by rw [hT]; linarith)
      have := mul_pos lu (sub_pos.2 wZ'); linarith
    · rw [e5]; have : 0 < l * (w - u) * (U + u * (n - d)) := mul_pos (mul_pos c (by linarith)) (by linarith)
      linarith
  · rw [ww, ← hR, ← m.hL, e6]; exact B

/-- 064zzb, (1). -/
theorem Cy.abcNear (h : Cy b u a T n l) {R d g w q L Z U Δ J V : ℝ} (hR : R = b ^ 2) (hT : T = -d) (m : Mid R u a d n g w q L Z U Δ J V) (c : (0 < l ∧ l * g ≤ 1) ∨ (l < 0 ∧ 0 < a ∧ -l * (1 + a * u) ≤ u - a)) : False := by
  obtain ⟨⟨n0, w0, nd, nu, uw, au⟩, ⟨L1, Z0, U0, Δ0, J1, q1, qV⟩, -, E1, E2, E3, -, -⟩ := m.facts
  have R0 := m.R0; have u0 := m.u0; have d0 := m.d0; have g0 := m.g0
  have R1 : 0 < 1 + R := by linarith
  have L0 : 0 < L := by linarith
  have J0 : 0 < J := by linarith
  have ZL : Z * 1 < Z * L := mul_lt_mul_of_pos_left L1 Z0
  have pos : 0 < u * w * Z := by positivity
  have RZ : 0 < R * (Z * L - Z) := mul_pos R0 (by linarith)
  have ZL0 : 0 < Z * L := by positivity
  rcases c with ⟨l0, lg⟩ | ⟨l0, a0, lm⟩
  · refine h.abcMid hR hT m (by linarith) ?_ ?_
    · have : J * (l * g - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos J0.le (by linarith)
      linarith
    · have i1 : 0 ≤ R * (1 - l * g) * (d * Δ * l) := mul_nonneg (mul_nonneg R0.le (by linarith)) (by positivity)
      have i2 : 0 < R * (l * g) * Z := by positivity
      linarith
  · obtain ⟨p, hp⟩ : ∃ p, p = -l := ⟨_, rfl⟩
    have lp : l = -p := by rw [hp]; ring
    subst lp
    have p0 : 0 < p := by linarith
    rw [neg_neg] at lm
    have pu : p < u := by have : 0 < p * (a * u) := (by positivity); linarith
    refine h.abcMid hR hT m (by linarith) ?_ ?_
    · have : 0 < J * (p * g) := by positivity
      linarith
    · -- `(1 + g p) (1 + u p) ≤ L`
      have A0 : 0 < 1 + a ^ 2 := by positivity
      have B0 : 0 < 1 + a * u := by positivity
      have ga : g * (1 + a ^ 2) = a * (1 + a * u) := by rw [m.hg]; linear_combination (-1 : ℝ) * m.hd
      have i1 : 1 + g * p ≤ 1 + a * (u - a) / (1 + a ^ 2) := by
        have := mul_le_mul_of_nonneg_left lm a0.le
        have e : g * p = a * (p * (1 + a * u)) / (1 + a ^ 2) := by rw [eq_div_iff A0.ne']; linear_combination p * ga
        rw [e]; linarith [div_le_div_of_nonneg_right this A0.le]
      have i2 : 1 + u * p ≤ 1 + u * (u - a) / (1 + a * u) := by
        rw [mul_div_assoc]; have : p ≤ (u - a) / (1 + a * u) := by rw [le_div_iff₀ B0]; exact lm
        have := mul_le_mul_of_nonneg_left this u0.le; linarith
      have i3 : (1 + g * p) * (1 + u * p) ≤ L / (1 + a ^ 2) := by
        refine (mul_le_mul i1 i2 (by positivity) ?_).trans_eq ?_
        · have : 0 ≤ a * (u - a) / (1 + a ^ 2) := div_nonneg (mul_nonneg a0.le (by linarith)) A0.le
          linarith
        · rw [m.hL]; field_simp; ring
      have i4 : L / (1 + a ^ 2) ≤ L := div_le_self L0.le (by have := sq_nonneg a; linarith)
      have i5 : Z + d * Δ * p ≤ Z * (1 + u * p) := by have : 0 < L * g * p := by positivity
                                                      have e : Z * (u * p) - d * Δ * p = L * g * p := by rw [← E2]; ring
                                                      linarith
      have i6 := mul_le_mul_of_nonneg_left i5 (by positivity : 0 ≤ 1 + g * p)
      have i7 := mul_le_mul_of_nonneg_left (i3.trans i4) Z0.le
      have i8 : (1 + g * p) * (Z + d * Δ * p) ≤ Z * L := by linarith
      have i9 := mul_le_mul_of_nonneg_left i8 R0.le
      linarith

end CycleOfBlockers
