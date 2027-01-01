import CycleOfBlockers.Middle

/-! # Type 12 with `T < 0 < u + T`: the tests on two stars, and the end (064zzb §3, 4, 5) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace CycleOfBlockers

variable {b u a T n l : ℝ}

/-- `A, D` for `l < 0`. -/
theorem Cy.adMid {p : ℝ} (h : Cy b u a T n (-p)) {R d g w q L Z U Δ J V : ℝ} (hR : R = b ^ 2) (hT : T = -d) (m : Mid R u a d n g w q L Z U Δ J V) (p0 : 0 < p) (c : (a < 0 ∧ 1 < -a * u) ∨ (0 < a ∧ u - a < p * (1 + a * u) ∧ n < a * V)) : False := by
  obtain ⟨⟨n0, w0, nd, nu, uw, au⟩, ⟨L1, Z0, U0, Δ0, J1, q1, qV⟩, -, -⟩ := m.facts
  have u0 := m.u0
  have q' : q = 1 - b ^ 2 * (n * T) := by rw [m.hq, hT, ← hR]; ring
  have V' : V = 1 + b ^ 2 * n ^ 2 := by rw [m.hV, ← hR]
  have D0 : 0 < 1 + p * u := by positivity
  have V0 : 0 < V := by linarith
  have e1 : (-p + u) / (-p * u - 1) = -((u - p) / (1 + p * u)) := by rw [← neg_div_neg_eq, ← neg_div]; congr 1 <;> ring
  have e2 : (q * -p + u) / (-p * u - 1) = -((u - q * p) / (1 + p * u)) := by rw [← neg_div_neg_eq, ← neg_div]; congr 1 <;> ring
  have s1 : -((u - p) / (1 + p * u)) ≤ 1 / u := by rw [← neg_div, div_le_div_iff₀ D0 u0]; have := sq_nonneg u; linarith
  have s2 : -((u - q * p) / (1 + p * u)) ≤ q / u := by rw [← neg_div, div_le_div_iff₀ D0 u0]; have : 0 < q * p := by positivity
                                                       have : 0 < u ^ 2 := by positivity
                                                       linarith
  have s3 : (u - q * p) / (1 + p * u) ≤ (u - p) / (1 + p * u) := div_le_div_of_nonneg_right (by have := mul_lt_mul_of_pos_right q1 p0; linarith) D0.le
  have iu0 : 0 < 1 / u := by positivity
  have qu0 : 0 < q / u := by positivity
  have ne : -p * u - 1 ≠ 0 := by intro e; linarith
  have sm : (u - p) / (1 + p * u) < u := by rw [div_lt_iff₀ D0]; have : 0 < u * (p * u) := by positivity
                                            linarith
  have quV : u * (q / u) < V := by rw [mul_div_assoc', mul_div_cancel_left₀ _ u0.ne']; exact qV
  have uu : u * (1 / u) = 1 := by field_simp
  rcases c with ⟨a0, c⟩ | ⟨a0, c1, c2⟩
  · have ia : -(1 / a) < u := by
      have e : -(1 / a) = 1 / -a := by rw [one_div_neg_eq_neg_one_div]
      rw [e, div_lt_iff₀ (by linarith)]; linarith
    have ia0 : 1 / a < 0 := one_div_neg.2 a0
    obtain ⟨ν, hν⟩ : ∃ ν, ν = max n (max (-(1 / a)) ((u - p) / (1 + p * u))) := ⟨_, rfl⟩
    have ν1 : n ≤ ν := by rw [hν]; exact le_max_left _ _
    have ν2 : -(1 / a) ≤ ν := by rw [hν]; exact (le_max_left _ _).trans (le_max_right _ _)
    have ν3 : (u - p) / (1 + p * u) ≤ ν := by rw [hν]; exact (le_max_right _ _).trans (le_max_right _ _)
    have νu : ν < u := by rw [hν]; exact max_lt nu (max_lt ia sm)
    have k1 := mul_lt_mul_of_pos_right νu iu0
    have k2 := mul_lt_mul_of_pos_right νu qu0
    exact h.ad q' V' ne (1 / u) ν (q / u) ν iu0.le qu0.le (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) le_rfl (by rw [e1]; linarith) (by rw [e1]; exact s1) (by rw [e2]; linarith) (by rw [e2]; exact s2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · have ia0 : 0 < 1 / a := by positivity
    have sa : (u - p) / (1 + p * u) < a := by rw [div_lt_iff₀ D0]; linarith
    have aa : a * (1 / a) = 1 := by field_simp
    have ia : 1 / u ≤ 1 / a := one_div_le_one_div_of_le a0 au.le
    have na : n * (1 / a) < V := by rw [mul_one_div, div_lt_iff₀ a0]; linarith
    obtain ⟨ν, hν⟩ : ∃ ν, ν = max 0 ((u - p) / (1 + p * u)) := ⟨_, rfl⟩
    have ν1 : 0 ≤ ν := by rw [hν]; exact le_max_left _ _
    have ν3 : (u - p) / (1 + p * u) ≤ ν := by rw [hν]; exact le_max_right _ _
    have νu : ν < u := by rw [hν]; exact max_lt u0 sm
    have νa : ν < a := by rw [hν]; exact max_lt a0 sa
    have k1 := mul_lt_mul_of_pos_right νa ia0
    have k2 := mul_lt_mul_of_pos_right νu qu0
    have k3 := mul_lt_mul_of_pos_right nu qu0
    have n1 := le_max_left n ν; have n2 := le_max_right n ν
    have l1 := le_max_left (q / u) (1 / a); have l2 := le_max_right (q / u) (1 / a)
    refine h.ad q' V' ne (1 / a) ν (max (q / u) (1 / a)) (max n ν) ia0.le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ia (by linarith) l1 (by rw [e1]; linarith) (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e2]; linarith) (by linarith) le_rfl (by linarith) l2
      (by linarith) ?_ ?_ (max_lt' na (by linarith))
    · rw [mul_comm]; exact max_lt' (by rw [mul_comm]; exact max_lt' (by linarith) (by linarith)) (by rw [mul_comm]; exact max_lt' na (by linarith))
    · rw [mul_comm]; exact max_lt' (by linarith) (by linarith)

/-- `B, D` for `1 < l g`. -/
theorem Cy.bdMid (h : Cy b u a T n l) {R d g w q L Z U Δ J V : ℝ} (hR : R = b ^ 2) (hT : T = -d) (m : Mid R u a d n g w q L Z U Δ J V) (l0 : 0 < l) (lg : 1 < l * g) (c : (a < 0 ∧ 1 + a * n < 0) ∨ (0 < a ∧ a < R * n ∧ 1 + a * u < (w - a) * l)) : False := by
  obtain ⟨⟨n0, w0, nd, nu, uw, au⟩, ⟨L1, Z0, U0, Δ0, J1, q1, qV⟩, ⟨N1, N2, N3, N4⟩, E1, E2, E3, E4, E5⟩ := m.facts
  have u0 := m.u0; have R0 := m.R0; have d0 := m.d0
  have bw : (1 + b ^ 2) * n = w := by rw [← hR]; exact m.hn
  have V' : V = 1 + b ^ 2 * n ^ 2 := by rw [m.hV, ← hR]
  have J' : J = 1 + (1 + b ^ 2) * n ^ 2 := by rw [m.hJ, ← bw]; ring
  have Δ' : Δ = 1 + u * ((1 + b ^ 2) * n) := by rw [m.hΔ, bw]
  have V0 : 0 < V := by linarith
  have J0 : 0 < J := by linarith
  have B1 : 1 < 1 + b ^ 2 := by rw [← hR]; linarith
  have gu : g < u := by rw [m.hg]; linarith
  have lu : 1 < l * u := by have := mul_lt_mul_of_pos_left gu l0; linarith
  have ρ0 : 0 < u - n := by linarith
  have S0 : 0 < J * l + (u - n) := by have := mul_pos J0 l0; linarith
  obtain ⟨S, hS⟩ : ∃ S, S = J * l + (u - n) := ⟨_, rfl⟩
  rw [← hS] at S0
  have DS : 0 < Δ / S := by positivity
  have k0 : Δ < w * S := by
    have i1 : J * l * u = J + J * (l * u - 1) := by ring
    have i2 := mul_pos J0 (sub_pos.2 lu)
    refine lt_of_mul_lt_mul_left (?_ : u * _ < u * _) u0.le
    have i3 : u * (w * S) = w * (J * l * u) + u * w * (u - n) := by rw [hS]; ring
    have i4 := mul_pos w0 i2
    have i5 : w * J + u * w * (u - n) - u * Δ = (w - u) + w * n * (w - u) := by rw [m.hJ, m.hΔ]; ring
    have i6 : 0 < (w - u) + w * n * (w - u) := by have : 0 < w - u := by linarith
                                                  positivity
    rw [i3, i1]; linarith
  have k1 : Δ / S < w := by rw [div_lt_iff₀ S0]; exact k0
  have in0 : 0 < 1 / n := by positivity
  have f0 : ((u - n) * (J * l) - V - n * u) / S ≤ u - n := by
    rw [div_le_iff₀ S0, hS]; have : 0 < (u - n) * (u - n) := by positivity
    have : 0 < n * u := by positivity
    linarith
  have f1 : -n ≤ ((u - n) * (J * l) - V - n * u) / S := by
    rw [le_div_iff₀ S0, hS]
    have : 0 < J * (l * u - 1) := mul_pos J0 (by linarith)
    have e : (u - n) * (J * l) - V - n * u - -n * (J * l + (u - n)) = J * (l * u - 1) := by rw [← N2]; ring
    linarith
  have nρ : (u - n) * n < V := by have : 0 < q := by linarith
                                  linarith
  have wn : w * (1 / n) = 1 + b ^ 2 := by rw [← bw]; field_simp
  have BV : 1 + b ^ 2 < (1 + b ^ 2) * V := by have := mul_lt_mul_of_pos_left (by linarith : 1 < V) (by linarith : 0 < 1 + b ^ 2); linarith
  have nn : n * (1 / n) = 1 := by field_simp
  have c11 : Δ / S * (1 / n) < 1 + b ^ 2 := by rw [← wn]; exact mul_lt_mul_of_pos_right k1 in0
  have c12 : Δ / S * (u - n) < (1 + b ^ 2) * V := by
    have i1 := mul_lt_mul_of_pos_right k1 ρ0
    have i2 : w * (u - n) = (1 + b ^ 2) * ((u - n) * n) := by rw [← bw]; ring
    have := mul_lt_mul_of_pos_left nρ (by linarith : 0 < 1 + b ^ 2); linarith
  rcases c with ⟨a0, c⟩ | ⟨a0, c1, c2⟩
  · have wa : 0 < w - a := by linarith
    obtain ⟨η, hη⟩ : ∃ η, η = (1 + a * n) / (w - a) := ⟨_, rfl⟩
    have h0 : η < 0 := by rw [hη]; exact div_neg_of_neg_of_pos c wa
    have h1 : -n < η := by rw [hη, lt_div_iff₀ wa]; have : 0 < 1 + n * w := by positivity
                           linarith
    have h2 : -w < (1 + b ^ 2) * η := by have := mul_lt_mul_of_pos_left h1 (by linarith : 0 < 1 + b ^ 2); linarith
    have h3 : (1 + b ^ 2) * η < 0 := mul_neg_of_pos_of_neg (by linarith) h0
    obtain ⟨ν, hν⟩ : ∃ ν, ν = max (Δ / S) (-((1 + b ^ 2) * η)) := ⟨_, rfl⟩
    have ν1 : Δ / S ≤ ν := by rw [hν]; exact le_max_left _ _
    have ν2 : -((1 + b ^ 2) * η) ≤ ν := by rw [hν]; exact le_max_right _ _
    have νw : ν < w := by rw [hν]; exact max_lt k1 (by linarith)
    have j1 := mul_lt_mul_of_pos_right νw in0
    have j2 := mul_lt_mul_of_pos_right νw ρ0
    have i2 : w * (u - n) = (1 + b ^ 2) * ((u - n) * n) := by rw [← bw]; ring
    have i3 := mul_lt_mul_of_pos_left nρ (by linarith : 0 < 1 + b ^ 2)
    exact h.bd V' J' Δ' (by rw [← hS]; exact S0.ne') (by rw [bw]; exact wa.ne') (1 / n) ν (u - n) n in0.le ρ0.le (by linarith) (by linarith) le_rfl le_rfl (by linarith) (by linarith) le_rfl (by rw [← hS]; linarith) (by rw [← hS]; linarith) (by rw [← hS]; exact f1) (by rw [← hS]; exact f0)
      (by rw [bw, ← hη]; linarith) (by rw [bw, ← hη]; linarith) (by rw [bw, ← hη]; linarith) (by rw [bw, ← hη]; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · have wa : 0 < w - a := by
      have : w = n + R * n := by rw [← m.hn]; ring
      linarith
    obtain ⟨η, hη⟩ : ∃ η, η = (1 + a * n) / (w - a) := ⟨_, rfl⟩
    have h0 : 0 < η := by rw [hη]; positivity
    have h3 : 0 < (1 + b ^ 2) * η := by positivity
    have nh : n * η < V := by
      rw [hη, mul_div_assoc', div_lt_iff₀ wa]
      have e : V * (w - a) - n * (1 + a * n) = (R * n - a) * J := by rw [m.hV, m.hJ, ← m.hn]; ring
      have : 0 < (R * n - a) * J := mul_pos (by linarith) J0
      linarith
    have hΔ1 : Δ / S * η < 1 := by
      rw [hη, div_mul_div_comm, div_lt_one (by positivity), hS]
      have i1 := mul_lt_mul_of_pos_right c2 J0
      have e : (1 + a * n) * Δ - (w - a) * (u - n) = (1 + a * u) * J := by rw [m.hΔ, m.hJ]; ring
      linarith
    have l1 := le_max_left (1 / n) ((1 + b ^ 2) * η); have l2 := le_max_right (1 / n) ((1 + b ^ 2) * η)
    have l3 := le_max_left (u - n) η; have l4 := le_max_right (u - n) η
    have B0 : 0 < 1 + b ^ 2 := by linarith
    have j1 := mul_lt_mul_of_pos_left hΔ1 B0
    have j2 := mul_lt_mul_of_pos_left nh B0
    exact h.bd V' J' Δ' (by rw [← hS]; exact S0.ne') (by rw [bw]; exact wa.ne') (max (1 / n) ((1 + b ^ 2) * η)) (Δ / S) (max (u - n) η) n (by linarith) (by linarith) DS.le (by linarith) l1 le_rfl (by linarith) (by linarith) l3 (by rw [← hS]) (by rw [← hS]; linarith) (by rw [← hS]; exact f1) (by rw [← hS]; linarith)
      (by rw [bw, ← hη]; linarith) (by rw [bw, ← hη]; exact l2) (by rw [bw, ← hη]; linarith) (by rw [bw, ← hη]; exact l4) (by rw [mul_comm]; exact max_lt' (by linarith) (by linarith)) (by rw [mul_comm]; exact max_lt' (by linarith) (by linarith)) (by rw [mul_comm]; exact max_lt' (by linarith) (by linarith)) (by rw [mul_comm]; exact max_lt' (by linarith) (by linarith))

/-- The axis of `C` for `0 < a`. -/
theorem Mid.axis {R d g w q L Z U Δ J V : ℝ} (m : Mid R u a d n g w q L Z U Δ J V) (a0 : 0 < a) : ∃ H, H * (1 + a ^ 2) = 1 + u * a ∧ 1 < H ∧ H = 1 + a * d ∧ g = a * H ∧ H ^ 2 * (1 + a ^ 2) ≤ L ∧ (1 + a ^ 2) * (U - R * (u * n) * H) = L * (1 + a ^ 2 - R * n * a) := by
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have hd := m.hd
  have e : (1 + a * d) * (1 + a ^ 2) = 1 + u * a := by linear_combination a * hd
  refine ⟨1 + a * d, e, by have := mul_pos a0 m.d0; linarith, rfl, ?_, ?_, ?_⟩
  · refine mul_right_cancel₀ A0.ne' ?_; rw [m.hg]; linear_combination (-(1 + a ^ 2)) * hd
  · refine le_of_mul_le_mul_right (?_ : _ * (1 + a ^ 2) ≤ _ * (1 + a ^ 2)) A0
    have : (1 + a * d) ^ 2 * (1 + a ^ 2) * (1 + a ^ 2) = (1 + u * a) ^ 2 := by rw [← e]; ring
    rw [this, m.hL]; have := sq_nonneg (u - a); linarith
  · have : (1 + a ^ 2) * (U - R * (u * n) * (1 + a * d)) = (1 + a ^ 2) * U - R * (u * n) * ((1 + a * d) * (1 + a ^ 2)) := by ring
    rw [this, e, m.hU, m.hq, m.hL]; linear_combination (R * n) * hd

/-- `C, E` for `l < 0`, `a V ≤ n` (064zzb §4). -/
theorem Cy.ceNeg {p : ℝ} (h : Cy b u a T n (-p)) {R d g w q L Z U Δ J V : ℝ} (hR : R = b ^ 2) (hT : T = -d) (m : Mid R u a d n g w q L Z U Δ J V) (p0 : 0 < p) (a0 : 0 < a) (c1 : u - a < p * (1 + a * u)) (c2 : a * V ≤ n) : False := by
  obtain ⟨⟨n0, w0, nd, nu, uw, au⟩, ⟨L1, Z0, U0, Δ0, J1, q1, qV⟩, ⟨N1, N2, N3, N4⟩, E1, E2, E3, E4, E5⟩ := m.facts
  have u0 := m.u0; have R0 := m.R0; have d0 := m.d0; have g0 := m.g0
  obtain ⟨H, hH, H1, Hd, gH, HL, HU⟩ := m.axis a0
  have L0 : 0 < L := by linarith
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have B0 : 0 < 1 + u * a := by positivity
  have R1 : 0 < 1 + R := by linarith
  have gu : g < u := by rw [m.hg]; linarith
  have Ran : R * n * a * n ≤ n - a := by rw [m.hV] at c2; linarith
  have Ran1 : R * n * a < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * n < _ * n) n0.le; linarith
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + a ^ 2 - R * n * a := ⟨_, rfl⟩
  have D1 : a < D * n := by rw [hD]; have : 0 < a ^ 2 * n := by positivity
                            linarith
  have D0 : 0 < D := by rw [hD]; have : 0 < a ^ 2 := by positivity
                        linarith
  rw [← hD] at HU
  have δ0 : 0 < n - d := by linarith
  have t1 : T / -p = d / p := by rw [hT, neg_div_neg_eq]
  have t2 : L * (u + T) / -p = -(L * g / p) := by rw [m.hg, hT, div_neg]; congr 2
  have t3 : L * (n + T) / -p = -(L * (n - d) / p) := by rw [hT, div_neg]; congr 2
  have t4 : L / (-p) ^ 2 = L / p ^ 2 := by rw [neg_sq]
  have dH : d / p ≤ H := by
    rw [div_le_iff₀ p0]
    have e1 : H * (u - a) = d * (1 + u * a) := by rw [← m.hd, ← hH]; ring
    have := mul_lt_mul_of_pos_left c1 (by linarith : 0 < H)
    refine le_of_mul_le_mul_right (?_ : _ * (1 + u * a) ≤ _ * (1 + u * a)) B0; linarith
  have ZD : Z / Δ ≤ 1 := by rw [div_le_one Δ0]; have : 0 < R * d * g := by positivity
                            linarith
  have P0 : 0 < L / p ^ 2 := by positivity
  have Lg : 0 < L * g / p := by positivity
  have Lδ : 0 < L * (n - d) / p := by positivity
  have n1 : 0 < u * n * Z / U := by positivity
  have n2 : 0 < (u * n * Z + L * (n - d) / p) / U := by positivity
  have gH2 : g ^ 2 * (1 + u * a) ≤ a * u * L := by
    have e1 : g ^ 2 * (1 + u * a) = a * g * (H ^ 2 * (1 + a ^ 2)) := by rw [← hH, gH]; ring
    rw [e1]
    have i1 := mul_le_mul_of_nonneg_left HL (by positivity : 0 ≤ a * g)
    have i2 := mul_le_mul_of_nonneg_left gu.le (by positivity : 0 ≤ a * L)
    linarith
  have UR : R * (1 + u * a) * (n * u) < (1 + a ^ 2) * U := by
    have e1 : R * (1 + u * a) * (n * u) = (1 + a ^ 2) * (R * (u * n) * H) := by rw [← hH]; ring
    have := mul_pos L0 D0; rw [e1]; linarith
  have k1 : u * n * Z / U * H * b ^ 2 < Z := by
    rw [← hR, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ U0]
    have i1 : 0 < U - R * (u * n) * H := pos_of_mul_pos_right (by rw [HU]; positivity) A0.le
    have := mul_pos Z0 i1; linarith
  have quad : 0 < D * Z * p ^ 2 - R * (1 + u * a) * (n - d) * p + (1 + a ^ 2) * U := by
    -- multiply by `4 D Z`
    refine pos_of_mul_pos_right (?_ : 0 < 4 * (D * Z) * _) (by positivity)
    have e1 : 4 * (D * Z) * (D * Z * p ^ 2 - R * (1 + u * a) * (n - d) * p + (1 + a ^ 2) * U) = (2 * (D * Z) * p - R * (1 + u * a) * (n - d)) ^ 2 + (4 * (D * Z) * ((1 + a ^ 2) * U) - (R * (1 + u * a) * (n - d)) ^ 2) := by ring
    have i1 := mul_lt_mul_of_pos_left UR (by positivity : 0 < 4 * (D * Z))
    have i2 : 4 * (a * Z) * (R * (1 + u * a) * u) ≤ 4 * (D * Z) * (R * (1 + u * a) * (n * u)) := by
      have := mul_le_mul_of_nonneg_right D1.le (by positivity : 0 ≤ 4 * Z * (R * (1 + u * a) * u)); linarith
    have i3 : (R * (1 + u * a) * (n - d)) ^ 2 ≤ R * (1 + u * a) * (a * u * L) := by
      have j1 : (R * (n - d)) ^ 2 ≤ R * g ^ 2 := by
        have j2 : R * (n - d) ^ 2 ≤ (1 + R) * (n - d) * ((1 + R) * (n - d)) := by have : 0 ≤ (1 + R + R ^ 2) * (n - d) ^ 2 := (by positivity); linarith
        rw [N3] at j2; have := mul_le_mul_of_nonneg_left j2 R0.le; linarith
      have j3 : (R * (1 + u * a) * (n - d)) ^ 2 = (1 + u * a) ^ 2 * (R * (n - d)) ^ 2 := by ring
      have j4 := mul_le_mul_of_nonneg_left j1 (by positivity : 0 ≤ (1 + u * a) ^ 2)
      have j5 := mul_le_mul_of_nonneg_left gH2 (by positivity : 0 ≤ R * (1 + u * a))
      rw [j3]; linarith
    have i4 : R * (1 + u * a) * (a * u * L) ≤ 4 * (a * Z) * (R * (1 + u * a) * u) := by
      have : L ≤ 4 * Z := by rw [m.hZ]; have : 0 < R * d ^ 2 := by positivity
                             linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ R * (1 + u * a) * (a * u)); linarith
    have i5 := sq_nonneg (2 * (D * Z) * p - R * (1 + u * a) * (n - d))
    rw [e1]; linarith
  have k2 : (u * n * Z + L * (n - d) / p) / U * H * b ^ 2 < Z + L / p ^ 2 := by
    rw [← hR, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ U0]
    have e1 : (1 + a ^ 2) * ((Z + L / p ^ 2) * U - (u * n * Z + L * (n - d) / p) * H * R) = L / p ^ 2 * (D * Z * p ^ 2 - R * (1 + u * a) * (n - d) * p + (1 + a ^ 2) * U) := by
      have : (1 + a ^ 2) * ((Z + L / p ^ 2) * U - (u * n * Z + L * (n - d) / p) * H * R) = Z * ((1 + a ^ 2) * (U - R * (u * n) * H)) + L / p ^ 2 * ((1 + a ^ 2) * U) - L * (n - d) / p * R * (H * (1 + a ^ 2)) := by ring
      rw [this, HU, hH]; field_simp; ring
    have i1 := mul_pos P0 quad
    rw [← e1] at i1; linarith [pos_of_mul_pos_right i1 A0.le]
  have quad' : 0 < (1 + a ^ 2 + R) * (Z * p ^ 2) - R * (1 + u * a) * g * p + (1 + a ^ 2) * Δ := by
    refine pos_of_mul_pos_right (?_ : 0 < 4 * (1 + a ^ 2 + R) * Z * _) (by positivity)
    have e1 : 4 * (1 + a ^ 2 + R) * Z * ((1 + a ^ 2 + R) * (Z * p ^ 2) - R * (1 + u * a) * g * p + (1 + a ^ 2) * Δ) = (2 * (1 + a ^ 2 + R) * Z * p - R * (1 + u * a) * g) ^ 2 + (4 * (1 + a ^ 2 + R) * Z * ((1 + a ^ 2) * Δ) - (R * (1 + u * a) * g) ^ 2) := by ring
    have i1 : R * a ^ 2 ≤ 1 := by
      have : a < n := by have : a * 1 < a * V := mul_lt_mul_of_pos_left (by linarith) a0
                         linarith
      have := mul_lt_mul_of_pos_left this (by positivity : 0 < R * a); linarith
    have i2 : (R * (1 + u * a) * g) ^ 2 = R * (R * a ^ 2) * ((H ^ 2 * (1 + a ^ 2)) ^ 2) := by rw [← hH, gH]; ring
    have i3 : (H ^ 2 * (1 + a ^ 2)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) HL 2
    have i4 : R * (R * a ^ 2) * ((H ^ 2 * (1 + a ^ 2)) ^ 2) ≤ R * 1 * L ^ 2 := mul_le_mul (mul_le_mul_of_nonneg_left i1 R0.le) i3 (by positivity) (by positivity)
    have i5 : L * L ≤ Z * Δ := mul_le_mul (by rw [m.hZ]; have : 0 < R * d ^ 2 := by positivity
                                              linarith) (by rw [m.hΔ, m.hL, m.hw]; have : 0 < u * (R * d) := by positivity
                                                            linarith) L0.le Z0.le
    have i6 := mul_le_mul_of_nonneg_left i5 R0.le
    have i7 : 0 < Z * Δ := by positivity
    have i8 : R * (Z * Δ) ≤ (1 + a ^ 2 + R) * (1 + a ^ 2) * (Z * Δ) := mul_le_mul_of_nonneg_right (by have : 0 ≤ a ^ 2 * (1 + a ^ 2 + R) := by positivity
                                                                                                      have := sq_nonneg a; linarith) i7.le
    have i9 := sq_nonneg (2 * (1 + a ^ 2 + R) * Z * p - R * (1 + u * a) * g)
    have i10 := mul_pos R0 i7
    rw [e1, i2]; linarith
  have k3 : -((Z + -(L * g / p)) / Δ) * H * b ^ 2 < Z + L / p ^ 2 := by
    have e0 : -((Z + -(L * g / p)) / Δ) = (L * g / p - Z) / Δ := by rw [← neg_div]; congr 1; ring
    rw [e0, ← hR, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ Δ0]
    have e1 : (1 + a ^ 2) * ((Z + L / p ^ 2) * Δ - (L * g / p - Z) * H * R) = L / p ^ 2 * ((1 + a ^ 2 + R) * (Z * p ^ 2) - R * (1 + u * a) * g * p + (1 + a ^ 2) * Δ) := by
      have j1 : (1 + a ^ 2) * Δ + R * (1 + u * a) = L * (1 + a ^ 2 + R) := by rw [m.hΔ, m.hw, m.hL]; linear_combination (u * R) * m.hd
      have : (1 + a ^ 2) * ((Z + L / p ^ 2) * Δ - (L * g / p - Z) * H * R) = Z * ((1 + a ^ 2) * Δ + R * (H * (1 + a ^ 2))) + L / p ^ 2 * ((1 + a ^ 2) * Δ) - L * g / p * R * (H * (1 + a ^ 2)) := by ring
      rw [this, hH, j1]; field_simp; ring
    have i1 := mul_pos P0 quad'
    rw [← e1] at i1; linarith [pos_of_mul_pos_right i1 A0.le]
  have q' : q = 1 - b ^ 2 * (n * T) := by rw [m.hq, hT, ← hR]; ring
  have Δ' : Δ = 1 + u * (u - b ^ 2 * T) := by rw [m.hΔ, m.hw, hT, ← hR]; ring
  obtain ⟨ν, hν⟩ : ∃ ν, ν = max ((u * n * Z + L * (n - d) / p) / U) (-((Z + -(L * g / p)) / Δ)) := ⟨_, rfl⟩
  have ν1 : (u * n * Z + L * (n - d) / p) / U ≤ ν := by rw [hν]; exact le_max_left _ _
  have ν2 : -((Z + -(L * g / p)) / Δ) ≤ ν := by rw [hν]; exact le_max_right _ _
  have e3 : (-(u * n * Z) + -(L * (n - d) / p)) / U = -((u * n * Z + L * (n - d) / p) / U) := by rw [← neg_div]; congr 1; ring
  have Z1 : (Z + -(L * g / p)) / Δ ≤ Z / Δ := div_le_div_of_nonneg_right (by linarith) Δ0.le
  have dp : 0 < d / p := by positivity
  have z0 : 0 < Z / Δ := by positivity
  have νk : ν * H * b ^ 2 < Z + L / p ^ 2 := by
    rw [hν, mul_assoc]; exact max_lt' (by rw [← mul_assoc]; exact k2) (by rw [← mul_assoc]; exact k3)
  exact h.ce (Z := Z) q' m.hL (by rw [m.hZ, ← hR, hT]; ring) m.hU Δ' hH U0.ne' Δ0.ne' H (u * n * Z / U) H ν (by linarith) (by linarith) n1.le (by rw [t1]; linarith) (by rw [t1]; exact dH) (by linarith) (by linarith) (by rw [t2]; linarith) (by rw [t2]; linarith) (by rw [neg_div]) (by rw [neg_div]; linarith) (by rw [t3, e3]; linarith) (by rw [t3, e3]; linarith)
    (by linarith) le_rfl (by linarith) le_rfl k1 (by rw [t4]; exact νk) (by rw [t4]; linarith) (by rw [t4]; exact νk)

end CycleOfBlockers
