import CycleOfBlockers.Interval

/-! # Type 12 with `u + T < 0` (064zz §2, 3, 5) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace CycleOfBlockers

variable {b u a T n l : ℝ}

theorem qlt {p d l B : ℝ} (d0 : 0 < d) (h : p * l < B * d) : p / d * l < B := by rw [div_mul_eq_mul_div, div_lt_iff₀ d0]; exact h
theorem qq {p d c e R B : ℝ} (d0 : 0 < d) (e0 : 0 < e) (h : p * c * R < B * (d * e)) : p / d * (c / e) * R < B := by rw [div_mul_div_comm, div_mul_eq_mul_div, div_lt_iff₀ (mul_pos d0 e0)]; exact h

/-- The numbers of 064zz, 064zzb for `T = -d`. -/
theorem nums {R d q Z U L Δ J V w : ℝ} (hn : (1 + R) * n = w) (hw : w = u + R * d) (hq : q = 1 + R * (n * d)) (hL : L = 1 + u ^ 2) (hZ : Z = L + R * d ^ 2) (hU : U = u ^ 2 + q) (hΔ : Δ = 1 + u * w) (hJ : J = 1 + n * w) (hV : V = 1 + R * n ^ 2) :
    U * Δ - R * (u * n) * Z = L * J ∧ V + n ^ 2 = J ∧ (1 + R) * (n - d) = u - d ∧ (1 + R) * (u - n) = R * (u - d) := by
  have e1 : w = (1 + R) * n := hn.symm
  have e2 : R * d = (1 + R) * n - u := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hw] at hn; rw [hU, hq, hΔ, hZ, hL, hJ, hw]; linear_combination (-(u * (1 + u ^ 2))) * hn
  · rw [hV, hJ, e1]; ring
  · linarith
  · linarith

/-- **The interval test** for `u + T < 0`. -/
theorem Cy.inner (h : Cy b u a T n l) {d e q V Y : ℝ} (hd : d = -T) (he : e = d - u) (hq : q = 1 + b ^ 2 * (n * d)) (hV : V = 1 + b ^ 2 * n ^ 2) (hY : Y = 1 + d * (b ^ 2 * d + u)) (u0 : 0 < u) (n0 : 0 < n) (nd : n < d) (e0 : 0 < e) (aneg : a < 0) (l0 : 0 < l) (lu : l * u < 1)
    (ne : n * e < 1) (ae : e < -a * Y) (i1 : e * (l + u) < Y * (1 - l * u)) (i2 : e * (q * l + u) < V * Y * (1 - l * u)) : False := by
  obtain ⟨hb, a0, ht, hn, -, Y', y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, -⟩ := h
  have d0 : 0 < d := n0.trans nd
  have V1 : 1 ≤ V := by rw [hV]; have : 0 ≤ b ^ 2 * n ^ 2 := by positivity
                        linarith
  have Y1 : 1 ≤ Y := by rw [hY]; have : 0 ≤ d * (b ^ 2 * d + u) := by positivity
                        linarith
  have Y0 : 0 < Y := by linarith
  have V0 : 0 < V := by linarith
  have q1 : 1 ≤ q := by rw [hq]; have : 0 ≤ b ^ 2 * (n * d) := by positivity
                        linarith
  have lu0 : 0 < 1 - l * u := by linarith
  let y' : Y' → E := fun v => !₂[-y v 0, y v 1, -y v 2]
  have es : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [y']⟩
  obtain ⟨w, k', w5, w3⟩ := FirstTypes.rescale (k.same es) (fun n => if n = 0 ∨ n = 3 then -1 else 1) (fun n => by split_ifs <;> norm_num)
  have r0 : 0 < (q * l + u) / (1 - l * u) := by positivity
  have r1 : 0 < (l + u) / (1 - l * u) := by positivity
  have eY : 0 < e / Y := by positivity
  have ur : u ≤ (l + u) / (1 - l * u) := by rw [le_div_iff₀ lu0]; have : 0 < u * (l * u) := by positivity
                                            linarith
  have ur' : (l + u) / (1 - l * u) ≤ (q * l + u) / (1 - l * u) := div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_right q1 l0.le; linarith) lu0.le
  have ge : (u + -1 * d) / Y = -(e / Y) := by rw [he, ← neg_div]; congr 1; ring
  have ia : 1 / a < 0 := one_div_neg.2 aneg
  have μe : -(1 / a) * (e / Y) < 1 := by
    have : -(1 / a) * (e / Y) = e / (-a * Y) := by field_simp
    rw [this, div_lt_one (by have := neg_pos.2 aneg; positivity)]; exact ae
  have mix : ((d - n) * (e / Y)) / d ≤ e / Y := by rw [div_le_iff₀ d0]; have := mul_pos n0 eY; linarith
  have mu : 0 < n * u / d := by positivity
  have nA : n * (e / Y) < V := by rw [mul_div_assoc', div_lt_iff₀ Y0]; have := mul_le_mul V1 Y1 zero_le_one V0.le; linarith
  have rA : (q * l + u) / (1 - l * u) * (e / Y) < V := by rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith
  have rB : (l + u) / (1 - l * u) * (e / Y) < 1 := by rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith
  have split : ((d - n) * (-(e / Y)) + n * u) / d = -((d - n) * (e / Y) / d) + n * u / d := by ring
  have mp : 0 ≤ (d - n) * (e / Y) / d := div_nonneg (mul_nonneg (by linarith) eY.le) d0.le
  have nud : n * u / d ≤ u := by rw [div_le_iff₀ d0]; have := mul_le_mul_of_nonneg_right nd.le u0.le; linarith
  refine dac k' (b := b) (u := u) (a := a) (t := d) (m := n) (l := l) (ε := -1) (q := q) (V := V) (Y := Y) hb a0 (Or.inr rfl) ?_ ?_ ?_ ?_ ?_ ⟨κ, κ0, ?_⟩ hq hV (by rw [hY]; ring) u0 n0 nd Y0 lu0
    (A := max n ((q * l + u) / (1 - l * u))) (B := max ((l + u) / (1 - l * u)) (-(1 / a))) (C := e / Y) (D := e / Y) (n0.le.trans (le_max_left _ _)) eY.le eY.le (by linarith [le_max_left n ((q * l + u) / (1 - l * u))]) (by linarith) (le_max_right _ _) (by linarith) (le_max_left _ _) (by linarith)
    (by rw [ge]; linarith [le_max_left ((l + u) / (1 - l * u)) (-(1 / a))]) (by rw [ge, neg_neg]) (by rw [ge, split]; linarith [le_max_right n ((q * l + u) / (1 - l * u))]) (by rw [ge, split]; linarith) (by linarith [le_max_right n ((q * l + u) / (1 - l * u))]) (ur.trans (le_max_left _ _)) (le_max_right _ _) (by linarith)
    (max_lt' nA rA) (max_lt' nA rA) (max_lt' (by linarith) (by linarith)) (max_lt' rB μe)
  · rw [w5]; simp [y', y0]; ext i; fin_cases i <;> simp
  · rw [w5]; simp [y', y1]
  · rw [w5]; simp [y', y2, hd]
  · rw [w5]; simp [y', y3]; ext i; fin_cases i <;> simp
  · rw [w5]; simp only [show ¬((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 3) by decide, ite_false, one_smul, y', y4]; exact v3 (by simp [hd]) (by simp) (by simp)
  · rw [w3]; simp only [y', fA, smv]; exact v3 (by simp) (by simp) (by simp)

set_option maxHeartbeats 1000000 in
/-- **`u + T < 0`.** -/
theorem Cy.low (h : Cy b u a T n l) (u0 : 0 < u) (g0 : u + T < 0) : False := by
  obtain ⟨hb, a0, ht, hn, ⟨-, T0, -, l0⟩, -⟩ := id h
  have four := BothInteriors.four ht
  obtain ⟨R, hR⟩ : ∃ R, R = b ^ 2 := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨d, hd⟩ : ∃ d, d = -T := ⟨_, rfl⟩
  have dT : T = -d := by rw [hd]; ring
  obtain ⟨e, he⟩ : ∃ e, e = d - u := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he, hd]; linarith
  have d0 : 0 < d := by linarith
  have de : 4 * (d * e) ≤ 1 := by rw [dT] at four; rw [he]; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = u + R * d := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have hn' : (1 + R) * n = w := by rw [hw, hR, hn, dT]; ring
  have R1 : 0 < 1 + R := by linarith
  have n0 : 0 < n := pos_of_mul_pos_right (by rw [hn']; exact w0) R1.le
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + R * (n * d) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + u ^ 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = L + R * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = u ^ 2 + q := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 1 + u * w := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = 1 + n * w := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + R * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨N1, N2, N3, N4⟩ := nums hn' hw hq hL hZ hU hΔ hJ hV
  have nd : n < d := by
    have : (1 + R) * (n - d) < (1 + R) * 0 := by rw [N3]; linarith
    linarith [lt_of_mul_lt_mul_left this R1.le]
  have un : u < n := by
    have i1 : 0 < R * e := by positivity
    have : (1 + R) * (u - n) < (1 + R) * 0 := by rw [N4]; rw [he] at i1; linarith
    linarith [lt_of_mul_lt_mul_left this R1.le]
  have nw : n < w := by rw [← hn']; have : 0 < R * n := by positivity
                        linarith
  have q1 : 1 < q := by rw [hq]; have : 0 < R * (n * d) := by positivity
                        linarith
  have V1 : 1 < V := by rw [hV]; have : 0 < R * n ^ 2 := by positivity
                        linarith
  have L1 : 1 < L := by rw [hL]; have : 0 < u ^ 2 := by positivity
                        linarith
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have U0 : 0 < U := by rw [hU]; positivity
  have Δ1 : 1 < Δ := by rw [hΔ]; have : 0 < u * w := by positivity
                        linarith
  have J1 : 1 < J := by rw [hJ]; have : 0 < n * w := by positivity
                        linarith
  have Δ0 : 0 < Δ := by linarith
  have J0 : 0 < J := by linarith
  have V0 : 0 < V := by linarith
  have L0 : 0 < L := by linarith
  have ZΔ : Z - Δ = R * d * e := by rw [hZ, hL, hΔ, hw, he]; ring
  have dΔ : d * Δ - L * e = u * Z := by rw [hZ, hL, hΔ, hw, he]; ring
  have A0 : 0 < 1 + a ^ 2 := by positivity
  -- the axis of `C`
  have ga : a * (1 + u * a) = -(e * (1 + a ^ 2)) := by rw [he, hd]; linear_combination (-1 : ℝ) * ht
  have aneg : a < 0 := by
    have i1 : 0 < d * (1 + a ^ 2) := by positivity
    have i2 : a - u = -(d * (1 + a ^ 2)) := by rw [← ht, dT]; ring
    have i3 : u * (1 + a ^ 2) < d * (1 + a ^ 2) := mul_lt_mul_of_pos_right (by linarith) A0
    have : 0 ≤ u * a ^ 2 := by positivity
    linarith
  have ua : 0 < 1 + u * a := by
    by_contra c; push Not at c
    have : 0 ≤ a * (1 + u * a) := mul_nonneg_of_nonpos_of_nonpos aneg.le c
    have : 0 < e * (1 + a ^ 2) := by positivity
    linarith
  obtain ⟨H, hH⟩ : ∃ H, H = (1 + u * a) / (1 + a ^ 2) := ⟨_, rfl⟩
  have H0 : 0 < H := by rw [hH]; positivity
  have H1 : H ≤ 1 := by rw [hH, div_le_one A0]; have := mul_neg_of_pos_of_neg u0 aneg; have := sq_nonneg a; linarith
  have hH' : H * (1 + a ^ 2) = 1 + u * a := by rw [hH]; field_simp
  have eaH : e = -a * H := by rw [hH, mul_div_assoc', eq_div_iff A0.ne']; linarith
  have e_a : e ≤ -a := by rw [eaH]; have := mul_le_mul_of_nonneg_left H1 (neg_nonneg.2 aneg.le); linarith
  have adH : -a * d = 1 - H := by
    rw [hH, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff A0.ne', hd]; linear_combination a * ht
  have an1 : 0 < 1 + a * n := by have := mul_lt_mul_of_pos_left nd (neg_pos.2 aneg); linarith
  have Zd : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2 := by rw [hZ, hL, hR, dT]; ring
  have q' : q = 1 - b ^ 2 * (n * T) := by rw [hq, hR, dT]; ring
  have V' : V = 1 + b ^ 2 * n ^ 2 := by rw [hV, hR]
  have J' : J = 1 + (1 + b ^ 2) * n ^ 2 := by rw [hJ, ← hn', hR]; ring
  have Δ' : Δ = 1 + u * ((1 + b ^ 2) * n) := by rw [hΔ, ← hn', hR]
  have Δ'' : Δ = 1 + u * (u - b ^ 2 * T) := by rw [hΔ, hw, hR, dT]; ring
  have bw : (1 + b ^ 2) * n = w := by rw [← hR]; exact hn'
  have wa : 0 < w - a := by linarith
  have h1 : (1 + a * n) / (w - a) ≤ 1 / w := by rw [div_le_div_iff₀ wa w0]; have : a * (1 + n * w) < 0 := mul_neg_of_neg_of_pos aneg (by rw [← hJ]; exact J0)
                                                linarith
  have h0 : 0 < (1 + a * n) / (w - a) := by positivity
  have w1n : (1 + b ^ 2) * (1 / w) = 1 / n := by rw [← bw]; field_simp
  have h2 : (1 + b ^ 2) * ((1 + a * n) / (w - a)) ≤ 1 / n := by rw [← w1n]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 0 < (1 + b ^ 2) * ((1 + a * n) / (w - a)) := by positivity
  have in0 : 0 < 1 / n := by positivity
  have iw0 : 0 < 1 / w := by positivity
  have R1' : 0 < 1 + b ^ 2 := by positivity
  have nn : n * (1 / n) = 1 := by field_simp
  have nwR : n * (1 / w) < 1 := by rw [mul_one_div, div_lt_one w0]; exact nw
  have RV : 1 < (1 + b ^ 2) * V := by rw [← hR]; have := mul_pos R0 V0; linarith
  have uw : u < w := by linarith
  rcases lt_or_gt_of_ne l0 with l1 | l1
  · obtain ⟨p, hp⟩ : ∃ p, p = -l := ⟨_, rfl⟩
    have lp : l = -p := by rw [hp]; ring
    have p0 : 0 < p := by linarith
    subst lp
    rcases le_or_gt (p * q) u with c | c
    · -- `C, E`
      have pu : p < u := by have := mul_lt_mul_of_pos_left q1 p0; linarith
      have t1 : T / -p = d / p := by rw [dT, neg_div_neg_eq]
      have t2 : L * (u + T) / -p = L * e / p := by rw [he, hd, ← neg_div_neg_eq]; congr 1 <;> ring
      have t3 : L * (n + T) / -p = L * (d - n) / p := by rw [hd, ← neg_div_neg_eq]; congr 1 <;> ring
      have t4 : L / (-p) ^ 2 = L / p ^ 2 := by rw [neg_sq]
      have n₁0 : 0 < u * n * Z / U := by positivity
      have b1 : 1 ≤ Z / Δ := by rw [le_div_iff₀ Δ0]; have : 0 < R * d * e := by positivity
                                linarith
      have b2 : Z / Δ ≤ (Z + L * e / p) / Δ := div_le_div_of_nonneg_right (by have : 0 < L * e / p := (by positivity); linarith) Δ0.le
      have b3 : (Z + L * e / p) / Δ ≤ d / p := by
        rw [div_le_div_iff₀ Δ0 p0, (by field_simp : (Z + L * e / p) * p = Z * p + L * e)]
        have := mul_lt_mul_of_pos_left pu Z0; linarith
      have c0 : 0 < L * (d - n) / p := div_pos (mul_pos L0 (by linarith)) p0
      have c1 : (-(u * n * Z) + L * (d - n) / p) / U ≤ d / p := by
        rw [div_le_div_iff₀ U0 p0, (by field_simp : (-(u * n * Z) + L * (d - n) / p) * p = -(u * n * Z * p) + L * (d - n))]
        have : 0 < u * n * Z * p := by positivity
        have i1 : U = L + R * (n * d) := by rw [hU, hL, hq]; ring
        have : 0 < L * n + d * (R * (n * d)) := by positivity
        rw [i1]; linarith
      have c2 : -(u * n * Z / U) ≤ (-(u * n * Z) + L * (d - n) / p) / U := by rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) U0.le
      have P0 : 0 < L / p ^ 2 := by positivity
      have k1 : u * n * Z / U * (Z / Δ) * b ^ 2 < Z := by
        refine qq U0 Δ0 ?_; rw [← hR]
        have : 0 < Z * (L * J) := by positivity
        rw [← N1] at this; linarith
      have k2 : u * n * Z / U * (d / p) * b ^ 2 < Z + L / p ^ 2 := by
        refine qq U0 p0 ?_; rw [← hR, (by field_simp : (Z + L / p ^ 2) * (U * p) = U * (Z * p ^ 2 + L) / p), lt_div_iff₀ p0]
        -- `u (q - 1) Z p < U (Z p² + L)`
        have i1 : R * (n * d) = q - 1 := by rw [hq]; ring
        have i2 : u * n * Z * d * R * p = Z * (q - 1) * (u * p) := by rw [← i1]; ring
        have i3 : u ^ 2 * d < L * n := by
          have j1 : u * e < 1 := by have := mul_lt_mul_of_pos_right (by linarith : u < d) e0; linarith
          have j2 : (1 + R) * (L * n - u ^ 2 * d) = L * u + R * d - u ^ 2 * d := by rw [hL]; linear_combination (1 + u ^ 2) * hn' + (1 + u ^ 2) * hw
          have j3 : 0 < L * u + R * d - u ^ 2 * d := by
            have e5 : L * u - u ^ 2 * d = u * (1 - u * e) := by rw [hL, he]; ring
            have : 0 < u * (1 - u * e) := mul_pos u0 (by linarith)
            have : 0 < R * d := by positivity
            linarith
          rw [← j2] at j3; linarith [pos_of_mul_pos_right j3 R1.le]
        have i4 : R * d ^ 2 * u ^ 2 < L * (q - 1) := by rw [← i1]; have := mul_lt_mul_of_pos_left i3 (mul_pos R0 d0); linarith
        have i5 : Z * u ^ 2 < L * U := by
          rw [hZ, hU]; linarith
        -- `u p ≤ u²/q`
        rw [i2]
        refine lt_of_mul_lt_mul_right (?_ : _ * q < _ * q) (by linarith)
        have i6 : Z * (q - 1) * (u * p) * q ≤ Z * (q - 1) * u ^ 2 := by
          have := mul_le_mul_of_nonneg_left c (by have : 0 < q - 1 := by linarith
                                                  positivity : 0 ≤ Z * (q - 1) * u); linarith
        have i7 := mul_lt_mul_of_pos_left i5 (by linarith : 0 < q - 1)
        have i8 : 0 < U * L := by positivity
        have i9 : 0 < U * (Z * p ^ 2) * q := by positivity
        linarith
      refine h.ce q' hL (by rw [Zd, hL]) hU Δ'' hH' U0.ne' Δ0.ne' (Z / Δ) (u * n * Z / U) (d / p) (u * n * Z / U) (by positivity) (by positivity) n₁0.le ?_ ?_ ?_ le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k1 ?_ ?_ ?_
      · rw [t1]; have : 0 < d / p := by positivity
        linarith
      · rw [t1]
      · linarith
      · rw [t2]; linarith
      · rw [t2]; exact b3
      · rw [neg_div]
      · rw [neg_div]; linarith
      · rw [t3]; exact c2
      · rw [t3]; exact c1
      · linarith
      · linarith
      · linarith
      · linarith
      · rw [t4]; exact k2
      · rw [t4]; exact k2
      · rw [t4]; linarith
    · -- `B, D`
      obtain ⟨S, hS⟩ : ∃ S, S = J * p + (n - u) := ⟨_, rfl⟩
      have S0 : 0 < S := by rw [hS]; have := mul_pos J0 p0; linarith
      have eS : J * -p + (u - n) = -S := by rw [hS]; ring
      have e1 : -(Δ / (J * -p + (u - n))) = Δ / S := by rw [eS, div_neg, neg_neg]
      have e2 : ((u - n) * (J * -p) - V - n * u) / (J * -p + (u - n)) = (V + n * u - (n - u) * (J * p)) / S := by rw [eS, ← neg_div_neg_eq, neg_neg]; congr 1; ring
      have DS : 0 < Δ / S := by positivity
      have qJ : q = J - n * u := by rw [hq, hJ, hw]; ring
      have VR : V - q = -(R * n * (d - n)) := by rw [hV, hq]; ring
      -- the two bounds
      have k1 : n * ((V + n * u - (n - u) * (J * p)) / S) < V := by
        rw [mul_div_assoc', div_lt_iff₀ S0, hS]
        have i1 : 0 < J * (V + n * (n - u)) := mul_pos J0 (by have := mul_pos n0 (sub_pos.2 un); linarith)
        have i2 : 0 < J * (V + n * (n - u)) * (p * q - u) := mul_pos i1 (by linarith)
        have i3 : J * (V + n * (n - u)) * (p * q - u) = q * (V * (J * p + (n - u)) - n * (V + n * u - (n - u) * (J * p))) := by
          have : V = J - n ^ 2 := by linarith
          rw [qJ, this]; ring
        rw [i3] at i2; linarith [pos_of_mul_pos_right i2 (by linarith : 0 ≤ q)]
      have k2 : n * (Δ / S) < (1 + b ^ 2) * V := by
        rw [mul_div_assoc', div_lt_iff₀ S0]
        refine lt_of_mul_lt_mul_left (?_ : n * _ < n * _) n0.le
        have e3 : n * ((1 + b ^ 2) * V * S) = w * V * S := by rw [← bw]; ring
        rw [e3, hS]
        have i1 : u * w * (d - n) = n * (u * e) := by
          have : (1 + R) * (d - n) = e := by rw [he]; linarith
          rw [← hn', ← this]; ring
        have ue : u * e < 1 := by have := mul_lt_mul_of_pos_right (by linarith : u < d) e0; linarith
        have i2 : q * (u * w - R * n ^ 2) ≤ V * (u * w) := by
          have e4 : V * (u * w) - q * (u * w - R * n ^ 2) = R * n * (q * n - u * w * (d - n)) := by rw [hV, hq]; ring
          have : 0 ≤ R * n * (q * n - u * w * (d - n)) := by
            rw [i1]; refine mul_nonneg (by positivity) ?_
            have := mul_lt_mul_of_pos_left ue n0; have := mul_lt_mul_of_pos_left q1 n0; linarith
          linarith
        have i3 : u * w - R * n ^ 2 < w * V * p := by
          refine lt_of_mul_lt_mul_left (?_ : q * _ < q * _) (by linarith)
          have := mul_lt_mul_of_pos_left c (mul_pos V0 w0); linarith
        have i4 := mul_pos J0 (sub_pos.2 i3)
        have i5 : w * V * (J * p + (n - u)) - n * (n * Δ) = J * (w * V * p - (u * w - R * n ^ 2)) := by rw [hJ, hV, hΔ]; linear_combination (-(n + u * w * n)) * hn'
        rw [← i5] at i4; linarith
      refine h.bd V' J' Δ' (by rw [eS]; exact (neg_neg_of_pos S0).ne) (by rw [bw]; exact wa.ne') (max (1 / n) (Δ / S)) 0 (max (1 / w) ((V + n * u - (n - u) * (J * p)) / S)) n (in0.le.trans (le_max_left _ _)) (iw0.le.trans (le_max_left _ _)) le_rfl
        (by linarith) (le_max_left _ _) le_rfl (by linarith [le_max_left (1 / w) ((V + n * u - (n - u) * (J * p)) / S)]) (by linarith) (by linarith [le_max_left (1 / w) ((V + n * u - (n - u) * (J * p)) / S)]) (by rw [e1]; linarith) (by rw [e1]; exact le_max_right _ _) ?_ (by rw [e2]; exact le_max_right _ _)
        (by rw [bw]; linarith) (by rw [bw]; exact h2.trans (le_max_left _ _)) (by rw [bw]; linarith) (by rw [bw]; exact h1.trans (le_max_left _ _)) (by rw [zero_mul]; exact R1') (by rw [mul_comm]; exact max_lt' (by linarith) (by linarith)) (by rw [zero_mul]; positivity) (by rw [mul_comm]; exact max_lt' (by linarith) (by linarith))
      rw [e2, le_div_iff₀ S0, hS]
      have : 0 < n * (J * p) := by positivity
      have i1 := mul_pos n0 (sub_pos.2 un); have : 0 < n * u := by positivity
      have : 0 < u * (J * p) := by positivity
      linarith
  · rcases le_or_gt 1 (l * u) with c | c
    · -- `B, D`
      obtain ⟨S, hS⟩ : ∃ S, S = J * l + (u - n) := ⟨_, rfl⟩
      have wnr : n - u ≤ w - u := by linarith
      have k0 : Δ + w * (n - u) < w * (J * l) := by
        refine lt_of_mul_lt_mul_left (?_ : u * _ < u * _) u0.le
        have i1 := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ w * J)
        have i2 : 0 < (w - u) * (1 + n * w) := mul_pos (by linarith) (by rw [← hJ]; exact J0)
        rw [hΔ]; rw [hJ] at i1 ⊢; linarith
      have S0 : 0 < S := by
        refine pos_of_mul_pos_right (?_ : 0 < w * S) w0.le; rw [hS]; linarith
      have k1 : Δ / S < w := by rw [div_lt_iff₀ S0, hS]; linarith
      obtain ⟨M, hM⟩ : ∃ M, M = (n - u) * (J * l) + V + n * u := ⟨_, rfl⟩
      have M0 : 0 < M := by rw [hM]; have : 0 < n - u := by linarith
                            positivity
      have k2 : M / S < V * w := by
        rw [div_lt_iff₀ S0, hM, hS]
        have VW : 0 < V * w - (n - u) := by have := mul_lt_mul_of_pos_right V1 w0; linarith
        have i1 : 0 < J * (V * w - (n - u)) - u * (V + n * u + V * w * (n - u)) := by
          have e3 : J * (V * w - (n - u)) - u * (V + n * u + V * w * (n - u)) = (V * (w - u) - (n - u)) * J + u ^ 2 * (V * w - n) := by rw [hJ]; ring
          have j1 : 0 ≤ V * (w - u) - (n - u) := by have := mul_le_mul_of_nonneg_right V1.le (by linarith : 0 ≤ w - u); linarith
          have j2 : 0 < V * w - n := by have := mul_lt_mul_of_pos_right V1 w0; linarith
          rw [e3]; have := mul_nonneg j1 J0.le; have := mul_pos (by positivity : 0 < u ^ 2) j2; linarith
        have i2 := mul_le_mul_of_nonneg_left c (mul_pos J0 VW).le
        refine lt_of_mul_lt_mul_left (?_ : u * _ < u * _) u0.le
        linarith
      have e2 : ((u - n) * (J * l) - V - n * u) / S = -(M / S) := by rw [hM, ← neg_div]; congr 1; ring
      have DS : 0 < Δ / S := by positivity
      have MS : 0 < M / S := by positivity
      refine h.bd V' J' Δ' (by rw [← hS]; exact S0.ne') (by rw [bw]; exact wa.ne') (1 / n) (Δ / S) (1 / w) (max n (M / S)) in0.le iw0.le DS.le
        (by linarith) le_rfl (by linarith [le_max_left n (M / S)]) (by linarith) (by linarith [le_max_left n (M / S)]) (by linarith) (by rw [← hS]) (by rw [← hS]; linarith) (by rw [← hS, e2]; linarith [le_max_right n (M / S)]) (by rw [← hS, e2]; linarith)
        (by rw [bw]; linarith) (by rw [bw]; exact h2) (by rw [bw]; linarith [le_max_left n (M / S)]) (by rw [bw]; exact h1) ?_ (max_lt' (by linarith) ?_) ?_ (max_lt' (by linarith) ?_)
      · rw [mul_one_div, div_lt_iff₀ n0, bw]; exact k1
      · rw [mul_one_div, div_lt_iff₀ w0]; exact k2
      · have : Δ / S * (1 / w) < 1 := by rw [mul_one_div, div_lt_one w0]; exact k1
        linarith
      · rw [mul_one_div, div_lt_iff₀ n0, mul_right_comm, bw, mul_comm]; exact k2
    · rcases lt_or_ge (R * d) (Δ * l) with c' | c'
      · -- `C, E`
        have t2 : L * (u + T) / l = -(L * e / l) := by rw [he, hd]; ring
        have t3 : L * (n + T) / l = -(L * (d - n) / l) := by rw [hd]; ring
        have t1 : T / l = -(d / l) := by rw [dT]; ring
        have dl : 0 < d / l := by positivity
        have b0 : 1 < Z / Δ := by rw [lt_div_iff₀ Δ0]; have : 0 < R * d * e := by positivity
                                  linarith
        have Le : 0 < L * e / l := by positivity
        have b3 : -(d / l) ≤ (Z + -(L * e / l)) / Δ := by
          rw [le_div_iff₀ Δ0]
          have : d / l * Δ = (L * e + u * Z) / l := by rw [← dΔ]; ring
          have : 0 < u * Z / l := by positivity
          have : (L * e + u * Z) / l = L * e / l + u * Z / l := by ring
          linarith
        have b4 : (Z + -(L * e / l)) / Δ ≤ Z / Δ := div_le_div_of_nonneg_right (by linarith) Δ0.le
        have UL : U = L + R * (n * d) := by rw [hU, hL, hq]; ring
        have d3 : (u * n * Z + L * (d - n) / l) / U ≤ d / l := by
          rw [div_le_div_iff₀ U0 l1, (by field_simp : (u * n * Z + L * (d - n) / l) * l = u * n * Z * l + L * (d - n)), UL]
          have := mul_le_mul_of_nonneg_left c.le (by positivity : 0 ≤ n * Z)
          rw [hZ] at this ⊢; linarith
        have Ld : 0 < L * (d - n) / l := div_pos (mul_pos L0 (by linarith)) l1
        have d1 : u * n * Z / U ≤ d / l := le_trans (div_le_div_of_nonneg_right (by linarith) U0.le) d3
        have un0 : 0 < u * n * Z / U := by positivity
        have un1 : 0 < (u * n * Z + L * (d - n) / l) / U := by positivity
        have e3 : (-(u * n * Z) + -(L * (d - n) / l)) / U = -((u * n * Z + L * (d - n) / l) / U) := by rw [← neg_div]; congr 1; ring
        have P0 : 0 < L / l ^ 2 := by positivity
        have k1 : d / l * (Z / Δ) * b ^ 2 < Z := by
          refine qq l1 Δ0 ?_; rw [← hR]; have := mul_lt_mul_of_pos_right c' Z0; linarith
        refine h.ce q' hL (by rw [Zd, hL]) hU Δ'' hH' U0.ne' Δ0.ne' (Z / Δ) (d / l) (Z / Δ) (d / l) (by linarith) (by linarith) dl.le ?_ ?_ ?_ le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k1 (by linarith) (by linarith) (by linarith)
        · rw [t1]
        · rw [t1]; linarith
        · linarith
        · rw [t2]; exact b3
        · rw [t2]; exact b4
        · rw [neg_div]; linarith
        · rw [neg_div]; linarith
        · rw [t3, e3]; linarith
        · rw [t3, e3]; linarith
        · linarith
        · linarith
        · linarith
        · linarith
      · -- `D, A, C`
        obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 + d * (R * d + u) := ⟨_, rfl⟩
        have Y1 : 1 < Y := by rw [hY]; have : 0 < d * (R * d + u) := by positivity
                              linarith
        have YL : Y * L = L * Δ + e * u * Δ + R * d * e := by rw [hY, hL, hΔ, hw, he]; ring
        have DL : Δ = L + R * d * u := by rw [hΔ, hL, hw]; ring
        have ne1 : n * e < 1 := by have := mul_lt_mul_of_pos_right nd e0; linarith
        refine h.inner (q := q) (V := V) (Y := Y) hd he (by rw [← hR]; exact hq) V' (by rw [← hR]; exact hY) u0 n0 nd e0 aneg l1 c ne1 ?_ ?_ ?_
        · have := mul_lt_mul_of_pos_left Y1 (neg_pos.2 aneg); linarith
        · refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le
          have i1 := mul_le_mul_of_nonneg_right c' (by positivity : 0 ≤ Y * u + e)
          have i2 : Y * Δ - e * u * Δ - R * d * (Y * u + e) = L * Δ := by
            have : Y * Δ = Y * L + R * d * u * Y := by rw [DL]; ring
            rw [this, YL]; ring
          have : 0 < L * Δ := by positivity
          linarith
        · refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le
          have i1 := mul_le_mul_of_nonneg_right c' (by positivity : 0 ≤ V * Y * u + e * q)
          have i2 : V * Y * Δ - e * u * Δ - R * d * (V * Y * u + e * q) = V * (L * Δ) + (V - 1) * (e * u * Δ) - R * d * e * (q - V) := by
            have : V * Y * Δ = V * (Y * L) + R * d * u * (V * Y) := by rw [DL]; ring
            rw [this, YL]; ring
          have e4 : q - V = R * n * (d - n) := by rw [hV, hq]; ring
          have e5 : R * (d - n) ≤ e := by
            have : (1 + R) * (d - n) = e := by rw [he]; linarith
            linarith
          have i3 : R * d * e * (q - V) ≤ 1 / 4 * (R * n * e) := by
            have j1 : R * d * e * (q - V) = (d * e) * (R * n * (R * (d - n))) := by rw [e4]; ring
            rw [j1]; exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left e5 (by positivity)) (mul_nonneg (by positivity) (mul_nonneg R0.le (by linarith))) (by norm_num)
          have i4 : R * n * e ≤ V := by
            rcases le_or_gt e n with c1 | c1
            · have := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ R * n); rw [hV]; linarith
            · have j1 : R * e ≤ (1 + R) * n := by rw [hn', hw]; have := mul_lt_mul_of_pos_left (by linarith : e < d) R0; linarith
              have j2 := mul_le_mul_of_nonneg_left j1 n0.le
              have j3 : n * n ≤ n * e := mul_le_mul_of_nonneg_left c1.le n0.le
              rw [hV]; linarith
          have i5 : V ≤ V * (L * Δ) := by have := mul_le_mul_of_nonneg_left (mul_le_mul L1.le Δ1.le zero_le_one L0.le) V0.le; linarith
          have i6 : 0 ≤ (V - 1) * (e * u * Δ) := mul_nonneg (by linarith) (by positivity)
          linarith

end CycleOfBlockers
