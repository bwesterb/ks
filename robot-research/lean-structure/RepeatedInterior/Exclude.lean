import RepeatedInterior.Middle

/-! # Type 13 (064zzd3): negative last overlap, and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace RepeatedInterior

variable {b u a T n s : ℝ}

/-- **The bound (3) of 064zzd3**: `s d < q Z / X`. -/
theorem bound {R d e q Z J w : ℝ} (R0 : 0 < R) (u0 : 0 < u) (n0 : 0 < n) (d0 : 0 < d) (s0 : 0 < s) (q0 : 0 < q) (he : e = d - u) (e0 : 0 < e) (de : 4 * (d * e) ≤ 1) (hn : (1 + R) * n = u + R * d) (hZ : Z = 1 + u ^ 2 + R * d ^ 2)
    (Jq : J ≤ q * (1 + u * w)) (w0 : 0 < w) (k1 : (1 + u * w) * s ≤ R * J * d) (k2 : s * (u + R * n) < q) : s * d * (Z + u * e) < q * Z := by
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have X0 : 0 < Z + u * e := by positivity
  have uw : 0 < 1 + u * w := by positivity
  rcases le_or_gt (R * d) (3 * e) with c | c
  · have i1 : s ≤ R * q * d := by
      refine le_of_mul_le_mul_left (?_ : (1 + u * w) * _ ≤ (1 + u * w) * _) uw
      have := mul_le_mul_of_nonneg_left Jq (by positivity : 0 ≤ R * d); linarith
    have i2 := mul_le_mul_of_nonneg_right i1 (by positivity : 0 ≤ d * (Z + u * e))
    have i3 : 4 * (R * d * d) ≤ 3 := by have := mul_le_mul_of_nonneg_right c d0.le; linarith
    have i4 : 4 * (u * e) < 1 := by have := mul_pos e0 e0; have e1 : d = u + e := by linarith
                                    rw [e1] at de; linarith
    have i5 : 4 * (R * d * d * (Z + u * e)) ≤ 3 * (Z + u * e) := by have := mul_le_mul_of_nonneg_right i3 X0.le; linarith
    have Z1 : 1 < Z := by rw [hZ]; have : 0 < u ^ 2 := by positivity
                          have : 0 < R * d ^ 2 := by positivity
                          linarith
    have := mul_lt_mul_of_pos_left (by linarith : R * d * d * (Z + u * e) < Z) q0; linarith
  · have nd : 3 * d ≤ 4 * n := by
      refine le_of_mul_le_mul_left (?_ : (1 + R) * _ ≤ (1 + R) * _) (by linarith)
      rw [he] at c; linarith
    have i1 : 9 * e ≤ 4 * (R * n) := by
      have := mul_le_mul_of_nonneg_left nd R0.le; linarith
    have i2 : 4 * (d * u) ≤ 5 * Z := by
      have j := mul_le_mul_of_nonneg_right c.le d0.le
      rw [he] at j; rw [hZ]
      have := sq_nonneg (u - 19 / 10 * d); have := mul_pos d0 (by linarith : 0 < d - u)
      have h1 : 0 < (d - u) * (d - u) := by have : 0 < d - u := by linarith
                                            positivity
      have : 0 < u * u := by positivity
      linarith
    have i3 : d * (Z + u * e) ≤ Z * (u + R * n) := by
      have j1 := mul_le_mul_of_nonneg_left i2 e0.le
      have j2 := mul_le_mul_of_nonneg_left i1 Z0.le
      have e1 : d = u + e := by linarith
      have e2 : Z * d = Z * u + Z * e := by rw [e1]; ring
      linarith
    have j1 := mul_le_mul_of_nonneg_left i3 s0.le
    have j2 := mul_lt_mul_of_pos_right k2 Z0; linarith

set_option maxHeartbeats 3200000 in
/-- **The case `g < 0`** (064zzd3). -/
theorem Re.low (h : Re b u a T n s) (u0 : 0 < u) (g0 : u + T < 0) : False := by
  obtain ⟨hb, an, ht, hn, ⟨-, -, -, sn⟩, -⟩ := id h
  obtain ⟨R, hR⟩ : ∃ R, R = b ^ 2 := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - R * (n * T) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + R * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + u ^ 2 + R * T ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = u ^ 2 + q := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = u * n + q := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = u ^ 2 * V + q ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = n + T := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 + a ^ 2 - R * (n * a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = u * n * (1 + a ^ 2) + q + u * a := ⟨_, rfl⟩
  rw [← hR] at hn
  obtain ⟨⟨f1, f2, f3, f4⟩, ⟨f5, f6, f7⟩, J0, V0, V1, Z0, m0, f8⟩ := facts R0 u0 hn hq hV hZ hU hJ hm hp
  have four := BothInteriors.four ht
  obtain ⟨d, hd⟩ : ∃ d, d = -T := ⟨_, rfl⟩
  have Td : T = -d := by rw [hd]; ring
  obtain ⟨e, he⟩ : ∃ e, e = d - u := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; linarith
  have d0 : 0 < d := by linarith
  have ge : u + T = -e := by rw [he, Td]; ring
  have R1 : 0 < 1 + R := by linarith
  obtain ⟨p', hp'⟩ : ∃ p', p' = -p := ⟨_, rfl⟩
  have pp : p = -p' := by rw [hp']; ring
  have p0 : 0 < p' := by
    refine pos_of_mul_pos_right (?_ : 0 < (1 + R) * p') R1.le
    rw [ge, pp] at f2; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = R * p' := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have nr : n = u + r := by rw [pp] at f1; rw [hr]; linarith
  have er : e = r + p' := by rw [ge, pp] at f2; rw [hr]; linarith
  have n0 : 0 < n := by linarith
  have rn : r < n := by linarith
  have nd : n < d := by rw [pp, Td] at hp; linarith
  have q1 : 1 < q := by rw [hq, Td]; have : 0 < R * (n * d) := by positivity
                        linarith
  have q0 : 0 < q := by linarith
  have Vq : V < q := by have : 0 < R * (n * p') := by positivity
                        rw [pp] at f3; linarith
  have U0 : 0 < U := by rw [hU]; positivity
  have un : 0 < u * n := by positivity
  have de : 4 * (d * e) ≤ 1 := by rw [ge, Td] at four; linarith
  have ue : 4 * (u * e) < 1 := by have := mul_pos e0 e0; have e1 : d = u + e := by linarith
                                  rw [e1] at de; linarith
  have ur : u * r ≤ u * e := mul_le_mul_of_nonneg_left (by linarith) u0.le
  have a0 : a < 0 := by have : 0 < d * (1 + a ^ 2) := by positivity
                        by_contra c; push Not at c
                        have i1 : 0 ≤ u * a ^ 2 := by positivity
                        have e1 : (u + T) * (1 + a ^ 2) = a + u * a ^ 2 := by linear_combination ht
                        have : 0 < e * (1 + a ^ 2) := by positivity
                        rw [ge] at e1; linarith
  obtain ⟨α, hα⟩ : ∃ α, α = -a := ⟨_, rfl⟩
  have aα : a = -α := by rw [hα]; ring
  have α0 : 0 < α := by linarith
  have A2 : 0 < 1 + α ^ 2 := by positivity
  have htα : d * (1 + α ^ 2) = u + α := by rw [Td, aα] at ht; linarith
  have uα : u * α < 1 := by
    have i1 : 0 < e * (1 + α ^ 2) := by positivity
    refine lt_of_mul_lt_mul_right (?_ : _ * α < _ * α) α0.le
    rw [he] at i1; linarith
  have dα : d * α < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + α ^ 2) < _ * (1 + α ^ 2)) A2.le
    have e1 : d * α * (1 + α ^ 2) = (u + α) * α := by linear_combination α * htα
    rw [e1]; linarith
  have Hp : H = U - u * (p' * (1 + α ^ 2)) := by rw [hH, hU, hp', hp, aα]; rw [aα] at ht; linear_combination (-u) * ht
  have pe : p' < e := by linarith
  have up : 0 < u * (p' * (1 + α ^ 2)) := by positivity
  have H0 : 0 < H := by
    have i1 : u * (p' * (1 + α ^ 2)) ≤ u * (e * (1 + α ^ 2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pe.le A2.le) u0.le
    have i2 : u * (e * (1 + α ^ 2)) = u * α * (1 - u * α) := by rw [he]; linear_combination u * htα
    have := sq_nonneg (u * α - 1 / 2); have : 0 < u ^ 2 := by positivity
    rw [Hp, hU]; linarith
  have UZ : U < Z := by rw [f7, pp, Td]; have : 0 < R * (p' * d) := by positivity
                        linarith
  have δ1 : 1 < δ := by rw [hδ, aα]; have : 0 < R * (n * α) := by positivity
                        have : 0 < α ^ 2 := by positivity
                        linarith
  have δ0 : 0 < δ := by linarith
  have hq' : q = 1 - b ^ 2 * (n * T) := by rw [hq, hR]
  have hV' : V = 1 + b ^ 2 * n ^ 2 := by rw [hV, hR]
  have hZ' : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2 := by rw [hZ, hR]
  have hδ' : δ = 1 + a ^ 2 - b ^ 2 * (n * a) := by rw [hδ, hR]
  rcases lt_or_gt_of_ne sn with s0 | s0
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ = -s := ⟨_, rfl⟩
    have sσ : s = -σ := by rw [hσ]; ring
    have σ0 : 0 < σ := by linarith
    refine h.ce_pos hq' hV' hZ' hU hJ hm hδ' hH U0 J0 δ0 H0.le un.le ?_ ?_ ?_
    · have e1 : m * T / s = m * d / σ := by rw [sσ, Td]; field_simp
      rw [e1]; positivity
    · have e1 : m * (u + T) / (s * J) = m * e / (σ * J) := by rw [sσ, ge]; field_simp
      rw [e1]; positivity
    · have e1 : (n + T) / s = p' / σ := by rw [sσ, ← hp, pp]; field_simp
      rw [e1]; positivity
  have unU : u * n ≤ U := by rw [nr, hU]; linarith
  have HZ : H / δ ≤ Z := by
    rw [div_le_iff₀ δ0]; have := mul_lt_mul_of_pos_left δ1 Z0; linarith
  have f0 : 0 < H / δ := by positivity
  have tm : 0 < m / s ^ 2 := by positivity
  have Ae : m * T / s = -(m * d / s) := by rw [Td]; ring
  have Be : m * (u + T) / (s * J) = -(m * e / (s * J)) := by rw [ge]; ring
  have De : (n + T) / s = -(p' / s) := by rw [← hp, pp]; ring
  have mds : 0 < m * d / s := by positivity
  have mes : 0 < m * e / (s * J) := by positivity
  have ps : 0 < p' / s := by positivity
  have A1 : 0 < u * n * Z / U := by positivity
  have A3 : u * n * Z / U ≤ Z := by rw [div_le_iff₀ U0]; have := mul_le_mul_of_nonneg_right unU Z0.le; linarith
  have A4 : (u * n * Z - m * d / s) / U ≤ Z := le_trans (div_le_div_of_nonneg_right (by linarith) U0.le) A3
  have AB : (u * n * Z - m * d / s) / U ≤ Z - m * e / (s * J) := by
    have e1 : d * J - e * U = u * Z := by rw [he, hJ, hU]; rw [pp, Td] at f7; rw [hU] at f7; rw [pp] at f1; linear_combination u * f7 + (-(u * d)) * f1
    have i1 : m * e / (s * J) ≤ m * d / s / U := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 < m * s * (u * Z) := by positivity
      rw [← e1] at this; linarith
    rw [sub_div]; linarith
  have AD : (u * n * Z - m * d / s) / U + p' / s = n * Z * (u * s - q) / (U * s) := by
    rw [pp, Td] at f6; field_simp; linear_combination (-1 : ℝ) * f6
  have ceN : ∀ N, 0 ≤ N → -N ≤ (u * n * Z - m * d / s) / U → p' / s ≤ N → N * Z * R < Z + m / s ^ 2 → False := fun N N0 i1 i2 i3 => by
    refine h.ce hq' hV' hZ' hU hJ hm hδ' hH U0.ne' J0.ne' δ0.ne' Z 0 Z N Z0.le Z0.le le_rfl (by linarith) A3 (by rw [Ae, ← sub_eq_add_neg]; exact i1) (by rw [Ae, ← sub_eq_add_neg]; exact A4) le_rfl (by rw [Be, ← sub_eq_add_neg]; linarith) (by rw [Be]; linarith) (by rw [De]; linarith) (by rw [De]; linarith) (by linarith) HZ (by linarith) HZ
      (by rw [zero_mul, zero_mul]; exact Z0) (by rw [← hR]; exact i3) (by rw [zero_mul, zero_mul]; linarith) (by rw [← hR]; exact i3)
  rcases le_or_gt q (s * u) with sq | sq
  · refine ceN (p' / s) ps.le ?_ le_rfl ?_
    · have : 0 ≤ n * Z * (u * s - q) / (U * s) := div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
      linarith
    · have e1 : p' / s * Z * R = Z * (r / s) := by rw [hr]; ring
      have rs : r < s := by refine lt_of_mul_lt_mul_right (?_ : _ * u < _ * u) u0.le; linarith
      have := mul_lt_mul_of_pos_left ((div_lt_one s0).2 rs) Z0
      rw [e1]; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = (1 + R) * n := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have nw : n < w := by rw [hw]; have : 0 < R * n := by positivity
                        linarith
  have k1 : (1 + u * w) * s ≤ R * J * d := by
    by_contra c; push Not at c
    have e2 : J * (U + R * (u * n) * Z) = (1 + u * w) * m := by
      refine mul_right_cancel₀ R1.ne' ?_
      have e3 : (1 + R) * U = 1 + R * Z + u * w := by rw [f7]; linear_combination hZ - R * T * f2 - u * hn - u * hw
      linear_combination J * e3 - J * R * u * Z * hw - (1 + u * w) * f8
    have big : (m * d / s - u * n * Z) / U * Z * R < Z + m / s ^ 2 := by
      have e3 : (m * d / s - u * n * Z) / U * Z * R = (m * d * s - u * n * Z * s ^ 2) * (Z * R) / (U * s ^ 2) := by field_simp
      have e4 : Z + m / s ^ 2 = (Z * s ^ 2 + m) * U / (U * s ^ 2) := by field_simp
      rw [e3, e4]; refine div_lt_div_of_pos_right ?_ (by positivity)
      refine lt_of_mul_lt_mul_left (?_ : J * _ < J * _) J0.le
      have i1 := mul_lt_mul_of_pos_right c (by positivity : 0 < m * Z * s)
      have i2 : 0 < J * (m * U) := by positivity
      have i3 : J * (U + R * (u * n) * Z) * (Z * s ^ 2) = (1 + u * w) * m * (Z * s ^ 2) := by rw [e2]
      linarith
    have neg' : -((u * n * Z - m * d / s) / U) = (m * d / s - u * n * Z) / U := by rw [← neg_div]; congr 1; ring
    refine ceN ((m * d / s - u * n * Z) / U) ?_ (by rw [← neg', neg_neg]) ?_ big
    all_goals
      have : n * Z * (u * s - q) / (U * s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)
      rw [← neg']; linarith
  have Vwr : 0 < V * w - r := by have := mul_le_mul_of_nonneg_right V1 w0.le; linarith
  have k2 : s * (V * w - r) ≤ V * (1 + w * r) := by
    by_contra c; push Not at c
    have sr : 1 < w * (s - r) := by
      by_contra c'; push Not at c'
      have i1 := mul_le_mul_of_nonneg_right (by linarith : w * s ≤ 1 + w * r) Vwr.le
      have i2 := mul_lt_mul_of_pos_left c w0
      have : 0 < r * (1 + w * r) := by positivity
      linarith
    have sr0 : 0 < s - r := pos_of_mul_pos_right (by linarith : 0 < w * (s - r)) w0.le
    have αn : 0 < 1 - α * n := by have := mul_lt_mul_of_pos_left nd α0; linarith
    obtain ⟨h', hh⟩ : ∃ h', h' = (1 - α * n) / (w + α) := ⟨_, rfl⟩
    have h0 : 0 < h' := by rw [hh]; positivity
    have wh : w * h' < 1 := by rw [hh, mul_div_assoc', div_lt_one (by positivity)]; have : 0 < w * (α * n) := by positivity
                               linarith
    have nh : n * h' < 1 := by have := mul_lt_mul_of_pos_right nw h0; linarith
    have hh' : (1 + a * n) / ((1 + b ^ 2) * n - a) = h' := by rw [hh, ← hR, ← hw, aα]; congr 1 <;> ring
    have se : s + (u - n) = s - r := by rw [nr]; ring
    have ue' : u - n = -r := by rw [nr]; ring
    have De' : ((u - n) * s - V) / (s + (u - n)) = -((r * s + V) / (s - r)) := by rw [se, ue', ← neg_div]; congr 1; ring
    obtain ⟨i, hi⟩ : ∃ i, i = 1 / (s - r) := ⟨_, rfl⟩
    have i0 : 0 < i := by rw [hi]; positivity
    have iw : i < w := by rw [hi, div_lt_iff₀ sr0]; exact sr
    have in1 : 0 < 1 / n := by positivity
    have hp1 : 0 < (1 + R) * h' := by positivity
    have VR : 1 + R ≤ (1 + R) * V := by have := mul_le_mul_of_nonneg_left V1 R1.le; linarith
    have hn1 : (1 + R) * h' ≤ 1 / n := by rw [le_div_iff₀ n0]; rw [hw] at wh; linarith
    obtain ⟨M, hM⟩ : ∃ M, M = max n ((r * s + V) / (s - r)) := ⟨_, rfl⟩
    have M1 : n ≤ M := by rw [hM]; exact le_max_left _ _
    have M2 : (r * s + V) / (s - r) ≤ M := by rw [hM]; exact le_max_right _ _
    have Mw : M < V * w := by
      rw [hM]; refine max_lt (by have := mul_le_mul_of_nonneg_right V1 w0.le; linarith) ?_
      rw [div_lt_iff₀ sr0]; linarith
    have D0 : 0 < (r * s + V) / (s - r) := by positivity
    refine h.bd hV' (by rw [se]; exact sr0.ne') (by rw [← hR, ← hw, aα]; intro h1; linarith) (1 / n) i h' M in1.le h0.le i0.le (by linarith) le_rfl (by linarith) (by linarith) (by rw [ue']; linarith) (by rw [ue']; linarith) (by rw [se, ← hi]) (by rw [se, ← hi]; linarith) (by rw [De']; linarith) (by rw [De']; linarith) (by rw [hh', ← hR]; linarith) (by rw [hh', ← hR]; exact hn1) (by rw [hh']; linarith) (by rw [hh']) ?_ ?_ ?_ ?_
    · rw [← hR, mul_one_div, div_lt_iff₀ n0, ← hw]; exact iw
    · have := mul_lt_mul_of_pos_right Mw h0; have := mul_lt_mul_of_pos_left wh V0; linarith
    · rw [← hR]; have := mul_lt_mul_of_pos_right iw h0; linarith
    · rw [← hR, mul_one_div, div_lt_iff₀ n0]; rw [hw] at Mw; linarith
  -- section 2
  have hZd : Z = 1 + u ^ 2 + R * d ^ 2 := by rw [hZ, Td]; ring
  have hnd : (1 + R) * n = u + R * d := by rw [hn, Td]; ring
  have qd : q = 1 + R * (n * d) := by rw [hq, Td]; ring
  have wr : 1 + w * r < q := by
    have e1 : w * r = R * n * e := by rw [hw, hr, er, hr]; ring
    rw [e1, qd]; have := mul_lt_mul_of_pos_left (by linarith : e < d) (by positivity : 0 < R * n); linarith
  have k3 : s * (u + R * n) < q := by
    refine lt_of_mul_lt_mul_left (?_ : V * _ < V * _) V0.le
    have e1 : u + R * n = w - r := by rw [hw, nr]; ring
    rw [e1]
    have i1 := mul_le_mul_of_nonneg_right V1 (by positivity : 0 ≤ s * r)
    have i2 := mul_lt_mul_of_pos_left wr V0; linarith
  have Jq : J ≤ q * (1 + u * w) := by
    have i1 : 1 * (u * w) ≤ q * (u * w) := mul_le_mul_of_nonneg_right q1.le (by positivity)
    have i2 := mul_lt_mul_of_pos_left nw u0; rw [hJ]; linarith
  have b3 := bound R0 u0 n0 d0 s0 q0 he e0 de hnd hZd Jq w0 k1 k3
  obtain ⟨X, hX⟩ : ∃ X, X = Z + u * e := ⟨_, rfl⟩
  rw [← hX] at b3
  have Xd : X = 1 + d * w := by rw [hX, hZd, hw, hnd, he]; ring
  have qX : q < X := by rw [Xd, qd, hw]; have : 0 < d * n := by positivity
                        linarith
  have X0 : 0 < X := by linarith
  have qs : 0 < q - s * u := by linarith
  have iα : 0 < 1 / α := by positivity
  have dα' : d < 1 / α := by rw [lt_div_iff₀ α0]; exact dα
  refine h.dac hq' hV' hZ' hJ hX (by rw [ge]; ring) u0 a0 n0 (by linarith) (by linarith) e0 s0 sq Vq (N₀ := max (1 / α) ((s * q + u * V) / (q - s * u))) ((by linarith : n ≤ 1 / α).trans (le_max_left _ _)) ((by linarith : u ≤ 1 / α).trans (le_max_left _ _)) (le_trans (le_of_eq ?_) (le_max_left _ _)) (le_max_right _ _) (max_lt' ?_ ?_)
  · rw [aα, one_div_neg_eq_neg_one_div, neg_neg]
  · rw [one_div_mul_eq_div, div_lt_iff₀ α0]
    have i1 : e < α := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (1 + α ^ 2) < _ * (1 + α ^ 2)) A2.le
      have e1 : e * (1 + α ^ 2) = α - u * α ^ 2 := by rw [he]; linear_combination htα
      have : 0 < u * α ^ 2 := by positivity
      have : 0 < α * α ^ 2 := by positivity
      rw [e1]; linarith
    have := mul_lt_mul_of_pos_right (by linarith : 1 < X) α0; linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ qs]
    have i1 := mul_lt_mul_of_pos_right Vq (by positivity : 0 < u * e)
    have i2 := mul_lt_mul_of_pos_left qX (by positivity : 0 < s * e)
    have e1 : s * d * X = s * u * X + s * e * X := by rw [he]; ring
    have e2 : X * q = q * Z + q * (u * e) := by rw [hX]; ring
    linarith

/-- **Type 13**: no five with the projected right angles `ABD`, `BCD`, `CDE` (064zzd). -/
theorem type_thirteen {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 3)) (rB : R x (z 1) (z 2) (z 3)) (rC : R x (z 2) (z 3) (z 4)) : False := by
  obtain ⟨y, b, p, q, d, e, f, a, same, k', hb, hd, a0, eq, y0, y1, y2, y3, y4, fA, fB, fC⟩ := front k rA
  have rB' := (same _ _ _).2 rB
  have rC' := (same _ _ _).2 rC
  unfold R at rB' rC'
  rw [y1, y2, y3, ip3, ip3, ip3, ip3] at rB'
  rw [y2, y3, y4, ip3, ip3, ip3, ip3] at rC'
  have q0 : q ≠ 0 := by
    rintro rfl
    have pb : p = b := by refine mul_left_cancel₀ hb.ne' ?_; linarith
    exact k'.sys.rays.not_parallel (z 1) (z 2) (k'.inj _ _ (by decide)) 1 (by rw [y1, y2, pb, one_smul])
  by_cases p0 : p = 0
  · refine ChainOfThree.type_six k ?_ rB rC
    rw [← same]; unfold R; rw [y0, y1, y2, ip3, ip3, ip3, ip3, p0]; ring
  obtain ⟨u, hu⟩ : ∃ u, u = p / q := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 1 / (b * q) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = d / b := ⟨_, rfl⟩
  have eT : b * T * q = 1 := by rw [hT]; field_simp
  have eu : u * q = p := by rw [hu]; field_simp
  have en : b * n = d := by rw [hn]; field_simp
  have u0 : u ≠ 0 := by rw [hu]; exact div_ne_zero p0 q0
  have T0 : T ≠ 0 := by rw [hT]; exact one_div_ne_zero (mul_ne_zero hb.ne' q0)
  have n0 : n ≠ 0 := by rw [hn]; exact div_ne_zero hd.ne' hb.ne'
  have ht : T * (1 + a ^ 2) = a - u := by rw [hT, hu]; field_simp; linarith
  have hn' : (1 + b ^ 2) * n = u - b ^ 2 * T := by rw [hT, hu, hn]; field_simp; linarith
  have g0 : u + T ≠ 0 := by
    have := k'.non 1 2 (by decide); rw [y1, y2, ip3] at this
    intro h0; apply this
    have : 1 * 1 + b * p + 0 * q = b * q * (u + T) := by rw [← eu]; linear_combination (-1 : ℝ) * eT
    rw [this, h0, mul_zero]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 - b ^ 2 * (n * T) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + u ^ 2 + b ^ 2 * T ^ 2 := ⟨_, rfl⟩
  have U0 : 0 < u ^ 2 + Q := by
    have four := BothInteriors.four ht
    have e1 : (1 + b ^ 2) * (u ^ 2 + Q) = 1 + u ^ 2 + b ^ 2 * T ^ 2 + b ^ 2 * (1 + u ^ 2 - T * (u + T)) + b ^ 2 * (b ^ 2 * T ^ 2) := by rw [hQ]; linear_combination (-(b ^ 2 * T)) * hn'
    refine pos_of_mul_pos_right (?_ : 0 < (1 + b ^ 2) * (u ^ 2 + Q)) (by positivity)
    have : 0 < 1 + u ^ 2 - T * (u + T) := by have := sq_nonneg u; linarith
    rw [e1]; positivity
  have CDE : (u ^ 2 + Q) - b * (n + T) * u * e + b * (Z * n - (n + T)) * f = 0 := by
    have e1 : q ^ 2 * ((u ^ 2 + Q) - b * (n + T) * u * e + b * (Z * n - (n + T)) * f) = 0 := by
      have c1 : q * q * (Z * (1 + b * n * f)) = (1 * 1 + p * p + q * q) * (1 * 1 + 0 * e + d * f) := by rw [hZ, ← en, ← eu]; linear_combination (1 + b * n * f) * (b * T * q + 1) * eT
      have c2 : q * q * (b * (T + n) * (b * T + u * e + f)) = (1 * 1 + p * 0 + q * d) * (1 * 1 + p * e + q * f) := by rw [← en, ← eu]; linear_combination (b * T * q + 1 + b * n * q + u * q * e + q * f) * eT
      have c3 : q ^ 2 * ((u ^ 2 + Q) - b * (n + T) * u * e + b * (Z * n - (n + T)) * f) = q * q * (Z * (1 + b * n * f)) - q * q * (b * (T + n) * (b * T + u * e + f)) := by rw [hQ, hZ]; ring
      rw [c3, c1, c2]; linarith
    exact (mul_eq_zero.1 e1).resolve_left (pow_ne_zero 2 q0)
  have key : b * (f * T * (u ^ 2 + Q) - (u * f - e) * u * (n + T)) = u ^ 2 + Q := by
    rw [hQ, hZ] at *; linear_combination (-1 : ℝ) * CDE
  have uf : u * f - e ≠ 0 := by
    intro h0
    have e1 : b * f * T = 1 := by
      refine mul_right_cancel₀ U0.ne' ?_; rw [h0] at key; linarith
    refine k'.sys.rays.not_parallel (z 2) (z 4) (k'.inj _ _ (by decide)) (f / q) ?_
    rw [y2, y4, smv]; refine v3 ?_ ?_ ?_
    · rw [mul_one, eq_div_iff q0]; refine mul_left_cancel₀ (mul_ne_zero hb.ne' T0) ?_; linarith
    · rw [← eu]; field_simp; linarith
    · field_simp
  obtain ⟨l, hl⟩ : ∃ l, l = (u * f - e) / (u ^ 2 + Q) := ⟨_, rfl⟩
  have l0 : l ≠ 0 := by rw [hl]; exact div_ne_zero uf U0.ne'
  have lU : l * (u ^ 2 + Q) = u * f - e := by rw [hl]; field_simp
  obtain ⟨s, hs⟩ : ∃ s, s = f / l - u := ⟨_, rfl⟩
  have sl : l * s = f - l * u := by rw [hs]; field_simp
  have E1 : l * (b * (s * T - u * n)) = 1 := by
    refine mul_right_cancel₀ U0.ne' ?_
    have e1 : l * (b * (s * T - u * n)) * (u ^ 2 + Q) = b * (T * (l * s) * (u ^ 2 + Q) - u * n * (l * (u ^ 2 + Q))) := by ring
    rw [e1, sl, lU]; linear_combination key - b * T * u * lU
  have E2 : l * (s * u - Q) = e := by linear_combination u * sl - lU
  have E3 : l * (s + u) = f := by linear_combination sl
  have s0 : s ≠ 0 := by
    rintro rfl
    have := k'.non 2 4 (by decide); rw [y2, y4, ip3] at this; apply this
    have z0 : b * T * 1 + u * e + f = 0 := by linear_combination (-(b * T)) * E1 - u * E2 - E3 - l * u * hQ
    linear_combination q * z0 - eT - e * eu
  obtain ⟨w, k2, w5, w3⟩ := FirstTypes.rescale k' (fun i => if i = 2 then 1 / q else if i = 4 then 1 / l else 1) (fun i => by split_ifs; exacts [one_div_ne_zero q0, one_div_ne_zero l0, one_ne_zero])
  have h : Re b u a T n s := by
    refine ⟨hb, a0, ht, hn', ⟨u0, T0, n0, s0⟩, V, w, F, t₀, z, ax, k2, ?_, ?_, ?_, ?_, ?_, by rw [w3]; exact fA, by rw [w3]; exact fB, by rw [w3]; exact fC⟩
    · rw [w5]; simp [y0]
    · rw [w5]; simp [y1]
    · rw [w5]; simp only [ite_true, y2, smv]; exact v3 (by rw [mul_one, div_eq_iff q0]; linarith) (by rw [← eu]; field_simp) (by field_simp)
    · rw [w5, y3]; simp only [show ¬(3 : Fin 5) = 2 by decide, show ¬(3 : Fin 5) = 4 by decide, ite_false, one_smul, en]
    · rw [w5, y4]; simp only [show ¬(4 : Fin 5) = 2 by decide, ite_false, ite_true, smv]; rw [← hQ]; exact v3 (by rw [mul_one, div_eq_iff l0]; linarith) (by rw [← E2]; field_simp) (by rw [← E3]; field_simp)
  have fin : ∀ {u a T n s : ℝ}, Re b u a T n s → 0 < u → u + T ≠ 0 → False := fun {u a T n s} h u0 g0 => by
    obtain ⟨-, -, -, -, ⟨-, T0, n0, -⟩, -⟩ := id h
    rcases lt_or_gt_of_ne g0 with g | g
    · exact h.low u0 g
    rcases lt_or_gt_of_ne T0 with T1 | T1
    · exact h.middle u0 T1 g
    rcases lt_or_gt_of_ne n0 with n1 | n1
    · exact h.neg u0 n1
    · exact h.pos u0 T1 n1
  rcases lt_or_gt_of_ne u0 with u1 | u1
  · exact fin h.mirror (neg_pos.2 u1) (fun h0 => g0 (by linarith))
  · exact fin h u1 g0

end RepeatedInterior
