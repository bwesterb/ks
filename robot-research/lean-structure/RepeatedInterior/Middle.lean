import RepeatedInterior.Cases

/-! # Type 13 (064zzd section 3): `T < 0 < g` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace RepeatedInterior

variable {b u a T n s : ℝ}

set_option maxHeartbeats 3200000 in
/-- **The case `T < 0 < u + T`** (064zzd, section 3). -/
theorem Re.middle (h : Re b u a T n s) (u0 : 0 < u) (T0 : T < 0) (g0 : 0 < u + T) : False := by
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
  obtain ⟨d, hd⟩ : ∃ d, d = -T := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; linarith
  have Td : T = -d := by rw [hd]; ring
  have R1 : 0 < 1 + R := by linarith
  have p0 : 0 < p := by refine pos_of_mul_pos_right (?_ : 0 < (1 + R) * p) R1.le; linarith
  have Rp : 0 < R * p := by positivity
  have nu : n < u := by linarith
  have dn : d < n := by rw [hp, Td] at p0; linarith
  have n0 : 0 < n := by linarith
  have pn : p < n := by rw [hp]; linarith
  have q1 : 1 < q := by rw [hq, Td]; have : 0 < R * (n * d) := by positivity
                        linarith
  have q0 : 0 < q := by linarith
  have qV : q < V := by have : 0 < R * (n * p) := (by positivity); linarith
  have U0 : 0 < U := by rw [hU]; positivity
  have un : 0 < u * n := by positivity
  have Hp : H = U + u * (p * (1 + a ^ 2)) := by rw [hH, hU, hp]; linear_combination (-u) * ht
  have H0 : 0 < H := by rw [Hp]; positivity
  have au : a < u := by have : 0 < d * (1 + a ^ 2) := by positivity
                        rw [Td] at ht; linarith
  have mVZ : m < V * Z := by have : 0 < R * p ^ 2 := (by positivity); linarith
  have ρ0 : 0 < u - n := by linarith
  have hq' : q = 1 - b ^ 2 * (n * T) := by rw [hq, hR]
  have hV' : V = 1 + b ^ 2 * n ^ 2 := by rw [hV, hR]
  have hZ' : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2 := by rw [hZ, hR]
  have hδ' : δ = 1 + a ^ 2 - b ^ 2 * (n * a) := by rw [hδ, hR]
  have FQ : q * H - u * (p * δ) = m := by rw [hH, hδ, hm, hp, hV, hq]; linear_combination (-(u * (1 + R * n ^ 2))) * ht
  have Zu : u ^ 2 < Z := by rw [hZ]; have : 0 ≤ R * T ^ 2 := by positivity
                            linarith
  rcases lt_or_ge (s * (u - n)) V with sV | sV
  · rcases lt_or_ge (-s * q) (u * V) with sQ | sQ
    · -- the middle interval: C, D
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = q / u := ⟨_, rfl⟩
      have Q0 : 0 < Q := by rw [hQ]; positivity
      have Qu : Q * u = q := by rw [hQ]; field_simp
      have A1 : p * U / (Z * (u * n)) ≤ Q := by
        rw [hQ, div_le_div_iff₀ (by positivity) u0, f6]; have : m * T < 0 := mul_neg_of_pos_of_neg m0 T0
        have := mul_nonneg u0.le (neg_nonneg.2 this.le); linarith
      have B1 : p / Z ≤ Q := by
        rw [hQ, div_le_div_iff₀ Z0 u0]
        have i1 : p * u ≤ u * u := mul_le_mul_of_nonneg_right (by linarith) u0.le
        have := mul_le_mul_of_nonneg_right q1.le Z0.le; linarith
      have F1 : p * δ / H ≤ Q := by rw [hQ, div_le_div_iff₀ H0 u0]; linarith
      have F2 : -(p * δ / H) ≤ u - n := by
        rw [← neg_div, div_le_iff₀ H0]
        refine le_of_mul_le_mul_left (?_ : u * _ ≤ u * _) u0
        have e1 : (q + u * (u - n)) * U - m = u * (u - n) * (u * (u - n) + q) := by rw [hU, hm]; linear_combination (-u ^ 2) * f3 + u ^ 2 * n * f1
        have e2 : 0 < u * (u - n) * (u * (u - n) + q) := by positivity
        have e3 := mul_le_mul_of_nonneg_left (by rw [Hp]; have : 0 < u * (p * (1 + a ^ 2)) := by positivity
                                                 linarith : U ≤ H) (by positivity : 0 ≤ q + u * (u - n))
        linarith
      have A0 : 0 < p * U / (Z * (u * n)) := by positivity
      have B0 : 0 < p / Z := by positivity
      obtain ⟨L, hL⟩ : ∃ L, L = max (p * U / (Z * (u * n))) (max (p / Z) (p * δ / H)) := ⟨_, rfl⟩
      have L1 : p * U / (Z * (u * n)) ≤ L := by rw [hL]; exact le_max_left _ _
      have L2 : p / Z ≤ L := by rw [hL]; exact (le_max_left _ _).trans (le_max_right _ _)
      have L3 : p * δ / H ≤ L := by rw [hL]; exact (le_max_right _ _).trans (le_max_right _ _)
      have LQ : L ≤ Q := by rw [hL]; exact max_le A1 (max_le B1 F1)
      obtain ⟨M, hM⟩ : ∃ M, M = max 0 (-(p * δ / H)) := ⟨_, rfl⟩
      have M0 : 0 ≤ M := by rw [hM]; exact le_max_left _ _
      have M1 : -(p * δ / H) ≤ M := by rw [hM]; exact le_max_right _ _
      have Mρ : M ≤ u - n := by rw [hM]; exact max_le ρ0.le F2
      have L0 : 0 < L := A0.trans_le L1
      have ρQ : (u - n) * Q < V := by
        refine lt_of_mul_lt_mul_right (?_ : _ * u < _ * u) u0.le
        rw [mul_assoc, Qu]; have := mul_lt_mul_of_pos_right (by linarith : u - n < u) q0; have := mul_lt_mul_of_pos_left qV u0; linarith
      obtain ⟨S, hS⟩ : ∃ S, S = max Q s := ⟨_, rfl⟩
      have S1 : Q ≤ S := by rw [hS]; exact le_max_left _ _
      have S2 : s ≤ S := by rw [hS]; exact le_max_right _ _
      have S0 : 0 < S := Q0.trans_le S1
      have ρS : (u - n) * S < V := by
        rw [mul_comm, hS]; exact max_lt' (by linarith) sV
      obtain ⟨N, hN⟩ : ∃ N, N = max (u - n) (-s) := ⟨_, rfl⟩
      have N1 : u - n ≤ N := by rw [hN]; exact le_max_left _ _
      have N2 : -s ≤ N := by rw [hN]; exact le_max_right _ _
      have sQ' : -s * Q < V := by
        refine lt_of_mul_lt_mul_right (?_ : _ * u < _ * u) u0.le
        rw [mul_assoc, Qu]; linarith
      have NQ : N * Q < V := by rw [hN]; exact max_lt' ρQ sQ'
      have NS : N * S < V := by
        rcases le_total Q s with e | e
        · have : N = u - n := by rw [hN]; exact max_eq_left (by linarith)
          rw [this]; exact ρS
        · have : S = Q := by rw [hS]; exact max_eq_left e
          rw [this]; exact NQ
      have N0 : 0 < N := ρ0.trans_le N1
      refine h.cd hq' hV' hZ' hU hJ hm hδ' hH hp J0.ne' H0.ne' p0.ne' L M S N L0.le S0.le M0 (by linarith) L1 (by linarith) (by rw [← hQ]; exact S1) (by linarith) L2 (by linarith) (by linarith) (by linarith) S2 (by linarith) L3 (by linarith) (F1.trans S1) ?_ NS ?_ ?_
      · rw [← hR, hM]
        have pos : 0 < R * p ^ 2 := by positivity
        rcases le_or_gt 0 δ with δ0 | δ0
        · have : 0 ≤ p * δ / H := by positivity
          rw [max_eq_left (by linarith), zero_mul, zero_mul]; exact pos
        have a0 : 0 < a := by
          by_contra c; push Not at c
          have : 0 ≤ R * (n * -a) := by have : 0 ≤ -a := by linarith
                                        positivity
          have := sq_nonneg a; linarith
        have F0 : p * δ / H < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p0 δ0) H0
        rw [max_eq_right (by linarith), mul_assoc, ← neg_div, div_mul_eq_mul_div, div_lt_iff₀ H0]
        -- `F * L Z < R p²`
        have g1 : R * (u * n * H) + δ * U = m * (1 + a ^ 2) := by
          rw [hH, hδ, hU, hm, hV, hq]; linear_combination (R * n * (1 - R * (n * T))) * ht
        have g2 : -δ < R * H := by
          have i1 : R * n * a ≤ R * u * a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nu.le R0.le) a0.le
          have i2 : 0 < R * (u * n * (1 + a ^ 2) + q) := by positivity
          rw [hδ, hH]; have := sq_nonneg a; linarith
        rw [hL]
        rcases max_choice (p * U / (Z * (u * n))) (max (p / Z) (p * δ / H)) with e | e <;> rw [e]
        · have e1 : -(p * δ) * (p * U / (Z * (u * n)) * Z) = p ^ 2 * (-(δ * U)) / (u * n) := by field_simp
          rw [e1, div_lt_iff₀ un]
          have i1 : 0 < m * (1 + a ^ 2) := by positivity
          have := mul_lt_mul_of_pos_left (by linarith : -(δ * U) < R * (u * n * H)) (by positivity : 0 < p ^ 2); linarith
        · rw [max_eq_left (by linarith)]
          have e1 : -(p * δ) * (p / Z * Z) = p ^ 2 * -δ := by field_simp
          rw [e1]; have := mul_lt_mul_of_pos_left g2 (by positivity : 0 < p ^ 2); linarith
      · refine lt_of_le_of_lt ?_ ρS; exact mul_le_mul Mρ le_rfl S0.le ρ0.le
      · refine lt_of_le_of_lt ?_ NQ; exact mul_le_mul le_rfl LQ L0.le N0.le
    · -- below the interval
      obtain ⟨σ, hσ⟩ : ∃ σ, σ = -s := ⟨_, rfl⟩
      have sσ : s = -σ := by rw [hσ]; ring
      rw [← hσ] at sQ
      have σ0 : 0 < σ := by
        by_contra c; push Not at c
        have := mul_nonneg (neg_nonneg.2 c) q0.le; have : 0 < u * V := by positivity
        linarith
      have uσ : u < σ := by
        refine lt_of_mul_lt_mul_right (?_ : _ * q < _ * q) q0.le
        have := mul_lt_mul_of_pos_left qV u0; linarith
      have D0 : 0 < q + u * σ := by positivity
      have e1 : (s + u) / (s * u - q) = (σ - u) / (q + u * σ) := by rw [← neg_div_neg_eq, sσ]; congr 1 <;> ring
      have e2 : (s * q + u * V) / (s * u - q) = (σ * q - u * V) / (q + u * σ) := by rw [← neg_div_neg_eq, sσ]; congr 1 <;> ring
      have i2 : 1 / u ≤ q / u := div_le_div_of_nonneg_right q1.le u0.le
      have iu : 0 < 1 / u := by positivity
      have iq : 0 < q / u := by positivity
      have nq : n * (q / u) < V := by
        rw [mul_div_assoc', div_lt_iff₀ u0]; have := mul_lt_mul_of_pos_right nu q0; have := mul_lt_mul_of_pos_left qV u0; linarith
      have E1 : 0 ≤ (σ - u) / (q + u * σ) := div_nonneg (by linarith) D0.le
      have E2 : (σ - u) / (q + u * σ) ≤ 1 / u := by rw [div_le_div_iff₀ D0 u0]; have : 0 < u * u := by positivity
                                                    linarith
      have E3 : 0 ≤ (σ * q - u * V) / (q + u * σ) := div_nonneg (by linarith) D0.le
      have E4 : (σ * q - u * V) / (q + u * σ) ≤ q / u := by rw [div_le_div_iff₀ D0 u0]; have : 0 < u * V * u := by positivity
                                                            have : 0 < q * q := by positivity
                                                            linarith
      have den : s * u - q ≠ 0 := by rw [sσ]; intro h0; linarith
      rcases lt_or_gt_of_ne an with a1 | a0
      · obtain ⟨α, hα⟩ : ∃ α, α = -a := ⟨_, rfl⟩
        have aα : a = -α := by rw [hα]; ring
        have α0 : 0 < α := by rw [hα]; linarith
        have dα : 1 / α ≤ n := by
          refine le_trans ?_ dn.le
          rw [Td] at ht g0; rw [aα] at ht
          have i1 : 1 < u * α := by
            have i2 : 0 < (u - d) * (1 + α ^ 2) := by have : 0 < u - d := by linarith
                                                      positivity
            refine lt_of_mul_lt_mul_right (?_ : _ * α < _ * α) α0.le; linarith
          have i4 : d * α * (1 + α ^ 2) = (u + α) * α := by linear_combination (-α) * ht
          have i3 : 1 * (1 + α ^ 2) < d * α * (1 + α ^ 2) := by rw [i4]; linarith
          have := lt_of_mul_lt_mul_right i3 (by positivity)
          rw [div_le_iff₀ α0]; exact this.le
        have ia : 0 < 1 / α := by positivity
        have a' : 1 / a = -(1 / α) := by rw [aα, one_div_neg_eq_neg_one_div]
        have n1 : n * (1 / u) < 1 := by rw [mul_one_div, div_lt_one u0]; exact nu
        exact h.ad hq' hV' den (1 / u) n (q / u) n iu.le iq.le n0.le le_rfl (by linarith) (by linarith) le_rfl (by linarith) le_rfl (by rw [e1]; linarith) (by rw [e1]; exact E2) (by rw [e2]; linarith) (by rw [e2]; exact E4) (by rw [a']; linarith) (by rw [a']; linarith) (by rw [a']; linarith) (by rw [a']; linarith)
          n1 nq nq (by linarith)
      rcases lt_or_ge n (a * V) with nV | nV
      · have i1 : 1 / u ≤ 1 / a := one_div_le_one_div_of_le a0 au.le
        have ia : 0 < 1 / a := by positivity
        have n1 : n * (1 / a) < V := by rw [mul_one_div, div_lt_iff₀ a0]; linarith
        refine h.ad hq' hV' den (1 / a) 0 (max (q / u) (1 / a)) n ia.le (iq.le.trans (le_max_left _ _)) le_rfl le_rfl (by linarith [le_max_left (q / u) (1 / a)]) (by linarith) i1 (by linarith) (le_max_left _ _) (by rw [e1]; linarith) (by rw [e1]; linarith) (by rw [e2]; linarith) (by rw [e2]; exact E4.trans (le_max_left _ _)) (by linarith) le_rfl (by linarith) (le_max_right _ _)
          (by simp) ?_ (by simpa using V0) n1
        rw [mul_comm]; exact max_lt' (by linarith) (by linarith)
      -- `a V ≤ n`: C, E
      have an1 : a < n := by have := mul_le_mul_of_nonneg_left V1 a0.le; have : a * (1 + R * n ^ 2) ≤ n := by rw [← hV]; exact nV
                             have : 0 < a * (R * n ^ 2) := by positivity
                             linarith
      have δn : a + a ^ 2 * n ≤ n * δ := by
        rw [hV] at nV; rw [hδ]; linarith
      have δ0 : 0 < δ := by refine pos_of_mul_pos_right (?_ : 0 < n * δ) n0.le; have : 0 < a + a ^ 2 * n := by positivity
                            linarith
      have ga : u * (a + a ^ 2 * n) = n * ((1 + R) * p * (1 + a ^ 2)) + a * (R * p) := by rw [f2, ← f1]; linear_combination (-n) * ht
      have mJ : m ≤ J * Z := by
        refine le_of_mul_le_mul_right (?_ : _ * (1 + R) ≤ _ * (1 + R)) R1
        have Z1 : 1 ≤ Z := by rw [hZ]; have : 0 ≤ R * T ^ 2 := by positivity
                              have : 0 < u ^ 2 := by positivity
                              linarith
        have := mul_le_mul_of_nonneg_left Z1 J0.le; linarith
      have key : R * p * H < u * δ * Z := by
        refine lt_of_mul_lt_mul_left (?_ : n * (1 + R) * _ < n * (1 + R) * _) (by positivity)
        have j1 : u * ((1 + R) * p) ≤ Z := by rw [f2]; have : 0 < u * d := by positivity
                                              rw [Td]; linarith
        have j2 : d * u ≤ Z := by have := mul_lt_mul_of_pos_right (dn.trans nu) u0; linarith
        have j3 : (1 + R) * p * n ≤ u * (a + a ^ 2 * n) := by rw [ga]; have : 0 < n * ((1 + R) * p * a ^ 2) + a * (R * p) := by positivity
                                                              linarith
        have j4 := mul_le_mul_of_nonneg_left j3 (by positivity : 0 ≤ R * p * (R * d))
        have j5 := mul_le_mul_of_nonneg_left j2 (by positivity : 0 ≤ R * p * (R * (a + a ^ 2 * n)))
        have j6 := mul_le_mul_of_nonneg_left j1 (by positivity : 0 ≤ R * p * (n * (1 + a ^ 2)))
        have j7 := mul_le_mul_of_nonneg_left δn (by positivity : 0 ≤ (1 + R) * u * Z)
        have e3 : U = Z + R * (p * d) := by rw [f7, Td]; ring
        have e4 : (1 + R) * u * Z * (a + a ^ 2 * n) = (1 + R) * Z * (n * ((1 + R) * p * (1 + a ^ 2)) + a * (R * p)) := by rw [← ga]; ring
        have e5 : n * (1 + R) * (R * p * H) = n * (1 + R) * (R * p * Z) + R * p * (R * d) * ((1 + R) * p * n) + R * p * (n * (1 + a ^ 2)) * (u * ((1 + R) * p)) := by rw [Hp, e3]; ring
        have e6 : (1 + R) * Z * (n * ((1 + R) * p * (1 + a ^ 2)) + a * (R * p)) - (n * (1 + R) * (R * p * Z) + R * p * (R * (a + a ^ 2 * n)) * Z + R * p * (n * (1 + a ^ 2)) * Z) = Z * p * (n + n * a ^ 2 * (1 + R) + a * R) := by ring
        have : 0 < Z * p * (n + n * a ^ 2 * (1 + R) + a * R) := by positivity
        rw [e5]; linarith
      have f0 : 0 < H / δ := by positivity
      have t0 : 0 < m / s ^ 2 := by have := pow_pos σ0 2; have : 0 < s ^ 2 := by rw [sσ, neg_sq]; exact this
                                    positivity
      obtain ⟨L, hL⟩ : ∃ L, L = max Z (H / δ) := ⟨_, rfl⟩
      have L1 : Z ≤ L := by rw [hL]; exact le_max_left _ _
      have L2 : H / δ ≤ L := by rw [hL]; exact le_max_right _ _
      have n2 : p / σ * L * R < Z := by
        have e3 : p / σ * L * R = L * (R * p / σ) := by ring
        have rσ : R * p < σ := by linarith
        rw [e3, hL]; refine max_lt' ?_ ?_
        · rw [mul_div_assoc', div_lt_iff₀ σ0]; exact mul_lt_mul_of_pos_left rσ Z0
        · rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
          have := mul_lt_mul_of_pos_right uσ (by positivity : 0 < δ * Z); linarith
      have ps : (n + T) / s = -(p / σ) := by rw [← hp, sσ, div_neg]
      have pσ : 0 < p / σ := by positivity
      have A2 : m * T / s = m * d / σ := by rw [sσ, Td]; field_simp
      have B2 : m * (u + T) / (s * J) = -(m * (u + T) / (σ * J)) := by rw [sσ, neg_mul, div_neg]
      have B3 : m * (u + T) / (σ * J) ≤ Z := by
        rw [div_le_iff₀ (by positivity)]
        have i1 : u + T ≤ σ := by linarith
        have := mul_le_mul mJ i1 g0.le (by positivity); linarith
      have B4 : 0 < m * (u + T) / (σ * J) := by positivity
      have un1 : u * n * Z + m * d / σ ≤ U * Z := by
        have i1 : m * d / σ ≤ V * Z := by
          rw [div_le_iff₀ σ0]; exact mul_le_mul mVZ.le (by linarith) d0.le (by positivity)
        have i3 : u * n + V ≤ U := by
          have : U - (u * n + V) = (u - n) ^ 2 := by rw [hU]; linear_combination (-1 : ℝ) * f3 + n * f1
          have := sq_nonneg (u - n); linarith
        have := mul_le_mul_of_nonneg_right i3 Z0.le; linarith
      have mdσ : 0 < m * d / σ := by positivity
      have unZ : 0 < u * n * Z := by positivity
      have A3 : u * n * Z / U ≤ Z := by rw [div_le_iff₀ U0]; linarith
      have A4 : (u * n * Z + m * d / σ) / U ≤ Z := by rw [div_le_iff₀ U0]; linarith
      have A5 : 0 < u * n * Z / U := by positivity
      have A6 : 0 < (u * n * Z + m * d / σ) / U := by positivity
      exact h.ce hq' hV' hZ' hU hJ hm hδ' hH U0.ne' J0.ne' δ0.ne' L 0 L (p / σ) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by rw [A2]; linarith) (by rw [A2]; linarith) L1 (by rw [B2]; linarith) (by rw [B2]; linarith) (by rw [ps]) (by rw [ps]; linarith) (by linarith) L2 (by linarith) L2
        (by rw [zero_mul, zero_mul]; exact Z0) (by rw [← hR]; linarith) (by rw [zero_mul, zero_mul]; linarith) (by rw [← hR]; linarith)
  · -- above the interval
    have s0 : 0 < s := by refine pos_of_mul_pos_left (?_ : 0 < s * (u - n)) ρ0.le; linarith
    have us : V ≤ u * s := by have := mul_pos s0 n0; linarith
    rcases lt_or_ge 0 δ with δ0 | δ0
    · refine h.ce_pos hq' hV' hZ' hU hJ hm hδ' hH U0 J0 δ0 H0.le un.le ?_ (by positivity) (by rw [← hp]; positivity)
      refine div_nonneg ?_ U0.le
      have e1 : u * n * Z + m * T / s = (n * Z * (u * s) - m * d) / s := by rw [Td]; field_simp; ring
      rw [e1]; refine div_nonneg ?_ s0.le
      have i1 := mul_le_mul_of_nonneg_left us (by positivity : 0 ≤ n * Z)
      have i2 : m * d ≤ V * Z * n := mul_le_mul mVZ.le dn.le d0.le (by positivity)
      linarith
    -- `R n a ≥ 1 + a²`: B, D
    have a0 : 0 < a := by
      by_contra c; push Not at c
      have : 0 ≤ R * (n * -a) := by have : 0 ≤ -a := by linarith
                                    positivity
      have := sq_nonneg a; linarith
    have Rn2 : 2 ≤ R * n := by
      refine le_of_mul_le_mul_right (?_ : _ * a ≤ _ * a) a0
      have := sq_nonneg (a - 1); linarith
    have w0 : 0 < (1 + R) * n - a := by
      refine pos_of_mul_pos_left (?_ : 0 < _ * a) a0.le
      have : 0 < n * a := by positivity
      linarith
    obtain ⟨h', hh⟩ : ∃ h', h' = (1 + a * n) / ((1 + R) * n - a) := ⟨_, rfl⟩
    have h0 : 0 < h' := by rw [hh]; positivity
    have ha : h' ≤ a := by rw [hh, div_le_iff₀ w0]; linarith
    have nh : n * h' < V := by
      rw [hh, mul_div_assoc', div_lt_iff₀ w0]
      have e1 : V * ((1 + R) * n - a) - n * (1 + a * n) = (R * n - a) * J := by rw [hV, f4]; ring
      have i1 : 0 < R * n - a := by
        refine pos_of_mul_pos_left (?_ : 0 < _ * a) a0.le; linarith
      have : 0 < (R * n - a) * J := by positivity
      linarith
    have sρ0 : 0 < s + (u - n) := by linarith
    have sρu : u < s + (u - n) := by
      have i1 : n * (u - n) < V := by rw [f1]; linarith
      have : n < s := by refine lt_of_mul_lt_mul_right (?_ : _ * (u - n) < _ * (u - n)) ρ0.le; linarith
      linarith
    have sρ2 : 1 ≤ s + (u - n) := by
      by_contra c; push Not at c
      have i1 : s * (u - n) ≤ 1 * (u - n) := mul_le_mul_of_nonneg_right (by linarith) ρ0.le
      linarith
    obtain ⟨i, hi⟩ : ∃ i, i = 1 / (s + (u - n)) := ⟨_, rfl⟩
    have i0 : 0 < i := by rw [hi]; positivity
    have iρ : i * (s + (u - n)) = 1 := by rw [hi]; field_simp
    have in1 : 0 < 1 / n := by positivity
    have hp1 : 0 < (1 + R) * h' := by positivity
    have VR : 1 + R ≤ (1 + R) * V := by have := mul_le_mul_of_nonneg_left V1 R1.le; linarith
    have ih : i * h' < 1 := by have := mul_lt_mul_of_pos_left (by linarith : h' < s + (u - n)) i0; linarith
    have D1 : 0 ≤ ((u - n) * s - V) / (s + (u - n)) := div_nonneg (by linarith) sρ0.le
    have D2 : ((u - n) * s - V) / (s + (u - n)) ≤ u - n := by rw [div_le_iff₀ sρ0]; have : 0 < (u - n) * (u - n) := by positivity
                                                              linarith
    obtain ⟨A, hA⟩ : ∃ A, A = max (1 / n) ((1 + R) * h') := ⟨_, rfl⟩
    have A1 : 1 / n ≤ A := by rw [hA]; exact le_max_left _ _
    have A2 : (1 + R) * h' ≤ A := by rw [hA]; exact le_max_right _ _
    obtain ⟨B, hB⟩ : ∃ B, B = max (u - n) h' := ⟨_, rfl⟩
    have B1 : u - n ≤ B := by rw [hB]; exact le_max_left _ _
    have B2 : h' ≤ B := by rw [hB]; exact le_max_right _ _
    refine h.bd hV' sρ0.ne' (by rw [← hR]; exact w0.ne') A i B n (by linarith) (by linarith) i0.le (by linarith) A1 le_rfl (by linarith) (by linarith) B1 (by rw [← hi]) (by rw [← hi]; linarith) (by linarith) (by linarith) (by rw [← hR, ← hh]; linarith) (by rw [← hR, ← hh]; exact A2) (by rw [← hR, ← hh]; linarith) (by rw [← hR, ← hh]; exact B2) ?_ ?_ ?_ ?_
    · rw [← hR, hA, mul_comm]; refine max_lt' ?_ (by have := mul_lt_mul_of_pos_left ih R1; linarith)
      rw [one_div_mul_eq_div, div_lt_iff₀ n0]
      have : i ≤ 1 := by rw [hi, div_le_one sρ0]; exact sρ2
      linarith
    · rw [hB, mul_comm]; refine max_lt' ?_ (by linarith)
      rw [f1]; linarith
    · rw [← hR, hB, mul_comm]; refine max_lt' ?_ (by linarith)
      have := mul_pos i0 s0; linarith
    · rw [← hR, hA, mul_comm]; refine max_lt' ?_ ?_
      · rw [one_div_mul_eq_div, div_self n0.ne']; linarith
      · have := mul_lt_mul_of_pos_left nh R1; linarith

end RepeatedInterior
