import TwoUses.Inequality
import TwoUses.Constant

/-! # The extremal calculation (088d, sections 3 and 4) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles ThreeBases

namespace TwoUses

/-- **The scalar content of section 4**: the vectors `a = (-A, ±σ, uD)`, `b = (b₁, ±b₂, D)` of the text in the frame `e, f, h`
(`A = u g/2`, `g = √2 d j`, `d = √D`, `q = √(1-D)`, `j = √(1-2D)`, `o = √2`). -/
structure Data (l z u p D o d q j r A σ b1 b2 : ℝ) : Prop where
  o0 : 0 < o
  d0 : 0 < d
  q0 : 0 < q
  j0 : 0 < j
  o2 : o ^ 2 = 2
  d2 : d ^ 2 = D
  q2 : q ^ 2 = 1 - D
  j2 : j ^ 2 = 1 - 2 * D
  pU1 : -A + l * b1 = -(p * (d * q) / 2)
  pU2 : σ + l * b2 = p * q / 2
  pU3 : u * D + l * D = p * (1 - D) / 2
  aa : A ^ 2 + σ ^ 2 + (u * D) ^ 2 = u * D
  ab : -A * b1 + σ * b2 + u * D * D = 0
  bb : b1 ^ 2 + b2 ^ 2 + D ^ 2 = D
  Z1 : -A + (1 - l) * b1 = -(r * (o * d * j))
  Z2 : σ + (1 - l) * b2 = 0
  Z3 : u * D + (1 - l) * D = 1 - r + 2 * r * D
  hA : A = u * (o * d * j) / 2
  hs : √((1 - D) * (1 - 2 * D) / 2) = o * q * j / 2
  p2 : p ^ 2 * (1 - D) = 2 * D * (u + l ^ 2)
  p3 : p * (1 - D) = 2 * D * (u + l)

theorem data {l z u p D : ℝ} (P : Par l z u p D) (h3 : 2 / p - 1 + D - z * (u + l) / u = √((1 - D) * (1 - 2 * D) / 2)) :
    ∃ o d q j A σ b1 b2, Data l z u p D o d q j ((1 - u * D + (l - 1) * D) / (1 - 2 * D)) A σ b1 b2 := by
  have l1 := P.l1; have l2 := P.l2; have D1 := P.D1; have D2 := P.D2; have u1 := P.u1; have u2 := P.u2; have p1 := P.p1
  norm_num at l1 l2 D1 D2 u1 u2 p1
  have l0 : 0 < l := by linarith
  have D0 : 0 < D := by linarith
  have u0 : 0 < u := by linarith
  have p0 : 0 < p := by linarith
  have n1 : 0 < u + l := by linarith
  have n2 : 0 < 1 - 2 * D := by linarith
  have n3 : 0 < 1 - D := by linarith
  have o2 : √(2:ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have d2 : √D ^ 2 = D := Real.sq_sqrt D0.le
  have q2 : √(1 - D) ^ 2 = 1 - D := Real.sq_sqrt n3.le
  have j2 : √(1 - 2 * D) ^ 2 = 1 - 2 * D := Real.sq_sqrt n2.le
  have o0 : 0 < √(2:ℝ) := Real.sqrt_pos.2 two_pos
  have d0 : 0 < √D := Real.sqrt_pos.2 D0
  have q0 : 0 < √(1 - D) := Real.sqrt_pos.2 n3
  have j0 : 0 < √(1 - 2 * D) := Real.sqrt_pos.2 n2
  generalize √(2:ℝ) = o at *; generalize √D = d at *; generalize √(1 - D) = q at *; generalize √(1 - 2 * D) = j at *
  have hs : √((1 - D) * (1 - 2 * D) / 2) = o * q * j / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← q2, ← j2]
    linear_combination -(q * j) ^ 2 / 4 * o2
  rw [hs] at h3
  have F1 : u * (2 - u) = z ^ 2 * (u + l ^ 2) := by linear_combination -P.hu
  have F2 : (1 - D) * (u + l ^ 2) = 2 * D * (u + l) ^ 2 := by linear_combination -P.hD
  have p3 : p * (1 - D) = 2 * D * (u + l) := by
    refine mul_right_cancel₀ n1.ne' ?_
    linear_combination (1 - D) * P.hp + F2
  have p2 : p ^ 2 * (1 - D) = 2 * D * (u + l ^ 2) := by linear_combination p * p3 + 2 * D * P.hp
  have h3' : p * (u * (1 - D) + u * (o * q * j / 2) + z * (u + l)) = 2 * u := by
    rw [← h3]; field_simp; ring
  set r := (1 - u * D + (l - 1) * D) / (1 - 2 * D) with hr
  have r1 : r * (1 - 2 * D) = 1 - u * D + (l - 1) * D := div_mul_cancel₀ _ n2.ne'
  obtain ⟨g, hg⟩ : ∃ g, g = o * d * j := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  have g2 : g ^ 2 = 2 * D * (1 - 2 * D) := by rw [hg, mul_pow, mul_pow, o2, d2, j2]
  have gm : g * (d * q) = D * (o * q * j) := by rw [hg, ← d2]; ring
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = z * p * q / 2 := ⟨_, rfl⟩
  have σ2 : σ ^ 2 = u * (2 - u) * D / 2 := by
    rw [hσ]; linear_combination z ^ 2 * p ^ 2 / 4 * q2 + z ^ 2 / 4 * p2 - D / 2 * F1
  have aa : (u * g / 2) ^ 2 + σ ^ 2 + (u * D) ^ 2 = u * D := by rw [σ2]; linear_combination u ^ 2 / 4 * g2
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = (-(p * (d * q) / 2) + u * g / 2) / l := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = (p * q / 2 - σ) / l := ⟨_, rfl⟩
  have e1 : -(u * g / 2) + l * b1 = -(p * (d * q) / 2) := by rw [hb1, mul_div_cancel₀ _ l0.ne']; ring
  have e2 : σ + l * b2 = p * q / 2 := by rw [hb2, mul_div_cancel₀ _ l0.ne']; ring
  have e3 : u * D + l * D = p * (1 - D) / 2 := by rw [p3]; ring
  have pa : u * g / 2 * (p * (d * q) / 2) + σ * (p * q / 2) + u * D * (p * (1 - D) / 2) = u * D := by
    rw [hσ]; linear_combination u * p / 4 * gm + z * p ^ 2 / 4 * q2 + D / 2 * h3' + z * p / 4 * p3
  have ab : -(u * g / 2) * b1 + σ * b2 + u * D * D = 0 := by
    refine mul_left_cancel₀ l0.ne' ?_
    linear_combination -(u * g / 2) * e1 + σ * e2 + u * D * e3 + pa - aa
  have bb : b1 ^ 2 + b2 ^ 2 + D ^ 2 = D := by
    refine mul_left_cancel₀ (pow_ne_zero 2 l0.ne') ?_
    have UU : (p * (d * q) / 2) ^ 2 + (p * q / 2) ^ 2 + (p * (1 - D) / 2) ^ 2 = D * (u + l ^ 2) := by
      linear_combination p ^ 2 * q ^ 2 / 4 * d2 + p ^ 2 * (D + 1) / 4 * q2 + 1 / 2 * p2
    have q1 : (-(u * g / 2) + l * b1) ^ 2 + (σ + l * b2) ^ 2 + (u * D + l * D) ^ 2 = D * (u + l ^ 2) := by rw [e1, e2, e3, neg_sq]; exact UU
    linear_combination q1 - aa - 2 * l * ab
  have Z2 : σ + (1 - l) * b2 = 0 := by
    refine mul_left_cancel₀ l0.ne' ?_
    linear_combination (1 - l) * e2 + (2 * l - 1) * hσ + p * q / 2 * P.hz
  have Z3 : u * D + (1 - l) * D = 1 - r + 2 * r * D := by linear_combination r1
  have Z1 : -(u * g / 2) + (1 - l) * b1 = -(r * g) := by
    refine mul_left_cancel₀ (show u * g / 2 ≠ 0 by positivity) ?_
    linear_combination -aa - (1 - l) * ab + σ * Z2 + u * D * Z3 + u * r / 2 * g2
  exact ⟨o, d, q, j, u * g / 2, σ, b1, b2, o0, d0, q0, j0, o2, d2, q2, j2, e1, e2, e3, aa, ab, bb, hg ▸ Z1, Z2, Z3, by rw [hg], hs, p2, p3⟩

/-- **The value of (4) at `H = 2D`, `J = D` is exactly `2MD`.** -/
theorem value {l z u p D o d q j r A σ b1 b2 : ℝ} (T : Data l z u p D o d q j r A σ b1 b2) (l1 : 1 < l) :
    (p - l / 2 * p ^ 2 / (4 * (l / 2) - 1) + (1 - 2 * (l / 2)) * p / (4 * (l / 2) - 1) * (1 - r + r * (2 * D))) * (1 - D)
      + (1 - 2 * (l / 2)) * p / (4 * (l / 2) - 1) * r * (D * (o * q * j))
      - 2 * (l / 2) / (4 * (l / 2) - 1) * ((1 - r) ^ 2 + r * (2 - r) * (2 * D)) = l / 2 * (2 * D) := by
  have R : 2 * l - 1 ≠ 0 := by linarith
  have gm : o * d * j * (d * q) = D * (o * q * j) := by rw [← T.d2]; ring
  have g2 : (o * d * j) ^ 2 = 2 * D * (1 - 2 * D) := by rw [mul_pow, mul_pow, T.o2, T.d2, T.j2]
  have UZ : p * ((1 - r + 2 * r * D) * (1 - D) + r * (D * (o * q * j))) = 2 * (u * D + l * (1 - l) * D) := by
    have : (-A + l * b1) * (-A + (1 - l) * b1) + (σ + l * b2) * (σ + (1 - l) * b2) + (u * D + l * D) * (u * D + (1 - l) * D) = u * D + l * (1 - l) * D := by
      linear_combination T.aa + T.ab + l * (1 - l) * T.bb
    rw [T.Z1, T.Z2, T.Z3, T.pU1, T.pU3] at this
    linear_combination 2 * this - p * r * gm
  have ZZ : (1 - r) ^ 2 + r * (2 - r) * (2 * D) = u * D + (1 - l) ^ 2 * D := by
    have : (-A + (1 - l) * b1) ^ 2 + (σ + (1 - l) * b2) ^ 2 + (u * D + (1 - l) * D) ^ 2 = u * D + (1 - l) ^ 2 * D := by
      linear_combination T.aa + 2 * (1 - l) * T.ab + (1 - l) ^ 2 * T.bb
    rw [T.Z1, T.Z2, T.Z3] at this
    linear_combination this - r ^ 2 * g2
  rw [ZZ, show 4 * (l / 2) - 1 = 2 * l - 1 by ring, show 1 - 2 * (l / 2) = 1 - l by ring, show 2 * (l / 2) = l by ring]
  simp only [div_eq_mul_inv]
  have hc := inv_mul_cancel₀ R
  generalize (2 * l - 1)⁻¹ = c at *
  linear_combination T.p3 - l * c / 2 * T.p2 + (1 - l) * c * UZ - D * (2 * u + l) * hc

/-- **Theorem of 088d, the bound**: the maximum of `(1 - c(x))/2`, `c(v₁)`, `c(v₂)`, `c(w)` is at least `D = 0.14903307...`. -/
theorem lower {l : ℝ} (L : IsL l) {h x : E} {f g e : Fin 3 → E} (C : Config h x f g e) {d : ℝ} (d0 : 1 - ⟪h, x⟫_ℝ ^ 2 ≤ 2 * d) (d1 : ⟪h, f 1⟫_ℝ ^ 2 ≤ d)
    (d2 : ⟪h, g 1⟫_ℝ ^ 2 ≤ d) (d3 : ⟪h, e 2⟫_ℝ ^ 2 ≤ d) : D l ≤ d := by
  by_contra lt
  rw [not_le] at lt
  have P := par L.1 L.2.1
  obtain ⟨o, δ, q, j, A, σ, b1, b2, T⟩ := data P L.2.2
  have V := value T (lt_of_lt_of_le (by norm_num) L.1)
  have hs := T.hs
  have l1 := P.l1; have l2 := P.l2; have D1 := P.D1; have D2 := P.D2; have u1 := P.u1; have u2 := P.u2; have p1 := P.p1; have p2 := P.p2
  norm_num at l1 l2 D1 D2 u1 u2 p1 p2
  clear T P L
  generalize D l = D at *; generalize u l = u at *; generalize p l = p at *; generalize z l = z at *
  have n2 : 0 < 1 - 2 * D := by linarith
  have r1 : 1 ≤ (1 - u * D + (l - 1) * D) / (1 - 2 * D) := by rw [le_div_iff₀ n2]; nlinarith
  have r2 : (1 - u * D + (l - 1) * D) / (1 - 2 * D) ≤ 2 := by rw [div_le_iff₀ n2]; nlinarith
  generalize (1 - u * D + (l - 1) * D) / (1 - 2 * D) = r at *
  have R : 0 < 4 * (l / 2) - 1 := by linarith
  have hβ : (1 - 2 * (l / 2)) * p / (4 * (l / 2) - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) R.le
  have hγ : 0 ≤ 2 * (l / 2) / (4 * (l / 2) - 1) := div_nonneg (by linarith) R.le
  have hαβ : 0 ≤ p - l / 2 * p ^ 2 / (4 * (l / 2) - 1) + (1 - 2 * (l / 2)) * p / (4 * (l / 2) - 1) := by
    have : p - l / 2 * p ^ 2 / (4 * (l / 2) - 1) + (1 - 2 * (l / 2)) * p / (4 * (l / 2) - 1) = p * (l - l / 2 * p) / (4 * (l / 2) - 1) := by
      have R' := R.ne'
      generalize hT : 4 * (l / 2) - 1 = T at *
      obtain rfl : l = (T + 1) / 2 := by linarith
      field_simp; ring
    rw [this]; exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) R.le
  have k := ineq_four C (M := l / 2) (by linarith) hβ (by linarith : 0 ≤ r)
  have H0 : 0 ≤ 1 - ⟪h, x⟫_ℝ ^ 2 := by
    have := abs_real_inner_le_norm h x
    rw [C.nh, C.nx, one_mul] at this
    linarith [(sq_le_one_iff_abs_le_one _).2 this]
  have J0 := sq_nonneg ⟪h, e 2⟫_ℝ
  generalize 1 - ⟪h, x⟫_ℝ ^ 2 = H at *
  generalize ⟪h, e 2⟫_ℝ ^ 2 = J at *
  generalize ⟪h, f 1⟫_ℝ ^ 2 = c1 at *; generalize ⟪h, g 1⟫_ℝ ^ 2 = c2 at *
  have hγ' := hγ
  generalize p - l / 2 * p ^ 2 / (4 * (l / 2) - 1) = α at *
  generalize (1 - 2 * (l / 2)) * p / (4 * (l / 2) - 1) = β at *
  generalize 2 * (l / 2) / (4 * (l / 2) - 1) = γ at *
  have H2 : H ≤ 2 * D := by linarith
  have J2 : J ≤ D := by linarith
  have S : √(H * (1 - H) * (J * (1 - J))) ≤ D * (o * q * j) := by
    have e : D * (o * q * j) = √(2 * D * (1 - 2 * D) * (D * (1 - D))) := by
      rw [show 2 * D * (1 - 2 * D) * (D * (1 - D)) = (2 * D) ^ 2 * ((1 - D) * (1 - 2 * D) / 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), hs]; ring
    rw [e]
    exact Real.sqrt_le_sqrt (mul_le_mul (by nlinarith) (by nlinarith) (mul_nonneg J0 (by linarith)) (mul_nonneg (by linarith) n2.le))
  have s1 : β * r * (D * (o * q * j)) ≤ β * r * √(H * (1 - H) * (J * (1 - J))) := mul_le_mul_of_nonpos_left S (mul_nonpos_of_nonpos_of_nonneg hβ (by linarith))
  have br : α + β * (1 - r + r * (2 * D)) ≤ α + β * (1 - r + r * H) := by
    have := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left H2 (by linarith : 0 ≤ r)) hβ
    linarith
  have br0 : 0 ≤ α + β * (1 - r + r * (2 * D)) := by
    have : 0 ≤ -β * (r * (1 - 2 * D)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) n2.le)
    linarith
  have s2 : (α + β * (1 - r + r * (2 * D))) * (1 - D) ≤ (α + β * (1 - r + r * H)) * (1 - J) := mul_le_mul br (by linarith) (by linarith) (br0.trans br)
  have s3 : γ * ((1 - r) ^ 2 + r * (2 - r) * H) ≤ γ * ((1 - r) ^ 2 + r * (2 - r) * (2 * D)) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left H2 (mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ 2 - r))]) hγ
  have s4 : l / 2 * (c1 + c2) < l / 2 * (2 * D) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
  linarith

/-- The third axis of a base from two unit vectors, in the order needed here. -/
theorem base_cr {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (o : ⟪a, b⟫_ℝ = 0) : Orthonormal ℝ ![a, b, cr a b] := by
  obtain ⟨-, -, n3, -, o2, o3⟩ := frame_cr ha hb o
  constructor
  · intro i; fin_cases i; exacts [ha, hb, n3]
  · intro i j ij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ij
      | exact o | exact o2 | exact o3
      | (rw [real_inner_comm]; first | exact o | exact o2 | exact o3)

/-- **Theorem of 088d, attainment** (section 4): a configuration with all four terms equal to `D`.  The last base `k = (x, ·, ·)` is the one that 088e adds: its
two other rays have height `D` too. -/
theorem attained {l : ℝ} (L : IsL l) : ∃ (h x : E) (f g e k : Fin 3 → E), Config h x f g e ∧ 1 - ⟪h, x⟫_ℝ ^ 2 = 2 * D l ∧ ⟪h, f 1⟫_ℝ ^ 2 = D l ∧ ⟪h, g 1⟫_ℝ ^ 2 = D l ∧
    ⟪h, e 2⟫_ℝ ^ 2 = D l ∧ Orthonormal ℝ k ∧ k 0 = x ∧ ⟪h, k 1⟫_ℝ ^ 2 = D l ∧ ⟪h, k 2⟫_ℝ ^ 2 = D l := by
  have P := par L.1 L.2.1
  obtain ⟨o, δ, q, j, A, σ, b1, b2, T⟩ := data P L.2.2
  have D1 := P.D1; have D2 := P.D2; have u1 := P.u1; have l1 := P.l1; have p1 := P.p1
  norm_num at D1 D2 u1 l1 p1
  obtain ⟨o0, d0, q0, j0, o2, d2, q2, j2, pU1, pU2, pU3, aa, ab, bb, -, -, -, hA, -, p2, p3⟩ := T
  clear P L
  generalize D l = D at *; generalize u l = u at *; generalize p l = p at *
  have D0 : 0 < D := by linarith
  have uD : 0 < u * D := mul_pos (by linarith) D0
  have hh : ∀ a b c : ℝ, ⟪nz (!₂[0, 0, 1] : E), nz !₂[a, b, c]⟫_ℝ ^ 2 = c ^ 2 / (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by rw [height3]; congr 1 <;> ring
  have nn := norm_nz (ne3 (Or.inr (Or.inr uD.ne')) : (!₂[-A, σ, u * D] : E) ≠ 0)
  have nn' := norm_nz (ne3 (Or.inr (Or.inr uD.ne')) : (!₂[-A, -σ, u * D] : E) ≠ 0)
  have nv := norm_nz (ne3 (Or.inr (Or.inr D0.ne')) : (!₂[b1, b2, D] : E) ≠ 0)
  have nv' := norm_nz (ne3 (Or.inr (Or.inr D0.ne')) : (!₂[b1, -b2, D] : E) ≠ 0)
  have o1 : ⟪nz (!₂[-A, σ, u * D] : E), nz !₂[b1, b2, D]⟫_ℝ = 0 := inner_nz_zero (by rw [in3]; linear_combination ab)
  have o1' : ⟪nz (!₂[-A, -σ, u * D] : E), nz !₂[b1, -b2, D]⟫_ℝ = 0 := inner_nz_zero (by rw [in3]; linear_combination ab)
  -- `p U = a + l b`, so `y ⟂ u`
  have yu : ∀ s t : ℝ, σ * s + l * (b2 * s) = p * q / 2 * t → ⟪cr (nz (!₂[-A, σ * s, u * D] : E)) (nz !₂[b1, b2 * s, D]), nz !₂[-δ, t, q]⟫_ℝ = 0 := by
    intro s t st
    have c : (p * q / 2) • (!₂[-δ, t, q] : E) = !₂[-A, σ * s, u * D] + l • !₂[b1, b2 * s, D] := by
      ext i; fin_cases i
      · simp; linear_combination -pU1
      · simp; linear_combination -st
      · simp; linear_combination p / 2 * q2 - pU3
    have z1 : ∀ v w : E, ⟪cr (nz v) (nz w), v⟫_ℝ = 0 := fun v w => by
      by_cases v0 : v = 0
      · rw [v0, inner_zero_right]
      · have := inner_cr_left (nz v) (nz w)
        rw [nz, real_inner_smul_left] at this
        rw [real_inner_comm]; exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 v0))
    have z2 : ∀ v w : E, ⟪cr (nz v) (nz w), w⟫_ℝ = 0 := fun v w => by
      by_cases v0 : w = 0
      · rw [v0, inner_zero_right]
      · have := inner_cr_right (nz v) (nz w)
        nth_rw 1 [nz] at this
        rw [real_inner_smul_left] at this
        rw [real_inner_comm]; exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 v0))
    have := congrArg (fun v => ⟪cr (nz (!₂[-A, σ * s, u * D] : E)) (nz !₂[b1, b2 * s, D]), v⟫_ℝ) c
    simp only [real_inner_smul_right, inner_add_right, z1, z2, mul_zero, add_zero] at this
    exact perp_nz ((mul_eq_zero.1 this).resolve_left (by have : 0 < p := by linarith
                                                         positivity))
  refine ⟨nz !₂[0, 0, 1], nz !₂[o * δ, 0, j], ![nz !₂[-A, σ, u * D], nz !₂[b1, b2, D], cr (nz !₂[-A, σ, u * D]) (nz !₂[b1, b2, D])],
    ![nz !₂[-A, -σ, u * D], nz !₂[b1, -b2, D], cr (nz !₂[-A, -σ, u * D]) (nz !₂[b1, -b2, D])],
    ![nz !₂[-δ, 1, q], nz !₂[-δ, -1, q], nz !₂[q, 0, δ]], ![nz !₂[o * δ, 0, j], nz !₂[j, 1, -(o * δ)], nz !₂[j, -1, -(o * δ)]],
    ⟨norm_nz (ne3 (Or.inr (Or.inr one_ne_zero))), norm_nz (ne3 (Or.inr (Or.inr j0.ne'))), base_cr nn nv o1, base_cr nn' nv' o1', ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · exact base_of (Or.inr (Or.inl one_ne_zero)) (Or.inr (Or.inl (by norm_num))) (Or.inl q0.ne') (by linear_combination d2 + q2) (by ring) (by ring)
  · exact inner_nz_zero (by rw [in3, hA]; linear_combination -(u * δ ^ 2 * j / 2) * o2 - u * j * d2)
  · exact inner_nz_zero (by rw [in3, hA]; linear_combination -(u * δ ^ 2 * j / 2) * o2 - u * j * d2)
  · have := yu 1 1 (by linear_combination pU2); rw [mul_one, mul_one] at this; exact this
  · have := yu (-1) (-1) (by linear_combination -pU2); rw [mul_neg_one, mul_neg_one] at this; exact this
  · change 1 - ⟪nz (!₂[0, 0, 1] : E), nz !₂[_, _, _]⟫_ℝ ^ 2 = _
    rw [hh, show (o * δ) ^ 2 + 0 ^ 2 + j ^ 2 = 1 by linear_combination δ ^ 2 * o2 + 2 * d2 + j2, j2]; ring
  · change ⟪nz (!₂[0, 0, 1] : E), nz !₂[_, _, _]⟫_ℝ ^ 2 = _
    rw [hh, bb]; field_simp
  · change ⟪nz (!₂[0, 0, 1] : E), nz !₂[_, _, _]⟫_ℝ ^ 2 = _
    rw [hh, neg_sq, bb]; field_simp
  · change ⟪nz (!₂[0, 0, 1] : E), nz !₂[_, _, _]⟫_ℝ ^ 2 = _
    rw [hh, show q ^ 2 + 0 ^ 2 + δ ^ 2 = 1 by linear_combination q2 + d2, d2, div_one]
  · exact base_of (Or.inr (Or.inr j0.ne')) (Or.inl j0.ne') (Or.inl j0.ne') (by ring) (by ring) (by linear_combination j2 + δ ^ 2 * o2 + 2 * d2)
  · change ⟪nz (!₂[0, 0, 1] : E), nz !₂[_, _, _]⟫_ℝ ^ 2 = _
    rw [hh, show j ^ 2 + 1 ^ 2 + (-(o * δ)) ^ 2 = 2 by linear_combination j2 + δ ^ 2 * o2 + 2 * d2]; linear_combination δ ^ 2 / 2 * o2 + d2
  · change ⟪nz (!₂[0, 0, 1] : E), nz !₂[_, _, _]⟫_ℝ ^ 2 = _
    rw [hh, show j ^ 2 + (-1) ^ 2 + (-(o * δ)) ^ 2 = 2 by linear_combination j2 + δ ^ 2 * o2 + 2 * d2]; linear_combination δ ^ 2 / 2 * o2 + d2

/-- **The constant does not depend on the solution of (3).** -/
theorem D_unique {l l' : ℝ} (L : IsL l) (L' : IsL l') : D l = D l' := by
  have k : ∀ {l l' : ℝ}, IsL l → IsL l' → D l' ≤ D l := by
    intro l l' L L'
    obtain ⟨h, x, f, g, e, -, C, h0, h1, h2, h3, -⟩ := attained L
    exact lower L' C h0.le h1.le h2.le h3.le
  exact le_antisymm (k L' L) (k L L')

/-- `D = 0.149033070856...`. -/
theorem D_digits {l : ℝ} (L : IsL l) : 0.149033070856 < D l ∧ D l < 0.149033070857 := by
  obtain ⟨m, M, -, -, b⟩ := exists_l
  rw [D_unique L M]; exact b

end TwoUses
