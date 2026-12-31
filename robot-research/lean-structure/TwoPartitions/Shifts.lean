import TwoPartitions.Graph
import EvenBases.Rotation

/-!
# Three shifts with sum `m` (057zzat, sections 1 and 3)

`Good m p q s`: what the shifts must satisfy (the inequalities are proved for every size in `Sizes.lean`).  `exact_shift`: then the three rays turned by the multiples of `2π/m` give `Exact` for `m`.
The rotation and its dots are those of `EvenBases.Rotation`.
-/

open scoped InnerProductSpace
open TriangleRules Real
open SevenAndThree (RealRays)
open EvenBases (turned dot3 same_0 same_1 same_2 off_01 off_12 off_20)

namespace TwoPartitions

/-- The conditions on the shifts, with `α = pπ/m`, `β = qπ/m`, `γ = sπ/m`. -/
structure Good (m p q s : ℕ) : Prop where
  sum : p + q + s = m
  p0 : 0 < p
  pq : p < q
  qs : q < s
  half : 2 * s < m
  bezout : ∃ a b c : ℤ, a * p + b * q + c * m = 1
  high : cos (s * (π / m)) < cos (p * (π / m)) * cos (q * (π / m))
  /-- No cosine of a multiple of `2π/m` is minus one of the two smaller ratios. -/
  gap : ∃ L : ℝ, cos (p * (π / m)) * cos (s * (π / m)) < L * cos (q * (π / m)) ∧
    ∀ k : ℕ, 0 < k → k < m → 0 ≤ cos (k * (2 * π / m)) ∨ cos (k * (2 * π / m)) = -cos (s * (π / m)) ∨ cos (k * (2 * π / m)) ≤ -L

/-- **The axis of rotation** for three acute angles with sum `π`. -/
theorem axis {A B C : ℝ} (A0 : 0 < A) (B0 : 0 < B) (C0 : 0 < C) (A1 : A < π / 2) (B1 : B < π / 2) (C1 : C < π / 2) (S : A + B + C = π) : ∃ z1 z2 z3 : ℝ, 0 < z1 ∧ 0 < z2 ∧ 0 < z3 ∧
    z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = 1 ∧ z1 * z2 * sin A = cos A * z3 ∧ z2 * z3 * sin B = cos B * z1 ∧ z3 * z1 * sin C = cos C * z2 ∧
    z1 ^ 2 * (sin A * sin C) = cos A * cos C ∧ z2 ^ 2 * (sin A * sin B) = cos A * cos B ∧ z3 ^ 2 * (sin B * sin C) = cos B * cos C := by
  have sA : 0 < sin A := sin_pos_of_pos_of_lt_pi A0 (by linarith)
  have sB : 0 < sin B := sin_pos_of_pos_of_lt_pi B0 (by linarith)
  have sC : 0 < sin C := sin_pos_of_pos_of_lt_pi C0 (by linarith)
  have cA : 0 < cos A := cos_pos_of_mem_Ioo ⟨by linarith, A1⟩
  have cB : 0 < cos B := cos_pos_of_mem_Ioo ⟨by linarith, B1⟩
  have cC : 0 < cos C := cos_pos_of_mem_Ioo ⟨by linarith, C1⟩
  have C2 : cos C = -(cos A * cos B - sin A * sin B) := by rw [← cos_add, ← cos_pi_sub]; congr 1; linarith
  have C3 : sin C = sin A * cos B + cos A * sin B := by rw [← sin_add, ← sin_pi_sub]; congr 1; linarith
  have pA := sin_sq_add_cos_sq A; have pB := sin_sq_add_cos_sq B
  generalize sin A = a at *; generalize cos A = a' at *; generalize sin B = b at *; generalize cos B = b' at *; generalize sin C = c at *; generalize cos C = c' at *
  have xx : (a' / a) * a = a' := div_mul_cancel₀ _ sA.ne'
  have yy : (b' / b) * b = b' := div_mul_cancel₀ _ sB.ne'
  have uu : (c' / c) * c = c' := div_mul_cancel₀ _ sC.ne'
  have x0 : 0 < a' / a := by positivity
  have y0 : 0 < b' / b := by positivity
  have u0 : 0 < c' / c := by positivity
  have sum : a' / a * (c' / c) + a' / a * (b' / b) + b' / b * (c' / c) = 1 := by
    have : a' * c' * b + a' * b' * c + b' * c' * a = a * b * c := by rw [C2, C3]; ring
    field_simp; linarith
  generalize a' / a = x at *; generalize b' / b = y at *; generalize c' / c = u at *
  have h1 : √(x * u) ^ 2 = x * u := sq_sqrt (by positivity)
  have h2 : √(x * y) ^ 2 = x * y := sq_sqrt (by positivity)
  have h3 : √(y * u) ^ 2 = y * u := sq_sqrt (by positivity)
  have p1 : √(x * u) * √(x * y) = x * √(y * u) := by
    rw [← sqrt_mul (by positivity), show x * u * (x * y) = x ^ 2 * (y * u) by ring, sqrt_mul (by positivity), sqrt_sq x0.le]
  have p2 : √(x * y) * √(y * u) = y * √(x * u) := by
    rw [← sqrt_mul (by positivity), show x * y * (y * u) = y ^ 2 * (x * u) by ring, sqrt_mul (by positivity), sqrt_sq y0.le]
  have p3 : √(y * u) * √(x * u) = u * √(x * y) := by
    rw [← sqrt_mul (by positivity), show y * u * (x * u) = u ^ 2 * (x * y) by ring, sqrt_mul (by positivity), sqrt_sq u0.le]
  refine ⟨√(x * u), √(x * y), √(y * u), sqrt_pos.2 (by positivity), sqrt_pos.2 (by positivity), sqrt_pos.2 (by positivity), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, h2, h3]; exact sum
  · rw [p1]; linear_combination √(y * u) * xx
  · rw [p2]; linear_combination √(x * u) * yy
  · rw [p3]; linear_combination √(x * y) * uu
  · rw [h1, ← xx, ← uu]; ring
  · rw [h2, ← xx, ← yy]; ring
  · rw [h3, ← yy, ← uu]; ring

section
variable {m : ℕ} [NeZero m]

theorem m_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)

theorem sin_zero (n : ℤ) : sin (n * (π / m)) = 0 ↔ (m : ℤ) ∣ n := by
  have m0 := m_pos (m := m)
  rw [sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : ((n : ℝ) - m * k) * π = 0 := by field_simp at hk; linear_combination -π * hk
    have := (mul_eq_zero.1 this).resolve_right pi_ne_zero
    exact_mod_cast (by linarith : (n : ℝ) = m * k)
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; field_simp⟩

theorem dvd_iff (i j : ZMod m) (s : ℕ) : (m : ℤ) ∣ (j.val - i.val : ℤ) - s ↔ j = i + s := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_sub, sub_eq_zero]

/-- **One shift.** -/
theorem shift {P r : ℝ} (r0 : r ≠ 0) (s : ℕ) (hs : ¬ (m : ℤ) ∣ s) (e : P * sin (s * (π / m)) = cos (s * (π / m)) * r) (i j : ZMod m) :
    (1 - (cos (j.val * (2 * π / m)) * cos (i.val * (2 * π / m)) + sin (j.val * (2 * π / m)) * sin (i.val * (2 * π / m)))) * P -
      (sin (j.val * (2 * π / m)) * cos (i.val * (2 * π / m)) - cos (j.val * (2 * π / m)) * sin (i.val * (2 * π / m))) * r = 0 ↔ j = i ∨ j = i + s := by
  rw [← cos_sub, ← sin_sub]
  have a : (j.val : ℝ) * (2 * π / m) - i.val * (2 * π / m) = 2 * (((j.val - i.val : ℤ) : ℝ) * (π / m)) := by push_cast; ring
  have d0 := dvd_iff i j 0
  rw [Nat.cast_zero, Nat.cast_zero, sub_zero, add_zero] at d0
  rw [a, ← dvd_iff, ← d0, ← sin_zero, ← sin_zero]
  generalize (j.val - i.val : ℤ) = n
  have s0 : sin (s * (π / m)) ≠ 0 := fun k => hs ((sin_zero (m := m) s).1 (by push_cast; exact k))
  have b : (((n - s : ℤ) : ℝ)) * (π / m) = n * (π / m) - s * (π / m) := by push_cast; ring
  rw [b, sin_sub, cos_two_mul, sin_two_mul]
  generalize (n : ℝ) * (π / m) = φ at *
  have sc := sin_sq_add_cos_sq φ
  rw [← mul_right_inj' s0, mul_zero]
  have : sin (s * (π / m)) * ((1 - (2 * cos φ ^ 2 - 1)) * P - 2 * sin φ * cos φ * r) = 2 * r * (sin φ * (sin φ * cos (s * (π / m)) - cos φ * sin (s * (π / m)))) := by
    linear_combination (-2 * sin (s * (π / m)) * P) * sc + (2 * sin φ ^ 2) * e
  rw [this]; simp [r0]

/-- The difference of two different indices, as a number between 0 and `m`. -/
theorem diff (i j : ZMod m) (ij : i ≠ j) : ∃ k : ℕ, 0 < k ∧ k < m ∧
    cos (i.val * (2 * π / m)) * cos (j.val * (2 * π / m)) + sin (i.val * (2 * π / m)) * sin (j.val * (2 * π / m)) = cos (k * (2 * π / m)) := by
  have hi := ZMod.val_lt i; have hj := ZMod.val_lt j
  rw [← cos_sub]
  rcases Nat.lt_or_gt_of_ne (fun e => ij (ZMod.val_injective m e) : i.val ≠ j.val) with h | h
  · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h.le, ← cos_neg]; congr 1; ring
  · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h.le]; congr 1; ring

theorem cos_lt (k : ℕ) (k0 : 0 < k) (km : k < m) : cos (k * (2 * π / m)) < 1 := by
  refine lt_of_le_of_ne (cos_le_one _) fun e => ?_
  have s : sin (k * (π / m)) ^ 2 = 0 := by
    have := cos_two_mul (k * (π / m)); rw [show 2 * (k * (π / m)) = k * (2 * π / m) by ring, e] at this
    linarith [sin_sq_add_cos_sq (k * (π / m))]
  have := (sin_zero (m := m) k).1 (by push_cast; exact pow_eq_zero_iff two_ne_zero |>.1 s)
  exact absurd (Nat.le_of_dvd k0 (by exact_mod_cast this)) (by omega)

/-! ### The labels -/

/-- `U_i = (A_i, B_i, C_i)`. -/
def U (i : ZMod m) : Finset (ZMod m × Fin 3) := {(i, 0), (i, 1), (i, 2)}
/-- `V_i = (A_i, B_{i+p}, C_{i+p+q})`. -/
def W (p q : ℕ) (i : ZMod m) : Finset (ZMod m × Fin 3) := {(i, 0), (i + p, 1), (i + p + q, 2)}

variable {p q s : ℕ}

theorem mem_U {i j : ZMod m} {a : Fin 3} : (j, a) ∈ U i ↔ j = i := by
  fin_cases a <;> simp [U]
theorem mem_W0 {i j : ZMod m} : (j, 0) ∈ W p q i ↔ j = i := by simp [W]
theorem mem_W1 {i j : ZMod m} : (j, 1) ∈ W p q i ↔ j = i + p := by simp [W]
theorem mem_W2 {i j : ZMod m} : (j, 2) ∈ W p q i ↔ j = i + p + q := by simp [W]

theorem not_dvd {n : ℕ} (h0 : 0 < n) (h1 : n < m) : ¬ (m : ℤ) ∣ n := fun k => absurd (Nat.le_of_dvd h0 (by exact_mod_cast k)) (by omega)
theorem cast_ne {n : ℕ} (h0 : 0 < n) (h1 : n < m) : (n : ZMod m) ≠ 0 := fun k => not_dvd h0 h1 (by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).1 k)

/-- **The dual is connected.** -/
theorem dual_connected (h : Good m p q s) (P Q : Finset (Finset (ZMod m × Fin 3))) (hP : P = Finset.univ.image U) (hQ : Q = Finset.univ.image (W p q)) : (dual (P ∪ Q)).Connected := by
  have uM : ∀ i, U i ∈ P ∪ Q := fun i => Finset.mem_union_left _ (hP ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have wM : ∀ i, W p q i ∈ P ∪ Q := fun i => Finset.mem_union_right _ (hQ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have join : ∀ {a b : (P ∪ Q : Finset (Finset (ZMod m × Fin 3)))} (v), v ∈ a.1 → v ∈ b.1 → (dual (P ∪ Q)).Reachable a b := fun {a b} v h1 h2 => by
    by_cases e : a = b
    · rw [e]
    · exact SimpleGraph.Adj.reachable ⟨e, v, h1, h2⟩
  have uw : ∀ i, (dual (P ∪ Q)).Reachable ⟨U i, uM i⟩ ⟨W p q i, wM i⟩ := fun i => join (i, 0) (mem_U.2 rfl) (mem_W0.2 rfl)
  have s1 : ∀ i, (dual (P ∪ Q)).Reachable ⟨U i, uM i⟩ ⟨U (i + p), uM _⟩ := fun i => (uw i).trans (join (i + p, 1) (mem_W1.2 rfl) (mem_U.2 rfl))
  have s2 : ∀ i, (dual (P ∪ Q)).Reachable ⟨U i, uM i⟩ ⟨U (i + p + q), uM _⟩ := fun i => (uw i).trans (join (i + p + q, 2) (mem_W2.2 rfl) (mem_U.2 rfl))
  let H : AddSubgroup (ZMod m) :=
    { carrier := {n | ∀ i, (dual (P ∪ Q)).Reachable ⟨U i, uM i⟩ ⟨U (i + n), uM _⟩}
      zero_mem' := fun i => by simp only [add_zero]; rfl
      add_mem' := fun {a b} ha hb i => by have := (ha i).trans (hb (i + a)); simpa only [add_assoc] using this
      neg_mem' := fun {a} ha i => by have := (ha (i + -a)).symm; simpa only [neg_add_cancel_right] using this }
  have hp : (p : ZMod m) ∈ H := s1
  have hq : (q : ZMod m) ∈ H := fun i => by have := (s1 (i + q)).symm; have k := s2 i; rw [add_right_comm] at this; exact (by simpa only [add_right_comm] using k : (dual (P ∪ Q)).Reachable ⟨U i, uM i⟩ ⟨U (i + p + q), uM _⟩).trans this
  have h1 : (1 : ZMod m) ∈ H := by
    obtain ⟨a, b, c, e⟩ := h.bezout
    have e' : (1 : ZMod m) = a • (p : ZMod m) + b • (q : ZMod m) := by
      have := congrArg (Int.cast : ℤ → ZMod m) e; push_cast at this
      rw [ZMod.natCast_self, mul_zero, add_zero] at this
      rw [zsmul_eq_mul, zsmul_eq_mul, this]
    rw [e']; exact H.add_mem (H.zsmul_mem hp a) (H.zsmul_mem hq b)
  have all : ∀ n : ZMod m, n ∈ H := fun n => by
    have := H.nsmul_mem h1 n.val; rwa [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at this
  have uu : ∀ i j, (dual (P ∪ Q)).Reachable ⟨U i, uM i⟩ ⟨U j, uM j⟩ := fun i j => by have := all (j - i) i; simpa only [add_sub_cancel] using this
  have to0 : ∀ t : (P ∪ Q : Finset (Finset (ZMod m × Fin 3))), (dual (P ∪ Q)).Reachable ⟨U 0, uM 0⟩ t := by
    rintro ⟨t, ht⟩
    rcases Finset.mem_union.1 ht with k | k
    · rw [hP] at k; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 k; exact uu 0 i
    · rw [hQ] at k; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 k; exact (uu 0 i).trans (uw i)
  exact (SimpleGraph.connected_iff _).2 ⟨fun a b => (to0 a).symm.trans (to0 b), ⟨⟨U 0, uM 0⟩⟩⟩

/-- The three dots in one orbit (section 2, last step). -/
theorem orbit_ne {a b c L k : ℝ} (c0 : 0 < c) (cb : c < b) (ba : b < a) (hi : c < a * b) (L1 : a * c < L * b) (k1 : -1 ≤ k) (g : 0 ≤ k ∨ k = -c ∨ k ≤ -L) :
    k * b + a * c ≠ 0 ∧ k * c + a * b ≠ 0 ∧ k * a + b * c ≠ 0 := by
  have b0 := c0.trans cb
  have a0 := b0.trans ba
  have ac := mul_pos a0 c0
  have bc := mul_pos b0 c0
  have ab := mul_pos c0 (sub_pos.2 ba)
  have L0 : 0 < L := by
    by_contra k; push Not at k; have := mul_nonneg (neg_nonneg.2 k) b0.le; linarith
  have Lab := mul_pos L0 (sub_pos.2 ba)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rcases g with g | g | g
    · linarith [mul_nonneg g b0.le]
    · rw [g] at e; linarith
    · linarith [mul_le_mul_of_nonneg_right g b0.le]
  · linarith [mul_le_mul_of_nonneg_right k1 c0.le]
  · rcases g with g | g | g
    · linarith [mul_nonneg g a0.le]
    · rw [g] at e; linarith
    · linarith [mul_le_mul_of_nonneg_right g a0.le]

set_option maxHeartbeats 1000000 in
/-- **The rays**: the right angles are exactly those of the two families, and the rays are different. -/
theorem rays (h : Good m p q s) : ∃ (x : ZMod m × Fin 3 → E), RealRays x ∧ (∀ i j, i ≠ j → ∀ a, ⟪x (i, a), x (j, a)⟫_ℝ ≠ 0) ∧ (∀ i j, ⟪x (i, 0), x (j, 1)⟫_ℝ = 0 ↔ j = i ∨ j = i + p) ∧
    (∀ i j, ⟪x (i, 1), x (j, 2)⟫_ℝ = 0 ↔ j = i ∨ j = i + q) ∧ (∀ i j, ⟪x (i, 2), x (j, 0)⟫_ℝ = 0 ↔ j = i ∨ j = i + s) := by
  have m0 := m_pos (m := m)
  have hs := h.sum; have hp := h.p0; have hpq := h.pq; have hqs := h.qs; have hh := h.half
  have pp := pi_pos
  have u0 : 0 < π / m := by positivity
  have lt : ∀ {a b : ℕ}, a < b → (a : ℝ) * (π / m) < b * (π / m) := fun k => mul_lt_mul_of_pos_right (by exact_mod_cast k) u0
  have A0 : 0 < (p : ℝ) * (π / m) := mul_pos (by exact_mod_cast hp) u0
  have AB := lt hpq; have BC := lt hqs
  have C1 : (s : ℝ) * (π / m) < π / 2 := by
    have := lt hh; rw [Nat.cast_mul, Nat.cast_two, mul_div_cancel₀ _ m0.ne'] at this; linarith
  have S : (p : ℝ) * (π / m) + q * (π / m) + s * (π / m) = π := by
    rw [← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, hs]; exact mul_div_cancel₀ _ m0.ne'
  obtain ⟨z1, z2, z3, h1, h2, h3, n, e1, e2, e3, f1, f2, f3⟩ := axis A0 (A0.trans AB) (A0.trans (AB.trans BC)) (AB.trans (BC.trans C1)) (BC.trans C1) C1 S
  obtain ⟨L, L1, gap⟩ := h.gap
  have cAB : cos (q * (π / m)) < cos (p * (π / m)) := cos_lt_cos_of_nonneg_of_le_pi A0.le (by linarith) AB
  have cBC : cos (s * (π / m)) < cos (q * (π / m)) := cos_lt_cos_of_nonneg_of_le_pi (A0.trans AB).le (by linarith) BC
  have cC : 0 < cos (s * (π / m)) := cos_pos_of_mem_Ioo ⟨by linarith, C1⟩
  have dBC : 0 < sin (s * (π / m) - q * (π / m)) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have dAB : 0 < sin (q * (π / m) - p * (π / m)) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have dAC : 0 < sin (s * (π / m) - p * (π / m)) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have g3 : cos (s * (π / m)) = sin (p * (π / m)) * sin (q * (π / m)) - cos (p * (π / m)) * cos (q * (π / m)) := by rw [← neg_sub, ← cos_add, ← cos_pi_sub]; congr 1; linarith
  have g2 : cos (q * (π / m)) = sin (p * (π / m)) * sin (s * (π / m)) - cos (p * (π / m)) * cos (s * (π / m)) := by rw [← neg_sub, ← cos_add, ← cos_pi_sub]; congr 1; linarith
  have g1 : cos (p * (π / m)) = sin (q * (π / m)) * sin (s * (π / m)) - cos (q * (π / m)) * cos (s * (π / m)) := by rw [← neg_sub, ← cos_add, ← cos_pi_sub]; congr 1; linarith
  rw [sin_sub] at dBC dAB dAC
  have key := fun (k : ℕ) k0 km => orbit_ne cC cBC cAB h.high L1 (neg_one_le_cos (k * (2 * π / m))) (gap k k0 km)
  let x : ZMod m × Fin 3 → E := fun r => turned z1 z2 z3 (cos (r.1.val * (2 * π / m))) (sin (r.1.val * (2 * π / m))) r.2
  let ht : Fin 3 → ℝ := ![z1, z2, z3]
  have hpos : ∀ a, 0 < ht a := fun a => by fin_cases a <;> assumption
  have hne : ∀ a b, a ≠ b → ht a ≠ ht b := by
    have n12 : z1 ≠ z2 := fun e => by
      rw [e] at e2 e3; have k2 : z3 * sin (q * (π / m)) = cos (q * (π / m)) := mul_left_cancel₀ h2.ne' (by linear_combination e2)
      have k3 : z3 * sin (s * (π / m)) = cos (s * (π / m)) := mul_left_cancel₀ h2.ne' (by linear_combination e3)
      rw [← k2, ← k3] at dBC; linarith
    have n13 : z1 ≠ z3 := fun e => by
      rw [e] at e1 e2; have k2 : z2 * sin (q * (π / m)) = cos (q * (π / m)) := mul_left_cancel₀ h3.ne' (by linear_combination e2)
      have k3 : z2 * sin (p * (π / m)) = cos (p * (π / m)) := mul_left_cancel₀ h3.ne' (by linear_combination e1)
      rw [← k2, ← k3] at dAB; linarith
    have n23 : z2 ≠ z3 := fun e => by
      rw [e] at e1 e3; have k2 : z1 * sin (s * (π / m)) = cos (s * (π / m)) := mul_left_cancel₀ h3.ne' (by linear_combination e3)
      have k3 : z1 * sin (p * (π / m)) = cos (p * (π / m)) := mul_left_cancel₀ h3.ne' (by linear_combination e1)
      rw [← k2, ← k3] at dAC; linarith
    intro a b ab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl ab | exact n12 | exact n13 | exact n23 | exact n12.symm | exact n13.symm | exact n23.symm
  have height : ∀ r, ⟪x r, (!₂[z1, z2, z3] : E)⟫_ℝ = ht r.2 := fun ⟨i, a⟩ => by
    fin_cases a <;> refine (dot3 _ _ _ _ _ _).trans ?_
    · change _ = z1; linear_combination (1 - cos (i.val * (2 * π / m))) * z1 * n
    · change _ = z2; linear_combination (1 - cos (i.val * (2 * π / m))) * z2 * n
    · change _ = z3; linear_combination (1 - cos (i.val * (2 * π / m))) * z3 * n
  have orbit : ∀ i j a, ⟪x (i, a), x (j, a)⟫_ℝ = (cos (i.val * (2 * π / m)) * cos (j.val * (2 * π / m)) + sin (i.val * (2 * π / m)) * sin (j.val * (2 * π / m))) * (1 - ht a ^ 2) + ht a ^ 2 := fun i j a => by
    fin_cases a
    · exact same_0 n _ _ _ _
    · exact same_1 n _ _ _ _
    · exact same_2 n _ _ _ _
  have one : ∀ r, ⟪x r, x r⟫_ℝ = 1 := fun ⟨i, a⟩ => by
    rw [orbit]; have := sin_sq_add_cos_sq (i.val * (2 * π / m)); linear_combination (1 - ht a ^ 2) * this
  have ht1 : ∀ a, ht a ^ 2 < 1 := fun a => by
    have := pow_pos h1 2; have := pow_pos h2 2; have := pow_pos h3 2
    fin_cases a
    · change z1 ^ 2 < 1; linarith
    · change z2 ^ 2 < 1; linarith
    · change z3 ^ 2 < 1; linarith
  have ne : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v := fun v w vw r e => by
    have k1 : ht w.2 = r * ht v.2 := by rw [← height, ← height, e, real_inner_smul_left]
    have k2 : r * r = 1 := by have := one w; rw [e, real_inner_smul_left, real_inner_smul_right, one, mul_one] at this; exact this
    have r0 : 0 < r := by by_contra k; push Not at k; linarith [mul_nonneg (neg_nonneg.2 k) (hpos v.2).le, hpos w.2]
    have r1 : r = 1 := by nlinarith
    rw [r1, one_mul] at k1; rw [r1, one_smul] at e
    obtain ⟨i, a⟩ := v; obtain ⟨j, b⟩ := w
    have ab : b = a := by_contra fun k => hne _ _ k k1
    subst ab
    have ij : i ≠ j := fun k => vw (by rw [k])
    obtain ⟨n', n0, n1, c⟩ := diff i j ij
    have := orbit i j b
    rw [e, one, c] at this
    nlinarith [mul_pos (sub_pos.2 (cos_lt n' n0 n1)) (sub_pos.2 (ht1 b))]
  refine ⟨x, ⟨fun v e => by have := one v; rw [e, inner_zero_left] at this; exact zero_ne_one this, ne⟩, fun i j ij a k => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · obtain ⟨n', n0, n1, c⟩ := diff i j ij
    rw [orbit, c] at k
    obtain ⟨k1, k2, k3⟩ := key n' n0 n1
    fin_cases a
    · change cos (n' * (2 * π / m)) * (1 - z1 ^ 2) + z1 ^ 2 = 0 at k
      exact k1 (by linear_combination (sin (p * (π / m)) * sin (s * (π / m))) * k + (cos (n' * (2 * π / m)) - 1) * f1 + cos (n' * (2 * π / m)) * g2)
    · change cos (n' * (2 * π / m)) * (1 - z2 ^ 2) + z2 ^ 2 = 0 at k
      exact k2 (by linear_combination (sin (p * (π / m)) * sin (q * (π / m))) * k + (cos (n' * (2 * π / m)) - 1) * f2 + cos (n' * (2 * π / m)) * g3)
    · change cos (n' * (2 * π / m)) * (1 - z3 ^ 2) + z3 ^ 2 = 0 at k
      exact k3 (by linear_combination (sin (q * (π / m)) * sin (s * (π / m))) * k + (cos (n' * (2 * π / m)) - 1) * f3 + cos (n' * (2 * π / m)) * g1)
  · rw [show ⟪x (i, 0), x (j, 1)⟫_ℝ = _ from off_01 n _ _ _ _]; exact shift h3.ne' p (not_dvd hp (by omega)) e1 i j
  · rw [show ⟪x (i, 1), x (j, 2)⟫_ℝ = _ from off_12 n _ _ _ _]; exact shift h1.ne' q (not_dvd (by omega) (by omega)) e2 i j
  · rw [show ⟪x (i, 2), x (j, 0)⟫_ℝ = _ from off_20 n _ _ _ _]; exact shift h2.ne' s (not_dvd (by omega) (by omega)) e3 i j

/-- **057zzat for good shifts.** -/
theorem exact_shift (h : Good m p q s) : ∃ (x : ZMod m × Fin 3 → E), Exact x m (Finset.univ.image U) (Finset.univ.image (W p q)) := by
  obtain ⟨x, hx, o, o1, o2, o3⟩ := rays h
  have hs := h.sum; have hp := h.p0; have hpq := h.pq; have hqs := h.qs; have hh := h.half
  have z : (p : ZMod m) + q + s = 0 := by rw [← Nat.cast_add, ← Nat.cast_add, hs, ZMod.natCast_self]
  have uM : ∀ i : ZMod m, U i ∈ Finset.univ.image U ∪ Finset.univ.image (W p q) := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have wM : ∀ i : ZMod m, W p q i ∈ Finset.univ.image U ∪ Finset.univ.image (W p q) := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have sy : ∀ {v w}, ⟪x v, x w⟫_ℝ = 0 → ⟪x w, x v⟫_ℝ = 0 := fun k => by rw [real_inner_comm]; exact k
  have edge : ∀ v w, (orthGraph x).Adj v w → ∃ t ∈ Finset.univ.image U ∪ Finset.univ.image (W p q), v ∈ t ∧ w ∈ t := by
    have k1 : ∀ i j : ZMod m, ⟪x (i, 0), x (j, 1)⟫_ℝ = 0 → ∃ t ∈ Finset.univ.image U ∪ Finset.univ.image (W p q), (i, 0) ∈ t ∧ (j, 1) ∈ t := fun i j k => by
      rcases (o1 i j).1 k with rfl | e
      · exact ⟨_, uM j, mem_U.2 rfl, mem_U.2 rfl⟩
      · exact ⟨_, wM i, mem_W0.2 rfl, mem_W1.2 e⟩
    have k2 : ∀ i j : ZMod m, ⟪x (i, 1), x (j, 2)⟫_ℝ = 0 → ∃ t ∈ Finset.univ.image U ∪ Finset.univ.image (W p q), (i, 1) ∈ t ∧ (j, 2) ∈ t := fun i j k => by
      rcases (o2 i j).1 k with rfl | e
      · exact ⟨_, uM j, mem_U.2 rfl, mem_U.2 rfl⟩
      · exact ⟨_, wM (i - p), mem_W1.2 (by ring), mem_W2.2 (by rw [e]; ring)⟩
    have k3 : ∀ i j : ZMod m, ⟪x (i, 2), x (j, 0)⟫_ℝ = 0 → ∃ t ∈ Finset.univ.image U ∪ Finset.univ.image (W p q), (i, 2) ∈ t ∧ (j, 0) ∈ t := fun i j k => by
      rcases (o3 i j).1 k with rfl | e
      · exact ⟨_, uM j, mem_U.2 rfl, mem_U.2 rfl⟩
      · exact ⟨_, wM j, mem_W2.2 (by rw [e]; linear_combination -z), mem_W0.2 rfl⟩
    have sw : ∀ {v w : ZMod m × Fin 3}, (∃ t ∈ Finset.univ.image U ∪ Finset.univ.image (W p q), v ∈ t ∧ w ∈ t) → ∃ t ∈ Finset.univ.image U ∪ Finset.univ.image (W p q), w ∈ t ∧ v ∈ t := fun k => by obtain ⟨t, a, b, c⟩ := k; exact ⟨t, a, c, b⟩
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨vw, k⟩
    have ij : a = b → i ≠ j := fun e k => vw (by rw [e, k])
    fin_cases a <;> fin_cases b
    · exact absurd k (o i j (ij rfl) 0)
    · exact k1 i j k
    · exact sw (k3 j i (sy k))
    · exact sw (k1 j i (sy k))
    · exact absurd k (o i j (ij rfl) 1)
    · exact k2 i j k
    · exact k3 i j k
    · exact sw (k2 j i (sy k))
    · exact absurd k (o i j (ij rfl) 2)
  refine ⟨x, exact_of hx (by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_comm]) ⟨fun t ht => ?_, fun ⟨j, a⟩ => ⟨U j, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), mem_U.2 rfl⟩, ?_⟩⟩
    ⟨fun t ht => ?_, fun ⟨j, a⟩ => ?_⟩ ?_ edge (dual_connected h _ _ rfl rfl) ⟨fun v => v.2, fun ⟨i, a⟩ ⟨j, b⟩ k e => ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨by simp, (o1 i i).2 (Or.inl rfl)⟩, ⟨by simp, sy ((o3 i i).2 (Or.inl rfl))⟩, ⟨by simp, (o2 i i).2 (Or.inl rfl)⟩, rfl⟩
  · rintro t ⟨ht, k⟩; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; rw [mem_U.1 k]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨by simp, (o1 _ _).2 (Or.inr rfl)⟩, ⟨by simp, sy ((o3 _ _).2 (Or.inr (by linear_combination -z)))⟩, ⟨by simp, (o2 _ _).2 (Or.inr rfl)⟩, rfl⟩
  · fin_cases a
    · exact ⟨W p q j, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), mem_W0.2 rfl⟩, by rintro t ⟨ht, k⟩; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; rw [mem_W0.1 k]⟩
    · exact ⟨W p q (j - p), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), mem_W1.2 (by ring)⟩, by
        rintro t ⟨ht, k⟩; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; rw [mem_W1.1 k, add_sub_cancel_right]⟩
    · exact ⟨W p q (j - p - q), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), mem_W2.2 (by ring)⟩, by
        rintro t ⟨ht, k⟩; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; rw [mem_W2.1 k]; congr 1; ring⟩
  · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1; obtain ⟨j, -, e⟩ := Finset.mem_image.1 h2
    have a0 : (i, 0) ∈ W p q j := e ▸ mem_U.2 rfl
    have a1 : (i, 1) ∈ W p q j := e ▸ mem_U.2 rfl
    rw [mem_W0] at a0; rw [mem_W1, a0] at a1
    exact cast_ne hp (by omega : p < m) (left_eq_add.1 a1)
  · change a = b at e; subst e
    exact o i j (fun e => k.1 (by rw [e])) a k.2

end
end TwoPartitions
