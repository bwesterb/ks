import OddRings.Regular
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A ring of least total turn is regular

`Least m s`: the product of the signed diagonals is negative and no ring of the same length with product at most 0 has a smaller total turn.
Turning one ray about its predecessor, with the next ray following, gives one equation between neighbouring turns.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open BowTies Finset Real

namespace OddRings
variable {m : ℕ} {s : ℕ → E}

/-- The ring with rays 2 and 3 moved. -/
noncomputable def moved (m : ℕ) (s : ℕ → E) (t : ℝ) (i : ℕ) : E := if i % m = 2 then A s t else if i % m = 3 then B s t else s i

lemma moved_per (h : Seq m s) (t : ℝ) (i : ℕ) : moved m s t (i + m) = moved m s t i := by simp only [moved, Nat.add_mod_right, h.per]

lemma Seq.mod (h : Seq m s) (i : ℕ) : s i = s (i % m) := by
  conv_lhs => rw [← Nat.mod_add_div i m]
  generalize i % m = a
  generalize i / m = b
  induction b with
  | zero => simp
  | succ b ih => rw [mul_add, mul_one, ← add_assoc, h.per, ih]

lemma moved_seq (h : Seq m s) (m5 : 5 ≤ m) {t : ℝ} (hQ : Q s t ≠ 0) : Seq m (moved m s t) := by
  have h12 := A_orth h t
  have h23 := B_orth_left (r := s) t
  have h34 := B_orth_right (r := s) t
  refine ⟨moved_per h t, fun i => ?_, fun i => ?_⟩
  · unfold moved; split_ifs
    · exact A_unit h t
    · exact B_unit hQ
    · exact h.unit i
  · have lt := Nat.mod_lt i (show 0 < m by omega)
    have e1 : (i + 1) % m = (i % m + 1) % m := by rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)]
    have hi := h.mod i
    have hi' := h.mod (i + 1)
    have ho := h.orth i
    rw [e1] at hi'
    unfold moved
    rw [e1]
    generalize i % m = q at *
    rcases Nat.lt_or_ge (q + 1) m with k | k
    · rw [Nat.mod_eq_of_lt k] at hi' ⊢
      split_ifs <;> first | omega | exact h23 | skip
      · rw [hi', show q + 1 = 4 by omega]; exact h34
      · rw [hi, show q = 1 by omega]; exact h12
    · have : (q + 1) % m = 0 := by rw [show q + 1 = m by omega]; exact Nat.mod_self m
      rw [this] at hi' ⊢
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ho

/-- Negative product, and least total turn among all rings of this length with product at most 0. -/
structure Least (m : ℕ) (s : ℕ → E) : Prop where
  seq : Seq m s
  neg : ∏ i ∈ range m, D s i < 0
  least : ∀ s' : ℕ → E, Seq m s' → ∏ i ∈ range m, D s' i ≤ 0 → ∑ i ∈ range m, W s i ≤ ∑ i ∈ range m, W s' i

lemma Least.shift (h : Least m s) (k : ℕ) : Least m fun i => s (i + k) := by
  refine ⟨h.seq.shift k, ?_, fun s' a b => ?_⟩
  · simp only [D_shift]; rw [prod_shift h.seq.D_per k]; exact h.neg
  · simp only [W_shift]; rw [sum_shift h.seq.W_per k]; exact h.least s' a b

lemma Least.ne (h : Least m s) (hm : 0 < m) (i : ℕ) : D s i ≠ 0 := by
  intro k
  have := (h.shift i).neg
  exact this.ne (prod_eq_zero (mem_range.2 hm) (by rw [D_shift, zero_add]; exact k))

/-- The sign of a number. -/
noncomputable def sg (x : ℝ) : ℝ := x / |x|

lemma sg_sq {x : ℝ} (h : x ≠ 0) : sg x * sg x = 1 := by
  have := abs_pos.2 h
  rw [sg, div_mul_div_comm, abs_mul_abs_self, div_self (mul_self_ne_zero.2 h)]
lemma sg_mul_abs {x : ℝ} (h : x ≠ 0) : sg x * |x| = x := by rw [sg, div_mul_cancel₀ _ (abs_pos.2 h).ne']
lemma sg_mul_self {x : ℝ} (h : x ≠ 0) : sg x * x = |x| := by
  rw [sg, div_mul_eq_mul_div, div_eq_iff (abs_pos.2 h).ne', abs_mul_abs_self]
lemma sg_pm {x : ℝ} (h : x ≠ 0) : sg x = 1 ∨ sg x = -1 := mul_self_eq_one_iff.1 (sg_sq h)

/-- The sign that compares the sense of the turns at two pivots two steps apart. -/
noncomputable def kap (s : ℕ → E) (i : ℕ) : ℝ := sg (D s i) * sg (D s (i + 1)) * sg (D s (i + 2)) * sg (N s i) * sg (N s (i + 2))

/-- **The first variation.** -/
lemma stationary (h : Least m s) (m5 : 5 ≤ m) (hN : ∀ i, N s i ≠ 0) :
    |N s 2| * (kap s 0 - |D s 1|) + |N s 1| * (|D s 2| - kap s 1) = 0 := by
  have hs := h.seq
  have hD := h.ne (by omega)
  have ev := Q_ne hs (hN 2)
  have b0 := B_zero hs (hN 2)
  -- the diagonals of the moved ring
  have D0 : ∀ t, D (moved m s t) 0 = ⟪s 0, A s t⟫_ℝ := fun t => by
    simp only [D, moved]; rw [Nat.zero_mod, ite_eq_right (by omega), ite_eq_right (by omega), zero_add, Nat.mod_eq_of_lt (by omega), ite_eq_left rfl]
  have D1 : ∀ t, D (moved m s t) 1 = ⟪s 1, B s t⟫_ℝ := fun t => by
    simp only [D, moved]; rw [Nat.mod_eq_of_lt (by omega : 1 < m), ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega : 1 + 2 < m), ite_eq_right (by omega), ite_eq_left rfl]
  have D2 : ∀ t, D (moved m s t) 2 = ⟪A s t, s 4⟫_ℝ := fun t => by
    simp only [D, moved]; rw [Nat.mod_eq_of_lt (by omega : 2 < m), ite_eq_left rfl, Nat.mod_eq_of_lt (by omega : 2 + 2 < m), ite_eq_right (by omega), ite_eq_right (by omega)]
  have D3 : ∀ t, D (moved m s t) 3 = ⟪B s t, s 5⟫_ℝ := fun t => by
    have : 5 % m ≠ 2 ∧ 5 % m ≠ 3 := by
      rcases m5.eq_or_lt with rfl | k
      · decide
      · rw [Nat.mod_eq_of_lt k]; decide
    simp only [D, moved]; rw [Nat.mod_eq_of_lt (by omega : 3 < m), ite_eq_right (by omega), ite_eq_left rfl, show 3 + 2 = 5 by rfl, ite_eq_right this.1, ite_eq_right this.2]
  have Di : ∀ t, ∀ i ∈ range (m - 4), D (moved m s t) (i + 4) = D s (i + 4) := fun t i hi => by
    have hi := mem_range.1 hi
    have : (i + 4 + 2) % m ≠ 2 ∧ (i + 4 + 2) % m ≠ 3 := by
      rcases Nat.lt_or_ge (i + 4 + 2) m with k | k
      · rw [Nat.mod_eq_of_lt k]; omega
      · rw [show i + 4 + 2 = i + 6 - m + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [D, moved]; rw [Nat.mod_eq_of_lt (by omega : i + 4 < m), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right this.1, ite_eq_right this.2]
  have split : ∀ f : ℕ → ℝ, ∑ i ∈ range m, f i = f 0 + f 1 + f 2 + f 3 + ∑ i ∈ range (m - 4), f (i + 4) := fun f => by
    conv_lhs => rw [show m = m - 4 + 1 + 1 + 1 + 1 by omega]
    rw [sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ']; simp only [zero_add, add_assoc, Nat.reduceAdd]; ring
  have splitp : ∀ f : ℕ → ℝ, ∏ i ∈ range m, f i = f 0 * f 1 * f 2 * f 3 * ∏ i ∈ range (m - 4), f (i + 4) := fun f => by
    conv_lhs => rw [show m = m - 4 + 1 + 1 + 1 + 1 by omega]
    rw [prod_range_succ', prod_range_succ', prod_range_succ', prod_range_succ']; simp only [zero_add, add_assoc, Nat.reduceAdd]; ring
  -- derivatives
  have G02 := hs.orth 1; have G23 := hs.orth 2; have G34 := hs.orth 3
  simp only [Nat.reduceAdd] at G02 G23 G34
  have G21 : ⟪s 2, s 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact G02
  have d0 : HasDerivAt (fun t => ⟪s 0, A s t⟫_ℝ) (N s 0) 0 := by
    refine ((hasDerivAt_const (0:ℝ) (s 0)).inner ℝ (A_deriv s)).congr_deriv ?_
    rw [inner_zero_left, add_zero, real_inner_comm, N, det_cycle]; rfl
  have d2 : HasDerivAt (fun t => ⟪A s t, s 4⟫_ℝ) (-(D s 1 * N s 2)) 0 := by
    refine ((A_deriv s).inner ℝ (hasDerivAt_const (0:ℝ) (s 4))).congr_deriv ?_
    rw [inner_zero_right, zero_add]
    change det3 (s 1) (s 2) (s 4) = _
    apply mul_right_cancel₀ (hN 2)
    have q := hs.sq_add 2
    have : det3 (s 1) (s 2) (s 4) * N s 2 = -(D s 1 * (1 - D s 2 ^ 2)) := by
      rw [N, det_mul]; simp only [Nat.reduceAdd]
      rw [G02, hs.one, G23, hs.one, real_inner_comm (s 3) (s 4), G34, real_inner_comm (s 2) (s 4)]
      simp only [D, Nat.reduceAdd]; ring
    rw [this, ← q]; ring
  have d1 : HasDerivAt (fun t => ⟪s 1, B s t⟫_ℝ) ((N s 2)⁻¹ * (D s 2 * N s 1 ^ 2)) 0 := by
    have := B_deriv hs (hN 2) (s 1)
    simp only [real_inner_comm (B s _) (s 1)]
    refine this.congr_deriv ?_
    have q := hs.sq_add 1
    have e : ⟪s 3, s 1⟫_ℝ = D s 1 := by rw [real_inner_comm]; rfl
    rw [G21, hs.one, e]
    linear_combination -(N s 2)⁻¹ * D s 2 * q
  have d3 : HasDerivAt (fun t => ⟪B s t, s 5⟫_ℝ) (-((N s 2)⁻¹ * (N s 1 * N s 3))) 0 := by
    refine (B_deriv hs (hN 2) (s 5)).congr_deriv ?_
    have : N s 1 * N s 3 = D s 1 * D s 2 * D s 3 + ⟪s 1, s 4⟫_ℝ * ⟪s 2, s 5⟫_ℝ - ⟪s 1, s 5⟫_ℝ * D s 2 := by
      rw [N, N, det_mul]; simp only [Nat.reduceAdd]; rw [G23, G34, hs.one]; simp only [D, Nat.reduceAdd]; ring
    rw [this]
    have e : ⟪s 3, s 5⟫_ℝ = D s 3 := rfl
    rw [e]; ring
  -- the total turn as a function of t
  let G : ℝ → ℝ := fun t => arccos |⟪s 0, A s t⟫_ℝ| + arccos |⟪s 1, B s t⟫_ℝ| + arccos |⟪A s t, s 4⟫_ℝ| + arccos |⟪B s t, s 5⟫_ℝ| +
    ∑ i ∈ range (m - 4), W s (i + 4)
  have hG : ∀ t, ∑ i ∈ range m, W (moved m s t) i = G t := fun t => by
    rw [split]; simp only [W_eq, G]; rw [D0, D1, D2, D3]; congr 1
    exact sum_congr rfl fun i hi => by rw [Di t i hi]
  have x0 : ⟪s 0, A s 0⟫_ℝ = D s 0 := by rw [A_zero]; rfl
  have x1 : ⟪s 1, B s 0⟫_ℝ = D s 1 := by rw [b0]; rfl
  have x2 : ⟪A s 0, s 4⟫_ℝ = D s 2 := by rw [A_zero]; rfl
  have x3 : ⟪B s 0, s 5⟫_ℝ = D s 3 := by rw [b0]; rfl
  have G0 : ∑ i ∈ range m, W s i = G 0 := by rw [split]; simp only [W_eq, G]; rw [x0, x1, x2, x3]
  have P0 : ∀ t, ∏ i ∈ range m, D (moved m s t) i = ⟪s 0, A s t⟫_ℝ * ⟪s 1, B s t⟫_ℝ * ⟪A s t, s 4⟫_ℝ * ⟪B s t, s 5⟫_ℝ * ∏ i ∈ range (m - 4), D s (i + 4) := fun t => by
    rw [splitp, D0, D1, D2, D3]; congr 1
    exact prod_congr rfl fun i hi => Di t i hi
  have Pc : ContinuousAt (fun t => ⟪s 0, A s t⟫_ℝ * ⟪s 1, B s t⟫_ℝ * ⟪A s t, s 4⟫_ℝ * ⟪B s t, s 5⟫_ℝ * ∏ i ∈ range (m - 4), D s (i + 4)) 0 :=
    (((d0.continuousAt.mul d1.continuousAt).mul d2.continuousAt).mul d3.continuousAt).mul continuousAt_const
  have Pn : ⟪s 0, A s 0⟫_ℝ * ⟪s 1, B s 0⟫_ℝ * ⟪A s 0, s 4⟫_ℝ * ⟪B s 0, s 5⟫_ℝ * ∏ i ∈ range (m - 4), D s (i + 4) < 0 := by
    rw [x0, x1, x2, x3, ← splitp]; exact h.neg
  have lm : IsLocalMin G 0 := by
    filter_upwards [ev, Pc.eventually_lt continuousAt_const Pn] with t ht hp
    rw [← G0, ← hG]
    exact h.least _ (moved_seq hs m5 ht) (by rw [P0]; exact hp.le)
  have e0 := acos_abs_deriv d0 (by rw [x0]; exact hD 0) (hN 0) (by rw [x0]; exact hs.sq_add 0)
  have e1 := acos_abs_deriv d1 (by rw [x1]; exact hD 1) (hN 1) (by rw [x1]; exact hs.sq_add 1)
  have e2 := acos_abs_deriv d2 (by rw [x2]; exact hD 2) (hN 2) (by rw [x2]; exact hs.sq_add 2)
  have e3 := acos_abs_deriv d3 (by rw [x3]; exact hD 3) (hN 3) (by rw [x3]; exact hs.sq_add 3)
  have dG := (((e0.add e1).add e2).add e3).add_const (∑ i ∈ range (m - 4), W s (i + 4))
  have z := IsLocalMin.hasDerivAt_eq_zero (f := G) lm dG
  rw [x0, x1, x2, x3] at z
  -- signs
  have E0 := sg_sq (hD 0); have E1 := sg_sq (hD 1); have E2 := sg_sq (hD 2)
  have n1 := sg_sq (hN 1); have n2 := sg_sq (hN 2)
  have a1 := sg_mul_abs (hD 1); have a2 := sg_mul_abs (hD 2)
  have m1 := sg_mul_abs (hN 1); have m2 := sg_mul_abs (hN 2)
  have p1 := (abs_pos.2 (hN 1)).ne'; have p2 := (abs_pos.2 (hN 2)).ne'
  have i2 : (N s 2)⁻¹ = sg (N s 2) * |N s 2|⁻¹ := by
    have := hN 2
    rw [sg]; field_simp; rw [sq_abs]
  have z' : sg (D s 0) * sg (N s 0) + sg (D s 1) * (sg (N s 2) * |N s 2|⁻¹ * (D s 2 * |N s 1|)) - sg (D s 2) * (D s 1 * sg (N s 2))
      - sg (D s 3) * (sg (N s 2) * |N s 2|⁻¹ * (N s 1 * sg (N s 3))) = 0 := by
    have q : N s 1 ^ 2 / |N s 1| = |N s 1| := by rw [← sq_abs]; field_simp
    rw [i2] at z
    simp only [sg] at z ⊢
    rw [← q]
    linear_combination -z
  simp only [kap, zero_add, Nat.reduceAdd]
  have z2 : sg (D s 0) * sg (N s 0) * |N s 2| + sg (D s 1) * (sg (N s 2) * (D s 2 * |N s 1|)) - sg (D s 2) * (D s 1 * sg (N s 2)) * |N s 2|
      - sg (D s 3) * (sg (N s 2) * (N s 1 * sg (N s 3))) = 0 := by
    field_simp at z'; linear_combination z'
  rcases sg_pm (hD 1) with u1 | u1 <;> rcases sg_pm (hD 2) with u2 | u2 <;> rcases sg_pm (hN 2) with w2 | w2 <;>
    rw [u1] at z2 a1 ⊢ <;> rw [u2] at z2 a2 ⊢ <;> rw [w2] at z2 ⊢
  · linear_combination z2 + |N s 1| * a2 - |N s 2| * a1 - sg (D s 3) * sg (N s 3) * m1
  · linear_combination -z2 + |N s 1| * a2 - |N s 2| * a1 - sg (D s 3) * sg (N s 3) * m1
  · linear_combination -z2 - |N s 1| * a2 - |N s 2| * a1 + sg (D s 3) * sg (N s 3) * m1
  · linear_combination z2 - |N s 1| * a2 - |N s 2| * a1 + sg (D s 3) * sg (N s 3) * m1
  · linear_combination -z2 + |N s 1| * a2 + |N s 2| * a1 + sg (D s 3) * sg (N s 3) * m1
  · linear_combination z2 + |N s 1| * a2 + |N s 2| * a1 + sg (D s 3) * sg (N s 3) * m1
  · linear_combination z2 - |N s 1| * a2 + |N s 2| * a1 - sg (D s 3) * sg (N s 3) * m1
  · linear_combination -z2 - |N s 1| * a2 + |N s 2| * a1 - sg (D s 3) * sg (N s 3) * m1

lemma kap_pm (hD : ∀ i, D s i ≠ 0) (hN : ∀ i, N s i ≠ 0) (i : ℕ) : kap s i = 1 ∨ kap s i = -1 := by
  unfold kap
  rcases sg_pm (hD i) with a | a <;> rcases sg_pm (hD (i + 1)) with b | b <;> rcases sg_pm (hD (i + 2)) with c | c <;>
    rcases sg_pm (hN i) with d | d <;> rcases sg_pm (hN (i + 2)) with e | e <;> rw [a, b, c, d, e] <;> norm_num

/-- Neighbouring turns are equal and go round in the same pattern. -/
lemma Least.step (h : Least m s) (m5 : 5 ≤ m) (hN : ∀ i, N s i ≠ 0) (i : ℕ) :
    kap s i = kap s (i + 1) ∧ |D s (i + 1)| = |D s (i + 2)| := by
  have hD := h.ne (by omega)
  have e := stationary (h.shift i) m5 (fun j => by rw [N_shift]; exact hN _)
  have ks : ∀ j, kap (fun a => s (a + i)) j = kap s (i + j) := fun j => by
    simp only [kap, D_shift, N_shift]; rw [show j + i = i + j by ring, show j + 1 + i = i + j + 1 by ring, show j + 2 + i = i + j + 2 by ring]
  rw [ks, ks, D_shift, D_shift, N_shift, N_shift, add_comm 1 i, add_comm 2 i, add_zero] at e
  have q1 := h.seq.sq_add (i + 1); have q2 := h.seq.sq_add (i + 2)
  rw [← sq_abs (D s _), ← sq_abs (N s _)] at q1 q2
  have n1 := abs_pos.2 (hN (i + 1)); have n2 := abs_pos.2 (hN (i + 2))
  have d1 := abs_pos.2 (hD (i + 1)); have d2 := abs_pos.2 (hD (i + 2))
  generalize |D s (i + 1)| = p at *
  generalize |D s (i + 2)| = q at *
  generalize |N s (i + 1)| = x at *
  generalize |N s (i + 2)| = y at *
  have p1 : p < 1 := by nlinarith
  have r1 : q < 1 := by nlinarith
  rcases kap_pm hD hN i with a | a <;> rcases kap_pm hD hN (i + 1) with b | b <;> rw [a, b] at e ⊢
  · refine ⟨rfl, ?_⟩
    have k : y * (1 - p) = x * (1 - q) := by linarith
    have k2 : (1 - q ^ 2) * (1 - p) ^ 2 = (1 - p ^ 2) * (1 - q) ^ 2 := by
      have := congrArg (· ^ 2) k; simp only [mul_pow] at this
      rw [show 1 - q ^ 2 = y ^ 2 by linarith, show 1 - p ^ 2 = x ^ 2 by linarith]; exact this
    have k3 : (1 - p) * (1 - q) * (2 * (q - p)) = 0 := by linear_combination k2
    have : (1 - p) * (1 - q) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
    have := (mul_eq_zero.1 k3).resolve_left this
    linarith
  · exfalso; nlinarith [mul_pos n2 (sub_pos.2 p1), mul_pos n1 d2]
  · exfalso; nlinarith [mul_pos n1 (sub_pos.2 r1), mul_pos n2 d1]
  · refine ⟨rfl, ?_⟩
    have k : y * (1 + p) = x * (1 + q) := by linarith
    have k2 : (1 - q ^ 2) * (1 + p) ^ 2 = (1 - p ^ 2) * (1 + q) ^ 2 := by
      have := congrArg (· ^ 2) k; simp only [mul_pow] at this
      rw [show 1 - q ^ 2 = y ^ 2 by linarith, show 1 - p ^ 2 = x ^ 2 by linarith]; exact this
    have k3 : (1 + p) * (1 + q) * (2 * (p - q)) = 0 := by linear_combination k2
    have : (1 + p) * (1 + q) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
    have := (mul_eq_zero.1 k3).resolve_left this
    linarith

/-- **A ring of least total turn with negative product, no turn 0 and no turn 90 degrees, costs more than 270 degrees.** -/
theorem Least.bound (h : Least m s) (hm : Odd m) (m5 : 5 ≤ m) (hN : ∀ i, N s i ≠ 0) : 3 * π / 2 < ∑ i ∈ range m, W s i := by
  have hs := h.seq
  have hD := h.ne (by omega)
  have K : ∀ i, kap s i = kap s 0 := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [← (h.step m5 hN i).1, ih]
  have C' : ∀ i, |D s (i + 1)| = |D s 1| := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [← (h.step m5 hN i).2, ih]
  have C : ∀ i, |D s i| = |D s 1| := fun i => by
    rcases i with _ | i
    · rw [← hs.D_per 0, show 0 + m = m - 1 + 1 by omega]; exact C' _
    · exact C' i
  have per1 : ∀ i, sg (D s (i + m)) = sg (D s i) := fun i => by rw [hs.D_per]
  have per2 : ∀ i, sg (N s (i + m)) = sg (N s i) := fun i => by rw [hs.N_per]
  have Pe : ∏ i ∈ range m, sg (D s i) = -1 := by
    simp only [sg]; rw [prod_div_distrib, ← abs_prod, abs_of_neg h.neg, div_neg, div_self h.neg.ne]
  have Pn : (∏ i ∈ range m, sg (N s i)) * (∏ i ∈ range m, sg (N s i)) = 1 := by
    rw [← prod_mul_distrib]; exact prod_eq_one fun i _ => sg_sq (hN i)
  have Pk : ∏ i ∈ range m, kap s i = -1 := by
    simp only [kap, prod_mul_distrib]
    have A1 : ∏ i ∈ range m, sg (D s (i + 1)) = _ := prod_shift (f := fun i => sg (D s i)) per1 1
    have A2 : ∏ i ∈ range m, sg (D s (i + 2)) = _ := prod_shift (f := fun i => sg (D s i)) per1 2
    have A3 : ∏ i ∈ range m, sg (N s (i + 2)) = _ := prod_shift (f := fun i => sg (N s i)) per2 2
    rw [A1, A2, A3, Pe]; linear_combination -Pn
  -- the pattern: kap = -1
  have k0 : ∀ i, kap s i = -1 := fun i => by
    rcases kap_pm hD hN 0 with a | a
    · rw [prod_congr rfl fun i _ => (K i).trans a] at Pk; norm_num at Pk
    · exact (K i).trans a
  -- signs that make the ring regular
  let t : ℕ → ℝ := fun i => -(sg (D s (i + (m - 1))) * sg (N s (i + (m - 1))))
  have t1 : ∀ i, t (i + 1) = -(sg (D s i) * sg (N s i)) := fun i => by
    simp only [t]; rw [show i + 1 + (m - 1) = i + m by omega, per1, per2]
  have tper : ∀ i, t (i + m) = t i := fun i => by
    simp only [t]; rw [show i + m + (m - 1) = i + (m - 1) + m by ring, per1, per2]
  have tpm : ∀ i, t i = 1 ∨ t i = -1 := fun i => by
    simp only [t]
    rcases sg_pm (hD (i + (m - 1))) with a | a <;> rcases sg_pm (hN (i + (m - 1))) with b | b <;> rw [a, b] <;> norm_num
  have all : ∀ {p : ℕ → Prop}, (∀ i, p (i + m) ↔ p i) → (∀ i, p (i + 1)) → ∀ i, p i := fun {p} a b i => by
    rcases i with _ | i
    · rw [← a 0, show 0 + m = m - 1 + 1 by omega]; exact b _
    · exact b i
  have tt : ∀ i, t i * t (i + 2) = -sg (D s i) := by
    refine all (fun i => by rw [tper, show i + m + 2 = i + 2 + m by ring, tper, per1]) fun i => ?_
    rw [t1, show i + 1 + 2 = i + 2 + 1 by ring, t1]
    have := k0 i
    simp only [kap] at this
    have q := sg_sq (hD (i + 1))
    linear_combination (sg (D s (i + 1))) * this - sg (D s i) * sg (D s (i + 2)) * sg (N s i) * sg (N s (i + 2)) * q
  have hw : Seq m (fun i => t i • s i) := ⟨fun i => by rw [tper, hs.per], fun i => norm_sign (tpm i) (hs.unit i), fun i => by
    rw [real_inner_smul_left, real_inner_smul_right, hs.orth]; ring⟩
  have c0 := abs_pos.2 (hD 1)
  have q := hs.sq_add 1
  have n0 := abs_pos.2 (hN 1)
  have Ne : ∀ i, |N s i| = |N s 1| := fun i => by
    have a := hs.sq_add i
    rw [← sq_abs (D s i), C i, sq_abs, ← q] at a
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith)
  have R := regular_bound hw hm n0 c0 (by rw [← sq_lt_one_iff₀ (abs_nonneg _), sq_abs]; have : 0 < N s 1 ^ 2 := by { have := hN 1; positivity }; linarith) (fun i => ?_) (fun i => ?_)
  · have : ∑ i ∈ range m, W s i = m * arccos |D s 1| := by
      rw [sum_congr rfl fun i _ => by rw [W_eq, C i], sum_const, card_range, nsmul_eq_mul]
    rw [this]; exact R
  · simp only [D]; rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, tt, neg_mul]
    change -(sg (D s i) * D s i) = _
    rw [sg_mul_self (hD i), C i]; rfl
  · have : N (fun i => t i • s i) i = t i * t (i + 2) * t (i + 1) * N s i := by
      simp only [N, det_coord, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, tt, t1, ← Ne i, ← sg_mul_self (hN i)]
    linear_combination sg (N s i) * N s i * sg_sq (hD i)

end OddRings
