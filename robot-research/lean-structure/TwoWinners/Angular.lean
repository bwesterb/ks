import TwoWinners.Gap
import TwoWinners.Lost
import TwoWinners.Final
import TwoWinners.Split

/-! # The angular theorem -/

open MeasureTheory Set
open scoped InnerProductSpace
open TriangleRules (E)

namespace TwoWinners

open Polygon (Frame sg inner_self_one)
open StarBases (sh sh_mono sh_nonneg)
open WeightedWinners (One)
open PatternRule (dir dir_real)

/-! ### Normal form -/

/-- `a` beats its mates at the angles `θ` and `θ + π/2` from `b`. -/
def WA (a b c : E) (θ : ℝ) : Set E :=
  {p | (⟪p, b⟫_ℝ * Real.cos θ + ⟪p, c⟫_ℝ * Real.sin θ) ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
    (⟪p, b⟫_ℝ * Real.sin θ - ⟪p, c⟫_ℝ * Real.cos θ) ^ 2 < ⟪p, a⟫_ℝ ^ 2}

theorem inner_frame {a b c m : E} (F : Frame a b c) (am : ⟪a, m⟫_ℝ = 0) (p : E) :
    ⟪p, m⟫_ℝ = ⟪p, b⟫_ℝ * ⟪b, m⟫_ℝ + ⟪p, c⟫_ℝ * ⟪c, m⟫_ℝ := by
  have e : m = ⟪b, m⟫_ℝ • b + ⟪c, m⟫_ℝ • c := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, F.norm_sq]
    have bb := inner_self_one F.nb
    have cc := inner_self_one F.nc
    have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.ab
    have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.ac
    have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.bc
    have ma : ⟪m, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact am
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, bb, cc, ba, ca, cb, F.bc, ma,
      real_inner_comm m]
    ring
  conv_lhs => rw [e]
  rw [inner_add_right, inner_smul_right, inner_smul_right]; ring

theorem square_two {M M' N N' : ℝ} (eN : N ^ 2 = M' ^ 2) (eN' : N' ^ 2 = M ^ 2) (mn : 0 = M * N + M' * N') :
    N * N' = -(M * M') := by
  have h : (N * N' + M * M') ^ 2 = 0 := by
    linear_combination N' ^ 2 * eN + M' ^ 2 * eN' - 2 * M' * N' * mn - 2 * M' ^ 2 * eN'
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h]

theorem normal_aux {a m n b c : E} (h : Frame a m n) (F : Frame a b c) (h0 : 0 ≤ ⟪b, m⟫_ℝ * ⟪c, m⟫_ℝ) :
    ∃ d, |d| ≤ Real.pi / 4 ∧ Win a m n = WA a b c (Real.pi / 4 + d) ∧
      (1 - 2 * ⟪b, m⟫_ℝ ^ 2) ^ 2 = Real.sin (2 * d) ^ 2 ∧ dir.real (One a m n b 1) ≤ A0 - gg * d ^ 2 := by
  have hπ := Real.pi_pos
  have im := inner_frame F h.ab
  have iN := inner_frame F h.ac
  obtain ⟨eb, sb⟩ := in_frame h F.nb F.ab
  have one1 := one_end h (r := 1) one_pos sb
  rw [← eb] at one1
  have mm := im m; rw [inner_self_one h.nb, real_inner_comm, real_inner_comm c m] at mm
  have nn := iN n; rw [inner_self_one h.nc, real_inner_comm, real_inner_comm c n] at nn
  have mn := iN m; rw [h.bc, real_inner_comm, real_inner_comm c m] at mn
  generalize ⟪b, m⟫_ℝ = M at *
  generalize ⟪c, m⟫_ℝ = M' at *
  generalize ⟪b, n⟫_ℝ = N at *
  generalize ⟪c, n⟫_ℝ = N' at *
  have eN : N ^ 2 = M' ^ 2 := by linarith
  have eN' : N' ^ 2 = M ^ 2 := by linarith
  set θ := Real.arccos |M| with hθ
  have M1 : |M| ≤ 1 := by rw [← sq_le_one_iff₀ (abs_nonneg M), sq_abs]; nlinarith [sq_nonneg N]
  have ct : Real.cos θ = |M| := Real.cos_arccos (by linarith [abs_nonneg M]) M1
  have st : Real.sin θ = |M'| := by
    rw [hθ, Real.sin_arccos, sq_abs, ← Real.sqrt_sq_eq_abs]; congr 1; linarith
  have θ0 : 0 ≤ θ := Real.arccos_nonneg _
  have θ1 : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 (abs_nonneg M)
  have cs : |M| * |M'| = M * M' := by rw [← abs_mul, abs_of_nonneg h0]
  have c2 := sq_abs M
  have s2 := sq_abs M'
  have dθ : Real.pi / 4 + (θ - Real.pi / 4) = θ := by ring
  have dl : |θ - Real.pi / 4| ≤ Real.pi / 4 := by rw [abs_le]; constructor <;> linarith
  refine ⟨θ - Real.pi / 4, dl, ?_, ?_, ?_⟩
  · rw [dθ]; ext p
    simp only [Win, WA, mem_ofPred_eq]
    rw [im p, iN p, ct, st]
    have e1 : (⟪p, b⟫_ℝ * M + ⟪p, c⟫_ℝ * M') ^ 2 = (⟪p, b⟫_ℝ * |M| + ⟪p, c⟫_ℝ * |M'|) ^ 2 := by
      linear_combination (-⟪p, b⟫_ℝ ^ 2) * c2 - ⟪p, c⟫_ℝ ^ 2 * s2 - 2 * ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ * cs
    have e2 : (⟪p, b⟫_ℝ * N + ⟪p, c⟫_ℝ * N') ^ 2 = (⟪p, b⟫_ℝ * |M'| - ⟪p, c⟫_ℝ * |M|) ^ 2 := by
      linear_combination (-⟪p, b⟫_ℝ ^ 2) * s2 - ⟪p, c⟫_ℝ ^ 2 * c2 + 2 * ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ * cs +
        ⟪p, b⟫_ℝ ^ 2 * eN + ⟪p, c⟫_ℝ ^ 2 * eN' + 2 * ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ * square_two eN eN' mn
    rw [e1, e2]
  · rw [show 2 * (θ - Real.pi / 4) = 2 * θ - Real.pi / 2 by ring, Real.sin_sub_pi_div_two, Real.cos_two_mul, ct, c2]
    ring
  · refine one1.trans (le_trans (le_of_eq ?_) (end_le dl))
    have : |N| = |M'| := by rw [← Real.sqrt_sq_eq_abs, eN, Real.sqrt_sq_eq_abs]
    rw [dθ, ct, st, abs_abs, abs_abs, this]

theorem normal {a m n b c : E} (h : Frame a m n) (F : Frame a b c) :
    ∃ d, |d| ≤ Real.pi / 4 ∧ Win a m n = WA a b c (Real.pi / 4 + d) ∧
      (1 - 2 * ⟪b, m⟫_ℝ ^ 2) ^ 2 = Real.sin (2 * d) ^ 2 ∧ dir.real (One a m n b 1) ≤ A0 - gg * d ^ 2 := by
  rcases le_total 0 (⟪b, m⟫_ℝ * ⟪c, m⟫_ℝ) with h0 | h0
  · exact normal_aux h F h0
  · have nm : ⟪n, m⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
    have h' : Frame a n m := ⟨h.na, h.nc, h.nb, h.ac, h.ab, nm⟩
    have mn := inner_frame F h.ac m
    rw [h.bc, real_inner_comm, real_inner_comm c m] at mn
    obtain ⟨-, sb⟩ := in_frame h F.nb F.ab
    have mm := inner_frame F h.ab m
    rw [inner_self_one h.nb, real_inner_comm, real_inner_comm c m] at mm
    have nn := inner_frame F h.ac n
    rw [inner_self_one h.nc, real_inner_comm, real_inner_comm c n] at nn
    have pr := square_two (M := ⟪b, m⟫_ℝ) (M' := ⟪c, m⟫_ℝ) (N := ⟪b, n⟫_ℝ) (N' := ⟪c, n⟫_ℝ)
      (by linarith) (by linarith) mn
    obtain ⟨d, d1, d2, d3, d4⟩ := normal_aux h' F (by linarith)
    refine ⟨d, d1, ?_, ?_, ?_⟩
    · rw [← d2]; ext p; exact and_comm
    · rw [← d3, show ⟪b, m⟫_ℝ ^ 2 = 1 - ⟪b, n⟫_ℝ ^ 2 by linarith]; ring
    · refine le_trans (le_of_eq ?_) d4
      congr 1; ext p; simp only [WeightedWinners.One, mem_ofPred_eq]; tauto

theorem half_tan {d : ℝ} (hd : |d| ≤ Real.pi / 4) : Half (Real.pi / 4 + d) (Real.tan (d / 2)) := by
  have hπ := Real.pi_pos
  have h := abs_le.1 hd
  have c0 : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sq := Real.sin_sq_add_cos_sq (d / 2)
  have r := q2
  have e1 : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by rw [← Real.sin_two_mul]; ring_nf
  have e2 : Real.cos d = 2 * Real.cos (d / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  have t : Real.tan (d / 2) * Real.cos (d / 2) = Real.sin (d / 2) := Real.tan_mul_cos c0.ne'
  have S : rS (Real.tan (d / 2)) * Real.cos (d / 2) ^ 2 = 1 := by
    unfold rS
    linear_combination sq + (Real.tan (d / 2) * Real.cos (d / 2) + Real.sin (d / 2)) * t
  have E1 : rE (Real.tan (d / 2)) * Real.cos (d / 2) ^ 2 = Real.cos d + Real.sin d := by
    rw [e1, e2, ← t]; unfold rE
    have := sq; rw [← t] at this; linear_combination -this
  have C1 : rC (Real.tan (d / 2)) * Real.cos (d / 2) ^ 2 = Real.cos d - Real.sin d := by
    rw [e1, e2, ← t]; unfold rC
    have := sq; rw [← t] at this; linear_combination -this
  have c2 : Real.cos (d / 2) ^ 2 ≠ 0 := by positivity
  have S1 : √2 * rS (Real.tan (d / 2)) * Real.sin (Real.pi / 4 + d) = rE (Real.tan (d / 2)) := by
    refine mul_right_cancel₀ c2 ?_
    rw [E1, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    linear_combination √2 * (√2 / 2 * Real.cos d + √2 / 2 * Real.sin d) * S + (Real.cos d + Real.sin d) / 2 * r
  have S2 : √2 * rS (Real.tan (d / 2)) * Real.cos (Real.pi / 4 + d) = rC (Real.tan (d / 2)) := by
    refine mul_right_cancel₀ c2 ?_
    rw [C1, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    linear_combination √2 * (√2 / 2 * Real.cos d - √2 / 2 * Real.sin d) * S + (Real.cos d - Real.sin d) / 2 * r
  have w : 0 < √2 * rS (Real.tan (d / 2)) := mul_pos (by positivity) (rS_pos _)
  have p1 : 0 ≤ rE (Real.tan (d / 2)) := by
    rw [← S1]; exact mul_nonneg w.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have p2 : 0 ≤ rC (Real.tan (d / 2)) := by
    rw [← S2]; exact mul_nonneg w.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  unfold rE at p1; unfold rC at p2
  have g1 := q_gt
  exact ⟨S1, S2, by nlinarith, by nlinarith⟩

/-! ### The eight octants -/

/-- The loss in one octant. -/
def Piece (a b c : E) (θ φ s t : ℝ) : Set E := {p | t ≤ s ∧ p ∈ Lost a b c θ φ ∨ s < t ∧ p ∈ Lost b a c φ θ}

/-- Its lower bound. -/
noncomputable def vv (s t : ℝ) : ℝ := (s - t) ^ 2 * pc (max s t) (min s t) / (2 * (Real.pi * rm ^ 3))

theorem piece_ge {a b c : E} (F : Frame a b c) {θ φ s t : ℝ} (hθ : Half θ s) (hφ : Half φ t) :
    vv s t ≤ sh (Piece a b c θ φ s t) := by
  rcases le_or_gt t s with h | h
  · rw [vv, max_eq_left h, min_eq_right h]
    exact (lost_ge F hθ hφ h).trans (sh_mono fun p hp => Or.inl ⟨h, hp⟩)
  · have F' : Frame b a c := ⟨F.nb, F.na, F.nc, by rw [real_inner_comm]; exact F.ab, F.bc, F.ac⟩
    rw [vv, max_eq_right h.le, min_eq_left h.le, show (s - t) ^ 2 = (t - s) ^ 2 by ring]
    exact (lost_ge F' hφ hθ h.le).trans (sh_mono fun p hp => Or.inr ⟨h, hp⟩)

theorem measurable_Lost (a b c : E) (θ φ : ℝ) : MeasurableSet (Lost a b c θ φ) := by
  unfold Lost
  simp only [ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem measurable_Piece (a b c : E) (θ φ s t : ℝ) : MeasurableSet (Piece a b c θ φ s t) := by
  have : Piece a b c θ φ s t = ({p | t ≤ s} ∩ Lost a b c θ φ) ∪ ({p | s < t} ∩ Lost b a c φ θ) := rfl
  rw [this]
  exact ((MeasurableSet.const _).inter (measurable_Lost _ _ _ _ _)).union
    ((MeasurableSet.const _).inter (measurable_Lost _ _ _ _ _))

/-- One of the two rays wins and is weaker than the other, which does not win. -/
def JJ (a b c : E) (θ φ : ℝ) : Set E :=
  {p | (⟪p, a⟫_ℝ ^ 2 < ⟪p, b⟫_ℝ ^ 2 ∧ p ∈ WA a b c θ ∧ p ∉ WA b a c φ) ∨
    (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ p ∈ WA b a c φ ∧ p ∉ WA a b c θ)}

theorem lost_sub {a b c : E} {θ φ : ℝ} (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ) {p : E} (h : p ∈ Lost a b c θ φ) :
    ⟪p, a⟫_ℝ ^ 2 < ⟪p, b⟫_ℝ ^ 2 ∧ p ∈ WA a b c θ ∧ p ∉ WA b a c φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨pow_lt_pow_left₀ h4 h1.le two_ne_zero, ⟨?_, ?_⟩, fun h => ?_⟩
  · exact pow_lt_pow_left₀ h5 (add_nonneg (mul_nonneg h2.le hc) (mul_nonneg h3.le hs)) two_ne_zero
  · exact sq_lt_sq.2 (by rw [abs_of_pos h1]; exact abs_lt.2 ⟨by linarith, h6⟩)
  · have h9 := h.1
    have := pow_lt_pow_left₀ h8 h2.le two_ne_zero
    linarith

theorem piece_sub {a b c : E} {θ φ s t : ℝ} (hθ : Half θ s) (hφ : Half φ t) :
    Piece a b c θ φ s t ⊆ JJ a b c θ φ := by
  have key : ∀ {θ s : ℝ}, Half θ s → 0 ≤ Real.cos θ ∧ 0 ≤ Real.sin θ := by
    intro θ s h
    have w : 0 < √2 * rS s := mul_pos (by positivity) (rS_pos _)
    have h1 := rE_nonneg h.low h.up; have h2 := rC_nonneg h.low h.up
    rw [← h.sin] at h1; rw [← h.cos] at h2
    exact ⟨nonneg_of_mul_nonneg_right h2 w, nonneg_of_mul_nonneg_right h1 w⟩
  rintro p (⟨-, h⟩ | ⟨-, h⟩)
  · exact Or.inl (lost_sub (key hθ).1 (key hθ).2 h)
  · exact Or.inr (lost_sub (key hφ).1 (key hφ).2 h)

theorem WA_sign (a b c : E) (d : ℝ) (i j k : Bool) :
    WA (sg i • a) (sg j • b) (sg k • c) (Real.pi / 4 + sg j * sg k * d) = WA a b c (Real.pi / 4 + d) := by
  have e1 : Real.cos (Real.pi / 4 - d) = Real.sin (Real.pi / 4 + d) := by rw [← Real.cos_pi_div_two_sub]; ring_nf
  have e2 : Real.sin (Real.pi / 4 - d) = Real.cos (Real.pi / 4 + d) := by rw [← Real.sin_pi_div_two_sub]; ring_nf
  ext p
  simp only [WA, mem_ofPred_eq, inner_smul_right]
  have si : ∀ x : ℝ, (sg i * x) ^ 2 = x ^ 2 := by intro x; cases i <;> simp [sg]
  rw [si]
  cases j <;> cases k <;> simp only [sg, ite_true, ite_false, Bool.false_eq_true, one_mul, neg_mul, mul_one, neg_neg,
    mul_neg, ← sub_eq_add_neg, e1, e2]
  · have r1 : ∀ x y : ℝ, (-x - y) ^ 2 = (x + y) ^ 2 := fun x y => by ring
    have r2 : ∀ x y : ℝ, (-x + y) ^ 2 = (x - y) ^ 2 := fun x y => by ring
    simp only [r1, r2, sub_neg_eq_add]
  · have r1 : ∀ x y : ℝ, (-x - y) ^ 2 = (x + y) ^ 2 := fun x y => by ring
    have r2 : ∀ x y : ℝ, (-x + y) ^ 2 = (x - y) ^ 2 := fun x y => by ring
    simp only [r1, r2]; exact and_comm
  · simp only [sub_neg_eq_add]; exact and_comm

theorem JJ_sign (a b c : E) (d e : ℝ) (i j k : Bool) :
    JJ (sg i • a) (sg j • b) (sg k • c) (Real.pi / 4 + sg j * sg k * d) (Real.pi / 4 + sg i * sg k * e) =
      JJ a b c (Real.pi / 4 + d) (Real.pi / 4 + e) := by
  have si : ∀ (i : Bool) (x : ℝ), (sg i * x) ^ 2 = x ^ 2 := by intro i x; cases i <;> simp [sg]
  unfold JJ
  rw [WA_sign, WA_sign]
  simp only [inner_smul_right, si]

theorem frame_sign {a b c : E} (F : Frame a b c) (i j k : Bool) : Frame (sg i • a) (sg j • b) (sg k • c) := by
  have n : ∀ (i : Bool) (v : E), ‖v‖ = 1 → ‖sg i • v‖ = 1 := by
    intro i v h; rw [norm_smul, h]; cases i <;> simp [sg]
  constructor <;> first | exact n _ _ F.na | exact n _ _ F.nb | exact n _ _ F.nc |
    simp only [real_inner_smul_left, inner_smul_right, F.ab, F.ac, F.bc, mul_zero]

/-- The four kinds of octants together. -/
noncomputable def S4 (s t : ℝ) : ℝ := vv s t + vv (-s) t + vv s (-t) + vv (-s) (-t)

theorem JJ_ge {a b c : E} (F : Frame a b c) {d e : ℝ} (hd : |d| ≤ Real.pi / 4) (he : |e| ≤ Real.pi / 4) :
    2 * S4 (Real.tan (d / 2)) (Real.tan (e / 2)) ≤ dir.real (JJ a b c (Real.pi / 4 + d) (Real.pi / 4 + e)) := by
  let D : Bool × Bool × Bool → ℝ := fun q => sg q.2.1 * sg q.2.2 * d
  let G : Bool × Bool × Bool → ℝ := fun q => sg q.1 * sg q.2.2 * e
  have ab : ∀ (i j : Bool) (d : ℝ), |sg i * sg j * d| = |d| := by
    intro i j d; cases i <;> cases j <;> simp [sg]
  have hD : ∀ q, Half (Real.pi / 4 + D q) (Real.tan (D q / 2)) := fun q => half_tan (by simp only [D, ab]; exact hd)
  have hG : ∀ q, Half (Real.pi / 4 + G q) (Real.tan (G q / 2)) := fun q => half_tan (by simp only [G, ab]; exact he)
  let Q : Bool × Bool × Bool → Set E := fun q => Piece (sg q.1 • a) (sg q.2.1 • b) (sg q.2.2 • c)
    (Real.pi / 4 + D q) (Real.pi / 4 + G q) (Real.tan (D q / 2)) (Real.tan (G q / 2))
  have pos : ∀ q, ∀ p ∈ Q q, 0 < sg q.1 * ⟪p, a⟫_ℝ ∧ 0 < sg q.2.1 * ⟪p, b⟫_ℝ ∧ 0 < sg q.2.2 * ⟪p, c⟫_ℝ := by
    rintro q p (⟨-, h⟩ | ⟨-, h⟩)
    · have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2.1
      rw [inner_smul_right] at h1 h2 h3; exact ⟨h1, h2, h3⟩
    · have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2.1
      rw [inner_smul_right] at h1 h2 h3; exact ⟨h2, h1, h3⟩
  have uniq : ∀ (i j : Bool) (x : ℝ), 0 < sg i * x → 0 < sg j * x → i = j := by
    intro i j x h1 h2; cases i <;> cases j <;> simp [sg] at h1 h2 ⊢ <;> linarith
  have dis : (↑(Finset.univ : Finset (Bool × Bool × Bool)) : Set (Bool × Bool × Bool)).PairwiseDisjoint Q := by
    intro q _ q' _ hne
    refine disjoint_left.2 fun p h h' => hne ?_
    obtain ⟨h1, h2, h3⟩ := pos q p h
    obtain ⟨k1, k2, k3⟩ := pos q' p h'
    exact Prod.ext (uniq _ _ _ h1 k1) (Prod.ext (uniq _ _ _ h2 k2) (uniq _ _ _ h3 k3))
  have sub : (⋃ q ∈ (Finset.univ : Finset (Bool × Bool × Bool)), Q q) ⊆ JJ a b c (Real.pi / 4 + d) (Real.pi / 4 + e) := by
    refine iUnion₂_subset fun q _ p hp => ?_
    rw [← JJ_sign a b c d e q.1 q.2.1 q.2.2]
    exact piece_sub (hD q) (hG q) hp
  refine le_trans ?_ (measureReal_mono sub)
  rw [measureReal_biUnion_finset dis fun q _ => measurable_Piece _ _ _ _ _ _ _]
  refine le_trans ?_ (Finset.sum_le_sum fun q _ => (dir_real (Q q)).symm ▸ piece_ge (frame_sign F _ _ _) (hD q) (hG q))
  have tn : ∀ d : ℝ, Real.tan (-d / 2) = -Real.tan (d / 2) := fun d => by rw [neg_div, Real.tan_neg]
  simp only [D, G, Fintype.sum_prod_type, Fintype.sum_bool, sg, ite_true, ite_false, Bool.false_eq_true,
    one_mul, mul_one, neg_mul, mul_neg, neg_neg]
  simp only [tn]; unfold S4; linarith

theorem vv_comm_neg (s t : ℝ) : S4 s t = S4 |s| |t| := by
  rcases abs_choice s with h | h <;> rcases abs_choice t with h' | h' <;> rw [h, h'] <;> unfold S4 <;>
    simp only [neg_neg] <;> ring

theorem S4_ge {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (x1 : x ≤ √2 - 1) (y1 : y ≤ √2 - 1) :
    (hh x + hh y) / (2 * (Real.pi * rm ^ 3)) ≤ S4 x y := by
  have := rm_pos
  have := Real.pi_pos
  have main : ∀ x y, 0 ≤ y → y ≤ x → x ≤ √2 - 1 → (hh x + hh y) / (2 * (Real.pi * rm ^ 3)) ≤ S4 x y := by
    intro x y y0 h x1
    have e1 : max (-x) (-y) = -y := max_eq_right (by linarith)
    have e2 : min (-x) (-y) = -x := min_eq_left (by linarith)
    rw [S4, vv, vv, vv, vv, max_eq_left h, min_eq_right h, max_eq_right (by linarith : -x ≤ y),
      min_eq_left (by linarith : -x ≤ y), max_eq_left (by linarith : -y ≤ x), min_eq_right (by linarith : -y ≤ x), e1, e2,
      ← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ((four_losses y0 h x1).trans (le_of_eq ?_)) (by positivity)
    ring
  rcases le_total y x with h | h
  · exact main x y y0 h x1
  · have := main y x x0 h y1
    have e : S4 x y = S4 y x := by
      have v : ∀ s t, vv s t = vv t s := fun s t => by rw [vv, vv, max_comm, min_comm]; ring
      rw [S4, S4, v x, v (-x), v x, v (-x)]; ring
    rw [e, add_comm]; exact this

/-! ### The constants, and the end -/

theorem arctan_low {x : ℝ} (h : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.arctan x := by
  have m : MonotoneOn (fun x => Real.arctan x - (x - x ^ 3 / 3)) (Ici 0) := by
    have d : ∀ x : ℝ, HasDerivAt (fun x => Real.arctan x - (x - x ^ 3 / 3)) (1 / (1 + x ^ 2) - (1 - x ^ 2)) x := by
      intro x
      refine ((Real.hasDerivAt_arctan x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3))).congr_deriv ?_
      push_cast; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(d x).deriv, sub_nonneg, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x ^ 2)]
  have := m (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
  simp at this; linarith

theorem cos_eighth_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + √2) / 4 := by
  have := Real.cos_sq (Real.pi / 8)
  rw [this, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring

theorem sin_eighth : Real.sin (Real.pi / 8) = (√2 - 1) * Real.cos (Real.pi / 8) := by
  have hπ := Real.pi_pos
  have c0 : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e : 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = √2 / 2 := by
    rw [← Real.sin_two_mul, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  refine mul_right_cancel₀ c0.ne' ?_
  have := cos_eighth_sq
  linear_combination e / 2 - (√2 - 1) * this - q2 / 4

/-- `g = c u N`. -/
theorem gg_eq : gg = (3 * √2 - 4) / (Real.pi * rm ^ 3) := by
  have hπ := Real.pi_pos
  have c0 : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have g1 := q_gt; have g2 := q_lt
  have r0 := rm_pos
  set C := Real.cos (Real.pi / 8) with hC
  set R := √(1 + C ^ 2) with hR
  have R0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  have R2 : R ^ 2 = (6 + √2) / 4 := by rw [hR, Real.sq_sqrt (by positivity), cos_eighth_sq]; ring
  have cc : C ^ 2 = (2 + √2) / 4 := cos_eighth_sq
  have k : R = rm * C := by
    rw [← Real.sqrt_sq R0.le, ← Real.sqrt_sq (show 0 ≤ rm * C by positivity)]; congr 1
    rw [mul_pow, cc, R2, pow_two rm, rm_sq]; linear_combination q2 / 2
  rw [gg, ← hC, ← hR, sin_eighth, ← hC, k, div_eq_div_iff (by positivity) (by positivity)]
  have cc' : C ^ 3 = C * ((2 + √2) / 4) := by rw [← cc]; ring
  rw [mul_pow, cc']
  linear_combination (-(3 / 2) * C * (Real.pi * rm ^ 3)) * q2

/-- `4 K = c (1 + c) u N`. -/
theorem KK_eq : 4 * KK = (13 * √2 - 18) / (Real.pi * rm ^ 3) := by
  have hπ := Real.pi_pos
  have r0 := rm_pos
  have e : √(2 + uu ^ 2) = rm := by unfold rm uu; congr 1; linear_combination q2
  have e2 : ((1 + uu ^ 2) / 2) ^ 2 * uu = 10 * √2 - 14 := by
    have : (1 + uu ^ 2) / 2 = 2 - √2 := by unfold uu; linear_combination q2 / 2
    rw [this]; unfold uu; linear_combination (√2 - 5) * q2
  rw [KK, gg_eq, e, e2]; field_simp; ring

/-- The loss at one end pays for the turn at this end. -/
theorem end_pay {d : ℝ} (hd : |d| ≤ Real.pi / 4) :
    KK * Real.sin (2 * d) ^ 2 - gg * d ^ 2 ≤ hh |Real.tan (d / 2)| / (Real.pi * rm ^ 3) := by
  have hπ := Real.pi_pos
  have r0 := rm_pos
  have h := abs_le.1 hd
  have H := half_tan hd
  set x := |Real.tan (d / 2)| with hx
  have x0 : 0 ≤ x := abs_nonneg _
  have x1 : x ≤ √2 - 1 := abs_le.2 ⟨H.low, H.up⟩
  have c0 : 0 < Real.cos (d / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have x2 : Real.tan (d / 2) ^ 2 = x ^ 2 := (sq_abs _).symm
  have t : Real.tan (d / 2) * Real.cos (d / 2) = Real.sin (d / 2) := Real.tan_mul_cos c0.ne'
  have sq := Real.sin_sq_add_cos_sq (d / 2)
  have S : (1 + x ^ 2) * Real.cos (d / 2) ^ 2 = 1 := by
    rw [← x2]; linear_combination sq + (Real.tan (d / 2) * Real.cos (d / 2) + Real.sin (d / 2)) * t
  have hs : Real.sin (2 * d) ^ 2 = 16 * x ^ 2 * (1 - x ^ 2) ^ 2 / (1 + x ^ 2) ^ 4 := by
    have a1 : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by rw [← Real.sin_two_mul]; ring_nf
    have a2 : Real.cos d = 2 * Real.cos (d / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
    have a3 : Real.cos d = (1 - x ^ 2) * Real.cos (d / 2) ^ 2 := by rw [a2]; linear_combination S
    have a4 : Real.sin d ^ 2 = 4 * x ^ 2 * (Real.cos (d / 2) ^ 2) ^ 2 := by rw [a1, ← t, ← x2]; ring
    have a5 : Real.cos (d / 2) ^ 2 = 1 / (1 + x ^ 2) := by
      rw [eq_div_iff (by positivity)]; linear_combination S
    rw [Real.sin_two_mul, mul_pow, mul_pow, a4, a3, a5]; field_simp; ring
  have dl : 4 * x ^ 2 * (1 - x ^ 2 / 3) ^ 2 ≤ d ^ 2 := by
    have at' : Real.arctan x = |d| / 2 := by
      have : x = Real.tan (|d| / 2) := by
        rcases abs_choice d with h' | h'
        · have : 0 ≤ d := by rw [← h']; exact abs_nonneg _
          rw [h', hx, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith))]
        · have : 0 ≤ -d := by rw [← h']; exact abs_nonneg _
          rw [h', neg_div, Real.tan_neg, hx, abs_of_nonpos]
          have := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (x := -d / 2) (by linarith) (by linarith)
          rw [neg_div, Real.tan_neg] at this; linarith
      rw [this]; exact Real.arctan_tan (by linarith [abs_nonneg d]) (by linarith)
    have low := arctan_low x0
    rw [at'] at low
    have g2 := q_lt
    have xx : x ^ 2 ≤ 1 := by nlinarith
    have p0 : 0 ≤ x - x ^ 3 / 3 := by nlinarith [mul_nonneg x0 (show 0 ≤ 3 - x ^ 2 by linarith)]
    have := pow_le_pow_left₀ p0 low 2
    rw [div_pow, sq_abs] at this
    linarith [show (x - x ^ 3 / 3) ^ 2 = x ^ 2 * (1 - x ^ 2 / 3) ^ 2 by ring]
  have key := one_angle (X := x ^ 2) (sq_nonneg x) (pow_le_pow_left₀ x0 x1 2)
  have K4 := KK_eq
  have cu : 0 ≤ 3 * √2 - 4 := by linarith [q_gt]
  rw [hs, gg_eq, show KK = (13 * √2 - 18) / (Real.pi * rm ^ 3) / 4 by linarith]
  have w : 0 < Real.pi * rm ^ 3 := by positivity
  have e : (13 * √2 - 18) / (Real.pi * rm ^ 3) / 4 * (16 * x ^ 2 * (1 - x ^ 2) ^ 2 / (1 + x ^ 2) ^ 4) -
      (3 * √2 - 4) / (Real.pi * rm ^ 3) * d ^ 2 =
      (x ^ 2 * (4 * (13 * √2 - 18) * (1 - x ^ 2) ^ 2 / (1 + x ^ 2) ^ 4) - (3 * √2 - 4) * d ^ 2) / (Real.pi * rm ^ 3) := by
    field_simp; ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ w.le
  have k1 := mul_le_mul_of_nonneg_left key (sq_nonneg x)
  have k2 := mul_le_mul_of_nonneg_left dl cu
  unfold hh; linarith

/-- **The angular theorem (1) of 044.** -/
theorem angular : AngularTheorem := by
  intro a m n b m' n' h h' ab
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  obtain ⟨c, F0⟩ := Polygon.exists_third h.na h'.na ab
  have F : Frame a b c := ⟨F0.nb, F0.nc, F0.na, ab, by rw [real_inner_comm]; exact F0.ab,
    by rw [real_inner_comm]; exact F0.ac⟩
  have F' : Frame b a c := ⟨F.nb, F.na, F.nc, ba, F.bc, F.ac⟩
  obtain ⟨d, d1, d2, d3, d4⟩ := normal h F
  obtain ⟨e, e1, e2, e3, e4⟩ := normal h' F'
  let J := JJ a b c (Real.pi / 4 + d) (Real.pi / 4 + e)
  have mW : ∀ (a b c : E) (θ : ℝ), MeasurableSet (WA a b c θ) := by
    intro a b c θ; unfold WA; rw [ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))
  have mJ : MeasurableSet J := by
    have : J = ({p : E | ⟪p, a⟫_ℝ ^ 2 < ⟪p, b⟫_ℝ ^ 2} ∩ (WA a b c (Real.pi / 4 + d) \ WA b a c (Real.pi / 4 + e))) ∪
      ({p : E | ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} ∩ (WA b a c (Real.pi / 4 + e) \ WA a b c (Real.pi / 4 + d))) := rfl
    rw [this]
    exact ((measurableSet_lt (by fun_prop) (by fun_prop)).inter ((mW _ _ _ _).diff (mW _ _ _ _))).union
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter ((mW _ _ _ _).diff (mW _ _ _ _)))
  have sJ : J ⊆ One a m n b 1 ∪ One b m' n' a 1 := by
    rintro p (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩)
    · rw [← d2] at h2; exact Or.inl ⟨h2.1, h2.2, by rwa [one_pow, one_mul]⟩
    · rw [← e2] at h2; exact Or.inr ⟨h2.1, h2.2, by rwa [one_pow, one_mul]⟩
  have dJ : Disjoint J (Win a m n ∩ Win b m' n') := by
    rw [d2, e2]
    refine disjoint_left.2 ?_
    rintro p (⟨-, -, h1⟩ | ⟨-, -, h1⟩) ⟨h2, h3⟩
    · exact h1 h3
    · exact h1 h2
  have sp := split_price h.na h'.na ab mJ sJ dJ
  have low := JJ_ge F d1 e1
  rw [vv_comm_neg] at low
  have Hd := half_tan d1; have He := half_tan e1
  have s4 := S4_ge (abs_nonneg _) (abs_nonneg _) (abs_le.2 ⟨Hd.low, Hd.up⟩) (abs_le.2 ⟨He.low, He.up⟩)
  have p1 := end_pay d1; have p2 := end_pay e1
  have half : ∀ A : ℝ, 2 * (A / (2 * (Real.pi * rm ^ 3))) = A / (Real.pi * rm ^ 3) := by
    intro A; have := rm_pos; have := Real.pi_pos; field_simp
  have s5 := mul_le_mul_of_nonneg_left s4 (zero_le_two (α := ℝ))
  rw [half, add_div] at s5
  rw [d3, e3]
  linarith

end TwoWinners
