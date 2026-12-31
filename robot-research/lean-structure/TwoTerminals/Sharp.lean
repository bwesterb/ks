import TwoTerminals.Four
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# The bounds of 027f are attained

`Blk.not_extends`: every blocked configuration of unit vectors gives a list of bases, on the set of all lines of space, over which the two
rays do not extend.  `sharp_two`, `sharp_three`, `sharp_four`: configurations with `|cos| = 1/3, 1/√5, p₄`.
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (nn nn_norm nn_orth nn_sq)

namespace TwoTerminals

/-- All lines through the origin. -/
abbrev Line : Type := ℙ ℝ E

/-- A vector on each line. -/
noncomputable def vecOf (l : Line) : E := l.rep

theorem isRays_all : IsRays vecOf := by
  refine ⟨fun l => l.rep_nonzero, fun a b hab r hr => hab ?_⟩
  rw [← a.mk_rep, ← b.mk_rep, Projectivization.mk_eq_mk_iff']
  have r0 : r ≠ 0 := fun h => b.rep_nonzero (by have := hr; unfold vecOf at this; rw [this, h, zero_smul])
  exact ⟨r⁻¹, by have := hr; unfold vecOf at this; rw [this, smul_smul, inv_mul_cancel₀ r0, one_smul]⟩

theorem rep_mk (v : E) (hv : v ≠ 0) : ∃ r : ℝ, r ≠ 0 ∧ vecOf (Projectivization.mk ℝ v hv) = r • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  exact ⟨a, a.ne_zero, ha.symm⟩

theorem rep_orth {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) (h : ⟪v, w⟫_ℝ = 0) :
    ⟪vecOf (Projectivization.mk ℝ v hv), vecOf (Projectivization.mk ℝ w hw)⟫_ℝ = 0 := by
  obtain ⟨r, -, hr⟩ := rep_mk v hv
  obtain ⟨s, -, hs⟩ := rep_mk w hw
  rw [hr, hs, real_inner_smul_left, real_inner_smul_right, h]; ring

theorem ne_of_orth {a b : Line} (h : ⟪vecOf a, vecOf b⟫_ℝ = 0) : a ≠ b := by
  rintro rfl; exact a.rep_nonzero (inner_self_eq_zero.1 h)

theorem absCos_rep {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (v0 : v ≠ 0) (w0 : w ≠ 0) :
    absCos (vecOf (Projectivization.mk ℝ v v0)) (vecOf (Projectivization.mk ℝ w w0)) = |⟪v, w⟫_ℝ| := by
  obtain ⟨r, r0, hr⟩ := rep_mk v v0
  obtain ⟨s, s0, hs⟩ := rep_mk w w0
  rw [hr, hs, ← Real.sqrt_sq_eq_abs, absCos]
  congr 1
  unfold cosSq
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, hv, hw, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  field_simp

/-- **A blocked configuration is an obstruction.** -/
theorem Blk.not_extends {k : ℕ} {C : ℕ → ℕ → ℕ} {z : ℕ → ℕ → E} {u : ℕ → E} (h : Blk k C z u) :
    ∃ (a b : Line) (F : Finset (Finset Line)), (∀ t ∈ F, IsBase vecOf t) ∧ F.card ≤ k + 1 ∧ absCos (vecOf a) (vecOf b) = |⟪u 0, u 1⟫_ℝ| ∧
      ¬Extends vecOf a b F := by
  classical
  have n0 : ∀ {v : E}, ‖v‖ = 1 → v ≠ 0 := fun h h' => by rw [h', norm_zero] at h; norm_num at h
  have zn : ∀ j ≤ k, ∀ i < 3, ‖z j i‖ = 1 := fun j hj i hi => by
    have B := h.base j hj; interval_cases i; exacts [B.a1, B.b1, B.c1]
  have un : ∀ q < k + 2, ‖u q‖ = 1 := fun q hq => by
    rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | h2
    · exact h.u0
    · exact h.u1
    · obtain ⟨j, rfl⟩ : ∃ j, q = j + 2 := ⟨q - 2, by omega⟩
      rw [h.forced j (by omega)]; exact zn j (by omega) 2 (by norm_num)
  have e1 : ∃ e : E, ‖e‖ = 1 := ⟨u 0, h.u0⟩
  obtain ⟨e, he⟩ := e1
  let L : E → Line := fun v => if hv : v ≠ 0 then Projectivization.mk ℝ v hv else Projectivization.mk ℝ e (n0 he)
  have Lv : ∀ v (hv : v ≠ 0), L v = Projectivization.mk ℝ v hv := fun v hv => dite_eq_left hv
  have Lo : ∀ v w, ‖v‖ = 1 → ‖w‖ = 1 → ⟪v, w⟫_ℝ = 0 → ⟪vecOf (L v), vecOf (L w)⟫_ℝ = 0 := fun v w hv hw h => by
    rw [Lv v (n0 hv), Lv w (n0 hw)]; exact rep_orth _ _ h
  let T : ℕ → Finset Line := fun j => {L (z j 0), L (z j 1), L (z j 2)}
  refine ⟨L (u 0), L (u 1), (Finset.range (k + 1)).image T, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_range] at hj
    have B := h.base j (by omega)
    have o1 := Lo _ _ B.a1 B.b1 B.ab
    have o2 := Lo _ _ B.a1 B.c1 B.ac
    have o3 := Lo _ _ B.b1 B.c1 B.bc
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨ne_of_orth o1, o1⟩, ⟨ne_of_orth o2, o2⟩, ⟨ne_of_orth o3, o3⟩, rfl⟩
  · exact Finset.card_image_le.trans (by rw [Finset.card_range])
  · rw [Lv _ (n0 h.u0), Lv _ (n0 h.u1)]; exact absCos_rep h.u0 h.u1 _ _
  · rintro ⟨c, c1, ca, cb, c2⟩
    -- a ray ruled out by a member of `c` is not in `c`
    have out : ∀ q < k + 2, L (u q) ∈ c → ∀ j ≤ k, ∀ i < 3, ⟪u q, z j i⟫_ℝ = 0 → L (z j i) ∉ c := fun q hq hqc j hj i hi h0 hz => by
      have o := Lo _ _ (un q hq) (zn j hj i hi) h0
      exact c1 _ hqc _ hz (ne_of_orth o) o
    have all : ∀ q < k + 2, L (u q) ∈ c := by
      intro q
      induction q using Nat.strong_induction_on with
      | _ q ih =>
        intro hq
        rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | h2
        · exact ca
        · exact cb
        · obtain ⟨j, rfl⟩ : ∃ j, q = j + 2 := ⟨q - 2, by omega⟩
          obtain ⟨y, hy, hyc⟩ := c2 (T j) (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
          have o0 := h.cause j (by omega) 0 (by norm_num)
          have o1 := h.cause j (by omega) 1 (by norm_num)
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact absurd hyc (out _ (by omega) (ih _ o0.1 (by omega)) j (by omega) 0 (by norm_num) o0.2)
          · exact absurd hyc (out _ (by omega) (ih _ o1.1 (by omega)) j (by omega) 1 (by norm_num) o1.2)
          · rw [h.forced j (by omega)]; exact hyc
    obtain ⟨y, hy, hyc⟩ := c2 (T k) (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
    have o0 := h.cause k le_rfl 0 (by norm_num)
    have o1 := h.cause k le_rfl 1 (by norm_num)
    have o2 := h.third
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact out _ (by omega) (all _ o0.1) k le_rfl 0 (by norm_num) o0.2 hyc
    · exact out _ (by omega) (all _ o1.1) k le_rfl 1 (by norm_num) o1.2 hyc
    · exact out _ (by omega) (all _ o2.1) k le_rfl 2 (by norm_num) o2.2 hyc

/-- The converse of (1): vectors `a`, `b`, `c` with `(a·b)(c·c) = (a·c)(b·c)` that are not parallel to `c`: a base through `c` with one ray at
a right angle to `a` and one at a right angle to `b`. -/
theorem mk_base {a b c : E} (hc : 0 < ⟪c, c⟫_ℝ) (h : ⟪a, b⟫_ℝ * ⟪c, c⟫_ℝ = ⟪a, c⟫_ℝ * ⟪b, c⟫_ℝ)
    (ha : ⟪a, c⟫_ℝ ^ 2 ≠ ⟪a, a⟫_ℝ * ⟪c, c⟫_ℝ) (hb : ⟪b, c⟫_ℝ ^ 2 ≠ ⟪b, b⟫_ℝ * ⟪c, c⟫_ℝ) :
    ∃ a' b', Base a' b' (nn c) ∧ ⟪nn a, a'⟫_ℝ = 0 ∧ ⟪nn b, b'⟫_ℝ = 0 := by
  have c0 : c ≠ 0 := fun h => by rw [h, inner_zero_left] at hc; exact lt_irrefl _ hc
  have ba : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm _ _
  have ca : ⟪c, a⟫_ℝ = ⟪a, c⟫_ℝ := real_inner_comm _ _
  have cb : ⟪c, b⟫_ℝ = ⟪b, c⟫_ℝ := real_inner_comm _ _
  have sq : ∀ v : E, ⟪⟪c, c⟫_ℝ • v - ⟪v, c⟫_ℝ • c, ⟪c, c⟫_ℝ • v - ⟪v, c⟫_ℝ • c⟫_ℝ = ⟪c, c⟫_ℝ * (⟪v, v⟫_ℝ * ⟪c, c⟫_ℝ - ⟪v, c⟫_ℝ ^ 2) := fun v => by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm v c]; ring
  have nz : ∀ v : E, ⟪v, c⟫_ℝ ^ 2 ≠ ⟪v, v⟫_ℝ * ⟪c, c⟫_ℝ → ⟪c, c⟫_ℝ • v - ⟪v, c⟫_ℝ • c ≠ 0 := fun v hv h0 => by
    have := sq v
    rw [h0, inner_zero_left] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact hc.ne' h
    · exact hv (by linarith)
  refine ⟨nn (⟪c, c⟫_ℝ • b - ⟪b, c⟫_ℝ • c), nn (⟪c, c⟫_ℝ • a - ⟪a, c⟫_ℝ • c), ⟨nn_norm (nz b hb), nn_norm (nz a ha), nn_norm c0, nn_orth ?_,
    nn_orth ?_, nn_orth ?_⟩, nn_orth ?_, nn_orth ?_⟩ <;>
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ba, ca, cb]
  · linear_combination ⟪c, c⟫_ℝ * h
  · ring
  · ring
  · linear_combination h
  · linear_combination h

/-- The vector with given coordinates. -/
noncomputable def vr (a b c : ℝ) : E := !₂[a, b, c]

theorem vr_inner (a b c a' b' c' : ℝ) : ⟪vr a b c, vr a' b' c'⟫_ℝ = a * a' + b * b' + c * c' := by
  simp [vr, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem nn_abs {a b : E} {p : ℝ} (hp : 0 ≤ p) (h : ⟪a, b⟫_ℝ ^ 2 = p ^ 2 * (⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ)) (ha : 0 < ⟪a, a⟫_ℝ) (hb : 0 < ⟪b, b⟫_ℝ) :
    |⟪nn a, nn b⟫_ℝ| = p := by
  rw [← Real.sqrt_sq_eq_abs, nn_sq]
  unfold cosSq
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h, mul_div_assoc, div_self (mul_pos ha hb).ne', mul_one, Real.sqrt_sq hp]

theorem nn_one {a : E} (ha : 0 < ⟪a, a⟫_ℝ) : ‖nn a‖ = 1 := nn_norm fun h => by rw [h, inner_zero_left] at ha; exact lt_irrefl _ ha

/-- `|cos| = p` occurs for two rays that do not extend over some list of at most `m` bases. -/
def Attained (m : ℕ) (p : ℝ) : Prop :=
  ∃ (a b : Line) (F : Finset (Finset Line)), a ≠ b ∧ (∀ t ∈ F, IsBase vecOf t) ∧ F.card ≤ m ∧ absCos (vecOf a) (vecOf b) = p ∧ ¬Extends vecOf a b F

theorem Blk.attained {k : ℕ} {C : ℕ → ℕ → ℕ} {z : ℕ → ℕ → E} {u : ℕ → E} (h : Blk k C z u) {p : ℝ} (hp : |⟪u 0, u 1⟫_ℝ| = p) (p1 : p < 1) :
    Attained (k + 1) p := by
  obtain ⟨a, b, F, h1, h2, h3, h4⟩ := h.not_extends
  refine ⟨a, b, F, ?_, h1, h2, h3.trans hp, h4⟩
  rintro rfl
  have := h3.trans hp
  rw [absCos] at this
  unfold cosSq at this
  have n := norm_pos_iff.2 (isRays_all.ne_zero a)
  rw [real_inner_self_eq_norm_sq, show (‖vecOf a‖ ^ 2) ^ 2 / (‖vecOf a‖ ^ 2 * ‖vecOf a‖ ^ 2) = 1 by field_simp, Real.sqrt_one] at this
  linarith

/-- **No base or one base**: a right angle. -/
theorem sharp_zero : Attained 0 0 := by
  have h1 : ‖vr 1 0 0‖ = 1 := by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, vr_inner]; norm_num
  have h2 : ‖vr 0 1 0‖ = 1 := by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, vr_inner]; norm_num
  have n0 : ∀ {v : E}, ‖v‖ = 1 → v ≠ 0 := fun h h' => by rw [h', norm_zero] at h; norm_num at h
  have o : ⟪vr 1 0 0, vr 0 1 0⟫_ℝ = 0 := by rw [vr_inner]; norm_num
  have r := rep_orth (n0 h1) (n0 h2) o
  refine ⟨_, _, ∅, ne_of_orth r, by simp, by simp, by rw [absCos_rep h1 h2, o, abs_zero], ?_⟩
  rintro ⟨c, c1, ca, cb, -⟩
  exact c1 _ ca _ cb (ne_of_orth r) r

/-- **Two bases**: `x, y = (1, 1, ±1)`, the forced rays (1,0,0) and (0,1,0) are at a right angle. -/
theorem sharp_two : Attained 2 (1 / 3) := by
  obtain ⟨a₁, b₁, B₁, h1, h2⟩ := mk_base (a := vr 1 1 1) (b := vr 1 1 (-1)) (c := vr 1 0 0) (by rw [vr_inner]; norm_num)
    (by simp only [vr_inner]; norm_num) (by simp only [vr_inner]; norm_num) (by simp only [vr_inner]; norm_num)
  obtain ⟨a₂, b₂, B₂, h3, h4⟩ := mk_base (a := vr 1 1 1) (b := vr 1 1 (-1)) (c := vr 0 1 0) (by rw [vr_inner]; norm_num)
    (by simp only [vr_inner]; norm_num) (by simp only [vr_inner]; norm_num) (by simp only [vr_inner]; norm_num)
  have o : ⟪nn (vr 1 0 0), nn (vr 0 1 0)⟫_ℝ = 0 := nn_orth (by rw [vr_inner]; norm_num)
  have B : Blk 1 (fun j i => ([[0, 1], [0, 1, 2]].getD j []).getD i 0)
      (fun j i => ([[a₁, b₁, nn (vr 1 0 0)], [a₂, b₂, nn (vr 0 1 0)]].getD j []).getD i 0)
      (fun q => [nn (vr 1 1 1), nn (vr 1 1 (-1)), nn (vr 1 0 0)].getD q 0) := by
    refine ⟨nn_one (by rw [vr_inner]; norm_num), nn_one (by rw [vr_inner]; norm_num), fun j hj => ?_, fun j hj => ?_, fun j hj i hi => ?_,
      ⟨by decide, o⟩, fun j hj => ?_, by decide⟩
    · interval_cases j; exacts [B₁, B₂]
    · interval_cases j; rfl
    · interval_cases j <;> interval_cases i; exacts [⟨by decide, h1⟩, ⟨by decide, h2⟩, ⟨by decide, h3⟩, ⟨by decide, h4⟩]
    · interval_cases j <;> decide
  exact B.attained (nn_abs (by norm_num) (by simp only [vr_inner]; norm_num) (by rw [vr_inner]; norm_num) (by rw [vr_inner]; norm_num)) (by norm_num)

/-- **Three bases**: `x = (0,0,1)`, `y = (2,0,1)`, forced rays `(1,±1,1)`, blocked base `(1,0,0), (0,1,±1)`. -/
theorem sharp_three : Attained 3 (1 / √5) := by
  obtain ⟨a₁, b₁, B₁, h1, h2⟩ := mk_base (a := vr 0 0 1) (b := vr 2 0 1) (c := vr 1 1 1) (by rw [vr_inner]; norm_num)
    (by simp only [vr_inner]; norm_num) (by simp only [vr_inner]; norm_num) (by simp only [vr_inner]; norm_num)
  obtain ⟨a₂, b₂, B₂, h3, h4⟩ := mk_base (a := vr 0 0 1) (b := vr 2 0 1) (c := vr 1 (-1) 1) (by rw [vr_inner]; norm_num)
    (by simp only [vr_inner]; norm_num) (by simp only [vr_inner]; norm_num) (by simp only [vr_inner]; norm_num)
  obtain ⟨a₃, b₃, B₃, h5, h6⟩ := mk_base (a := vr 0 0 1) (b := vr 1 1 1) (c := vr 0 1 1) (by rw [vr_inner]; norm_num)
    (by simp only [vr_inner]; norm_num) (by simp only [vr_inner]; norm_num) (by simp only [vr_inner]; norm_num)
  have o : ⟪nn (vr 1 (-1) 1), nn (vr 0 1 1)⟫_ℝ = 0 := nn_orth (by rw [vr_inner]; norm_num)
  have B : Blk 2 (fun j i => ([[0, 1], [0, 1], [0, 2, 3]].getD j []).getD i 0)
      (fun j i => ([[a₁, b₁, nn (vr 1 1 1)], [a₂, b₂, nn (vr 1 (-1) 1)], [a₃, b₃, nn (vr 0 1 1)]].getD j []).getD i 0)
      (fun q => [nn (vr 0 0 1), nn (vr 2 0 1), nn (vr 1 1 1), nn (vr 1 (-1) 1)].getD q 0) := by
    refine ⟨nn_one (by rw [vr_inner]; norm_num), nn_one (by rw [vr_inner]; norm_num), fun j hj => ?_, fun j hj => ?_, fun j hj i hi => ?_,
      ⟨by decide, o⟩, fun j hj => ?_, by decide⟩
    · interval_cases j; exacts [B₁, B₂, B₃]
    · interval_cases j <;> rfl
    · interval_cases j <;> interval_cases i
      exacts [⟨by decide, h1⟩, ⟨by decide, h2⟩, ⟨by decide, h3⟩, ⟨by decide, h4⟩, ⟨by decide, h5⟩, ⟨by decide, h6⟩]
    · interval_cases j <;> decide
  refine B.attained (nn_abs (by positivity) ?_ (by rw [vr_inner]; norm_num) (by rw [vr_inner]; norm_num)) ?_
  · rw [div_pow, Real.sq_sqrt (by norm_num)]; simp only [vr_inner]; norm_num
  · rw [div_lt_one (by positivity)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- **Four bases**, for every `p` for which `H_p` has a zero in `(0, 1)`.  `R² = (1 - p²)/p²`, `s² = 4 t (1 - t)`, `u = 2t - 1`. -/
theorem sharp_of_zero {p t : ℝ} (p0 : 0 < p) (p1 : p < 1) (t0 : 0 < t) (t1 : t < 1) (h : HH p t = 0) : Attained 4 p := by
  have P : 0 < 1 - p ^ 2 := by nlinarith
  obtain ⟨q, q0, hq⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 = 1 - p ^ 2 := ⟨√(1 - p ^ 2), Real.sqrt_pos.2 P, Real.sq_sqrt P.le⟩
  obtain ⟨R, R0, hR⟩ : ∃ R : ℝ, 0 < R ∧ p * R = q := ⟨q / p, by positivity, by field_simp⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = 4 * t * (1 - t) := ⟨√(4 * t * (1 - t)), Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))⟩
  have hR2 : p ^ 2 * (1 + R ^ 2) = 1 := by linear_combination (p * R + q) * hR + hq
  have tt : 0 < t * (1 - t) := mul_pos t0 (by linarith)
  have R2 : 0 < R ^ 2 := by positivity
  let x := vr 0 0 1
  let y := vr q 0 p
  let z := vr (R * t) (R * s / 2) 1
  let w := vr (q * (1 - t)) (-(R * s / 2)) (p + q * R * t)
  let r := vr (R * t * (2 * t - 1)) (R * t * s) 1
  let c := vr (q - q * t * (2 * t - 1)) (-(R * t * s)) (p + q * R * t * (2 * t - 1))
  have xx : ⟪x, x⟫_ℝ = 1 := by simp only [x, vr_inner]; ring
  have yy : ⟪y, y⟫_ℝ = 1 := by simp only [y, vr_inner]; linear_combination hq
  have xy : ⟪x, y⟫_ℝ = p := by simp only [x, y, vr_inner]; ring
  have zz : ⟪z, z⟫_ℝ = 1 + R ^ 2 * t := by simp only [z, vr_inner]; linear_combination R ^ 2 / 4 * hs
  have xz : ⟪x, z⟫_ℝ = 1 := by simp only [x, z, vr_inner]; ring
  have yz : ⟪y, z⟫_ℝ = p * (1 + R ^ 2 * t) := by simp only [y, z, vr_inner]; linear_combination -(R * t) * hR
  have ww : ⟪w, w⟫_ℝ = 1 + R ^ 2 * t := by
    simp only [w, vr_inner, ← hR]; linear_combination R ^ 2 / 4 * hs + (1 + R ^ 2 * t ^ 2) * hR2
  have xw : ⟪x, w⟫_ℝ = p * (1 + R ^ 2 * t) := by simp only [x, w, vr_inner, ← hR]; ring
  have yw : ⟪y, w⟫_ℝ = 1 := by simp only [y, w, vr_inner, ← hR]; linear_combination hR2
  have rr : ⟪r, r⟫_ℝ = 1 + R ^ 2 * t ^ 2 := by simp only [r, vr_inner]; linear_combination R ^ 2 * t ^ 2 * hs
  have xr : ⟪x, r⟫_ℝ = 1 := by simp only [x, r, vr_inner]; ring
  have zr : ⟪z, r⟫_ℝ = 1 + R ^ 2 * t ^ 2 := by simp only [z, r, vr_inner]; linear_combination R ^ 2 * t / 2 * hs
  have cc : ⟪c, c⟫_ℝ = 1 + R ^ 2 * t ^ 2 := by
    simp only [c, vr_inner, ← hR]; linear_combination R ^ 2 * t ^ 2 * hs + (1 + R ^ 2 * t ^ 2 * (2 * t - 1) ^ 2) * hR2
  have yc : ⟪y, c⟫_ℝ = 1 := by simp only [y, c, vr_inner, ← hR]; linear_combination hR2
  have wc : ⟪w, c⟫_ℝ = 1 + R ^ 2 * t ^ 2 := by
    simp only [w, c, vr_inner, ← hR]; linear_combination R ^ 2 * t / 2 * hs + (1 + R ^ 2 * t ^ 2 * (2 * t - 1)) * hR2
  have rc : ⟪r, c⟫_ℝ = 0 := by
    have k : R ^ 2 * HH p t = 0 := by rw [h, mul_zero]
    have e : R ^ 2 * (p ^ 3 / (1 - p ^ 2)) = p := by
      rw [← hq, ← hR]; field_simp
    unfold HH at k
    simp only [r, c, vr_inner, ← hR]
    linear_combination k - e - R ^ 2 * t ^ 2 * hs
  have pos1 : 0 < 1 + R ^ 2 * t := by positivity
  have pos2 : 0 < 1 + R ^ 2 * t ^ 2 := by positivity
  have nz1 : ∀ {s : ℝ}, 0 < s → (1 : ℝ) ^ 2 ≠ 1 * (1 + R ^ 2 * s) := fun hs h => by have := mul_pos R2 hs; linarith
  have nz2 : (p * (1 + R ^ 2 * t)) ^ 2 ≠ 1 * (1 + R ^ 2 * t) := fun h => by
    have : (1 + R ^ 2 * t) * (p ^ 2 * (1 + R ^ 2 * t)) = (1 + R ^ 2 * t) * 1 := by linarith
    have := mul_left_cancel₀ pos1.ne' this
    have : p ^ 2 * (R ^ 2 * (1 - t)) = 0 := by linarith
    have : 0 < p ^ 2 * (R ^ 2 * (1 - t)) := mul_pos (by positivity) (mul_pos R2 (by linarith))
    linarith
  have nz3 : (1 + R ^ 2 * t ^ 2) ^ 2 ≠ (1 + R ^ 2 * t) * (1 + R ^ 2 * t ^ 2) := fun h => by
    have : (1 + R ^ 2 * t ^ 2) * (1 + R ^ 2 * t ^ 2) = (1 + R ^ 2 * t ^ 2) * (1 + R ^ 2 * t) := by linarith
    have := mul_left_cancel₀ pos2.ne' this
    have : 0 < R ^ 2 * (t * (1 - t)) := mul_pos R2 tt
    nlinarith
  obtain ⟨a₁, b₁, B₁, h1, h2⟩ := mk_base (a := x) (b := y) (c := z) (by rw [zz]; exact pos1) (by rw [xy, zz, xz, yz]; ring)
    (by rw [xz, xx, zz]; exact nz1 t0) (by rw [yz, yy, zz]; exact nz2)
  obtain ⟨a₂, b₂, B₂, h3, h4⟩ := mk_base (a := x) (b := y) (c := w) (by rw [ww]; exact pos1) (by rw [xy, ww, xw, yw]; ring)
    (by rw [xw, xx, ww]; exact nz2) (by rw [yw, yy, ww]; exact nz1 t0)
  obtain ⟨a₃, b₃, B₃, h5, h6⟩ := mk_base (a := x) (b := z) (c := r) (by rw [rr]; exact pos2) (by rw [xz, rr, xr, zr])
    (by rw [xr, xx, rr]; exact nz1 (by positivity)) (by rw [zr, zz, rr]; exact nz3)
  obtain ⟨a₄, b₄, B₄, h7, h8⟩ := mk_base (a := y) (b := w) (c := c) (by rw [cc]; exact pos2) (by rw [yw, cc, yc, wc])
    (by rw [yc, yy, cc]; exact nz1 (by positivity)) (by rw [wc, ww, cc]; exact nz3)
  have o : ⟪nn r, nn c⟫_ℝ = 0 := nn_orth rc
  have B : Blk 3 (fun j i => ([[0, 1], [0, 1], [0, 2], [1, 3, 4]].getD j []).getD i 0)
      (fun j i => ([[a₁, b₁, nn z], [a₂, b₂, nn w], [a₃, b₃, nn r], [a₄, b₄, nn c]].getD j []).getD i 0)
      (fun q => [nn x, nn y, nn z, nn w, nn r].getD q 0) := by
    refine ⟨nn_one (by rw [xx]; norm_num), nn_one (by rw [yy]; norm_num), fun j hj => ?_, fun j hj => ?_, fun j hj i hi => ?_,
      ⟨by decide, o⟩, fun j hj => ?_, by decide⟩
    · interval_cases j; exacts [B₁, B₂, B₃, B₄]
    · interval_cases j <;> rfl
    · interval_cases j <;> interval_cases i
      exacts [⟨by decide, h1⟩, ⟨by decide, h2⟩, ⟨by decide, h3⟩, ⟨by decide, h4⟩, ⟨by decide, h5⟩, ⟨by decide, h6⟩, ⟨by decide, h7⟩, ⟨by decide, h8⟩]
    · interval_cases j <;> decide
  exact B.attained (nn_abs p0.le (by rw [xy, xx, yy]; ring) (by rw [xx]; norm_num) (by rw [yy]; norm_num)) p1

/-- **Four bases**: `p₄` is attained. -/
theorem sharp_four : Attained 4 p4 := by
  have l := p4_low
  have u := p4_high
  have p0 : 0 < p4 := by linarith
  have p1 : p4 < 1 := by linarith
  have P : 0 < 1 - p4 ^ 2 := by nlinarith
  obtain ⟨-, t, t0, t1, ht⟩ := p4_root
  have k : 0 < p4 ^ 3 / (1 - p4 ^ 2) := by positivity
  refine sharp_of_zero p0 p1 (lt_of_le_of_ne t0 fun h => ?_) (lt_of_le_of_ne t1 fun h => ?_) ht
  · rw [← h] at ht; unfold HH at ht; norm_num at ht; rcases ht with h | h
    · linarith
    · linarith
  · rw [h] at ht; unfold HH at ht; norm_num at ht; linarith

end TwoTerminals
