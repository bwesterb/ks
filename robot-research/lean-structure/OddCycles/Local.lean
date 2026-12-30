import OddCycles.Data
import TwoAverages.Local

/-!
# Section 3 of 045b: the local bound for the mixture `(17 W + 8 C)/25`

The functions `gapf`, `K` and their tables are those of `TwoAverages` (045).  The step from `local_ang` to `localBound` is
copied from there with other numbers.
-/

namespace OddCycles

open MeasureTheory Real WeightedWinners
open SharedWinner hiding Beaten
open TenRequired hiding K
open TriangleRules (E)
open Polygon Mates PatternRule TwoAverages
open scoped InnerProductSpace

set_option maxRecDepth 100000

/-- `V` of the text: marks in one quarter, `s` the sum of the two outer gaps. -/
noncomputable def VV (s : ℝ) : ℝ := 34 * gapf (s / 2) - 17 * (s / (π * √2)) - 16 * (K (s / 4) / π)

/-- `U` of the text: marks in both quarters, `s` the sum of the gaps next to one mate. -/
noncomputable def UU (s : ℝ) : ℝ := VV s + 8 * (K (s / 2) / π)

/-- `48 · 10¹² V` at the knot `j π/240`, from above. -/
def vI (j : ℕ) : ℤ := 163200 * FI.getD j 0 - 2404163056012 * j - 768 * (kT.getD j 0 - 20000)
def uI (j : ℕ) : ℤ := vI j + if 2 * j ≤ 240 then 384 * (kT.getD (2 * j) 0 + 20000) else 0

theorem v_checked : ∀ j < 121, vI j ≤ -16235800000000 := by decide +kernel
theorem u_checked : ∀ j < 241, uI j ≤ uM.getD j 0 ∧ uI j + uM.getD (240 - j) 0 ≤ -32398500000000 := by decide +kernel
theorem m_checked : ∀ j < 240, uM.getD j 0 ≤ uM.getD (j + 1) 0 := by decide +kernel

noncomputable def vv (j : ℕ) : ℝ := (vI j : ℤ) / (48 * 10 ^ 12)
noncomputable def uv (j : ℕ) : ℝ := (uI j : ℤ) / (48 * 10 ^ 12)

lemma uM_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 240) : uM.getD i 0 ≤ uM.getD j 0 := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (m_checked j (by omega))

/-- All pairs of knots with sum at most `π`. -/
lemma pair_knots {i j : ℕ} (h : i + j ≤ 240) : uv i + uv j ≤ -0.674968 := by
  have a := (u_checked i (by omega)).2
  have b := (u_checked j (by omega)).1
  have c := uM_mono (show j ≤ 240 - i by omega) (by omega)
  have : uI i + uI j ≤ -32398500000000 := by linarith
  have : ((uI i : ℤ) : ℝ) + ((uI j : ℤ) : ℝ) ≤ -32398500000000 := by exact_mod_cast this
  unfold uv; rw [← add_div, div_le_iff₀ (by norm_num)]; linarith

/-- `V` between two knots. -/
lemma VV_cell {j : ℕ} (hj : j < 240) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    VV ((j + w) * (2 * hD)) ≤ (1 - w) * vv j + w * vv (j + 1) + 3.7 / 10 ^ 5 := by
  have hπ := pi_pos
  have hp := hD_pos
  have j0 : (0:ℝ) ≤ j := by positivity
  have a := gapf_interp (j * hD) hD w w0 w1
  have a1 := mul_le_mul_of_nonneg_left (gapf_le hj.le) (sub_nonneg.2 w1)
  have a2 := mul_le_mul_of_nonneg_left (gapf_le (show j + 1 ≤ 240 by omega)) w0
  rw [show (j:ℝ) * hD + hD = (j + 1 : ℕ) * hD by push_cast; ring] at a
  have b := K_interp (x := j * (hD / 2)) (h := hD / 2) w0 w1
  rw [show (j:ℝ) * (hD / 2) + hD / 2 = (j + 1 : ℕ) * (hD / 2) by push_cast; ring] at b
  have val : ∀ i : ℕ, 34 * Fv i - 17 * (i / 240 * (70710678118 / 10 ^ 11)) - 16 * (kv i - 2 / 10 ^ 8) = vv i := by
    intro i
    unfold vv vI Fv kv
    push_cast; ring
  have b1 := mul_le_mul_of_nonneg_left (abs_le.1 (K_table hj.le)).1 (sub_nonneg.2 w1)
  have b2 := mul_le_mul_of_nonneg_left (abs_le.1 (K_table (show j + 1 ≤ 240 by omega))).1 w0
  rw [← val j, ← val (j + 1)]
  have e1 : (j + w) * (2 * hD) / 2 = j * hD + w * hD := by ring
  have e2 : (j + w) * (2 * hD) / 4 = j * (hD / 2) + w * (hD / 2) := by ring
  unfold VV
  rw [e1, e2]
  have e4 : (j + w) * (2 * hD) / (π * √2) = (j + w) / 240 * (1 / √2) := by unfold hD; field_simp; ring
  rw [e4]
  have l : (j + w) / 240 * (70710678118 / 10 ^ 11) ≤ (j + w) / 240 * (1 / √2) :=
    mul_le_mul_of_nonneg_left sqrt_two_num.1 (by positivity)
  have b' := div_le_div_of_nonneg_right b hπ.le
  have b'' : ((1 - w) * K (j * (hD / 2)) + w * K ((j + 1 : ℕ) * (hD / 2)) - 1.155 / 8 * (hD / 2) ^ 2) / π =
      (1 - w) * (K (j * (hD / 2)) / π) + w * (K ((j + 1 : ℕ) * (hD / 2)) / π) - 1.155 / 32 * (hD ^ 2 / π) := by ring
  rw [b''] at b'
  have err : 1 / (2 * π) / 8 * hD ^ 2 = 1 / 16 * (hD ^ 2 / π) := by field_simp; norm_num
  rw [err] at a
  have small : hD ^ 2 / π ≤ 1.36355 / 10 ^ 5 := by
    have : hD ^ 2 / π = π / 230400 := by unfold hD; field_simp; norm_num
    rw [this]; have := pi_lt_d4; linarith
  push_cast at *
  linarith

/-- `U` between two knots. -/
lemma UU_cell {j : ℕ} (hj : j < 240) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    UU ((j + w) * (2 * hD)) ≤ (1 - w) * uv j + w * uv (j + 1) + 3.7 / 10 ^ 5 := by
  have hπ := pi_pos
  have hp := hD_pos
  have q : 240 * hD = π / 2 := by unfold hD; ring
  have j1 : (j:ℝ) + 1 ≤ 240 := by exact_mod_cast hj
  have a := VV_cell hj w0 w1
  have c := K_convex.2 (x := j * hD) (y := (j + 1 : ℕ) * hD) ⟨by positivity, by rw [← q]; exact mul_le_mul_of_nonneg_right (by linarith) hp.le⟩
    ⟨by positivity, by rw [← q]; push_cast; exact mul_le_mul_of_nonneg_right j1 hp.le⟩ (sub_nonneg.2 w1) w0 (by ring)
  simp only [smul_eq_mul] at c
  have two : ∀ i : ℕ, i ≤ 240 → K (i * hD) / π ≤ if 2 * i ≤ 240 then kv (2 * i) + 2 / 10 ^ 8 else 0 := by
    intro i hi
    split
    · next h =>
      have := (abs_le.1 (K_table h)).2
      rw [show ((2 * i : ℕ) : ℝ) * (hD / 2) = i * hD by push_cast; ring] at this
      linarith
    · next h =>
      have i1 : (120:ℝ) ≤ i := by exact_mod_cast (show 120 ≤ i by omega)
      have i2 : (i:ℝ) ≤ 240 := by exact_mod_cast hi
      rw [K_far (by nlinarith) (by nlinarith), zero_div]
  have val : ∀ i : ℕ, vv i + 8 * (if 2 * i ≤ 240 then kv (2 * i) + 2 / 10 ^ 8 else 0) = uv i := by
    intro i
    unfold uv uI vv kv
    split <;> push_cast <;> ring
  have c1 := mul_le_mul_of_nonneg_left (two j hj.le) (sub_nonneg.2 w1)
  have c2 := mul_le_mul_of_nonneg_left (two (j + 1) (by omega)) w0
  rw [← val j, ← val (j + 1)]
  rw [show (1 - w) * (j * hD) + w * ((j + 1 : ℕ) * hD) = (j + w) * (2 * hD) / 2 by push_cast; ring] at c
  have c' := div_le_div_of_nonneg_right c hπ.le
  have c'' : ((1 - w) * K (j * hD) + w * K ((j + 1 : ℕ) * hD)) / π = (1 - w) * (K (j * hD) / π) + w * (K ((j + 1 : ℕ) * hD) / π) := by
    ring
  rw [c''] at c'
  unfold UU
  linarith

lemma VV_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ π / 2) : VV s ≤ -0.338205 := by
  have b : ∀ i < 121, vv i ≤ -0.338245 := fun i hi => by
    have : ((vI i : ℤ) : ℝ) ≤ -16235800000000 := by exact_mod_cast v_checked i hi
    unfold vv; rw [div_le_iff₀ (by norm_num)]; linarith
  have hp := hD_pos
  have q : 120 * (2 * hD) = π / 2 := by unfold hD; ring
  obtain ⟨j, hj, w, w0, w1, rfl⟩ := cell h0 (h1.trans (by linarith [pi_pos]))
  have jw : (j:ℝ) + w ≤ 120 := by rw [← q] at h1; exact le_of_mul_le_mul_right h1 (by positivity)
  refine (VV_cell hj w0 w1).trans ?_
  rcases Nat.lt_or_ge j 120 with l | l
  · have a1 := mul_le_mul_of_nonneg_left (b j (by omega)) (sub_nonneg.2 w1)
    have a2 := mul_le_mul_of_nonneg_left (b (j + 1) (by omega)) w0
    linarith
  · have : (120:ℝ) ≤ j := by exact_mod_cast l
    have w' : w = 0 := by linarith
    have j' : j = 120 := by
      have : (j:ℝ) ≤ 120 := by linarith
      have : j ≤ 120 := by exact_mod_cast this
      omega
    rw [w', j']
    have := b 120 (by norm_num)
    linarith

/-- Two arguments with sum at most `π`: they are rounded to knots together, so that the sum stays at most `π`. -/
lemma UU_pair {s t : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t) (st : s + t ≤ π) : UU s + UU t ≤ -0.674894 := by
  have hp := hD_pos
  have q : 240 * (2 * hD) = π := by unfold hD; ring
  obtain ⟨i, hi, v, v0, v1, rfl⟩ := cell s0 (by linarith)
  obtain ⟨j, hj, w, w0, w1, rfl⟩ := cell t0 (by linarith)
  have sum : (i:ℝ) + v + (j + w) ≤ 240 := by
    rw [← q, ← add_mul] at st; exact le_of_mul_le_mul_right st (by positivity)
  have a := UU_cell hi v0 v1
  have b := UU_cell hj w0 w1
  have main : (1 - v) * uv i + v * uv (i + 1) + ((1 - w) * uv j + w * uv (j + 1)) ≤ -0.674968 := by
    rcases (add_nonneg v0 w0).eq_or_lt with z | z
    · have v' : v = 0 := by linarith
      have w' : w = 0 := by linarith
      subst v' w'
      have : i + j ≤ 240 := by
        have : (i:ℝ) + j ≤ 240 := by linarith
        exact_mod_cast this
      have := pair_knots this
      linarith
    have ij : i + j < 240 := by
      have : (i:ℝ) + j < 240 := by linarith
      exact_mod_cast this
    have p10 := pair_knots (show (i + 1) + j ≤ 240 by omega)
    have p01 := pair_knots (show i + (j + 1) ≤ 240 by omega)
    rcases le_or_gt (v + w) 1 with l | l
    · have p00 := pair_knots (show i + j ≤ 240 by omega)
      have := mul_le_mul_of_nonneg_left p00 (show 0 ≤ 1 - v - w by linarith)
      have := mul_le_mul_of_nonneg_left p10 v0
      have := mul_le_mul_of_nonneg_left p01 w0
      linarith
    · have : i + j + 1 < 240 := by
        have : (i:ℝ) + j + 1 < 240 := by linarith
        exact_mod_cast this
      have p11 := pair_knots (show (i + 1) + (j + 1) ≤ 240 by omega)
      have := mul_le_mul_of_nonneg_left p11 (show 0 ≤ v + w - 1 by linarith)
      have := mul_le_mul_of_nonneg_left p10 (show 0 ≤ 1 - w by linarith)
      have := mul_le_mul_of_nonneg_left p01 (show 0 ≤ 1 - v by linarith)
      linarith
  linarith

/-! ### The bound in angles -/

/-- The right side of (3): `25 · 14545 min(2, m) + 25 · 14291 (m - 2)₊`, in units of `10⁻⁶`. -/
noncomputable def al17 (m : ℕ) : ℝ := 25 * ((14545 * (min 2 m : ℕ) + 14291 * (m - 2 : ℕ)) / 10 ^ 6)

lemma al17_step (r k : ℕ) : al17 r + k * (25 * (14291 / 10 ^ 6)) ≤ al17 (r + k) := by
  have h : 14545 * min 2 r + 14291 * (r - 2) + 14291 * k ≤ 14545 * min 2 (r + k) + 14291 * (r + k - 2) := by omega
  have h : (14545 * (min 2 r : ℕ) + 14291 * (r - 2 : ℕ) + 14291 * k : ℝ) ≤ 14545 * (min 2 (r + k) : ℕ) + 14291 * (r + k - 2 : ℕ) := by
    exact_mod_cast h
  unfold al17
  have := div_le_div_of_nonneg_right h (show (0:ℝ) ≤ 10 ^ 6 by norm_num)
  rw [add_div] at this
  linarith

/-- Two marks, one for each mate (they may be equal). -/
theorem LL_ends {Θ : Finset ℝ} (ne : Θ.Nonempty) {t t' : ℝ} (ht : t ∈ Θ) (ht' : t' ∈ Θ) (t0 : 0 ≤ t) (t1 : t ≤ π / 2)
    (t0' : 0 ≤ t') (t1' : t' ≤ π / 2) :
    2 * K (t / 2) + 2 * K ((π / 2 - t') / 2) ≤ ∫ u in (0:ℝ)..π, LL Θ ne u := by
  rw [LL_split]
  have c := continuous_LL Θ ne
  refine add_le_add (mate_one c (LL_nonneg Θ ne) t0 t1 fun s _ _ => ?_) ?_
  · have := (LL_ge ne ht s).1
    rwa [← kk_neg (t - s), neg_sub] at this
  · have := intervalIntegral.integral_comp_neg (a := -(π / 4)) (b := π / 4) (fun s => LL Θ ne (s + π / 2))
    rw [neg_neg] at this
    rw [← this]
    refine mate_one (L := fun s => LL Θ ne (-s + π / 2)) (c.comp (by fun_prop)) (fun s => LL_nonneg Θ ne _) (by linarith) (by linarith)
      fun s _ _ => ?_
    have := (LL_ge ne ht' (-s)).2
    rwa [kk_neg, show t' - (-s + π / 2) = s - (π / 2 - t') by ring] at this

section
variable {a b c : E} (h : Frame a b c) {s₀ s₁ : Finset ℝ}
include h

/-- All marks in the first quarter. -/
lemma one_quarter (ne : s₀.Nonempty) (h0 : ∀ x ∈ s₀, 0 < x ∧ x < π / 2) :
    17 * dir.real (BeatA a b c (Ang s₀ ∅)) + 4 * (s₀.card * TwoAverages.h0 - dir.real (BothA a b c (Ang s₀ ∅))) ≤ al17 s₀.card := by
  have hπ := pi_pos
  set x := s₀.min' ne with hx
  set x' := s₀.max' ne with hx'
  have mx := s₀.min'_mem ne; have mx' := s₀.max'_mem ne
  rw [← hx] at mx; rw [← hx'] at mx'
  have bx := h0 _ mx; have bx' := h0 _ mx'
  have xx : x ≤ x' := s₀.min'_le _ mx'
  have w := beat_le h (qb_ends h0 mx mx' (fun z hz => s₀.min'_le z hz) fun z hz => s₀.le_max' z hz) qb_empty h0 (by simp)
  have ne' : (Ang s₀ ∅).Nonempty := ⟨x, mem_Ang.2 (Or.inl mx)⟩
  have l := LL_ends ne' (mem_Ang.2 (Or.inl mx)) (mem_Ang.2 (Or.inl mx')) bx.1.le bx.2.le bx'.1.le bx'.2.le
  rw [both_eq h ne']
  have l := div_le_div_of_nonneg_right l hπ.le
  have k1 := K_mid (x := x / 2) (y := (π / 2 - x') / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have f1 := gapf_mid (x := x) (y := π / 2 - x') ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  set S := x + (π / 2 - x') with hS
  rw [show (x / 2 + (π / 2 - x') / 2) / 2 = S / 4 by rw [hS]; ring] at k1
  have e : (x' - x) / (π * √2) = 1 / √2 / 2 - S / (π * √2) := by rw [hS]; field_simp; ring
  have l2 : 4 * (K (S / 4) / π) ≤ (∫ u in (0:ℝ)..π, LL (Ang s₀ ∅) ne' u) / π := by
    refine le_trans ?_ l
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hπ.le
  have v := VV_le (show 0 ≤ S by linarith) (show S ≤ π / 2 by linarith)
  unfold VV at v
  have q := sqrt_two_num.2
  have hh := abs_le.1 h0_num
  obtain ⟨r, hr⟩ : ∃ r, s₀.card = 1 + r := ⟨s₀.card - 1, by have := ne.card_pos; omega⟩
  rw [hr]
  have st := al17_step 1 r
  have a1 : al17 1 = 25 * (14545 / 10 ^ 6) := by unfold al17; norm_num
  rw [a1] at st
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have g2 := mul_le_mul_of_nonneg_left hh.2 r0
  push_cast at st ⊢
  rw [e] at w
  generalize 1 / √2 = I at *
  norm_num at v hh g2 q st ⊢; linarith [hh.2]

/-- Marks in both quarters. -/
lemma two_quarters (ne₀ : s₀.Nonempty) (ne₁ : s₁.Nonempty) (h0 : ∀ x ∈ s₀, 0 < x ∧ x < π / 2) (h1 : ∀ x ∈ s₁, 0 < x ∧ x < π / 2) :
    17 * dir.real (BeatA a b c (Ang s₀ s₁)) + 4 * ((s₀.card + s₁.card : ℕ) * TwoAverages.h0 - dir.real (BothA a b c (Ang s₀ s₁))) ≤
      al17 (s₀.card + s₁.card) := by
  have hπ := pi_pos
  set x := s₀.min' ne₀ with hx
  set x' := s₀.max' ne₀ with hx'
  set y := s₁.min' ne₁ with hy
  set y' := s₁.max' ne₁ with hy'
  have mx := s₀.min'_mem ne₀; have mx' := s₀.max'_mem ne₀
  have my := s₁.min'_mem ne₁; have my' := s₁.max'_mem ne₁
  rw [← hx] at mx; rw [← hx'] at mx'; rw [← hy] at my; rw [← hy'] at my'
  have bx := h0 _ mx; have bx' := h0 _ mx'; have by_ := h1 _ my; have by' := h1 _ my'
  have xx : x ≤ x' := s₀.min'_le _ mx'
  have yy : y ≤ y' := s₁.min'_le _ my'
  have w := beat_le h (qb_ends h0 mx mx' (fun z hz => s₀.min'_le z hz) fun z hz => s₀.le_max' z hz)
    (qb_ends h1 my my' (fun z hz => s₁.min'_le z hz) fun z hz => s₁.le_max' z hz) h0 h1
  have ne' : (Ang s₀ s₁).Nonempty := ⟨x, mem_Ang.2 (Or.inl mx)⟩
  have l := LL_two ne' (u := x) (u' := π / 2 - x') (v := π / 2 - y') (v' := y) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (mem_Ang.2 (Or.inl mx)) (mem_Ang.2 (Or.inl (by rwa [sub_sub_cancel])))
    (mem_Ang.2 (Or.inr ⟨y, my, rfl⟩)) (mem_Ang.2 (Or.inr ⟨y', my', by ring⟩))
  rw [both_eq h ne']
  have l := div_le_div_of_nonneg_right l hπ.le
  have k1 := K_mid (x := x / 2) (y := (π / 2 - y') / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have k2 := K_mid (x := y / 2) (y := (π / 2 - x') / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have f1 := gapf_mid (x := x) (y := π / 2 - y') ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have f2 := gapf_mid (x := y) (y := π / 2 - x') ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  set S := x + (π / 2 - y') with hS
  set R := y + (π / 2 - x') with hR
  rw [show (x / 2 + (π / 2 - y') / 2) / 2 = S / 4 by rw [hS]; ring] at k1
  rw [show (y / 2 + (π / 2 - x') / 2) / 2 = R / 4 by rw [hR]; ring] at k2
  have key : 17 * dir.real (BeatA a b c (Ang s₀ s₁)) - 4 * ((∫ u in (0:ℝ)..π, LL (Ang s₀ s₁) ne' u) / π) ≤
      17 * (1 / √2 - 2 / 3) + UU S + UU R := by
    unfold UU VV
    have e : (x' - x) / (π * √2) + (y' - y) / (π * √2) = 1 / √2 - S / (π * √2) - R / (π * √2) := by
      rw [hS, hR]; field_simp; ring
    have l2 : 4 * (K (S / 4) / π) - 2 * (K (S / 2) / π) + (4 * (K (R / 4) / π) - 2 * (K (R / 2) / π)) ≤
        (∫ u in (0:ℝ)..π, LL (Ang s₀ s₁) ne' u) / π := by
      refine le_trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (a := (4 * K (S / 4) - 2 * K (S / 2)) +
        (4 * K (R / 4) - 2 * K (R / 2))) ?_ hπ.le)) l
      · ring
      · linarith
    linarith
  have S0 : 0 ≤ S := by linarith
  have R0 : 0 ≤ R := by linarith
  have S1 : S ≤ π := by linarith
  have R1 : R ≤ π := by linarith
  have c0 := ne₀.card_pos; have c1 := ne₁.card_pos
  have q := sqrt_two_num.2
  have hh := abs_le.1 h0_num
  have p := UU_pair S0 R0 (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, s₀.card + s₁.card = 2 + r := ⟨s₀.card + s₁.card - 2, by omega⟩
  rw [hr]
  have st := al17_step 2 r
  have a1 : al17 2 = 25 * (29090 / 10 ^ 6) := by unfold al17; norm_num
  rw [a1] at st
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have g2 := mul_le_mul_of_nonneg_left hh.2 r0
  push_cast at st ⊢
  generalize 1 / √2 = I at *
  norm_num at p hh g2 q st ⊢; linarith [hh.2]

end

theorem local_ang {a b c : E} (h : Frame a b c) {s₀ s₁ : Finset ℝ} (ne : (Ang s₀ s₁).Nonempty)
    (h0 : ∀ x ∈ s₀, 0 < x ∧ x < π / 2) (h1 : ∀ x ∈ s₁, 0 < x ∧ x < π / 2) :
    17 * dir.real (BeatA a b c (Ang s₀ s₁)) + 4 * ((s₀.card + s₁.card : ℕ) * TwoAverages.h0 - dir.real (BothA a b c (Ang s₀ s₁))) ≤
      al17 (s₀.card + s₁.card) := by
  rcases s₁.eq_empty_or_nonempty with rfl | n1
  · rcases s₀.eq_empty_or_nonempty with rfl | n0
    · simp [Ang] at ne
    · simpa using one_quarter h n0 h0
  · rcases s₀.eq_empty_or_nonempty with rfl | n0
    · have h' : Frame a c (-b) := ⟨h.na, h.nc, by rw [norm_neg]; exact h.nb, h.ac, by rw [inner_neg_right, h.ab, neg_zero],
        by rw [inner_neg_right, real_inner_comm, h.bc, neg_zero]⟩
      have := one_quarter h' n1 h1
      have e1 : BeatA a b c (Ang ∅ s₁) = BeatA a c (-b) (Ang s₁ ∅) := by
        ext p
        have := turn_ang (b := b) (c := c) p ∅ s₁ fun X => ⟪p, a⟫_ℝ ^ 2 < X
        simp only [BeatA, Set.mem_ofPred_eq, this, inner_neg_right, neg_sq]
        tauto
      have e2 : BothA a b c (Ang ∅ s₁) = BothA a c (-b) (Ang s₁ ∅) := by
        ext p
        have := turn_ang (b := b) (c := c) p ∅ s₁ fun X => ‖p‖ ^ 2 < 3 * X
        simp only [BothA, Cand, Set.mem_ofPred_eq, this, inner_neg_right, neg_sq]
        tauto
      rw [e1, e2]
      simpa using this
    · exact two_quarters h n0 n1 h0 h1

/-! ### The bound for rays -/

/-- **The local bound (3) of 045b.**  `a, b, c` orthonormal, `Y` a set of unit vectors orthogonal to `a`, on different lines,
none orthogonal to `b` or `c`; `m ≥ |Y|` the number of contacts.  With `W` the probability of `Beaten` and `2C = m h₀ - Pr[Both]`:
`17 W + 8 C ≤ 25 (14545 min(2, m) + 14291 (m - 2)₊)/10⁶`. -/
theorem localBound {a b c : E} {Y : Finset E} {m : ℕ} (h : Frame a b c) (hm : Y.card ≤ m)
    (hY : ∀ y ∈ Y, ‖y‖ = 1 ∧ ⟪a, y⟫_ℝ = 0 ∧ ⟪b, y⟫_ℝ ≠ 0 ∧ ⟪c, y⟫_ℝ ≠ 0) (hne : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → y ≠ -z) :
    17 * dir.real (Beaten a b c Y) + 4 * (m * TwoAverages.h0 - dir.real (Both a b c Y)) ≤ al17 m := by
  have hπ := pi_pos
  suffices H : 17 * dir.real (Beaten a b c Y) + 4 * (Y.card * TwoAverages.h0 - dir.real (Both a b c Y)) ≤ al17 Y.card by
    have h01 : 4 * TwoAverages.h0 ≤ 25 * (14291 / 10 ^ 6) := by have := (abs_le.1 h0_num).2; norm_num at this ⊢; linarith
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have := al17_step Y.card k
    have := mul_le_mul_of_nonneg_left h01 (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    push_cast
    linarith
  rcases Y.eq_empty_or_nonempty with rfl | ne
  · have e1 : Beaten a b c ∅ = ∅ := by ext p; simp [Beaten]
    have e2 : Both a b c ∅ = ∅ := by ext p; simp [Both]
    rw [e1, e2]; simp [al17]
  have ex : ∀ y : {y // y ∈ Y}, _ := fun y => mark_angle h (hY y.1 y.2).1 (hY y.1 y.2).2.1 (hY y.1 y.2).2.2.1 (hY y.1 y.2).2.2.2
  choose t ht1 ht2 using ex
  let Θ : Finset ℝ := Finset.univ.image t
  have inj : Function.Injective t := by
    intro y z e
    by_contra n
    have n1 : y.1 ≠ z.1 := fun e => n (Subtype.ext e)
    have := hne y.1 y.2 z.1 z.2 n1
    rcases ht2 y with a | a <;> rcases ht2 z with b | b <;> rw [e] at a
    · exact n1 (a.trans b.symm)
    · exact this (by rw [a, b, neg_neg])
    · exact this (by rw [a, b])
    · exact n1 (a.trans b.symm)
  have cΘ : Θ.card = Y.card := by rw [Finset.card_image_of_injective _ inj]; simp
  let s₀ := Θ.filter fun x => x < π / 2
  let s₁ := (Θ.filter fun x => ¬x < π / 2).image fun x => x - π / 2
  have mΘ : ∀ {x}, x ∈ Θ → (0 < x ∧ x < π / 2) ∨ (π / 2 < x ∧ x < π) := by
    intro x hx; obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx; exact ht1 y
  have eΘ : Ang s₀ s₁ = Θ := by
    ext x
    rw [mem_Ang]
    constructor
    · rintro (hx | ⟨z, hz, rfl⟩)
      · exact (Finset.mem_filter.1 hx).1
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
        rw [add_sub_cancel]; exact (Finset.mem_filter.1 hw).1
    · intro hx
      by_cases l : x < π / 2
      · exact Or.inl (Finset.mem_filter.2 ⟨hx, l⟩)
      · exact Or.inr ⟨x - π / 2, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, l⟩), by ring⟩
  have c2 : s₀.card + s₁.card = Y.card := by
    rw [← cΘ, Finset.card_image_of_injective _ (sub_left_injective), Finset.card_filter_add_card_filter_not]
  have ne' : (Ang s₀ s₁).Nonempty := by
    rw [eΘ, ← Finset.card_pos, cΘ]; exact ne.card_pos
  have L := local_ang h ne' (fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      rcases mΘ h1 with h | h
      · exact h
      · linarith [h.1])
    (fun x hx => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
      rcases mΘ h1 with h | h
      · exact absurd h.2 h2
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩)
  rw [c2, eΘ] at L
  have ev : ∀ (p : E) (P : ℝ → Prop), (∃ y ∈ Y, P (⟪p, y⟫_ℝ ^ 2)) ↔ ∃ x ∈ Θ, P (⟪p, at' b c x⟫_ℝ ^ 2) := by
    intro p P
    have e : ∀ y : {y // y ∈ Y}, ⟪p, y.1⟫_ℝ ^ 2 = ⟪p, at' b c (t y)⟫_ℝ ^ 2 := fun y => by
      rcases ht2 y with a | a
      · exact congrArg (fun z => ⟪p, z⟫_ℝ ^ 2) a
      · refine (congrArg (fun z => ⟪p, z⟫_ℝ ^ 2) a).trans ?_
        simp only [inner_neg_right, neg_sq]
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨t ⟨y, hy⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), by rwa [← e ⟨y, hy⟩]⟩
    · rintro ⟨x, hx, h⟩
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨y.1, y.2, by rwa [e]⟩
  have e1 : Beaten a b c Y = BeatA a b c Θ := by
    ext p; simp only [Beaten, BeatA, Set.mem_ofPred_eq, ev p fun X => ⟪p, a⟫_ℝ ^ 2 < X]
  have e2 : Both a b c Y = BothA a b c Θ := by
    ext p; simp only [Both, BothA, Cand, Set.mem_ofPred_eq, ev p fun X => ‖p‖ ^ 2 < 3 * X]
  rw [e1, e2]; exact L

end OddCycles
