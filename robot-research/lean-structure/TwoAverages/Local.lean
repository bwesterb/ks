import TwoAverages.Table

/-! # The local bound (3) -/

namespace TwoAverages

open MeasureTheory Real TenRequired SharedWinner WeightedWinners
open TriangleRules (E)
open Polygon Mates PatternRule
open scoped InnerProductSpace

set_option maxRecDepth 100000

/-! ### Marks in both quarters: the function `T` of the text -/

/-- `T(s) = 10 f(s/2) - 5s/(π√2) - D(s)`, `D(s) = (4 K(s/4) - 2 K(s/2))/π`. -/
noncomputable def TT (s : ℝ) : ℝ := 10 * gapf (s / 2) - 5 * s / (π * √2) - (4 * K (s / 4) - 2 * K (s / 2)) / π

/-- `48 · 10¹² T` at the knot `j π/240`, from above. -/
def tI (j : ℕ) : ℤ := 48000 * FI.getD j 0 - 707106781180 * j - 192 * (kT.getD j 0 - 20000) +
  if 2 * j ≤ 240 then 96 * (kT.getD (2 * j) 0 + 20000) else 0

theorem t_checked : ∀ j < 241, tI j + tI (240 - j) ≤ -8449728000000 ∧ tI j ≤ -4115616000000 := by decide +kernel

noncomputable def tv (j : ℕ) : ℝ := (tI j : ℤ) / (48 * 10 ^ 12)

lemma sqrt_two_num : (70710678118 / 10 ^ 11 : ℝ) ≤ 1 / √2 ∧ 1 / √2 ≤ 70710678119 / 10 ^ 11 := by
  have s : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have p : 0 < √2 := by positivity
  have e : 1 / √2 = √2 / 2 := by field_simp; linarith
  rw [e]; constructor <;> norm_num <;> nlinarith

/-- `T` between two knots. -/
lemma TT_cell {j : ℕ} (hj : j < 240) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    TT ((j + w) * (2 * hD)) ≤ (1 - w) * tv j + w * tv (j + 1) + 1.05 / 10 ^ 5 := by
  have hπ := pi_pos
  have hp := hD_pos
  have q : 240 * hD = π / 2 := by unfold hD; ring
  have j1 : (j:ℝ) + 1 ≤ 240 := by exact_mod_cast hj
  have j0 : (0:ℝ) ≤ j := by positivity
  -- the three terms
  have a := gapf_interp (j * hD) hD w w0 w1
  have a1 := mul_le_mul_of_nonneg_left (gapf_le hj.le) (sub_nonneg.2 w1)
  have a2 := mul_le_mul_of_nonneg_left (gapf_le (show j + 1 ≤ 240 by omega)) w0
  rw [show (j:ℝ) * hD + hD = (j + 1 : ℕ) * hD by push_cast; ring] at a
  have b := K_interp (x := j * (hD / 2)) (h := hD / 2) w0 w1
  rw [show (j:ℝ) * (hD / 2) + hD / 2 = (j + 1 : ℕ) * (hD / 2) by push_cast; ring] at b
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
  have val : ∀ i : ℕ, i ≤ 240 → 10 * Fv i - i / 48 * (70710678118 / 10 ^ 11) - 4 * (kv i - 2 / 10 ^ 8) +
      2 * (if 2 * i ≤ 240 then kv (2 * i) + 2 / 10 ^ 8 else 0) = tv i := by
    intro i hi
    unfold tv tI Fv kv
    split <;> push_cast <;> ring
  have c1 := mul_le_mul_of_nonneg_left (two j hj.le) (sub_nonneg.2 w1)
  have c2 := mul_le_mul_of_nonneg_left (two (j + 1) (by omega)) w0
  have b1 := mul_le_mul_of_nonneg_left (abs_le.1 (K_table hj.le)).1 (sub_nonneg.2 w1)
  have b2 := mul_le_mul_of_nonneg_left (abs_le.1 (K_table (show j + 1 ≤ 240 by omega))).1 w0
  rw [← val j hj.le, ← val (j + 1) (by omega)]
  have e1 : (j + w) * (2 * hD) / 2 = j * hD + w * hD := by ring
  have e2 : (j + w) * (2 * hD) / 4 = j * (hD / 2) + w * (hD / 2) := by ring
  have e3 : (1 - w) * (j * hD) + w * ((j + 1 : ℕ) * hD) = j * hD + w * hD := by push_cast; ring
  rw [e3] at c
  unfold TT
  rw [e1, e2]
  have e4 : 5 * ((j + w) * (2 * hD)) / (π * √2) = (j + w) / 48 * (1 / √2) := by unfold hD; field_simp; ring
  rw [e4]
  have l : (j + w) / 48 * (70710678118 / 10 ^ 11) ≤ (j + w) / 48 * (1 / √2) :=
    mul_le_mul_of_nonneg_left sqrt_two_num.1 (by positivity)
  have b' := div_le_div_of_nonneg_right b hπ.le
  have c' := div_le_div_of_nonneg_right c hπ.le
  have b'' : ((1 - w) * K (j * (hD / 2)) + w * K ((j + 1 : ℕ) * (hD / 2)) - 1.155 / 8 * (hD / 2) ^ 2) / π =
      (1 - w) * (K (j * (hD / 2)) / π) + w * (K ((j + 1 : ℕ) * (hD / 2)) / π) - 1.155 / 32 * (hD ^ 2 / π) := by ring
  have c'' : ((1 - w) * K (j * hD) + w * K ((j + 1 : ℕ) * hD)) / π = (1 - w) * (K (j * hD) / π) + w * (K ((j + 1 : ℕ) * hD) / π) := by
    ring
  rw [b''] at b'; rw [c''] at c'
  have err : 1 / (2 * π) / 8 * hD ^ 2 = 1 / 16 * (hD ^ 2 / π) := by field_simp; norm_num
  rw [err] at a
  have small : hD ^ 2 / π ≤ 1.36355 / 10 ^ 5 := by
    have : hD ^ 2 / π = π / 230400 := by unfold hD; field_simp; norm_num
    rw [this]; have := pi_lt_d4; linarith
  have e5 : (4 * K (j * (hD / 2) + w * (hD / 2)) - 2 * K (j * hD + w * hD)) / π =
      4 * (K (j * (hD / 2) + w * (hD / 2)) / π) - 2 * (K (j * hD + w * hD) / π) := by ring
  rw [e5]
  push_cast at *
  linarith

lemma cell {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ π) : ∃ j < 240, ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ s = ((j:ℕ) + w) * (2 * hD) := by
  have hp := hD_pos
  have q : 240 * (2 * hD) = π := by unfold hD; ring
  rcases h1.eq_or_lt with rfl | h1
  · exact ⟨239, by norm_num, 1, by norm_num, le_rfl, by rw [← q]; push_cast; ring⟩
  · have d0 : 0 ≤ s / (2 * hD) := by positivity
    refine ⟨⌊s / (2 * hD)⌋₊, ?_, s / (2 * hD) - ⌊s / (2 * hD)⌋₊, sub_nonneg.2 (Nat.floor_le d0), ?_, ?_⟩
    · rw [Nat.floor_lt d0, div_lt_iff₀ (by positivity)]; push_cast; linarith
    · linarith [Nat.lt_floor_add_one (s / (2 * hD))]
    · field_simp; ring

lemma TT_single {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ π) : TT s ≤ -0.0857315 := by
  obtain ⟨j, hj, w, w0, w1, rfl⟩ := cell h0 h1
  refine (TT_cell hj w0 w1).trans ?_
  have b : ∀ i < 241, tv i ≤ -0.085742 := fun i hi => by
    have := (t_checked i hi).2
    have : ((tI i : ℤ) : ℝ) ≤ -4115616000000 := by exact_mod_cast this
    unfold tv; rw [div_le_iff₀ (by norm_num)]; linarith
  have a1 := mul_le_mul_of_nonneg_left (b j (by omega)) (sub_nonneg.2 w1)
  have a2 := mul_le_mul_of_nonneg_left (b (j + 1) (by omega)) w0
  linarith

lemma TT_pair {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ π) : TT s + TT (π - s) ≤ -0.176015 := by
  obtain ⟨j, hj, w, w0, w1, rfl⟩ := cell h0 h1
  have e : π - (j + w) * (2 * hD) = ((239 - j : ℕ) + (1 - w)) * (2 * hD) := by
    rw [Nat.cast_sub (by omega)]; unfold hD; push_cast; ring
  rw [e]
  have a := TT_cell hj w0 w1
  have b := TT_cell (show 239 - j < 240 by omega) (sub_nonneg.2 w1) (by linarith)
  rw [show 239 - j + 1 = 240 - j by omega] at b
  have t : ∀ i < 241, tv i + tv (240 - i) ≤ -0.176036 := fun i hi => by
    have := (t_checked i hi).1
    have : ((tI i : ℤ) : ℝ) + ((tI (240 - i) : ℤ) : ℝ) ≤ -8449728000000 := by exact_mod_cast this
    unfold tv; rw [← add_div, div_le_iff₀ (by norm_num)]; linarith
  have t1 := mul_le_mul_of_nonneg_left (t j (by omega)) (sub_nonneg.2 w1)
  have t2 := mul_le_mul_of_nonneg_left (t (j + 1) (by omega)) w0
  rw [show 240 - (j + 1) = 239 - j by omega] at t2
  linarith

/-! ### The bound in angles -/

/-- The marks: `s₀` in the first quarter, `s₁` in the second, from its beginning. -/
noncomputable def Ang (s₀ s₁ : Finset ℝ) : Finset ℝ := s₀ ∪ s₁.image fun x => π / 2 + x

lemma mem_Ang {s₀ s₁ : Finset ℝ} {t : ℝ} : t ∈ Ang s₀ s₁ ↔ t ∈ s₀ ∨ ∃ x ∈ s₁, t = π / 2 + x := by
  simp only [Ang, Finset.mem_union, Finset.mem_image, eq_comm]

def BeatA (a b c : E) (Θ : Finset ℝ) : Set E :=
  {p | ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ∃ t ∈ Θ, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2}

def BothA (a b c : E) (Θ : Finset ℝ) : Set E :=
  {p | Cand p a ∧ (Cand p b ∨ Cand p c) ∧ ∃ t ∈ Θ, Cand p (at' b c t)}

section
variable {a b c : E} (h : Frame a b c) {s₀ s₁ : Finset ℝ} (h0 : ∀ x ∈ s₀, 0 < x ∧ x < π / 2) (h1 : ∀ x ∈ s₁, 0 < x ∧ x < π / 2)
include h

lemma beat_le {Q₀ Q₁ : ℝ} (H₀ : QB s₀ Q₀) (H₁ : QB s₁ Q₁) (h0 : ∀ x ∈ s₀, 0 < x ∧ x < π / 2)
    (h1 : ∀ x ∈ s₁, 0 < x ∧ x < π / 2) : dir.real (BeatA a b c (Ang s₀ s₁)) ≤ Q₀ + Q₁ - 2 / 3 := by
  refine le_trans (measureReal_mono (μ := dir) ?_) (lost_gen h (fun t : {t // t ∈ Ang s₀ s₁} => t.1) s₀ s₁ H₀ H₁ h0 h1
    fun t => mem_Ang.1 t.2)
  rintro p ⟨p1, p2, t, ht, p3⟩
  refine ⟨⟨0, ?_, ?_⟩, ⟨t, ht⟩, ?_⟩
  · simpa [at'] using p1
  · simpa [at'] using p2
  · simpa using p3

lemma both_eq {Θ : Finset ℝ} (ne : Θ.Nonempty) : dir.real (BothA a b c Θ) = (∫ u in (0:ℝ)..π, LL Θ ne u) / π := by
  rw [eq_div_iff pi_pos.ne', mul_comm]; exact both_real h Θ ne

/-- The right side of (3) for `m = r`. -/
noncomputable def al (r : ℕ) : ℝ := 7 * ((1463 * min 2 (r:ℝ) + 1341 * (r - 2 : ℕ)) / 10 ^ 5)

omit h in
lemma al_num : al 1 = 0.10241 ∧ al 2 = 0.20482 ∧ ∀ k : ℕ, al (k + 3) = 0.29869 + 0.09387 * k := by
  refine ⟨by unfold al; norm_num, by unfold al; norm_num, fun k => ?_⟩
  unfold al
  rw [show k + 3 - 2 = k + 1 by omega, min_eq_left (by push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])]
  push_cast; ring

omit h in
lemma F_val (j : ℕ) (hj : j ≤ 240) {v : ℤ} (hv : FI.getD j 0 = v) {x : ℝ} (hx : x = j * (π / 480)) : gapf x ≤ v / 10 ^ 10 := by
  rw [hx]; have := gapf_le hj; unfold Fv at this; rwa [hv] at this

/-- All marks in the first quarter. -/
lemma one_quarter (ne : s₀.Nonempty) (h0 : ∀ x ∈ s₀, 0 < x ∧ x < π / 2) :
    5 * dir.real (BeatA a b c (Ang s₀ ∅)) + (s₀.card * TwoAverages.h0 - dir.real (BothA a b c (Ang s₀ ∅))) ≤ al s₀.card := by
  have hπ := pi_pos
  obtain ⟨t, ht⟩ := id ne
  have t0 := h0 t ht
  have ne' : (Ang s₀ ∅).Nonempty := ⟨t, mem_Ang.2 (Or.inl ht)⟩
  -- the second experiment
  have lo : 0.064724 ≤ dir.real (BothA a b c (Ang s₀ ∅)) := by
    rw [both_eq h ne', le_div_iff₀ hπ]
    have := LL_one ne' (mem_Ang.2 (Or.inl ht)) t0.1.le t0.2.le
    have m := K_mid (x := t / 2) (y := (π / 2 - t) / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show (t / 2 + (π / 2 - t) / 2) / 2 = (120 : ℕ) * (hD / 2) by unfold hD; push_cast; ring] at m
    have k := (abs_le.1 (K_table (show 120 ≤ 240 by norm_num))).1
    have : kv 120 = 16181031051 / 10 ^ 12 := by unfold kv; rw [show kT.getD 120 0 = 16181031051 by decide +kernel]; norm_num
    rw [this, neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hπ] at k
    push_cast at m
    norm_num at k ⊢
    linarith
  -- the first experiment
  have W : ∀ {c'}, c' ∈ Set.Icc 0 (π / 2) → _ := fun hc => beat_le h (qb_tangent h0 hc) qb_empty h0 (by simp)
  have hh := abs_le.1 h0_num
  obtain ⟨a1, a2, a3⟩ := al_num
  obtain ⟨r, hr⟩ : ∃ r, s₀.card = r + 1 := ⟨s₀.card - 1, by have := ne.card_pos; omega⟩
  rw [hr] at W ⊢
  match r, hr with
  | 0, _ =>
    have w := W (c' := π / 4) ⟨by linarith, by linarith⟩
    have f := F_val 120 (by norm_num) (v := 1744428602) (by decide +kernel) (x := π / 4) (by push_cast; ring)
    rw [zero_add, a1]
    have e : ∀ A F : ℝ, A / π * (π / 2) + (F - π / 4 * (A / π)) * (((0 + 1 : ℕ) : ℝ) + 1) = 2 * F := fun A F => by
      push_cast; field_simp; ring
    rw [e] at w
    norm_num at f hh ⊢; linarith [hh.2]
  | 1, _ =>
    have w := W (c' := π / 6) ⟨by linarith, by linarith⟩
    have f := F_val 80 (by norm_num) (v := 1171698956) (by decide +kernel) (x := π / 6) (by push_cast; ring)
    rw [show 1 + 1 = 2 by norm_num, a2]
    have e : ∀ A F : ℝ, A / π * (π / 2) + (F - π / 6 * (A / π)) * (((1 + 1 : ℕ) : ℝ) + 1) = 3 * F := fun A F => by
      push_cast; field_simp; ring
    rw [e] at w
    norm_num at f hh ⊢; linarith [hh.2]
  | k + 2, _ =>
    have w := W (c' := π / 8) ⟨by linarith, by linarith⟩
    have f := F_val 60 (by norm_num) (v := 881024551) (by decide +kernel) (x := π / 8) (by push_cast; ring)
    rw [show k + 2 + 1 = k + 3 by norm_num, a3]
    have e : ∀ A F : ℝ, A / π * (π / 2) + (F - π / 8 * (A / π)) * (((k + 3 : ℕ) : ℝ) + 1) = 4 * F + k * (F - A / 8) := fun A F => by
      push_cast; field_simp; ring
    rw [show k + 2 + 1 = k + 3 by norm_num, e] at w
    have wv : 0.6999 ≤ wave 1 (π / 8 / 2) := by
      have c1 : 0.98 ≤ cos (π / 8 / 2) := by
        have := one_sub_sq_div_two_le_cos (x := π / 8 / 2)
        have := pi_lt_d2
        nlinarith
      unfold wave
      have p : 0 < √(1 + (1 * cos (π / 8 / 2)) ^ 2) := by positivity
      rw [le_div_iff₀ p, one_mul]
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [mul_pow, sq_sqrt (by positivity)]
      nlinarith
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have g := mul_le_mul_of_nonneg_left (show gapf (π / 8) - wave 1 (π / 8 / 2) / 8 ≤ 0.00065 by norm_num at f; linarith) k0
    have g2 := mul_le_mul_of_nonneg_left hh.2 k0
    push_cast
    norm_num at f hh g2 ⊢; linarith [hh.2]

/-- Marks in both quarters. -/
lemma two_quarters (ne₀ : s₀.Nonempty) (ne₁ : s₁.Nonempty) (h0 : ∀ x ∈ s₀, 0 < x ∧ x < π / 2) (h1 : ∀ x ∈ s₁, 0 < x ∧ x < π / 2) :
    5 * dir.real (BeatA a b c (Ang s₀ s₁)) + ((s₀.card + s₁.card : ℕ) * TwoAverages.h0 - dir.real (BothA a b c (Ang s₀ s₁))) ≤
      al (s₀.card + s₁.card) := by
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
  have key : 5 * dir.real (BeatA a b c (Ang s₀ s₁)) - (∫ u in (0:ℝ)..π, LL (Ang s₀ s₁) ne' u) / π ≤
      5 * (1 / √2 - 2 / 3) + TT S + TT R := by
    unfold TT
    have e : (x' - x) / (π * √2) + (y' - y) / (π * √2) = 1 / √2 - S / (π * √2) - R / (π * √2) := by
      rw [hS, hR]; field_simp; ring
    have l2 : ((4 * K (S / 4) - 2 * K (S / 2)) + (4 * K (R / 4) - 2 * K (R / 2))) / π ≤ (∫ u in (0:ℝ)..π, LL (Ang s₀ s₁) ne' u) / π := by
      refine le_trans (div_le_div_of_nonneg_right ?_ hπ.le) l; linarith
    rw [add_div] at l2
    have e2 : ∀ S : ℝ, 5 * S / (π * √2) = 5 * (S / (π * √2)) := fun S => by ring
    rw [e2, e2]
    linarith
  have S0 : 0 ≤ S := by linarith
  have R0 : 0 ≤ R := by linarith
  have S1 : S ≤ π := by linarith
  have R1 : R ≤ π := by linarith
  have c0 := ne₀.card_pos; have c1 := ne₁.card_pos
  have q := sqrt_two_num.2
  have hh := abs_le.1 h0_num
  obtain ⟨-, a2, a3⟩ := al_num
  by_cases two : s₀.card + s₁.card = 2
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (show s₀.card = 1 by omega)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show s₁.card = 1 by omega)
    have ex : x = x' := by
      rw [hu, Finset.mem_singleton] at mx mx'; rw [mx, mx']
    have ey : y = y' := by
      rw [hv, Finset.mem_singleton] at my my'; rw [my, my']
    have : R = π - S := by rw [hS, hR, ex, ey]; ring
    rw [two, a2]
    have p := TT_pair S0 S1
    rw [this] at key
    push_cast
    norm_num at p hh ⊢; linarith [hh.2]
  · obtain ⟨k, hk⟩ : ∃ k, s₀.card + s₁.card = k + 3 := ⟨s₀.card + s₁.card - 3, by omega⟩
    rw [hk, a3]
    have p1 := TT_single S0 S1
    have p2 := TT_single R0 R1
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have g2 := mul_le_mul_of_nonneg_left hh.2 k0
    push_cast
    norm_num at p1 p2 hh g2 ⊢; linarith [hh.2]

end

/-- Turning the frame by a quarter exchanges the two quarters. -/
lemma turn_ang {b c : E} (p : E) (s₀ s₁ : Finset ℝ) (P : ℝ → Prop) :
    (∃ t ∈ Ang s₀ s₁, P (⟪p, at' b c t⟫_ℝ ^ 2)) ↔ ∃ t ∈ Ang s₁ s₀, P (⟪p, at' c (-b) t⟫_ℝ ^ 2) := by
  have e1 : ∀ x, ⟪p, at' b c x⟫_ℝ ^ 2 = ⟪p, at' c (-b) (π / 2 + x)⟫_ℝ ^ 2 := fun x => by
    rw [inner_at, inner_at, inner_neg_right, add_comm (π / 2), cos_add_pi_div_two, sin_add_pi_div_two]; ring
  have e2 : ∀ x, ⟪p, at' b c (π / 2 + x)⟫_ℝ ^ 2 = ⟪p, at' c (-b) x⟫_ℝ ^ 2 := fun x => by
    rw [inner_at, inner_at, inner_neg_right, add_comm (π / 2), cos_add_pi_div_two, sin_add_pi_div_two]; ring
  constructor
  · rintro ⟨t, ht, h⟩
    rcases mem_Ang.1 ht with ht | ⟨x, hx, rfl⟩
    · exact ⟨π / 2 + t, mem_Ang.2 (Or.inr ⟨t, ht, rfl⟩), by rwa [← e1]⟩
    · exact ⟨x, mem_Ang.2 (Or.inl hx), by rwa [← e2]⟩
  · rintro ⟨t, ht, h⟩
    rcases mem_Ang.1 ht with ht | ⟨x, hx, rfl⟩
    · exact ⟨π / 2 + t, mem_Ang.2 (Or.inr ⟨t, ht, rfl⟩), by rwa [e2]⟩
    · exact ⟨x, mem_Ang.2 (Or.inl hx), by rwa [e1]⟩

theorem local_ang {a b c : E} (h : Frame a b c) {s₀ s₁ : Finset ℝ} (ne : (Ang s₀ s₁).Nonempty)
    (h0 : ∀ x ∈ s₀, 0 < x ∧ x < π / 2) (h1 : ∀ x ∈ s₁, 0 < x ∧ x < π / 2) :
    5 * dir.real (BeatA a b c (Ang s₀ s₁)) + ((s₀.card + s₁.card : ℕ) * TwoAverages.h0 - dir.real (BothA a b c (Ang s₀ s₁))) ≤
      al (s₀.card + s₁.card) := by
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

/-- A unit vector orthogonal to `a` as a mark. -/
lemma mark_angle {a b c y : E} (h : Frame a b c) (ny : ‖y‖ = 1) (ha : ⟪a, y⟫_ℝ = 0) (hb : ⟪b, y⟫_ℝ ≠ 0) (hc : ⟪c, y⟫_ℝ ≠ 0) :
    ∃ t, ((0 < t ∧ t < π / 2) ∨ (π / 2 < t ∧ t < π)) ∧ (y = at' b c t ∨ y = -at' b c t) := by
  have hπ := pi_pos
  have sq := norm_sq' h y
  rw [ny, real_inner_comm a y, ha, real_inner_comm b y, real_inner_comm c y] at sq
  have key : ∀ σ : ℝ, σ ^ 2 = 1 → 0 < σ * ⟪c, y⟫_ℝ → ∃ t, ((0 < t ∧ t < π / 2) ∨ (π / 2 < t ∧ t < π)) ∧ σ • y = at' b c t := by
    intro σ s1 s2
    have b1 : (σ * ⟪b, y⟫_ℝ) ^ 2 + (σ * ⟪c, y⟫_ℝ) ^ 2 = 1 := by rw [mul_pow, mul_pow, s1]; linarith
    set B := σ * ⟪b, y⟫_ℝ with hB
    set C := σ * ⟪c, y⟫_ℝ with hC
    have B0 : B ≠ 0 := mul_ne_zero (fun e => by rw [e] at s1; norm_num at s1) hb
    have b2 : -1 < B ∧ B < 1 := by constructor <;> nlinarith [mul_pos s2 s2]
    have ct := cos_arccos b2.1.le b2.2.le
    have st : sin (arccos B) = C := by
      rw [sin_arccos, show 1 - B ^ 2 = C ^ 2 by linarith, sqrt_sq s2.le]
    refine ⟨arccos B, ?_, ?_⟩
    · rcases lt_or_gt_of_ne B0 with l | l
      · right
        exact ⟨by rw [← not_le, arccos_le_pi_div_two]; linarith, by
          refine lt_of_le_of_ne (arccos_le_pi _) fun e => ?_
          rw [e, cos_pi] at ct; linarith⟩
      · left; exact ⟨arccos_pos.2 b2.2, arccos_lt_pi_div_two.2 l⟩
    · unfold at'
      rw [ct, st]
      refine ext_inner_right ℝ fun w => ?_
      have e := StarBases.norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc y w
      rw [real_inner_smul_left, e, inner_add_left, real_inner_smul_left, real_inner_smul_left, hB, hC,
        real_inner_comm a y, real_inner_comm b y, real_inner_comm c y, ha] 
      simp only [real_inner_comm w]
      ring
  rcases lt_or_gt_of_ne hc with l | l
  · obtain ⟨t, h1, h2⟩ := key (-1) (by norm_num) (by linarith)
    exact ⟨t, h1, Or.inr (by rw [← h2]; simp)⟩
  · obtain ⟨t, h1, h2⟩ := key 1 (by norm_num) (by linarith)
    exact ⟨t, h1, Or.inl (by rw [← h2]; simp)⟩

/-- **The local bound (3) of 045.** -/
theorem localBound : LocalBound := by
  intro a b c Y m h hm hY hne
  have hπ := pi_pos
  have h00 : 0 ≤ TwoAverages.h0 := by have := (abs_le.1 h0_num).1; norm_num at this; linarith
  have h01 : TwoAverages.h0 ≤ 7 * (1276 / 10 ^ 5) := by have := (abs_le.1 h0_num).2; norm_num at this ⊢; linarith
  have red : 5 * dir.real (Beaten a b c Y) + (Y.card * TwoAverages.h0 - dir.real (Both a b c Y)) ≤ al Y.card → 
      5 * dir.real (Beaten a b c Y) + (m * TwoAverages.h0 - dir.real (Both a b c Y)) ≤ 7 * (allowed m Y.card / 10 ^ 5) := by
    intro H
    have : (0:ℝ) ≤ m - Y.card := sub_nonneg.2 (by exact_mod_cast hm)
    have := mul_le_mul_of_nonneg_left h01 this
    unfold allowed; unfold al at H
    push_cast
    linarith
  refine red ?_
  rcases Y.eq_empty_or_nonempty with rfl | ne
  · have e1 : Beaten a b c ∅ = ∅ := by ext p; simp [Beaten]
    have e2 : Both a b c ∅ = ∅ := by ext p; simp [Both]
    rw [e1, e2]; simp [al]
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

end TwoAverages
