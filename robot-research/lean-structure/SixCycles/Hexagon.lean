import SixCycles.BoxSound
import SixCycles.BoxRun
import SixCycles.Statement

/-!
# The ring of six rays: the sum of the six losses is at least 0.920

Math-model 031d, used in 046c.  `ThreeBowTies.Rows.six_all` had 0.530.  The smallest value is about 0.934.  By the symmetries of
the sum `a ≥ b ≥ |c|` is enough.
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace SixCycles

open ThreeBowTies ThreeBowTies.Boxes WeightedWinners

lemma lt_one' {y : ℝ} (h : y ^ 2 < 1) : y < 1 := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one y).1 h)).2

lemma cast_lim : ((15435038720:ℕ):ℝ) / 16777216000 = 0.92 := by norm_num

/-- `i = ⌊n y⌋` in boxes of width `w = 4096/n`. -/
lemma in_cell {n w : ℕ} (hn : n * w = 4096) {y : ℝ} (h0 : 0 ≤ y) :
    ((w * ⌊n * y⌋₊ : ℕ):ℝ) ≤ 4096 * y ∧ 4096 * y ≤ ((w * ⌊n * y⌋₊ + w : ℕ):ℝ) := by
  have e : (n:ℝ) * w = 4096 := by exact_mod_cast hn
  have w0 : (0:ℝ) ≤ w := Nat.cast_nonneg _
  have h1 := Nat.floor_le (a := (n:ℝ) * y) (by positivity)
  have h2 := (Nat.lt_floor_add_one ((n:ℝ) * y)).le
  constructor
  · push_cast; nlinarith [mul_le_mul_of_nonneg_left h1 w0]
  · push_cast; nlinarith [mul_le_mul_of_nonneg_left h2 w0]

lemma cell_ok {n w : ℕ} (hn : n * w = 4096) {a b c p0 p2 p4 : ℝ} (H : SixN false a b c p0 p2 p4) (ab : b ≤ a) (bc : c ≤ b) (c0 : 0 ≤ c)
    (h : cell false w ⌊n * a⌋₊ ⌊n * b⌋₊ ⌊n * c⌋₊ = true) : 0.92 ≤ S6 a b c p0 p2 p4 := by
  obtain ⟨a1, a2⟩ := in_cell hn ((c0.trans bc).trans ab)
  obtain ⟨b1, b2⟩ := in_cell hn (c0.trans bc)
  obtain ⟨c1, c2⟩ := in_cell hn c0
  rw [← cast_lim]
  exact runN_ok H ab bc 40 _ _ _ _ _ _ h a1 a2 b1 b2 c1 c2

lemma ordered_minus {a b c p0 p2 p4 : ℝ} (H : SixN false a b c p0 p2 p4) (ab : b ≤ a) (bc : c ≤ b) (c0 : 0 ≤ c) :
    0.92 ≤ S6 a b c p0 p2 p4 := by
  have b0 := c0.trans bc
  have a0 := b0.trans ab
  have lt8 : ∀ {y : ℝ}, 0 ≤ y → y ^ 2 < 1 → ⌊((8:ℕ):ℝ) * y⌋₊ < 8 := fun {y} y0 y1 => by
    rw [Nat.floor_lt (by positivity)]; push_cast; linarith [lt_one' y1]
  have mono : ⌊((8:ℕ):ℝ) * b⌋₊ ≤ ⌊((8:ℕ):ℝ) * a⌋₊ := Nat.floor_mono (by push_cast; linarith)
  have r := rest
  rw [List.all_eq_true] at r
  replace r := r _ (List.mem_range.2 (lt8 a0 H.a1))
  rw [List.all_eq_true] at r
  replace r := r _ (List.mem_range.2 (Nat.lt_succ_of_le mono))
  rw [List.all_eq_true] at r
  replace r := r _ (List.mem_range.2 (lt8 c0 H.c1))
  rw [Bool.or_eq_true] at r
  rcases r with r | r
  swap
  · exact cell_ok (n := 8) (w := 512) (by norm_num) H ab bc c0 r
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at r
  obtain ⟨⟨r1, r2⟩, r3⟩ := r
  have fine : ∀ {y : ℝ} {i : ℕ}, 0 ≤ y → ⌊((8:ℕ):ℝ) * y⌋₊ = i → 8 * i ≤ ⌊((64:ℕ):ℝ) * y⌋₊ ∧ ⌊((64:ℕ):ℝ) * y⌋₊ < 8 * i + 8 := by
    intro y i y0 e
    rw [Nat.floor_eq_iff (by positivity)] at e
    obtain ⟨e1, e2⟩ := e
    push_cast at e1 e2
    constructor
    · rw [Nat.le_floor_iff (by positivity)]; push_cast; linarith
    · rw [Nat.floor_lt (by positivity)]; push_cast; linarith
  obtain ⟨i1, i2⟩ := fine a0 r1
  obtain ⟨j1, j2⟩ := fine b0 r2
  have k12 : 24 ≤ ⌊((64:ℕ):ℝ) * c⌋₊ ∧ ⌊((64:ℕ):ℝ) * c⌋₊ < 40 := by
    rcases r3 with r3 | r3 <;> obtain ⟨k1, k2⟩ := fine c0 r3 <;> omega
  obtain ⟨k1, k2⟩ := k12
  refine cell_ok (n := 64) (w := 64) (by norm_num) H ab bc c0 ?_
  generalize ⌊((64:ℕ):ℝ) * a⌋₊ = i at *
  generalize ⌊((64:ℕ):ℝ) * b⌋₊ = j at *
  generalize ⌊((64:ℕ):ℝ) * c⌋₊ = k at *
  have := small_ok (m := 128 * (i - 48) + 16 * (j - 48) + (k - 24)) (by omega)
  unfold small at this
  rwa [show 48 + (128 * (i - 48) + 16 * (j - 48) + (k - 24)) / 128 = i by omega,
    show 48 + (128 * (i - 48) + 16 * (j - 48) + (k - 24)) / 16 % 8 = j by omega,
    show 24 + (128 * (i - 48) + 16 * (j - 48) + (k - 24)) % 16 = k by omega] at this

lemma ordered {a b c p0 p2 p4 : ℝ} (H : Six a b c p0 p2 p4) (ab : b ≤ a) (bc : |c| ≤ b) : 0.92 ≤ S6 a b c p0 p2 p4 := by
  rcases le_total 0 c with c0 | c0
  · rw [abs_of_nonneg c0] at bc
    refine ordered_minus ⟨H.a1, H.b1, H.c1, ?_, ?_, ?_, H.l0, H.l2, H.l4⟩ ab bc c0 <;> simp only [sgn, Bool.cond_false]
    · linear_combination H.e2
    · linear_combination H.e4
    · linear_combination H.e0
  · rw [abs_of_nonpos c0] at bc
    have H' : SixN true a b (-c) p0 p2 p4 := by
      refine ⟨H.a1, H.b1, by rw [neg_sq]; exact H.c1, ?_, ?_, ?_, H.l0, H.l2, H.l4⟩ <;> simp only [sgn, Bool.cond_true]
      · linear_combination H.e2
      · linear_combination H.e4
      · linear_combination H.e0
    have b0 : 0 ≤ b := by linarith
    have := runN_ok H' ab bc 40 _ _ _ _ _ _ plus (by push_cast; linarith) (by push_cast; linarith [lt_one' H.a1]) (by push_cast; linarith)
      (by push_cast; linarith [lt_one' H.b1]) (by push_cast; linarith) (by push_cast; linarith [lt_one' H'.c1])
    rw [cast_lim] at this
    unfold S6 at this ⊢
    rwa [neg_sq] at this

/-! ### The symmetries -/

lemma swap1 {a b c p0 p2 p4 : ℝ} (H : Six a b c p0 p2 p4) : Six b a c p4 p2 p0 :=
  ⟨H.b1, H.a1, H.c1, by linear_combination H.e2, H.e0, H.e4, H.l4, H.l2, H.l0⟩
lemma swap2 {a b c p0 p2 p4 : ℝ} (H : Six a b c p0 p2 p4) : Six a c b p2 p0 p4 :=
  ⟨H.a1, H.c1, H.b1, H.e0, by linear_combination H.e4, H.e2, H.l2, H.l0, H.l4⟩
lemma flip1 {a b c p0 p2 p4 : ℝ} (H : Six a b c p0 p2 p4) : Six (-a) (-b) c p0 p2 p4 :=
  ⟨by rw [neg_sq]; exact H.a1, by rw [neg_sq]; exact H.b1, H.c1, by linear_combination H.e2, by linear_combination H.e4,
    by linear_combination H.e0, H.l0, H.l2, H.l4⟩
lemma S6_swap1 (a b c p0 p2 p4 : ℝ) : S6 b a c p4 p2 p0 = S6 a b c p0 p2 p4 := by unfold S6; ring
lemma S6_swap2 (a b c p0 p2 p4 : ℝ) : S6 a c b p2 p0 p4 = S6 a b c p0 p2 p4 := by unfold S6; ring
lemma S6_flip1 (a b c p0 p2 p4 : ℝ) : S6 (-a) (-b) c p0 p2 p4 = S6 a b c p0 p2 p4 := by unfold S6; rw [neg_sq, neg_sq]

/-- **Six rays on a ring** (math-model 031d, there with 0.920). -/
theorem six_all {a b c p0 p2 p4 : ℝ} (H : Six a b c p0 p2 p4) : 0.92 ≤ S6 a b c p0 p2 p4 := by
  -- `|c| ≤ |b| ≤ |a|`: at most two signs to change
  have s3 : ∀ {a b c p0 p2 p4 : ℝ}, Six a b c p0 p2 p4 → |b| ≤ |a| → |c| ≤ |b| → 0.92 ≤ S6 a b c p0 p2 p4 := by
    intro a b c p0 p2 p4 H h1 h2
    have f2 : Six a (-b) (-c) p0 p2 p4 := swap1 (swap2 (flip1 (swap2 (swap1 H))))
    have e2 : S6 a (-b) (-c) p0 p2 p4 = S6 a b c p0 p2 p4 := by unfold S6; rw [neg_sq, neg_sq]
    have f3 : Six (-a) b (-c) p0 p2 p4 := swap2 (flip1 (swap2 H))
    have e3 : S6 (-a) b (-c) p0 p2 p4 = S6 a b c p0 p2 p4 := by unfold S6; rw [neg_sq, neg_sq]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb] at *; exact ordered H h1 h2
    · rw [abs_of_nonneg ha, abs_of_nonpos hb] at h1; rw [abs_of_nonpos hb] at h2
      rw [← e2]; exact ordered f2 h1 (by rwa [abs_neg])
    · rw [abs_of_nonpos ha, abs_of_nonneg hb] at h1; rw [abs_of_nonneg hb] at h2
      rw [← e3]; exact ordered f3 h1 (by rwa [abs_neg])
    · rw [abs_of_nonpos ha, abs_of_nonpos hb] at h1; rw [abs_of_nonpos hb] at h2
      rw [← S6_flip1]; exact ordered (flip1 H) h1 h2
  rcases le_total |a| |b| with ab | ab <;> rcases le_total |b| |c| with bc | bc <;> rcases le_total |a| |c| with ac | ac
  · have := s3 (swap1 (swap2 (swap1 H))) bc ab; unfold S6 at *; linarith
  · have := s3 (swap1 (swap2 (swap1 H))) bc ab; unfold S6 at *; linarith
  · have := s3 (swap2 (swap1 H)) bc ac; unfold S6 at *; linarith
  · have := s3 (swap1 H) ab ac; unfold S6 at *; linarith
  · have := s3 (swap1 (swap2 H)) ac ab; unfold S6 at *; linarith
  · have := s3 (swap2 H) ac bc; unfold S6 at *; linarith
  · have := s3 H ab bc; unfold S6 at *; linarith
  · have := s3 H ab bc; unfold S6 at *; linarith

/-- **The ring of six rays.** -/
theorem hexagon : Hexagon := by
  intro r h0 ho hp
  have o : ∀ i j : ZMod 6, i + 1 = j → ⟪r i, r j⟫_ℝ = 0 := fun i j e => e ▸ ho i
  have p : ∀ i j : ZMod 6, i + 2 = j → ∀ c : ℝ, r j ≠ c • r i := fun i j e => e ▸ hp i
  obtain ⟨a, b, c, ha, hb, hc, H⟩ := six (h0 0) (h0 1) (h0 2) (h0 3) (h0 4) (h0 5) (o 0 1 rfl) (o 1 2 rfl) (o 2 3 rfl) (o 3 4 rfl)
    (o 4 5 rfl) (o 5 0 rfl) (p 0 2 rfl) (p 2 4 rfl) (p 4 0 rfl)
  have h1 := six_all H
  unfold S6 at h1
  rw [ha, hb, hc] at h1
  have e : ∑ i : ZMod 6, Fd (r (i - 1)) (r (i + 1)) = Fd (r 5) (r 1) + Fd (r 0) (r 2) + Fd (r 1) (r 3) + Fd (r 2) (r 4) +
      Fd (r 3) (r 5) + Fd (r 4) (r 0) := Fin.sum_univ_six (fun i : ZMod 6 => Fd (r (i - 1)) (r (i + 1)))
  rw [e]
  simp only [Fd_F]
  linarith

end SixCycles
