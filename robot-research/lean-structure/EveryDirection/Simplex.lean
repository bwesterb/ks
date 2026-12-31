import OverlapIslands.Energy

/-!
# A checker for `f(s₁) + f(s₂) + f(s₃) ≥ 0` on a triangle

Forms `val c X Y = ∑ cᵢ Xⁱ Yⁿ⁻ⁱ` with whole coefficients (`OverlapIslands.Poly`).  `chk3 n k a b c` cuts the triangle
`s₁, s₂, s₃ ≥ 0` into four triangles of half the size, at most `k` times, until all coefficients of
`a(s₁, s₂+s₃) + b(s₂, s₃+s₁) + c(s₃, s₁+s₂)` are nonnegative.  This is the Bernstein test of the text.
-/

set_option linter.unnecessarySeqFocus false

namespace EveryDirection

open OverlapIslands

/-- All coefficients are nonnegative (degree `n`). -/
def leaf (n : ℕ) (a b c : List ℤ) : Bool :=
  (List.range (n + 1)).all fun i => (List.range (n + 1 - i)).all fun j =>
    decide (0 ≤ a.getD i 0 * (n - i).choose j + b.getD j 0 * (n - j).choose (n - i - j) + c.getD (n - i - j) 0 * (i + j).choose i)

/-- The three substitutions. -/
def near' (c : List ℤ) : List ℤ := tr 1 2 [] c
def far' (c : List ℤ) : List ℤ := (tr 1 2 [] c.reverse).reverse
def mid' (c : List ℤ) : List ℤ := (tr 1 2 [] c).reverse

def chk3 (n : ℕ) : ℕ → List ℤ → List ℤ → List ℤ → Bool
  | 0, a, b, c => leaf n a b c
  | k + 1, a, b, c => leaf n a b c || (chk3 n k (far' a) (near' b) (near' c) && chk3 n k (near' a) (far' b) (near' c) &&
      chk3 n k (near' a) (near' b) (far' c) && chk3 n k (mid' a) (mid' b) (mid' c))

lemma val_sum (c : List ℤ) (n : ℕ) (hc : c.length = n + 1) (X Y : ℝ) :
    val c X Y = ∑ i ∈ Finset.range (n + 1), (c.getD i 0 : ℝ) * (X ^ i * Y ^ (n - i)) := by
  induction c generalizing n with
  | nil => simp at hc
  | cons a cs ih =>
    have hl : cs.length = n := by simpa using hc
    cases n with
    | zero => 
      have : cs = [] := List.length_eq_zero_iff.1 hl
      subst this; simp [val]
    | succ n =>
      rw [val, ih n hl, Finset.sum_range_succ' _ (n + 1), Finset.mul_sum, hl]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, Nat.sub_zero, one_mul]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_add_right]; ring

/-- Expansion over the triples `i + j + k = n`. -/
lemma val_expand (c : List ℤ) (n : ℕ) (hc : c.length = n + 1) (X Y Z : ℝ) :
    val c X (Y + Z) = ∑ w ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun w => w.1 + w.2 ≤ n),
      (c.getD w.1 0 : ℝ) * (n - w.1).choose w.2 * (X ^ w.1 * Y ^ w.2 * Z ^ (n - w.1 - w.2)) := by
  rw [val_sum c n hc, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [← Finset.sum_filter, add_pow, Finset.mul_sum, Finset.mul_sum]
  have : (Finset.range (n + 1)).filter (fun j => i + j ≤ n) = Finset.range (n - i + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem leaf_val {n : ℕ} {a b c : List ℤ} (h : leaf n a b c = true) (ha : a.length = n + 1) (hb : b.length = n + 1)
    (hc : c.length = n + 1) {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    0 ≤ val a X (Y + Z) + val b Y (Z + X) + val c Z (X + Y) := by
  let W := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun w => w.1 + w.2 ≤ n)
  have mW : ∀ w : ℕ × ℕ, w ∈ W ↔ w.1 + w.2 ≤ n := fun w => by
    simp only [W, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have eb : val b Y (Z + X) = ∑ w ∈ W, (b.getD w.2 0 : ℝ) * (n - w.2).choose (n - w.1 - w.2) *
      (X ^ w.1 * Y ^ w.2 * Z ^ (n - w.1 - w.2)) := by
    rw [val_expand b n hb]
    refine Finset.sum_bij' (fun w _ => (n - w.1 - w.2, w.1)) (fun w _ => (w.2, n - w.1 - w.2)) ?_ ?_ ?_ ?_ ?_
    · intro w hw; have := (mW w).1 hw; exact (mW _).2 (by simp only []; omega)
    · intro w hw; have := (mW w).1 hw; exact (mW _).2 (by simp only []; omega)
    · intro w hw; have := (mW w).1 hw; ext <;> simp only [] <;> omega
    · intro w hw; have := (mW w).1 hw; ext <;> simp only [] <;> omega
    · intro w hw; have := (mW w).1 hw
      simp only []
      rw [show n - (n - w.1 - w.2) - w.1 = w.2 by omega]; ring
  have ec : val c Z (X + Y) = ∑ w ∈ W, (c.getD (n - w.1 - w.2) 0 : ℝ) * (w.1 + w.2).choose w.1 *
      (X ^ w.1 * Y ^ w.2 * Z ^ (n - w.1 - w.2)) := by
    rw [val_expand c n hc]
    refine Finset.sum_bij' (fun w _ => (w.2, n - w.1 - w.2)) (fun w _ => (n - w.1 - w.2, w.1)) ?_ ?_ ?_ ?_ ?_
    · intro w hw; have := (mW w).1 hw; exact (mW _).2 (by simp only []; omega)
    · intro w hw; have := (mW w).1 hw; exact (mW _).2 (by simp only []; omega)
    · intro w hw; have := (mW w).1 hw; ext <;> simp only [] <;> omega
    · intro w hw; have := (mW w).1 hw; ext <;> simp only [] <;> omega
    · intro w hw; have := (mW w).1 hw
      simp only []
      rw [show n - w.2 - (n - w.1 - w.2) = w.1 by omega, show w.2 + (n - w.1 - w.2) = n - w.1 by omega]; ring
  rw [val_expand a n ha, eb, ec, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun w hw => ?_
  have hw' := (mW w).1 hw
  have k := List.all_eq_true.1 (List.all_eq_true.1 h w.1 (List.mem_range.2 (by omega))) w.2 (List.mem_range.2 (by omega))
  have k := of_decide_eq_true k
  have k' : (0:ℝ) ≤ a.getD w.1 0 * (n - w.1).choose w.2 + b.getD w.2 0 * (n - w.2).choose (n - w.1 - w.2) +
      c.getD (n - w.1 - w.2) 0 * (w.1 + w.2).choose w.1 := by exact_mod_cast k
  have := mul_nonneg k' (show 0 ≤ X ^ w.1 * Y ^ w.2 * Z ^ (n - w.1 - w.2) by positivity)
  linarith

lemma near_val (c : List ℤ) (X Y : ℝ) : val (near' c) X Y = val c X (X + 2 * Y) := by
  unfold near'; rw [sub_val]; push_cast; rw [one_mul]
lemma far_val (c : List ℤ) (X Y : ℝ) : val (far' c) X Y = val c (Y + 2 * X) Y := by
  unfold far'; rw [val_reverse, sub_val, val_reverse]; push_cast; rw [one_mul]
lemma mid_val (c : List ℤ) (X Y : ℝ) : val (mid' c) X Y = val c Y (Y + 2 * X) := by
  unfold mid'; rw [val_reverse, sub_val]; push_cast; rw [one_mul]

lemma val_two {c : List ℤ} {n : ℕ} (hc : c.length = n + 1) (X Y : ℝ) : val c (2 * X) (2 * Y) = 2 ^ n * val c X Y := by
  have := val_smul c 2 X Y
  rw [hc, pow_succ] at this; linarith

theorem chk3_val {n k : ℕ} {a b c : List ℤ} (h : chk3 n k a b c = true) (ha : a.length = n + 1) (hb : b.length = n + 1)
    (hc : c.length = n + 1) {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    0 ≤ val a X (Y + Z) + val b Y (Z + X) + val c Z (X + Y) := by
  induction k generalizing a b c X Y Z with
  | zero => exact leaf_val h ha hb hc hX hY hZ
  | succ k ih =>
    simp only [chk3, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact leaf_val h ha hb hc hX hY hZ
    have ln : ∀ {l : List ℤ}, l.length = n + 1 → (near' l).length = n + 1 := fun hl => by simp [near', tr_length, hl]
    have lf : ∀ {l : List ℤ}, l.length = n + 1 → (far' l).length = n + 1 := fun hl => by simp [far', tr_length, hl]
    have lm : ∀ {l : List ℤ}, l.length = n + 1 → (mid' l).length = n + 1 := fun hl => by simp [mid', tr_length, hl]
    have fin : 0 ≤ (2:ℝ) ^ n * (val a X (Y + Z) + val b Y (Z + X) + val c Z (X + Y)) →
        0 ≤ val a X (Y + Z) + val b Y (Z + X) + val c Z (X + Y) := fun k => (mul_nonneg_iff_of_pos_left (by positivity)).1 k
    refine fin ?_
    rw [mul_add, mul_add, ← val_two ha, ← val_two hb, ← val_two hc]
    by_cases c1 : Y + Z ≤ X
    · have := ih h1 (lf ha) (ln hb) (ln hc) (show 0 ≤ X - Y - Z by linarith) (show 0 ≤ 2 * Y by linarith) (show 0 ≤ 2 * Z by linarith)
      rw [far_val, near_val, near_val] at this
      convert this using 3 <;> congr 1 <;> ring
    by_cases c2 : Z + X ≤ Y
    · have := ih h2 (ln ha) (lf hb) (ln hc) (show 0 ≤ 2 * X by linarith) (show 0 ≤ Y - Z - X by linarith) (show 0 ≤ 2 * Z by linarith)
      rw [far_val, near_val, near_val] at this
      convert this using 3 <;> congr 1 <;> ring
    by_cases c3 : X + Y ≤ Z
    · have := ih h3 (ln ha) (ln hb) (lf hc) (show 0 ≤ 2 * X by linarith) (show 0 ≤ 2 * Y by linarith) (show 0 ≤ Z - X - Y by linarith)
      rw [far_val, near_val, near_val] at this
      convert this using 3 <;> congr 1 <;> ring
    have := ih h4 (lm ha) (lm hb) (lm hc) (show 0 ≤ Y + Z - X by linarith) (show 0 ≤ Z + X - Y by linarith) (show 0 ≤ X + Y - Z by linarith)
    rw [mid_val, mid_val, mid_val] at this
    convert this using 3 <;> congr 1 <;> ring

/-- On the triangle `s₁ + s₂ + s₃ = 1`, one polynomial three times. -/
theorem simplex {n k : ℕ} {a : List ℤ} (h : chk3 n k a a a = true) (ha : a.length = n + 1) {X Y Z : ℝ} (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (s : X + Y + Z = 1) : 0 ≤ val a X (1 - X) + val a Y (1 - Y) + val a Z (1 - Z) := by
  have := chk3_val h ha ha ha hX hY hZ
  rwa [show Y + Z = 1 - X by linarith, show Z + X = 1 - Y by linarith, show X + Y = 1 - Z by linarith] at this

/-- The form in `X`, `1 - X` of a polynomial in `X`. -/
lemma form_pe (c : List ℤ) (X : ℝ) : val (tr 1 1 [] c) X (1 - X) = pe c X := by
  rw [sub_val]; unfold pe; push_cast; congr 1; ring

end EveryDirection
