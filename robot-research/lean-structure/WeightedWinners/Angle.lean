import WeightedWinners.Data

/-! # The certificates are right: the bounds for the share of a ray -/

namespace WeightedWinners

open Real

lemma cos_half {a b l u : ℝ} {m : ℕ} (hm : 1 ≤ m) (h : l ≤ cos (π / m) ∧ cos (π / m) ≤ u) (a0 : 0 ≤ a ∧ 0 ≤ b)
    (ha : 2 * a ^ 2 - 1 ≤ l) (hb : u ≤ 2 * b ^ 2 - 1) :
    a ≤ cos (π / (2 * m : ℕ)) ∧ cos (π / (2 * m : ℕ)) ≤ b := by
  have hπ := pi_pos
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have e : π / m = 2 * (π / (2 * m : ℕ)) := by push_cast; field_simp
  rw [e, cos_two_mul] at h
  have c0 : 0 ≤ cos (π / (2 * m : ℕ)) := by
    refine cos_nonneg_of_neg_pi_div_two_le_of_le (by have : 0 ≤ π / (2 * m : ℕ) := by positivity
                                                     linarith) ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  exact ⟨le_of_sq_le_sq (by linarith [h.1]) c0, le_of_sq_le_sq (by linarith [h.2]) a0.2⟩

lemma cos_192 : (9998661379095617828627461 / 10 ^ 25 : ℝ) ≤ cos (π / 192) ∧ cos (π / 192) ≤ 9998661379095617828627481 / 10 ^ 25 := by
  have h0 : (1 / 2 : ℝ) ≤ cos (π / 3) ∧ cos (π / 3) ≤ 1 / 2 := by rw [cos_pi_div_three]; exact ⟨le_rfl, le_rfl⟩
  have h1 := cos_half (a := 8660254037844386467637221 / 10 ^ 25) (b := 8660254037844386467637241 / 10 ^ 25) (m := 3) (by norm_num) h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := cos_half (a := 9659258262890682867497421 / 10 ^ 25) (b := 9659258262890682867497441 / 10 ^ 25) (m := 6) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 := cos_half (a := 9914448613738104111445565 / 10 ^ 25) (b := 9914448613738104111445585 / 10 ^ 25) (m := 12) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 := cos_half (a := 9978589232386035067380687 / 10 ^ 25) (b := 9978589232386035067380707 / 10 ^ 25) (m := 24) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 := cos_half (a := 9994645874763656444298354 / 10 ^ 25) (b := 9994645874763656444298374 / 10 ^ 25) (m := 48) (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num)
  have h6 := cos_half (a := 9998661379095617828627461 / 10 ^ 25) (b := 9998661379095617828627481 / 10 ^ 25) (m := 96) (by norm_num) h5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h6 ⊢; exact h6

lemma hh192 : hh 192 = π / 192 := by unfold hh; norm_num

lemma one_ok : Enc (10 ^ 15) (hh 192) 1 one192 := by
  have hπ := pi_pos
  obtain ⟨c1, c2⟩ := cos_192
  have s0 : 0 ≤ sin (π / 192) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have sq := sin_sq_add_cos_sq (π / 192)
  have c0 : 0 ≤ cos (π / 192) := le_trans (by norm_num) c1
  have q1 := pow_le_pow_left₀ (by norm_num) c1 2
  have q2 := pow_le_pow_left₀ c0 c2 2
  have e : ((1:ℕ):ℝ) * hh 192 = π / 192 := by rw [hh192]; norm_num
  constructor <;> rw [e] <;> norm_num [one192]
  · norm_num at c1; linarith
  · norm_num at c2; linarith
  · have : (one192.2.2.1 : ℝ) / 10 ^ 15 ≤ sin (π / 192) := by
      refine le_of_sq_le_sq ?_ s0
      norm_num [one192] at q2 ⊢; linarith
    norm_num [one192] at this; linarith
  · have : sin (π / 192) ≤ (one192.2.2.2 : ℝ) / 10 ^ 15 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      norm_num [one192] at q1 ⊢; linarith
    norm_num [one192] at this; linarith

theorem cos_ok : ∀ i (hi : i < ((10 ^ 15, 10 ^ 15, 0, 0) :: cosT).length),
    Enc (10 ^ 15) (hh 192) i (((10 ^ 15, 10 ^ 15, 0, 0) :: cosT)[i]) := by
  intro i hi
  refine (fun this => ?_ : _ → _) (steps_sound (P := 10 ^ 15) (by norm_num) one_ok cosT (10 ^ 15, 10 ^ 15, 0, 0) 0
    (by constructor <;> norm_num) (by decide +kernel) (fun j hj => ?_) i hi)

  · rwa [zero_add] at this
  · have hj : j ≤ 96 := by simpa [cosT] using hj
    have hj : (j:ℝ) ≤ 96 := by exact_mod_cast hj
    have hπ := pi_pos
    rw [hh192]
    exact cos_nonneg_of_neg_pi_div_two_le_of_le (by have : 0 ≤ (j:ℝ) * (π / 192) := by positivity
                                                    linarith) (by nlinarith)

lemma err192 : 0.14 * hh 192 ^ 2 * 10 ^ 7 ≤ 375 := by
  rw [hh192]; have := pi_lt_d4; have := pi_pos; nlinarith

theorem up_A : UpTable 192 ((1000 : ℕ) / (1037 : ℕ)) (tab 192 upA) :=
  upTable (by norm_num) (P := 10 ^ 15) (by norm_num) (by norm_num) err192 cos_ok (by decide +kernel) (by decide +kernel)
theorem up_B : UpTable 192 ((1 : ℕ) / (1 : ℕ)) (tab 192 upB) :=
  upTable (by norm_num) (P := 10 ^ 15) (by norm_num) (by norm_num) err192 cos_ok (by decide +kernel) (by decide +kernel)
theorem up_C : UpTable 192 ((40 : ℕ) / (39 : ℕ)) (tab 192 upC) :=
  upTable (by norm_num) (P := 10 ^ 15) (by norm_num) (by norm_num) err192 cos_ok (by decide +kernel) (by decide +kernel)
theorem up_D : UpTable 192 ((1037 : ℕ) / (1000 : ℕ)) (tab 192 upD) :=
  upTable (by norm_num) (P := 10 ^ 15) (by norm_num) (by norm_num) err192 cos_ok (by decide +kernel) (by decide +kernel)
theorem low_L : LowTable 192 (tab (2 * 48) lowH) :=
  lowTable (by norm_num) (by norm_num) (P := 10 ^ 15) (by norm_num) err192 cos_ok (by decide +kernel) (by decide +kernel)

/-- `D` is the list of the values of `f` from `k` on. -/
def lst (f : ℤ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, x :: l => Nat.beq x (f k) && lst f (k + 1) l

lemma lst_sound {f : ℤ → ℕ} : ∀ (l : List ℕ) (k : ℕ), lst f k l = true → Lists l fun i => f (k + i)
  | [], _, _ => fun i hi => by simp at hi
  | x :: l, k, h => fun i hi => by
      simp only [lst, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i =>
        have := lst_sound l (k + 1) h.2 i (by simpa using hi)
        simp only [List.getElem_cons_succ, this]
        congr 1; push_cast; ring

lemma lists_of {f : ℤ → ℕ} {l : List ℕ} (h : lst f 0 l = true) : Lists l f := by
  simpa using lst_sound l 0 h

theorem full_A : Lists fullA (tab 192 upA) := lists_of (by decide +kernel)
theorem full_B : Lists fullB (tab 192 upB) := lists_of (by decide +kernel)
theorem full_C : Lists fullC (tab 192 upC) := lists_of (by decide +kernel)
theorem full_D : Lists fullD (tab 192 upD) := lists_of (by decide +kernel)
theorem full_L : Lists fullL (tab (2 * 48) lowH) := lists_of (by decide +kernel)

/-- One line of the certificate for two bases at the distance `d`. -/
def rowOK (d : ℕ) (r : ℕ × List ℕ) : Bool :=
  Nat.beq r.2.length 192 && mok fullL (fullL.drop (96 - d)) r.2 && tails r.1 r.2 192 fullA &&
    Nat.ble (r.2.sum + 3 * r.1) (192 * 437737 + msum fullL (fullL.drop (96 - d)) r.2)

def rowsOK : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | d, r :: l => rowOK d r && rowsOK (d + 1) l

end WeightedWinners
