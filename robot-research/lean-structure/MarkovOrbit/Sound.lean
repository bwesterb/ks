import MarkovOrbit.Count
import MarkovOrbit.Symm
/-! Correctness of the checker in `Check.lean`. -/
open EqualProducts
namespace MarkovOrbit

/-! ### The cost of a record -/

theorem m61_bit {i : ℕ} (h : bit m61 i = true) : i < 61 := by
  by_contra q
  rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : m61 < 2 ^ 61) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  cases h

/-- **Inequality (1) for a record**: a system that contains the record `n` has at least `cost n / 2` rays. -/
theorem cost_le {W : Type} [Fintype W] {y : W → R3} (S : Sys y) {n : ℕ} (h : ∀ i, bit n i = true → Rc y i) :
    cost n ≤ 2 * Fintype.card W := by
  classical
  have low : ∀ i, i < 61 → Rc y i → Pres y i := by
    rintro i hi (⟨-, h⟩ | ⟨h, -⟩)
    exacts [h, by omega]
  have c1 : size (Nat.land n m61) ≤ (lo y).card := size_le fun i hi => by
    obtain ⟨a, b⟩ := bit_land.1 hi
    have := m61_bit b; exact mem_lo.2 ⟨low i this (h i a), this⟩
  have c2 : size (Nat.land n mZ) ≤ (zs y).card := size_le fun i hi => by
    obtain ⟨a, b⟩ := bit_land.1 hi
    have := bit_mZ b; exact mem_zs.2 ⟨low i this.2 (h i a), this⟩
  have c3 : size (Nat.shiftRight n 61) ≤ (ms y).card := by
    refine (size_le (S := (ms y).image (· - 37)) fun i hi => ?_).trans Finset.card_image_le
    have hi : bit n (i + 61) = true := by
      rw [bit_iff] at hi ⊢
      have hi : (n >>> 61).testBit i = true := hi
      rw [Nat.testBit_shiftRight] at hi; rwa [Nat.add_comm]
    rcases h _ hi with ⟨q, -⟩ | ⟨-, q⟩
    · omega
    · exact Finset.mem_image.2 ⟨_, mem_ms.2 q, by omega⟩
  have mz : (ms y).card ≤ (zs y).card := Finset.card_le_card fun n hn => by
    have := (mem_ms.1 hn).1; exact mem_zs.2 ⟨this.2.2, this.1, this.2.1⟩
  have I := S.ineq
  unfold cost
  rw [frc_eq, frc_eq, frc_eq]
  generalize size (Nat.land n mZ) = z at *; generalize size (Nat.shiftRight n 61) = f at *
  generalize size (Nat.land n m61) = v at *
  have e1 : cond (Nat.beq (Nat.add z f) 0) 0 (cond (Nat.ble 4 (Nat.add z (Nat.mul 2 f))) (Nat.add z (Nat.mul 2 f)) 4) =
      if z + f = 0 then 0 else max 4 (z + 2 * f) := by
    by_cases q : z + f = 0
    · rw [show Nat.beq (Nat.add z f) 0 = true from Nat.beq_eq ▸ q]; simp [q]
    · rw [show Nat.beq (Nat.add z f) 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact q, ite_eq_right q]
      show cond (Nat.ble 4 (z + 2 * f)) (z + 2 * f) 4 = _
      by_cases r : 4 ≤ z + 2 * f
      · rw [show Nat.ble 4 (z + 2 * f) = true from Nat.ble_eq.symm ▸ r, max_eq_right r]; rfl
      · rw [show Nat.ble 4 (z + 2 * f) = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact r, max_eq_left (by omega)]; rfl
  have e2 : cond (Nat.beq f 0) 0 4 = if f = 0 then 0 else 4 := by cases f <;> rfl
  show 2 * v + (_ + _) ≤ _
  rw [e1, e2]
  split_ifs at * <;> omega

/-! ### The records -/

theorem incl_sound {p n fuel : ℕ} : ∀ {a : ℕ}, incl p n fuel a = true → ∀ b, bit a b = true → bit n (back p b) = true := by
  induction fuel with
  | zero =>
    intro a h b hb
    have : Nat.beq a 0 = true := h
    rw [Nat.beq_eq] at this; subst this; exact absurd hb not_bit_zero
  | succ k ih =>
    intro a h b hb
    have h : cond (Nat.beq a 0) true (frc (Nat.log2 a) fun b =>
      cond (bit n (back p b)) (frc (Nat.xor a (Nat.shiftLeft 1 b)) (incl p n k)) false) = true := h
    by_cases q : a = 0
    · subst q; exact absurd hb not_bit_zero
    rw [show Nat.beq a 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact q, Bool.cond_false, frc_eq, cnd, frc_eq] at h
    by_cases e : b = Nat.log2 a
    · rw [e]; exact h.1
    · refine ih h.2 b ?_
      rw [bit_iff] at hb ⊢
      show (a ^^^ (1 <<< Nat.log2 a)).testBit b = true
      rw [Nat.testBit_xor, hb, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (Ne.symm e)]; rfl

variable {DB cap j : ℕ}

/-- The record `m` costs too much or contains the image of a record before number `j`. -/
def Shut (DB cap j m : ℕ) : Prop :=
  cap < cost m ∨ ∃ i < j, ∃ p < 24, ∀ b, bit (ent DB 85 m85 i) b = true → bit m (back p b) = true

theorem one_sound {n u w : ℕ} {k : ℕ → Bool} (h : one DB cap j n u w k = true) : Shut DB cap j (Nat.lor n u) ∧ ∃ w', k w' = true := by
  unfold one at h
  rw [frc_eq] at h
  by_cases q : cap < cost (Nat.lor n u)
  · rw [show Nat.ble (Nat.succ cap) (cost (Nat.lor n u)) = true from Nat.ble_eq.symm ▸ q] at h
    exact ⟨.inl q, w, h⟩
  · rw [show Nat.ble (Nat.succ cap) (cost (Nat.lor n u)) = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact q] at h
    simp only [Bool.cond_false, frc_eq, cnd, Nat.ble_eq] at h
    exact ⟨.inr ⟨_, h.1, _, h.2.1, incl_sound h.2.2.1⟩, _, h.2.2.2⟩

theorem goE_sound {n c : ℕ} {k : ℕ → Bool} : ∀ {l : List ℕ} {w : ℕ}, goE DB cap j n c l k w = true →
    (∀ e ∈ l, sub e c = true → Shut DB cap j (Nat.lor n (Nat.lor e (Nat.shiftLeft (Nat.land e mZ) 24)))) ∧ ∃ w', k w' = true := by
  intro l; induction l with
  | nil => intro w h; exact ⟨by simp, w, h⟩
  | cons e l ih =>
    intro w h
    have h : cond (sub e c) (frc (Nat.lor e (Nat.shiftLeft (Nat.land e mZ) 24)) fun u => one DB cap j n u w (goE DB cap j n c l k))
      (goE DB cap j n c l k w) = true := h
    by_cases q : sub e c = true
    · rw [q, Bool.cond_true, frc_eq] at h
      obtain ⟨h1, w', h2⟩ := one_sound h
      obtain ⟨h3, h4⟩ := ih h2
      exact ⟨fun e' he hs => by
        rcases List.mem_cons.1 he with rfl | he
        exacts [h1, h3 e' he hs], h4⟩
    · rw [show sub e c = false by simpa using q] at h
      obtain ⟨h3, h4⟩ := ih h
      exact ⟨fun e' he hs => by
        rcases List.mem_cons.1 he with rfl | he
        exacts [absurd hs q, h3 e' he hs], h4⟩

theorem goB_sound {n c : ℕ} {k : ℕ → Bool} : ∀ {l : List ℕ} {w : ℕ}, goB DB cap j n c l k w = true →
    (∀ e ∈ l, Nat.land e c = 0 → Shut DB cap j (Nat.lor n e)) ∧ ∃ w', k w' = true := by
  intro l; induction l with
  | nil => intro w h; exact ⟨by simp, w, h⟩
  | cons e l ih =>
    intro w h
    have h : cond (Nat.beq (Nat.land e c) 0) (one DB cap j n e w (goB DB cap j n c l k)) (goB DB cap j n c l k w) = true := h
    by_cases q : Nat.land e c = 0
    · rw [show Nat.beq (Nat.land e c) 0 = true from Nat.beq_eq.symm ▸ q] at h
      obtain ⟨h1, w', h2⟩ := one_sound h
      obtain ⟨h3, h4⟩ := ih h2
      exact ⟨fun e' he hs => by
        rcases List.mem_cons.1 he with rfl | he
        exacts [h1, h3 e' he hs], h4⟩
    · rw [show Nat.beq (Nat.land e c) 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact q] at h
      obtain ⟨h3, h4⟩ := ih h
      exact ⟨fun e' he hs => by
        rcases List.mem_cons.1 he with rfl | he
        exacts [absurd hs q, h3 e' he hs], h4⟩

/-- Record `j` is accepted: for some test every violation is settled. -/
def Acc (DB cap j : ℕ) : Prop := ∃ c, (∃ a, Valid a c) ∧
  (∀ e ∈ edges, sub e c = true → Shut DB cap j (Nat.lor (Nat.lor (ent DB 85 m85 j) 7) (Nat.lor e (Nat.shiftLeft (Nat.land e mZ) 24)))) ∧
  ∀ e ∈ bases, Nat.land e c = 0 → Shut DB cap j (Nat.lor (Nat.lor (ent DB 85 m85 j) 7) e)

theorem asg_valid (a : Fin 3) (v : ℕ) : Valid a (asg a.val (Nat.land v 0x3ffffffff)) := by
  have sh : ∀ i, bit (Nat.shiftLeft (Nat.land v 0x3ffffffff) 3) i = true → 3 ≤ i ∧ i < 37 := by
    intro i h
    rw [bit_iff] at h
    have h : ((Nat.land v 0x3ffffffff) <<< 3).testBit i = true := h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, ?_⟩
    by_contra q
    have h2 := (bit_land.1 (bit_iff.2 h.2)).2
    rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : 0x3ffffffff < 2 ^ 34) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h2
    cases h2
  have t1 : ∀ a : Fin 3, ∀ i ∈ List.range 3, (bit (ent domT 133 m133 a.val) i = true ↔ i = a.val) ∧ bit mZA i = true := by decide +kernel
  have t2 : ∀ i ∈ List.range 61, 37 ≤ i → bit mZA i = true := by decide +kernel
  constructor
  · intro i hi
    obtain ⟨h1, h2⟩ := t1 a i (List.mem_range.2 hi)
    rw [← h1]; unfold asg; rw [bit_lor, bit_land]
    constructor
    · rintro (h | h)
      · exact h.1
      · have := sh i h; omega
    · exact fun h => .inl ⟨h, h2⟩
  · intro i h37 hi
    unfold asg; rw [bit_lor, bit_land]
    constructor
    · rintro (h | h)
      · exact h.1
      · have := sh i h; omega
    · exact fun h => .inl ⟨h, t2 i (List.mem_range.2 hi) h37⟩

theorem rec1_sound {w : ℕ} {k : ℕ → Bool} (h : rec1 DB cap j w k = true) : Acc DB cap j ∧ ∃ w', k w' = true := by
  unfold rec1 at h
  rw [frc_eq, frc_eq, cnd, Nat.ble_eq, frc_eq] at h
  obtain ⟨ha, h⟩ := h
  obtain ⟨h1, w1, h⟩ := goE_sound h
  obtain ⟨h2, h3⟩ := goB_sound h
  exact ⟨⟨_, ⟨⟨_, Nat.lt_succ_of_le ha⟩, asg_valid ⟨_, Nat.lt_succ_of_le ha⟩ _⟩, h1, h2⟩, h3⟩

theorem recs_sound {m : ℕ} : ∀ {j w : ℕ}, recs DB cap m j w = true → ∀ i, j ≤ i → i < j + m → Acc DB cap i := by
  induction m with
  | zero => intro j w _ i h1 h2; omega
  | succ m ih =>
    intro j w h i h1 h2
    have h : rec1 DB cap j w (fun w => recs DB cap m (Nat.succ j) w) = true := h
    obtain ⟨h3, w', h4⟩ := rec1_sound h
    by_cases e : i = j
    · exact e ▸ h3
    · exact ih h4 i (by omega) (by omega)

/-! ### Closed records -/

/-- `X` is a property of systems that does not depend on a signed permutation of the axes (here: "contains a known example"). -/
def Inv (X : ∀ {W : Type}, (W → R3) → Prop) : Prop :=
  ∀ {W : Type} (y : W → R3) (t : ℕ), t < 24 → X (fun w => actT t (y w)) → X y

/-- Record `j` is closed: each system with at most `cap / 2` rays that contains it has the property `X`. -/
def Closed (X : ∀ {W : Type}, (W → R3) → Prop) (DB cap j : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (y : W → R3), Sys y → 2 * Fintype.card W ≤ cap → (∀ i, bit (ent DB 85 m85 j) i = true → Rc y i) → X y

theorem m85_bit {i : ℕ} (h : bit m85 i = true) : i < 85 := by
  by_contra q
  rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : m85 < 2 ^ 85) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  cases h

theorem Acc.closed {X : ∀ {W : Type}, (W → R3) → Prop} (hX : Inv @X) (A : Acc DB cap j) (ih : ∀ i < j, Closed @X DB cap i) :
    Closed @X DB cap j := by
  intro W _ y S hc hr
  obtain ⟨c, ⟨a, V⟩, h1, h2⟩ := A
  have shut : ∀ {u : ℕ}, Shut DB cap j (Nat.lor (Nat.lor (ent DB 85 m85 j) 7) u) → (∀ i, bit u i = true → Rc y i) → X y := by
    intro u hs hu
    have full : ∀ i, bit (Nat.lor (Nat.lor (ent DB 85 m85 j) 7) u) i = true → Rc y i := by
      intro i hi
      rcases bit_lor.1 hi with h | h
      · rcases bit_lor.1 h with h | h
        · exact hr i h
        · refine S.rc_axes ?_
          by_contra q
          rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
          cases h
      · exact hu i h
    rcases hs with h | ⟨i, hi, p, hp, H⟩
    · have := cost_le S full; omega
    · refine hX y p hp (ih i hi W _ (S.act (signs p)) hc fun b hb => ?_)
      exact rc_back hp (m85_bit (bit_land.1 hb).2) (full _ (H b hb))
  rcases test S V with ⟨e, he, hs, hr'⟩ | ⟨e, he, hs, hr'⟩
  · exact shut (h1 e he hs) hr'
  · exact shut (h2 e he hs) hr'

/-- All records are closed if the first `s` are closed and the others are accepted. -/
theorem all_closed {X : ∀ {W : Type}, (W → R3) → Prop} (hX : Inv @X) {s N : ℕ} (h0 : ∀ i < s, Closed @X DB cap i)
    (h : ∀ i, s ≤ i → i < N → Acc DB cap i) : ∀ i < N, Closed @X DB cap i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases q : i < s
    · exact h0 i q
    · exact (h i (by omega) hi).closed hX fun k hk => ih k hk (by omega)

end MarkovOrbit
