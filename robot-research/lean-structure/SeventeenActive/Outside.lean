import SeventeenActive.TableFacts

/-! # From the tables to geometry: old colourings and new rays (030b) -/

open scoped InnerProductSpace
open TriangleRules FifteenActive

namespace SeventeenActive

/-! ### Reading the tables -/

theorem mem_outs {b : Out} (h : b ∈ outs) : b ∈ out0 ∨ b ∈ out1 ∨ b ∈ out2 ∨ b ∈ out3 ∨ b ∈ out4 ∨ b ∈ out5 ∨ b ∈ out6 := by
  simpa only [outs, List.mem_append, or_assoc] using h
theorem nbLoop_outs {b : Out} (h : b ∈ outs) : nbLoop b clR 0 = true := by
  rcases mem_outs h with h | h | h | h | h | h | h
  · exact List.all_eq_true.1 nb_0 b h
  · exact List.all_eq_true.1 nb_1 b h
  · exact List.all_eq_true.1 nb_2 b h
  · exact List.all_eq_true.1 nb_3 b h
  · exact List.all_eq_true.1 nb_4 b h
  · exact List.all_eq_true.1 nb_5 b h
  · exact List.all_eq_true.1 nb_6 b h
theorem isRes_outs {b : Out} (h : b ∈ outs) : isRes b.z b.r0 b.r1 b.r2 = true := by
  rcases mem_outs h with h | h | h | h | h | h | h
  · exact List.all_eq_true.1 res_0 b h
  · exact List.all_eq_true.1 res_1 b h
  · exact List.all_eq_true.1 res_2 b h
  · exact List.all_eq_true.1 res_3 b h
  · exact List.all_eq_true.1 res_4 b h
  · exact List.all_eq_true.1 res_5 b h
  · exact List.all_eq_true.1 res_6 b h
theorem fine_outs {b b' : Out} (h : b ∈ outs) (h' : b' ∈ outs) : fine b b' = true ∨ fine b' b = true := by
  rcases mem_outs h with h | h | h | h | h | h | h <;> rcases mem_outs h' with h' | h' | h' | h' | h' | h' | h'
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_00 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_01 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_02 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_03 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_04 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_05 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_06 b h) b' h')
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_01 b' h') b h)
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_11 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_12 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_13 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_14 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_15 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_16 b h) b' h')
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_02 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_12 b' h') b h)
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_22 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_23 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_24 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_25 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_26 b h) b' h')
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_03 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_13 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_23 b' h') b h)
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_33 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_34 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_35 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_36 b h) b' h')
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_04 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_14 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_24 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_34 b' h') b h)
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_44 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_45 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_46 b h) b' h')
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_05 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_15 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_25 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_35 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_45 b' h') b h)
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_55 b h) b' h')
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_56 b h) b' h')
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_06 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_16 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_26 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_36 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_46 b' h') b h)
  · exact Or.inr (List.all_eq_true.1 (List.all_eq_true.1 pairs_56 b' h') b h)
  · exact Or.inl (List.all_eq_true.1 (List.all_eq_true.1 pairs_66 b h) b' h')

/-- The vector with the given coordinates. -/
noncomputable def ray (u : Fin 3 → Z4) : E := !₂[(u 0).val, (u 1).val, (u 2).val]

theorem inner_ray (u v : Fin 3 → Z4) : ⟪ray u, ray v⟫_ℝ = 0 ↔ dotZ u v = ⟨0, 0, 0, 0⟩ := by
  rw [← val_eq_zero, inner_eq_dot]
  simp [dot, dotZ, ray, val_add, val_mul]

theorem nbLoop_spec {b : Out} {l : List (ℕ × ℕ × ℕ)} {i : ℕ} (h : nbLoop b l i = true) :
    ∀ k < l.length, nbTest b (i + k) (l.getD k (0, 0, 0)) = true := by
  induction l generalizing i with
  | nil => intro k hk; simp at hk
  | cons r l ih =>
    simp only [nbLoop, Bool.and_eq_true] at h
    intro k hk
    rcases k with - | k
    · simpa using h.1
    · have := ih h.2 k (by simpa using hk)
      simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 k] using this

theorem outs_nb {b : Out} (hb : b ∈ outs) {i : ℕ} (hi : i < 53) :
    ⟪cl i, ray b.z⟫_ℝ = 0 ↔ b.nb.testBit i = true := by
  have h := nbLoop_spec (nbLoop_outs hb) i (by simpa [clR] using hi)
  rw [zero_add] at h
  rw [show cl i = ray (clZ i) from rfl, inner_ray]
  cases hn : b.nb.testBit i <;> simp only [nbTest, hn, Bool.cond_true, Bool.cond_false] at h
  · have := off_spec (clR_check i (Finset.mem_range.2 hi)) (isRes_outs hb) h
    simp [this]
  · simp [of_decide_eq_true h]

theorem outs_zne {b : Out} (hb : b ∈ outs) : ray b.z ≠ 0 := by
  have h := of_decide_eq_true (List.all_eq_true.1 outs_ne b hb)
  intro e
  apply h
  funext k
  rw [← val_eq_zero]
  have := congrFun (congrArg (fun v : E => (v : Fin 3 → ℝ)) e) k
  fin_cases k <;> simpa [ray] using this

theorem testBit_land_ne {m n i : ℕ} (h1 : m.testBit i = true) (h2 : n.testBit i = true) :
    Nat.beq (Nat.land m n) 0 = false := by
  rw [← Bool.not_eq_true]
  intro h
  have h := Nat.eq_of_beq_eq_true h
  have h3 : (m &&& n).testBit i = true := by rw [Nat.testBit_and, h1, h2]; rfl
  rw [show m &&& n = 0 from h] at h3; simp at h3

theorem full_bit {i : ℕ} (hi : i ∈ actC ∪ horC) : full.testBit i = true := by
  revert i; decide +kernel

theorem lab_lt {i : ℕ} (hi : i ∈ actC ∪ horC) : i < 53 :=
  (Finset.mem_union.1 hi).elim (goodC.lt.2.1 i) (goodC.lt.2.2 i)

/-- A label is bad for a listed ray, a neighbour of it, or in a colouring that avoids its neighbours. -/
theorem outs_free {b : Out} (hb : b ∈ outs) {j : ℕ} (hj : j ∈ actC ∪ horC) :
    b.bad.testBit j = true ∨ b.nb.testBit j = true ∨ ∃ s ∈ fam, s &&& b.nb = 0 ∧ s.testBit j = true := by
  have h := Nat.eq_of_beq_eq_true (List.all_eq_true.1 outs_bad b hb)
  have h1 := full_bit hj
  rw [← h] at h1
  change ((b.bad ||| b.nb) ||| _).testBit j = true at h1
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (unionOff_spec h1))

theorem apart_or {i j : ℕ} (hi : i ∈ actC ∪ horC) (hj : j ∈ actC ∪ horC) :
    (apartC.getD i 0).testBit j = true ∨ ∃ s ∈ fam, s.testBit i = true ∧ s.testBit j = true := by
  have h := List.all_eq_true.1 apartC_check i (List.mem_range.2 (lab_lt hi))
  have h19 : Nat.beq i 19 = false := by revert i; decide +kernel
  rw [h19, Bool.or_false] at h
  have h1 := full_bit hj
  rw [← Nat.eq_of_beq_eq_true h] at h1
  change ((apartC.getD i 0) ||| _).testBit j = true at h1
  rw [Nat.testBit_or, Bool.or_eq_true] at h1
  exact h1.imp id unionWith_spec

theorem fine_spec {b b' : Out} (hb : b ∈ outs) (hb' : b' ∈ outs) (h : fine b b' = true)
    (ho : ⟪ray b.z, ray b'.z⟫_ℝ = 0) : clash3 b b' = false ∧ clash4 b b' = false := by
  have h1 : off b.r0 b.r1 b.r2 b'.r0 b'.r1 b'.r2 = false := by
    rw [← Bool.not_eq_true]
    intro h2; exact off_spec (isRes_outs hb) (isRes_outs hb') h2 ((inner_ray _ _).1 ho)
  simp only [fine, h1, Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  exact h

theorem clash_spec {b b' : Out} (h3 : clash3 b b' = false) (h4 : clash4 b b' = false) :
    (∀ i j, b.nb.testBit i = true → b'.nb.testBit j = true → b.bad.testBit j = true →
      b'.bad.testBit i = true → False) ∧
    ∀ i j, b.nb.testBit i = true → b'.nb.testBit i = true → (b.bad ||| b.nb).testBit j = true →
      (b'.bad ||| b'.nb).testBit j = true → (apartC.getD i 0).testBit j = true → False := by
  constructor
  · intro i j h1 h2 h5 h6
    simp only [clash3, testBit_land_ne h5 h2, testBit_land_ne h6 h1] at h3
    exact absurd h3 (by decide)
  · intro i j h1 h2 h5 h6 h7
    simp only [clash4, testBit_land_ne h1 h2, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at h4
    obtain ⟨h8, h9⟩ := h4
    have h8 := Nat.eq_of_beq_eq_true h8
    have hi : Nat.log2 (Nat.land b.nb b'.nb) = i := by
      have h10 : (b.nb &&& b'.nb).testBit i = true := by rw [Nat.testBit_and, h1, h2]; rfl
      rw [show b.nb &&& b'.nb = 2 ^ Nat.log2 (Nat.land b.nb b'.nb) from h8, Nat.testBit_two_pow] at h10
      simpa using h10
    rw [hi] at h9
    have : (Nat.land (Nat.lor b.bad b.nb) (Nat.lor b'.bad b'.nb)).testBit j = true := by
      change ((b.bad ||| b.nb) &&& (b'.bad ||| b'.nb)).testBit j = true
      rw [Nat.testBit_and, h5, h6]; rfl
    rw [testBit_land_ne this h7] at h9; exact absurd h9 (by decide)

/-- The two facts about pairs of listed rays at a right angle. -/
theorem outs_pair {b b' : Out} (hb : b ∈ outs) (hb' : b' ∈ outs) (ho : ⟪ray b.z, ray b'.z⟫_ℝ = 0) :
    (∀ i j, b.nb.testBit i = true → b'.nb.testBit j = true → b.bad.testBit j = true →
      b'.bad.testBit i = true → False) ∧
    ∀ i j, b.nb.testBit i = true → b'.nb.testBit i = true → (b.bad ||| b.nb).testBit j = true →
      (b'.bad ||| b'.nb).testBit j = true → (apartC.getD i 0).testBit j = true → False := by
  rcases fine_outs hb hb' with h | h
  · obtain ⟨h3, h4⟩ := fine_spec hb hb' h ho
    exact clash_spec h3 h4
  · obtain ⟨h3, h4⟩ := fine_spec hb' hb h (symm0 ho)
    obtain ⟨g1, g2⟩ := clash_spec h3 h4
    exact ⟨fun i j a1 a2 a3 a4 => g1 j i a2 a1 a4 a3, fun i j a1 a2 a3 a4 => g2 i j a2 a1 a4 a3⟩

theorem outs_two {i j : ℕ} (hi : i ∈ actC ∪ horC) (hj : j ∈ actC ∪ horC) :
    bit rowsC 19 j = true ∧ bit rowsC 19 i = true ∨
    (∃ k < 53, bit rowsC k i = true ∧ bit rowsC k j = true) ∨
    ∃ b ∈ outs, b.nb.testBit i = true ∧ b.nb.testBit j = true := by
  have h := List.all_eq_true.1 outs_all i (List.mem_range.2 (lab_lt hi))
  have h19 : ∀ i ∈ actC ∪ horC, Nat.beq i 19 = false := by decide +kernel
  rw [h19 i hi, Bool.false_or] at h
  have h := Nat.eq_of_beq_eq_true h
  have h1 : (2 ^ 53 - 1).testBit j = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using lab_lt hj
  rw [← h] at h1
  change (2 ^ 19 ||| _).testBit j = true at h1
  rw [Nat.testBit_or, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · rw [Nat.testBit_two_pow] at h1
    have := h19 j hj
    rw [← of_decide_eq_true h1] at this
    exact absurd this (by decide)
  · obtain ⟨m, hm, h2, h3⟩ := unionWith_spec h1
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hm
      have hk' : k < 53 := by simpa [rowsC] using hk
      refine Or.inr (Or.inl ⟨k, hk', ?_, ?_⟩) <;>
        simpa [bit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      exact Or.inr (Or.inr ⟨b, hb, h2, h3⟩)

theorem rows_apart : ∀ i ∈ actC ∪ horC, ∀ j ∈ actC ∪ horC, i ≠ j →
    ∃ u ∈ Finset.range 53, bit rowsC i u ≠ bit rowsC j u := by decide +kernel

/-! ### A system that contains the example -/

/-- Different rays `x`, and the example placed by `L`, its state on the line of `p`. -/
structure Setup {V : Type} (x : V → E) (p : E) (L : E ≃ₗᵢ[ℝ] E) : Prop where
  h0 : ∀ v, x v ≠ 0
  hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  hp0 : p ≠ 0
  hp : Dir p (L (cl 19))

variable {V : Type} {x : V → E} {p : E} {L : E ≃ₗᵢ[ℝ] E}

/-- An active ray outside the closure. -/
def New (x : V → E) (p : E) (L : E ≃ₗᵢ[ℝ] E) (v : V) : Prop := Active x p v ∧ ¬InClosure x L v

/-- The colouring `s` of the closure has no 1 at a right angle to `u`. -/
def Allowed (L : E ≃ₗᵢ[ℝ] E) (s : ℕ) (u : E) : Prop :=
  ∀ i ∈ actC ∪ horC, s.testBit i = true → ⟪u, L (cl i)⟫_ℝ ≠ 0

namespace Setup

theorem X0 (_ : Setup x p L) {i : ℕ} (hi : i < 53) : L (cl i) ≠ 0 :=
  (map_ne_zero_iff L L.injective).2 (cl_ne hi)

theorem XX (_ : Setup x p L) {i j : ℕ} (hi : i < 53) (hj : j < 53) :
    ⟪L (cl i), L (cl j)⟫_ℝ = 0 ↔ bit rowsC i j = true := by
  rw [L.inner_map_map]; exact cl_zero hi hj

theorem Xp (h : Setup x p L) {i : ℕ} (hi : i < 53) : ⟪L (cl i), p⟫_ℝ = 0 ↔ bit rowsC i 19 = true := by
  rw [(Dir.refl _).inner h.hp]; exact h.XX hi (by norm_num)

theorem Xa (h : Setup x p L) {i : ℕ} (hi : i ∈ actC) : ⟪L (cl i), p⟫_ℝ ≠ 0 := by
  rw [Ne, h.Xp (goodC.lt.2.1 i hi), goodC.active i hi]; decide

theorem Xh (h : Setup x p L) {i : ℕ} (hi : i ∈ horC) : ⟪L (cl i), p⟫_ℝ = 0 :=
  (h.Xp (goodC.lt.2.2 i hi)).2 (goodC.horiz i hi)

/-- Two labels are different directions. -/
theorem XD (h : Setup x p L) {i j : ℕ} (hi : i ∈ actC ∪ horC) (hj : j ∈ actC ∪ horC) (hij : i ≠ j) :
    ¬Dir (L (cl i)) (L (cl j)) := by
  intro d
  obtain ⟨u, hu, hne⟩ := rows_apart i hi j hj hij
  have hu := Finset.mem_range.1 hu
  apply hne
  rw [Bool.eq_iff_iff, ← h.XX (lab_lt hi) hu, ← h.XX (lab_lt hj) hu, d.zero_iff]

theorem XD' (h : Setup x p L) {i j : ℕ} (hi : i ∈ actC ∪ horC) (hj : j ∈ actC ∪ horC) (hij : i ≠ j)
    (r : ℝ) : L (cl i) ≠ r • L (cl j) := by
  intro e
  exact h.XD hi hj hij ⟨r, by rintro rfl; exact h.X0 (lab_lt hi) (by rw [e, zero_smul]), e⟩

theorem same (h : Setup x p L) {v w : V} (d : Dir (x v) (x w)) : v = w := (not_dir h.hn d).symm

/-- A ray at right angles to two rays at a right angle. -/
theorem third (h : Setup x p L) {a b u w : V} (hab : ⟪x a, x b⟫_ℝ = 0) (h1 : ⟪x u, x a⟫_ℝ = 0)
    (h2 : ⟪x u, x b⟫_ℝ = 0) (h3 : ⟪x w, x a⟫_ℝ = 0) (h4 : ⟪x w, x b⟫_ℝ = 0) : u = w :=
  h.same (dir_perp (h.h0 a) (h.h0 b) hab (h.h0 u) (h.h0 w) h1 h2 h3 h4)

/-! ### New rays -/

theorem line_perp (h : Setup x p L) {v w : V} (hv : Active x p v) (ho : ⟪x v, x w⟫_ℝ = 0) (r : ℝ) :
    x w ≠ r • p := by
  intro e
  have hr : r ≠ 0 := by rintro rfl; exact h.h0 w (by rw [e, zero_smul])
  rw [e, real_inner_smul_right] at ho
  exact hv.1 ((mul_eq_zero.1 ho).resolve_left hr)

/-- A new ray with two neighbours in the closure is listed. -/
theorem big (h : Setup x p L) {v : V} (hv : New x p L v) {i j : ℕ} (hi : i ∈ actC ∪ horC)
    (hj : j ∈ actC ∪ horC) (hij : i ≠ j) (h1 : ⟪x v, L (cl i)⟫_ℝ = 0) (h2 : ⟪x v, L (cl j)⟫_ℝ = 0) :
    ∃ b ∈ outs, Dir (x v) (L (ray b.z)) := by
  have li := lab_lt hi
  have lj := lab_lt hj
  have key : ∀ u : E, u ≠ 0 → ⟪u, L (cl i)⟫_ℝ = 0 → ⟪u, L (cl j)⟫_ℝ = 0 → Dir (x v) u :=
    fun u hu k1 k2 => dir_perp' (h.X0 lj) (h.XD' hi hj hij) (h.h0 v) hu h1 h2 k1 k2
  have key' : ∀ k < 53, bit rowsC k i = true → bit rowsC k j = true → Dir (x v) (L (cl k)) :=
    fun k hk k1 k2 => key _ (h.X0 hk) ((h.XX hk li).2 k1) ((h.XX hk lj).2 k2)
  have no19 : ¬Dir (x v) (L (cl 19)) := fun d => by
    obtain ⟨r, -, e⟩ := Dir.trans d (Dir.symm h.hp)
    exact hv.1.2 r e
  rcases outs_two hi hj with ⟨k2, k1⟩ | ⟨k, hk, k1, k2⟩ | ⟨b, hb, k1, k2⟩
  · exact absurd (key' 19 (by norm_num) k1 k2) no19
  · exfalso
    have d := key' k hk k1 k2
    have : ∀ k ∈ Finset.range 53, k ∈ actC ∨ k ∈ horC ∨ k = 19 := by decide +kernel
    rcases this k (Finset.mem_range.2 hk) with hk | hk | rfl
    · exact hv.2 ⟨k, hk, d⟩
    · exact hv.1.1 ((d.zero_iff _).2 (h.Xh hk))
    · exact no19 d
  · refine ⟨b, hb, key _ ((map_ne_zero_iff L L.injective).2 (outs_zne hb)) ?_ ?_⟩ <;>
      rw [L.inner_map_map, real_inner_comm]
    exacts [(outs_nb hb li).2 k1, (outs_nb hb lj).2 k2]

theorem nb_iff {b : Out} (hb : b ∈ outs) {v : V} (d : Dir (x v) (L (ray b.z))) {i : ℕ} (hi : i < 53) :
    ⟪x v, L (cl i)⟫_ℝ = 0 ↔ b.nb.testBit i = true := by
  rw [d.zero_iff, L.inner_map_map, real_inner_comm]; exact outs_nb hb hi

theorem allowed_of {b : Out} (hb : b ∈ outs) {v : V} (d : Dir (x v) (L (ray b.z))) {s : ℕ}
    (hs : s &&& b.nb = 0) : Allowed L s (x v) := by
  intro i hi his h0
  have := (nb_iff hb d (lab_lt hi)).1 h0
  have h3 : (s &&& b.nb).testBit i = true := by rw [Nat.testBit_and, his, this]; rfl
  rw [hs] at h3; simp at h3

/-- **Fact 2**: every new ray is allowed by some colouring. -/
theorem allowed (h : Setup x p L) {v : V} (hv : New x p L v) : ∃ s ∈ fam, Allowed L s (x v) := by
  by_cases h1 : ∃ i ∈ actC ∪ horC, ⟪x v, L (cl i)⟫_ℝ = 0
  · obtain ⟨i, hi, oi⟩ := h1
    by_cases h2 : ∃ j ∈ actC ∪ horC, i ≠ j ∧ ⟪x v, L (cl j)⟫_ℝ = 0
    · obtain ⟨j, hj, hij, oj⟩ := h2
      obtain ⟨b, hb, d⟩ := h.big hv hi hj hij oi oj
      obtain ⟨s, hs, h3⟩ := List.any_eq_true.1 (List.all_eq_true.1 outs_some b hb)
      exact ⟨s, hs, allowed_of hb d (Nat.eq_of_beq_eq_true h3)⟩
    · push Not at h2
      obtain ⟨s, hs, h3⟩ := (fam_one i hi).2
      refine ⟨s, hs, fun j hj hsj => ?_⟩
      by_cases hij : i = j
      · subst hij; rw [h3] at hsj; exact absurd hsj (by decide)
      · exact h2 j hj hij
  · push Not at h1
    obtain ⟨s, hs, -⟩ := (fam_one 8 (by decide +kernel)).1
    exact ⟨s, hs, fun i hi _ => h1 i hi⟩

/-- A new ray with the only neighbour `i`. -/
theorem small (_ : Setup x p L) {v : V} {i j : ℕ} (hj : j ∈ actC ∪ horC)
    (hs : ∀ k ∈ actC ∪ horC, i ≠ k → ⟪x v, L (cl k)⟫_ℝ ≠ 0) :
    (∃ s ∈ fam, s.testBit i = true ∧ s.testBit j = true) ∨
      ∃ s ∈ fam, s.testBit j = true ∧ Allowed L s (x v) := by
  obtain ⟨s, hs', h1⟩ := (fam_one j hj).1
  by_cases h2 : s.testBit i = true
  · exact Or.inl ⟨s, hs', h2, h1⟩
  · refine Or.inr ⟨s, hs', h1, fun k hk hsk => hs k hk ?_⟩
    rintro rfl; exact h2 hsk

/-- **Fact 4, one-sided**: new `v ⟂ w`, both at right angles to label `i`, and any label `j`. -/
theorem fact4 (h : Setup x p L) {v w : V} (hv : New x p L v) (hw : New x p L w) (o : ⟪x v, x w⟫_ℝ = 0)
    {i j : ℕ} (hi : i ∈ actC ∪ horC) (hj : j ∈ actC ∪ horC) (vi : ⟪x v, L (cl i)⟫_ℝ = 0)
    (wi : ⟪x w, L (cl i)⟫_ℝ = 0) :
    (∃ s ∈ fam, s.testBit i = true ∧ s.testBit j = true) ∨
      ∃ s ∈ fam, s.testBit j = true ∧ (Allowed L s (x v) ∨ Allowed L s (x w)) := by
  by_cases h1 : ∃ k ∈ actC ∪ horC, i ≠ k ∧ ⟪x v, L (cl k)⟫_ℝ = 0
  swap
  · push Not at h1
    exact (h.small hj h1).imp id fun ⟨s, hs, a, b⟩ => ⟨s, hs, a, Or.inl b⟩
  by_cases h2 : ∃ k ∈ actC ∪ horC, i ≠ k ∧ ⟪x w, L (cl k)⟫_ℝ = 0
  swap
  · push Not at h2
    exact (h.small hj h2).imp id fun ⟨s, hs, a, b⟩ => ⟨s, hs, a, Or.inr b⟩
  obtain ⟨k, hk, hik, ok⟩ := h1
  obtain ⟨m, hm, him, om⟩ := h2
  obtain ⟨b, hb, d⟩ := h.big hv hi hk hik vi ok
  obtain ⟨b', hb', d'⟩ := h.big hw hi hm him wi om
  have hbb : ⟪ray b.z, ray b'.z⟫_ℝ = 0 := by rw [← L.inner_map_map]; exact (d.inner d').1 o
  have bi := (nb_iff hb d (lab_lt hi)).1 vi
  have bi' := (nb_iff hb' d' (lab_lt hi)).1 wi
  rcases apart_or hi hj with ha | ha
  swap
  · exact Or.inl ha
  right
  have free : ∀ b ∈ outs, ∀ v, Dir (x v) (L (ray b.z)) → (b.bad ||| b.nb).testBit j = true ∨
      ∃ s ∈ fam, s.testBit j = true ∧ Allowed L s (x v) := by
    intro b hb v d
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases outs_free hb hj with g | g | ⟨s, hs, g1, g2⟩
    exacts [Or.inl (Or.inl g), Or.inl (Or.inr g), Or.inr ⟨s, hs, g2, allowed_of hb d g1⟩]
  rcases free b hb v d with g | ⟨s, hs, g1, g2⟩
  · rcases free b' hb' w d' with g' | ⟨s, hs, g1, g2⟩
    · exact ((outs_pair hb hb' hbb).2 i j bi bi' g g' ha).elim
    · exact ⟨s, hs, g1, Or.inr g2⟩
  · exact ⟨s, hs, g1, Or.inl g2⟩

/-- **Fact 3**: new `v ⟂ w`, `v` at right angles to label `i` but not `j`, `w` to `j` but not `i`, and
both with a second neighbour. -/
theorem fact3 (h : Setup x p L) {v w : V} (hv : New x p L v) (hw : New x p L w) (o : ⟪x v, x w⟫_ℝ = 0)
    {i j k m : ℕ} (hi : i ∈ actC ∪ horC) (hj : j ∈ actC ∪ horC) (hk : k ∈ actC ∪ horC)
    (hm : m ∈ actC ∪ horC) (hik : i ≠ k) (hjm : j ≠ m) (vi : ⟪x v, L (cl i)⟫_ℝ = 0)
    (vk : ⟪x v, L (cl k)⟫_ℝ = 0) (wj : ⟪x w, L (cl j)⟫_ℝ = 0) (wm : ⟪x w, L (cl m)⟫_ℝ = 0)
    (vj : ⟪x v, L (cl j)⟫_ℝ ≠ 0) (wi : ⟪x w, L (cl i)⟫_ℝ ≠ 0) :
    ∃ s ∈ fam, (s.testBit j = true ∧ Allowed L s (x v)) ∨ (s.testBit i = true ∧ Allowed L s (x w)) := by
  obtain ⟨b, hb, d⟩ := h.big hv hi hk hik vi vk
  obtain ⟨b', hb', d'⟩ := h.big hw hj hm hjm wj wm
  have hbb : ⟪ray b.z, ray b'.z⟫_ℝ = 0 := by rw [← L.inner_map_map]; exact (d.inner d').1 o
  have free : ∀ b ∈ outs, ∀ v, Dir (x v) (L (ray b.z)) → ∀ j ∈ actC ∪ horC, ⟪x v, L (cl j)⟫_ℝ ≠ 0 →
      b.bad.testBit j = true ∨ ∃ s ∈ fam, s.testBit j = true ∧ Allowed L s (x v) := by
    intro b hb v d j hj nj
    rcases outs_free hb hj with g | g | ⟨s, hs, g1, g2⟩
    exacts [Or.inl g, absurd ((nb_iff hb d (lab_lt hj)).2 g) nj, Or.inr ⟨s, hs, g2, allowed_of hb d g1⟩]
  rcases free b hb v d j hj vj with g | ⟨s, hs, g1⟩
  · rcases free b' hb' w d' i hi wi with g' | ⟨s, hs, g1⟩
    · exact ((outs_pair hb hb' hbb).1 i j ((nb_iff hb d (lab_lt hi)).1 vi)
        ((nb_iff hb' d' (lab_lt hj)).1 wj) g g').elim
    · exact ⟨s, hs, Or.inr g1⟩
  · exact ⟨s, hs, Or.inl g1⟩

end Setup

end SeventeenActive
