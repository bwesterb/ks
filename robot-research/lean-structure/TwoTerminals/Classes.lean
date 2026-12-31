import TwoTerminals.CertFourData
import TwoTerminals.HandFour
import TwoTerminals.Root

/-!
# The bound for each class of blocked configurations with at most four bases
-/

open scoped InnerProductSpace
open TriangleRules

namespace TwoTerminals

theorem OK.pl {m L : ℕ} {z u : ℕ → E} (h : OK m L z u) (i q : ℕ) (hd : (Nat.blt i (3 * m) && Nat.beq (dig L i) q && Nat.blt q 2) = true) :
    ⟪u q, z i⟫_ℝ = 0 := by
  simp only [Bool.and_eq_true] at hd
  have e : dig L i = q := Eq.mp Nat.beq_eq hd.1.2
  have := h.pole i (Eq.mp Nat.blt_eq hd.1.1) (by rw [e]; exact Eq.mp Nat.blt_eq hd.2)
  rwa [e] at this

theorem OK.lk {m L : ℕ} {z u : ℕ → E} (h : OK m L z u) (i j : ℕ) (hd : (Nat.blt i (3 * m) && Nat.blt j (3 * m) && TwoTerminals.lnk L j i) = true) :
    ⟪z j, z i⟫_ℝ = 0 := by
  simp only [Bool.and_eq_true] at hd
  exact h.lnk (Eq.mp Nat.blt_eq hd.1.2) (Eq.mp Nat.blt_eq hd.1.1) hd.2

/-- The other direction of the second ray. -/
theorem OK.neg {m L : ℕ} {z u : ℕ → E} (h : OK m L z u) : OK m L z fun q => if q = 1 then -u 1 else u q := by
  refine ⟨by simpa using h.u0, by simpa using h.u1, h.base, fun i hi h2 => ?_, h.link⟩
  have := h.pole i hi h2
  by_cases h1 : dig L i = 1
  · rw [h1] at this ⊢; simp [this]
  · simpa [h1] using this

/-- What a blocked configuration of class `c` implies for `p = x·y > 0`. -/
def Bound (c : ℕ) (p : ℝ) : Prop :=
  if c = 0 then p ≤ 1 / 3 else if c < 4 then 5 * p ^ 2 ≤ 1 else p < 557875 / 1000000 ∨ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ HH p t ≤ 0

theorem bound_of {c : ℕ} (hc : c < 20) {z u : ℕ → E} (h : OK (mcls c) (cls c) z u) (hp : 0 < ⟪u 0, u 1⟫_ℝ) : Bound c ⟪u 0, u 1⟫_ℝ := by
  rcases Nat.lt_or_ge c 4 with h4 | h4
  · have small : ∀ {p : ℝ}, 0 < p → p ≤ 3 / 7 → 5 * p ^ 2 ≤ 1 := fun h1 h2 => by nlinarith
    interval_cases c <;> simp only [Bound, OfNat.ofNat_ne_zero, one_ne_zero, ite_true, ite_false, Nat.reduceLT]
    · exact (le_abs_self _).trans (caseTwo h.u0 h.u1 (h.base 0 (by decide)) (h.base 1 (by decide)) (h.pl 0 0 (by decide +kernel))
        (h.pl 1 1 (by decide +kernel)) (h.pl 3 0 (by decide +kernel)) (h.pl 4 1 (by decide +kernel)) (h.lk 5 2 (by decide +kernel)))
    · exact caseA h.u0 h.u1 (h.base 0 (by decide)) (h.base 1 (by decide)) (h.base 2 (by decide)) (h.pl 0 0 (by decide +kernel))
        (h.pl 1 1 (by decide +kernel)) (h.pl 3 0 (by decide +kernel)) (h.pl 4 1 (by decide +kernel)) (h.pl 6 0 (by decide +kernel))
        (h.lk 7 2 (by decide +kernel)) (h.lk 8 5 (by decide +kernel))
    · exact small hp (((le_abs_self _).trans (caseB h.u0 h.u1 (h.base 0 (by decide)) (h.base 1 (by decide)) (h.base 2 (by decide))
        (h.pl 0 0 (by decide +kernel)) (h.pl 1 1 (by decide +kernel)) (h.pl 3 0 (by decide +kernel)) (h.lk 4 2 (by decide +kernel))
        (h.pl 6 0 (by decide +kernel)) (h.lk 7 2 (by decide +kernel)) (h.lk 8 5 (by decide +kernel)))).trans (by norm_num))
    · exact small hp ((le_abs_self _).trans (caseC h.u0 h.u1 (h.base 0 (by decide)) (h.base 1 (by decide)) (h.base 2 (by decide))
        (h.pl 0 0 (by decide +kernel)) (h.pl 1 1 (by decide +kernel)) (h.pl 3 0 (by decide +kernel)) (h.lk 4 2 (by decide +kernel))
        (h.pl 6 1 (by decide +kernel)) (h.lk 7 2 (by decide +kernel)) (h.lk 8 5 (by decide +kernel))))
  · unfold Bound
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have m4 : mcls c = 4 := by interval_cases c <;> rfl
    rw [m4] at h
    by_cases c6 : c = 6
    · subst c6
      right
      exact caseE h.u0 h.u1 (h.base 0 (by decide)) (h.base 1 (by decide)) (h.base 2 (by decide)) (h.base 3 (by decide))
        (h.pl 0 0 (by decide +kernel)) (h.pl 1 1 (by decide +kernel)) (h.pl 3 0 (by decide +kernel)) (h.pl 4 1 (by decide +kernel))
        (h.pl 6 0 (by decide +kernel)) (h.lk 7 2 (by decide +kernel)) (h.pl 9 1 (by decide +kernel)) (h.lk 10 5 (by decide +kernel))
        (h.lk 11 8 (by decide +kernel)) hp
    left
    by_cases c17 : c = 17
    · subst c17
      by_contra hcon
      exact caseD h.u0 h.u1 (h.base 0 (by decide)) (h.base 1 (by decide)) (h.base 2 (by decide)) (h.base 3 (by decide))
        (h.pl 0 0 (by decide +kernel)) (h.pl 1 1 (by decide +kernel)) (h.pl 3 0 (by decide +kernel)) (h.lk 4 2 (by decide +kernel))
        (h.pl 6 1 (by decide +kernel)) (h.lk 7 5 (by decide +kernel)) (h.pl 9 1 (by decide +kernel)) (h.lk 10 5 (by decide +kernel))
        (h.lk 11 8 (by decide +kernel)) (by nlinarith)
    obtain ⟨C, hC, e⟩ : ∃ C ∈ certs4, C.c = c := by
      have : allN (fun c => Nat.blt c 4 || (Nat.beq c 6 || (Nat.beq c 17 || certs4.any fun C => Nat.beq C.c c))) 20 = true := by decide +kernel
      have := allN_sound this c hc
      simp only [Bool.or_eq_true, List.any_eq_true, Nat.beq_eq] at this
      rcases this with h | h | h | h
      · have : c < 4 := Eq.mp Nat.blt_eq h
        omega
      · exact absurd h c6
      · exact absurd h c17
      · exact h
    subst e
    exact (C4.bound (List.all_eq_true.1 certs4_ok C hC) h).trans (by norm_num)

/-- For a copy of a class and `|x·y| ≠ 0`. -/
theorem Copy.abs {cb : ℕ} {u : ℕ → E} (h : Copy cb u) (h0 : ⟪u 0, u 1⟫_ℝ ≠ 0) :
    ∃ c < cb, ∃ z u', OK (mcls c) (cls c) z u' ∧ ⟪u' 0, u' 1⟫_ℝ = |⟪u 0, u 1⟫_ℝ| ∧ 0 < ⟪u' 0, u' 1⟫_ℝ := by
  obtain ⟨c, hc, z, u', h, e⟩ := h
  rcases abs_cases ⟪u 0, u 1⟫_ℝ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨c, hc, z, u', h, by rw [e, h1], by rw [e]; exact lt_of_le_of_ne h2 h0.symm⟩
  · refine ⟨c, hc, z, _, h.neg, ?_, ?_⟩ <;> simp only [ite_true, zero_ne_one, ite_false, inner_neg_right, e]
    · exact h1.symm
    · linarith

/-- The bounds for `k` forced rays. -/
theorem Blk.bounds {k : ℕ} {C : ℕ → ℕ → ℕ} {z : ℕ → ℕ → E} {u : ℕ → E} (h : Blk k C z u) (h0 : ⟪u 0, u 1⟫_ℝ ≠ 0) :
    k ≠ 0 ∧ (k ≤ 1 → |⟪u 0, u 1⟫_ℝ| ≤ 1 / 3) ∧ (k ≤ 2 → 5 * ⟪u 0, u 1⟫_ℝ ^ 2 ≤ 1) ∧
      (k ≤ 3 → |⟪u 0, u 1⟫_ℝ| < 557875 / 1000000 ∨ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ HH |⟪u 0, u 1⟫_ℝ| t ≤ 0) := by
  have small : ∀ {p : ℝ}, 0 < p → p ≤ 1 / 3 → 5 * p ^ 2 ≤ 1 := fun h1 h2 => by nlinarith
  have small' : ∀ {p : ℝ}, 0 < p → 5 * p ^ 2 ≤ 1 → p < 557875 / 1000000 := fun h1 h2 => by nlinarith
  have k0 : k ≠ 0 := by rintro rfl; exact h.no_zero
  have a0 := abs_pos.2 h0
  have B1 : k = 1 → |⟪u 0, u 1⟫_ℝ| ≤ 1 / 3 := by
    rintro rfl
    obtain ⟨c, hc, z, u', hO, e, hp⟩ := h.copy1.abs h0
    have := bound_of (by omega) hO hp
    rw [e] at this
    obtain rfl : c = 0 := by omega
    exact this
  have B2 : k = 2 → 5 * |⟪u 0, u 1⟫_ℝ| ^ 2 ≤ 1 := by
    rintro rfl
    obtain ⟨c, hc, z, u', hO, e, hp⟩ := h.copy2.abs h0
    have := bound_of (by omega) hO hp
    rw [e] at this
    unfold Bound at this
    split_ifs at this with h1
    · exact small a0 this
    · exact this
  have B3 : k = 3 → |⟪u 0, u 1⟫_ℝ| < 557875 / 1000000 ∨ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ HH |⟪u 0, u 1⟫_ℝ| t ≤ 0 := by
    rintro rfl
    obtain ⟨c, hc, z, u', hO, e, hp⟩ := h.copy3.abs h0
    have := bound_of (by omega) hO hp
    rw [e] at this
    unfold Bound at this
    split_ifs at this with h1 h2
    · exact Or.inl (small' a0 (small a0 this))
    · exact Or.inl (small' a0 this)
    · exact this
  refine ⟨k0, fun h1 => B1 (by omega), fun h2 => ?_, fun h3 => ?_⟩
  · rw [← sq_abs]
    rcases (by omega : k = 1 ∨ k = 2) with h | h
    · exact small a0 (B1 h)
    · exact B2 h
  · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with h | h | h
    · exact Or.inl (small' a0 (small a0 (B1 h)))
    · exact Or.inl (small' a0 (B2 h))
    · exact B3 h

end TwoTerminals
