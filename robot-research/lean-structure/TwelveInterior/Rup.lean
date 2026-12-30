import TwelveInterior.Statement

/-!
# Unit propagation on bit masks, for the kernel

A clause is a natural number: bit `l` is set if the literal `l` occurs.  With `n` variables the literal
`l < n` says that variable `l` is true and `l + n` says that it is false.
-/

namespace TwelveInterior

/-- Truth of a literal, for the truth values `H` of the variables. -/
def Lit (n : ℕ) (H : ℕ → Prop) (l : ℕ) : Prop := (l < n ∧ H l) ∨ (n ≤ l ∧ l < 2 * n ∧ ¬H (l - n))

/-- The clause `C` is true. -/
def True' (n : ℕ) (H : ℕ → Prop) (C : ℕ) : Prop := ∃ l, C.testBit l = true ∧ Lit n H l

/-- All literals in `F` are false. -/
def AllFalse (n : ℕ) (H : ℕ → Prop) (F : ℕ) : Prop := ∀ l, F.testBit l = true → ¬Lit n H l

/-- `k (value of n)`: makes the kernel compute `n` first. -/
@[reducible] def force (n : ℕ) (k : ℕ → Bool) : Bool :=
  k n

lemma force_eq (n : ℕ) (k : ℕ → Bool) : force n k = k n := rfl

/-- The second half of a step, for the mask `r` of the literals that are not in `F`. -/
def step' (n B r : ℕ) (k : ℕ → Bool) (F : ℕ) : Bool :=
  Bool.rec (Bool.rec false (k (Nat.lor F (Bool.rec (Nat.shiftLeft r n) (Nat.shiftRight r n) (Nat.ble B r))))
      (Nat.beq (Nat.land r (Nat.pred r)) 0)) true (Nat.beq r 0)

/-- One step: the literals of `C` that are not in `F`.  None: contradiction.  One: it is true, its
negation goes into `F`. -/
def step (n B C : ℕ) (k : ℕ → Bool) (F : ℕ) : Bool :=
  step' n B (Nat.xor C (Nat.land C F)) k F

lemma lit_neg {n : ℕ} {H : ℕ → Prop} {l : ℕ} (h : Lit n H l) :
    ¬Lit n H (if n ≤ l then l - n else l + n) := by
  unfold Lit at *
  rcases h with ⟨h1, h⟩ | ⟨h1, h2, h⟩
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel]; rintro (h3 | h3)
    · omega
    · exact h3.2.2 h
  · rw [ite_eq_left h1]; rintro (h3 | h3)
    · exact h h3.2
    · omega

lemma eq_two_pow {r : ℕ} (h0 : r ≠ 0) (h : r &&& (r - 1) = 0) : ∃ l, r = 2 ^ l := by
  refine ⟨r.log2, ?_⟩
  by_contra hne
  have h1 : 2 ^ r.log2 ≤ r := Nat.log2_self_le h0
  have h2 : r < 2 ^ (r.log2 + 1) := Nat.lt_log2_self
  have t1 : r.testBit r.log2 = true := Nat.testBit_log2 h0
  have t2 : (r - 1).testBit r.log2 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : (r - 1) / 2 ^ r.log2 = 1 := by
      rw [Nat.div_eq_iff (by positivity)]
      rw [pow_succ] at h2
      constructor <;> omega
    rw [this]; rfl
  have := congrArg (fun m => m.testBit r.log2) h
  simp [t1, t2] at this

variable {n : ℕ} {H : ℕ → Prop}

/-- **The step is sound.** -/
theorem step_sound {C F : ℕ} {k : ℕ → Bool} (hC : True' n H C)
    (hk : ∀ F, k F = true → ¬AllFalse n H F) (h : step n (2 ^ n) C k F = true) : ¬AllFalse n H F := by
  intro hF
  obtain ⟨l, hl, tl⟩ := hC
  rw [step, step'] at h
  set r := Nat.xor C (Nat.land C F) with hr
  have hb : ∀ m, r.testBit m = (C.testBit m && !F.testBit m) := by
    intro m
    have : r = C ^^^ (C &&& F) := hr
    rw [this, Nat.testBit_xor, Nat.testBit_and]
    cases C.testBit m <;> cases F.testBit m <;> rfl
  have hlF : F.testBit l = false := by
    by_contra e; exact hF l (by simpa using e) tl
  have hrl : r.testBit l = true := by rw [hb, hl, hlF]; rfl
  have r0 : r ≠ 0 := by intro e; rw [e] at hrl; simp at hrl
  have e1 : Nat.beq r 0 = false := by
    rw [← Bool.not_eq_true]; intro e; exact r0 (Nat.eq_of_beq_eq_true e)
  rw [e1] at h
  simp only at h
  by_cases hp : Nat.beq (Nat.land r (Nat.pred r)) 0 = true
  · rw [hp] at h
    obtain ⟨m, hm⟩ := eq_two_pow r0 (Nat.eq_of_beq_eq_true hp)
    have hlm : l = m := by
      rw [hm, Nat.testBit_two_pow] at hrl
      exact (by simpa using hrl : m = l).symm
    subst hlm
    have hneg : (Bool.rec (Nat.shiftLeft r n) (Nat.shiftRight r n) (Nat.ble (2 ^ n) r) : ℕ) =
        2 ^ (if n ≤ l then l - n else l + n) := by
      by_cases hn : n ≤ l
      · have : Nat.ble (2 ^ n) r = true := by
          rw [Nat.ble_eq, hm]; exact Nat.pow_le_pow_right (by norm_num) hn
        rw [this, ite_eq_left hn]
        show r >>> n = _
        rw [Nat.shiftRight_eq_div_pow, hm, Nat.pow_div hn (by norm_num)]
      · have : Nat.ble (2 ^ n) r = false := by
          rw [← Bool.not_eq_true, Nat.ble_eq, hm, not_le]
          exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        rw [this, ite_eq_right hn]
        show r <<< n = _
        rw [Nat.shiftLeft_eq, hm, ← pow_add]
    rw [hneg] at h
    refine hk _ h fun m hm => ?_
    have : (F ||| 2 ^ (if n ≤ l then l - n else l + n)).testBit m = true := hm
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at this
    rcases this with h1 | h1
    · exact hF m h1
    · rw [← (by simpa using h1 : (if n ≤ l then l - n else l + n) = m)]
      exact lit_neg tl
  · rw [Bool.not_eq_true] at hp
    rw [hp] at h; exact absurd h (by simp)

/-- From a refutation of all literals of `C` to the clause `C`. -/
theorem clause_of {C : ℕ} (h : ¬AllFalse n H C) : True' n H C := by
  unfold AllFalse at h; push Not at h; exact h

end TwelveInterior
