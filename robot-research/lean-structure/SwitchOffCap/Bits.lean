import SwitchOffCap.Blocks
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # What the packed numbers mean -/

namespace SwitchOffCap

theorem cond_true {b : Bool} : (bif b then true else false) = b := by cases b <;> rfl

theorem tb_eq (m i : ℕ) : tb m i = m.testBit i := by
  have h : Nat.land (Nat.shiftRight m i) 1 = m / 2 ^ i % 2 := by
    change (m >>> i) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [tb, h, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h | h <;> rw [h] <;> rfl

theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem bit_eq (i : ℕ) : bit i = 2 ^ i := rfl

theorem tb_bit (i j : ℕ) : (bit i).testBit j = decide (i = j) := by rw [bit_eq, Nat.testBit_two_pow]

theorem low16 (m j : ℕ) : (Nat.land m 65535).testBit j = (m.testBit j && decide (j < 16)) := by
  rw [land_eq, show 65535 = 2 ^ 16 - 1 by norm_num, Nat.testBit_and, Nat.testBit_two_pow_sub_one]

theorem row_bit (g i j : ℕ) : (row g i).testBit j = (g.testBit (16 * i + j) && decide (j < 16)) := by
  rw [row, low16, shr_eq, Nat.testBit_shiftRight]; rfl

theorem dis_iff {a b : ℕ} : dis a b = true ↔ ∀ i, a.testBit i = true → b.testBit i = false := by
  rw [dis, Nat.beq_eq, land_eq]
  constructor
  · intro h i hi
    have := congrArg (·.testBit i) h
    simpa [hi] using this
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases k : a.testBit i
    · rfl
    · rw [h i k]; rfl

theorem not_dis {a b : ℕ} (h : dis a b = false) : ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  by_contra n
  push Not at n
  rw [dis_iff.2 fun i hi => by simpa using n i hi] at h
  exact absurd h (by decide)

theorem dig_lt (c i : ℕ) : dig c i < 16 := by
  rw [dig, land_eq, show 15 = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)

theorem fst_eq {a b : ℕ} (hb : b < 16) : fst (16 * a + b) = a := by
  rw [fst, shr_eq, Nat.shiftRight_eq_div_pow]; omega

theorem snd_eq {a b : ℕ} (hb : b < 16) : snd (16 * a + b) = b := by
  rw [snd, land_eq, show 15 = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem allL_iff {l : List ℕ} {p : ℕ → Bool} : allL l p = true ↔ ∀ i ∈ l, p i = true := by
  induction l with
  | nil => simp [allL]
  | cons x l ih => rw [allL, List.forall_mem_cons, ← ih]; cases p x <;> simp

theorem allG_iff {l : State} {p : ℕ → Bool} : allG l p = true ↔ ∀ g ∈ l, ∀ i ∈ g, p i = true := by
  induction l with
  | nil => simp [allG]
  | cons x l ih => rw [allG, List.forall_mem_cons, ← ih, ← allL_iff]; cases allL x p <;> simp

/-! ### Representing a graph by a number -/

variable {V : Type}

/-- The number `g` represents the graph `adj` on the `n` members of `W`; `f` numbers them. -/
structure Rep (adj : V → V → Prop) (W : Finset V) (n : ℕ) (f : ℕ → V) (g : ℕ) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  mem : ∀ i < n, f i ∈ W
  surj : ∀ w ∈ W, ∃ i < n, f i = w
  adj : ∀ i < n, ∀ j < n, (row g i).testBit j = true ↔ adj (f i) (f j)
  small : ∀ i < n, ∀ j, (row g i).testBit j = true → j < n

theorem pc_card (n m : ℕ) : pc n m = ((Finset.range n).filter fun i => m.testBit i = true).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pc, tb_eq, Finset.range_add_one, Finset.filter_insert]
    cases h : m.testBit n
    · simp [ih]
    · simp [ih]

open Classical in
theorem Rep.deg {adj : V → V → Prop} {W : Finset V} {n : ℕ} {f : ℕ → V} {g : ℕ} (R : Rep adj W n f g) {i : ℕ} (hi : i < n) :
    ((Finset.range n).filter fun j => (row g i).testBit j = true).card = (W.filter fun w => adj (f i) w).card := by
  refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact Finset.mem_filter.2 ⟨R.mem j hj.1, (R.adj i hi j hj.1).1 hj.2⟩
  · intro j hj k hk e
    exact R.inj j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1) k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1) e
  · intro w hw
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    obtain ⟨j, hj, rfl⟩ := R.surj w h1
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, (R.adj i hi j hj).2 h2⟩, rfl⟩

set_option maxRecDepth 10000 in
theorem cnt_table : all 1024 (fun x => Nat.beq (cnt x) (pc 10 x)) = true := by decide +kernel

/-- `cnt` counts the bits. -/
theorem cnt_card {x n : ℕ} (hn : n ≤ 10) (h : ∀ j, x.testBit j = true → j < n) :
    cnt x = ((Finset.range n).filter fun i => x.testBit i = true).card := by
  have hx : x < 2 ^ 10 := by
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rw [← Bool.not_eq_true]; intro k; have := h i k; omega
  rw [Nat.eq_of_beq_eq_true (all_iff.1 cnt_table x hx), pc_card]
  congr 1
  ext j
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  exact ⟨fun k => ⟨h j k.2, k.2⟩, fun k => ⟨by omega, k.2⟩⟩

theorem comb_table : all 256 (fun t => bif Nat.beq (Nat.mod t 16) 0 then tb comb t else true) = true := by decide +kernel

theorem low_table : all 256 (fun t => bif Nat.beq (Nat.mod t 16) 0 then true else bif tb comb t then false else true) = true := by decide +kernel

theorem comb_bit {t : ℕ} (ht : t < 256) : comb.testBit t = true ↔ t % 16 = 0 := by
  have h1 := all_iff.1 comb_table t ht
  have h2 := all_iff.1 low_table t ht
  simp only [Bool.cond_eq_ite, Nat.beq_eq, tb_eq] at h1 h2
  change (if t % 16 = 0 then _ else _) = true at h1
  change (if t % 16 = 0 then _ else _) = true at h2
  split_ifs at h1 h2 with h3 h4
  · exact ⟨fun _ => h3, fun _ => h1⟩
  · exact ⟨fun h => absurd h h4, fun h => absurd h h3⟩

theorem low_bit {g n d j : ℕ} (hn : n ≤ 16) (hd : d < 16) (hj : j < 16) :
    (row (low g n) d).testBit j = true ↔ j < n ∧ cnt (row g j) < d := by
  rw [row_bit, Bool.and_eq_true, decide_eq_true_eq]
  suffices h : (low g n).testBit (16 * d + j) = true ↔ j < n ∧ cnt (row g j) < d from ⟨fun k => h.1 k.1, fun k => ⟨h.2 k, hj⟩⟩
  induction n with
  | zero => simp [low]
  | succ n ih =>
    have e : Nat.add (Nat.mul 16 (Nat.succ (cnt (row g n)))) n = 16 * (cnt (row g n) + 1) + n := rfl
    rw [low, force_eq, lor_eq, shl_eq, e, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, ih (by omega), Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨by omega, b⟩
      · rw [comb_bit (by omega)] at b
        obtain rfl : j = n := by omega
        exact ⟨by omega, by omega⟩
    · rintro ⟨a, b⟩
      by_cases k : j = n
      · subst k; exact Or.inr ⟨by omega, (comb_bit (by omega)).2 (by omega)⟩
      · exact Or.inl ⟨by omega, b⟩

end SwitchOffCap
