import TwoTerminals.Chain

/-!
# Lists of causes as numbers, and their comparison

A list of causes for `m` bases is a number `L` with `3 m` digits in base 16: digit `3 j + i` is the cause of ray `i` of base `j`
(15: the forced ray).  `OK m L z u`: the unit vectors `z i` have all the right angles that the list requires, `u 0` and `u 1` being the
prescribed ones.  `homOK`: the places `f` send every required right angle of `L'` to one of `L`, so `OK` for `L` gives `OK` for `L'`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace TwoTerminals

/-- Digit `i` in base 16. -/
def dig (L i : ℕ) : ℕ := (L >>> (4 * i)) % 16

def enc : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 16 * enc l

theorem dig_enc (l : List ℕ) (h : ∀ a ∈ l, a < 16) (i : ℕ) : dig (enc l) i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [dig, enc]
  | cons a l ih =>
    have ha := h a (by simp)
    unfold dig enc
    cases i with
    | zero => simp; omega
    | succ i =>
      have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) i
      rw [List.getD_cons_succ, ← this]
      unfold dig
      rw [show 4 * (i + 1) = 4 + 4 * i by ring, Nat.shiftRight_add]
      congr 2
      rw [Nat.shiftRight_eq_div_pow]; omega

/-- The rays `i`, `j` have the right angle that `j` is the cause of `i`. -/
def ruled (L i j : ℕ) : Bool := Nat.ble 2 (dig L i) && Nat.ble (dig L i) 14 && Nat.beq j (3 * dig L i - 4)

def lnk (L i j : ℕ) : Bool := (Nat.beq (i / 3) (j / 3) && !Nat.beq i j) || (ruled L i j || ruled L j i)

structure OK (m L : ℕ) (z : ℕ → E) (u : ℕ → E) : Prop where
  u0 : ‖u 0‖ = 1
  u1 : ‖u 1‖ = 1
  base : ∀ j < m, Base (z (3 * j)) (z (3 * j + 1)) (z (3 * j + 2))
  pole : ∀ i < 3 * m, dig L i < 2 → ⟪u (dig L i), z i⟫_ℝ = 0
  link : ∀ i < 3 * m, 2 ≤ dig L i → dig L i ≤ 14 → 3 * dig L i - 4 < 3 * m ∧ ⟪z (3 * dig L i - 4), z i⟫_ℝ = 0

theorem lt_or_of_mod {n : ℕ} (P : ℕ → Prop) (h : ∀ j < n, P (3 * j) ∧ P (3 * j + 1) ∧ P (3 * j + 2)) : ∀ i < 3 * n, P i := by
  intro i hi
  have := h (i / 3) (by omega)
  rcases (by omega : i = 3 * (i / 3) ∨ i = 3 * (i / 3) + 1 ∨ i = 3 * (i / 3) + 2) with e | e | e <;> rw [e] <;> tauto

theorem Base.orth {a b c : E} (B : Base a b c) {f : ℕ → E} (h0 : f 0 = a) (h1 : f 1 = b) (h2 : f 2 = c) {i j : ℕ} (hi : i < 3) (hj : j < 3)
    (h : i ≠ j) : ⟪f i, f j⟫_ℝ = 0 := by
  have b1 := B.ab
  have b2 := B.ac
  have b3 := B.bc
  interval_cases i <;> interval_cases j <;> first
    | exact absurd rfl h
    | (simp only [h0, h1, h2]; first | assumption | rwa [real_inner_comm])

theorem OK.unit {m L : ℕ} {z u : ℕ → E} (h : OK m L z u) : ∀ i < 3 * m, ‖z i‖ = 1 :=
  lt_or_of_mod (fun i => ‖z i‖ = 1) fun j hj => ⟨(h.base j hj).a1, (h.base j hj).b1, (h.base j hj).c1⟩

theorem OK.lnk {m L : ℕ} {z u : ℕ → E} (h : OK m L z u) {i j : ℕ} (hi : i < 3 * m) (hj : j < 3 * m) (hl : lnk L i j = true) :
    ⟪z i, z j⟫_ℝ = 0 := by
  have rul : ∀ {i j}, i < 3 * m → ruled L i j = true → ⟪z j, z i⟫_ℝ = 0 := by
    intro i j hi hr
    simp only [ruled, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hr
    rw [hr.2]; exact (h.link i hi hr.1.1 hr.1.2).2
  simp only [TwoTerminals.lnk, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hl
  rcases hl with ⟨h1, h2⟩ | h1 | h1
  · have h2 : i ≠ j := fun e => by rw [Eq.mpr Nat.beq_eq e] at h2; exact Bool.noConfusion h2
    have := (h.base (i / 3) (by omega)).orth (f := fun a => z (3 * (i / 3) + a)) rfl rfl rfl (Nat.mod_lt i (by norm_num))
      (Nat.mod_lt j (by norm_num)) (by omega)
    rwa [show 3 * (i / 3) + i % 3 = i by omega, h1, show 3 * (j / 3) + j % 3 = j by omega] at this
  · rw [real_inner_comm]; exact rul hi h1
  · exact rul hj h1

/-- `g` holds below `n`. -/
def allN (g : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => g n && allN g n

theorem allN_sound {g : ℕ → Bool} {n : ℕ} (h : allN g n = true) : ∀ i < n, g i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact ih h.2 i h'
    · exact h.1

/-- Interchange of the two prescribed rays. -/
def swp (s q : ℕ) : ℕ := bif Nat.beq s 0 then q else 1 - q

def homI (L f s m i q : ℕ) : Bool :=
  Nat.blt (dig f i) (3 * m) && (bif Nat.ble q 1 then Nat.beq (dig L (dig f i)) (swp s q) else
    Nat.beq q 15 || (lnk L (dig f (3 * q - 4)) (dig f i) && Nat.blt (3 * q - 4) (3 * m)))

def homOK (m' L' m L f s : ℕ) : Bool :=
  allN (fun i => homI L f s m i (dig L' i) && (Nat.ble (dig L' i) 1 || Nat.beq (dig L' i) 15 || Nat.blt (3 * dig L' i - 4) (3 * m'))) (3 * m') &&
    allN (fun j => lnk L (dig f (3 * j)) (dig f (3 * j + 1)) && lnk L (dig f (3 * j)) (dig f (3 * j + 2)) &&
      lnk L (dig f (3 * j + 1)) (dig f (3 * j + 2))) m'

theorem homOK_sound {m' L' m L f s : ℕ} {z u : ℕ → E} (h : OK m L z u) (hh : homOK m' L' m L f s = true) :
    OK m' L' (fun i => z (dig f i)) fun q => u (swp s q) := by
  rw [homOK, Bool.and_eq_true] at hh
  have h1 := allN_sound hh.1
  have h2 := allN_sound hh.2
  have lt : ∀ i < 3 * m', dig f i < 3 * m := fun i hi => by
    have := h1 i hi
    simp only [homI, Bool.and_eq_true] at this
    exact Eq.mp Nat.blt_eq this.1.1
  have uu : ‖u (swp s 0)‖ = 1 ∧ ‖u (swp s 1)‖ = 1 := by
    unfold swp; cases Nat.beq s 0
    · exact ⟨h.u1, h.u0⟩
    · exact ⟨h.u0, h.u1⟩
  refine ⟨uu.1, uu.2, fun j hj => ?_, fun i hi h3 => ?_, fun i hi h3 h4 => ?_⟩
  · have k := h2 j hj
    simp only [Bool.and_eq_true] at k
    have l0 := lt (3 * j) (by omega)
    have l1 := lt (3 * j + 1) (by omega)
    have l2 := lt (3 * j + 2) (by omega)
    exact ⟨h.unit _ l0, h.unit _ l1, h.unit _ l2, h.lnk l0 l1 k.1.1, h.lnk l0 l2 k.1.2, h.lnk l1 l2 k.2⟩
  · have k := h1 i hi
    simp only [homI, Bool.and_eq_true] at k
    have k := k.1.2
    rw [Eq.mpr Nat.ble_eq (by omega : dig L' i ≤ 1), Bool.cond_true, Nat.beq_eq] at k
    have := h.pole _ (lt i hi) (by rw [k]; unfold swp; cases Nat.beq s 0 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega)
    rwa [k] at this
  · have k := h1 i hi
    simp only [homI, Bool.and_eq_true] at k
    have b1 : Nat.ble (dig L' i) 1 = false := Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega
    have b2 : Nat.beq (dig L' i) 15 = false := Bool.eq_false_iff.2 fun h => by have := Eq.mp Nat.beq_eq h; omega
    rw [b1, b2, Bool.cond_false, Bool.false_or, Bool.false_or, Bool.false_or, Bool.and_eq_true] at k
    have k2 : 3 * dig L' i - 4 < 3 * m' := Eq.mp Nat.blt_eq k.2
    exact ⟨k2, h.lnk (lt _ k2) (lt i hi) k.1.2.1⟩

theorem inner_swp (u : ℕ → E) (s : ℕ) : ⟪u (swp s 0), u (swp s 1)⟫_ℝ = ⟪u 0, u 1⟫_ℝ := by
  unfold swp; cases Nat.beq s 0
  · exact real_inner_comm _ _
  · rfl

/-- The numbers of a blocked configuration as one list. -/
def code (k : ℕ) (C : ℕ → ℕ → ℕ) : ℕ := enc ((List.range (3 * (k + 1))).map fun n => bif Nat.beq (n % 3) 2 && Nat.blt (n / 3) k then 15 else C (n / 3) (n % 3))

theorem Blk.ok {k : ℕ} {C : ℕ → ℕ → ℕ} {z : ℕ → ℕ → E} {u : ℕ → E} (h : Blk k C z u) (hk : k ≤ 12) :
    OK (k + 1) (code k C) (fun n => z (n / 3) (n % 3)) u := by
  have ths : ∀ j ≤ k, ∀ i < 3, (i = 2 → j = k) → C j i < j + 2 ∧ ⟪u (C j i), z j i⟫_ℝ = 0 := by
    intro j hj i hi h2
    rcases (by omega : i < 2 ∨ i = 2) with h3 | rfl
    · exact h.cause j hj i h3
    · obtain rfl := h2 rfl; exact h.third
  have dg : ∀ n < 3 * (k + 1), (dig (code k C) n = 15 ∧ n % 3 = 2 ∧ n / 3 < k) ∨
      (dig (code k C) n = C (n / 3) (n % 3) ∧ (n % 3 = 2 → n / 3 = k)) := by
    intro n hn
    have e : ∀ n, (bif Nat.beq (n % 3) 2 && Nat.blt (n / 3) k then 15 else C (n / 3) (n % 3)) = if n % 3 = 2 ∧ n / 3 < k then 15 else C (n / 3) (n % 3) := by
      intro n
      by_cases h : n % 3 = 2 ∧ n / 3 < k
      · rw [ite_eq_left h, Eq.mpr Nat.beq_eq h.1, Eq.mpr Nat.blt_eq h.2]; rfl
      · rw [ite_eq_right h]
        have : (Nat.beq (n % 3) 2 && Nat.blt (n / 3) k) = false := Bool.eq_false_iff.2 fun h' => by
          rw [Bool.and_eq_true] at h'; exact h ⟨Eq.mp Nat.beq_eq h'.1, Eq.mp Nat.blt_eq h'.2⟩
        rw [this]; rfl
    have : dig (code k C) n = if n % 3 = 2 ∧ n / 3 < k then 15 else C (n / 3) (n % 3) := by
      unfold code
      rw [dig_enc]
      · rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, List.getElem_range, e]
      · intro a ha
        obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
        rw [List.mem_range] at hn
        rw [e]; split_ifs with h
        · norm_num
        · have := (ths (n / 3) (by omega) (n % 3) (by omega) (by omega)).1; omega
    by_cases h : n % 3 = 2 ∧ n / 3 < k
    · rw [ite_eq_left h] at this; exact Or.inl ⟨this, h⟩
    · rw [ite_eq_right h] at this; exact Or.inr ⟨this, by omega⟩
  refine ⟨h.u0, h.u1, fun j hj => ?_, fun n hn h1 => ?_, fun n hn h1 h2 => ?_⟩
  · have := h.base j (by omega)
    rw [show (3 * j) / 3 = j by omega, show (3 * j) % 3 = 0 by omega, show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega,
      show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]
    exact this
  · rcases dg n hn with h3 | h3
    · omega
    · rw [h3.1]; exact (ths (n / 3) (by omega) (n % 3) (by omega) h3.2).2
  · rcases dg n hn with h3 | h3
    · omega
    · obtain ⟨h4, h5⟩ := ths (n / 3) (by omega) (n % 3) (by omega) h3.2
      rw [h3.1] at h1 h2 ⊢
      refine ⟨by omega, ?_⟩
      have e : C (n / 3) (n % 3) = (C (n / 3) (n % 3) - 2) + 2 := by omega
      rw [e, h.forced _ (by omega)] at h5
      rw [show (3 * C (n / 3) (n % 3) - 4) / 3 = C (n / 3) (n % 3) - 2 by omega, show (3 * C (n / 3) (n % 3) - 4) % 3 = 2 by omega]
      exact h5

end TwoTerminals
