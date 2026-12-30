import TurnsHarmonic.Pack

/-!
# All 384 sums at once

For a table `T` with the period 384 and heights `V j`, the 384 sums `∑ j, (T (a - j) - V j)` (cut off at 0) are made with ten
operations on numbers of `384 · 384` lanes: the row `j` has the lanes `T (a - j)`, the heights are spread by one multiplication and
one mask, and the rows are added by one remainder modulo `R - 1`, `R = 2 ^ (32 · 384)`.
-/

namespace TangentTurns

open TurnsHarmonic Finset

set_option exponentiation.threshold 1000
set_option maxRecDepth 4000

attribute [local irreducible] pk

local notation "RR" => BB ^ 384

theorem RR_pos : 0 < RR := by unfold BB; positivity

/-! ### Rows -/

theorem pk_rows (g : ℕ → ℕ) : ∀ m : ℕ, pk (m * 384) g = ∑ j ∈ range m, RR ^ j * pk 384 fun a => g (384 * j + a)
  | 0 => by rw [zero_mul, range_zero, sum_empty]; unfold pk; rfl
  | m + 1 => by
      rw [show (m + 1) * 384 = m * 384 + 384 by ring, pk_append, pk_rows g m, sum_range_succ, ← pow_mul]
      congr 2
      · congr 1; ring
      · exact pk_congr fun i _ => by congr 1; ring

theorem pk_sum_fun (n : ℕ) (f : ℕ → ℕ → ℕ) : ∀ m : ℕ, ∑ j ∈ range m, pk n (f j) = pk n fun a => ∑ j ∈ range m, f j a
  | 0 => by
      have := pk_mul 0 n fun _ => 0
      simp only [zero_mul] at this
      simp only [range_zero, sum_empty]; exact this
  | m + 1 => by
      rw [sum_range_succ, pk_sum_fun n f m, pk_add]
      exact pk_congr fun i _ => by rw [sum_range_succ]

theorem pk_const (n c : ℕ) : (pk n fun _ => c) = c * ∑ k ∈ range n, BB ^ k := by
  induction n with
  | zero => unfold pk; simp
  | succ n ih =>
    rw [add_comm n 1, pk_append n 1, ih, add_comm 1 n, sum_range_succ']
    have : (pk 1 fun _ => c) = c := by unfold pk; unfold pk; simp
    rw [this, pow_one, pow_zero, mul_add, mul_one, mul_left_comm, mul_sum (a := BB)]
    simp only [pow_succ', add_comm]

theorem ones_mul (n : ℕ) : (BB - 1) * ∑ k ∈ range n, BB ^ k + 1 = BB ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, add_right_comm, ih, pow_succ]
    have : 1 ≤ BB := by norm_num [BB]
    obtain ⟨b, hb⟩ : ∃ b, BB = b + 1 := ⟨BB - 1, by omega⟩
    rw [hb]; simp only [Nat.add_sub_cancel]; ring

theorem rows_modEq {r : ℕ} (hr : 0 < r) (y : ℕ → ℕ) : ∀ m : ℕ, (∑ j ∈ range m, r ^ j * y j) % (r - 1) = (∑ j ∈ range m, y j) % (r - 1)
  | 0 => by simp
  | m + 1 => by
      have one : r ≡ 1 [MOD r - 1] := by
        have : r - 1 + 1 ≡ 1 [MOD r - 1] := Nat.add_modEq_left
        rwa [Nat.sub_add_cancel hr] at this
      rw [sum_range_succ, sum_range_succ]
      refine Nat.ModEq.add (rows_modEq hr y m) ?_
      have := (one.pow m).mul_right (y m)
      rwa [one_pow, one_mul] at this

/-- Rows are added modulo `R - 1`. -/
theorem rows_mod {m : ℕ} {x : ℕ → ℕ → ℕ} (h : ∀ a < 384, ∑ j ∈ range m, x j a < BB - 1) :
    (∑ j ∈ range m, RR ^ j * pk 384 (x j)) % (RR - 1) = pk 384 fun a => ∑ j ∈ range m, x j a := by
  refine (rows_modEq RR_pos _ m).trans ?_
  rw [pk_sum_fun]
  refine Nat.mod_eq_of_lt ?_
  have h1 : (pk 384 fun a => ∑ j ∈ range m, x j a) + (pk 384 fun a => BB - 2 - ∑ j ∈ range m, x j a) = pk 384 fun _ => BB - 2 := by
    rw [pk_add]
    exact pk_congr fun a ha => by have := h a ha; omega
  rw [pk_const] at h1
  have h2 := ones_mul 384
  have h3 : 0 < ∑ k ∈ range 384, BB ^ k := sum_pos (fun k _ => by unfold BB; positivity) ⟨0, by simp⟩
  have h4 : BB - 1 = (BB - 2) + 1 := by norm_num [BB]
  rw [h4, add_mul, one_mul] at h2
  generalize RR = r at *
  omega

/-! ### Building the rows -/

/-- `2 ^ d` rows from the row `s` on. -/
def gt (f : ℕ → ℕ) (R : ℕ) : ℕ → ℕ → ℕ
  | 0, s => f s
  | d + 1, s => Nat.add (gt f R d s) (Nat.mul (Nat.pow R (Nat.pow 2 d)) (gt f R d (Nat.add s (Nat.pow 2 d))))

/-- 384 rows. -/
def g3 (f : ℕ → ℕ) (R : ℕ) : ℕ :=
  Nat.add (gt f R 7 0) (Nat.add (Nat.mul (Nat.pow R 128) (gt f R 7 128)) (Nat.mul (Nat.pow R 256) (gt f R 7 256)))

theorem gt_eq (f : ℕ → ℕ) (R : ℕ) : ∀ d s : ℕ, gt f R d s = ∑ j ∈ range (2 ^ d), R ^ j * f (s + j)
  | 0, s => by simp [gt]
  | d + 1, s => by
      rw [gt, gt_eq f R d, gt_eq f R d, pow_succ, mul_two, sum_range_add]
      show _ + R ^ 2 ^ d * _ = _
      rw [mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      show _ * (_ * f (s + 2 ^ d + j)) = _
      rw [pow_add, mul_assoc, add_assoc]

theorem g3_eq (f : ℕ → ℕ) (R : ℕ) : g3 f R = ∑ j ∈ range 384, R ^ j * f j := by
  have key : ∀ a b : ℕ, R ^ a * ∑ j ∈ range b, R ^ j * f (a + j) = ∑ j ∈ range b, R ^ (a + j) * f (a + j) := fun a b => by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [← mul_assoc, ← pow_add]
  have e : ∑ j ∈ range (128 + (128 + 128)), R ^ j * f j = ∑ j ∈ range 128, R ^ j * f j +
      (R ^ 128 * ∑ j ∈ range 128, R ^ j * f (128 + j) + R ^ 256 * ∑ j ∈ range 128, R ^ j * f (256 + j)) := by
    rw [sum_range_add, sum_range_add, key, key]
    simp only [← add_assoc]
  have e7 : (2 : ℕ) ^ 7 = 128 := by norm_num
  refine Eq.trans ?_ e.symm
  unfold g3
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
  rw [gt_eq, gt_eq, gt_eq, e7]
  simp only [zero_add]

/-! ### Spreading the heights -/

/-- The heights in the lanes `0, 384, 768, …`. -/
theorem spread {V : ℕ → ℕ} (hV : ∀ j < 384, V j < 2147483648) :
    (pk 384 V * ∑ k ∈ range 384, (BB ^ 383) ^ k) &&& ((∑ j ∈ range 384, RR ^ j) * 4294967295) = ∑ j ∈ range 384, RR ^ j * V j := by
  have hB : BB = 4294967296 := rfl
  have b0 : 0 < BB := by norm_num [BB]
  have hV' : ∀ j < 384, V j < BB := fun j hj => (hV j hj).trans (by norm_num [BB])
  set A := pk 384 V with hA
  -- a number below `2 ^ 31` in its top lane
  have top : ∀ n, n + 1 ≤ 384 → pk (n + 1) V + 2147483648 ≤ 2147483648 * BB ^ n + (if n = 0 then 2147483648 else 0) := by
    intro n hn
    rw [pk_append 1 n]
    have e1 : (pk 1 fun i => V (n + i)) = V n := by unfold pk; unfold pk; simp
    rw [e1]
    have v := hV n (by omega)
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · have : pk 0 V = 0 := by unfold pk; rfl
      rw [this]; simp; omega
    · rw [ite_eq_right hp.ne', add_zero]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have l1 : pk (k + 1) V + 2147483648 * (∑ i ∈ range (k + 1), BB ^ i) ≤ BB ^ (k + 1) := by
        rw [← pk_const, pk_add]
        exact (pk_lt fun i hi => by have := hV i (by omega); omega).le
      have l2 : 1 ≤ ∑ i ∈ range (k + 1), BB ^ i := by
        rw [sum_range_succ']; simp
      generalize BB ^ (k + 1) = P at *
      nlinarith
  -- the partial sums
  have low : ∀ i ≤ 384, 0 < i → ∑ k ∈ range i, (BB ^ 383) ^ k * A ≤ 2147483648 * BB ^ (383 * i) := by
    intro i hi hp
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    clear hp
    induction i with
    | zero =>
      have := top 383 (by norm_num)
      rw [ite_eq_right (by norm_num), show 383 + 1 = 384 from rfl] at this
      simp only [zero_add, sum_range_one, pow_zero, one_mul, mul_one]
      omega
    | succ i ih =>
      rw [sum_range_succ]
      have a1 := ih (by omega)
      have a2 := top 383 (by norm_num)
      rw [ite_eq_right (by norm_num), add_zero] at a2
      have a3 := Nat.mul_le_mul_left (BB ^ (383 * (i + 1))) a2
      rw [← pow_mul]
      rw [show 383 * (i + 1 + 1) = 383 * (i + 1) + 383 by ring, pow_add BB (383 * (i + 1)) 383]
      generalize BB ^ (383 * (i + 1)) = P at *
      rw [mul_add] at a3
      linarith
  -- the lanes with a multiple of 384
  have ln : ∀ i < 384, lane (A * ∑ k ∈ range 384, (BB ^ 383) ^ k) (384 * i) = V i := by
    intro i hi
    rw [lane, shr_eq, mul_comm A, sum_mul]
    obtain ⟨n, hn⟩ : ∃ n, 384 = i + 1 + n := ⟨384 - (i + 1), by omega⟩
    have s1 : ∑ k ∈ range 384, (BB ^ 383) ^ k * A = ∑ k ∈ range i, (BB ^ 383) ^ k * A + BB ^ (383 * i) * A +
        BB ^ (384 * i + 1) * (∑ k ∈ range n, BB ^ (382 - i) * (BB ^ 383) ^ k * A) := by
      conv_lhs => rw [hn, sum_range_add, sum_range_succ]
      rw [← pow_mul, mul_sum]
      congr 1
      by_cases hn0 : n = 0
      · subst hn0; simp
      refine sum_congr rfl fun k _ => ?_
      rw [pow_add, ← pow_mul, ← mul_assoc, ← mul_assoc, ← pow_add]
      congr 3; have : i ≤ 382 := by omega
      omega
    have s2 : A = pk i V + BB ^ i * (V i + BB * pk n fun a => V (i + (a + 1))) := by
      rw [hA, show (384 : ℕ) = i + (n + 1) by omega, pk_append (n + 1) i, pk_succ]; simp
    have s3 : ∑ k ∈ range i, (BB ^ 383) ^ k * A + BB ^ (383 * i) * pk i V < BB ^ (384 * i) := by
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · have : pk 0 V = 0 := by unfold pk; rfl
        simp [this]
      · have a1 := low i hi.le hp
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have a2 := top k hi.le
        have a3 : pk (k + 1) V + 2147483648 < BB ^ (k + 1) := by
          have p1 : 1 ≤ BB ^ k := Nat.one_le_pow _ _ b0
          rw [pow_succ]
          split_ifs at a2 with h0
          · subst h0
            have := hV 0 (by norm_num)
            have e1 : pk (0 + 1) V = V 0 := by unfold pk; unfold pk; simp
            rw [e1, hB]; omega
          · rw [hB] at *; omega
        have a4 := (Nat.mul_lt_mul_left (a := BB ^ (383 * (k + 1))) (by positivity)).2 a3
        rw [show 384 * (k + 1) = 383 * (k + 1) + (k + 1) by ring, pow_add BB (383 * (k + 1))]
        rw [mul_add] at a4
        linarith
    have s4 : ∑ k ∈ range 384, (BB ^ 383) ^ k * A = (∑ k ∈ range i, (BB ^ 383) ^ k * A + BB ^ (383 * i) * pk i V) +
        BB ^ (384 * i) * (V i + BB * ((pk n fun a => V (i + (a + 1))) + ∑ k ∈ range n, BB ^ (382 - i) * (BB ^ 383) ^ k * A)) := by
      rw [s1]
      conv_lhs => enter [1, 2]; rw [s2]
      rw [show 384 * i = 383 * i + i by ring, pow_succ, pow_add]
      ring
    rw [s4, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt s3, zero_add]
    show (_ + BB * _) % BB = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hV' i hi)]
  -- the mask
  have hlt : A * ∑ k ∈ range 384, (BB ^ 383) ^ k < BB ^ (384 * 384) := by
    have := low 384 le_rfl (by norm_num)
    rw [mul_comm A, sum_mul]
    refine this.trans_lt ?_
    rw [show 384 * 384 = 383 * 384 + 384 by norm_num, pow_add]
    refine (Nat.mul_comm _ _).trans_lt ((Nat.mul_lt_mul_left (by positivity)).2 ?_)
    calc 2147483648 < BB ^ 1 := by norm_num [BB]
      _ ≤ BB ^ 384 := Nat.pow_le_pow_right b0 (by norm_num)
  have single : ∀ c : ℕ, (pk 384 fun a => if a = 0 then c else 0) = c := fun c => by
    rw [show (384 : ℕ) = 383 + 1 by norm_num, pk_succ]
    have := pk_mul 0 383 fun _ => 0
    simp only [zero_mul] at this
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_true, ite_false]
    rw [← this]; simp
  have rows : ∀ c : ℕ → ℕ, (pk (384 * 384) fun p => if p % 384 = 0 then c (p / 384) else 0) = ∑ j ∈ range 384, RR ^ j * c j := by
    intro c
    rw [pk_rows]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    refine (pk_congr fun a ha => ?_).trans (single (c j))
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    split_ifs with h
    · subst h; congr 1; omega
    · rfl
  have hm := rows fun _ => 4294967295
  rw [← sum_mul] at hm
  rw [← hm]
  conv_lhs => rw [pk_lanes _ _ hlt]
  rw [pk_land (fun i _ => lane_lt _ _) (fun i _ => by split_ifs <;> norm_num [BB]), ← rows]
  refine pk_congr fun p hp => ?_
  split_ifs with h
  · have e : p = 384 * (p / 384) := by omega
    have hi : p / 384 < 384 := by omega
    have := ln _ hi
    rw [← e] at this
    rw [this]
    have hw := hV' _ hi
    have : V (p / 384) &&& (2 ^ 32 - 1) = V (p / 384) % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod _ 32
    norm_num at this
    rw [this, Nat.mod_eq_of_lt (by exact hw)]
  · exact Nat.and_zero _

/-! ### The sums -/

/-- The constants. -/
structure Gc where
  C1 : ℕ
  mask : ℕ
  ones : ℕ
  R1 : ℕ
  HG : ℕ
  top : ℕ

/-- What they are. -/
structure GcOK (g : Gc) : Prop where
  C1 : g.C1 = ∑ k ∈ range 384, (BB ^ 383) ^ k
  mask : g.mask = (∑ j ∈ range 384, RR ^ j) * 4294967295
  ones : g.ones = ∑ k ∈ range 384, BB ^ k
  R1 : g.R1 = RR - 1
  HG : g.HG = hi31 (384 * 384)
  top : g.top = pk 384 fun _ => 3221225472

/-- The 384 sums; `TH` is the rows plus `2 ^ 31` in every lane. -/
def gsum (g : Gc) (TH MV : ℕ) : ℕ :=
  Nat.mod ((fun D => Nat.land D (Nat.mul (Nat.shiftRight (Nat.land D g.HG) 31) 2147483647))
    (Nat.sub TH (Nat.mul (Nat.land (Nat.mul MV g.C1) g.mask) g.ones))) g.R1

/-- The rows of a table given by its rows. -/
def giant (g : Gc) (R : ℕ) (f : ℕ → ℕ) : ℕ := Nat.add (g3 f R) g.HG

theorem gsum_eq {g : Gc} (hg : GcOK g) {t : ℕ → ℕ → ℕ} (ht : ∀ j < 384, ∀ a < 384, t j a < 8388608) {f : ℕ → ℕ}
    (hf : ∀ j < 384, f j = pk 384 (t j)) {V : ℕ → ℕ} (hV : ∀ j < 384, V j < 2147483648) :
    gsum g (giant g RR f) (pk 384 V) = pk 384 fun a => ∑ j ∈ range 384, (t j a - V j) := by
  have e1 : g3 f RR = pk (384 * 384) fun p => t (p / 384) (p % 384) := by
    rw [g3_eq, pk_rows]
    refine sum_congr rfl fun j hj => ?_
    rw [hf j (mem_range.1 hj)]
    congr 1
    refine pk_congr fun a ha => ?_
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]; congr 1; omega
  have e2 : (pk 384 V * g.C1 &&& g.mask) * g.ones = pk (384 * 384) fun p => V (p / 384) := by
    rw [hg.C1, hg.mask, hg.ones, spread hV, pk_rows, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pk_const]
    congr 1
    exact pk_congr fun a ha => by congr 1; omega
  have e3 := psub_eq (N := 384 * 384) (f := fun p => t (p / 384) (p % 384)) (g := fun p => V (p / 384))
    (fun p hp => (ht _ (by omega) _ (by omega)).trans (by norm_num)) (fun p hp => hV _ (by omega))
  rw [psub_def, ← e1, ← e2, ← hg.HG] at e3
  show (_ &&& _) % g.R1 = _
  refine (congrArg (· % g.R1) e3).trans ?_
  rw [pk_rows, hg.R1]
  have e4 : ∀ j, (pk 384 fun a => t ((384 * j + a) / 384) ((384 * j + a) % 384) - V ((384 * j + a) / 384)) = pk 384 fun a => t j a - V j :=
    fun j => pk_congr fun a ha => by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, show (384 * j + a) / 384 = j by omega]
  simp only [e4]
  refine rows_mod fun a ha => ?_
  refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 8388608 fun j hj => (Nat.sub_le _ _).trans (ht j (mem_range.1 hj) a ha).le) ?_
  simp [BB]

/-- A test: all lanes below `2 ^ 30`. -/
theorem small_of {s : ℕ → ℕ} (hs : ∀ i < 384, s i < BB) (h : pk 384 s &&& (pk 384 fun _ => 3221225472) = 0) :
    ∀ i < 384, s i < 1073741824 := by
  intro i hi
  rw [pk_land hs (fun i _ => by norm_num [BB])] at h
  have h1 : s i &&& 3221225472 = 0 := by
    have := lane_pk (N := 384) (f := fun i => s i &&& 3221225472) (fun i hi => Nat.and_le_left.trans_lt (hs i hi)) hi
    rw [h] at this
    rw [← this]; simp [lane]
  have h2 := Nat.and_div_two_pow (a := s i) (b := 3221225472) (n := 30)
  rw [h1] at h2
  have h3 : s i / 2 ^ 30 &&& (2 ^ 2 - 1) = s i / 2 ^ 30 % 2 ^ 2 := Nat.and_two_pow_sub_one_eq_mod _ 2
  have h4 := hs i hi
  unfold BB at h4
  norm_num at h2 h3
  rw [← h2] at h3
  omega

/-! ### Making the constants -/

def mkGc (R : ℕ) (K : Gc → Bool) : Bool :=
  force (Nat.sub R 1) fun R1 => force (Nat.div R1 4294967295) fun ones =>
  force (Nat.div (Nat.sub (Nat.pow R 384) 1) R1) fun rep =>
  force (Nat.div (Nat.sub (Nat.pow (Nat.pow 4294967296 383) 384) 1) (Nat.sub (Nat.pow 4294967296 383) 1)) fun C1 =>
  force (Nat.mul rep 4294967295) fun mask => force (Nat.mul rep (Nat.mul 2147483648 ones)) fun HG =>
  force (Nat.mul 3221225472 ones) fun top => K ⟨C1, mask, ones, R1, HG, top⟩

theorem mkGc_sound {K : Gc → Bool} (h : mkGc RR K = true) : ∃ g, GcOK g ∧ K g = true := by
  unfold mkGc at h
  simp only [force_eq] at h
  have two : ∀ n, n ≠ 0 → 2 ≤ BB ^ n := fun n hn =>
    (show 2 ≤ BB by norm_num [BB]).trans (Nat.le_self_pow hn _)
  have o : Nat.div (Nat.sub RR 1) 4294967295 = ∑ k ∈ range 384, BB ^ k := (Nat.geomSum_eq (by norm_num [BB]) 384).symm
  have r : Nat.div (Nat.sub (Nat.pow RR 384) 1) (Nat.sub RR 1) = ∑ k ∈ range 384, RR ^ k := (Nat.geomSum_eq (two 384 (by norm_num)) 384).symm
  have c : Nat.div (Nat.sub (Nat.pow (Nat.pow 4294967296 383) 384) 1) (Nat.sub (Nat.pow 4294967296 383) 1) =
      ∑ k ∈ range 384, (BB ^ 383) ^ k := (Nat.geomSum_eq (two 383 (by norm_num)) 384).symm
  rw [o, r, c] at h
  refine ⟨_, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, h⟩
  · unfold hi31
    rw [pk_rows]
    show (∑ k ∈ range 384, RR ^ k) * (2147483648 * _) = _
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [pk_const]
  · exact (pk_const 384 3221225472).symm

end TangentTurns
