import TurnsHarmonic.Pack

/-!
# All sums `S(a)` at once

`S(a) = ∑ j, (T(a - j) - M j)₊` for `a = 0 … 383`: one number with `384 · 384` lanes, the lane `a + 384 j` for the term `j` of `S(a)`.
The sum over the blocks `j` is the remainder modulo `BB ^ 384 - 1`.
-/

namespace TurnsHarmonic

open Finset

set_option maxRecDepth 4000
set_option exponentiation.threshold 100

theorem BB_val : BB = 4294967296 := rfl

attribute [local irreducible] BB

/-! ### `pk` as a sum -/

theorem pk_eq_sum : ∀ (N : ℕ) (f : ℕ → ℕ), pk N f = ∑ i ∈ range N, f i * BB ^ i
  | 0, f => by simp [pk]
  | N + 1, f => by
      rw [pk_succ, pk_eq_sum N, sum_range_succ', mul_sum, add_comm]
      congr 1
      · exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
      · simp

theorem sum_blocks (m : ℕ) (F : ℕ → ℕ) : ∀ k, ∑ i ∈ range (m * k), F i = ∑ j ∈ range k, ∑ a ∈ range m, F (a + m * j)
  | 0 => by simp
  | k + 1 => by
      rw [Nat.mul_succ, sum_range_add, sum_blocks m F k, sum_range_succ]
      congr 1
      exact sum_congr rfl fun a _ => by rw [add_comm]

theorem sum_pk {ι : Type*} (s : Finset ι) (N : ℕ) (b : ι → ℕ → ℕ) : ∑ k ∈ s, pk N (b k) = pk N fun i => ∑ k ∈ s, b k i := by
  simp only [pk_eq_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_mul]

/-- A block moved by `s` lanes. -/
theorem pk_block {n s N : ℕ} (h : s + n ≤ N) (g : ℕ → ℕ) :
    pk n g * BB ^ s = pk N fun i => if s ≤ i ∧ i < s + n then g (i - s) else 0 := by
  rw [pk_eq_sum, pk_eq_sum]
  have : ∀ i, (if s ≤ i ∧ i < s + n then g (i - s) else 0) * BB ^ i = if s ≤ i ∧ i < s + n then g (i - s) * BB ^ i else 0 :=
    fun i => by split_ifs <;> simp
  simp only [this]
  rw [← sum_filter]
  have e : (range N).filter (fun i => s ≤ i ∧ i < s + n) = Ico s (s + n) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [e, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_mul]
  exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left, pow_add]; ring

attribute [local irreducible] pk hi31

/-! ### From one lane per term to one block per term -/

/-- The constants of the wide numbers. -/
structure WideOK (C MS ON HW R1 : ℕ) : Prop where
  C : C = ∑ k ∈ range 384, BB ^ (383 * k)
  MS : MS = pk (384 * 384) fun i => if i % 384 = 0 then BB - 1 else 0
  ON : ON = ∑ a ∈ range 384, BB ^ a
  HW : HW = hi31 (384 * 384)
  R1 : R1 = BB ^ 384 - 1

theorem and_ones {x : ℕ} (h : x < BB) : x &&& (BB - 1) = x := by
  have : BB - 1 = 2 ^ 32 - 1 := by norm_num [BB_val]
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (h.trans_le (by norm_num [BB_val]))

theorem spread_eq {g : ℕ → ℕ} (hg : ∀ j < 384, g j < 2147483648) :
    (pk 384 g * ∑ k ∈ range 384, BB ^ (383 * k)) &&& (pk (384 * 384) fun i => if i % 384 = 0 then BB - 1 else 0) =
      pk (384 * 384) fun i => if i % 384 = 0 then g (i / 384) else 0 := by
  have e : pk 384 g * ∑ k ∈ range 384, BB ^ (383 * k) =
      pk (384 * 384) fun i => ∑ k ∈ range 384, if 383 * k ≤ i ∧ i < 383 * k + 384 then g (i - 383 * k) else 0 := by
    rw [mul_sum, ← sum_pk]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    exact pk_block (by omega) g
  have small : ∀ i, (∑ k ∈ range 384, if 383 * k ≤ i ∧ i < 383 * k + 384 then g (i - 383 * k) else 0) < BB := by
    intro i
    rw [← sum_filter]
    have hs : (range 384).filter (fun k => 383 * k ≤ i ∧ i < 383 * k + 384) ⊆ {i / 383, i / 383 - 1} := by
      intro k hk
      simp only [mem_filter, mem_range, mem_insert, mem_singleton] at hk ⊢; omega
    have hc := (card_le_card hs).trans (card_le_two)
    have h1 := sum_le_card_nsmul ((range 384).filter fun k => 383 * k ≤ i ∧ i < 383 * k + 384) (fun k => g (i - 383 * k)) 2147483647
      (fun k hk => by
        simp only [mem_filter, mem_range] at hk
        have := hg (i - 383 * k) (by omega)
        omega)
    rw [smul_eq_mul] at h1
    have h2 := Nat.mul_le_mul_right 2147483647 hc
    have := BB_val
    omega
  refine (congrArg (· &&& _) e).trans ?_
  refine (pk_land (fun i _ => small i) (fun i _ => by split_ifs <;> norm_num [BB_val])).trans ?_
  refine pk_congr fun i hi => ?_
  split_ifs with h
  · rw [and_ones (small i), sum_eq_single (i / 384)]
    · rw [ite_eq_left (by omega)]; congr 1; omega
    · intro k hk hne
      have := mem_range.1 hk
      exact ite_eq_right (by omega)
    · intro hn; exact absurd (mem_range.2 (by omega)) hn
  · rw [Nat.and_zero]

theorem broad_eq (g : ℕ → ℕ) : (pk (384 * 384) fun i => if i % 384 = 0 then g (i / 384) else 0) * ∑ a ∈ range 384, BB ^ a =
    pk (384 * 384) fun i => g (i / 384) := by
  rw [pk_eq_sum, pk_eq_sum, sum_blocks, sum_blocks, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single 0]
  · rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have := mem_range.1 ha
    rw [ite_eq_left (by omega), show (0 + 384 * j) / 384 = j by omega, show (a + 384 * j) / 384 = j by omega, zero_add, pow_add]; ring
  · intro a ha hne
    have := mem_range.1 ha
    rw [ite_eq_right (by omega), zero_mul]
  · intro hn; exact absurd (mem_range.2 (by norm_num)) hn

/-- The sum of the blocks. -/
theorem fold_mod {G : ℕ → ℕ} (h : ∀ a < 384, ∑ j ∈ range 384, G (a + 384 * j) < BB - 1) :
    pk (384 * 384) G % (BB ^ 384 - 1) = pk 384 fun a => ∑ j ∈ range 384, G (a + 384 * j) := by
  have b1 : 1 < BB := by norm_num [BB_val]
  have hlt : ∀ n, 0 < n → ∀ f : ℕ → ℕ, (∀ a < n, f a < BB - 1) → pk n f < BB ^ n - 1 := by
    intro n hn f hf
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : pk n (fun i => f (i + 1)) < BB ^ n := pk_lt fun i hi => (hf (i + 1) (by omega)).trans_le (Nat.sub_le _ _)
    have h2 := hf 0 (by omega)
    rw [pk_succ, pow_succ]
    have h3 : BB * (pk n fun i => f (i + 1)) + BB ≤ BB * BB ^ n := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    rw [mul_comm (BB ^ n)]
    omega
  have hp : 1 ≤ BB ^ 384 := Nat.one_le_pow _ _ (by omega)
  have mod1 : BB ^ 384 ≡ 1 [MOD (BB ^ 384 - 1)] := by
    have := (Nat.modEq_iff_dvd' hp).2 (dvd_refl _)
    exact this.symm
  have key : pk (384 * 384) G ≡ pk 384 (fun a => ∑ j ∈ range 384, G (a + 384 * j)) [MOD (BB ^ 384 - 1)] := by
    rw [← sum_pk, pk_eq_sum, sum_blocks]
    refine Nat.ModEq.sum fun j _ => ?_
    rw [pk_eq_sum]
    refine Nat.ModEq.sum fun a _ => ?_
    rw [pow_add, pow_mul, ← mul_assoc]
    simpa using (mod1.pow j).mul_left (G (a + 384 * j) * BB ^ a)
  rw [key]
  exact Nat.mod_eq_of_lt (hlt 384 (by norm_num) _ h)

/-! ### The program -/

/-- `psub`, with `XH = X + H` prepared.  Not forced: the kernel then keeps fewer copies of the long numbers. -/
def psubH (H XH Y : ℕ) : ℕ :=
  Nat.land (Nat.sub XH Y) (Nat.mul (Nat.shiftRight (Nat.land (Nat.sub XH Y) H) 31) 2147483647)

theorem psubH_eq (H X Y : ℕ) : psubH H (X + H) Y = psub H X Y := by rw [psub_def]; rfl

/-- `∑ x (l + j) · R ^ j` over `j < 2 ^ k`. -/
def tree (R : ℕ) (x : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, l => x l
  | k + 1, l => Nat.add (tree R x k l) (Nat.mul (tree R x k (Nat.add l (Nat.pow 2 k))) (Nat.pow R (Nat.pow 2 k)))

theorem tree_eq (R : ℕ) (x : ℕ → ℕ) : ∀ k l, tree R x k l = ∑ j ∈ range (2 ^ k), x (l + j) * R ^ j
  | 0, l => by simp [tree]
  | k + 1, l => by
      rw [tree, tree_eq R x k, tree_eq R x k, pow_succ, mul_two, sum_range_add]
      show _ + _ * R ^ 2 ^ k = _
      rw [sum_mul]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      show x (l + 2 ^ k + j) * R ^ j * R ^ 2 ^ k = _
      rw [pow_add, add_assoc]; ring

theorem two_parts (R : ℕ) (x : ℕ → ℕ) (a b : ℕ) :
    tree R x a 0 + tree R x b (2 ^ a) * R ^ 2 ^ a = ∑ j ∈ range (2 ^ a + 2 ^ b), x j * R ^ j := by
  rw [tree_eq, tree_eq, sum_range_add, sum_mul]
  congr 1
  · exact sum_congr rfl fun j _ => by rw [zero_add]
  · refine sum_congr rfl fun j _ => ?_
    rw [pow_add R]; ring

/-- The number with the 384 blocks `x j`. -/
def horner (R : ℕ) (x : ℕ → ℕ) : ℕ := tree R x 8 0 + tree R x 7 (2 ^ 8) * R ^ 2 ^ 8

theorem horner_eq (R : ℕ) (x : ℕ → ℕ) : horner R x = ∑ j ∈ range 384, x j * R ^ j :=
  (two_parts R x 8 7).trans (congrArg (fun n => ∑ j ∈ range n, x j * R ^ j) (by norm_num))

theorem horner_pk {f : ℕ → ℕ → ℕ} {x : ℕ → ℕ} (hx : ∀ j < 384, x j = pk 384 (f j)) :
    horner (BB ^ 384) x = pk (384 * 384) fun i => f (i / 384) (i % 384) := by
  rw [horner_eq, pk_eq_sum, sum_blocks]
  refine sum_congr rfl fun j hj => ?_
  rw [hx j (mem_range.1 hj), pk_eq_sum, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have := mem_range.1 ha
  rw [show (a + 384 * j) / 384 = j by omega, show (a + 384 * j) % 384 = a by omega, pow_add, pow_mul]; ring

/-- **All sums.** -/
theorem wide_sum {C MS ON HW R1 : ℕ} (w : WideOK C MS ON HW R1) {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ} (hf : ∀ j a, f j a < 8388608)
    (hg : ∀ j < 384, g j < 2147483648) {TH : ℕ} (hT : TH = (pk (384 * 384) fun i => f (i / 384) (i % 384)) + HW) :
    psubH HW TH (((pk 384 g * C) &&& MS) * ON) % R1 = pk 384 fun a => ∑ j ∈ range 384, (f j a - g j) := by
  rw [hT, w.C, w.MS, w.ON, w.R1, spread_eq hg, broad_eq, psubH_eq, w.HW,
    psub_eq (fun i _ => (hf _ _).trans (by norm_num)) (fun i hi => hg _ (by omega)), fold_mod]
  · refine pk_congr fun a ha => sum_congr rfl fun j _ => ?_
    rw [show (a + 384 * j) / 384 = j by omega, show (a + 384 * j) % 384 = a by omega]
  · intro a _
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 8388608 fun j _ => (Nat.sub_le _ _).trans (hf _ _).le) ?_
    simp [BB_val]

/-- No lane has one of its two top bits. -/
theorem small_of {N : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < BB) (h : pk N f &&& (pk N fun _ => 3221225472) = 0) :
    ∀ i < N, f i < 1073741824 := by
  intro i hi
  rw [pk_land hf (fun _ _ => by norm_num [BB_val])] at h
  have h1 := lane_pk (N := N) (f := fun i => f i &&& 3221225472) (fun i hi => (Nat.and_le_left).trans_lt (hf i hi)) hi
  rw [h] at h1
  have h2 : f i &&& 3221225472 = 0 := by rw [← h1]; simp [lane]
  have h3 : (f i &&& 3221225472) >>> 30 = 0 := by rw [h2]; rfl
  rw [Nat.shiftRight_and_distrib, show 3221225472 >>> 30 = 2 ^ 2 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] at h3
  have h4 : f i < 4294967296 := by have := hf i hi; rwa [BB_val] at this
  norm_num at h3
  omega

/-! ### The constants in closed form -/

theorem geo {x : ℕ} (hx : 2 ≤ x) (n : ℕ) : ∑ k ∈ range n, x ^ k = (x ^ n - 1) / (x - 1) := Nat.geomSum_eq hx n

theorem two_le {n : ℕ} (hn : n ≠ 0) : 2 ≤ BB ^ n := (show 2 ≤ BB by norm_num [BB_val]).trans (Nat.le_self_pow hn _)

theorem closed_C (m k : ℕ) (hm : m ≠ 0) : (BB ^ (m * k) - 1) / (BB ^ m - 1) = ∑ i ∈ range k, BB ^ (m * i) := by
  rw [pow_mul, ← geo (two_le hm)]
  exact sum_congr rfl fun k _ => by rw [pow_mul]

theorem closed_MS (m k : ℕ) (hm : m ≠ 0) : (BB - 1) * ((BB ^ (m * k) - 1) / (BB ^ m - 1)) =
    pk (m * k) fun i => if i % m = 0 then BB - 1 else 0 := by
  rw [closed_C m k hm, pk_eq_sum, sum_blocks, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single 0]
  · rw [ite_eq_left (by rw [Nat.add_mul_mod_self_left, Nat.zero_mod]), zero_add]
  · intro a ha hne
    rw [ite_eq_right (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.1 ha)]; exact hne), zero_mul]
  · intro hn; exact absurd (mem_range.2 (Nat.pos_of_ne_zero hm)) hn

theorem closed_HW (N : ℕ) : 2147483648 * ((BB ^ N - 1) / (BB - 1)) = hi31 N := by
  rw [← geo (by norm_num [BB_val])]
  rw [hi31, pk_eq_sum, mul_sum]

theorem wide_const : WideOK ((BB ^ (383 * 384) - 1) / (BB ^ 383 - 1)) ((BB - 1) * ((BB ^ (384 * 384) - 1) / (BB ^ 384 - 1)))
    ((BB ^ 384 - 1) / (BB - 1)) (2147483648 * ((BB ^ (384 * 384) - 1) / (BB - 1))) (BB ^ 384 - 1) where
  C := closed_C 383 384 (by norm_num)
  MS := closed_MS 384 384 (by norm_num)
  ON := (geo (by norm_num [BB_val]) 384).symm
  HW := closed_HW (384 * 384)
  R1 := by with_reducible rfl

end TurnsHarmonic
