import FiveMoreRays.Machine
import Mathlib

/-! # Packed numbers and bit masks: the lemmas about natural numbers for the finite check -/

namespace FiveMoreRays.Machine

open Finset

/-- The numbers `f 0, ..., f (m-1)` in places of `b` bits. -/
def pack (b m : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range m, f i * 2 ^ (b * i)

lemma pack_succ (b m : ℕ) (f : ℕ → ℕ) : pack b (m + 1) f = 2 ^ (b * m) * f m + pack b m f := by
  rw [pack, sum_range_succ, ← pack]; ring

lemma pack_lt {b m : ℕ} {f : ℕ → ℕ} (h : ∀ i < m, f i < 2 ^ b) : pack b m f < 2 ^ (b * m) := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack_succ]
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h m (by omega)
    calc 2 ^ (b * m) * f m + pack b m f < 2 ^ (b * m) * f m + 2 ^ (b * m) := by omega
      _ = 2 ^ (b * m) * (f m + 1) := by ring
      _ ≤ 2 ^ (b * m) * 2 ^ b := Nat.mul_le_mul_left _ h2
      _ = _ := by rw [← pow_add]; ring_nf

lemma testBit_pack {b m : ℕ} (hb : 0 < b) {f : ℕ → ℕ} (h : ∀ i < m, f i < 2 ^ b) (t : ℕ) :
    (pack b m f).testBit t = (decide (t / b < m) && (f (t / b)).testBit (t % b)) := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have h1 := pack_lt fun i (hi : i < m) => h i (by omega)
    rw [pack_succ, Nat.testBit_two_pow_mul_add _ h1, ih fun i hi => h i (by omega)]
    split_ifs with c
    · have : t / b < m := (Nat.div_lt_iff_lt_mul hb).2 (by rwa [mul_comm])
      simp [this, Nat.lt_succ_of_lt this]
    · have c' : m ≤ t / b := (Nat.le_div_iff_mul_le hb).2 (by rw [mul_comm]; omega)
      rcases Nat.eq_or_lt_of_le c' with e | e
      · subst e
        have : t - b * (t / b) = t % b := by have := Nat.div_add_mod t b; omega
        simp [this]
      · have h2 : ¬ t / b < m + 1 := by omega
        simp only [h2, decide_false, Bool.false_and]
        apply Nat.testBit_lt_two_pow
        refine (h m (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
        have : b * (m + 1) ≤ t := (Nat.mul_le_mul_left b e).trans (Nat.mul_div_le t b)
        rw [mul_add] at this; omega

lemma testBit_pack' {b m : ℕ} {f : ℕ → ℕ} (h : ∀ i < m, f i < 2 ^ b) {i j : ℕ} (hi : i < m) (hj : j < b) :
    (pack b m f).testBit (b * i + j) = (f i).testBit j := by
  rw [testBit_pack (by omega) h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp [hi]

lemma pack_add (b m : ℕ) (f g : ℕ → ℕ) : pack b m f + pack b m g = pack b m fun i => f i + g i := by
  simp only [pack, ← sum_add_distrib, add_mul]
lemma mul_pack (b m a : ℕ) (f : ℕ → ℕ) : a * pack b m f = pack b m fun i => a * f i := by
  simp only [pack, mul_sum, mul_assoc]
lemma pack_congr {b m : ℕ} {f g : ℕ → ℕ} (h : ∀ i < m, f i = g i) : pack b m f = pack b m g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

lemma land_pack {b m : ℕ} (hb : 0 < b) {f g : ℕ → ℕ} (hf : ∀ i < m, f i < 2 ^ b) (hg : ∀ i < m, g i < 2 ^ b) :
    Nat.land (pack b m f) (pack b m g) = pack b m fun i => Nat.land (f i) (g i) := by
  apply Nat.eq_of_testBit_eq
  intro t
  change (pack b m f &&& pack b m g).testBit t = _
  rw [Nat.testBit_and, testBit_pack hb hf, testBit_pack hb hg,
    testBit_pack hb (f := fun i => Nat.land (f i) (g i)) fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (hf i hi)]
  change _ = (_ && (f (t / b) &&& g (t / b)).testBit (t % b))
  rw [Nat.testBit_and]
  cases decide (t / b < m) <;> simp

lemma all61_eq : all61 = pack 128 26 fun _ => 2 ^ 61 - 1 := by decide +kernel
lemma all67_eq : all67 = pack 128 26 fun _ => 2 ^ 67 - 1 := by decide +kernel
lemma ones_eq : ones = pack 128 26 fun _ => 1 := by decide +kernel
lemma all32_eq : all32 = pack 128 26 fun _ => 2 ^ 32 - 1 := by decide +kernel
lemma carry_eq : carry = pack 128 26 fun _ => 2 ^ 32 := by decide +kernel

lemma testBit_shiftRight' (x s t : ℕ) : (Nat.shiftRight x s).testBit t = x.testBit (s + t) := Nat.testBit_shiftRight ..

/-- A shift inside the places. -/
lemma shift_pack {f : ℕ → ℕ} (hf : ∀ i < 26, f i < 2 ^ 128) {s r : ℕ} (hsr : s + r ≤ 128) :
    Nat.land (Nat.shiftRight (pack 128 26 f) s) (pack 128 26 fun _ => 2 ^ r - 1) =
      pack 128 26 fun i => f i / 2 ^ s % 2 ^ r := by
  apply Nat.eq_of_testBit_eq
  intro t
  have p1 : ∀ i < 26, (fun _ : ℕ => 2 ^ r - 1) i < 2 ^ 128 := fun i _ => by
    have : 2 ^ r ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 0 < 2 ^ r := by positivity
    change 2 ^ r - 1 < _
    omega
  have p2 : ∀ i < 26, (fun i => f i / 2 ^ s % 2 ^ r) i < 2 ^ 128 := fun i _ =>
    (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  change (Nat.shiftRight (pack 128 26 f) s &&& pack 128 26 _).testBit t = _
  rw [Nat.testBit_and, testBit_shiftRight', testBit_pack (by norm_num) hf, testBit_pack (by norm_num) p1,
    testBit_pack (by norm_num) p2]
  simp only [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : t % 128 < r
  · have e1 : (s + t) / 128 = t / 128 := by omega
    have e2 : (s + t) % 128 = t % 128 + s := by omega
    rw [e1, e2]
    simp only [h, decide_true, Bool.and_true, Bool.true_and]
    cases decide (t / 128 < 26) <;> simp
  · simp [h]

lemma fold_pack {f : ℕ → ℕ} (hf : ∀ i < 26, f i < 2 ^ 128) :
    fold (pack 128 26 f) = pack 128 26 fun i => f i % 2 ^ 61 + f i / 2 ^ 61 := by
  have h1 : Nat.land (pack 128 26 f) all61 = pack 128 26 fun i => f i % 2 ^ 61 := by
    have := shift_pack hf (s := 0) (r := 61) (by norm_num)
    rw [all61_eq]
    simpa using this
  have h2 := shift_pack hf (s := 61) (r := 67) (by norm_num)
  change Nat.land (pack 128 26 f) all61 + Nat.land (Nat.shiftRight (pack 128 26 f) 61) all67 = _
  rw [h1, all67_eq, h2, pack_add]
  refine pack_congr fun i hi => ?_
  rw [Nat.mod_eq_of_lt (a := f i / 2 ^ 61) (by have := hf i hi; omega)]

lemma mod_pack {f : ℕ → ℕ} (hf : ∀ i < 26, f i < 2) : pack 128 26 f % M127 = pack 1 26 f := by
  have h1 : pack 128 26 f ≡ pack 1 26 f [MOD M127] := by
    refine Nat.ModEq.sum fun i _ => Nat.ModEq.mul_left _ ?_
    rw [pow_mul, pow_mul]
    exact Nat.ModEq.pow i (by decide)
  have h2 : pack 1 26 f < M127 := by
    have := pack_lt (b := 1) (m := 26) (f := f) fun i hi => by simpa using hf i hi
    exact this.trans (by decide)
  exact h1.trans (by rfl) |>.symm ▸ Nat.mod_eq_of_lt h2

/-- A place that is 0 modulo the prime gives a bit. -/
theorem zero_pack {f : ℕ → ℕ} (hf : ∀ i < 26, f i < 2 ^ 127) {i : ℕ} (hi : i < 26) (h : f i % M61 = 0) :
    (zero (pack 128 26 f)).testBit i = true := by
  let f1 : ℕ → ℕ := fun i => f i + (2 ^ 61 - 1)
  let f2 : ℕ → ℕ := fun i => f1 i % 2 ^ 61 + f1 i / 2 ^ 61
  let f3 : ℕ → ℕ := fun i => f2 i % 2 ^ 61 + f2 i / 2 ^ 61
  have b1 : ∀ i < 26, f1 i < 2 ^ 128 := fun i hi => by have := hf i hi; simp only [f1]; omega
  have b2 : ∀ i < 26, f2 i < 2 ^ 68 := fun i hi => by have := b1 i hi; simp only [f2]; omega
  have b3 : ∀ i < 26, f3 i < 2 ^ 61 + 128 := fun i hi => by have := b2 i hi; simp only [f3]; omega
  have e1 : Nat.add (fold (fold (Nat.add (pack 128 26 f) all61))) ones = pack 128 26 fun i => f3 i + 1 := by
    have : Nat.add (pack 128 26 f) all61 = pack 128 26 f1 := by rw [all61_eq]; exact pack_add ..
    rw [this, fold_pack b1, fold_pack (f := f2) fun i hi => (b2 i hi).trans (by norm_num), ones_eq]
    exact pack_add ..
  have e2 : zero (pack 128 26 f) = pack 1 26 fun i => (f3 i + 1) / 2 ^ 61 % 2 := by
    unfold zero
    rw [e1, ones_eq]
    have := shift_pack (f := fun i => f3 i + 1) (fun i hi => by have := b3 i hi; change f3 i + 1 < _; omega) (s := 61) (r := 1)
      (by norm_num)
    norm_num only at this ⊢
    rw [this]
    exact mod_pack fun i _ => Nat.mod_lt _ (by norm_num)
  have e3 : f3 i = 2 ^ 61 - 1 := by
    have b3 := b3 i hi
    have h' : f i % (2 ^ 61 - 1) = 0 := h
    simp only [f3, f2, f1] at *
    omega
  rw [e2]
  have := testBit_pack' (b := 1) (m := 26) (f := fun i => (f3 i + 1) / 2 ^ 61 % 2) (fun i _ => Nat.mod_lt _ (by norm_num)) hi
    (j := 0) (by norm_num)
  simp only [one_mul, add_zero] at this
  rw [this, e3]; decide

/-! ### Bits of a mask -/

@[simp] lemma tb_lor (x y t : ℕ) : (Nat.lor x y).testBit t = (x.testBit t || y.testBit t) := Nat.testBit_or ..
@[simp] lemma tb_land (x y t : ℕ) : (Nat.land x y).testBit t = (x.testBit t && y.testBit t) := Nat.testBit_and ..
@[simp] lemma tb_clr (x y t : ℕ) : (clr x y).testBit t = (x.testBit t && !y.testBit t) := by
  change (x ^^^ (x &&& y)).testBit t = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit t <;> cases y.testBit t <;> rfl
@[simp] lemma tb_shr (x s t : ℕ) : (Nat.shiftRight x s).testBit t = x.testBit (s + t) := Nat.testBit_shiftRight ..
@[simp] lemma tb_shl (x s t : ℕ) : (Nat.shiftLeft x s).testBit t = (decide (s ≤ t) && x.testBit (t - s)) := by
  change (x <<< s).testBit t = _
  rw [Nat.testBit_shiftLeft]
@[simp] lemma tb_low (k t : ℕ) : (low k).testBit t = decide (t < k) := by
  have : low k = 2 ^ k - 1 := by change 1 <<< k - 1 = _; rw [Nat.one_shiftLeft]
  rw [this, Nat.testBit_two_pow_sub_one]
@[simp] lemma tb_one_shl (s t : ℕ) : (Nat.shiftLeft 1 s).testBit t = decide (s = t) := by
  change (1 <<< s).testBit t = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
lemma tb_row (R i t : ℕ) (h : t < 32) : (row R i).testBit t = R.testBit (32 * i + t) := by
  have : M32 = 2 ^ 32 - 1 := by decide
  unfold row
  rw [tb_land, this, Nat.testBit_two_pow_sub_one, tb_shr]
  simp [h]
lemma tb_col (R i t : ℕ) (h : t < 32) : (col R i).testBit t = R.testBit (128 * i + t) := by
  have : M32 = 2 ^ 32 - 1 := by decide
  unfold col
  rw [tb_land, this, Nat.testBit_two_pow_sub_one, tb_shr]
  simp [h]
lemma tb_row_lt {R i t : ℕ} (h : (row R i).testBit t = true) : t < 32 := by
  have : M32 = 2 ^ 32 - 1 := by decide
  unfold row at h
  rw [tb_land, this, Nat.testBit_two_pow_sub_one] at h
  simp at h; exact h.2

lemma beq0 {n : ℕ} : Nat.beq n 0 = true ↔ ∀ t, n.testBit t = false := by
  rw [Nat.beq_eq]
  exact ⟨fun h t => by simp [h], fun h => Nat.eq_of_testBit_eq (by simpa using h)⟩
lemma beq0' {n : ℕ} : Nat.beq n 0 = false ↔ ∃ t, n.testBit t = true := by
  rw [← Bool.not_eq_true, beq0]; push Not; simp

/-- The lowest bit. -/
lemma drop1_spec : ∀ m : ℕ, m ≠ 0 → ∃ i, m.testBit i = true ∧ (∀ j < i, m.testBit j = false) ∧ Nat.xor m (drop1 m) = 2 ^ i ∧
    ∀ j, (drop1 m).testBit j = (m.testBit j && decide (j ≠ i)) := by
  intro m hm
  have key : ∃ i, m.testBit i = true ∧ (∀ j < i, m.testBit j = false) ∧
      ∀ j, (drop1 m).testBit j = (m.testBit j && decide (j ≠ i)) := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    change ∃ i, _ ∧ _ ∧ ∀ j, (m &&& (m - 1)).testBit j = _
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · obtain ⟨i, h1, h2, h3⟩ := ih k (by omega) (by omega)
      change ∀ j, (k &&& (k - 1)).testBit j = _ at h3
      refine ⟨i + 1, by simpa [Nat.testBit_succ] using h1, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simp
        | succ j => simpa [Nat.testBit_succ] using h2 j (by omega)
      · intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp
        | succ j =>
          have := h3 j
          rw [Nat.testBit_and] at this
          rw [Nat.testBit_succ, Nat.testBit_succ, show 2 * k / 2 = k by omega, show (2 * k - 1) / 2 = k - 1 by omega, this]
          simp
    · refine ⟨0, by simp [Nat.testBit_zero], by simp, ?_⟩
      intro j
      rw [Nat.testBit_and]
      cases j with
      | zero => simp
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 - 1) / 2 = k by omega]
        simp
  obtain ⟨i, h1, h2, h3⟩ := key
  refine ⟨i, h1, h2, ?_, h3⟩
  apply Nat.eq_of_testBit_eq
  intro j
  change (m ^^^ drop1 m).testBit j = _
  rw [Nat.testBit_xor, h3, Nat.testBit_two_pow]
  by_cases h : j = i
  · subst h; simp [h1]
  · have h' : i ≠ j := Ne.symm h
    simp [h, h']

lemma drop1_tb {m a b : ℕ} (ha : m.testBit a = true) (hb : m.testBit b = true) (h : a < b) : (drop1 m).testBit b = true := by
  obtain ⟨i, -, h2, -, h4⟩ := drop1_spec m (by rintro rfl; simp at ha)
  rw [h4, hb]
  have : i ≤ a := by by_contra hh; exact absurd (h2 a (by omega)) (by simp [ha])
  simp; omega

/-- A mask with two bits is not reduced to 0. -/
lemma drop1_two {m a b : ℕ} (h0 : Nat.beq (drop1 m) 0 = true) (ha : m.testBit a = true) (hb : m.testBit b = true) : a = b := by
  rw [beq0] at h0
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (h0 b) (by simp [drop1_tb ha hb h])
  · exact h
  · exact absurd (h0 a) (by simp [drop1_tb hb ha h])

lemma two_spec {m a b c : ℕ} (h0 : two m = true) (ha : m.testBit a = true) (hb : m.testBit b = true) (hc : m.testBit c = true) :
    a = b ∨ a = c ∨ b = c := by
  obtain ⟨i, -, -, -, h4⟩ := drop1_spec m (by rintro rfl; simp at ha)
  by_contra hh
  push Not at hh
  obtain ⟨h1, h2, h3⟩ := hh
  have key : ∀ x y, x ≠ y → m.testBit x = true → m.testBit y = true → x ≠ i → y ≠ i → False := fun x y xy hx hy xi yi =>
    xy (drop1_two h0 (by rw [h4, hx]; simpa using xi) (by rw [h4, hy]; simpa using yi))
  by_cases ai : a = i
  · exact key b c h3 hb hc (fun h => h1 (ai.trans h.symm)) fun h => h2 (ai.trans h.symm)
  · by_cases bi : b = i
    · exact key a c h2 ha hc ai fun h => h3 (bi.trans h.symm)
    · exact key a b h1 ha hb ai bi

/-- A mask with at least three bits. -/
lemma two_false {m : ℕ} (h : two m = false) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ m.testBit a = true ∧ m.testBit b = true ∧
    m.testBit c = true := by
  have ne : ∀ {x : ℕ}, drop1 x ≠ 0 → x ≠ 0 := by rintro x h rfl; exact h rfl
  have h2 : drop1 (drop1 m) ≠ 0 := fun e => by simp [two, e] at h
  obtain ⟨i, a1, a2, -, a4⟩ := drop1_spec m (ne (ne h2))
  obtain ⟨j, b1, b2, -, b4⟩ := drop1_spec _ (ne h2)
  obtain ⟨k, c1, -⟩ := drop1_spec _ h2
  rw [b4] at c1
  simp only [a4, Bool.and_eq_true, decide_eq_true_eq] at b1 c1
  exact ⟨i, j, k, b1.2.symm, c1.1.2.symm, c1.2.symm, a1, b1.1, c1.1.1⟩

lemma lg_spec : ∀ i < 32, lg (2 ^ i) = i := by decide +kernel

lemma bits_zero (z : ℕ) : bits 0 z = [] := rfl
lemma bits_succ (f z : ℕ) : bits (f + 1) z = cond (Nat.beq z 0) [] (lg (Nat.xor z (drop1 z)) :: bits f (drop1 z)) := rfl

lemma mem_bits_aux : ∀ f z s : ℕ, (∀ t, z.testBit t = true → s ≤ t ∧ t < 32) → 32 ≤ s + f →
    ∀ i, i ∈ bits f z ↔ z.testBit i = true := by
  intro f
  induction f with
  | zero =>
    intro z s h hs i
    rw [bits_zero]
    simp only [List.not_mem_nil, false_iff]
    intro hi
    have := h i hi
    omega
  | succ f ih =>
    intro z s h hs i
    rw [bits_succ]
    by_cases hz : z = 0
    · subst hz; simp
    · obtain ⟨j, h1, h2, h3, h4⟩ := drop1_spec z hz
      have hb : Nat.beq z 0 = false := by rw [beq0']; exact ⟨j, h1⟩
      rw [hb, Bool.cond_false, h3, lg_spec j (h j h1).2, List.mem_cons, ih (drop1 z) (s + 1) ?_ (by omega), h4]
      · by_cases e : i = j
        · subst e; simp [h1]
        · simp [e]
      · intro t ht
        rw [h4] at ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        have a := h t ht.1
        have b := h j h1
        have : ¬t < j := fun hh => absurd (h2 t hh) (by simp [ht.1])
        have := ht.2
        exact ⟨by omega, a.2⟩

lemma mem_bits {z : ℕ} (h : z < 2 ^ 32) {i : ℕ} : i ∈ bits 32 z ↔ z.testBit i = true :=
  mem_bits_aux 32 z 0 (fun t ht => ⟨by omega, by
    by_contra hh
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at ht
    exact absurd ht (by simp)⟩) (by omega) i

/-- The list of the bits has no repetition at its beginning. -/
lemma bits_nodup {z : ℕ} (hz : z < 2 ^ 32) {a b : ℕ} {U : List ℕ} (h : bits 32 z = a :: b :: U) : a ≠ b := by
  have lt32 : ∀ t, z.testBit t = true → t < 32 := fun t ht => by
    by_contra hh
    rw [Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at ht
    exact absurd ht (by simp)
  rw [bits_succ] at h
  by_cases h0 : z = 0
  · subst h0; simp at h
  · obtain ⟨i, h1, h2, h3, h4⟩ := drop1_spec z h0
    have hb : Nat.beq z 0 = false := by rw [beq0']; exact ⟨i, h1⟩
    rw [hb, Bool.cond_false, h3, lg_spec i (lt32 i h1)] at h
    obtain ⟨rfl, h5⟩ := List.cons.inj h
    have : b ∈ bits 31 (drop1 z) := by rw [h5]; simp
    rw [mem_bits_aux 31 (drop1 z) 1 ?_ (by omega), h4] at this
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2.symm
    · intro t ht
      rw [h4] at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      have : ¬t < i := fun hh => absurd (h2 t hh) (by simp [ht.1])
      have := ht.2
      exact ⟨by omega, lt32 t ht.1⟩

/-! ### Lists -/

lemma allR_iff {α : Type} (l : List α) (f : α → Bool) : allR l f = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp [allR]
  | cons a l ih =>
    have : allR (a :: l) f = cond (f a) (allR l f) false := rfl
    rw [this]
    cases h : f a <;> simp [h, ih]

lemma mem_app {α : Type} (l m : List α) (a : α) : a ∈ app l m ↔ a ∈ l ∨ a ∈ m := by
  induction l with
  | nil => simp [app]
  | cons b l ih =>
    have : app (b :: l) m = b :: app l m := rfl
    rw [this, List.mem_cons, ih, List.mem_cons, or_assoc]

lemma mem_upto (f n i : ℕ) : i ∈ upto n f ↔ n ≤ i ∧ i < n + f := by
  induction f generalizing n with
  | zero => simp [upto]
  | succ f ih =>
    have : upto n (f + 1) = n :: upto (n + 1) f := rfl
    rw [this, List.mem_cons, ih]; omega

lemma nth_eq (l : List ℕ) (i : ℕ) : nth i l = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (by simp)

lemma force_eq (a : ℕ) (f : ℕ → En) : force a f = f a := by cases a <;> rfl

end FiveMoreRays.Machine
