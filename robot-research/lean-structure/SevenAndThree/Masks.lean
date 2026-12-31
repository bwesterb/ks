import SevenAndThree.Data

/-!
# Section 3 of 056bp24: the count with bit masks

A **shape** `(d, u, s)` describes one new base for the 24 colours of the palette: `d` no available ray, `u` one available ray (not an old one), `s` the parts of `u` for each ray.
`price`: every colour that can fail costs at least two.  `Good` is a finite check for one shape; `outer`, `inner` are the loops over the triples, with proofs that they are right.
-/

open Finset

namespace SevenAndThree

/-! ### Bits -/

/-- The set of the first `k` bits. -/
def bitsOf (k n : ℕ) : Finset (Fin k) := univ.filter fun j => n.testBit j = true

/-- The colours in a mask. -/
def bits (n : ℕ) : Finset (Fin 24) := bitsOf 24 n

/-- The number of ones among the first `k` bits. -/
def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + ones k (n / 2)

theorem card_bitsOf (k n : ℕ) : (bitsOf k n).card = ones k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [ones, ← ih, bitsOf, card_filter, Fin.sum_univ_succ, bitsOf, card_filter]
    congr 1
    · rw [Fin.val_zero, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    · refine sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, Nat.testBit_succ]

theorem mem_bits {n : ℕ} {j : Fin 24} : j ∈ bits n ↔ n.testBit j = true := by simp [bits, bitsOf]

theorem bits_or (a b : ℕ) : bits (a ||| b) = bits a ∪ bits b := by ext j; simp [mem_bits]
theorem bits_and (a b : ℕ) : bits (a &&& b) = bits a ∩ bits b := by ext j; simp [mem_bits]

def full : ℕ := 16777215

theorem bits_full (a : ℕ) : bits (full ^^^ a) = (bits a)ᶜ := by
  ext j; simp only [mem_bits, mem_compl, Nat.testBit_xor]
  have : full.testBit j = true := by revert j; decide
  rw [this]; simp

theorem bits_sub {a b : ℕ} (h : a &&& b = a) : bits a ⊆ bits b := by rw [← h, bits_and]; exact inter_subset_right

/-- Removing the lowest one makes the set smaller. -/
theorem lower {z : ℕ} (h : z ≠ 0) (lt : z < 2 ^ 24) : (bits (z &&& (z - 1))).card < (bits z).card := by
  refine card_lt_card ⟨by rw [bits_and]; exact inter_subset_left, fun s => ?_⟩
  have : z &&& (z - 1) = z := Nat.eq_of_testBit_eq fun i => by
    by_cases k : i < 24
    · rw [Nat.testBit_and]
      by_cases t : z.testBit i = true
      · have := s (mem_bits.2 t : (⟨i, k⟩ : Fin 24) ∈ bits z)
        have := mem_bits.1 this
        rw [Nat.testBit_and] at this; rw [this, t]
      · rw [Bool.not_eq_true] at t; rw [t, Bool.false_and]
    · have : z.testBit i = false := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 k)))
      rw [Nat.testBit_and, this, Bool.false_and]
  have le : z &&& (z - 1) ≤ z - 1 := Nat.and_le_right
  omega

/-- Evaluate `n` before going on (this only makes the kernel faster). -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n

theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

/-- At least four ones. -/
def four (z : ℕ) : Bool := force z fun z => force (Nat.land z (Nat.pred z)) fun a => force (Nat.land a (Nat.pred a)) fun b => Nat.ble 1 (Nat.land b (Nat.pred b))

theorem four_le {z : ℕ} (lt : z < 2 ^ 24) (h : four z = true) : 4 ≤ (bits z).card := by
  unfold four at h
  simp only [force_eq] at h
  replace h : ((z &&& (z - 1)) &&& ((z &&& (z - 1)) - 1)) &&& (((z &&& (z - 1)) &&& ((z &&& (z - 1)) - 1)) - 1) ≠ 0 := Nat.one_le_iff_ne_zero.1 (Nat.le_of_ble_eq_true h)
  have ne : ∀ {x : ℕ}, x &&& (x - 1) ≠ 0 → x ≠ 0 := fun h e => h (by rw [e]; rfl)
  have lt' : ∀ {x : ℕ}, x < 2 ^ 24 → x &&& (x - 1) < 2 ^ 24 := fun h => lt_of_le_of_lt Nat.and_le_left h
  have l1 := lower (ne (ne (ne h))) lt
  have l2 := lower (ne (ne h)) (lt' lt)
  have l3 := lower (ne h) (lt' (lt' lt))
  have l4 := lower h (lt' (lt' (lt' lt)))
  omega

theorem or_lt {a b : ℕ} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) : a ||| b < 2 ^ 24 := Nat.or_lt_two_pow ha hb
theorem and_lt {a b : ℕ} (hb : b < 2 ^ 24) : a &&& b < 2 ^ 24 := Nat.and_lt_two_pow _ hb
theorem xor_lt {a : ℕ} (ha : a < 2 ^ 24) : full ^^^ a < 2 ^ 24 := Nat.xor_lt_two_pow (by decide) ha

/-! ### Three bases -/

/-- The colours that can fail: `d, u, m` for the base with the marked ray, `e, v` and `f, w` for the others. -/
def cover (d u m e v f w : ℕ) : Finset (Fin 24) := bits d ∪ bits e ∪ bits f ∪ bits m ∪ (bits u ∩ bits v) ∪ (bits u ∩ bits w) ∪ (bits v ∩ bits w)

theorem cover_bits (d u m e v f w : ℕ) : bits (d ||| m ||| e ||| (u &&& v) ||| f ||| ((u ||| v) &&& w)) = cover d u m e v f w := by
  ext j
  simp only [cover, bits_or, bits_and, mem_union, mem_inter]
  grind

theorem cover_symm (d u m e v f w : ℕ) : cover d u m e v f w = cover d u m f w e v := by
  ext j; simp only [cover, mem_union, mem_inter]; tauto

/-- **The price**: every colour that can fail costs at least two. -/
theorem price {d u m e v f w : ℕ} (h : bits m ⊆ bits u) : 2 * (cover d u m e v f w).card ≤ (2 * (bits d).card + (bits u).card + (bits m).card) + (2 * (bits e).card + (bits v).card) + (2 * (bits f).card + (bits w).card) := by
  have c : ∀ s : Finset (Fin 24), s.card = ∑ j, if j ∈ s then 1 else 0 := fun s => by rw [← card_filter, filter_mem_eq_inter, univ_inter]
  simp only [c, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hm := @h j
  simp only [cover, mem_union, mem_inter]
  by_cases h1 : j ∈ bits d <;> by_cases h2 : j ∈ bits u <;> by_cases h3 : j ∈ bits m <;> by_cases h4 : j ∈ bits e <;> by_cases h5 : j ∈ bits v <;> by_cases h6 : j ∈ bits f <;> by_cases h7 : j ∈ bits w <;>
    simp only [h1, h2, h3, h4, h5, h6, h7, true_or, or_true, and_true, true_and, and_false, false_and, or_false, ite_true, ite_false] at hm ⊢ <;> first | omega | exact absurd (hm trivial) id

/-- The inner loop: the third base runs through the list until its price is too small. -/
def inner (B base ei : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (f, w, p) :: t => cond (Nat.ble B p) (cond (four (Nat.xor full (Nat.lor (Nat.lor base f) (Nat.land ei w)))) (inner B base ei t) false) true

/-- The second base. -/
def outer (A dm u : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (e, v, p) :: t => cond (Nat.ble 42 (Nat.add A (Nat.add p p)))
      (cond (force (Nat.sub (Nat.sub 42 A) p) fun B => force (Nat.lor (Nat.lor dm e) (Nat.land u v)) fun b => force (Nat.lor u v) fun ei => inner B b ei ((e, v, p) :: t)) (outer A dm u t) false) true

theorem cond_iff {a b : Bool} {P : Prop} (h : a = false → P) (k : cond a b true = true) : P ∨ b = true := by
  cases a
  · exact Or.inl (h rfl)
  · exact Or.inr k

theorem cond_and {a b : Bool} (k : cond a b false = true) : a = true ∧ b = true := by
  cases a
  · cases k
  · exact ⟨rfl, k⟩

theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := not_le.1 fun k => by rw [Nat.ble_eq_true_of_le k] at h; exact absurd h (by decide)

theorem inner_cons {B base ei f w p : ℕ} {t : List (ℕ × ℕ × ℕ)} (h : inner B base ei ((f, w, p) :: t) = true) : p < B ∨ (four (full ^^^ (base ||| f ||| (ei &&& w))) = true ∧ inner B base ei t = true) :=
  (cond_iff ble_false h).imp_right cond_and

theorem outer_cons {A dm u e v p : ℕ} {t : List (ℕ × ℕ × ℕ)} (h : outer A dm u ((e, v, p) :: t) = true) :
    A + 2 * p < 42 ∨ (inner (42 - A - p) (dm ||| e ||| (u &&& v)) (u ||| v) ((e, v, p) :: t) = true ∧ outer A dm u t = true) := by
  rcases cond_iff (P := A + 2 * p < 42) (fun k => by have : A + (p + p) < 42 := ble_false k; omega) h with k | k
  · exact Or.inl k
  · have k := cond_and k
    simp only [force_eq] at k
    exact Or.inr k

theorem inner_sound {B base ei : ℕ} {L : List (ℕ × ℕ × ℕ)} (s : L.Pairwise fun a b => b.2.2 ≤ a.2.2) (h : inner B base ei L = true) : ∀ q ∈ L, B ≤ q.2.2 → four (full ^^^ (base ||| q.1 ||| (ei &&& q.2.1))) = true := by
  induction L with
  | nil => exact fun q hq => absurd hq List.not_mem_nil
  | cons a t ih =>
    obtain ⟨f, w, p⟩ := a
    rw [List.pairwise_cons] at s
    replace h := inner_cons h
    intro q hq le
    rcases h with h | h
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact absurd h (not_lt.2 le)
      · exact absurd (h.trans_le le) (not_lt.2 (s.1 q hq))
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact h.1
      · exact ih s.2 h.2 q hq le

theorem outer_sound {A d m u : ℕ} {L : List (ℕ × ℕ × ℕ)} (s : L.Pairwise fun a b => b.2.2 ≤ a.2.2) (small : ∀ q ∈ L, q.1 < 2 ^ 24 ∧ q.2.1 < 2 ^ 24) (hd : d < 2 ^ 24) (hm : m < 2 ^ 24) (h : outer A (d ||| m) u L = true) :
    ∀ q ∈ L, ∀ r ∈ L, 42 ≤ A + q.2.2 + r.2.2 → (cover d u m q.1 q.2.1 r.1 r.2.1).card ≤ 20 := by
  induction L with
  | nil => exact fun q hq => absurd hq List.not_mem_nil
  | cons a t ih =>
    obtain ⟨e, v, p⟩ := a
    have s' := s
    rw [List.pairwise_cons] at s
    replace h := outer_cons h
    have top : ∀ q ∈ (e, v, p) :: t, q.2.2 ≤ p := fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact le_refl _
      · exact s.1 q hq
    intro q hq r hr le
    rcases h with h | ⟨h1, h2⟩
    · have := top q hq; have := top r hr; omega
    have one : ∀ r ∈ (e, v, p) :: t, 42 ≤ A + p + r.2.2 → (cover d u m e v r.1 r.2.1).card ≤ 20 := fun r hr le => by
      have k := inner_sound s' h1 r hr (by omega)
      have lt : full ^^^ (d ||| m ||| e ||| (u &&& v) ||| r.1 ||| ((u ||| v) &&& r.2.1)) < 2 ^ 24 := by
        have he := (small _ List.mem_cons_self : e < 2 ^ 24 ∧ v < 2 ^ 24); have hr := small r hr
        exact xor_lt (or_lt (or_lt (or_lt (or_lt (or_lt hd hm) he.1) (and_lt he.2)) hr.1) (and_lt hr.2))
      have := four_le lt k
      have co : ∀ a, (bits (full ^^^ a)).card + (bits a).card = 24 := fun a => by rw [bits_full, card_compl_add_card, Fintype.card_fin]
      have co := co (d ||| m ||| e ||| (u &&& v) ||| r.1 ||| ((u ||| v) &&& r.2.1))
      rw [cover_bits] at co; omega
    rcases List.mem_cons.1 hq with rfl | hq'
    · exact one r hr le
    · rcases List.mem_cons.1 hr with rfl | hr'
      · rw [cover_symm]; exact one q hq (by simp only at le ⊢; omega)
      · exact ih s.2 (fun q hq => small q (List.mem_cons_of_mem _ hq)) h2 q hq' r hr' le

/-- A shape: `d`, `u`, and the parts of `u`. -/
abbrev Shape := ℕ × ℕ × List ℕ

/-- `a` is contained in `b`. -/
def below (a b : ℕ) : Bool := Nat.beq (Nat.land a b) a

theorem below_sub {a b : ℕ} (h : below a b = true) : bits a ⊆ bits b := bits_sub (Nat.eq_of_beq_eq_true h)

/-- One of the elements of the list satisfies `f`. -/
def some' {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: t => cond (f a) true (some' f t)

theorem some'_iff {α : Type} {f : α → Bool} {L : List α} (h : some' f L = true) : ∃ a ∈ L, f a = true := by
  induction L with
  | nil => cases h
  | cons a t ih =>
    unfold some' at h
    cases k : f a with
    | true => exact ⟨a, List.mem_cons_self, k⟩
    | false => rw [k] at h; obtain ⟨b, hb, e⟩ := ih h; exact ⟨b, List.mem_cons_of_mem _ hb, e⟩

/-- **The check of one shape**: price at most 13, and 24 with a marked part; larger prices are below a case of the lists. -/
def Good (h : Shape) : Bool :=
  force h.1 fun d => force h.2.1 fun u => force (2 * ones 24 d + ones 24 u) fun p =>
  (Nat.ble p 13 && (Nat.ble p 4 || some' (fun q => cond (below d q.1) (below u (Nat.lor q.1 q.2.1)) false) high)) &&
    h.2.2.all fun m => force m fun m => force (p + ones 24 m) fun r => (below m u && Nat.ble r 24) &&
      (Nat.ble r 15 || some' (fun q => cond (below d q.1) (cond (below u (Nat.lor q.1 q.2.1)) (below m (Nat.lor q.1 q.2.2.1)) false) false) pivots)

theorem good_out {d u : ℕ} {s : List ℕ} (h : Good (d, u, s) = true) :
    (2 * (bits d).card + (bits u).card ≤ 13 ∧ (2 * (bits d).card + (bits u).card < 5 ∨ ∃ q ∈ high, bits d ⊆ bits q.1 ∧ bits u ⊆ bits q.1 ∪ bits q.2.1)) ∧
      ∀ m ∈ s, (bits m ⊆ bits u ∧ 2 * (bits d).card + (bits u).card + (bits m).card ≤ 24) ∧ (2 * (bits d).card + (bits u).card + (bits m).card < 16 ∨
        ∃ q ∈ pivots, bits d ⊆ bits q.1 ∧ bits u ⊆ bits q.1 ∪ bits q.2.1 ∧ bits m ⊆ bits q.1 ∪ bits q.2.2.1) := by
  have c : ∀ n, (bits n).card = ones 24 n := card_bitsOf 24
  simp only [Good, force_eq, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Nat.ble_eq] at h
  simp only [c]
  refine ⟨⟨h.1.1, h.1.2.imp (fun k => by omega) fun k => ?_⟩, fun m hm => ⟨⟨below_sub (h.2 m hm).1.1, (h.2 m hm).1.2⟩, (h.2 m hm).2.imp (fun k => by omega) fun k => ?_⟩⟩
  · obtain ⟨q, hq, e⟩ := some'_iff k
    have e := cond_and e
    exact ⟨q, hq, below_sub e.1, by have := below_sub e.2; rwa [show Nat.lor q.1 q.2.1 = q.1 ||| q.2.1 from rfl, bits_or] at this⟩
  · obtain ⟨q, hq, e⟩ := some'_iff k
    have e := cond_and e; have e' := cond_and e.2
    exact ⟨q, hq, below_sub e.1, by have := below_sub e'.1; rwa [show Nat.lor q.1 q.2.1 = q.1 ||| q.2.1 from rfl, bits_or] at this,
      by have := below_sub e'.2; rwa [show Nat.lor q.1 q.2.2.1 = q.1 ||| q.2.2.1 from rfl, bits_or] at this⟩

end SevenAndThree
