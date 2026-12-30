import EighteenActive.Extension
import SeventeenActive.Table
import Interval.Cos

/-! # Interval certificates, checked in the kernel (math-model 030c: "the interval test")

A set of right angles between the labels 0 to 31 is one number `M` (bit `32 i + j`).  A certificate is a
list of steps, each one number.  A step derives a new bound for a squared cosine from earlier ones, by the
rules of `squared_intervals.hpp`: the row of a base, a right angle, a path of three right angles.
All bounds are whole multiples of `2⁻²³`, rounded outwards. -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive Interval

namespace EighteenActive

/-- The right angle between the labels `i` and `j` in the number `M`. -/
def edge (M i j : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.shiftRight M (Nat.add (Nat.mul 32 i) j)) 2) 1

lemma edge_eq (M i j : ℕ) : edge M i j = Nat.testBit M (32 * i + j) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  unfold edge
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]; rfl

/-- The vectors have the right angles of `M`. -/
structure Model (M : ℕ) (w : ℕ → E) : Prop where
  ne : ∀ i, w i ≠ 0
  orth : ∀ i < 32, ∀ j < 32, edge M i j = true → ⟪w i, w j⟫_ℝ = 0

/-- `2²³`. -/
def one : ℕ := 8388608

/-- A bound `c / 2²³` for the squared cosine of the labels `i`, `j`, from above if `up`. -/
structure Bound where
  i : ℕ
  j : ℕ
  up : Bool
  c : ℕ

/-! The bounds so far are one number `F`, 40 bits each, the newest in the lowest digits: 24 bits for `c`,
then `i`, `j`, and 1 for "from above".  An entry 0 says that a squared cosine is at least 0. -/

/-- The key of a bound. -/
def key (i j : ℕ) (up : Bool) : ℕ := Nat.add (Nat.add i (Nat.mul 32 j)) (bif up then 1024 else 0)

/-- Entry `r`. -/
def entry (F r : ℕ) : ℕ := Nat.mod (Nat.shiftRight F (Nat.mul 40 r)) 1099511627776

/-- One more bound. -/
def push (F i j : ℕ) (up : Bool) (c : ℕ) : ℕ :=
  Nat.add (Nat.mul F 1099511627776) (Nat.mod (Nat.add (Nat.mul (key i j up) 16777216) (Nat.mod c 16777216)) 1099511627776)

/-- The bound with number `r` from the top (1 is the newest), if it is about `i`, `j` and that side. -/
def look (F r i j : ℕ) (up : Bool) : Option ℕ :=
  bif Nat.beq (Nat.div (entry F (Nat.pred r)) 16777216) (key i j up) ||
      Nat.beq (Nat.div (entry F (Nat.pred r)) 16777216) (key j i up) then
    some (Nat.mod (entry F (Nat.pred r)) 16777216) else none

/-- An upper bound for the labels `i`, `j`: number `r`, or for `r = 0` the trivial one. -/
def hi (M : ℕ) (F r i j : ℕ) : ℕ :=
  bif Nat.beq r 0 then bif edge M i j then 0 else one else (look F r i j true).getD one
/-- A lower bound. -/
def lo (F r i j : ℕ) : ℕ :=
  bif Nat.beq r 0 then 0 else (look F r i j false).getD 0

/-- `⌈m / n⌉`. -/
def cdiv (m n : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add m n) 1) n

/-- The new bound of one step; `none` if the step is not allowed. -/
def derive (M F op a b c d r s : ℕ) : Option Bound :=
  match op with
  | 1 => bif edge M a b && edge M a c && edge M b c then
      some ⟨d, a, true, one - lo F r d b - lo F s d c⟩ else none
  | 2 => bif edge M a b && edge M a c && edge M b c then
      some ⟨d, a, false, one - hi M F r d b - hi M F s d c⟩ else none
  | 3 => bif edge M a b then some ⟨d, a, true, one - lo F r d b⟩ else none
  | 4 => bif edge M a b && edge M b c && edge M c d then
      some ⟨a, d, true, cdiv ((one - lo F r a c) * (one - lo F s b d)) one⟩ else none
  | 5 => bif edge M a b && edge M b c && edge M c d then
      some ⟨a, d, false, (one - hi M F r a c) * (one - hi M F s b d) / one⟩ else none
  | 6 => bif edge M a b && edge M b c && edge M c d && Nat.ble 1 (one - hi M F s b d) then
      some ⟨a, c, false, one - cdiv (hi M F r a d * one) (one - hi M F s b d)⟩ else none
  | 7 => bif edge M a b && edge M b c && edge M c d then
      some ⟨a, c, true, one - lo F r a d * one / (one - lo F s b d)⟩ else none
  | _ => none

/-- One step of a certificate, `rest` the steps after it.  The top digits `v` of a step are the value of the new bound, at most as good as the
derived one.  `F`: the bounds so far; `S`: the cases still open.  Step 0 closes a case: a lower
bound above an upper bound.  Step 8 splits: at most, or at least, a given value; step 9 the same with
the other half first. -/
def step (M t : ℕ) (rest : ℕ → List ℕ → Bool) (F : ℕ) (S : List ℕ) :
    Bool :=
    let op := Nat.mod t 16
    let a := Nat.mod (Nat.div t 16) 32
    let b := Nat.mod (Nat.div t 512) 32
    let r := Nat.mod (Nat.div t 16777216) 4096
    let s := Nat.mod (Nat.div t 68719476736) 4096
    match op with
    | 0 => bif Nat.blt (hi M F r a b) (lo F s a b) then
        (match S with | [] => true | F' :: S' => rest F' S') else false
    | 8 => let v := Nat.div t 281474976710656
        bif Nat.blt a 32 && Nat.blt b 32 && Nat.blt v 16777216 then rest (push F a b true v) (push F a b false v :: S) else false
    | 9 => let v := Nat.div t 281474976710656
        bif Nat.blt a 32 && Nat.blt b 32 && Nat.blt v 16777216 then rest (push F a b false v) (push F a b true v :: S) else false
    | op => match derive M F op a b (Nat.mod (Nat.div t 16384) 32) (Nat.mod (Nat.div t 524288) 32) r s with
      | some g =>
        let v := Nat.div t 281474976710656
        bif Nat.blt v 16777216 && (bif g.up then Nat.ble g.c v else Nat.ble v g.c) then
          rest (push F g.i g.j g.up v) S else false
      | none => false

/-- `derive`, written so that the kernel is quick: no `match` on numbers, no type classes. -/
def deriveK (M F op a b c d r s : ℕ) : Option Bound :=
  bif Nat.beq op 4 then bif edge M a b && edge M b c && edge M c d then
      some ⟨a, d, true, cdiv (Nat.mul (Nat.sub one (lo F r a c)) (Nat.sub one (lo F s b d))) one⟩ else none
  else bif Nat.beq op 7 then bif edge M a b && edge M b c && edge M c d then
      some ⟨a, c, true, Nat.sub one (Nat.div (Nat.mul (lo F r a d) one) (Nat.sub one (lo F s b d)))⟩ else none
  else bif Nat.beq op 6 then bif edge M a b && edge M b c && edge M c d && Nat.ble 1 (Nat.sub one (hi M F s b d)) then
      some ⟨a, c, false, Nat.sub one (cdiv (Nat.mul (hi M F r a d) one) (Nat.sub one (hi M F s b d)))⟩ else none
  else bif Nat.beq op 1 then bif edge M a b && edge M a c && edge M b c then
      some ⟨d, a, true, Nat.sub (Nat.sub one (lo F r d b)) (lo F s d c)⟩ else none
  else bif Nat.beq op 2 then bif edge M a b && edge M a c && edge M b c then
      some ⟨d, a, false, Nat.sub (Nat.sub one (hi M F r d b)) (hi M F s d c)⟩ else none
  else bif Nat.beq op 3 then bif edge M a b then some ⟨d, a, true, Nat.sub one (lo F r d b)⟩ else none
  else bif Nat.beq op 5 then bif edge M a b && edge M b c && edge M c d then
      some ⟨a, d, false, Nat.div (Nat.mul (Nat.sub one (hi M F r a c)) (Nat.sub one (hi M F s b d))) one⟩ else none
  else none

lemma deriveK_eq (M F op a b c d r s : ℕ) : deriveK M F op a b c d r s = derive M F op a b c d r s := by
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | op <;> rfl

/-- `step`, written so that the kernel is quick. -/
def stepK (M t : ℕ) (rest : ℕ → List ℕ → Bool) (F : ℕ) (S : List ℕ) : Bool :=
  bif Nat.beq (Nat.mod t 16) 0 then
    bif Nat.blt (hi M F (Nat.mod (Nat.div t 16777216) 4096) (Nat.mod (Nat.div t 16) 32) (Nat.mod (Nat.div t 512) 32))
        (lo F (Nat.mod (Nat.div t 68719476736) 4096) (Nat.mod (Nat.div t 16) 32) (Nat.mod (Nat.div t 512) 32)) then
      (List.rec (motive := fun _ => Bool) true (fun F' S' _ => rest F' S') S) else false
  else bif Nat.beq (Nat.mod t 16) 8 then
    bif Nat.blt (Nat.mod (Nat.div t 16) 32) 32 && Nat.blt (Nat.mod (Nat.div t 512) 32) 32 &&
        Nat.blt (Nat.div t 281474976710656) 16777216 then
      rest (push F (Nat.mod (Nat.div t 16) 32) (Nat.mod (Nat.div t 512) 32) true (Nat.div t 281474976710656))
        (push F (Nat.mod (Nat.div t 16) 32) (Nat.mod (Nat.div t 512) 32) false (Nat.div t 281474976710656) :: S) else false
  else bif Nat.beq (Nat.mod t 16) 9 then
    bif Nat.blt (Nat.mod (Nat.div t 16) 32) 32 && Nat.blt (Nat.mod (Nat.div t 512) 32) 32 &&
        Nat.blt (Nat.div t 281474976710656) 16777216 then
      rest (push F (Nat.mod (Nat.div t 16) 32) (Nat.mod (Nat.div t 512) 32) false (Nat.div t 281474976710656))
        (push F (Nat.mod (Nat.div t 16) 32) (Nat.mod (Nat.div t 512) 32) true (Nat.div t 281474976710656) :: S) else false
  else Option.rec (motive := fun _ => Bool) false (fun g =>
    bif Nat.blt (Nat.div t 281474976710656) 16777216 &&
        (bif g.up then Nat.ble g.c (Nat.div t 281474976710656) else Nat.ble (Nat.div t 281474976710656) g.c) then
      rest (push F g.i g.j g.up (Nat.div t 281474976710656)) S else false)
    (deriveK M F (Nat.mod t 16) (Nat.mod (Nat.div t 16) 32) (Nat.mod (Nat.div t 512) 32)
      (Nat.mod (Nat.div t 16384) 32) (Nat.mod (Nat.div t 524288) 32) (Nat.mod (Nat.div t 16777216) 4096)
      (Nat.mod (Nat.div t 68719476736) 4096))

lemma stepK_eq (M t : ℕ) (rest : ℕ → List ℕ → Bool) (F : ℕ) (S : List ℕ) : stepK M t rest F S = step M t rest F S := by
  unfold stepK step
  dsimp only
  rw [deriveK_eq]
  generalize Nat.mod t 16 = op
  have other : ∀ op, op ≠ 0 → op ≠ 8 → op ≠ 9 →
      Nat.beq op 0 = false ∧ Nat.beq op 8 = false ∧ Nat.beq op 9 = false := fun op h1 h2 h3 =>
    ⟨Bool.eq_false_iff.2 fun h => h1 (Nat.beq_eq.mp h), Bool.eq_false_iff.2 fun h => h2 (Nat.beq_eq.mp h),
      Bool.eq_false_iff.2 fun h => h3 (Nat.beq_eq.mp h)⟩
  split
  · cases S <;> rfl
  · rfl
  · rfl
  · rename_i h1 h2 h3
    obtain ⟨e1, e2, e3⟩ := other op h1 h2 h3
    rw [e1, e2, e3]
    dsimp only [Bool.cond_false]
    split <;> rename_i h <;> rw [h]

/-- The steps one after the other, then the test `fin` on what is left. -/
def runTo (M : ℕ) (fin : ℕ → List ℕ → Bool) (C : List ℕ) : ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → List ℕ → Bool) fin (fun t _ ih => stepK M t ih) C

/-- A whole certificate: at the end of the list nothing is proved. -/
def run (M : ℕ) (C : List ℕ) : ℕ → List ℕ → Bool := runTo M (fun _ _ => false) C

/-! ### The rules are sound -/

variable {M : ℕ} {w : ℕ → E} {F : ℕ}

/-- `2²³` times the squared cosine. -/
noncomputable def sq (w : ℕ → E) (i j : ℕ) : ℝ := (one : ℝ) * csq (w i) (w j)

/-- What a bound says. -/
def Bound.Holds (w : ℕ → E) (b : Bound) : Prop :=
  if b.up then sq w b.i b.j ≤ b.c else (b.c : ℝ) ≤ sq w b.i b.j

lemma one_pos : (0 : ℝ) < (one : ℝ) := by norm_num [one]
lemma sq_comm (i j : ℕ) : sq w i j = sq w j i := by unfold sq; rw [csq_comm]
lemma sq_nonneg' (i j : ℕ) : 0 ≤ sq w i j := mul_nonneg one_pos.le (csq_nonneg _ _)
lemma sq_le (i j : ℕ) : sq w i j ≤ one := by
  have := mul_le_mul_of_nonneg_left (csq_le_one (w i) (w j)) one_pos.le; rwa [mul_one] at this

/-- Every bound in `F` holds. -/
def AllHold (w : ℕ → E) (F : ℕ) : Prop :=
  ∀ r i j up, i < 32 → j < 32 → entry F r / 16777216 = key i j up → Bound.Holds w ⟨i, j, up, entry F r % 16777216⟩

lemma key_inj {i j i' j' : ℕ} {up up' : Bool} (h1 : i < 32) (h2 : j < 32) (h3 : i' < 32) (h4 : j' < 32)
    (h : key i j up = key i' j' up') : i = i' ∧ j = j' ∧ up = up' := by
  unfold key at h
  simp only [Nat.add_eq, Nat.mul_eq] at h
  cases up <;> cases up' <;> simp only [Bool.cond_true, Bool.cond_false] at h <;>
    first
    | exact ⟨by omega, by omega, rfl⟩
    | exact absurd h (by omega)

lemma key_lt {i j : ℕ} {up : Bool} (h1 : i < 32) (h2 : j < 32) : key i j up < 2048 := by
  unfold key; simp only [Nat.add_eq, Nat.mul_eq]
  cases up <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

lemma allHold_zero : AllHold w 0 := by
  intro r i j up h1 h2 h
  have e : entry 0 r = 0 := by simp [entry]
  rw [e] at h ⊢
  have : up = false := by
    cases up
    · rfl
    · unfold key at h; simp only [Nat.add_eq, Nat.mul_eq, Bool.cond_true] at h; omega
  subst this
  simpa [Bound.Holds] using sq_nonneg' i j

lemma md (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma entry_push_zero {i j c : ℕ} {up : Bool} (h1 : i < 32) (h2 : j < 32) (h3 : c < 16777216) :
    entry (push F i j up c) 0 = key i j up * 16777216 + c := by
  have := key_lt (up := up) h1 h2
  unfold entry push
  simp only [Nat.mul_zero, Nat.mul_eq, Nat.add_eq, Nat.shiftRight_eq, Nat.shiftRight_zero, md]
  omega

lemma entry_push_succ (r i j c : ℕ) (up : Bool) : entry (push F i j up c) (r + 1) = entry F r := by
  unfold entry push
  simp only [Nat.mul_eq, Nat.add_eq, Nat.shiftRight_eq, md]
  congr 1
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 40 * (r + 1) = 40 + 40 * r by ring, pow_add,
    ← Nat.div_div_eq_div_mul]
  congr 1
  omega

lemma AllHold.push (hF : AllHold w F) {i j c : ℕ} {up : Bool} (h1 : i < 32) (h2 : j < 32) (h3 : c < 16777216)
    (h : Bound.Holds w ⟨i, j, up, c⟩) : AllHold w (push F i j up c) := by
  intro r i' j' up' h1' h2' he
  cases r with
  | zero =>
    rw [entry_push_zero h1 h2 h3] at he ⊢
    have e1 : (key i j up * 16777216 + c) / 16777216 = key i j up := by omega
    have e2 : (key i j up * 16777216 + c) % 16777216 = c := by omega
    rw [e1] at he; rw [e2]
    obtain ⟨rfl, rfl, rfl⟩ := key_inj h1 h2 h1' h2' he
    exact h
  | succ r => rw [entry_push_succ] at he ⊢; exact hF r i' j' up' h1' h2' he

lemma look_sound (hF : AllHold w F) {r i j : ℕ} (hi : i < 32) (hj : j < 32) {up : Bool} {c : ℕ}
    (h : look F r i j up = some c) : Bound.Holds w ⟨i, j, up, c⟩ := by
  unfold look at h
  rw [cond_eq_ite] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  simp only [Bool.or_eq_true, Nat.beq_eq] at hc
  rcases hc with hc | hc
  · exact hF _ i j up hi hj hc
  · have h1 := hF _ j i up hj hi hc
    unfold Bound.Holds at h1 ⊢; simp only at h1 ⊢; rw [sq_comm]; exact h1

lemma hi_sound (hw : Model M w) (hF : AllHold w F) {i j : ℕ} (hi' : i < 32) (hj : j < 32) (r : ℕ) :
    sq w i j ≤ hi M F r i j := by
  unfold hi
  rw [cond_eq_ite]; split_ifs
  · rw [cond_eq_ite]; split_ifs with h
    · unfold sq; rw [csq_orth (hw.orth i hi' j hj h)]; simp
    · exact sq_le i j
  · cases h : look F r i j true with
    | none => exact sq_le i j
    | some c => simpa [Bound.Holds] using look_sound hF hi' hj h

lemma lo_sound (hF : AllHold w F) {i j : ℕ} (hi' : i < 32) (hj : j < 32) (r : ℕ) : (lo F r i j : ℝ) ≤ sq w i j := by
  unfold lo
  rw [cond_eq_ite]; split_ifs
  · simpa using sq_nonneg' i j
  · cases h : look F r i j false with
    | none => simpa using sq_nonneg' i j
    | some c => simpa [Bound.Holds] using look_sound hF hi' hj h

/-- A difference of numbers, cut off at 0, is at least the real one. -/
lemma sub_ge (m n : ℕ) : (m : ℝ) - n ≤ ((m - n : ℕ) : ℝ) := by
  rcases le_total n m with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; have : (m : ℝ) ≤ n := by exact_mod_cast h
    simp; linarith

/-- A number below `one - x`, cut off at 0, for `x` at most `one`. -/
lemma sub_le' {m n : ℕ} {y : ℝ} (h0 : 0 ≤ y) (h : (m : ℝ) - n ≤ y) : ((m - n : ℕ) : ℝ) ≤ y := by
  rcases le_total n m with h' | h'
  · rwa [Nat.cast_sub h']
  · rw [Nat.sub_eq_zero_of_le h']; simpa using h0

lemma cdiv_ge (m : ℕ) {n : ℕ} (hn : 0 < n) : (m : ℝ) ≤ cdiv m n * n := by
  have h := Nat.lt_div_mul_add (a := m + n - 1) hn
  change (m : ℝ) ≤ (((m + n - 1) / n : ℕ) : ℝ) * n; exact_mod_cast (by omega : m ≤ (m + n - 1) / n * n)

lemma div_le' (m n : ℕ) : ((m / n : ℕ) : ℝ) * n ≤ m := by exact_mod_cast Nat.div_mul_le_self m n

/-- The path rule for `sq`. -/
lemma path_sq (hw : Model M w) {a b c d : ℕ} (ha : a < 32) (hb : b < 32) (hc : c < 32) (hd : d < 32)
    (h1 : edge M a b = true) (h2 : edge M b c = true) (h3 : edge M c d = true) :
    (one : ℝ) * sq w a d = (one - sq w a c) * (one - sq w b d) := by
  have := Interval.path (w a) (w b) (w c) (w d) (hw.ne a) (hw.ne b) (hw.ne c) (hw.ne d)
    (hw.orth a ha b hb h1) (hw.orth b hb c hc h2) (hw.orth c hc d hd h3)
  unfold sq; rw [this]; ring

lemma derive_sound (hw : Model M w) (hF : AllHold w F) {op a b c d r s : ℕ} (ha : a < 32)
    (hb : b < 32) (hc : c < 32) (hd : d < 32) {g : Bound} (h : derive M F op a b c d r s = some g) :
    g.Holds w := by
  have L := fun i j (hi : i < 32) (hj : j < 32) r => lo_sound (w := w) hF hi hj r
  have base : edge M a b = true → edge M a c = true → edge M b c = true →
      sq w d a + sq w d b + sq w d c = one := fun h1 h2 h3 => by
    have := row3 (hw.ne d) (hw.ne a) (hw.ne b) (hw.ne c) (hw.orth a ha b hb h1) (hw.orth a ha c hc h2)
      (hw.orth b hb c hc h3)
    unfold sq; rw [← mul_add, ← mul_add, this, mul_one]
  have P := fun h1 h2 h3 => path_sq hw ha hb hc hd h1 h2 h3
  have o0 := one_pos
  unfold derive at h
  split at h <;> (try rw [cond_eq_ite] at h) <;> (try split_ifs at h with he) <;>
    (try simp only [Bool.and_eq_true] at he) <;> (try cases h) <;>
    simp only [Bound.Holds, ite_true, Bool.false_eq_true, ite_false]
  · have := base he.1.1 he.1.2 he.2
    have h1 := L d b hd hb r; have h2 := L d c hd hc s
    have h3 := sub_ge (one - lo F r d b) (lo F s d c)
    have h4 := sub_ge one (lo F r d b)
    linarith
  · have := base he.1.1 he.1.2 he.2
    have h1 := hi_sound hw hF hd hb r; have h2 := hi_sound hw hF hd hc s
    rw [Nat.sub_sub]
    refine sub_le' (sq_nonneg' _ _) ?_
    push_cast; linarith
  · have h1 := L d b hd hb r
    have h2 := sub_ge one (lo F r d b)
    have h3 := edge2 (v := w d) (hw.ne a) (hw.ne b) (hw.orth a ha b hb he)
    have h4 : sq w d a + sq w d b ≤ one := by
      unfold sq; rw [← mul_add]; exact (mul_le_mul_of_nonneg_left h3 o0.le).trans (by rw [mul_one])
    linarith
  · have hp := P he.1.1 he.1.2 he.2
    have h1 := (sub_le_sub_left (L a c ha hc r) (one : ℝ)).trans (sub_ge one (lo F r a c))
    have h2 := (sub_le_sub_left (L b d hb hd s) (one : ℝ)).trans (sub_ge one (lo F s b d))
    have h3 := mul_le_mul h1 h2 (sub_nonneg.2 (sq_le b d)) (Nat.cast_nonneg _)
    have h4 := cdiv_ge ((one - lo F r a c) * (one - lo F s b d)) (n := one) (by norm_num [one])
    rw [Nat.cast_mul] at h4
    rw [← hp] at h3
    have h5 := h3.trans h4
    rw [mul_comm] at h5
    exact le_of_mul_le_mul_right h5 o0
  · have hp := P he.1.1 he.1.2 he.2
    have h1 := sub_le' (sub_nonneg.2 (sq_le (w := w) a c)) (sub_le_sub_left (hi_sound hw hF ha hc r) (one : ℝ))
    have h2 := sub_le' (sub_nonneg.2 (sq_le (w := w) b d)) (sub_le_sub_left (hi_sound hw hF hb hd s) (one : ℝ))
    have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (sub_nonneg.2 (sq_le a c))
    have h4 := div_le' ((one - hi M F r a c) * (one - hi M F s b d)) one
    rw [Nat.cast_mul] at h4
    rw [← hp] at h3
    have h5 := h4.trans h3
    rw [mul_comm (one : ℝ)] at h5
    exact le_of_mul_le_mul_right h5 o0
  · obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := he
    have hp := P e1 e2 e3
    have e4 : 0 < one - hi M F s b d := Nat.le_of_ble_eq_true e4
    refine sub_le' (sq_nonneg' _ _) ?_
    have h1 := cdiv_ge (hi M F r a d * one) e4
    have h2 := sub_le' (sub_nonneg.2 (sq_le (w := w) b d)) (sub_le_sub_left (hi_sound hw hF hb hd s) (one : ℝ))
    have h3 := hi_sound hw hF ha hd r
    have h4 : (0 : ℝ) < ((one - hi M F s b d : ℕ) : ℝ) := by exact_mod_cast e4
    rw [Nat.cast_mul] at h1
    have h5 : (one - sq w a c) * ((one - hi M F s b d : ℕ) : ℝ) ≤
        cdiv (hi M F r a d * one) (one - hi M F s b d) * ((one - hi M F s b d : ℕ) : ℝ) :=
      calc _ ≤ (one - sq w a c) * (one - sq w b d) := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (sq_le a c))
        _ = one * sq w a d := hp.symm
        _ ≤ hi M F r a d * one := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3 o0.le
        _ ≤ _ := h1
    have := le_of_mul_le_mul_right h5 h4
    linarith
  · have hp := P he.1.1 he.1.2 he.2
    have h1 := div_le' (lo F r a d * one) (one - lo F s b d)
    have h2 := (sub_le_sub_left (L b d hb hd s) (one : ℝ)).trans (sub_ge one (lo F s b d))
    have h3 := L a d ha hd r
    have h6 : ((lo F r a d * one / (one - lo F s b d) : ℕ) : ℝ) ≤ one - sq w a c := by
      rcases Nat.eq_zero_or_pos (one - lo F s b d) with h0 | h0
      · rw [h0, Nat.div_zero]; simpa using sq_le a c
      · have h4 : (0 : ℝ) < ((one - lo F s b d : ℕ) : ℝ) := by exact_mod_cast h0
        rw [Nat.cast_mul] at h1
        refine le_of_mul_le_mul_right ?_ h4
        calc _ ≤ (lo F r a d : ℝ) * one := h1
          _ ≤ one * sq w a d := by rw [mul_comm (one : ℝ)]; exact mul_le_mul_of_nonneg_right h3 o0.le
          _ = _ := hp
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (sq_le a c))
    have := sub_ge one (lo F r a d * one / (one - lo F s b d))
    linarith

/-- The labels of a new bound are among the labels of the step. -/
lemma derive_lt {op a b c d r s : ℕ} (ha : a < 32) (hc : c < 32) (hd : d < 32) {g : Bound}
    (h : derive M F op a b c d r s = some g) : g.i < 32 ∧ g.j < 32 := by
  unfold derive at h
  split at h <;> (try rw [cond_eq_ite] at h) <;> (try split_ifs at h) <;> (try cases h) <;>
    exact ⟨by assumption, by assumption⟩

/-- **A certificate that runs through is a proof**: no vectors have these right angles and bounds. -/
theorem runTo_sound (hw : Model M w) {fin : ℕ → List ℕ → Bool}
    (hfin : ∀ F S, fin F S = true → (∃ F' ∈ F :: S, AllHold w F') → False) : ∀ (C : List ℕ) (F : ℕ) (S : List ℕ),
    runTo M fin C F S = true → (∃ F' ∈ F :: S, AllHold w F') → False := by
  intro C
  induction C with
  | nil => exact hfin
  | cons t C ih =>
    intro F S h hF
    change stepK M t (runTo M fin C) F S = true at h
    rw [stepK_eq] at h
    unfold step at h
    dsimp only at h
    have l1 : Nat.mod (Nat.div t 16) 32 < 32 := Nat.mod_lt _ (by norm_num)
    have l2 : Nat.mod (Nat.div t 512) 32 < 32 := Nat.mod_lt _ (by norm_num)
    have l3 : Nat.mod (Nat.div t 16384) 32 < 32 := Nat.mod_lt _ (by norm_num)
    have l4 : Nat.mod (Nat.div t 524288) 32 < 32 := Nat.mod_lt _ (by norm_num)
    generalize Nat.mod (Nat.div t 16) 32 = a at *
    generalize Nat.mod (Nat.div t 512) 32 = b at *
    generalize Nat.mod (Nat.div t 16384) 32 = c at *
    generalize Nat.mod (Nat.div t 524288) 32 = d at *
    generalize Nat.mod (Nat.div t 16777216) 4096 = r at *
    generalize Nat.mod (Nat.div t 68719476736) 4096 = s at *
    generalize Nat.div t 281474976710656 = v at *
    obtain ⟨F', hm, hF'⟩ := hF
    split at h
    · rw [cond_eq_ite] at h
      split_ifs at h with hlt
      have hlt : hi M F r a b < lo F s a b := by simpa only [Nat.blt_eq] using hlt
      rcases List.mem_cons.1 hm with rfl | hm
      · have h1 := (lo_sound hF' l1 l2 s).trans (hi_sound hw hF' l1 l2 r)
        have : lo F' s a b ≤ hi M F' r a b := by exact_mod_cast h1
        omega
      · cases S with
        | nil => cases hm
        | cons F1 S1 => exact ih _ _ h ⟨F', hm, hF'⟩
    · rw [cond_eq_ite] at h
      split_ifs at h with hv
      have hv : (a < 32 ∧ b < 32) ∧ v < 16777216 := by simpa only [Bool.and_eq_true, Nat.blt_eq] using hv
      refine ih _ _ h ?_
      rcases List.mem_cons.1 hm with rfl | hm
      · rcases le_total (sq w a b) (v : ℝ) with h1 | h1
        · exact ⟨_, List.mem_cons_self, hF'.push l1 l2 hv.2 (by simpa [Bound.Holds] using h1)⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
            hF'.push l1 l2 hv.2 (by simpa [Bound.Holds] using h1)⟩
      · exact ⟨F', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm), hF'⟩
    · rw [cond_eq_ite] at h
      split_ifs at h with hv
      have hv : (a < 32 ∧ b < 32) ∧ v < 16777216 := by simpa only [Bool.and_eq_true, Nat.blt_eq] using hv
      refine ih _ _ h ?_
      rcases List.mem_cons.1 hm with rfl | hm
      · rcases le_total (sq w a b) (v : ℝ) with h1 | h1
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
            hF'.push l1 l2 hv.2 (by simpa [Bound.Holds] using h1)⟩
        · exact ⟨_, List.mem_cons_self, hF'.push l1 l2 hv.2 (by simpa [Bound.Holds] using h1)⟩
      · exact ⟨F', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm), hF'⟩
    · split at h
      · rename_i g hg
        rw [cond_eq_ite] at h
        split_ifs at h with hv
        rw [Bool.and_eq_true, Nat.blt_eq] at hv
        refine ih _ _ h ?_
        rcases List.mem_cons.1 hm with rfl | hm
        · obtain ⟨g1, g2⟩ := derive_lt l1 l3 l4 hg
          refine ⟨_, List.mem_cons_self, hF'.push g1 g2 hv.1 ?_⟩
          have h1 := derive_sound hw hF' l1 l2 l3 l4 hg
          have h2 := hv.2
          unfold Bound.Holds at h1 ⊢; dsimp only
          rw [cond_eq_ite] at h2
          split_ifs at h1 h2 ⊢
          · exact h1.trans (by exact_mod_cast Nat.le_of_ble_eq_true h2)
          · exact le_trans (by exact_mod_cast Nat.le_of_ble_eq_true h2) h1
        · exact ⟨F', List.mem_cons_of_mem _ hm, hF'⟩
      · cases h

/-- The case for a whole certificate. -/
theorem run_sound (hw : Model M w) (C : List ℕ) (F : ℕ) (S : List ℕ) (h : run M C F S = true)
    (hF : ∃ F' ∈ F :: S, AllHold w F') : False :=
  runTo_sound hw (fun _ _ h => by cases h) C F S h hF

/-! ### Long certificates in parts -/

/-- No vectors have these right angles and the bounds of one of the open cases. -/
def Dead (M F : ℕ) (S : List ℕ) : Prop := ∀ w, Model M w → (∃ F' ∈ F :: S, AllHold w F') → False

/-- Equal lists of numbers. -/
def same : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && same l m
  | _, _ => false

lemma same_eq : ∀ {l m : List ℕ}, same l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [same, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, same_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The last part. -/
theorem dead_run {F : ℕ} {S : List ℕ} {C : List ℕ} (h : run M C F S = true) : Dead M F S :=
  fun _ hw => run_sound hw C F S h

/-- A part that ends in the state `F'`, `S'`. -/
theorem dead_part {F : ℕ} {S : List ℕ} {C : List ℕ} {F' : ℕ} {S' : List ℕ} (h' : Dead M F' S')
    (h : runTo M (fun G T => Nat.beq G F' && same T S') C F S = true) : Dead M F S :=
  fun w hw => runTo_sound hw (fun G T hG hE => by
    simp only [Bool.and_eq_true, Nat.beq_eq] at hG
    obtain ⟨rfl, h2⟩ := hG
    obtain rfl := same_eq h2
    exact h' w hw hE) C F S h

/-- From the start. -/
theorem Dead.no_model (h : Dead M 0 []) (hw : Model M w) : False := h w hw ⟨0, List.mem_cons_self, allHold_zero⟩

end EighteenActive
