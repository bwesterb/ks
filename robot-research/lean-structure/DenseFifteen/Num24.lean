import DenseFifteen.Statement

/-!
# Impossible rows, from approximate inner products, for up to 24 rays

The file `FourLoose/Numeric.lean` with 24 in place of 20 entries in each row of the table (`en` for `ent`).

`G i j` are whole numbers with `|⟪Z i, Z j⟫ - G i j / 2 ^ 40| ≤ 2 ^ (-39)`, stored in one natural number.  `refN` rejects a row if one of the equations of
`Contacts.lean` fails by more than the possible error.
-/

open scoped InnerProductSpace
open TriangleRules

namespace DenseFifteen

open FourLoose (Nr con gram lim2 lim3 big anyPair anyPair_spec three_one two_two two_one_one one_one_one)

/-- The entry `(i, j)` of the packed table: 48 bits each, moved by `2 ^ 47`. -/
def en (P i j : ℕ) : ℤ := Int.subNatNat (Nat.mod (Nat.shiftRight P (Nat.mul 48 (Nat.add (Nat.mul 24 i) j))) 281474976710656) 140737488355328

/-! ### The four tests -/

/-- Three contacts in one slot. -/
def triV (P i a b : ℕ) : ℤ :=
  let ia := en P i a; let ib := en P i b; let ab := en P a b; let ii := en P i i; let aa := en P a a; let bb := en P b b
  ii * aa * bb + 2 * (ia * ab * ib) - ii * ab * ab - aa * ib * ib - bb * ia * ia

/-- Two and two. -/
def twoV (P i a c d : ℕ) : ℤ := en P i c * en P a d - en P i d * en P a c

/-- Two, one and one. -/
def midV (P i a c d : ℕ) : ℤ :=
  let ia := en P i a; let ic := en P i c; let id := en P i d; let ac := en P a c; let ad := en P a d
  en P i i * ac * ad - ia * ic * ad - ia * id * ac + en P a a * ic * id

/-- One, one and one. -/
def oneV (P i a b : ℕ) : ℤ := triV P i a b - 4 * (en P i a * en P a b * en P i b)

section
variable {P : ℕ} {Z : ℕ → E} {n : ℕ} (hP : ∀ i < n, ∀ j < n, Nr ⟪Z i, Z j⟫_ℝ (en P i j)) {y : Fin 3 → E} (y0 : ∀ j, y j ≠ 0)
  (yo : ∀ j k, j ≠ k → ⟪y j, y k⟫_ℝ = 0)
include hP

lemma tri_near {i a b : ℕ} (hi : i < n) (ha : a < n) (hb : b < n) :
    |gram ⟪Z i, Z i⟫_ℝ ⟪Z a, Z a⟫_ℝ ⟪Z b, Z b⟫_ℝ ⟪Z i, Z a⟫_ℝ ⟪Z a, Z b⟫_ℝ ⟪Z i, Z b⟫_ℝ - (triV P i a b : ℝ) / 2 ^ 120| ≤ 78 / 2 ^ 39 := by
  have t1 := (hP i hi i hi).mul3 (hP a ha a ha) (hP b hb b hb)
  have t2 := (hP i hi a ha).mul3 (hP a ha b hb) (hP i hi b hb)
  have t3 := (hP i hi i hi).mul3 (hP a ha b hb) (hP a ha b hb)
  have t4 := (hP a ha a ha).mul3 (hP i hi b hb) (hP i hi b hb)
  have t5 := (hP b hb b hb).mul3 (hP i hi a ha) (hP i hi a ha)
  rw [abs_le] at *
  unfold gram triV
  push_cast at *
  constructor <;> nlinarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]

include y0 yo

lemma tri_test {i a b : ℕ} (hi : i < n) (ha : a < n) (hb : b < n) (h : lim3 < (triV P i a b).natAbs) {j : Fin 3} (c1 : con Z y j i) (c2 : con Z y j a)
    (c3 : con Z y j b) : False := by
  have k := tri_near hP hi ha hb
  rw [three_one y0 yo c1 c2 c3, zero_sub, abs_neg, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 120 by positivity)] at k
  have : (lim3 : ℝ) < |(triV P i a b : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at k
  norm_num [lim3] at k this; linarith

lemma two_test {i a c d : ℕ} (hi : i < n) (ha : a < n) (hc : c < n) (hd : d < n) (h : lim2 < (twoV P i a c d).natAbs) {j k : Fin 3} (jk : j ≠ k)
    (c1 : con Z y j i) (c2 : con Z y j a) (c3 : con Z y k c) (c4 : con Z y k d) : False := by
  have t1 := (hP i hi c hc).mul (hP a ha d hd)
  have t2 := (hP i hi d hd).mul (hP a ha c hc)
  have e := two_two y0 yo jk c1 c2 c3 c4
  have k : |((twoV P i a c d : ℤ) : ℝ)| / 2 ^ 80 ≤ 9 / 2 ^ 39 := by
    rw [← abs_of_pos (show (0 : ℝ) < 2 ^ 80 by positivity), ← abs_div]
    rw [abs_le] at *
    unfold twoV
    push_cast at *
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]
  have : (lim2 : ℝ) < |((twoV P i a c d : ℤ) : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at k
  norm_num [lim2] at k this; linarith

lemma mid_test {i a c d : ℕ} (hi : i < n) (ha : a < n) (hc : c < n) (hd : d < n) (h : lim3 < (midV P i a c d).natAbs) {j k l : Fin 3} (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) (c1 : con Z y j i) (c2 : con Z y j a) (c3 : con Z y k c) (c4 : con Z y l d) : False := by
  have t1 := (hP i hi i hi).mul3 (hP a ha c hc) (hP a ha d hd)
  have t2 := (hP i hi a ha).mul3 (hP i hi c hc) (hP a ha d hd)
  have t3 := (hP i hi a ha).mul3 (hP i hi d hd) (hP a ha c hc)
  have t4 := (hP a ha a ha).mul3 (hP i hi c hc) (hP i hi d hd)
  have e := two_one_one y0 yo jk jl kl c1 c2 c3 c4
  have k : |((midV P i a c d : ℤ) : ℝ)| / 2 ^ 120 ≤ 52 / 2 ^ 39 := by
    rw [← abs_of_pos (show (0 : ℝ) < 2 ^ 120 by positivity), ← abs_div]
    rw [abs_le] at *
    unfold midV
    push_cast at *
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
  have : (lim3 : ℝ) < |((midV P i a c d : ℤ) : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at k
  norm_num [lim3] at k this; linarith

lemma one_test {i a b : ℕ} (hi : i < n) (ha : a < n) (hb : b < n) (h : oneV P i a b < -(2 * lim3 : ℕ)) {j k l : Fin 3} (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) (c1 : con Z y j i) (c2 : con Z y k a) (c3 : con Z y l b) : False := by
  have g := tri_near hP hi ha hb
  have t := (hP i hi a ha).mul3 (hP a ha b hb) (hP i hi b hb)
  have e := one_one_one y0 yo jk jl kl c1 c2 c3
  rw [abs_le] at g t
  have k : -(130 / 2 ^ 39 : ℝ) ≤ ((oneV P i a b : ℤ) : ℝ) / 2 ^ 120 := by
    unfold oneV; push_cast at *; linarith [g.1, g.2, t.1, t.2]
  have h' : ((oneV P i a b : ℤ) : ℝ) < -(2 * lim3) := by exact_mod_cast h
  rw [← neg_div, div_le_div_iff₀ (by positivity) (by positivity)] at k
  norm_num [lim3] at k h'; linarith
end

/-! ### The test for the search -/

/-- The new contact `i` in the slot with the contacts `A`; `B`, `C` the other two slots. -/
def refN (P i : ℕ) (A B C : List ℕ) : Bool :=
  A.any (fun a => anyPair (fun c d => big lim2 (twoV P i a c d)) B || anyPair (fun c d => big lim2 (twoV P i a c d)) C ||
    B.any fun c => C.any fun d => big lim3 (midV P i a c d)) ||
  (anyPair (fun a b => C.any fun d => big lim3 (midV P a b i d)) B || anyPair (fun a b => B.any fun d => big lim3 (midV P a b i d)) C) ||
  anyPair (fun a b => big lim3 (triV P i a b)) A ||
  B.any fun a => C.any fun b => decide (oneV P i a b < -(2 * lim3 : ℕ))

/-- **`refN` only rejects impossible rows.** -/
theorem refN_sound {P : ℕ} {Z : ℕ → E} {n : ℕ} (hP : ∀ i < n, ∀ j < n, Nr ⟪Z i, Z j⟫_ℝ (en P i j)) {y : Fin 3 → E} (y0 : ∀ j, y j ≠ 0)
    (yo : ∀ j k, j ≠ k → ⟪y j, y k⟫_ℝ = 0) (p q r : Fin 3) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (i : ℕ) (A B C : List ℕ) (h : refN P i A B C = true)
    (hi : i < n ∧ con Z y p i) (hA : ∀ a ∈ A, a < n ∧ con Z y p a) (hB : ∀ a ∈ B, a < n ∧ con Z y q a) (hC : ∀ a ∈ C, a < n ∧ con Z y r a) : False := by
  have bg : ∀ {l a}, big l a = true → l < a.natAbs := fun h => by simpa [big, Nat.blt] using h
  simp only [refN, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨a, ha, (h | h) | ⟨c, hc, d, hd, h⟩⟩ | (h | h)) | h) | ⟨a, ha, b, hb, h⟩
  · obtain ⟨c, hc, d, hd, h⟩ := anyPair_spec h
    exact two_test hP y0 yo hi.1 (hA a ha).1 (hB c hc).1 (hB d hd).1 (bg h) pq hi.2 (hA a ha).2 (hB c hc).2 (hB d hd).2
  · obtain ⟨c, hc, d, hd, h⟩ := anyPair_spec h
    exact two_test hP y0 yo hi.1 (hA a ha).1 (hC c hc).1 (hC d hd).1 (bg h) pr hi.2 (hA a ha).2 (hC c hc).2 (hC d hd).2
  · exact mid_test hP y0 yo hi.1 (hA a ha).1 (hB c hc).1 (hC d hd).1 (bg h) pq pr qr hi.2 (hA a ha).2 (hB c hc).2 (hC d hd).2
  · obtain ⟨a, ha, b, hb, h⟩ := anyPair_spec h
    obtain ⟨d, hd, h⟩ := List.any_eq_true.1 h
    exact mid_test hP y0 yo (hB a ha).1 (hB b hb).1 hi.1 (hC d hd).1 (bg h) pq.symm qr pr (hB a ha).2 (hB b hb).2 hi.2 (hC d hd).2
  · obtain ⟨a, ha, b, hb, h⟩ := anyPair_spec h
    obtain ⟨d, hd, h⟩ := List.any_eq_true.1 h
    exact mid_test hP y0 yo (hC a ha).1 (hC b hb).1 hi.1 (hB d hd).1 (bg h) pr.symm qr.symm pq (hC a ha).2 (hC b hb).2 hi.2 (hB d hd).2
  · obtain ⟨a, ha, b, hb, h⟩ := anyPair_spec h
    exact tri_test hP y0 yo hi.1 (hA a ha).1 (hA b hb).1 (bg h) hi.2 (hA a ha).2 (hA b hb).2
  · exact one_test hP y0 yo hi.1 (hB a ha).1 (hC b hb).1 h pq pr qr hi.2 (hB a ha).2 (hC b hb).2

end DenseFifteen
