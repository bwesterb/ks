import TwoZeros.Statement
import OneCut.Small

/-! # The example: twenty rays that forbid 00

The right angles are computed exactly in `Zr` (`a + b √2`), once, as a table.  All 20 colourings are listed; that the
list is complete is proved by trying the rays one after the other (`enum`, `enum_complete`). -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace TwoZeros

/-! ### Exact arithmetic -/

theorem Zr.val_eq_zero {x : Zr} : x.val = 0 ↔ x = ⟨0, 0⟩ := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := FifteenActive.int_sqrt2 h
    obtain ⟨a, b⟩ := x
    simp only at h1 h2
    rw [h1, h2]
  · rintro rfl; simp [Zr.val]

/-- The sum in `Zr`. -/
def Zr.add (x y : Zr) : Zr := ⟨x.a + y.a, x.b + y.b⟩
/-- The product in `Zr`. -/
def Zr.mul (x y : Zr) : Zr := ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩

theorem Zr.val_add (x y : Zr) : (x.add y).val = x.val + y.val := by
  simp only [Zr.val, Zr.add]; push_cast; ring
theorem Zr.val_mul (x y : Zr) : (x.mul y).val = x.val * y.val := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [Zr.val, Zr.mul]; push_cast
  linear_combination (-(x.b * y.b) : ℝ) * h

/-- The inner product of two rows of coordinates. -/
def dotR (u v : Fin 3 → Zr) : Zr := (((u 0).mul (v 0)).add ((u 1).mul (v 1))).add ((u 2).mul (v 2))

theorem vec20_apply (i : ℕ) (k : Fin 3) : vec20 i k = (coords i k).val := by fin_cases k <;> simp [vec20]

theorem inner_vec20 (i j : ℕ) : ⟪vec20 i, vec20 j⟫_ℝ = (dotR (coords i) (coords j)).val := by
  rw [inner_coord]; simp only [dotR, vec20_apply, Zr.val_add, Zr.val_mul]

/-! ### The table -/

/-- The table of right angles: row `i`, bit `j`; the label 20 is the common perpendicular of 17 and 18. -/
def rows21 : List ℕ :=
  [131286, 204801, 262937, 299012, 524325, 527376, 5249, 49217, 10756, 82180, 6240, 9504, 1096, 2306, 623232, 16520,
    16898, 1048579, 1048588, 1065008, 917504]

/-- Entry `i`, `j` of the table. -/
def at21 (i j : ℕ) : Bool := (rows21.getD i 0).testBit j

theorem table : ∀ i ∈ Finset.range 21, ∀ j ∈ Finset.range 21,
    decide (dotR (coords i) (coords j) = ⟨0, 0⟩) = at21 i j := by decide +kernel

theorem orth_iff {i j : ℕ} (hi : i < 21) (hj : j < 21) : ⟪vec20 i, vec20 j⟫_ℝ = 0 ↔ at21 i j = true := by
  rw [inner_vec20, Zr.val_eq_zero, ← table i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj), decide_eq_true_iff]

theorem table_distinct : (∀ i ∈ Finset.range 21, at21 i i = false) ∧ ∀ i ∈ Finset.range 21, ∀ j ∈ Finset.range 21,
    i ≠ j → ∃ k ∈ Finset.range 21, at21 k i = false ∧ at21 k j = true := by decide +kernel

/-- The 21 vectors are nonzero and on different lines. -/
theorem vec_rays : IsRays (fun i : Fin 21 => vec20 i) := by
  constructor
  · intro i h
    have := (orth_iff i.2 i.2).1 (by rw [h, inner_zero_left])
    rw [table_distinct.1 i (by simp)] at this
    exact absurd this (by decide)
  · intro i j hij r e
    obtain ⟨k, hk, h1, h2⟩ := table_distinct.2 j (by simp) i (by simp) (fun h => hij (Fin.ext h.symm))
    have hk := Finset.mem_range.1 hk
    have h3 := (orth_iff hk i.2).2 h2
    have : ⟪vec20 k, vec20 j⟫_ℝ = 0 := by
      have e : vec20 j = r • vec20 i := e
      rw [e, real_inner_smul_right, h3, mul_zero]
    rw [orth_iff hk j.2, h1] at this
    exact absurd this (by decide)

/-- **The twenty vectors are twenty different rays.** -/
theorem twenty_rays : IsRays twenty :=
  ⟨fun i => vec_rays.ne_zero ⟨i, by omega⟩, fun i j hij r => vec_rays.not_parallel ⟨i, by omega⟩ ⟨j, by omega⟩
    (fun e => hij (Fin.ext (congrArg (fun k : Fin 21 => (k : ℕ)) e))) r⟩

/-- The right angles of the example. -/
theorem twenty_orth (i j : Fin 20) : Orth twenty i j ↔ at21 i j = true := orth_iff (by omega) (by omega)

/-! ### Colourings from the table -/

/-- The set of the labels whose bit is set in `O`. -/
def ofMask {n : ℕ} (O : ℕ) : Set (Fin n) := {i | O.testBit i = true}

/-- The list of all three labels below `n` pairwise at right angles, in increasing order. -/
def triplesTo (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range i).flatMap fun j => (List.range j).filterMap fun k =>
    bif at21 i j && at21 i k && at21 j k then some (i, j, k) else none

theorem mem_triplesTo {n i j k : ℕ} (hi : i < n) (hj : j < i) (hk : k < j) (h1 : at21 i j = true)
    (h2 : at21 i k = true) (h3 : at21 j k = true) : (i, j, k) ∈ triplesTo n := by
  simp only [triplesTo, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  exact ⟨i, hi, j, hj, k, hk, by simp [h1, h2, h3]⟩

/-- `O` has no right angle among the labels below `n`, except between labels where `free` is true, and a member in
every triple without the label `skip`. -/
def okMask (n O skip : ℕ) (free : ℕ → ℕ → Bool) : Bool :=
  decide (∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, O.testBit i = true → O.testBit j = true →
    at21 i j = true → free i j = true) &&
  (triplesTo n).all fun t => O.testBit t.1 || O.testBit t.2.1 || O.testBit t.2.2 || t.1 == skip || t.2.1 == skip ||
    t.2.2 == skip

/-- The vectors with the labels below `n`. -/
noncomputable def upto (n : ℕ) (i : Fin n) : E := vec20 i

theorem hits_of_ok {n O skip : ℕ} {free : ℕ → ℕ → Bool} (h : okMask n O skip free = true) {i j k : ℕ} (hi : i < n)
    (hj : j < n) (hk : k < n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h1 : at21 i j = true) (h2 : at21 i k = true)
    (h3 : at21 j k = true) (s : ∀ a b, at21 a b = true → at21 b a = true) (ni : i ≠ skip) (nj : j ≠ skip)
    (nk : k ≠ skip) : O.testBit i = true ∨ O.testBit j = true ∨ O.testBit k = true := by
  have key := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2
  have h1' := s _ _ h1
  have h2' := s _ _ h2
  have h3' := s _ _ h3
  have fin : ∀ a b c, (a, b, c) ∈ triplesTo n → a ≠ skip → b ≠ skip → c ≠ skip →
      O.testBit a = true ∨ O.testBit b = true ∨ O.testBit c = true := fun a b c hm na nb nc => by
    have := key _ hm
    simp only [Bool.or_eq_true, beq_iff_eq, na, nb, nc, or_false] at this
    rcases this with (h | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  rcases lt_or_gt_of_ne ij with a | a <;> rcases lt_or_gt_of_ne ik with b | b <;> rcases lt_or_gt_of_ne jk with c | c
  · have := fin k j i (mem_triplesTo hk c a h3' h2' h1') nk nj ni; tauto
  · have := fin j k i (mem_triplesTo hj c b h3 h1' h2') nj nk ni; tauto
  · omega
  · have := fin j i k (mem_triplesTo hj a b h1' h3 h2) nj ni nk; tauto
  · have := fin k i j (mem_triplesTo hk b a h2' h3' h1) nk ni nj; tauto
  · omega
  · have := fin i k j (mem_triplesTo hi b c h2 h1 h3') ni nk nj; tauto
  · have := fin i j k (mem_triplesTo hi a c h1 h2 h3) ni nj nk; tauto

theorem at21_symm (a b : ℕ) (h : at21 a b = true) : at21 b a = true := by
  have lt : ∀ a b, at21 a b = true → a < 21 := fun a b h => by
    by_contra hn
    rw [at21, List.getD_eq_default _ _ (by simp only [rows21, List.length_cons, List.length_nil]; omega)] at h
    simp at h
  have small : ∀ a ∈ Finset.range 21, rows21.getD a 0 < 2 ^ 21 := by decide +kernel
  have la := lt a b h
  have lb : b < 21 := by
    by_contra hn
    rw [at21, Nat.testBit_lt_two_pow ((small a (Finset.mem_range.2 la)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact absurd h (by decide)
  rw [← orth_iff la lb] at h
  rw [← orth_iff lb la, real_inner_comm]; exact h

/-- **A mask that passes the test is a colouring.** -/
theorem isColouring_of_ok {n O : ℕ} (hn : n ≤ 21) (h : okMask n O 99 (fun _ _ => false) = true) :
    IsColouring (upto n) Set.univ (ofMask O) := by
  have oi : ∀ i j : Fin n, Orth (upto n) i j ↔ at21 i j = true := fun i j => orth_iff (by omega) (by omega)
  refine ⟨fun _ _ => trivial, fun v hv w hw _ o => ?_, fun T hT _ => ?_⟩
  · have := of_decide_eq_true (Bool.and_eq_true_iff.1 h).1 v (by simp) w (by simp) hv hw ((oi v w).1 o)
    exact Bool.false_ne_true this
  · have ne : ∀ i j, i ≠ j → (T i : ℕ) ≠ T j := fun i j hij e => by
      have := (oi _ _).1 (hT i j hij)
      rw [e, table_distinct.1 _ (Finset.mem_range.2 (by omega))] at this
      exact absurd this (by decide)
    have := hits_of_ok h (T 0).2 (T 1).2 (T 2).2 (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
      ((oi _ _).1 (hT 0 1 (by decide))) ((oi _ _).1 (hT 0 2 (by decide))) ((oi _ _).1 (hT 1 2 (by decide)))
      at21_symm (by omega) (by omega) (by omega)
    rcases this with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-! ### All colourings -/

/-- All sets of labels below `n` without a right angle that meet all triples below `n`. -/
def enum : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => ((enum n).flatMap fun O => bif Nat.land (rows21.getD n 0) O == 0 then [O, O + 2 ^ n] else [O]).filter
      fun O => (List.range n).all fun j => (List.range j).all fun k =>
        !(at21 n j && at21 n k && at21 j k) || (O.testBit n || O.testBit j || O.testBit k)

theorem enum_complete {n : ℕ} (hn : n ≤ 21) {c : Set (Fin n)} (hc : IsColouring (upto n) Set.univ c) :
    ∀ m ≤ n, ∃ O ∈ enum m, O < 2 ^ m ∧ ∀ i : Fin n, O.testBit i = true ↔ (i : ℕ) < m ∧ i ∈ c := by
  classical
  have oi : ∀ i j : Fin n, Orth (upto n) i j ↔ at21 i j = true := fun i j => orth_iff (by omega) (by omega)
  intro m
  induction m with
  | zero => intro _; exact ⟨0, by simp [enum], by simp, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨O, hO, lO, h⟩ := ih (by omega)
    let q : Fin n := ⟨m, by omega⟩
    have hq : O.testBit m = false := Nat.testBit_lt_two_pow lO
    -- the mask with or without the label `m`
    obtain ⟨O', hO', lO', h'⟩ : ∃ O' ∈ (bif Nat.land (rows21.getD m 0) O == 0 then [O, O + 2 ^ m] else [O]),
        O' < 2 ^ (m + 1) ∧ ∀ i : Fin n, O'.testBit i = true ↔ (i : ℕ) < m + 1 ∧ i ∈ c := by
      by_cases hqc : q ∈ c
      · have h0 : Nat.land (rows21.getD m 0) O = 0 := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.zero_testBit]
          change ((rows21.getD m 0) &&& O).testBit i = false
          rw [Nat.testBit_and, Bool.and_eq_false_iff]
          by_contra hh
          simp only [not_or, Bool.not_eq_false] at hh
          have li : i < m := by
            by_contra hi
            rw [Nat.testBit_lt_two_pow (lO.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hh
            exact absurd hh.2 (by decide)
          have hi := (h ⟨i, by omega⟩).1 hh.2
          refine hc.not_orth q hqc _ hi.2 (fun e => ?_) ((oi _ _).2 hh.1)
          have := congrArg Fin.val e
          simp only [q] at this
          omega
        refine ⟨O + 2 ^ m, by rw [h0]; simp, by rw [pow_succ]; omega, fun i => ?_⟩
        have ha : O + 2 ^ m = 2 ^ m ||| O := by
          rw [add_comm]; simpa using Nat.two_pow_add_eq_or_of_lt lO 1
        rw [ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff, h i]
        constructor
        · rintro (e | ⟨e1, e2⟩)
          · have : i = q := Fin.ext e.symm
            exact ⟨by omega, this ▸ hqc⟩
          · exact ⟨by omega, e2⟩
        · rintro ⟨e1, e2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 e1 with e | e
          · exact Or.inr ⟨e, e2⟩
          · exact Or.inl e.symm
      · refine ⟨O, ?_, lO.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)), fun i => ?_⟩
        · cases (Nat.land (rows21.getD m 0) O == 0) <;> simp
        · rw [h i]
          constructor
          · rintro ⟨e1, e2⟩; exact ⟨by omega, e2⟩
          · rintro ⟨e1, e2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 e1 with e | e
            · exact ⟨e, e2⟩
            · exact absurd ((Fin.ext e : i = q) ▸ e2) hqc
    refine ⟨O', ?_, lO', h'⟩
    rw [enum, List.mem_filter]
    refine ⟨List.mem_flatMap.2 ⟨O, hO, hO'⟩, ?_⟩
    rw [List.all_eq_true]
    intro j hj
    rw [List.all_eq_true]
    intro k hk
    rw [List.mem_range] at hj hk
    by_cases ht : (at21 m j && at21 m k && at21 j k) = true
    · simp only [Bool.and_eq_true] at ht
      obtain ⟨⟨t1, t2⟩, t3⟩ := ht
      have o1 := (oi q ⟨j, by omega⟩).2 t1
      have o2 := (oi q ⟨k, by omega⟩).2 t2
      have o3 := (oi ⟨j, by omega⟩ ⟨k, by omega⟩).2 t3
      obtain ⟨i, hi⟩ := hc.meets ![q, ⟨j, by omega⟩, ⟨k, by omega⟩] (by
        intro a b hab
        fin_cases a <;> fin_cases b <;> first
          | exact absurd rfl hab
          | exact o1
          | exact o2
          | exact o3
          | exact sym0 o1
          | exact sym0 o2
          | exact sym0 o3) fun _ => trivial
      have : O'.testBit m = true ∨ O'.testBit j = true ∨ O'.testBit k = true := by
        fin_cases i
        exacts [Or.inl ((h' q).2 ⟨by simp [q], hi⟩), Or.inr (Or.inl ((h' ⟨j, by omega⟩).2 ⟨by simp; omega, hi⟩)),
          Or.inr (Or.inr ((h' ⟨k, by omega⟩).2 ⟨by simp; omega, hi⟩))]
      rcases this with e | e | e <;> simp [e]
    · rw [Bool.not_eq_true] at ht
      rw [ht]; rfl

/-- The list `enum n` contains every colouring of the first `n` vectors. -/
theorem mem_enum {n : ℕ} (hn : n ≤ 21) {c : Set (Fin n)} (hc : IsColouring (upto n) Set.univ c) :
    ∃ O ∈ enum n, c = ofMask O := by
  obtain ⟨O, hO, -, h⟩ := enum_complete hn hc n le_rfl
  exact ⟨O, hO, by ext i; rw [ofMask, Set.mem_ofPred_eq, h i]; simp⟩

end TwoZeros
