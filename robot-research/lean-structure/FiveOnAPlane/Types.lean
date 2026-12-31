import FiveOnAPlane.Statement

/-! # Types of marked rays from a table of right angles -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive ThreeOnAPlane

namespace FiveOnAPlane

variable {n : ℕ} {X : ℕ → E} {rows : List ℕ}

/-- The labels in the number `O`. -/
def ofBits (n O : ℕ) : Set (Fin n) := {i | O.testBit i = true}

theorem ofBits_inj {O O' : ℕ} (h : O < 2 ^ n) (h' : O' < 2 ^ n) (e : ofBits n O = ofBits n O') : O = O' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact Bool.eq_iff_iff.2 (Set.ext_iff.1 e ⟨i, hi⟩)
  · have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (h.trans_le h2), Nat.testBit_lt_two_pow (h'.trans_le h2)]

/-- What the kernel checks about a list of colourings. -/
structure ListOk (rows : List ℕ) (n : ℕ) : Prop where
  ok : ∀ O ∈ enum rows n, okMask rows n O = true
  nodup : (enum rows n).Nodup
  lt : ∀ O ∈ enum rows n, O < 2 ^ n

theorem ofBits_and (O M : ℕ) : ofBits n O ∩ ofBits n M = ofBits n (Nat.land O M) := by
  ext i
  change O.testBit i = true ∧ M.testBit i = true ↔ (O &&& M).testBit i = true
  rw [Nat.testBit_and, Bool.and_eq_true]

/-- **The type from the list of colourings.** -/
theorem strings_eq (hr : IsRays fun i : Fin n => X i) (hX : IsTable rows n X) (h : ListOk rows n) (M : ℕ) :
    strings (fun i : Fin n => X i) (ofBits n M) =
      ofBits n '' ((((enum rows n).map fun O => Nat.land O M).toFinset : Finset ℕ) : Set ℕ) := by
  ext T
  simp only [strings, Set.mem_ofPred_eq, colouring_enum hr hX h.ok, Set.mem_image, List.coe_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨O, hO, rfl⟩, rfl⟩
    exact ⟨_, ⟨O, hO, rfl⟩, (ofBits_and O M).symm⟩
  · rintro ⟨_, ⟨O, hO, rfl⟩, rfl⟩
    exact ⟨_, ⟨O, hO, rfl⟩, ofBits_and O M⟩

theorem and_lt {O : ℕ} (M : ℕ) (h : O < 2 ^ n) : Nat.land O M < 2 ^ n := (Nat.and_le_left (n := O) (m := M)).trans_lt h

/-- **The number of strings with a property that can be read off the number.** -/
theorem strings_ncard (hr : IsRays fun i : Fin n => X i) (hX : IsTable rows n X) (h : ListOk rows n) (M : ℕ)
    (P : Set (Fin n) → Prop) (p : ℕ → Bool) (hP : ∀ O, P (ofBits n O) ↔ p O = true) :
    {T ∈ strings (fun i : Fin n => X i) (ofBits n M) | P T}.ncard =
      ((((enum rows n).map fun O => Nat.land O M).dedup).filter p).length := by
  have e : {T ∈ strings (fun i : Fin n => X i) (ofBits n M) | P T} =
      ofBits n '' (((((enum rows n).map fun O => Nat.land O M).dedup.filter p).toFinset : Finset ℕ) : Set ℕ) := by
    ext T
    rw [Set.mem_sep_iff, strings_eq hr hX h]
    simp only [Set.mem_image, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, List.mem_dedup]
    constructor
    · rintro ⟨⟨O, h, rfl⟩, h'⟩; exact ⟨O, ⟨h, (hP O).1 h'⟩, rfl⟩
    · rintro ⟨O, ⟨h, h'⟩, rfl⟩; exact ⟨⟨O, h, rfl⟩, (hP O).2 h'⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)]
  intro O hO O' hO' e
  simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, List.mem_dedup, List.mem_map] at hO hO'
  obtain ⟨⟨Q, hQ, rfl⟩, -⟩ := hO
  obtain ⟨⟨Q', hQ', rfl⟩, -⟩ := hO'
  exact ofBits_inj (and_lt M (h.lt Q hQ)) (and_lt M (h.lt Q' hQ')) e

/-- **The number of all colourings.** -/
theorem colourings_ncard (hr : IsRays fun i : Fin n => X i) (hX : IsTable rows n X) (h : ListOk rows n) :
    {c | IsColouring (fun i : Fin n => X i) Set.univ c}.ncard = (enum rows n).length := by
  have := ncard_enum hr hX h.ok h.nodup h.lt (fun _ => True) (fun _ => true) (by simp)
  simpa using this

/-- All four pairs of values from the list. -/
theorem pairs_of (hr : IsRays fun i : Fin n => X i) (hX : IsTable rows n X) (h : ListOk rows n) {M : ℕ}
    (hM : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, M.testBit i = true → M.testBit j = true → i ≠ j → ∀ a b : Bool,
      ∃ O ∈ enum rows n, O.testBit i = a ∧ O.testBit j = b) : PairsFull (fun i : Fin n => X i) (ofBits n M) := by
  intro i hi j hj hij a b
  obtain ⟨O, hO, h1, h2⟩ := hM i (Finset.mem_range.2 i.2) j (Finset.mem_range.2 j.2) hi hj
    (fun e => hij (Fin.ext e)) a b
  refine ⟨ofBits n O, (colouring_enum hr hX h.ok _).2 ⟨O, hO, rfl⟩, ?_, ?_⟩
  · rw [← h1]; rfl
  · rw [← h2]; rfl

/-- **Irredundance from the list**: no colouring has all marks 0, each mark is the only one in some colouring. -/
theorem irredundant_of (hr : IsRays fun i : Fin n => X i) (hX : IsTable rows n X) (h : ListOk rows n) {M : ℕ}
    (h0 : ∀ O ∈ enum rows n, Nat.land O M ≠ 0)
    (h1 : ∀ i ∈ Finset.range n, M.testBit i = true → ∃ O ∈ enum rows n, Nat.land O M = 2 ^ i) :
    Irredundant (fun i : Fin n => X i) (ofBits n M) := by
  constructor
  · rintro ⟨c, hc, hz⟩
    obtain ⟨O, hO, rfl⟩ := (colouring_enum hr hX h.ok _).1 hc
    apply h0 O hO
    apply ofBits_inj (n := n) (and_lt M (h.lt O hO)) (by positivity)
    rw [← ofBits_and]
    ext i
    simp only [Set.mem_inter_iff, ofBits, Set.mem_ofPred_eq, Nat.zero_testBit, Bool.false_eq_true, iff_false, not_and]
    exact fun hi hm => hz i hm hi
  · intro i hi
    obtain ⟨O, hO, e⟩ := h1 i (Finset.mem_range.2 i.2) hi
    have key : ∀ j : Fin n, j ∈ ofBits n O → j ∈ ofBits n M → j = i := fun j h1 h2 => by
      have : j ∈ ofBits n (Nat.land O M) := by rw [← ofBits_and]; exact ⟨h1, h2⟩
      rw [e] at this
      have : (2 ^ (i : ℕ)).testBit (j : ℕ) = true := this
      rw [Nat.testBit_two_pow, decide_eq_true_iff] at this
      exact Fin.ext this.symm
    refine ⟨ofBits n O, (colouring_enum hr hX h.ok _).2 ⟨O, hO, rfl⟩, ?_, fun j hj hne hjO => hne (key j hjO hj)⟩
    have : i ∈ ofBits n (Nat.land O M) := by
      rw [e]; change (2 ^ (i : ℕ)).testBit (i : ℕ) = true; exact Nat.testBit_two_pow_self
    rw [← ofBits_and] at this; exact this.1

/-- The plane of a label from the table. -/
theorem plane_eq {N o M : ℕ} (hX : IsTable rows N X) (hn : n ≤ N) (ho : o < N)
    (h : ∀ i ∈ Finset.range n, bit rows o i = M.testBit i) : plane (fun i : Fin n => X i) (X o) = ofBits n M := by
  ext i
  change ⟪X o, X i⟫_ℝ = 0 ↔ M.testBit i = true
  rw [hX o ho i (by omega), h i (Finset.mem_range.2 i.2)]

end FiveOnAPlane
