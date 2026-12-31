import FrameRings.Rings

/-!
# Sections 3 and 4: switching two adjacent turns; the number of choices

At the turn `k` of a ring of `m` frames the pivot has slot `p k` in the frame before and slot `q k` in the frame after; a matching `β k`
takes `p k` to `q k`, so there are two of them.  In the frame before turn `k` the pivots of the turns `k - 1` and `k` are different:
`p k ≠ q (before m k)`.
-/

open FrameRings

namespace TwoRings

/-- The turn before the turn `k` in a ring of `m` turns. -/
def before (m k : ℕ) : ℕ := if k = 0 then m - 1 else k - 1

/-- The two matchings in moving slots (060c): `false` is the transposition of 0 and 1, `true` the three-cycle 1 → 0 → 2 → 1. -/
def letter : Bool → Equiv.Perm (Fin 3)
  | false => Equiv.swap 0 1
  | true => (finRotate 3)⁻¹

instance {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (MovesAll π) := by unfold MovesAll; infer_instance

theorem letter_iff : ∀ π : Equiv.Perm (Fin 3), π 1 = 0 ↔ ∃ b, letter b = π := by decide +kernel

theorem letter_inj : ∀ a b, letter a = letter b → a = b := by decide +kernel

theorem movesAll_conj : ∀ π ρ : Equiv.Perm (Fin 3), MovesAll (ρ * π * ρ⁻¹) ↔ MovesAll π := by decide +kernel

theorem exists_label : ∀ a b : Fin 3, a ≠ b → ∃ ρ : Equiv.Perm (Fin 3), ρ a = 0 ∧ ρ b = 1 := by decide +kernel

/-- Two adjacent turns: some choice of both moves all; one change is enough if the product is not 1. -/
theorem two_letters : ∀ U W : Equiv.Perm (Fin 3), ∀ a b, ∃ a' b', MovesAll (U * letter a' * letter b' * W) ∧
    (U * letter a * letter b * W ≠ 1 → a' = a ∨ b' = b) := by decide +kernel

theorem around_congr {S : Type*} {β γ : ℕ → Equiv.Perm S} {n : ℕ} (h : ∀ k < n, β k = γ k) : around β n = around γ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [around, around, ih fun k hk => h k (by omega), h n (by omega)]

theorem around_add {S : Type*} (β : ℕ → Equiv.Perm S) (a b : ℕ) : around β (a + b) = around (fun k => β (a + k)) b * around β a := by
  induction b with
  | zero => simp [around]
  | succ b ih => rw [← add_assoc, around, ih, around, mul_assoc]

/-! ### Moving slots -/

/-- **Moving slots**: with suitable names of the slots of each frame, every matching is one of the two letters, the same at each turn. -/
theorem exists_labels {m : ℕ} (p q : ℕ → Fin 3) (hpq : ∀ k < m, p k ≠ q (before m k)) :
    ∃ ρ : ℕ → Equiv.Perm (Fin 3), ρ m = ρ 0 ∧ ∀ k < m, ∀ β : Equiv.Perm (Fin 3), β (p k) = q k ↔ ∃ b, letter b = ρ (k + 1) * β * (ρ k)⁻¹ := by
  have h : ∀ k, ∃ ρ : Equiv.Perm (Fin 3), k < m → ρ (q (before m k)) = 0 ∧ ρ (p k) = 1 := fun k => by
    by_cases hk : k < m
    · obtain ⟨ρ, h⟩ := exists_label _ _ (hpq k hk).symm
      exact ⟨ρ, fun _ => h⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose r hr using h
  refine ⟨fun k => r (k % m), by simp, fun k hk β => ?_⟩
  have h0 : r ((k + 1) % m) (q k) = 0 := by
    by_cases h1 : k + 1 < m
    · rw [Nat.mod_eq_of_lt h1]; simpa [before] using (hr (k + 1) h1).1
    · obtain rfl : m = k + 1 := by omega
      rw [Nat.mod_self]; simpa [before] using (hr 0 (by omega)).1
  have h1 : (r (k % m))⁻¹ 1 = p k := by rw [Nat.mod_eq_of_lt hk, Equiv.Perm.inv_eq_iff_eq]; exact (hr k hk).2.symm
  rw [← letter_iff]
  simp only [Equiv.Perm.mul_apply, h1]
  rw [← h0]
  exact (Equiv.apply_eq_iff_eq _).symm

theorem around_labels {S : Type*} (ρ β : ℕ → Equiv.Perm S) (n : ℕ) :
    around (fun k => ρ (k + 1) * β k * (ρ k)⁻¹) n = ρ n * around β n * (ρ 0)⁻¹ := by
  induction n with
  | zero => simp [around]
  | succ n ih => rw [around, ih, around]; group

/-- The product with two adjacent turns taken out (the last and the first count as adjacent). -/
theorem around_split {m j : ℕ} (hj : j < m) (hm : 2 ≤ m) (γ : ℕ → Equiv.Perm (Fin 3)) :
    ∃ U W : Equiv.Perm (Fin 3), ∀ γ' : ℕ → Equiv.Perm (Fin 3), (∀ k < m, k ≠ j → k ≠ before m j → γ' k = γ k) →
      ∃ C : Equiv.Perm (Fin 3), around γ' m = C * (U * γ' j * γ' (before m j) * W) * C⁻¹ := by
  rcases j with _ | j
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    refine ⟨around (fun k => γ (k + 1)) n, 1, fun γ' h => ⟨(around (fun k => γ (k + 1)) n * γ' 0)⁻¹, ?_⟩⟩
    have hb : before (n + 2) 0 = n + 1 := by simp [before]
    rw [hb] at h ⊢
    rw [around, around_succ', around_congr (γ := fun k => γ (k + 1)) fun k hk => h (k + 1) (by omega) (by omega) (by omega)]
    group
  · obtain ⟨n, rfl⟩ : ∃ n, m = j + 2 + n := ⟨m - (j + 2), by omega⟩
    refine ⟨around (fun k => γ (j + 2 + k)) n, around γ j, fun γ' h => ⟨1, ?_⟩⟩
    have : before (j + 2 + n) (j + 1) = j := by simp [before]
    rw [this] at h ⊢
    rw [around_add, around, around, around_congr (γ := γ) (n := j) fun k hk => h k (by omega) (by omega) (by omega),
      around_congr (γ := fun k => γ (j + 2 + k)) (n := n) fun k hk => h (j + 2 + k) (by omega) (by omega) (by omega)]
    group

/-! ### Section 3 -/

/-- **At most two adjacent turns are switched.**  A ring of `m ≥ 2` turns with any matchings `β`, and any turn `j`: after changing at most
the matchings at `j` and at the turn before `j` all three axes move.  One change is enough if the product of all matchings is not 1. -/
theorem switch_two {m : ℕ} (hm : 2 ≤ m) {p q : ℕ → Fin 3} (hpq : ∀ k < m, p k ≠ q (before m k)) {β : ℕ → Equiv.Perm (Fin 3)}
    (hβ : ∀ k < m, β k (p k) = q k) {j : ℕ} (hj : j < m) :
    ∃ β' : ℕ → Equiv.Perm (Fin 3), (∀ k < m, β' k (p k) = q k) ∧ (∀ k, k ≠ j → k ≠ before m j → β' k = β k) ∧ MovesAll (around β' m) ∧
      (around β m ≠ 1 → β' j = β j ∨ β' (before m j) = β (before m j)) := by
  obtain ⟨ρ, h0, hρ⟩ := exists_labels p q hpq
  have hi : before m j < m := by unfold before; split_ifs <;> omega
  have hij : before m j ≠ j := by unfold before; split_ifs <;> omega
  obtain ⟨U, W, hU⟩ := around_split hj hm fun k => ρ (k + 1) * β k * (ρ k)⁻¹
  obtain ⟨a, ha⟩ := (hρ j hj _).1 (hβ j hj)
  obtain ⟨b, hb⟩ := (hρ _ hi _).1 (hβ _ hi)
  obtain ⟨a', b', h1, h2⟩ := two_letters U W a b
  let β' : ℕ → Equiv.Perm (Fin 3) := fun k => if k = j then (ρ (j + 1))⁻¹ * letter a' * ρ j else
    if k = before m j then (ρ (before m j + 1))⁻¹ * letter b' * ρ (before m j) else β k
  have e1 : ρ (j + 1) * β' j * (ρ j)⁻¹ = letter a' := by simp only [β', ite_true]; group
  have e2 : ρ (before m j + 1) * β' (before m j) * (ρ (before m j))⁻¹ = letter b' := by simp only [β', hij, ite_false, ite_true]; group
  have e3 : ∀ k, k ≠ j → k ≠ before m j → β' k = β k := fun k a b => by simp only [β', a, b, ite_false]
  refine ⟨β', fun k hk => ?_, e3, ?_, fun hne => ?_⟩
  · by_cases k1 : k = j
    · subst k1; exact (hρ _ hj _).2 ⟨a', e1.symm⟩
    · by_cases k2 : k = before m j
      · subst k2; exact (hρ _ hi _).2 ⟨b', e2.symm⟩
      · rw [e3 k k1 k2]; exact hβ k hk
  · obtain ⟨C, hC⟩ := hU (fun k => ρ (k + 1) * β' k * (ρ k)⁻¹) fun k _ k1 k2 => by simp only [e3 k k1 k2]
    simp only [e1, e2] at hC
    rw [around_labels, h0] at hC
    rw [← movesAll_conj _ (ρ 0), hC, movesAll_conj]
    exact h1
  · obtain ⟨C, hC⟩ := hU (fun k => ρ (k + 1) * β k * (ρ k)⁻¹) fun _ _ _ _ => rfl
    simp only [← ha, ← hb] at hC
    rw [around_labels, h0] at hC
    have h3 := h2 fun e => hne (by
      rw [e] at hC
      have : around β m = (ρ 0)⁻¹ * (ρ 0 * around β m * (ρ 0)⁻¹) * ρ 0 := by group
      rw [this, hC]; group)
    have back : ∀ i (x y : Equiv.Perm (Fin 3)), ρ (i + 1) * x * (ρ i)⁻¹ = ρ (i + 1) * y * (ρ i)⁻¹ → x = y := fun i x y h =>
      mul_left_cancel (mul_right_cancel h)
    rcases h3 with rfl | rfl
    · exact .inl (back _ _ _ (e1.trans ha))
    · exact .inr (back _ _ _ (e2.trans hb))

/-- From the product 1 no single switch is enough. -/
theorem one_switch_not_enough : ∀ U W : Equiv.Perm (Fin 3), ∀ a b a', U * letter a * letter b * W = 1 →
    ¬MovesAll (U * letter a' * letter b * W) := by decide +kernel

/-! ### Section 4 -/

/-- A list of `m` letters, continued by the identity. -/
def extend {m : ℕ} (w : Fin m → Bool) (k : ℕ) : Equiv.Perm (Fin 3) := if h : k < m then letter (w ⟨k, h⟩) else 1

/-- The number of words of `m` letters with product `π`. -/
def words (m : ℕ) (π : Equiv.Perm (Fin 3)) : ℕ := (Finset.univ.filter fun w : Fin m → Bool => around (extend w) m = π).card

theorem words_succ (m : ℕ) (π : Equiv.Perm (Fin 3)) :
    words (m + 1) π = words m (π * (letter false)⁻¹) + words m (π * (letter true)⁻¹) := by
  have key : ∀ b (w : Fin m → Bool), around (extend (Fin.cons b w : Fin (m + 1) → Bool)) (m + 1) = around (extend w) m * letter b := fun b w => by
    rw [around_succ']
    congr 1
    refine around_congr fun k hk => ?_
    simp only [extend, hk, Nat.succ_lt_succ_iff, dite_true]
    rfl
  unfold words
  rw [← Finset.card_map (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).symm.toEmbedding, ← Finset.card_map (Function.Embedding.sectR false (Fin m → Bool)),
    ← Finset.card_map (Function.Embedding.sectR true (Fin m → Bool)), ← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨b, w⟩
    have := key b w
    cases b <;> simp [eq_mul_inv_iff_mul_eq, Fin.consEquiv, ← this]
  · rw [Finset.disjoint_left]
    rintro ⟨b, w⟩ h1 h2
    simp at h1 h2
    exact absurd (mul_left_cancel (h1.1.symm.trans h2.1)) (by decide +kernel)

/-- Six times the number of words, minus `2^m`, up to the sign `(-1)^m`. -/
def excess (π : Equiv.Perm (Fin 3)) : ℤ := 6 * words 2 π - 4

theorem excess_step : ∀ π : Equiv.Perm (Fin 3), excess (π * (letter false)⁻¹) + excess (π * (letter true)⁻¹) = -excess π := by decide +kernel

theorem words_eq (n : ℕ) (π : Equiv.Perm (Fin 3)) : (6 * words (n + 2) π : ℤ) = 2 ^ (n + 2) + (-1) ^ n * excess π := by
  induction n generalizing π with
  | zero => simp [excess]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, words_succ]
    push_cast
    have h1 := ih (π * (letter false)⁻¹)
    have h2 := ih (π * (letter true)⁻¹)
    have h3 := excess_step π
    rw [mul_add, h1, h2, pow_succ (2 : ℤ) (n + 2), pow_succ (-1 : ℤ) n]
    linear_combination (-1) ^ n * h3

/-- The words whose product moves all slots: `3 N = 2^m - (-1)^m`, for `m ≥ 2` here. -/
theorem count_words {m : ℕ} (hm : 2 ≤ m) :
    (3 * (Finset.univ.filter fun w : Fin m → Bool => MovesAll (around (extend w) m)).card : ℤ) = 2 ^ m - (-1) ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have e : (Finset.univ.filter fun w : Fin (n + 2) → Bool => MovesAll (around (extend w) (n + 2))).card =
      words (n + 2) (finRotate 3) + words (n + 2) (finRotate 3)⁻¹ := by
    unfold words
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      generalize around (extend w) (n + 2) = π
      revert π; decide +kernel
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact absurd (h1.symm.trans h2) (by decide +kernel)
  have h1 := words_eq n (finRotate 3)
  have h2 := words_eq n (finRotate 3)⁻¹
  have h3 : excess (finRotate 3) + excess (finRotate 3)⁻¹ = -2 := by decide +kernel
  rw [e]
  push_cast
  have : (-1 : ℤ) ^ (n + 2) = (-1) ^ n := by rw [pow_add]; norm_num
  rw [this]
  have h4 : (-1 : ℤ) ^ n * excess (finRotate 3) + (-1) ^ n * excess (finRotate 3)⁻¹ = -2 * (-1) ^ n := by
    linear_combination (-1) ^ n * h3
  linarith

open Classical in
/-- **The number of choices**: of the choices of the matchings at the `m` turns, exactly `(2^m - (-1)^m) / 3` move all three axes. -/
theorem count_choices {m : ℕ} (hm : 2 ≤ m) {p q : ℕ → Fin 3} (hpq : ∀ k < m, p k ≠ q (before m k)) :
    (3 * (Finset.univ.filter fun β : Fin m → Equiv.Perm (Fin 3) => (∀ k, β k (p k) = q k) ∧
      MovesAll (around (fun k => if h : k < m then β ⟨k, h⟩ else 1) m)).card : ℤ) = 2 ^ m - (-1) ^ m := by
  rw [← count_words hm]
  congr 2
  obtain ⟨ρ, h0, hρ⟩ := exists_labels p q hpq
  symm
  refine Finset.card_bij (fun w _ k => (ρ (k + 1))⁻¹ * letter (w k) * ρ k) (fun w hw => ?_) (fun w _ w' _ h => ?_) fun β hβ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    refine ⟨fun k => (hρ k k.2 _).2 ⟨w k, by group⟩, ?_⟩
    rw [← movesAll_conj _ (ρ 0)]
    nth_rw 1 [← h0]
    rw [← around_labels, around_congr (γ := extend w)]
    · exact hw
    · intro k hk; simp only [hk, dite_true, extend]; group
  · funext k
    exact letter_inj _ _ (mul_left_cancel (mul_right_cancel (congrFun h k)))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    choose w hw using fun k : Fin m => (hρ k k.2 _).1 (hβ.1 k)
    refine ⟨w, ?_, funext fun k => by rw [hw k]; group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 := hβ.2
    rw [← movesAll_conj _ (ρ 0)] at h2
    nth_rw 1 [← h0] at h2
    rw [← around_labels] at h2
    rw [around_congr fun k hk => ?_]
    · exact h2
    · simp only [hk, dite_true, extend]; exact hw ⟨k, hk⟩

end TwoRings
