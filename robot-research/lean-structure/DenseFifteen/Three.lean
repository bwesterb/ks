import DenseFifteen.Rows

/-!
# Three more bases without a choice

Between two disjoint bases there is at most one right angle.  So, after renumbering the slots of each of the three bases, the right angles between them are
among those of one of eight patterns: `0`-`0` for the first two bases, slot `k % 2` and slot `0` for the first and the third, slot `k / 2 % 2` and slot
`k / 4` for the second and the third.
-/

open scoped InnerProductSpace
open TriangleRules

namespace DenseFifteen

open Classical FourLoose

/-- The smallest sets of forbidden slots that leave no choice, for the eight patterns; slot `j` of the base `i` has the number `3 i + j`. -/
def blocks3 : List (List ℕ) := [[7, 54, 56, 390, 432, 448], [7, 54, 56, 389, 432, 448], [7, 54, 56, 390, 424, 448], [7, 54, 56, 389, 420, 424, 448], [7, 54, 56, 368, 390, 448], [7, 54, 56, 308, 368, 389, 448], [7, 54, 56, 294, 360, 390, 448], [7, 54, 56, 301, 358, 360, 389, 436, 448]]

def block3 (k : ℕ) : List ℕ := blocks3.getD k []

/-- With the slots of `m` forbidden there is no choice in the pattern `k`. -/
def fail3 (k m : ℕ) : Bool := (List.range 3).all fun a => (List.range 3).all fun b => (List.range 3).all fun c =>
  Nat.testBit m a || Nat.testBit m (3 + b) || Nat.testBit m (6 + c) || (Nat.beq a 0 && Nat.beq b 0) || (Nat.beq a (k % 2) && Nat.beq c 0) ||
    (Nat.beq b (k / 2 % 2) && Nat.beq c (k / 4))

lemma block3_ok : ∀ k < 8, ∀ m < 512, fail3 k m = true → ∃ b ∈ block3 k, Nat.land b m = b := by
  have h : ((List.range 8).all fun k => (List.range 512).all fun m => !fail3 k m || (block3 k).any fun b => Nat.beq (Nat.land b m) b) = true := by decide +kernel
  intro k hk m hm f
  have := List.all_eq_true.1 (List.all_eq_true.1 h k (List.mem_range.2 hk)) m (List.mem_range.2 hm)
  rw [f] at this
  simpa [beqT] using this

lemma block3_lt : ∀ k < 8, ∀ b ∈ block3 k, b < 512 := by decide +kernel

/-- Two given slots, the first with the number `0`, the second with the number `0` or `1`. -/
lemma two_slots : ∀ a a' : Fin 3, ∃ (σ : Fin 3 → Fin 3) (t : Fin 2), Function.Injective σ ∧ σ 0 = a ∧ σ (t.castLE (by norm_num)) = a' := by decide

/-- **Three bases.** -/
theorem three_free {n : ℕ} {Z : ℕ → E} {y : Fin 3 → Fin 3 → E} (hZ : Rays n Z) (hy : ∀ a, Off n Z (y a)) (ap : ∀ a b, a ≠ b → ∀ j k, ∀ r : ℝ, y b k ≠ r • y a j)
    {S : ℕ → ℕ → Bool} {ref : ℕ → List ℕ → List ℕ → List ℕ → Bool}
    {R : List RD} {hits : List ℕ} {sel : List (List ℕ)} {T : TT} {l : LT} (h : rowsN n S ref R hits sel T l = true)
    (hS : ∀ i < n, ∀ k < n, S i k = true → ⟪Z i, Z k⟫_ℝ = 0)
    (hr : ∀ a, ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r → ∀ i A B C, ref i A B C = true → (i < n ∧ con Z (y a) p i) → (∀ m ∈ A, m < n ∧ con Z (y a) p m) →
      (∀ m ∈ B, m < n ∧ con Z (y a) q m) → (∀ m ∈ C, m < n ∧ con Z (y a) r m) → False)
    (hsel : ∀ s ∈ sel, ∀ i ∈ s, i < n) (leaf : ∀ k < 8, Ref T sel.length (block3 k) (0, 0, 0, 0)) :
    ∃ s ∈ sel, ∃ c : Fin 3 → Fin 3, (∀ i ∈ s, ∀ a, ¬con Z (y a) (c a) i) ∧ ∀ a b, a ≠ b → ⟪y a (c a), y b (c b)⟫_ℝ ≠ 0 := by
  by_contra hN
  have pt2 : ∀ a b, a ≠ b → ∃ j k, ∀ j' k', ⟪y a j', y b k'⟫_ℝ = 0 → j' = j ∧ k' = k := fun a b ab => by
    by_cases h : ∃ j k, ⟪y a j, y b k⟫_ℝ = 0
    · obtain ⟨j, k, h⟩ := h
      exact ⟨j, k, fun j' k' h' => one_contact (hy a).ne (hy b).ne (hy a).orth (hy b).orth (ap a b ab) h' h⟩
    · push Not at h
      exact ⟨0, 0, fun j' k' h' => absurd h' (h _ _)⟩
  obtain ⟨a₀, b₀, e01⟩ := pt2 0 1 (by decide)
  obtain ⟨a₁, c₀, e02⟩ := pt2 0 2 (by decide)
  obtain ⟨b₁, c₁, e12⟩ := pt2 1 2 (by decide)
  obtain ⟨σ₀, t₀, i0, x0, z0⟩ := two_slots a₀ a₁
  obtain ⟨σ₁, t₁, i1, x1, z1⟩ := two_slots b₀ b₁
  obtain ⟨σ₂, t₂, i2, x2, z2⟩ := two_slots c₀ c₁
  let σ : Fin 3 → Fin 3 → Fin 3 := ![σ₀, σ₁, σ₂]
  have σi : ∀ a, Function.Injective (σ a) := fun a => by fin_cases a <;> assumption
  have row : ∀ i < 4, ∃ H M, T.Mem H M ∧ ∀ s < sel.length, ∀ j : Fin 3, (∃ m ∈ sel.getD s [], con Z (y (Fin.ofNat 3 i)) (σ (Fin.ofNat 3 i) j) m) → Nat.testBit H (3 * s + j) = true :=
    fun i _ => row_of hZ (hy _) h hS (hr _) hsel (σi _)
  choose! H M h1 h2 using row
  let k : ℕ := t₀ + 2 * t₁ + 4 * t₂
  have hk : k < 8 := by simp only [k]; omega
  have m0 : k % 2 = t₀ := by simp only [k]; omega
  have m1 : k / 2 % 2 = t₁ := by simp only [k]; omega
  have m2 : k / 4 = t₂ := by simp only [k]; omega
  refine leaf k hk (tab_ok h) H M h1 (fun s hs => ?_) (Nat.zero_and _) (Nat.zero_and _) (Nat.zero_and _) (Nat.zero_and _)
  -- the forbidden slots as a mask
  let f : Fin 9 → Bool := fun p => decide (∃ m ∈ sel.getD s [], con Z (y (Fin.ofNat 3 (p / 3))) (σ (Fin.ofNat 3 (p / 3)) (Fin.ofNat 3 p)) m)
  have fb : ∀ (p : ℕ) (hp : p < 9), Nat.testBit (Nat.ofBits f) p = f ⟨p, hp⟩ := fun p hp => Nat.testBit_ofBits_lt f p hp
  have ms : sel.getD s [] ∈ sel := by rw [List.getD_eq_getElem _ _ hs]; exact List.getElem_mem _
  have fl : fail3 k (Nat.ofBits f) = true := by
    simp only [fail3, List.all_eq_true, List.mem_range]
    intro a ha b hb c hc
    by_contra no
    simp only [Bool.or_eq_true, Bool.and_eq_true, beqT, not_or, m0, m1, m2, Bool.not_eq_true] at no
    obtain ⟨⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩ := no
    rw [fb a (by omega)] at n0; rw [fb (3 + b) (by omega)] at n1; rw [fb (6 + c) (by omega)] at n2
    let C : Fin 3 → Fin 3 := ![σ₀ ⟨a, ha⟩, σ₁ ⟨b, hb⟩, σ₂ ⟨c, hc⟩]
    have g : ∀ q : Fin 3, ∀ (p : ℕ) (hp : p < 9), p / 3 = q → f ⟨p, hp⟩ = false → ∀ j : Fin 3, p % 3 = j → ∀ m ∈ sel.getD s [], ¬con Z (y q) (σ q j) m := by
      intro q p hp e hf j hj m hm hc
      have e1 : Fin.ofNat 3 (p / 3) = q := Fin.ext (by simp only [Fin.val_ofNat]; omega)
      have e2 : Fin.ofNat 3 p = j := Fin.ext (by simp only [Fin.val_ofNat]; omega)
      simp only [f, decide_eq_false_iff_not] at hf
      exact hf ⟨m, hm, by rw [e1, e2]; exact hc⟩
    refine hN ⟨_, ms, C, fun i hi a' => ?_, ?_⟩
    · fin_cases a'
      · exact g 0 a (by omega) (by simp; omega) n0 ⟨a, ha⟩ (by simp; omega) i hi
      · exact g 1 (3 + b) (by omega) (by simp; omega) n1 ⟨b, hb⟩ (by simp; omega) i hi
      · exact g 2 (6 + c) (by omega) (by simp; omega) n2 ⟨c, hc⟩ (by simp; omega) i hi
    · have w01 : ⟪y 0 (σ₀ ⟨a, ha⟩), y 1 (σ₁ ⟨b, hb⟩)⟫_ℝ ≠ 0 := fun o => by
        obtain ⟨p, q⟩ := e01 _ _ o
        rw [← x0] at p; rw [← x1] at q
        exact n3 ⟨congrArg Fin.val (i0 p), congrArg Fin.val (i1 q)⟩
      have w02 : ⟪y 0 (σ₀ ⟨a, ha⟩), y 2 (σ₂ ⟨c, hc⟩)⟫_ℝ ≠ 0 := fun o => by
        obtain ⟨p, q⟩ := e02 _ _ o
        rw [← z0] at p; rw [← x2] at q
        exact n4 ⟨congrArg Fin.val (i0 p), congrArg Fin.val (i2 q)⟩
      have w12 : ⟪y 1 (σ₁ ⟨b, hb⟩), y 2 (σ₂ ⟨c, hc⟩)⟫_ℝ ≠ 0 := fun o => by
        obtain ⟨p, q⟩ := e12 _ _ o
        rw [← z1] at p; rw [← z2] at q
        exact n5 ⟨congrArg Fin.val (i1 p), congrArg Fin.val (i2 q)⟩
      have sw : ∀ {v w : E}, ⟪v, w⟫_ℝ ≠ 0 → ⟪w, v⟫_ℝ ≠ 0 := fun h => by rw [real_inner_comm]; exact h
      intro p q pq
      fin_cases p <;> fin_cases q <;> first | exact absurd rfl pq | exact w01 | exact w02 | exact w12 | exact sw w01 | exact sw w02 | exact sw w12
  obtain ⟨b, hb, e⟩ := block3_ok k hk _ (Nat.ofBits_lt_two_pow f) fl
  have bl := block3_lt k hk b hb
  refine ⟨b, hb, fun i hi => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  unfold pt
  rw [Nat.testBit_and, show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, shr_eq, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hj : j < 3
  · cases e' : b.testBit (3 * i + j)
    · simp
    · have i3 : 3 * i + j < 9 := by
        by_contra c
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le bl (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 9 ≤ 3 * i + j by omega)))] at e'; simp at e'
      have t := land_bit e e'
      rw [fb _ i3] at t
      have t := of_decide_eq_true t
      have e1 : Fin.ofNat 3 ((3 * i + j) / 3) = Fin.ofNat 3 i := by congr 1; omega
      have e2 : Fin.ofNat 3 (3 * i + j) = ⟨j, hj⟩ := Fin.ext (by simp only [Fin.val_ofNat]; omega)
      dsimp only at t
      rw [e1, e2] at t
      simp [hj, h2 i hi s hs ⟨j, hj⟩ t]
  · simp [hj]

end DenseFifteen
