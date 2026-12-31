import DenseFifteen.Near

/-!
# The rows of a base for any number of rays

`rowsN n … = true`: the search through all rows of one base for `n` rays has been done, and every row is below one of the table `T`.  `row_of`: then every
real base has a row in the table.  `four_free`: four bases, with a tree of weights for each of the 16 patterns of `FourLoose/Canon.lean`.
(`FourLoose/PartI.lean` has this for 17 rays.)
-/

open scoped InnerProductSpace
open TriangleRules

namespace DenseFifteen

open Classical FourLoose

/-- The checks for the rows of a base, for `n` rays. -/
noncomputable def rowsN (n : ℕ) (S : ℕ → ℕ → Bool) (ref : ℕ → List ℕ → List ℕ → List ℕ → Bool) (R : List RD) (hits : List ℕ) (sel : List (List ℕ)) (T : TT) (l : LT) : Bool :=
  rdB n S R && ((List.range n).all fun i => R.any fun r => Nat.beq r.idx i) && (R.all fun r => Nat.beq (hits.getD r.idx 0) r.hit) && accT l 0 0 0 &&
  T.alr (tabB sel.length) && l.all (fun k i => T.dom i k) && ((List.range sel.length).all fun s => (sel.getD s []).all fun i => Nat.testBit (hits.getD i 0) (3 * s)) &&
  go ref (accT l) R [] [] [] 0 0 0 0 0 0

variable {n : ℕ} {Z : ℕ → E} {S : ℕ → ℕ → Bool} {ref : ℕ → List ℕ → List ℕ → List ℕ → Bool} {R : List RD} {hits : List ℕ} {sel : List (List ℕ)} {T : TT} {l : LT}

lemma tab_ok (h : rowsN n S ref R hits sel T l = true) : T.all (tabB sel.length) = true := by
  simp only [rowsN, Bool.and_eq_true, TT.alr_eq] at h
  exact h.1.1.1.2

/-- **The row of a base** is below one of the table. -/
theorem row_of {z : Fin 3 → E} (hZ : Rays n Z) (hz : Off n Z z) (h : rowsN n S ref R hits sel T l = true)
    (hS : ∀ i < n, ∀ k < n, S i k = true → ⟪Z i, Z k⟫_ℝ = 0)
    (hr : ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r → ∀ i A B C, ref i A B C = true → (i < n ∧ con Z z p i) → (∀ m ∈ A, m < n ∧ con Z z p m) →
      (∀ m ∈ B, m < n ∧ con Z z q m) → (∀ m ∈ C, m < n ∧ con Z z r m) → False)
    (hsel : ∀ s ∈ sel, ∀ i ∈ s, i < n) {σ : Fin 3 → Fin 3} (σi : Function.Injective σ) :
    ∃ H M, T.Mem H M ∧ ∀ s < sel.length, ∀ j : Fin 3, (∃ m ∈ sel.getD s [], con Z z (σ j) m) → Nat.testBit H (3 * s + j) = true := by
  simp only [rowsN, Bool.and_eq_true, TT.alr_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨rd, ix⟩, hh⟩, a0⟩, -⟩, lab⟩, hs⟩, hg⟩ := h
  have R' := real_of hZ hz hS rd hr
  obtain ⟨p, q, r, pq, pr, qr, k₀, k₁, k₂, ha, -, b₀, b₁, b₂⟩ := go_start (Q := fun _ => True) (hitOf := fun i => hits.getD i 0) R'
    (fun r hr => beqT.1 (List.all_eq_true.1 hh r hr)) trivial (fun _ _ _ _ => trivial) (fun j i h => by
      obtain ⟨r, hr, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 ix i (List.mem_range.2 h.1))
      exact ⟨r, hr, beqT.1 e⟩) a0 hg
  let κ : Fin 3 → ℕ := fun j => if j = p then k₀ else if j = q then k₁ else k₂
  have κp : κ p = k₀ := by simp [κ]
  have κq : κ q = k₁ := by simp [κ, pq.symm]
  have κr : κ r = k₂ := by simp [κ, pr.symm, qr.symm]
  have or3 : ∀ j : Fin 3, j = p ∨ j = q ∨ j = r := by
    clear * - pq pr qr; revert pq pr qr; revert p q r; decide
  have fg : ∀ j : Fin 3, ∀ s < sel.length, (∃ i ∈ sel.getD s [], con Z z j i) → Nat.testBit (κ j) (3 * s) = true := by
    rintro j s hs' ⟨m, hm, c⟩
    have ms : sel.getD s [] ∈ sel := by rw [List.getD_eq_getElem _ _ hs']; exact List.getElem_mem _
    have m17 := hsel _ ms m hm
    have b := List.all_eq_true.1 (List.all_eq_true.1 hs s (List.mem_range.2 hs')) m hm
    have : hits.getD m 0 &&& κ j = hits.getD m 0 := by
      rcases or3 j with rfl | rfl | rfl
      · rw [κp]; exact b₀ m ⟨m17, c⟩
      · rw [κq]; exact b₁ m ⟨m17, c⟩
      · rw [κr]; exact b₂ m ⟨m17, c⟩
    exact land_bit this b
  have inT : l.has (key (κ (σ 0)) (κ (σ 1)) (κ (σ 2))) = true := by
    simp only [accT, Bool.and_eq_true] at ha
    obtain ⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩, x6⟩ := ha
    have n01 : σ 0 ≠ σ 1 := σi.ne (by decide)
    have n02 : σ 0 ≠ σ 2 := σi.ne (by decide)
    have n12 : σ 1 ≠ σ 2 := σi.ne (by decide)
    rcases or3 (σ 0) with e0 | e0 | e0 <;> rcases or3 (σ 1) with e1 | e1 | e1 <;> rcases or3 (σ 2) with e2 | e2 | e2 <;>
      first
      | exact absurd (e0.trans e1.symm) n01
      | exact absurd (e0.trans e2.symm) n02
      | exact absurd (e1.trans e2.symm) n12
      | (rw [e0, e1, e2, κp, κq, κr]; assumption)
  obtain ⟨n, hn⟩ := LT.has_all lab inT
  obtain ⟨H, M, mem, e⟩ := TT.dom_mem hn
  refine ⟨H, M, mem, fun s hs' j hb => ?_⟩
  have c : Nat.testBit (κ (σ j)) (3 * s) = true := fg (σ j) s hs' hb
  refine land_bit e ?_
  change (κ (σ 0) ||| (κ (σ 1) <<< 1 ||| κ (σ 2) <<< 2)).testBit (3 * s + j) = true
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  fin_cases j
  · exact Or.inl c
  · exact Or.inr (Or.inl ⟨by simp, by simpa using c⟩)
  · exact Or.inr (Or.inr ⟨by simp, by simpa using c⟩)

/-- **Four bases**: with right trees for the 16 patterns one of the selections leaves a choice. -/
theorem four_free {y : Fin 4 → Fin 3 → E} (hZ : Rays n Z) (hy : ∀ a, Off n Z (y a)) (ap : ∀ a b, a ≠ b → ∀ j k, ∀ r : ℝ, y b k ≠ r • y a j)
    (h : rowsN n S ref R hits sel T l = true) (hS : ∀ i < n, ∀ k < n, S i k = true → ⟪Z i, Z k⟫_ℝ = 0)
    (hr : ∀ a, ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r → ∀ i A B C, ref i A B C = true → (i < n ∧ con Z (y a) p i) → (∀ m ∈ A, m < n ∧ con Z (y a) p m) →
      (∀ m ∈ B, m < n ∧ con Z (y a) q m) → (∀ m ∈ C, m < n ∧ con Z (y a) r m) → False)
    (hsel : ∀ s ∈ sel, ∀ i ∈ s, i < n) (trees : AllTrees T sel.length) :
    ∃ s ∈ sel, ∃ c : Fin 4 → Fin 3, (∀ i ∈ s, ∀ a, ¬con Z (y a) (c a) i) ∧ ∀ a b, a ≠ b → ⟪y a (c a), y b (c b)⟫_ℝ ≠ 0 := by
  by_contra hN
  have four : Four (flat y) := by
    refine flat_four (fun a j => (hy a).ne j) (fun a j b k n r e => ?_) fun a j k jk => (hy a).orth j k jk
    by_cases ab : a = b
    · subst ab
      have jk : j ≠ k := fun h => n (by rw [h])
      have o := (hy a).orth j k jk
      rw [e, inner_smul_right] at o
      rcases mul_eq_zero.1 o with h | h
      · exact (hy a).ne k (by rw [e, h, zero_smul])
      · exact (hy a).ne j (inner_self_eq_zero.1 h)
    · exact ap a b ab j k r e
  obtain ⟨g, k, hg', hk, hB⟩ := fail_block four
  let sl : ℕ → List ℕ := fun s => sel.getD s []
  let B : ℕ → ℕ → Prop := fun s q => ∃ i ∈ sl s, ⟪Z i, flat y q⟫_ℝ = 0
  have fl : ∀ s < sel.length, ∃ m ∈ block k, ∀ p, Nat.testBit m p = true → B s (g p) := fun s hs' => by
    refine hB _ ?_
    have ms : sl s ∈ sel := by simp only [sl]; rw [List.getD_eq_getElem _ _ hs']; exact List.getElem_mem _
    intro a ha b hb c hc d hd
    by_contra no
    push Not at no
    obtain ⟨n0, n1, n2, n3, n4⟩ := no
    have sl4 : slot a = (0, ⟨a, ha⟩) ∧ slot (3 + b) = (1, ⟨b, hb⟩) ∧ slot (6 + c) = (2, ⟨c, hc⟩) ∧ slot (9 + d) = (3, ⟨d, hd⟩) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp [slot] <;> omega
    obtain ⟨s0, s1, s2, s3⟩ := sl4
    let C : Fin 4 → Fin 3 := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩]
    have all : ∀ i : Fin 4, ∃ p ∈ [a, 3 + b, 6 + c, 9 + d], slot p = (i, C i) ∧ p / 3 = i.1 ∧ ¬B s p := by
      intro i
      fin_cases i
      · exact ⟨a, by simp, s0, by simp; omega, n0⟩
      · exact ⟨3 + b, by simp, s1, by simp; omega, n1⟩
      · exact ⟨6 + c, by simp, s2, by simp; omega, n2⟩
      · exact ⟨9 + d, by simp, s3, by simp; omega, n3⟩
    refine hN ⟨sl s, ms, C, fun i hi a o => ?_, fun i j ij o => ?_⟩
    · obtain ⟨p, -, e, -, nb⟩ := all a
      exact nb ⟨i, hi, by unfold flat; rw [e]; exact o⟩
    · obtain ⟨p, hp, e, lp, -⟩ := all i
      obtain ⟨q, hq, e', lq, -⟩ := all j
      have o' : ⟪flat y p, flat y q⟫_ℝ = 0 := by unfold flat; rw [e, e']; exact o
      rcases lt_or_gt_of_ne ij with h | h
      · exact n4 p hp q hq (by rw [lp, lq]; exact h) o'
      · exact n4 q hq p hp (by rw [lp, lq]; exact h) (by rw [real_inner_comm]; exact o')
  have row : ∀ i < 4, ∃ H M, T.Mem H M ∧ ∀ s < sel.length, ∀ j : Fin 3, B s (g (3 * i + j)) → Nat.testBit H (3 * s + j) = true := by
    intro i hi
    have g3 : ∀ j < 3, g (3 * i + j) < 12 := fun j hj => (hg' _ (by omega)).1
    have sb : ∀ j < 3, (slot (g (3 * i + j))).1 = (slot (g (3 * i + 0))).1 := fun j hj =>
      (slot_base (g3 j hj) (g3 0 (by omega))).2 (((hg' (3 * i + j) (by omega)).2 (3 * i + 0) (by omega)).2.1 (by omega))
    let a := (slot (g (3 * i + 0))).1
    let σ : Fin 3 → Fin 3 := fun j => (slot (g (3 * i + j))).2
    have σi : Function.Injective σ := fun j m e => by
      have := ((hg' (3 * i + j) (by omega)).2 (3 * i + m) (by omega)).1 (slot_inj (g3 j j.2) (g3 m m.2) (Prod.ext ((sb j j.2).trans (sb m m.2).symm) e))
      exact Fin.ext (by omega)
    obtain ⟨H, M, h1, h2⟩ := row_of hZ (hy a) h hS (hr a) hsel σi
    refine ⟨H, M, h1, fun s hs j ⟨m, hm, o⟩ => h2 s hs j ⟨m, hm, ?_⟩⟩
    unfold flat at o
    rw [sb j j.2] at o; exact o
  choose! H M h1 h2 using row
  obtain ⟨lv, t, hl, ht⟩ := trees k hk
  refine chk_sound (tab_ok h) hl h1 (fun s hs' => ?_) t 0 0 0 0 none (Nat.zero_and _) (Nat.zero_and _) (Nat.zero_and _) (Nat.zero_and _) (fun _ _ e => by cases e) ht
  obtain ⟨m, hm, b⟩ := fl s hs'
  refine ⟨m, hm, fun i hi => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  unfold pt
  rw [Nat.testBit_and, show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, shr_eq, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hj : j < 3
  · cases e : m.testBit (3 * i + j)
    · simp
    · simp [hj, h2 i hi s hs' ⟨j, hj⟩ (b _ e)]
  · simp [hj]

end DenseFifteen
