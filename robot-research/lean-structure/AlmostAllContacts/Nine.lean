import AlmostAllContacts.TreeSound

/-!
# Nine bases (057i, section 3)

If nine bases have 31 contacts, eight of them have 25 (by averaging), so they have the pattern `shown8`; the ninth base misses at most two of
them.  The 37 trees of the table `Ninth1` exclude this (`Full.lean`).
-/

open scoped InnerProductSpace
open TriangleRules Finset
open TwoMoreLines (DisjointBases contacts ContactBound)

namespace AlmostAllContacts

/-- **Some base can be left out with a loss not above the average.** -/
theorem exists_drop {k : ℕ} {e : Fin (k + 1) → Fin 3 → E} (he : DisjointBases e) {N : ℕ} (h : (k + 1) * N < (k - 1) * contacts e) :
    ∃ v : Fin (k + 1), N < contacts fun i => e (v.succAbove i) := by
  by_contra hn
  push Not at hn
  exact absurd (drop_sum he hn) (not_le.2 h)

/-- The table of the pattern of 057i; base 8 has no contact with the bases in the set `s`. -/
def pat (s : ℕ) : ℕ :=
  (List.range 9).foldl (fun x i => (List.range 9).foldl (fun x j =>
    if i = j then x else if h : i < 8 ∧ j < 8 then put x i j (shown8 ⟨i, h.1⟩ ⟨j, h.2⟩ + 1)
      else if (if i = 8 then s.testBit j else s.testBit i) then put x i j 4 else x) x) 0
/-- Its pairs without contact. -/
def patH (s : ℕ) : ℕ :=
  (List.range 9).foldl (fun x i => (List.range 9).foldl (fun x j =>
    if i ≠ j ∧ dg (pat s) i j = 4 then put x i j 4 else x) x) 0

/-- The sets of at most two of the bases 0, …, 7. -/
def masks : List ℕ := (List.range 256).filter fun s => ((List.range 8).filter fun k => s.testBit k).length ≤ 2

theorem pat_ok : ∀ s ∈ masks, ∀ i : Fin 9, ∀ j : Fin 9, i ≠ j →
    (∀ h : i.val < 8 ∧ j.val < 8, dg (pat s) i j = shown8 ⟨i, h.1⟩ ⟨j, h.2⟩ + 1) ∧
    (¬(i.val < 8 ∧ j.val < 8) → dg (pat s) i j = if (if i.val = 8 then s.testBit j else s.testBit i) then 4 else 0) ∧
    (dg (pat s) i j = 4 → dg (patH s) i j = 4) := by decide +kernel

theorem mask_ex (b : Fin 8 → Bool) (h : ((univ : Finset (Fin 8)).filter fun k => b k = true).card ≤ 2) : ∃ s ∈ masks, ∀ k : Fin 8, s.testBit k = b k := by
  revert b; decide +kernel

/-- What the 37 trees show. -/
def NinthExcluded : Prop := ∀ s ∈ masks, Bad (Real' 9) 9 (patH s) (pat s)

/-- **Nine bases have at most 30 contacts**, from the pattern on eight bases and the search for a ninth. -/
theorem nine_bound_30_of (H8 : NoFamily 8 twoOfEight) (U : EightUnique) (K : NinthExcluded) : ContactBound 9 30 := by
  classical
  intro e he
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨v, hv⟩ := exists_drop (k := 8) (N := 24) he (by omega)
  have he' := sub_family he v.succAbove Fin.succAbove_right_injective
  have h25 := eight_bound H8 _ he'
  obtain ⟨σ, τ, hS⟩ := U _ he' (by omega)
  -- the nine bases, `v` last, the others as in the pattern
  let f : Fin 9 → Fin 3 → E := fun i => if h : i.val < 8 then fun a => e (v.succAbove (σ ⟨i, h⟩)) (τ ⟨i, h⟩ a) else e v
  let g : Fin 9 → Fin 9 := fun i => if h : i.val < 8 then v.succAbove (σ ⟨i, h⟩) else v
  let ρ : Fin 9 → Equiv.Perm (Fin 3) := fun i => if h : i.val < 8 then τ ⟨i, h⟩ else 1
  have hfg : ∀ i a, f i a = e (g i) (ρ i a) := by
    intro i a
    by_cases h : i.val < 8
    · simp only [f, g, ρ, h, dite_true]
    · simp only [f, g, ρ, h, dite_false, Equiv.Perm.one_apply]
  have hg : Function.Injective g := by
    intro i j hij
    by_cases h : i.val < 8 <;> by_cases h' : j.val < 8 <;> simp only [g, h, h', dite_true, dite_false] at hij
    · have := σ.injective (Fin.succAbove_right_injective hij)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · exact absurd hij (Fin.succAbove_ne v _)
    · exact absurd hij.symm (Fin.succAbove_ne v _)
    · exact Fin.ext (by omega)
  have hf : DisjointBases f := by
    constructor
    · intro i a; rw [hfg]; exact he.ne_zero _ _
    · intro i a b hab; rw [hfg, hfg]; exact he.base _ _ _ fun h => hab ((ρ i).injective h)
    · intro i j hij a b r; rw [hfg, hfg]; exact he.disjoint _ _ (fun h => hij (hg h)) _ _ r
    · intro i j l hij hil hjl a b c
      rw [hfg, hfg, hfg]; exact he.noTriangle _ _ _ (fun h => hij (hg h)) (fun h => hil (hg h)) (fun h => hjl (hg h)) _ _ _
  obtain ⟨sl, hR, h3, hcon⟩ := real_of_bases f hf
  have hf8 : ∀ i (h : i.val < 8) a, f i a = e (v.succAbove (σ ⟨i, h⟩)) (τ ⟨i, h⟩ a) := by
    intro i h a; simp only [f, h, dite_true]
  -- the slots among the first eight
  have hle : ∀ i j : Fin 9, i ≠ j → sl i j ≤ 3 := fun i j hij => hR.le i.2 j.2 fun h => hij (Fin.ext h)
  have hmis : ∀ i j : Fin 9, i ≠ j → sl i j = 3 → sl j i = 3 := fun i j hij => hR.mis i.2 j.2 fun h => hij (Fin.ext h)
  have s3 : ∀ i j : Fin 8, i ≠ j → shown8 i j ≤ 3 ∧ (shown8 i j = 3 → shown8 j i = 3) := by decide
  have h8 : ∀ i j : Fin 9, i ≠ j → ∀ h : i.val < 8 ∧ j.val < 8, sl i j = shown8 ⟨i, h.1⟩ ⟨j, h.2⟩ := by
    intro i j hij ⟨hi, hj⟩
    have hij' : (⟨i, hi⟩ : Fin 8) ≠ ⟨j, hj⟩ := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
    have key : ∀ a b : Fin 3, sl i j = a.val ∧ sl j i = b.val ↔ shown8 ⟨i, hi⟩ ⟨j, hj⟩ = a.val ∧ shown8 ⟨j, hj⟩ ⟨i, hi⟩ = b.val := by
      intro a b
      rw [← hcon i j hij, hf8 i hi, hf8 j hj]
      exact hS _ _ hij' a b
    have l1 := hle i j hij
    have l2 := hle j i hij.symm
    have m1 := hmis i j hij
    have m2 := hmis j i hij.symm
    have n1 := s3 _ _ hij'
    have n2 := s3 _ _ hij'.symm
    generalize sl i j = x at *
    generalize sl j i = y at *
    generalize shown8 ⟨i, hi⟩ ⟨j, hj⟩ = z at *
    generalize shown8 ⟨j, hj⟩ ⟨i, hi⟩ = w at *
    by_cases hx : x = 3
    · by_contra hz
      have := (key ⟨z, by omega⟩ ⟨w, by omega⟩).2 ⟨rfl, rfl⟩
      simp only at this; omega
    · have := (key ⟨x, by omega⟩ ⟨y, by omega⟩).1 ⟨rfl, rfl⟩
      exact this.1.symm
  -- the ninth base misses at most two of the eight
  have hcount : ((univ : Finset (Fin 8)).filter fun k : Fin 8 => decide (sl 8 k.val = 3) = true).card ≤ 2 := by
    have h1 := contacts_add_m e
    have h2 : Nat.choose 9 2 = 36 := by decide
    have h4 := eight_ge ⟨not_has he noFamily_seven, not_has he H8⟩ (S := univ.erase v) (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin])
    have h5 : m (missing e) (univ.erase v) + ((univ : Finset (Fin 8)).filter fun k : Fin 8 => decide (sl 8 k.val = 3) = true).card ≤ m (missing e) univ := by
      have := m_erase (G := missing e) (mem_univ v)
        ((((univ : Finset (Fin 8)).filter fun k : Fin 8 => decide (sl 8 k.val = 3) = true).toList).map fun k => v.succAbove (σ k)) ?_ ?_
      · rwa [List.length_map, Finset.length_toList] at this
      · intro u hu
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        refine ⟨mem_univ _, (Fin.succAbove_ne v _).symm, ?_⟩
        have h6 : (8 : Fin 9) ≠ ⟨k.val, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
        have h7 := (h3 8 ⟨k.val, by omega⟩ h6).1 hk
        rintro ⟨a, b, h⟩
        refine h7 ⟨a, (τ k).symm b, ?_⟩
        rw [hf8 ⟨k.val, by omega⟩ k.2, Equiv.apply_symm_apply]
        exact h
      · exact (Finset.nodup_toList _).map (Fin.succAbove_right_injective.comp σ.injective)
    omega
  obtain ⟨s, hs, hsb⟩ := mask_ex _ hcount
  have hM : ∀ i j : Fin 9, i ≠ j → (dg (pat s) i j = 0 ∨ dg (pat s) i j = sl i j + 1) ∧ (sl i j = 3 → dg (patH s) i j = 4) := by
    intro i j hij
    obtain ⟨p1, p2, p3⟩ := pat_ok s hs i j hij
    by_cases h : i.val < 8 ∧ j.val < 8
    · rw [p1 h, ← h8 i j hij h] at p3
      rw [p1 h, ← h8 i j hij h]
      exact ⟨Or.inr rfl, fun h => p3 (by omega)⟩
    · have p2 := p2 h
      have hb : (if i.val = 8 then s.testBit j else s.testBit i) = decide (sl i j = 3) := by
        by_cases hi : i.val = 8
        · have hj : j.val < 8 := by have := fun h : i.val = j.val => hij (Fin.ext h); omega
          have := hsb ⟨j, hj⟩
          rw [ite_eq_left hi]; simp only at this; rw [this, hi]
        · have hj : j.val = 8 := by omega
          have hi' : i.val < 8 := by omega
          have := hsb ⟨i, hi'⟩
          rw [ite_eq_right hi]; simp only at this; rw [this, decide_eq_decide]
          have h6 := hmis i j hij
          have h7 := hmis j i hij.symm
          rw [hj] at h6 h7
          rw [hj]
          exact ⟨h7, h6⟩
      rw [hb] at p2
      by_cases h4 : sl i j = 3
      · simp only [h4, decide_true, if_true] at p2
        exact ⟨Or.inr (by rw [p2, h4]), fun _ => p3 p2⟩
      · simp only [h4, decide_false, Bool.false_eq_true, if_false] at p2
        exact ⟨Or.inl p2, fun h => absurd h h4⟩
  refine K s hs sl hR ?_ ?_
  · intro i j hi hj hij h
    exact (hM ⟨i, hi⟩ ⟨j, hj⟩ fun h => hij (congrArg Fin.val h)).2 h
  · intro i j hi hj hij
    exact (hM ⟨i, hi⟩ ⟨j, hj⟩ fun h => hij (congrArg Fin.val h)).1

end AlmostAllContacts
