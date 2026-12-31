import AlmostAllContacts.SevenList

/-!
# An eighth base (057f, section 4)

`SevenTable`: seven bases with exactly one missing contact have one of the nine tables of `sev`.  `EighthExcluded`: none of them can be
extended by a base that misses at most two contacts.  Together: the four graphs of missing contacts on eight bases do not occur.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open TwoMoreLines (DisjointBases contacts ContactBound)

namespace AlmostAllContacts

/-- The table `R` of seven bases with base 7, which has no contact with the bases in the set `s`. -/
def e8 (R s : ℕ) : ℕ := (List.range 7).foldl (fun x k => if s.testBit k then put (put x k 7 4) 7 k 4 else x) R
/-- Its pairs without contact. -/
def e8H (R s : ℕ) : ℕ :=
  (List.range 8).foldl (fun x i => (List.range 8).foldl (fun x j => if i ≠ j ∧ dg (e8 R s) i j = 4 then put x i j 4 else x) x) 0

/-- The sets of at most two of the bases 0, …, 6. -/
def masks7 : List ℕ := (List.range 128).filter fun s => ((List.range 7).filter fun k => s.testBit k).length ≤ 2

theorem e8_ok : ∀ R ∈ sev, ∀ s ∈ masks7, ∀ i : Fin 8, ∀ j : Fin 8, i ≠ j →
    ((i.val < 7 ∧ j.val < 7) → dg (e8 R s) i j = dg R i j) ∧
    (¬(i.val < 7 ∧ j.val < 7) → dg (e8 R s) i j = if (if i.val = 7 then s.testBit j else s.testBit i) then 4 else 0) ∧
    (dg (e8 R s) i j = 4 → dg (e8H R s) i j = 4) := by decide +kernel

theorem sev_full : ∀ R ∈ sev, ∀ i : Fin 7, ∀ j : Fin 7, i ≠ j → dg R i j ≠ 0 := by decide +kernel

theorem mask7_ex (b : Fin 7 → Bool) (h : ((univ : Finset (Fin 7)).filter fun k => b k = true).card ≤ 2) :
    ∃ s ∈ masks7, ∀ k : Fin 7, s.testBit k = b k := by
  revert b; decide +kernel

/-- What the trees of the tables `Seven1` to `Seven14` show (`Full.lean`). -/
def SevenTable : Prop := Bad X7 7 H7 H7
/-- What the trees of the tables `Eighth1` to `Eighth5` show (`Full.lean`). -/
def EighthExcluded : Prop := ∀ R ∈ sev, ∀ s ∈ masks7, Bad (Real' 8) 8 (e8H R s) (e8 R s)

/-- **Seven bases with exactly the pair 5, 6 without contact have one of the nine tables**, up to the order of the bases and of their rays. -/
theorem seven_table (S : SevenTable) {sl : ℕ → ℕ → ℕ} (hR : Real' 7 sl) (h : ∀ i j, i < 7 → j < 7 → i ≠ j → (sl i j = 3 ↔ dg H7 i j = 4)) :
    ∃ R ∈ sev, ∃ (σ : ℕ → ℕ) (τ : ℕ → Equiv.Perm (Fin 3)), (∀ i, i < 7 → σ i < 7) ∧ (∀ i j, i < 7 → j < 7 → σ i = σ j → i = j) ∧
      Ext 7 R (rel σ τ sl) := by
  by_contra hn
  push Not at hn
  refine S sl ⟨hR, fun R hR' σ τ h1 h2 => hn R hR' σ τ h1 h2⟩ (fun i j hi hj hij => (h i j hi hj hij).1) fun i j hi hj hij => ?_
  have h0 : ∀ i : Fin 7, ∀ j : Fin 7, i ≠ j → dg H7 i j = 0 ∨ dg H7 i j = 4 := by decide +kernel
  rcases h0 ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e)) with h1 | h1
  · exact Or.inl h1
  · right; simp only at h1; rw [h1, (h i j hi hj hij).2 h1]

/-- The order `σ` of the eight bases puts the graph `H` in the right form: only the pair 5, 6 among the first seven, and at most two for the last. -/
def orderOK (H : List (ℕ × ℕ)) (σ : List ℕ) : Bool :=
  decide (∀ i : Fin 8, σ.getD i 0 < 8) && decide (∀ i j : Fin 8, i ≠ j → σ.getD i 0 ≠ σ.getD j 0) &&
    decide (∀ i j : Fin 7, i ≠ j → (InList H (σ.getD i 0) (σ.getD j 0) ↔ dg H7 i j = 4)) &&
    decide (((univ : Finset (Fin 7)).filter fun k : Fin 7 => InList H (σ.getD 7 0) (σ.getD k.val 0)).card ≤ 2)

/-- **The eighth base**: a graph of missing contacts that has an edge left after a base with at most two of them is taken away. -/
theorem noFamily_eight (S : SevenTable) (K : EighthExcluded) {H : List (ℕ × ℕ)} {o : List ℕ} (hk : orderOK H o = true) : NoFamily 8 H := by
  classical
  intro e he hH
  simp only [orderOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  obtain ⟨t, hR, ht, -⟩ := real_of_bases e he
  have k1' : ∀ i, i < 8 → o.getD i 0 < 8 := fun i hi => k1 ⟨i, hi⟩
  have k2' : ∀ i j, i < 8 → j < 8 → i ≠ j → o.getD i 0 ≠ o.getD j 0 := fun i j hi hj hij => k2 ⟨i, hi⟩ ⟨j, hj⟩ fun e => hij (congrArg Fin.val e)
  have hR1 := hR.rel (m := 8) (fun i => o.getD i 0) (fun _ => 1) k1' fun i j hi hj e => by_contra fun hij => k2' i j hi hj hij e
  -- the pairs without contact in the new order
  have hmiss : ∀ i j, i < 8 → j < 8 → i ≠ j → (rel (fun i => o.getD i 0) (fun _ => 1) t i j = 3 ↔ InList H (o.getD i 0) (o.getD j 0)) := by
    intro i j hi hj hij
    have h1 := k2' i j hi hj hij
    have h2 : (⟨_, k1' i hi⟩ : Fin 8) ≠ ⟨_, k1' j hj⟩ := fun e => h1 (congrArg Fin.val e)
    show ps 1 _ = 3 ↔ _
    rw [ps_one (hR.le (k1' i hi) (k1' j hj) h1)]
    exact (ht _ _ h2).trans (hH _ _ h2)
  generalize rel (fun i => o.getD i 0) (fun _ => 1) t = sl at hR1 hmiss
  -- the first seven
  have hR7 : Real' 7 sl := by
    have h1 := hR1.rel (m := 7) id (fun _ => 1) (fun i hi => by simp only [id]; omega) fun _ _ _ _ h => h
    obtain ⟨B, hB⟩ := h1
    have hsl : ∀ i j, i < 7 → j < 7 → i ≠ j → rel id (fun _ => 1) sl i j = sl i j := fun i j hi hj hij => ps_one (hR1.le (i := i) (j := j) (by omega) (by omega) hij)
    refine ⟨B, hB.base, hB.apart, hB.nomix, fun i j hi hj hij a b => ?_, fun i j hi hj hij => ?_, fun i j hi hj hij => ?_⟩
    · rw [← hsl i j hi hj hij, ← hsl j i hj hi hij.symm]; exact hB.con i j hi hj hij a b
    · rw [← hsl i j hi hj hij]; exact hB.le i j hi hj hij
    · rw [← hsl i j hi hj hij, ← hsl j i hj hi hij.symm]; exact hB.mis i j hi hj hij
  obtain ⟨R, hRs, σ, τ, s1, s2, hE⟩ := seven_table S hR7 fun i j hi hj hij =>
    (hmiss i j (by omega) (by omega) hij).trans (k3 ⟨i, hi⟩ ⟨j, hj⟩ fun e => hij (congrArg Fin.val e))
  -- the eight bases, the first seven as in the table
  let σ' : ℕ → ℕ := fun i => if i < 7 then σ i else 7
  let τ' : ℕ → Equiv.Perm (Fin 3) := fun i => if i < 7 then τ i else 1
  have p1 : ∀ i, i < 7 → σ' i = σ i := fun i hi => by simp only [σ', hi, if_true]
  have p2 : σ' 7 = 7 := by simp [σ']
  have hR2 : Real' 8 (rel σ' τ' sl) := by
    refine hR1.rel σ' τ' (fun i hi => ?_) fun i j hi hj h => ?_
    · by_cases h : i < 7
      · rw [p1 i h]; have := s1 i h; omega
      · simp only [σ', h, if_false]; norm_num
    · by_cases h1 : i < 7 <;> by_cases h2 : j < 7
      · rw [p1 i h1, p1 j h2] at h; exact s2 i j h1 h2 h
      · have : j = 7 := by omega
        subst this; rw [p1 i h1, p2] at h; have := s1 i h1; omega
      · have : i = 7 := by omega
        subst this; rw [p1 j h2, p2] at h; have := s1 j h2; omega
      · omega
  have h7 : ∀ i j, i < 7 → j < 7 → rel σ' τ' sl i j = rel σ τ sl i j := by
    intro i j hi hj
    show ps (τ' i) (sl (σ' i) (σ' j)) = ps (τ i) (sl (σ i) (σ j))
    rw [p1 i hi, p1 j hj]; simp only [τ', hi, if_true]
  have hcount : ((univ : Finset (Fin 7)).filter fun k : Fin 7 => decide (rel σ' τ' sl 7 k.val = 3) = true).card ≤ 2 := by
    refine le_trans ?_ k4
    refine card_le_card_of_injOn (fun k => ⟨σ k, s1 k k.2⟩) ?_ ?_
    · intro k hk
      simp only [coe_filter, mem_univ, true_and, decide_eq_true_eq, Set.mem_ofPred_eq] at hk ⊢
      have h3 : ps (τ' 7) (sl (σ' 7) (σ' k)) = 3 := hk
      have h4 := ps_three h3
      rw [p2, p1 k k.2] at h4
      have h5 := s1 k k.2
      have h6 := hR1.le (i := 7) (j := σ k) (by norm_num) (by omega) (by omega)
      exact (hmiss 7 (σ k) (by norm_num) (by omega) (by omega)).1 (by omega)
    · intro k _ l _ h
      exact Fin.ext (s2 k l k.2 l.2 (congrArg Fin.val h))
  obtain ⟨s, hs, hsb⟩ := mask7_ex _ hcount
  have hM : ∀ i j : Fin 8, i ≠ j → (dg (e8 R s) i j = 0 ∨ dg (e8 R s) i j = rel σ' τ' sl i j + 1) ∧
      (rel σ' τ' sl i j = 3 → dg (e8H R s) i j = 4) := by
    intro i j hij
    obtain ⟨q1, q2, q3⟩ := e8_ok R hRs s hs i j hij
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases h : i.val < 7 ∧ j.val < 7
    · have h8 := (hE i j h.1 h.2 hij').resolve_left (sev_full R hRs ⟨i, h.1⟩ ⟨j, h.2⟩ fun e => hij' (by simpa using congrArg Fin.val e))
      rw [← h7 i j h.1 h.2] at h8
      rw [q1 h] at q3 ⊢
      exact ⟨Or.inr h8, fun h9 => q3 (by rw [h8, h9])⟩
    · have q2 := q2 h
      have hb : (if i.val = 7 then s.testBit j else s.testBit i) = decide (rel σ' τ' sl i j = 3) := by
        by_cases hi : i.val = 7
        · have := hsb ⟨j, by omega⟩
          rw [ite_eq_left hi]; simp only at this; rw [this, hi]
        · have hj : j.val = 7 := by omega
          have := hsb ⟨i, by omega⟩
          rw [ite_eq_right hi]; simp only at this; rw [this, decide_eq_decide, hj]
          exact ⟨hR2.mis (by norm_num) (by omega) (by omega), hR2.mis (by omega) (by norm_num) (by omega)⟩
      rw [hb] at q2
      by_cases h4 : rel σ' τ' sl i j = 3
      · simp only [h4, decide_true, if_true] at q2
        exact ⟨Or.inr (by rw [q2, h4]), fun _ => q3 q2⟩
      · simp only [h4, decide_false, Bool.false_eq_true, if_false] at q2
        exact ⟨Or.inl q2, fun h => absurd h h4⟩
  exact K R hRs s hs _ hR2 (fun i j hi hj hij => (hM ⟨i, hi⟩ ⟨j, hj⟩ fun h => hij (congrArg Fin.val h)).2)
    fun i j hi hj hij => (hM ⟨i, hi⟩ ⟨j, hj⟩ fun h => hij (congrArg Fin.val h)).1

/-! ### The four graphs -/

variable (S : SevenTable) (K : EighthExcluded)
include S K

theorem no_twoOfEight : NoFamily 8 twoOfEight := noFamily_eight S K (o := [0, 4, 5, 6, 7, 2, 3, 1]) (by decide +kernel)
theorem no_pathAndEdge : NoFamily 8 pathAndEdge := noFamily_eight S K (o := [0, 2, 5, 6, 7, 3, 4, 1]) (by decide +kernel)
theorem no_path4 : NoFamily 8 path4 := noFamily_eight S K (o := [0, 4, 5, 6, 7, 2, 3, 1]) (by decide +kernel)
theorem no_triangle : NoFamily 8 triangle := noFamily_eight S K (o := [3, 4, 5, 6, 7, 0, 2, 1]) (by decide +kernel)

end AlmostAllContacts
