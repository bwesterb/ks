import SevenFrames.Frames
import SevenFrames.Orders

/-!
# Normal forms: the order of the bases and of the rays

`NoCases` collects what the search proves; it is an argument here and is discharged in `Main.lean`.
-/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace SevenFrames

/-! ### All bases disjoint -/

/-- What the search proves. -/
structure NoCases : Prop where
  A : ∀ c ∈ rowsA, Empty' c.1
  B : Empty' B00 ∧ Empty' B01 ∧ Empty' B02 ∧ Empty' B10 ∧ Empty' B11 ∧ Empty' B12 ∧ Empty' B20 ∧ Empty' B21 ∧ Empty' B22 ∧
    Empty' B30 ∧ Empty' B31 ∧ Empty' B32
  C : ∀ c ∈ casesC, Empty' c.1

/-- The number of contacts through slot `a` of base `i`. -/
def loadF (q : Fin 7 → Fin 7 → Fin 3) (i : Fin 7) (a : Fin 3) : ℕ := (Finset.univ.filter fun j => j ≠ i ∧ q i j = a).card

lemma f7_val (j : Fin 7) : f7 j.val = j := by revert j; decide
lemma val_f7 {i : ℕ} (h : i < 7) : (f7 i).val = i := Nat.mod_eq_of_lt h

lemma dj_all {P : Pat} (h : P.sh = false) {i j : ℕ} : P.dj i j = true ↔ i < 7 ∧ j < 7 ∧ i ≠ j := by
  rw [dj_iff, ← Bool.not_eq_true, sp_iff, h]; simp

/-- **The end of the disjoint case**: a normal row 0, a bound for all loads, facts that follow. -/
theorem finishD {P : Pat} (hP : Empty' P) (hsh : P.sh = false) {B : Fin 7 → Fin 3 → E} (hB : ∀ i, IsBase (B i))
    (hap : ∀ i j, i ≠ j → Apart (B i) (B j)) (hm : NoMixedTriple B)
    {q : Fin 7 → Fin 7 → Fin 3} (hq : IsSlots B q) (σ : Equiv.Perm (Fin 7)) (ρ : Equiv.Perm (Fin 3)) (r : Fin 6 → Fin 3)
    (hr : ∀ k : Fin 6, q (σ 0) (σ k.succ) = ρ (r k)) (hr0 : r 0 = 0) (hr2 : ∀ k, r k = 2 → ∃ h < k, r h = 1)
    (hl : ∀ i a, loadF q i a ≤ P.ml)
    (hf : ∀ τ : Fin 7 → Equiv.Perm (Fin 3), τ 0 = ρ → (∀ j, 0 < j → j < 7 → slots q σ τ j 0 = 0) →
      ∀ f ∈ P.facts, (slots q σ τ f.2.1 f.2.2.1 = f.2.2.2 ↔ f.1 = true)) : False := by
  have h1 : ∀ i : Fin 7, ∃ t : Equiv.Perm (Fin 3), (i = 0 → t = ρ) ∧
      t.symm (q (σ i) (σ (f7 (if i.val = 0 then 1 else 0)))) = 0 ∧
      ∀ j, j < 7 → j ≠ i.val → t.symm (q (σ i) (σ (f7 j))) = 2 → ∃ h < j, h ≠ i.val ∧ t.symm (q (σ i) (σ (f7 h))) = 1 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      refine ⟨ρ, fun _ => rfl, ?_, ?_⟩
      · have := hr 0
        rw [hr0] at this
        rw [Equiv.symm_apply_eq]; exact this
      · intro j hj hj0 h
        have hj0 : j ≠ 0 := hj0
        have e : ∀ k : Fin 6, f7 (k.val + 1) = k.succ := by decide
        have h2 : r ⟨j - 1, by omega⟩ = 2 := by
          rw [Equiv.symm_apply_eq] at h
          have h3 := hr ⟨j - 1, by omega⟩
          rw [← e] at h3
          simp only [show j - 1 + 1 = j by omega] at h3
          exact ρ.injective (h3.symm.trans h)
        obtain ⟨k, hk, hk1⟩ := hr2 _ h2
        refine ⟨k.val + 1, ?_, by simp, ?_⟩
        · have : k.val < j - 1 := hk
          omega
        · rw [e, Equiv.symm_apply_eq, hr, hk1]
    · obtain ⟨t, h1, h2⟩ := first_use (fun j => q (σ i) (σ (f7 j))) i.val
      exact ⟨t, fun h => absurd h hi, h1, h2⟩
  choose τ ht0 ht1 ht2 using h1
  have hv : ∀ i j : ℕ, slots q σ τ i j = ((τ (f7 i)).symm (q (σ (f7 i)) (σ (f7 j)))).val := fun _ _ => rfl
  have use0 : ∀ i, i < 7 → slots q σ τ i (if i = 0 then 1 else 0) = 0 := by
    intro i hi
    have := ht1 (f7 i)
    rw [val_f7 hi] at this
    rw [hv, this]; rfl
  obtain ⟨G, hG⟩ := build P hB hm hq σ τ
    (by
      intro i j h
      obtain ⟨hi, hj, hij⟩ := (dj_all hsh).1 h
      refine hap _ _ fun e => hij ?_
      have := congrArg Fin.val (σ.injective e)
      rwa [val_f7 hi, val_f7 hj] at this)
    (by rw [hsh]; intro h; exact absurd h (by simp))
    (fun i hi _ => use0 i hi)
    (by
      intro i j hi hj hij _ h
      have h2 := ht2 (f7 i) j hj (by rw [val_f7 hi]; exact hij.symm) (Fin.ext h)
      obtain ⟨k, hk, hk1, hk2⟩ := h2
      rw [val_f7 hi] at hk1
      exact ⟨k, hk, hk1, by rw [hv, hk2]; rfl⟩)
    (hf τ (ht0 0 rfl) (fun j hj hj7 => by have := use0 j hj7; rwa [ite_eq_right (by omega)] at this))
    (by
      intro i a L hi hL hL7 hlen
      by_contra hn
      push Not at hn
      have ha : a < 3 := by
        rcases L with _ | ⟨j, L⟩
        · simp at hlen
        · rw [← hn j (by simp)]; exact Fin.isLt _
      have hsub : (L.toFinset.image fun j => σ (f7 j)) ⊆
          Finset.univ.filter fun j => j ≠ σ (f7 i) ∧ q (σ (f7 i)) j = τ (f7 i) (f3 a) := by
        intro x hx
        simp only [Finset.mem_image, List.mem_toFinset] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun e => (hL7 j hj).2 ?_, (slots_eq ha).1 (hn j hj)⟩
        have := congrArg Fin.val (σ.injective e)
        rwa [val_f7 (hL7 j hj).1, val_f7 hi] at this
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hL] at h3
      · have := hl (σ (f7 i)) (τ (f7 i) (f3 a))
        unfold loadF at this
        omega
      · intro x hx y hy e
        simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hx hy
        have := congrArg Fin.val (σ.injective e)
        rwa [val_f7 (hL7 x hx).1, val_f7 (hL7 y hy).1] at this)
    (by unfold XC; rw [hsh]; intro t ht; simp at ht)
  exact hP G _ hG

/-- **Seven disjoint bases.** -/
theorem seven_apart (hN : NoCases) : SevenApartTheorem := by
  intro B hB hap hcon hm
  obtain ⟨q, hq⟩ := slots_exist hB (fun i j h => hcon i j (by
    rintro rfl; exact h 0 0 ⟨1, (one_smul _ _).symm⟩))
  obtain ⟨⟨i₀, a₀⟩, hmax⟩ := Finite.exists_max fun p : Fin 7 × Fin 3 => loadF q p.1 p.2
  have hmax : ∀ i a, loadF q i a ≤ loadF q i₀ a₀ := fun i a => hmax (i, a)
  -- the row of the base with the largest load
  obtain ⟨π, ρ, r, hr, hrow⟩ := row_exists fun k => q i₀ (Equiv.swap 0 i₀ k.succ)
  let σ : Equiv.Perm (Fin 7) := Equiv.Perm.decomposeFin.symm (i₀, π)
  have s0 : σ 0 = i₀ := Equiv.Perm.decomposeFin_symm_apply_zero _ _
  have s1 : ∀ k : Fin 6, σ k.succ = Equiv.swap 0 i₀ (π k).succ := fun k => Equiv.Perm.decomposeFin_symm_apply_succ _ _ _
  have hσ : ∀ k : Fin 6, q (σ 0) (σ k.succ) = ρ (r k) := fun k => by rw [s0, s1]; exact hrow k
  have hload : ∀ a, loadF q i₀ (ρ a) = cnt r a := by
    intro a
    unfold loadF cnt
    symm
    apply Finset.card_bij (fun k _ => σ k.succ)
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [← s0]; exact fun h => Fin.succ_ne_zero k (σ.injective h)
      · rw [← s0, hσ, hk.2]
    · intro k _ l _ h; exact Fin.succ_injective _ (σ.injective h)
    · intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨k, rfl⟩ := σ.surjective j
      have hk : k ≠ 0 := by rintro rfl; exact hj.2.1 s0
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hk
      refine ⟨k, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ρ.injective ?_⟩
      rw [← hσ, s0]; exact hj.2.2
  have hbound : ∀ c, (∀ a, cnt r a ≤ c) → ∀ i a, loadF q i a ≤ c := by
    intro c hc i a
    refine (hmax i a).trans ?_
    have := hload (ρ.symm a₀)
    rw [Equiv.apply_symm_apply] at this
    rw [this]; exact hc _
  have e7 : ∀ k : Fin 6, f7 (k.val + 1) = k.succ := by decide
  rcases List.mem_cons.1 hr with rfl | hr
  · -- the row 0 0 0 1 1 2
    let e : Fin 7 → Bool := fun j => decide (q (σ j) (σ 6) = q (σ j) (σ 0))
    obtain ⟨g', n, m, hnm⟩ := flags_exist e
    obtain ⟨g0, g6, gk⟩ := permsB_row g'
    let g := permsB g'
    have hσ' : ∀ k : Fin 6, q ((g.trans σ) 0) ((g.trans σ) k.succ) = ρ (rowB k) := by
      intro k
      obtain ⟨l, h1, h2⟩ := gk k
      rw [Equiv.trans_apply, Equiv.trans_apply, g0, h1, hσ, h2]
    have main : ∀ P : Pat, Empty' P → P.sh = false → P.ml = 3 →
        (∀ f ∈ P.facts, (f.1 = true ∧ f.2.1 = 0 ∧ ∃ k : Fin 6, f.2.2.1 = k.val + 1 ∧ f.2.2.2 = (rowB k).val) ∨
          ∃ j : Fin 7, j ≠ 0 ∧ j ≠ 6 ∧ f.2.1 = j.val ∧ f.2.2.1 = 6 ∧ f.2.2.2 = 0 ∧ f.1 = flagB n m j) → False := by
      intro P hP hsh hml hf
      refine finishD hP hsh hB hap hm hq (g.trans σ) ρ rowB hσ' (by decide) (by decide)
        (by rw [hml]; exact hbound 3 (by decide)) ?_
      intro τ hτ hz f hfm
      rcases hf f hfm with ⟨h1, h2, k, h3, h4⟩ | ⟨j, j0, j6, h1, h2, h3, h4⟩
      · rw [h1, h2, h3, h4]
        simp only [iff_true]
        rw [slots_eq (Fin.isLt _), f3_val, e7]
        show q ((g.trans σ) 0) _ = τ 0 _
        rw [hτ, hσ']
      · rw [h1, h2, h3, h4, ← hnm j j0 j6]
        have := hz j.val (Nat.pos_of_ne_zero fun h => j0 (Fin.ext h)) j.isLt
        rw [slots_eq (by norm_num), f7_val] at this ⊢
        rw [← this]
        show _ ↔ decide _ = true
        rw [decide_eq_true_iff]
        show q (σ (g j)) (σ (g 6)) = q (σ (g j)) (σ (g 0)) ↔ _
        rw [g0, g6]
    obtain ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22, b30, b31, b32⟩ := hN.B
    clear hnm
    fin_cases n <;> fin_cases m
    · exact main _ b00 rfl rfl (by decide)
    · exact main _ b01 rfl rfl (by decide)
    · exact main _ b02 rfl rfl (by decide)
    · exact main _ b10 rfl rfl (by decide)
    · exact main _ b11 rfl rfl (by decide)
    · exact main _ b12 rfl rfl (by decide)
    · exact main _ b20 rfl rfl (by decide)
    · exact main _ b21 rfl rfl (by decide)
    · exact main _ b22 rfl rfl (by decide)
    · exact main _ b30 rfl rfl (by decide)
    · exact main _ b31 rfl rfl (by decide)
    · exact main _ b32 rfl rfl (by decide)
  · obtain ⟨⟨P, r'⟩, hc, rfl⟩ := List.mem_map.1 hr
    have hP := hN.A _ hc
    have hall : ∀ c ∈ rowsA, c.1.sh = false ∧ (∀ a, cnt c.2 a ≤ c.1.ml) ∧ c.2 0 = 0 ∧ (∀ k, c.2 k = 2 → ∃ h < k, c.2 h = 1) ∧
        ∀ f ∈ c.1.facts, f.1 = true ∧ f.2.1 = 0 ∧ ∃ k : Fin 6, f.2.2.1 = k.val + 1 ∧ f.2.2.2 = (c.2 k).val := by
      decide +kernel
    obtain ⟨h1, h2, h3, h4, h5⟩ := hall _ hc
    refine finishD hP h1 hB hap hm hq σ ρ r' hσ h3 h4 (hbound _ h2) ?_
    intro τ hτ _ f hf
    obtain ⟨h1, h2, k, h3, h4⟩ := h5 f hf
    rw [h1, h2, h3, h4]
    simp only [iff_true]
    rw [slots_eq (Fin.isLt _), f3_val, e7]
    show q (σ 0) _ = τ 0 _
    rw [hτ, hσ]

/-! ### One pair of bases with a common ray -/

lemma dj_sh {P : Pat} (h : P.sh = true) {i j : ℕ} : P.dj i j = true ↔
    i < 7 ∧ j < 7 ∧ i ≠ j ∧ ¬(i = 5 ∧ j = 6) ∧ ¬(i = 6 ∧ j = 5) := by
  rw [dj_iff, ← Bool.not_eq_true, sp_iff, h]; simp only [true_and, not_or]

/-- If the slots are one of the 24 tables, the pattern is the displayed one. -/
theorem displayed_of_tab {B : Fin 7 → Fin 3 → E} (hB : ∀ i, IsBase (B i)) {q : Fin 7 → Fin 7 → Fin 3} (hq : IsSlots B q)
    (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Equiv.Perm (Fin 3))
    (hap : ∀ i j : Fin 7, i ≠ j → ¬(i = 5 ∧ j = 6) → ¬(i = 6 ∧ j = 5) → Apart (B (σ i)) (B (σ j)))
    (hs : OnRay (B (σ 5) (τ 5 0)) (B (σ 6) (τ 6 0))) {t : ℕ} (ht : t ∈ shownTabs)
    (h : ∀ i j : Fin 7, i ≠ j → ¬(i = 5 ∧ j = 6) → ¬(i = 6 ∧ j = 5) → slots q σ τ i j = tab t i j) : Displayed B := by
  have key : ∀ t ∈ shownTabs, ∃ c ∈ shownCert, c.1 = t ∧ Function.Injective c.2.1 ∧ (∀ i, Function.Injective (c.2.2 i)) ∧
      ((c.2.1 5 = 5 ∧ c.2.1 6 = 6) ∨ (c.2.1 5 = 6 ∧ c.2.1 6 = 5)) ∧ c.2.2 5 0 = 0 ∧ c.2.2 6 0 = 0 ∧
      ∀ i j : Fin 7, i ≠ j → ¬(i = 5 ∧ j = 6) → ¬(i = 6 ∧ j = 5) → tab t (c.2.1 i) (c.2.1 j) = (c.2.2 i (shown i j)).val := by
    decide +kernel
  obtain ⟨⟨t', s, u⟩, -, rfl, hsi, hui, h56, h5, h6, hc⟩ := key t ht
  simp only at hsi hui h56 h5 h6 hc h
  let σ' : Equiv.Perm (Fin 7) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hsi)
  let u' : Fin 7 → Equiv.Perm (Fin 3) := fun i => Equiv.ofBijective (u i) (Finite.injective_iff_bijective.1 (hui i))
  refine ⟨σ'.trans σ, fun i => (u' i).trans (τ (s i)), ?_, ?_⟩
  · show OnRay (B (σ (s 5)) (τ (s 5) (u 5 0))) (B (σ (s 6)) (τ (s 6) (u 6 0)))
    rw [h5, h6]
    rcases h56 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hs
    · exact hs.symm ((hB _).ne_zero _)
  · intro i j hij h1 h2
    show ⟪B (σ (s i)) (τ (s i) (u i (shown i j))), B (σ (s j)) (τ (s j) (u j (shown j i)))⟫_ℝ = 0
    have n1 : s i ≠ s j := fun e => hij (hsi e)
    have n2 : ¬(s i = 5 ∧ s j = 6) ∧ ¬(s i = 6 ∧ s j = 5) := by
      rcases h56 with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · refine ⟨fun h => h1 ⟨hsi (h.1.trans a1.symm), hsi (h.2.trans a2.symm)⟩,
          fun h => h2 ⟨hsi (h.1.trans a2.symm), hsi (h.2.trans a1.symm)⟩⟩
      · refine ⟨fun h => h2 ⟨hsi (h.1.trans a2.symm), hsi (h.2.trans a1.symm)⟩,
          fun h => h1 ⟨hsi (h.1.trans a1.symm), hsi (h.2.trans a2.symm)⟩⟩
    rw [hq _ _ (hap _ _ n1 n2.1 n2.2)]
    have g1 := h (s i) (s j) n1 n2.1 n2.2
    have g2 := h (s j) (s i) (Ne.symm n1) (fun h => n2.2 ⟨h.2, h.1⟩) (fun h => n2.1 ⟨h.2, h.1⟩)
    rw [hc i j hij h1 h2, slots_eq (Fin.isLt _), f3_val, f7_val, f7_val] at g1
    rw [hc j i (Ne.symm hij) (fun h => h2 ⟨h.2, h.1⟩) (fun h => h1 ⟨h.2, h.1⟩), slots_eq (Fin.isLt _), f3_val, f7_val, f7_val] at g2
    exact ⟨g1, g2⟩

/-- **The end of the case with a sharing pair.** -/
theorem finishS {P : Pat} {row : Fin 5 → Fin 3 × Fin 3} (hc : (P, row) ∈ casesC) (hP : Empty' P)
    {B : Fin 7 → Fin 3 → E} (hB : ∀ i, IsBase (B i)) (hm : NoMixedTriple B)
    {q : Fin 7 → Fin 7 → Fin 3} (hq : IsSlots B q) (σ : Equiv.Perm (Fin 7)) (t5 t6 : Equiv.Perm (Fin 3))
    (hap : ∀ i j : Fin 7, i ≠ j → ¬(i = 5 ∧ j = 6) → ¬(i = 6 ∧ j = 5) → Apart (B (σ i)) (B (σ j)))
    (hs : OnRay (B (σ 5) (t5 0)) (B (σ 6) (t6 0))) (hne : ¬SameBase (B (σ 5)) (B (σ 6)))
    (h5 : ∀ k : Fin 5, q (σ 5) (σ (k.castLE (by norm_num))) = t5 (row k).1)
    (h6 : ∀ k : Fin 5, q (σ 6) (σ (k.castLE (by norm_num))) = t6 (row k).2) : Displayed B := by
  by_contra hD
  have hall : ∀ c ∈ casesC, c.1.sh = true ∧ c.1.ml = 7 ∧ ∀ f ∈ c.1.facts, f.1 = true ∧
      ((f.2.1 = 5 ∧ ∃ k : Fin 5, f.2.2.1 = k.val ∧ f.2.2.2 = (c.2 k).1.val) ∨
        (f.2.1 = 6 ∧ ∃ k : Fin 5, f.2.2.1 = k.val ∧ f.2.2.2 = (c.2 k).2.val)) := by decide +kernel
  obtain ⟨hsh, hml, hf⟩ := hall _ hc
  simp only at hsh hml hf
  have h1 : ∀ i : Fin 7, ∃ t : Equiv.Perm (Fin 3), (i = 5 → t = t5) ∧ (i = 6 → t = t6) ∧ (i.val < 5 →
      t.symm (q (σ i) (σ (f7 (if i.val = 0 then 1 else 0)))) = 0 ∧
      ∀ j, j < 7 → j ≠ i.val → t.symm (q (σ i) (σ (f7 j))) = 2 → ∃ h < j, h ≠ i.val ∧ t.symm (q (σ i) (σ (f7 h))) = 1) := by
    intro i
    by_cases h5 : i = 5
    · subst h5; exact ⟨t5, fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    by_cases h6 : i = 6
    · subst h6; exact ⟨t6, fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide)⟩
    obtain ⟨t, h1, h2⟩ := first_use (fun j => q (σ i) (σ (f7 j))) i.val
    exact ⟨t, fun h => absurd h h5, fun h => absurd h h6, fun _ => ⟨h1, h2⟩⟩
  choose τ ht5 ht6 ht using h1
  have ht5 := ht5 5 rfl
  have ht6 := ht6 6 rfl
  have hv : ∀ i j : ℕ, slots q σ τ i j = ((τ (f7 i)).symm (q (σ (f7 i)) (σ (f7 j)))).val := fun _ _ => rfl
  have hk : ∀ k : Fin 5, f7 k.val = k.castLE (by norm_num) := by decide
  obtain ⟨G, hG⟩ := build P hB hm hq σ τ
    (by
      intro i j h
      obtain ⟨hi, hj, hij, h1, h2⟩ := (dj_sh hsh).1 h
      have e : ∀ {i : ℕ} (_ : i < 7) (k : Fin 7), f7 i = k → i = k.val := fun hi k h => by rw [← h, val_f7 hi]
      exact hap _ _ (fun h => hij (by rw [e hi _ h, val_f7 hj]))
        (fun h => h1 ⟨e hi _ h.1, e hj _ h.2⟩) (fun h => h2 ⟨e hi _ h.1, e hj _ h.2⟩))
    (fun _ => ⟨by rw [ht5, ht6]; exact hs, hne⟩)
    (by
      intro i hi h
      have := (ht (f7 i) (by rw [val_f7 hi]; exact h hsh)).1
      rw [val_f7 hi] at this
      rw [hv, this]; rfl)
    (by
      intro i j hi hj hij h h'
      have h2 := (ht (f7 i) (by rw [val_f7 hi]; exact h hsh)).2 j hj (by rw [val_f7 hi]; exact hij.symm) (Fin.ext h')
      obtain ⟨k, hk, hk1, hk2⟩ := h2
      rw [val_f7 hi] at hk1
      exact ⟨k, hk, hk1, by rw [hv, hk2]; rfl⟩)
    (by
      intro f hfm
      obtain ⟨h1, h2⟩ := hf f hfm
      rw [h1]
      simp only [iff_true]
      rcases h2 with ⟨h2, k, h3, h4⟩ | ⟨h2, k, h3, h4⟩
      · rw [h2, h3, h4, slots_eq (Fin.isLt _), f3_val, hk]
        show q (σ 5) _ = τ 5 _
        rw [ht5, h5]
      · rw [h2, h3, h4, slots_eq (Fin.isLt _), f3_val, hk]
        show q (σ 6) _ = τ 6 _
        rw [ht6, h6])
    (by
      intro i a L hi hL hL7 hlen
      exfalso
      have h1 : L.toFinset ⊆ Finset.range 7 := fun x hx => Finset.mem_range.2 (hL7 x (List.mem_toFinset.1 hx)).1
      have h2 := Finset.card_le_card h1
      rw [List.toFinset_card_of_nodup hL, Finset.card_range] at h2
      omega)
    (by
      intro t ht h
      unfold XC at ht
      rw [hsh] at ht
      refine hD (displayed_of_tab hB hq σ τ hap (by rw [ht5, ht6]; exact hs) ht fun i j hij h1 h2 => h i j ?_)
      rw [dj_sh hsh]
      refine ⟨i.isLt, j.isLt, fun h => hij (Fin.ext h), fun h => h1 ⟨Fin.ext h.1, Fin.ext h.2⟩, fun h => h2 ⟨Fin.ext h.1, Fin.ext h.2⟩⟩)
  exact hP G _ hG

/-- **Seven bases, one pair with a common ray.** -/
theorem seven_one_pair (hN : NoCases) : SevenOnePairTheorem := by
  intro B i₀ j₀ hB hij hsh hne hcon hm
  have hself : ∀ i, ¬Apart (B i) (B i) := fun i h => h 0 0 ⟨1, (one_smul _ _).symm⟩
  have hsym : ∀ {i j}, Apart (B i) (B j) → Apart (B j) (B i) := fun h => h.symm (hB _)
  obtain ⟨q, hq⟩ := slots_exist hB (fun i j h => by
    refine (hcon i j ?_ ?_ ?_).2
    · rintro rfl; exact hself i h
    · rintro ⟨rfl, rfl⟩; exact hsh h
    · rintro ⟨rfl, rfl⟩; exact hsh (hsym h))
  -- the shared ray
  obtain ⟨a, b, hab⟩ : ∃ a b, OnRay (B i₀ a) (B j₀ b) := by
    unfold Apart at hsh; push Not at hsh; exact hsh
  -- the pair becomes 5, 6
  let k₀ := Equiv.swap 5 i₀ j₀
  have hk5 : k₀ ≠ 5 := by
    intro h
    have := congrArg (Equiv.swap 5 i₀) h
    simp only [k₀, Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    exact hij this.symm
  let σ₁ : Equiv.Perm (Fin 7) := (Equiv.swap 6 k₀).trans (Equiv.swap 5 i₀)
  have s5 : σ₁ 5 = i₀ := by
    show Equiv.swap 5 i₀ (Equiv.swap 6 k₀ 5) = i₀
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hk5), Equiv.swap_apply_left]
  have s6 : σ₁ 6 = j₀ := by
    show Equiv.swap 5 i₀ (Equiv.swap 6 k₀ 6) = j₀
    rw [Equiv.swap_apply_left]; simp only [k₀, Equiv.swap_apply_self]
  have cast : ∀ k : Fin 5, (k.castLE (by norm_num) : Fin 7) ≠ 5 ∧ (k.castLE (by norm_num) : Fin 7) ≠ 6 := by decide
  let α : Equiv.Perm (Fin 3) := Equiv.swap 0 a
  let β : Equiv.Perm (Fin 3) := Equiv.swap 0 b
  have hα : α 0 = a := Equiv.swap_apply_left _ _
  have hβ : β 0 = b := Equiv.swap_apply_left _ _
  have hapk : ∀ k : Fin 5, Apart (B (σ₁ (k.castLE (by norm_num)))) (B i₀) ∧ Apart (B (σ₁ (k.castLE (by norm_num)))) (B j₀) := by
    intro k
    have n1 : σ₁ (k.castLE (by norm_num)) ≠ i₀ := by rw [← s5]; exact fun h => (cast k).1 (σ₁.injective h)
    have n2 : σ₁ (k.castLE (by norm_num)) ≠ j₀ := by rw [← s6]; exact fun h => (cast k).2 (σ₁.injective h)
    exact ⟨(hcon _ _ n1 (fun h => n1 h.1) (fun h => n2 h.1)).1, (hcon _ _ n2 (fun h => n1 h.1) (fun h => n2 h.1)).1⟩
  let f : Fin 5 → Fin 3 × Fin 3 := fun k =>
    (α.symm (q i₀ (σ₁ (k.castLE (by norm_num)))), β.symm (q j₀ (σ₁ (k.castLE (by norm_num)))))
  have hf : ∀ k, (f k).1 = 0 ↔ (f k).2 = 0 := by
    intro k
    show α.symm _ = 0 ↔ β.symm _ = 0
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, hα, hβ]
    obtain ⟨h1, h2⟩ := hapk k
    exact (shared_equiv (hB i₀) (hB j₀) (hB _) hne h1 h2 hab ((hq _ _ h1 _ _).2 ⟨rfl, rfl⟩) ((hq _ _ h2 _ _).2 ⟨rfl, rfl⟩)).1
  obtain ⟨π, ⟨P, row⟩, hc, s, u, h⟩ := rowS_exists f hf
  have fix : ∀ s, fix0 s 0 = 0 := by decide
  -- the order of the five other bases
  let π' : Equiv.Perm (Fin 7) := Equiv.Perm.extendDomain π (p := fun j : Fin 7 => j.val < 5)
    ⟨fun k => ⟨k.castLE (by norm_num), k.isLt⟩, fun j => ⟨j.1.val, j.2⟩, fun k => rfl, fun j => rfl⟩
  have p1 : ∀ k : Fin 5, π' (k.castLE (by norm_num)) = (π k).castLE (by norm_num) := fun k =>
    Equiv.Perm.extendDomain_apply_image π _ k
  have p5 : π' 5 = 5 := Equiv.Perm.extendDomain_apply_not_subtype π _ (by decide)
  have p6 : π' 6 = 6 := Equiv.Perm.extendDomain_apply_not_subtype π _ (by decide)
  let σ := π'.trans σ₁
  have t5 : σ 5 = i₀ := by show σ₁ (π' 5) = _; rw [p5, s5]
  have t6 : σ 6 = j₀ := by show σ₁ (π' 6) = _; rw [p6, s6]
  have tk : ∀ k : Fin 5, σ (k.castLE (by norm_num)) = σ₁ ((π k).castLE (by norm_num)) := fun k => by
    show σ₁ (π' _) = _; rw [p1]
  have hap : ∀ i j : Fin 7, i ≠ j → ¬(i = 5 ∧ j = 6) → ¬(i = 6 ∧ j = 5) → Apart (B (σ i)) (B (σ j)) := by
    intro i j hij h1 h2
    refine (hcon _ _ (fun h => hij (σ.injective h)) ?_ ?_).1
    · rw [← t5, ← t6]; exact fun h => h1 ⟨σ.injective h.1, σ.injective h.2⟩
    · rw [← t5, ← t6]; exact fun h => h2 ⟨σ.injective h.1, σ.injective h.2⟩
  have f1 : ∀ k, q i₀ (σ (k.castLE (by norm_num))) = α (f (π k)).1 := fun k => by
    rw [tk]; exact (Equiv.apply_symm_apply _ _).symm
  have f2 : ∀ k, q j₀ (σ (k.castLE (by norm_num))) = β (f (π k)).2 := fun k => by
    rw [tk]; exact (Equiv.apply_symm_apply _ _).symm
  have hP := hN.C _ hc
  rcases h with h | h
  · refine finishS hc hP hB hm hq σ ((fix0 s).trans α) ((fix0 u).trans β) hap ?_ (by rw [t5, t6]; exact hne) ?_ ?_
    · show OnRay (B (σ 5) (α (fix0 s 0))) (B (σ 6) (β (fix0 u 0)))
      rw [fix s, fix u, hα, hβ, t5, t6]; exact hab
    · intro k; rw [t5, f1, h]; rfl
    · intro k; rw [t6, f2, h]; rfl
  · -- the pair in the other order
    let σ' := (Equiv.swap (5 : Fin 7) 6).trans σ
    have e : ∀ i, σ' i = σ (Equiv.swap (5 : Fin 7) 6 i) := fun _ => rfl
    have u5 : σ' 5 = j₀ := by rw [e, Equiv.swap_apply_left, t6]
    have u6 : σ' 6 = i₀ := by rw [e, Equiv.swap_apply_right, t5]
    have uk : ∀ k : Fin 5, σ' (k.castLE (by norm_num)) = σ (k.castLE (by norm_num)) := fun k => by
      rw [e, Equiv.swap_apply_of_ne_of_ne (cast k).1 (cast k).2]
    have sw : ∀ i j : Fin 7, i ≠ j → ¬(i = 5 ∧ j = 6) → ¬(i = 6 ∧ j = 5) → Equiv.swap (5 : Fin 7) 6 i ≠ Equiv.swap (5 : Fin 7) 6 j ∧
      ¬(Equiv.swap (5 : Fin 7) 6 i = 5 ∧ Equiv.swap (5 : Fin 7) 6 j = 6) ∧ ¬(Equiv.swap (5 : Fin 7) 6 i = 6 ∧ Equiv.swap (5 : Fin 7) 6 j = 5) := by
      decide
    refine finishS hc hP hB hm hq σ' ((fix0 u).trans β) ((fix0 s).trans α)
      (fun i j h1 h2 h3 => hap _ _ (sw i j h1 h2 h3).1 (sw i j h1 h2 h3).2.1 (sw i j h1 h2 h3).2.2) ?_ ?_ ?_ ?_
    · show OnRay (B (σ' 5) (β (fix0 u 0))) (B (σ' 6) (α (fix0 s 0)))
      rw [fix s, fix u, hα, hβ, u5, u6]; exact hab.symm ((hB _).ne_zero _)
    · rw [u5, u6]
      intro h'
      refine hne fun x => ?_
      -- three different rays of `j₀` lie on rays of `i₀`
      choose g hg using h'
      have ginj : Function.Injective g := by
        intro y z hyz
        by_contra hy
        have h1 := (hB j₀).orth y z hy
        have h2 := hg y
        have h3 := hg z
        rw [← hyz] at h3
        obtain ⟨r, hr⟩ := h2
        obtain ⟨r', hr'⟩ := h3
        rw [hr, hr', real_inner_smul_left, real_inner_smul_right] at h1
        have n0 := (hB i₀).ne_zero (g y)
        have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at hr; exact (hB j₀).ne_zero y hr
        have r1 : r' ≠ 0 := by rintro rfl; rw [zero_smul] at hr'; exact (hB j₀).ne_zero z hr'
        exact (mul_ne_zero r0 (mul_ne_zero r1 (inner_self_ne_zero.2 n0))) h1
      obtain ⟨y, rfl⟩ := (Finite.injective_iff_surjective.1 ginj) x
      exact ⟨y, (hg y).symm ((hB j₀).ne_zero y)⟩
    · intro k; rw [u5, uk, f2, h]; rfl
    · intro k; rw [u6, uk, f1, h]; rfl

end SevenFrames
