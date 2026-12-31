import AlmostAllContacts.CertSound
import AlmostAllContacts.Bounds

/-!
# The trees are sound

`Bad X n h t`: there is no family of `n` disjoint bases without an external triangle that agrees with the partial table `t` and has no
contact missing except those in the table `h`.  `chk_sound`: a tree that passes `chk` proves `Bad`.
-/

namespace AlmostAllContacts
open SevenFrames (f3 f3_eq)

variable {n t h : ℕ} {sl : ℕ → ℕ → ℕ} {X : (ℕ → ℕ → ℕ) → Prop}

/-- Only the pairs in `h` may be without contact. -/
def Miss (n h : ℕ) (sl : ℕ → ℕ → ℕ) : Prop := ∀ i j, i < n → j < n → i ≠ j → sl i j = 3 → dg h i j = 4

/-- `X` is a class of families that does not depend on the order of the bases and of their rays. -/
structure Cls (n : ℕ) (X : (ℕ → ℕ → ℕ) → Prop) : Prop where
  real : ∀ sl, X sl → Real' n sl
  rel : ∀ sl, X sl → ∀ (σ : ℕ → ℕ) (τ : ℕ → Equiv.Perm (Fin 3)), (∀ i, i < n → σ i < n) → (∀ i j, i < n → j < n → σ i = σ j → i = j) →
    X (rel σ τ sl)

theorem cls_real (n : ℕ) : Cls n (Real' n) := ⟨fun _ h => h, fun _ h σ τ h1 h2 => h.rel σ τ h1 h2⟩

/-- No family of the class `X` agrees with the table `t` and has no contact missing except those in `h`. -/
def Bad (X : (ℕ → ℕ → ℕ) → Prop) (n h t : ℕ) : Prop := ∀ sl, X sl → Miss n h sl → Ext n t sl → False

/-! ### Digits -/

lemma dg_testBit (t i j b : ℕ) : (dg t i j).testBit b = (decide (b < 3) && t.testBit (3 * (9 * i + j) + b)) := by
  show (Nat.shiftRight t (3 * (9 * i + j)) % 2 ^ 3).testBit b = _
  rw [Nat.testBit_mod_two_pow]
  congr 1
  exact Nat.testBit_shiftRight ..

lemma dg_put {i j d k l : ℕ} (hd : d < 8) (hj : j < 9) (hl : l < 9) (h0 : dg t i j = 0) :
    dg (put t i j d) k l = if i = k ∧ j = l then d else dg t k l := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  have h1 : (put t i j d).testBit (3 * (9 * k + l) + b) =
      (t.testBit (3 * (9 * k + l) + b) || (decide (3 * (9 * i + j) ≤ 3 * (9 * k + l) + b) && d.testBit (3 * (9 * k + l) + b - 3 * (9 * i + j)))) := by
    show (t ||| (d <<< (3 * (9 * i + j)))).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  rw [dg_testBit, h1]
  have hbig : ∀ c, 3 ≤ c → d.testBit c = false := fun c hc =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hc))
  by_cases hb : b < 3
  · split_ifs with hkl
    · obtain ⟨rfl, rfl⟩ := hkl
      have h2 := dg_testBit t i j b
      rw [h0, Nat.zero_testBit] at h2
      simp only [hb, decide_true, Bool.true_and] at h2 ⊢
      rw [← h2]; simp
    · rw [dg_testBit]
      simp only [hb, decide_true, Bool.true_and]
      by_cases hle : 3 * (9 * i + j) ≤ 3 * (9 * k + l) + b
      · rw [hbig _ (by omega)]; simp
      · simp [hle]
  · simp only [hb, decide_false, Bool.false_and]
    split_ifs
    · exact (hbig b (by omega)).symm
    · rw [dg_testBit]; simp [hb]

/-! ### Bounded quantifiers -/

lemma anyB_iff (k : ℕ) (f : ℕ → Bool) : anyB k f = true ↔ ∃ j < k, f j = true := by
  induction k with
  | zero => simp [anyB]
  | succ k ih =>
    show (@Bool.rec (fun _ => Bool) (anyB k f) true (f k)) = true ↔ _
    rw [bor, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨k, by omega, h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
      · exact Or.inr ⟨j, h1, h⟩
      · exact Or.inl h

lemma allB_iff (k : ℕ) (f : ℕ → Bool) : allB k f = true ↔ ∀ j < k, f j = true := by
  induction k with
  | zero => simp [allB]
  | succ k ih =>
    show (@Bool.rec (fun _ => Bool) false (allB k f) (f k)) = true ↔ _
    rw [band, ih]
    constructor
    · rintro ⟨h, h'⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
      · exact h' j h1
      · exact h
    · exact fun h => ⟨h k (by omega), fun j hj => h j (by omega)⟩

/-! ### Slots that are not yet in use -/

lemma can_ex (t i : ℕ) {u : ℕ} (hu : u < 3) : ∃ u' < 3, can t i u' = true ∧ (u' = u ∨ (used t i u = false ∧ used t i u' = false)) := by
  have c0 : can t i 0 = true := rfl
  have c1 : can t i 1 = (@Bool.rec (fun _ => Bool) (used t i 0) true (used t i 1)) := rfl
  have c2 : can t i 2 = (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false (used t i 1) (used t i 0)) true (used t i 2)) := rfl
  cases h0 : used t i 0 <;> cases h1 : used t i 1 <;> cases h2 : used t i 2 <;> rw [h0, h1] at c1 <;> rw [h0, h1, h2] at c2 <;>
    interval_cases u <;> first
      | exact ⟨0, by norm_num, c0, Or.inl rfl⟩
      | exact ⟨1, by norm_num, c1, Or.inl rfl⟩
      | exact ⟨2, by norm_num, c2, Or.inl rfl⟩
      | exact ⟨0, by norm_num, c0, Or.inr ⟨h1, h0⟩⟩
      | exact ⟨0, by norm_num, c0, Or.inr ⟨h2, h0⟩⟩
      | exact ⟨1, by norm_num, c1, Or.inr ⟨h2, h1⟩⟩

/-- Exchange of two slots. -/
def sw (u v : ℕ) : Equiv.Perm (Fin 3) := Equiv.swap (f3 u) (f3 v)

lemma ps_sw {u v a : ℕ} (hu : u < 3) (hv : v < 3) (ha : a ≤ 3) : ps (sw u v) a = if a = u then v else if a = v then u else a := by
  unfold ps sw
  rw [Equiv.symm_swap]
  interval_cases u <;> interval_cases v <;> interval_cases a <;> decide

lemma ps_three {π : Equiv.Perm (Fin 3)} {a : ℕ} (h : ps π a = 3) : ¬a < 3 := by
  intro h3
  unfold ps at h
  rw [ite_eq_left h3] at h
  have := (π.symm (f3 a)).isLt
  omega

lemma Real'.le (hR : Real' n sl) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) : sl i j ≤ 3 := by
  obtain ⟨B, h⟩ := hR; exact h.le i j hi hj hij
lemma Real'.mis (hR : Real' n sl) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (h3 : sl i j = 3) : sl j i = 3 := by
  obtain ⟨B, h⟩ := hR; exact h.mis i j hi hj hij h3

/-- **A choice of the slots of one pair may be restricted to slots in use and the first slot not in use.** -/
theorem node_sound (hX : Cls n X) (hn : n ≤ 9) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (h1 : dg t i j = 0) (h2 : dg t j i = 0)
    (h3 : dg h i j ≠ 4)
    (H : ∀ u v, u < 3 → v < 3 → can t i u = true → can t j v = true → Bad X n h (put (put t i j (Nat.succ u)) j i (Nat.succ v))) : Bad X n h t := by
  intro sl hx hM hE
  have hR := hX.real sl hx
  have hu : sl i j < 3 := by have := hR.le hi hj hij; have := mt (hM i j hi hj hij) h3; omega
  have hv : sl j i < 3 := by
    have := hR.le hj hi hij.symm
    by_contra hc
    have := hR.mis hj hi hij.symm (by omega); omega
  obtain ⟨u, hu3, hcu, hu'⟩ := can_ex t i hu
  obtain ⟨v, hv3, hcv, hv'⟩ := can_ex t j hv
  let τ : ℕ → Equiv.Perm (Fin 3) := fun k => if k = i then sw (sl i j) u else if k = j then sw (sl j i) v else 1
  have ti : τ i = sw (sl i j) u := by simp [τ]
  have tj : τ j = sw (sl j i) v := by simp [τ, hij.symm]
  have t1 : ∀ k, k ≠ i → k ≠ j → τ k = 1 := fun k a b => by simp [τ, a, b]
  have p1 : ∀ a, a ≤ 3 → ps 1 a = a := by
    intro a ha; unfold ps; interval_cases a <;> decide
  -- slots in use do not move
  have keep : ∀ i u u', u < 3 → u' < 3 → (u' = u ∨ (used t i u = false ∧ used t i u' = false)) → ∀ l, l < 9 → ∀ a, a ≤ 3 → dg t i l = a + 1 →
      ps (sw u u') a = a := by
    intro i u u' hu hu' hc l hl a ha hd
    rw [ps_sw hu hu' ha]
    rcases hc with rfl | ⟨c1, c2⟩
    · split_ifs <;> omega
    · have k1 : a ≠ u := by
        rintro rfl
        have := (anyB_iff 9 fun j => Nat.beq (dg t i j) (Nat.succ a)).2 ⟨l, hl, beq_iff.2 hd⟩
        unfold used at c1; rw [c1] at this; simp at this
      have k2 : a ≠ u' := by
        rintro rfl
        have := (anyB_iff 9 fun j => Nat.beq (dg t i j) (Nat.succ a)).2 ⟨l, hl, beq_iff.2 hd⟩
        unfold used at c2; rw [c2] at this; simp at this
      rw [ite_eq_right k1, ite_eq_right k2]
  refine H u v hu3 hv3 hcu hcv (rel id τ sl) (hX.rel sl hx id τ (fun _ h => h) fun _ _ _ _ h => h) ?_ ?_
  · intro k l hk hl hkl h4
    have := ps_three h4
    have := hR.le hk hl hkl
    exact hM k l hk hl hkl (by simp only [id] at *; omega)
  · intro k l hk hl hkl
    have hn1 : j < 9 := by omega
    have hn2 : i < 9 := by omega
    have hl9 : l < 9 := by omega
    have e1 := dg_put (t := t) (i := i) (j := j) (d := Nat.succ u) (k := j) (l := i) (by have : Nat.succ u = u + 1 := rfl; omega) hn1 hn2 h1
    rw [ite_eq_right (fun e => hij e.1), h2] at e1
    rw [dg_put (by have : Nat.succ v = v + 1 := rfl; omega) hn2 hl9 e1, dg_put (by have : Nat.succ u = u + 1 := rfl; omega) hn1 hl9 h1]
    show _ ∨ _ = ps (τ k) (sl k l) + 1
    split_ifs with c1 c2
    · obtain ⟨rfl, rfl⟩ := c1
      right
      rw [tj, ps_sw hv hv3 (by omega), ite_eq_left rfl]
    · obtain ⟨rfl, rfl⟩ := c2
      right
      rw [ti, ps_sw hu hu3 (by omega), ite_eq_left rfl]
    · rcases hE k l hk hl hkl with h5 | h5
      · exact Or.inl h5
      · right
        have hle := hR.le hk hl hkl
        by_cases ki : k = i
        · subst ki; rw [ti, keep k _ _ hu hu3 hu' l hl9 _ hle h5]; exact h5
        · by_cases kj : k = j
          · subst kj; rw [tj, keep k _ _ hv hv3 hv' l hl9 _ hle h5]; exact h5
          · rw [t1 k ki kj, p1 _ hle]; exact h5

/-! ### Known tables in another order -/

/-- Order number `c` of the slots. -/
def prm : ℕ → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 4 => Equiv.swap 1 2 * Equiv.swap 0 1
  | _ => Equiv.swap 0 2

lemma ps_prm {c d : ℕ} (hc : c < 6) (hd : d < 5) (h0 : d ≠ 0) : ∀ a ≤ 3, tr c d = a + 1 → d = ps (prm c) a + 1 := by
  intro a ha
  interval_cases c <;> interval_cases d <;> first | exact absurd rfl h0 | (interval_cases a <;> decide)

theorem same_sound (hX : Cls n X) (hn : n ≤ 9) {R g a : ℕ} (hb : Bad X n h R) (hs : sameOK n h t R g a = true) : Bad X n h t := by
  intro sl hx hM hE
  have hR := hX.real sl hx
  unfold sameOK at hs
  rw [allB_iff] at hs
  simp only [band, bor, allB_iff, blt_iff, beq_iff, bne'] at hs
  set σ : ℕ → ℕ := fun i => Nat.mod (Nat.shiftRight g (Nat.mul 4 i)) 16 with hσ
  set c : ℕ → ℕ := fun i => Nat.mod (Nat.shiftRight a (Nat.mul 3 i)) 8 with hc
  have hs' : ∀ i < n, σ i < n ∧ c i < 6 ∧ ∀ j < n, i = j ∨ (σ i ≠ σ j ∧ (@Bool.rec (fun _ => Bool) true (Nat.beq (dg h i j) 4) (Nat.beq (dg h (σ i) (σ j)) 4)) = true ∧
      (dg R i j = 0 ∨ dg R i j < 5 ∧ dg t (σ i) (σ j) = tr (c i) (dg R i j))) := hs
  have ne : ∀ i j, i < n → j < n → i ≠ j → σ i ≠ σ j := fun i j hi hj hij => (((hs' i hi).2.2 j hj).resolve_left hij).1
  refine hb (rel σ (fun i => prm (c i)) sl) (hX.rel sl hx σ _ (fun i hi => (hs' i hi).1) fun i j hi hj e => ?_) ?_ ?_
  · by_contra hij; exact ne i j hi hj hij e
  · intro i j hi hj hij h3
    have h4 := ps_three h3
    have h5 := hR.le (hs' i hi).1 (hs' j hj).1 (ne i j hi hj hij)
    have h6 := hM _ _ (hs' i hi).1 (hs' j hj).1 (ne i j hi hj hij) (by omega)
    have h7 := (((hs' i hi).2.2 j hj).resolve_left hij).2.1
    rw [brec, ite_eq_left (beq_iff.2 h6)] at h7
    exact beq_iff.1 h7
  · intro i j hi hj hij
    rcases (((hs' i hi).2.2 j hj).resolve_left hij).2.2 with h0 | ⟨h5, h6⟩
    · exact Or.inl h0
    · by_cases h0 : dg R i j = 0
      · exact Or.inl h0
      right
      have h7 := hR.le (hs' i hi).1 (hs' j hj).1 (ne i j hi hj hij)
      have h8 := (hE _ _ (hs' i hi).1 (hs' j hj).1 (ne i j hi hj hij)).resolve_left (by
        rw [h6]; unfold tr; rw [brec]; split
        · norm_num
        · exact Nat.succ_ne_zero _)
      exact ps_prm (hs' i hi).2.1 h5 h0 _ h7 (h6.symm.trans h8)

/-! ### The trees -/

lemma nth_mem : ∀ {L : List ℕ} {k a : ℕ}, nth L k = some a → a ∈ L
  | [], k, a, h => by simp [nth] at h
  | b :: L, 0, a, h => by
    have : some b = some a := h
    simp only [Option.some.injEq] at this; subst this; exact List.mem_cons_self ..
  | b :: L, k + 1, a, h => List.mem_cons_of_mem _ (nth_mem (L := L) (k := k) h)

lemma opt_iff {i j u v : ℕ} {f : ℕ → Bool} (H : opt t i j u v f = true) (h1 : can t i u = true) (h2 : can t j v = true) :
    f (put (put t i j (Nat.succ u)) j i (Nat.succ v)) = true := by
  unfold opt at H
  rw [brec, ite_eq_left (band.2 ⟨h1, h2⟩), force_eq] at H
  exact H

/-- **A tree that passes the check excludes its table.** -/
theorem chk_sound (hX : Cls n X) (hn : n ≤ 9) {L : List ℕ} (hL : ∀ R ∈ L, Bad X n h R) (T : Tree) : ∀ t, chk n h L T t = true → Bad X n h t := by
  induction T with
  | z => intro t H; cases (H : false = true)
  | c w =>
    intro t H sl hx hM hE
    obtain ⟨G, W⟩ := world_of_real (hX.real sl hx)
    exact certOK_sound hn W hE (H : certOK n t w = true)
  | r i g a =>
    intro t H
    have H' : (match nth L i with | none => false | some R => sameOK n h t R g a) = true := H
    split at H'
    · simp at H'
    · rename_i R e
      exact same_sound hX hn (hL R (nth_mem e)) H'
  | n i j c00 c01 c02 c10 c11 c12 c20 c21 c22 h00 h01 h02 h10 h11 h12 h20 h21 h22 =>
    intro t H
    unfold chk at H h00 h01 h02 h10 h11 h12 h20 h21 h22
    simp only [band, blt_iff, beq_iff, bne'] at H
    obtain ⟨hi, hj, hij, h1, h2, h3, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := H
    refine node_sound hX hn hi hj hij h1 h2 h3 fun u v hu hv hcu hcv => ?_
    interval_cases u <;> interval_cases v
    · exact h00 _ (opt_iff o1 hcu hcv)
    · exact h01 _ (opt_iff o2 hcu hcv)
    · exact h02 _ (opt_iff o3 hcu hcv)
    · exact h10 _ (opt_iff o4 hcu hcv)
    · exact h11 _ (opt_iff o5 hcu hcv)
    · exact h12 _ (opt_iff o6 hcu hcv)
    · exact h20 _ (opt_iff o7 hcu hcv)
    · exact h21 _ (opt_iff o8 hcu hcv)
    · exact h22 _ (opt_iff o9 hcu hcv)

/-! ### From the table of the missing contacts to `NoFamily` -/

/-- `h` lists exactly the pairs of `H`, in the order `σ` of the bases. -/
def tabOK (n h : ℕ) (H : List (ℕ × ℕ)) (σ : List ℕ) : Bool :=
  (List.range n).all fun i => decide (σ.getD i 0 < n) && (List.range n).all fun j => decide (i = j) ||
    (decide (σ.getD i 0 ≠ σ.getD j 0) && (decide (InList H (σ.getD i 0) (σ.getD j 0)) == decide (dg h i j = 4)) &&
      decide (dg h i j = 0 ∨ dg h i j = 4))

theorem noFamily_of_bad {H : List (ℕ × ℕ)} {σ : List ℕ} (hk : tabOK n h H σ = true) (hb : Bad (Real' n) n h h) : NoFamily n H := by
  intro e he hH
  obtain ⟨t, hR, ht, -⟩ := real_of_bases e he
  simp only [tabOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, decide_eq_decide] at hk
  have ne : ∀ i j, i < n → j < n → i ≠ j → σ.getD i 0 ≠ σ.getD j 0 := fun i j hi hj hij => (((hk i hi).2 j hj).resolve_left hij).1.1
  have key : ∀ i j, i < n → j < n → i ≠ j → (t (σ.getD i 0) (σ.getD j 0) = 3 ↔ dg h i j = 4) := by
    intro i j hi hj hij
    rw [← (((hk i hi).2 j hj).resolve_left hij).1.2]
    have := ne i j hi hj hij
    have h1 : (⟨_, (hk i hi).1⟩ : Fin n) ≠ ⟨_, (hk j hj).1⟩ := fun e => this (congrArg Fin.val e)
    exact (ht _ _ h1).trans (hH _ _ h1)
  refine hb (rel (fun i => σ.getD i 0) (fun _ => 1) t) (hR.rel _ _ (fun i hi => (hk i hi).1) fun i j hi hj e => ?_) ?_ ?_
  · by_contra hij; exact ne i j hi hj hij e
  · intro i j hi hj hij h3
    have h4 := ps_three h3
    have h5 := hR.le (hk i hi).1 (hk j hj).1 (ne i j hi hj hij)
    exact (key i j hi hj hij).1 (by simp only at h4 h5; omega)
  · intro i j hi hj hij
    rcases (((hk i hi).2 j hj).resolve_left hij).2 with h0 | h0
    · exact Or.inl h0
    · right
      rw [h0]
      show 4 = ps 1 _ + 1
      rw [(key i j hi hj hij).2 h0]; decide

end AlmostAllContacts
