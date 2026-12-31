import LastPattern.Statement
import SixResidual.Octants

/-!
# The list of the twenty forms is complete (056j, section 4)

A base away from the frame has one of ten *kinds* (`SixResidual.HasKind`): an interior base with one absent octant, or a side base with a
label and a sign.  Number the ten kinds; `flip d` is the change of the signs of the coordinates that moves the octant `0` to `d`.
`forms_complete`: eight kinds, the first a side base with label 1, the second and the third equal side bases with label `j`, all
six kinds of side bases present, at most three with the same label, at most one interior base: after a change of signs and of the
order of the last five they are one of the twenty forms.
-/

namespace LastPattern

open SixResidual

/-- The kinds as numbers: `m = 0, …, 3`: the octant `m` is absent; `4 + 2 i + b`: side base with label `i` and sign `b`. -/
def dec (c : Fin 10) : Fin 4 ⊕ (Fin 3 × Bool) :=
  if h : c.1 < 4 then .inl ⟨c.1, h⟩ else .inr (⟨(c.1 - 4) / 2, by omega⟩, (c.1 - 4) % 2 == 1)

theorem dec_surj (w : Fin 4 ⊕ (Fin 3 × Bool)) : ∃ c, dec c = w := by revert w; decide

/-- The octants of the interior rays of a base of this kind. -/
def word : Fin 4 ⊕ (Fin 3 × Bool) → Finset (Fin 4)
  | .inl m => Finset.univ.erase m
  | .inr (i, b) => Finset.univ.filter fun q => pos q i = b

/-- The kind after the change of signs `d`. -/
def flipK (d : Fin 4) : Fin 4 ⊕ (Fin 3 × Bool) → Fin 4 ⊕ (Fin 3 × Bool)
  | .inl m => .inl (m ^^^ d)
  | .inr (i, b) => .inr (i, b == pos d i)

/-- The same for the numbers. -/
def flipC (d : Fin 4) (c : Fin 10) : Fin 10 :=
  if h : c.1 < 4 then ⟨(⟨c.1, h⟩ ^^^ d : Fin 4).1, by omega⟩
  else ⟨4 + 2 * ((c.1 - 4) / 2) + (if (c.1 - 4) % 2 = (if pos d ⟨(c.1 - 4) / 2, by omega⟩ then 1 else 0) then 1 else 0), by split_ifs <;> omega⟩

theorem dec_flip : ∀ d c, dec (flipC d c) = flipK d (dec c) := by decide

theorem mem_word_flip : ∀ d w q, q ∈ word (flipK d w) ↔ (q ^^^ d) ∈ word w := by decide

/-- The number of a side base. -/
def sideC (i : Fin 3) (b : Bool) : Fin 10 := ⟨4 + 2 * i.1 + b.toNat, by cases b <;> simp <;> omega⟩

theorem dec_sideC : ∀ i b, dec (sideC i b) = .inr (i, b) := by decide
theorem eq_sideC : ∀ c i b, dec c = .inr (i, b) → c = sideC i b := by decide

/-- The forms as numbers. -/
def formsC : List (Fin 3 × List (Fin 10)) :=
  [(0, [7,5,5,3,9,8,6,4]), (0, [7,5,5,2,9,8,6,4]), (0, [7,5,5,1,9,8,6,4]), (0, [7,5,5,9,8,0,6,4]), (0, [7,5,5,9,9,8,6,4]),
   (0, [7,5,5,9,8,8,6,4]), (0, [7,5,5,7,9,8,6,4]), (0, [7,5,5,9,8,6,6,4]),
   (1, [7,6,6,5,3,9,8,4]), (1, [7,6,6,5,2,9,8,4]), (1, [7,6,6,5,9,9,8,4]), (1, [7,6,6,5,5,9,8,4]),
   (2, [7,9,9,5,3,8,6,4]), (2, [7,9,9,5,2,8,6,4]), (2, [7,9,9,5,1,8,6,4]), (2, [7,9,9,5,8,0,6,4]), (2, [7,9,9,5,7,8,6,4]),
   (2, [7,9,9,5,8,6,6,4]), (2, [7,9,9,5,5,8,6,4]), (2, [7,9,9,5,8,6,4,4])]

theorem formsC_eq : formsC.map (fun F => (F.1, F.2.map fun c => word (dec c))) = forms := by decide +kernel

/-- What the constraints say about the kinds `c0`, `c1`, `c1`, `r 0, …, r 4`. -/
def okC (c0 c1 : Fin 10) (r : List (Fin 10)) : Bool :=
  let L := c0 :: c1 :: c1 :: r
  ([4, 5, 6, 7, 8, 9] : List (Fin 10)).all (fun c => L.contains c) &&
  (L.count 4 + L.count 5 ≤ 3) && (L.count 6 + L.count 7 ≤ 3) && (L.count 8 + L.count 9 ≤ 3) &&
  (L.count 0 + L.count 1 + L.count 2 + L.count 3 ≤ 1)

/-- One of the forms fits, up to the order of the last five. -/
def fitC (c0 c1 : Fin 10) (r : List (Fin 10)) : Bool :=
  (List.finRange 4).any fun d => formsC.any fun F =>
    dec c1 matches .inr _ && (4 + 2 * F.1.1 = c1.1 - (c1.1 % 2)) &&
    F.2.getD 0 0 == flipC d c0 && F.2.getD 1 0 == flipC d c1 && F.2.getD 2 0 == flipC d c1 &&
    (List.finRange 10).all fun c => (F.2.drop 3).count c == (r.map (flipC d)).count c

/-- **The finite check**: sorted lists of the last five suffice. -/
def checkC : Bool :=
  ([6, 7] : List (Fin 10)).all fun c0 => ([4, 5, 6, 7, 8, 9] : List (Fin 10)).all fun c1 =>
    (List.finRange 10).all fun a => (List.finRange 10).all fun b => !decide (a ≤ b) || (List.finRange 10).all fun c => !decide (b ≤ c) ||
      (List.finRange 10).all fun d => !decide (c ≤ d) || (List.finRange 10).all fun e => !decide (d ≤ e) ||
        !okC c0 c1 [a, b, c, d, e] || fitC c0 c1 [a, b, c, d, e]

theorem checkC_true : checkC = true := by decide +kernel

theorem count_ofFn {n : ℕ} {γ : Type*} [DecidableEq γ] (g : Fin n → γ) (c : γ) :
    (List.ofFn g).count c = (Finset.univ.filter fun k => g k = c).card := by
  rw [List.ofFn_eq_map, List.count, List.countP_map, List.countP_eq_length_filter]
  show _ = Multiset.card (Multiset.filter (fun k => g k = c) (Finset.univ : Finset (Fin n)).val)
  rw [show (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) from rfl, Multiset.filter_coe, Multiset.coe_card]
  congr 1

/-- Two lists of numbers with equal counts differ by a permutation. -/
theorem exists_perm {n : ℕ} {γ : Type*} [DecidableEq γ] (g h : Fin n → γ) (e : ∀ c, (List.ofFn g).count c = (List.ofFn h).count c) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, h (σ k) = g k := by
  have : ∀ c, Nonempty ({k // g k = c} ≃ {k // h k = c}) := fun c => Fintype.card_eq.1 (by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← count_ofFn, ← count_ofFn, e])
  exact ⟨Equiv.ofFiberEquiv fun c => (this c).some, fun k => Equiv.ofFiberEquiv_map _ k⟩

/-- A permutation of the last five of eight. -/
theorem extend_perm (ρ : Equiv.Perm (Fin 5)) : ∃ σ : Equiv.Perm (Fin 8), σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧
    ∀ i : Fin 5, σ (Fin.natAdd 3 i) = Fin.natAdd 3 (ρ i) := by
  let s : Fin 3 ⊕ Fin 5 ≃ Fin 8 := finSumFinEquiv
  let σ : Equiv.Perm (Fin 8) := s.symm.trans (((Equiv.refl _).sumCongr ρ).trans s)
  have l : ∀ i : Fin 3, σ (Fin.castAdd 5 i) = Fin.castAdd 5 i := fun i => by
    show s ((Equiv.refl _).sumCongr ρ (s.symm (Fin.castAdd 5 i))) = _
    rw [show s.symm (Fin.castAdd 5 i) = Sum.inl i from finSumFinEquiv_symm_apply_castAdd i]; rfl
  refine ⟨σ, l 0, l 1, l 2, fun i => ?_⟩
  show s ((Equiv.refl _).sumCongr ρ (s.symm (Fin.natAdd 3 i))) = _
  rw [show s.symm (Fin.natAdd 3 i) = Sum.inr i from finSumFinEquiv_symm_apply_natAdd i]; rfl

theorem split8 (k : Fin 8) : k = 0 ∨ k = 1 ∨ k = 2 ∨ ∃ i : Fin 5, k = Fin.natAdd 3 i := by revert k; decide

theorem check_spec {c0 c1 : Fin 10} (h0 : c0 ∈ ([6, 7] : List (Fin 10))) (h1 : c1 ∈ ([4, 5, 6, 7, 8, 9] : List (Fin 10)))
    {r : Fin 5 → Fin 10} (hr : Monotone r) (ho : okC c0 c1 (List.ofFn r) = true) : fitC c0 c1 (List.ofFn r) = true := by
  have h := checkC_true
  simp only [checkC, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  have e : List.ofFn r = [r 0, r 1, r 2, r 3, r 4] := by simp [List.ofFn_succ]
  rw [e] at ho ⊢
  have m : ∀ i j : Fin 5, i ≤ j → ¬¬r i ≤ r j := fun i j h => not_not.2 (hr h)
  have h := (h c0 h0 c1 h1 (r 0) (List.mem_finRange _) (r 1) (List.mem_finRange _)).resolve_left (m _ _ (by decide)) (r 2) (List.mem_finRange _)
  have h := h.resolve_left (m _ _ (by decide)) (r 3) (List.mem_finRange _)
  have h := h.resolve_left (m _ _ (by decide)) (r 4) (List.mem_finRange _)
  rcases h with (h | h) | h
  exacts [absurd h (m _ _ (by decide)), absurd ho (by rw [h]; simp), h]

theorem side_ne : ∀ i, sideC i false ≠ sideC i true := by decide
theorem side_mem0 : ∀ b, sideC 1 b ∈ ([6, 7] : List (Fin 10)) := by decide
theorem side_mem : ∀ j b, sideC j b ∈ ([4, 5, 6, 7, 8, 9] : List (Fin 10)) := by decide
theorem side_label : ∀ (j : Fin 3) (b : Bool) (i : Fin 3), 4 + 2 * i.1 = (sideC j b).1 - (sideC j b).1 % 2 → i = j := by decide
theorem formsC_length : ∀ F ∈ formsC, F.2.length = 8 := by decide

/-- **The list of the forms is complete.** -/
theorem forms_complete (w : Fin 8 → Fin 4 ⊕ (Fin 3 × Bool)) (j : Fin 3) (b0 b : Bool) (h0 : w 0 = .inr (1, b0)) (h1 : w 1 = .inr (j, b))
    (h2 : w 2 = .inr (j, b)) (hall : ∀ i b, ∃ k, w k = .inr (i, b))
    (hthree : ∀ i, (Finset.univ.filter fun k => ∃ b, w k = .inr (i, b)).card ≤ 3)
    (hone : (Finset.univ.filter fun k => ∃ m, w k = .inl m).card ≤ 1) :
    ∃ F ∈ forms, F.1 = j ∧ ∃ (d : Fin 4) (σ : Equiv.Perm (Fin 8)), σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧
      ∀ k : Fin 8, F.2.getD k ∅ = word (flipK d (w (σ k))) := by
  choose c hc using fun k => dec_surj (w k)
  have c0 : c 0 = sideC 1 b0 := eq_sideC _ _ _ ((hc 0).trans h0)
  have c1 : c 1 = sideC j b := eq_sideC _ _ _ ((hc 1).trans h1)
  have c2 : c 2 = c 1 := (eq_sideC _ _ _ ((hc 2).trans h2)).trans c1.symm
  let r : Fin 5 → Fin 10 := fun i => c (Fin.natAdd 3 i)
  let τ := Tuple.sort r
  have hm : Monotone (r ∘ τ) := Tuple.monotone_sort r
  -- the counts
  have cnt : ∀ z, (c 0 :: c 1 :: c 1 :: List.ofFn (r ∘ τ)).count z = (Finset.univ.filter fun k => c k = z).card := by
    intro z
    rw [← count_ofFn]
    have e : List.ofFn c = c 0 :: c 1 :: c 1 :: List.ofFn r := by
      have : List.ofFn c = c 0 :: c 1 :: c 2 :: List.ofFn r := by
        simp only [List.ofFn_succ, List.ofFn_zero, r]; rfl
      rw [this, c2]
    rw [e]
    exact ((((Equiv.Perm.ofFn_comp_perm τ r).cons _).cons _).cons _).count_eq z
  have le : ∀ (A : Finset (Fin 10)) (P : Fin 8 → Prop) [DecidablePred P], (∀ k, c k ∈ A → P k) →
      ∑ z ∈ A, (c 0 :: c 1 :: c 1 :: List.ofFn (r ∘ τ)).count z ≤ (Finset.univ.filter P).card := by
    intro A P _ hP
    rw [Finset.sum_congr rfl fun z _ => cnt z, ← Finset.card_biUnion]
    · refine Finset.card_le_card fun k hk => ?_
      obtain ⟨z, hz, hk⟩ := Finset.mem_biUnion.1 hk
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP k (by rw [(Finset.mem_filter.1 hk).2]; exact hz)⟩
    · intro z _ z' _ hzz
      refine Finset.disjoint_left.2 fun k h h' => hzz ?_
      rw [← (Finset.mem_filter.1 h).2, ← (Finset.mem_filter.1 h').2]
  have three : ∀ i, (c 0 :: c 1 :: c 1 :: List.ofFn (r ∘ τ)).count (sideC i false) + (c 0 :: c 1 :: c 1 :: List.ofFn (r ∘ τ)).count (sideC i true) ≤ 3 := by
    intro i
    have := le {sideC i false, sideC i true} (fun k => ∃ b, w k = .inr (i, b)) (fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with h | h
      exacts [⟨false, by rw [← hc, h, dec_sideC]⟩, ⟨true, by rw [← hc, h, dec_sideC]⟩])
    rw [Finset.sum_pair (side_ne i)] at this
    exact this.trans (by convert hthree i)
  have ok : okC (c 0) (c 1) (List.ofFn (r ∘ τ)) = true := by
    have t0 := three 0; have t1 := three 1; have t2 := three 2
    have t3 := le {0, 1, 2, 3} (fun k => ∃ m, w k = .inl m) (fun k hk => by
      rw [← hc]; revert hk; generalize c k = z; revert z; decide)
    have t3 := t3.trans (by convert hone)
    simp only [okC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨fun z hz => ?_, t0⟩, t1⟩, t2⟩, ?_⟩
    · obtain ⟨i, b', rfl⟩ : ∃ i b', z = sideC i b' := by revert z; decide
      obtain ⟨k, hk⟩ := hall i b'
      rw [List.contains_iff_mem, ← List.count_pos_iff, cnt]
      exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, eq_sideC _ _ _ ((hc k).trans hk)⟩⟩
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at t3
      omega
  have fit := check_spec (by rw [c0]; exact side_mem0 b0) (by rw [c1]; exact side_mem j b) hm ok
  simp only [fitC, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at fit
  obtain ⟨d, -, F, hF, ⟨⟨⟨⟨-, f1⟩, f2⟩, f3⟩, f4⟩, f5⟩ := fit
  have hj : F.1 = j := side_label j b F.1 (by rw [← c1]; simpa using f1)
  have hl := formsC_length F hF
  -- the permutation of the last five
  have e1 : F.2.drop 3 = List.ofFn fun i : Fin 5 => F.2.getD (i + 3) 0 := by
    refine List.ext_getElem (by simp [hl]) fun n h1 h2 => ?_
    simp only [List.length_ofFn] at h2
    simp only [List.getElem_drop, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega
  obtain ⟨ρ, hρ⟩ := exists_perm (fun i : Fin 5 => F.2.getD (i + 3) 0) (fun i => flipC d (r (τ i))) (fun z => by
    rw [← e1, f5 z (List.mem_finRange _), List.map_ofFn]; rfl)
  obtain ⟨σ, s0, s1, s2, s3⟩ := extend_perm (ρ.trans τ)
  refine ⟨(F.1, F.2.map fun c => word (dec c)), formsC_eq ▸ List.mem_map.2 ⟨F, hF, rfl⟩, hj, d, σ, s0, s1, s2, fun k => ?_⟩
  have g : ∀ k : Fin 8, (F.2.map fun c => word (dec c)).getD k ∅ = word (dec (F.2.getD k 0)) := fun k => by
    rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map]
  have key : F.2.getD k 0 = flipC d (c (σ k)) := by
    rcases split8 k with rfl | rfl | rfl | ⟨i, rfl⟩
    · rw [s0]; exact f2
    · rw [s1]; exact f3
    · rw [s2, c2]; exact f4
    · rw [s3]
      have := hρ i
      simp only [Fin.val_natAdd]
      rw [add_comm 3]; exact this.symm
  show (F.2.map fun c => word (dec c)).getD k ∅ = _
  rw [g, key, dec_flip, hc]

/-- Two signs of an octant determine it. -/
theorem pos_two (i k l : Fin 3) (h1 : i ≠ k) (h2 : i ≠ l) (h3 : k ≠ l) (c c' : Fin 4) (h4 : pos c k = pos c' k) (h5 : pos c l = pos c' l) :
    c = c' := by
  have : ∀ i k l : Fin 3, (i ≠ k ∧ i ≠ l ∧ k ≠ l) → ∀ c c' : Fin 4, (pos c k = pos c' k ∧ pos c l = pos c' l) → c = c' := by decide
  exact this i k l ⟨h1, h2, h3⟩ c c' ⟨h4, h5⟩

end LastPattern
