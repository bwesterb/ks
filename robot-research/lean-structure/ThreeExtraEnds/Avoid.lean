import ThreeExtraEnds.Reduce

/-!
# Boundary rays other than `p` and `q`

`Two.pair_avoid`: two parts of five or seven bases and at most one single base; `Two.one_avoid`: one part and at most one single base.
`Min.outside`: a shared ray with an extra neighbour inside `C` is impossible in a minimal list with `S` empty
(math-model 041g, sections 4 and 5; 041f, section 5, `h` or `g` inside `C`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {P : Finset (Finset (Finset V))} {C : Finset (Finset V)}

namespace Two
variable (E : Two G T h g p q) (hs : Strict (baseGraph V) T ∅ P C)
include E hs

/-- The boundary rays of `D` other than `p` and `q`. -/
noncomputable def free (p q : V) (D : Finset (Finset V)) : Finset V := ((bd D).erase p).erase q

omit E hs in
theorem mem_free {D : Finset (Finset V)} {v : V} : v ∈ free p q D ↔ v ≠ q ∧ v ≠ p ∧ IsBoundary D v := by
  simp only [free, Finset.mem_erase, mem_bd]

omit E hs in
theorem card_free (D : Finset (Finset V)) :
    (bd D).card ≤ (free p q D).card + (if p ∈ bd D then 1 else 0) + (if q ∈ bd D then 1 else 0) := by
  have h2 : ((bd D).erase p).card ≤ (free p q D).card + (if q ∈ bd D then 1 else 0) := by
    unfold free
    by_cases e : q ∈ (bd D).erase p
    · rw [ite_eq_left (Finset.mem_of_mem_erase e)]
      have := Finset.card_erase_add_one e; omega
    · rw [Finset.erase_eq_of_notMem e]; omega
  have h1 : (bd D).card ≤ ((bd D).erase p).card + (if p ∈ bd D then 1 else 0) := by
    split_ifs with e
    · have := Finset.card_erase_add_one e; omega
    · rw [Finset.erase_eq_of_notMem e]; omega
  omega

/-- The rays of the single base `B` that leave at most one free ray in `D`. -/
theorem bad_le {X D : Finset (Finset V)} {B : Finset V} (hX : X ∈ P) (hD : D ∈ P) (n : X ≠ D) (hXB : X = {B}) (h5 : 5 ≤ (bd D).card)
    (h7 : D.card ≤ 7) (h1 : D.card ≠ 1) :
    (B.filter fun a => ((free p q D).filter fun v => ¬G.Adj a v).card ≤ 1).card ≤ (if p ∈ bd D then 1 else 0) + (if q ∈ bd D then 1 else 0) := by
  have hBX : B ∈ X := by rw [hXB]; simp
  have hBT := subD hs hX hBX
  have hbB : ∀ v ∈ B, IsBoundary X v := fun v hv => ⟨⟨B, hBX, hv⟩, fun Y hY Z hZ _ _ => by
    rw [hXB, Finset.mem_singleton] at hY hZ; rw [hY, hZ]⟩
  have hc := card_free (p := p) (q := q) D
  by_cases e : p ∉ bd D ∧ q ∉ bd D
  · rw [ite_eq_right e.1, ite_eq_right e.2] at hc ⊢
    refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a ha hle => ?_)).le
    have h2 := E.hits hs hX hD n h1 (hbB a ha)
    have h3 := Finset.card_filter_add_card_filter_not (s := free p q D) (fun u => G.Adj a u)
    have h4 : ((free p q D).filter fun u => G.Adj a u).card ≤ ((bd D).filter fun u => G.Adj a u).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    omega
  · refine (few_bad E.square (E.three B hBT) (E.clique B hBT) (X := free p q D) (by split_ifs at hc <;> omega) fun v hv hvB => ?_).trans ?_
    · exact E.bd_out hs hD hX n.symm (mem_free.1 hv).2.2 (mem_biU.2 ⟨B, hBX, hvB⟩)
    · split_ifs <;> first | omega | tauto

omit E in
theorem not_both {D D' : Finset (Finset V)} (E : Two G T h g p q) (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') {v : V} :
    (if v ∈ bd D then 1 else 0) + (if v ∈ bd D' then 1 else 0) ≤ 1 := by
  split_ifs with a b
  · exact (E.bd_out hs hD hD' n (mem_bd.1 a) (mem_biU.2 (mem_bd.1 b).1)).elim
  all_goals omega

/-- **One part and at most one single base.** -/
theorem one_avoid {F : Finset (Finset V)} (hF : F ∈ P) (hO : ∀ D ∈ P, ∀ D' ∈ P, D ≠ F → D' ≠ F → D = D' ∧ D.card = 1)
    (hb : ((∀ D ∈ P, D = F) ∧ 3 ≤ (bd F).card) ∨ (5 ≤ (bd F).card ∧ F.card ≤ 7 ∧ F.card ≠ 1)) : Colourable G T := by
  by_cases hall : ∀ D ∈ P, D = F
  · have hc := card_free (p := p) (q := q) F
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by have : 3 ≤ (bd F).card := by omega
                                            split_ifs at hc <;> omega : 0 < (free p q F).card)
    obtain ⟨a, b, d⟩ := mem_free.1 hv
    exact E.close_avoid hs (c := {v}) (by rintro a rfl b rfl e; exact e.ne rfl) (fun e => b e.symm) (fun e => a e.symm)
      fun D hD => ⟨v, hall D hD ▸ d, rfl⟩
  · push Not at hall
    obtain ⟨X, hX, nX⟩ := hall
    obtain ⟨h5, h7, h1⟩ := hb.resolve_left fun h => nX (h.1 X hX)
    obtain ⟨B, hXB, hBT, hB3, hbB⟩ := E.single hs hX (hO X hX X hX nX nX).2
    have k := E.bad_le hs hX hF nX hXB h5 h7 h1
    have kp := not_both hs E hX hF nX (v := p)
    have kq := not_both hs E hX hF nX (v := q)
    have ebd : bd X = B := by
      ext v; rw [mem_bd]; exact ⟨fun h => by
        obtain ⟨A, hA, hv⟩ := h.1; rw [hXB, Finset.mem_singleton] at hA; exact hA ▸ hv, hbB v⟩
    have hcX := card_free (p := p) (q := q) X
    rw [ebd] at hcX kp kq
    have fX : free p q X ⊆ B := fun v hv => by rw [← ebd]; exact mem_bd.2 (mem_free.1 hv).2.2
    obtain ⟨a, ha, ha'⟩ : ∃ a ∈ free p q X, 1 < ((free p q F).filter fun v => ¬G.Adj a v).card := by
      by_contra! hcon
      have : free p q X ⊆ B.filter fun a => ((free p q F).filter fun v => ¬G.Adj a v).card ≤ 1 := fun a ha =>
        Finset.mem_filter.2 ⟨fX ha, hcon a ha⟩
      have := Finset.card_le_card this
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < ((free p q F).filter fun v => ¬G.Adj a v).card)
    obtain ⟨hv, hav⟩ := Finset.mem_filter.1 hv
    obtain ⟨v1, v2, v3⟩ := mem_free.1 hv
    obtain ⟨a1, a2, a3⟩ := mem_free.1 ha
    refine E.close_avoid hs (c := {v, a}) ?_ (by rintro (e | e); exacts [v2 e.symm, a2 e.symm]) (by rintro (e | e); exacts [v1 e.symm, a1 e.symm]) fun D hD => ?_
    · rintro a (rfl | rfl) b (rfl | rfl) hab <;> first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
    · by_cases e : D = F
      · subst e; exact ⟨v, v3, by simp⟩
      · obtain rfl := (hO D hD X hX e nX).1
        exact ⟨a, a3, by simp⟩

/-- **Two parts and at most one single base.** -/
theorem pair_avoid {F J : Finset (Finset V)} (hF : F ∈ P) (hJ : J ∈ P) (n : F ≠ J)
    (hO : ∀ D ∈ P, ∀ D' ∈ P, D ≠ F → D ≠ J → D' ≠ F → D' ≠ J → D = D' ∧ D.card = 1)
    (hb : 5 ≤ (bd F).card ∧ F.card ≤ 7 ∧ F.card ≠ 1) (hb' : 5 ≤ (bd J).card ∧ J.card ≤ 7 ∧ J.card ≠ 1) : Colourable G T := by
  have hcF := card_free (p := p) (q := q) F
  have hcJ := card_free (p := p) (q := q) J
  by_cases hall : ∀ D ∈ P, D = F ∨ D = J
  · obtain ⟨u, hu, v, hv, huv⟩ := free_pair E.square (X := free p q F) (Y := free p q J) (by split_ifs at hcF <;> omega) (by split_ifs at hcJ <;> omega)
    obtain ⟨u1, u2, u3⟩ := mem_free.1 hu
    obtain ⟨v1, v2, v3⟩ := mem_free.1 hv
    refine E.close_avoid hs (c := {u, v}) ?_ (by rintro (e | e); exacts [u2 e.symm, v2 e.symm]) (by rintro (e | e); exacts [u1 e.symm, v1 e.symm]) fun D hD => ?_
    · rintro a (rfl | rfl) b (rfl | rfl) hab <;> first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
    · rcases hall D hD with rfl | rfl
      · exact ⟨u, u3, by simp⟩
      · exact ⟨v, v3, by simp⟩
  · push Not at hall
    obtain ⟨X, hX, nX, nX'⟩ := hall
    obtain ⟨B, hXB, hBT, hB3, hbB⟩ := E.single hs hX (hO X hX X hX nX nX' nX nX').2
    have k := E.bad_le hs hX hF nX hXB hb.1 hb.2.1 hb.2.2
    have k' := E.bad_le hs hX hJ nX' hXB hb'.1 hb'.2.1 hb'.2.2
    have ebd : bd X = B := by
      ext v; rw [mem_bd]; exact ⟨fun h => by
        obtain ⟨A, hA, hv⟩ := h.1; rw [hXB, Finset.mem_singleton] at hA; exact hA ▸ hv, hbB v⟩
    have tri : ∀ v, (if v ∈ B then 1 else 0) + (if v ∈ bd F then 1 else 0) + (if v ∈ bd J then 1 else 0) ≤ 1 := fun v => by
      have a := not_both hs E hX hF nX (v := v)
      have b := not_both hs E hX hJ nX' (v := v)
      have c := not_both hs E hF hJ n (v := v)
      rw [ebd] at a b
      split_ifs at * <;> omega
    have hcX := card_free (p := p) (q := q) X
    rw [ebd] at hcX
    have fX : free p q X ⊆ B := fun v hv => by rw [← ebd]; exact mem_bd.2 (mem_free.1 hv).2.2
    obtain ⟨a, ha, ha1, ha2⟩ : ∃ a ∈ free p q X, 1 < ((free p q F).filter fun v => ¬G.Adj a v).card ∧ 1 < ((free p q J).filter fun v => ¬G.Adj a v).card := by
      by_contra! hcon
      have : free p q X ⊆ (B.filter fun a => ((free p q F).filter fun v => ¬G.Adj a v).card ≤ 1) ∪
          B.filter fun a => ((free p q J).filter fun v => ¬G.Adj a v).card ≤ 1 := fun a ha => by
        by_cases e : ((free p q F).filter fun v => ¬G.Adj a v).card ≤ 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨fX ha, e⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨fX ha, hcon a ha (by omega)⟩)
      have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      have := tri p; have := tri q
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := free_pair E.square ha1 ha2
    obtain ⟨hu, hau⟩ := Finset.mem_filter.1 hu
    obtain ⟨hv, hav⟩ := Finset.mem_filter.1 hv
    obtain ⟨u1, u2, u3⟩ := mem_free.1 hu
    obtain ⟨v1, v2, v3⟩ := mem_free.1 hv
    obtain ⟨a1, a2, a3⟩ := mem_free.1 ha
    refine E.close_avoid hs (c := {u, v, a}) ?_ (by rintro (e | e | e); exacts [u2 e.symm, v2 e.symm, a2 e.symm])
      (by rintro (e | e | e); exacts [u1 e.symm, v1 e.symm, a1 e.symm]) fun D hD => ?_
    · rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab <;> first | exact hab.ne rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
    · by_cases e : D = F
      · subst e; exact ⟨u, u3, by simp⟩
      by_cases e' : D = J
      · subst e'; exact ⟨v, v3, by simp⟩
      obtain rfl := (hO D hD X hX e e' nX nX').1
      exact ⟨a, a3, by simp⟩

/-! ### Safe boundary rays -/

/-- `v` is a boundary ray of `F` at a base without which `F` has a perfect matching that does not use `u`. -/
def Safe (u : V) (F : Finset (Finset V)) (v : V) : Prop := IsBoundary F v ∧ ∃ A ∈ F, v ∈ A ∧ Matchable (Use (· ≠ u)) (F.erase A)

/-- The cases of `avoid` and `avoid_two` for bases. -/
theorem use_cases {F : Finset (Finset V)} (hF : F ∈ P) {u : V} {A₁ A₂ : Finset V} (hA1 : A₁ ∈ F) (hA2 : A₂ ∈ F) (n : A₁ ≠ A₂)
    (k1 : u ∈ A₁) (k2 : u ∈ A₂) : ∀ A ∈ F, ∀ B ∈ F, (baseGraph V).Adj A B →
      (Use (· ≠ u)).Adj A B ∨ (A = A₁ ∧ B = A₂) ∨ (A = A₂ ∧ B = A₁) := fun A hA B hB ⟨n', v, h4, h5⟩ => by
  have hT := subD hs hF
  by_cases e : v = u
  · subst e
    have a1 := E.two A (hT hA) B (hT hB) A₁ (hT hA1) v h4 h5 k1
    have a2 := E.two A (hT hA) B (hT hB) A₂ (hT hA2) v h4 h5 k2
    rcases a1 with a1 | a1 | a1
    · exact absurd a1 n'
    · rcases a2 with a2 | a2 | a2
      · exact absurd a2 n'
      · exact absurd (a1.symm.trans a2) n
      · exact Or.inr (Or.inl ⟨a1, a2⟩)
    · rcases a2 with a2 | a2 | a2
      · exact absurd a2 n'
      · exact Or.inr (Or.inr ⟨a2, a1⟩)
      · exact absurd (a1.symm.trans a2) n
  · exact Or.inl ⟨n', v, e, h4, h5⟩

omit E hs in
theorem inside_ne {F : Finset (Finset V)} {u : V} (hu : Inside u F) : F.card ≠ 1 := fun e => by
  obtain ⟨X, rfl⟩ := Finset.card_eq_one.1 e
  obtain ⟨A, hA, B, hB, n, -⟩ := hu
  exact n ((Finset.mem_singleton.1 hA).trans (Finset.mem_singleton.1 hB).symm)

/-- **A safe boundary ray exists** (041e, section 2). -/
theorem exists_safe {F : Finset (Finset V)} (hF : F ∈ P) {u : V} (hu : Inside u F) : ∃ v, Safe u F v := by
  have h1 := inside_ne hu
  have hpos := (hs.parts.part F hF).2.pos
  have key := fun A hA => E.setting.deg_add (subD hs hF) (A := A) hA
  obtain ⟨A₁, hA1, A₂, hA2, n, k1, k2⟩ := id hu
  obtain ⟨A, hA, h2, h3⟩ := TwoExtraEnds.avoid (H' := Use (· ≠ u)) (hs.critical F hF) (by omega) (fun A hA => by
    have := key A hA; change (nb F A).card ≤ 3; omega) (E.use_cases hs hF hA1 hA2 n k1 k2)
  have h4 := key A hA
  change (nb F A).card = 2 at h2
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (A.filter (IsBoundary F)).card)
  exact ⟨v, (Finset.mem_filter.1 hv).2, A, hA, (Finset.mem_filter.1 hv).1, h3⟩

/-- **A second safe boundary ray exists**, if there is a second boundary ray (041f, section 2). -/
theorem exists_safe_ne {F : Finset (Finset V)} (hF : F ∈ P) {u : V} (hu : Inside u F) (h2 : 2 ≤ (bd F).card) (w : V) : ∃ v, v ≠ w ∧ Safe u F v := by
  by_cases hw : IsBoundary F w
  swap
  · obtain ⟨v, hv⟩ := E.exists_safe hs hF hu
    exact ⟨v, fun e => hw (e ▸ hv.1), hv⟩
  have h1 := inside_ne hu
  have hpos := (hs.parts.part F hF).2.pos
  have key := fun A hA => E.setting.deg_add (subD hs hF) (A := A) hA
  have one := fun A hA => bd_le_one E.setting (subD hs hF) (hs.critical F hF) h1 (A := A) hA
  obtain ⟨A₁, hA1, A₂, hA2, n, k1, k2⟩ := id hu
  obtain ⟨O, hO, hwO⟩ := hw.1
  obtain ⟨y, hy, hyw⟩ := Finset.exists_mem_ne (by omega : 1 < (bd F).card) w
  obtain ⟨Y, hY, hyY⟩ := (mem_bd.1 hy).1
  have deg2 : ∀ A ∈ F, ∀ v ∈ A, IsBoundary F v → (nb F A).card = 2 := fun A hA v hv hb => by
    have a := key A hA
    have b := one A hA
    have := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, hb⟩⟩
    omega
  obtain ⟨A, hA, hAO, h2, h3⟩ := avoid_two (H' := Use (· ≠ u)) (hs.critical F hF) (by omega) (fun A hA => by
    have := key A hA; change (nb F A).card ≤ 3; omega) (E.use_cases hs hF hA1 hA2 n k1 k2) (o := O) hY (deg2 Y hY y hyY (mem_bd.1 hy))
    fun e => hyw (Finset.card_le_one.1 (one O hO) y (Finset.mem_filter.2 ⟨e ▸ hyY, mem_bd.1 hy⟩) w (Finset.mem_filter.2 ⟨hwO, hw⟩))
  have h4 := key A hA
  change (nb F A).card = 2 at h2
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (A.filter (IsBoundary F)).card)
  obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
  exact ⟨v, fun e => hAO (hw.2 A hA O hO (e ▸ v1) hwO), v2, A, hA, v1, h3⟩

/-- The bases through `u` are safe. -/
theorem safe_end {F : Finset (Finset V)} (hF : F ∈ P) {u : V} {A : Finset V} (hA : A ∈ F) (hhA : u ∈ A) : Matchable (Use (· ≠ u)) (F.erase A) :=
  matchable_use (hs.critical F hF A hA) fun v hv ⟨B, hB, B', hB', n, h1, h2⟩ => by
    obtain rfl : v = u := by_contra hv
    obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hB
    obtain ⟨b3, b4⟩ := Finset.mem_erase.1 hB'
    have hT := subD hs hF
    rcases E.two B (hT b2) B' (hT b4) A (hT hA) v h1 h2 hhA with e | e | e
    · exact n e
    · exact b1 e
    · exact b3 e

/-- A safe ray finishes a part, if the other of `h`, `g` is not inside it. -/
theorem done_safe {F : Finset (Finset V)} (hF : F ∈ P) {c : Set V} {v : V} (hv : Safe h F v) (hvc : v ∈ c)
    (h2 : q ∈ c → g = h ∨ ¬Inside g F) : Done (Ok h g p q c) c F := by
  obtain ⟨hb, A, hA, hvA, m, hm⟩ := hv
  refine Done.bd hb hvc hA hvA ⟨m, fun B hB => ?_⟩
  obtain ⟨h3, ⟨h4, w, h5, h6, h7⟩, h8⟩ := hm B hB
  refine ⟨h3, ⟨h4, w, ⟨fun _ => h5, fun hq e => ?_⟩, h6, h7⟩, h8⟩
  rcases h2 hq with h9 | h9
  · exact h5 (e.trans h9)
  · exact h9 ⟨B, Finset.mem_of_mem_erase hB, m B, Finset.mem_of_mem_erase h3, h4, e ▸ h6, e ▸ h7⟩

end Two

/-- **`h` inside `C` is impossible** in a minimal list with `S` empty.  `g` may be anywhere. -/
theorem Min.outside (E : Min G T h g p q) (hs : Strict (baseGraph V) T ∅ P C) (hin : Inside h C) : False := by
  obtain ⟨O, N, mO, mN, h30, hsum, hT⟩ := E.sums hs
  obtain ⟨c2, c4, c6, c8⟩ := cost E.setting (D := C) (Two.subC hs)
  have cev := even_of_matchable hs.matched
  have c0 : C.card ≠ 0 := fun e => by
    obtain ⟨A, hA, -⟩ := hin
    rw [Finset.card_eq_zero.1 e] at hA; simp at hA
  obtain ⟨k, hk⟩ := cev
  have hN := fun D (hD : D ∈ N) => E.table hs ((mN D).1 hD).1 ((mN D).1 hD).2
  -- two ways to finish
  have way1 : ∀ F ∈ P, O.card + ∑ D ∈ N, D.card + C.card ≤ 7 + F.card → False := fun F hF h7 => by
    by_cases hg : Inside g F
    · obtain ⟨v, hb, A, hA, hvA, hM⟩ := E.exists_safe hs hF hg
      refine E.bad (E.all_but hs hF hA hvA hb (by omega) fun c hc hvc => ?_)
      obtain ⟨m, hm⟩ := hM
      refine ⟨m, fun B hB => ?_⟩
      obtain ⟨h3, ⟨h4, w, h5, h6, h7⟩, h8⟩ := hm B hB
      refine ⟨h3, ⟨h4, w, ⟨fun _ e => ?_, fun _ => h5⟩, h6, h7⟩, h8⟩
      exact Two.inside_C hs hF ⟨B, Finset.mem_of_mem_erase hB, m B, Finset.mem_of_mem_erase h3, h4, e ▸ h6, e ▸ h7⟩ hin
    · obtain ⟨v, hb⟩ := E.exists_bd hs hF
      obtain ⟨A, hA, hvA⟩ := hb.1
      refine E.bad (E.all_but hs hF hA hvA hb (by omega) fun c hc hvc => matchable_use (hs.critical F hF A hA) fun u hu hi => ?_)
      have hi' : Inside u F := by
        obtain ⟨B, hB, B', hB', r⟩ := hi; exact ⟨B, Finset.mem_of_mem_erase hB, B', Finset.mem_of_mem_erase hB', r⟩
      by_cases e : u = h
      · exact Two.inside_C hs hF hi' (e ▸ hin)
      · exact hu ⟨fun _ => e, fun _ e' => hg (e' ▸ hi')⟩
  have way2 : O.card + ∑ D ∈ N, D.card ≤ 7 → False := fun h7 => E.bad (E.seven_avoid hs (by omega))
  have hN3 : N.card ≤ 2 := by
    have := Finset.card_nsmul_le_sum N (fun D => (D.biUnion id).card) 10 fun D hD => by have := hN D hD; omega
    rw [smul_eq_mul] at this
    omega
  have hcases : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 := by omega
  rcases hcases with e | e | e
  · have e' := Finset.card_eq_zero.1 e
    rw [e', Finset.sum_empty] at way2 h30 hT
    by_cases h7 : O.card ≤ 7
    · exact way2 (by omega)
    · exact E.bad (E.ten T subset_rfl (by omega))
  · obtain ⟨F, e'⟩ := Finset.card_eq_one.1 e
    have hFN : F ∈ N := by rw [e']; simp
    have t := hN F hFN
    have hFP := ((mN F).1 hFN).1
    have w1 := way1 F hFP
    rw [e', Finset.sum_singleton] at w1 way2 h30
    by_cases c : O.card + F.card + C.card ≤ 7 + F.card
    · exact w1 c
    by_cases c' : O.card + F.card ≤ 7
    · exact way2 c'
    have hO : ∀ D ∈ P, D ≠ F → D ∈ O := fun D hD n => (mO D).2 ⟨hD, by
      by_contra h1; have := (mN D).2 ⟨hD, h1⟩; rw [e', Finset.mem_singleton] at this; exact n this⟩
    have hO1 : O.card ≤ 1 := by omega
    refine E.bad (E.one_avoid hs hFP (fun D hD D' hD' n n' =>
      ⟨Finset.card_le_one.1 hO1 D (hO D hD n) D' (hO D' hD' n'), ((mO D).1 (hO D hD n)).2⟩) ?_)
    by_cases h0 : O.card = 0
    · refine Or.inl ⟨fun D hD => ?_, by omega⟩
      by_contra n
      have := hO D hD n
      rw [Finset.card_eq_zero.1 h0] at this; simp at this
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · obtain ⟨F, J, hFJ, e'⟩ := Finset.card_eq_two.1 e
    have hFN : F ∈ N := by rw [e']; simp
    have hJN : J ∈ N := by rw [e']; simp
    have tF := hN F hFN
    have tJ := hN J hJN
    have w1 := way1 F ((mN F).1 hFN).1
    have w2 := way1 J ((mN J).1 hJN).1
    rw [e', Finset.sum_pair hFJ] at h30 w1 w2
    by_cases c1 : O.card + (F.card + J.card) + C.card ≤ 7 + F.card
    · exact w1 c1
    by_cases c2' : O.card + (F.card + J.card) + C.card ≤ 7 + J.card
    · exact w2 c2'
    have hO : ∀ D ∈ P, D ≠ F → D ≠ J → D ∈ O := fun D hD n n' => (mO D).2 ⟨hD, by
      by_contra h1; have := (mN D).2 ⟨hD, h1⟩
      rw [e'] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim n n'⟩
    have hO1 : O.card ≤ 1 := by omega
    exact E.bad (E.pair_avoid hs ((mN F).1 hFN).1 ((mN J).1 hJN).1 hFJ (fun D hD D' hD' n1 n2 n3 n4 =>
      ⟨Finset.card_le_one.1 hO1 D (hO D hD n1 n2) D' (hO D' hD' n3 n4), ((mO D).1 (hO D hD n1 n2)).2⟩) ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩)

end ThreeExtraEnds
