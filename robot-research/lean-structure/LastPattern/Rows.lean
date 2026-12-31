import LastPattern.Rays
import TenRequired.Main
import NineRequired.Main

/-!
# Points 2 and 3, and the blocking rows (056j section 4; 056 section 2)

`Position.near`: nine bases that force a zero (027c).  `Position.near_pair`: eleven required bases (036).  `Position.row`: the values along one axis.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LastPattern

open EndPrices
open TwoMoreLines
open SixResidual (InOct)

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {x : V → E} {j : Fin 3} {w : Fin 8 → Finset (Fin 4)} {f : Fin 3 → E} {A : Fin 3 → V} {p q e : V}
  {n : Fin 8 → V} {u : Fin 8 → Fin 4 → V}

local notation "𝔾" => orthGraph x

theorem k12 : ∀ k : Fin 8, k ≠ 0 → ∀ k', (k' = k ∨ (k' = 1 ∧ k = 2) ∨ (k' = 2 ∧ k = 1)) → k' = k ∨ k = 1 ∨ k = 2 := by decide

namespace Position

variable (P : Position x j w f A p q e n u) (S : Covered11 x)
include P S

/-- A shared axis lies in the frame and in one other base. -/
theorem two_through {i : Fin 3} (hi : i = 0 ∨ i = 1) : ∃ W ∈ bases 𝔾, W ≠ {A 0, A 1, A 2} ∧ A i ∈ W ∧
    ∀ t ∈ bases 𝔾, A i ∈ t → t = {A 0, A 1, A 2} ∨ t = W := by
  have b1 := P.pq_pln S
  have b2 := P.ne_pln S
  rcases hi with rfl | rfl
  · refine ⟨_, P.wing_mem, (P.distinct S).1, by simp, fun t ht hA => ?_⟩
    rcases (P.bases_iff t).1 ht with rfl | rfl | rfl | ⟨k, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with h | h | h
      exacts [absurd (P.ax_inj h) (by decide), absurd h.symm (b2.1.2 0), absurd h.symm (b2.2.2 0)]
    · exact absurd hA (P.ax_not_base k 0)
  · refine ⟨_, P.dee_mem, (P.distinct S).2, by simp, fun t ht hA => ?_⟩
    rcases (P.bases_iff t).1 ht with rfl | rfl | rfl | ⟨k, rfl⟩
    · exact Or.inl rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with h | h | h
      exacts [absurd (P.ax_inj h) (by decide), absurd h.symm (b1.1.2 1), absurd h.symm (b1.2.2 1)]
    · exact Or.inr rfl
    · exact absurd hA (P.ax_not_base k 1)

/-- **Point 2.** -/
theorem near (hm : 2 ≤ mm 𝔾 (n 1)) (k : Fin 8) (hk : (w k).card = 2) (h0 : k ≠ 0) : ∃ k', ∃ c ∈ w k', Partner 𝔾 (n k) (u k' c) := by
  have hp := P.n_pln hk
  by_cases h12 : k = 1 ∨ k = 2
  · -- the isolated centre has two extra neighbours, one of them is not the axis
    have hm : 2 ≤ (partners 𝔾 (n k)).card := by
      rcases h12 with rfl | rfl
      exacts [hm, P.isolated ▸ hm]
    obtain ⟨v1, h1, v2, h2, hne⟩ := Finset.one_lt_card.1 hm
    obtain ⟨v, hv, hva⟩ : ∃ v, Partner 𝔾 (n k) v ∧ v ≠ A (plane (w k)) := by
      by_cases h : v1 = A (plane (w k))
      · exact ⟨v2, by simpa [partners] using h2, fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨v1, by simpa [partners] using h1, h⟩
    rcases P.next S hp hv.1 with h | ⟨k', c, hc, rfl⟩ | h
    exacts [absurd h hva, ⟨k', c, hc, hv⟩, absurd h (P.n_not_two hk h0)]
  · by_contra hno
    push Not at hno h12
    obtain ⟨i, hi, hil⟩ : ∃ i : Fin 3, (i = 0 ∨ i = 1) ∧ i ≠ plane (w k) := by
      generalize plane (w k) = l; revert l; decide
    obtain ⟨W, hW, hWB, hAW, hW2⟩ := P.two_through S hi
    have hBk : baseOf w n u k ≠ {A 0, A 1, A 2} := fun h => P.ax_not_base k 0 (h ▸ by simp)
    have hWk : baseOf w n u k ≠ W := fun h => P.ax_not_base k i (h ▸ hAW)
    let F := bases 𝔾 \ {{A 0, A 1, A 2}, W, baseOf w n u k}
    have hF : F.card ≤ 8 := by
      have h3 : ({{A 0, A 1, A 2}, W, baseOf w n u k} : Finset (Finset V)).card = 3 :=
        Finset.card_eq_three.2 ⟨_, _, _, hWB.symm, hBk.symm, hWk.symm, rfl⟩
      have := Finset.card_sdiff_add_card_eq_card (s := {{A 0, A 1, A 2}, W, baseOf w n u k}) (t := bases 𝔾) (by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [P.frame_mem, hW, P.base_mem k])
      rw [S.eleven, h3] at this
      show (_ \ _ : Finset (Finset V)).card ≤ 8
      omega
    obtain ⟨C, c1, c2, c3⟩ := NineRequired.exists_choice (F := F) (isRays S.ks) (v := A i) (fun t ht => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
      refine ⟨isBase_of h1, fun h => ?_⟩
      rcases hW2 t h1 h with k | k
      exacts [h2.1 k, h2.2.1 k]) hF
    have ind : ∀ a ∈ C, ∀ b ∈ C, ¬(𝔾).Adj a b := fun a ha b hb h => c1 a ha b hb h.1 h.2
    -- if the base of `k` is missed, `n k` can be added
    have key : (∀ v ∈ baseOf w n u k, v ∉ C) → ∀ v ∈ C, ¬(𝔾).Adj (n k) v := fun hmiss v hv ha => by
      rcases P.next S hp ha with rfl | ⟨k', c, hc, rfl⟩ | h
      · exact ind _ c2 _ hv (P.ax_adj hil)
      · have := hno k' c hc
        rw [partner_iff] at this
        push Not at this
        obtain ⟨t, ht, nt, ut⟩ := this ha
        obtain ⟨k'', rfl, h2, h3⟩ := P.n_bases S hk h0 ht nt
        rcases k12 k h0 k'' (P.n_inj k'' k h2 hk h3) with rfl | h | h
        exacts [hmiss _ ut hv, h12.1 h, h12.2 h]
      · exact P.n_not_two hk h0 h
    obtain ⟨t, ht, hmt⟩ := miss S.ks (C ∪ {v | v = n k ∧ ∀ v ∈ baseOf w n u k, v ∉ C}) (by
      rintro a (ha | ⟨rfl, ha⟩) b (hb | ⟨rfl, hb⟩) hab
      exacts [ind a ha b hb hab, key hb a ha hab.symm, key ha b hb hab, hab.ne rfl])
    have hA : A i ∉ t := fun h => hmt _ h (Or.inl c2)
    by_cases htk : t = baseOf w n u k
    · subst htk
      exact hmt _ (n_mem hk) (Or.inr ⟨rfl, fun v hv h => hmt v hv (Or.inl h)⟩)
    · obtain ⟨v, hv, hvC⟩ := c3 t (Finset.mem_sdiff.2 ⟨ht, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hA (h ▸ mem_frame.2 ⟨i, rfl⟩), fun h => hA (h ▸ hAW), htk⟩⟩)
      exact hmt v hv (Or.inl hvC)

/-- **Point 3**, for every member of a pair (the text needs it for the private ones). -/
theorem near_two {i : Fin 3} {r r' : V} (t : Two p q (n 0) e i r r') : ∃ k, ∃ c ∈ w k, (𝔾).Adj r (u k c) := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2, h3⟩ := P.two_pln S t
  have hB : ({A i, r, r'} : Finset V) ∈ bases 𝔾 := base_of h1.1 h2.1 h3
  have hT : ((bases 𝔾).erase {A i, r, r'}).card ≤ 10 := by rw [Finset.card_erase_of_mem hB, S.eleven]
  have h10 := TenRequired.ten_graph 𝔾 x ((bases 𝔾).erase {A i, r, r'}) S.ks.ne_zero (fun v w h => h.2)
    (fun t ht => mem_bases.1 (Finset.mem_of_mem_erase ht)) hT
  unfold GraphUncolourable at h10
  push Not at h10
  obtain ⟨C, ind, hC⟩ := h10
  have key : (∀ v ∈ ({A i, r, r'} : Finset V), v ∉ C) → ∀ v ∈ C, ¬(𝔾).Adj r v := fun hm v hv ha => by
    rcases P.next S h1 ha with rfl | ⟨k', c, hc, rfl⟩ | h
    · exact hm _ (by simp) hv
    · exact hno k' c hc ha
    · have : v = r' := by
        have n1 := h3.ne
        rcases t with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          rcases h with ⟨h0, ⟨h, h'⟩ | ⟨h, h'⟩⟩ | ⟨h0, ⟨h, h'⟩ | ⟨h, h'⟩⟩ <;> first
            | exact h'
            | exact absurd h n1
            | exact absurd h0 (by decide)
      exact hm v (by simp [this]) hv
  obtain ⟨t, ht, hmt⟩ := miss S.ks (C ∪ {v | v = r ∧ ∀ v ∈ ({A i, r, r'} : Finset V), v ∉ C}) (by
    rintro a (ha | ⟨rfl, ha⟩) b (hb | ⟨rfl, hb⟩) hab
    exacts [ind a ha b hb hab, key hb a ha hab.symm, key ha b hb hab, hab.ne rfl])
  by_cases h : t = {A i, r, r'}
  · subst h
    exact hmt r (by simp) (Or.inr ⟨rfl, fun v hv h => hmt v hv (Or.inl h)⟩)
  · obtain ⟨v, hv, hvC⟩ := hC t (Finset.mem_erase.2 ⟨h, ht⟩)
    exact hmt v hv (Or.inl hvC)

theorem near_pair (r : V) (hr : r = p ∨ r = q ∨ r = e) : ∃ k, ∃ c ∈ w k, (𝔾).Adj r (u k c) := by
  rcases hr with rfl | rfl | rfl
  exacts [P.near_two S (i := 0) (r' := q) (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩), P.near_two S (i := 0) (r' := p) (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩),
    P.near_two S (i := 1) (r' := n 0) (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)]

omit S in
theorem pair_two {i : Fin 3} {r r' : V} (t : Pair p q e (n 0) i r r') : Two p q (n 0) e i r r' := by
  rcases t with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
  exacts [Or.inl ⟨h, Or.inl ⟨h1, h2⟩⟩, Or.inr ⟨h, Or.inl ⟨h1, h2⟩⟩]

omit S P in
theorem two_pair {i : Fin 3} {r r' : V} (t : Two p q (n 0) e i r r') : Pair p q e (n 0) i r r' ∨ Pair p q e (n 0) i r' r := by
  rcases t with ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  exacts [Or.inl (Or.inl ⟨h, h1, h2⟩), Or.inr (Or.inl ⟨h, h2, h1⟩), Or.inl (Or.inr ⟨h, h1, h2⟩), Or.inr (Or.inr ⟨h, h2, h1⟩)]

/-- **The blocking rows.** -/
theorem row (i : Fin 3) (Z : Finset (Fin 8 × Fin 4)) (hw : ∀ z ∈ Z, z.2 ∈ w z.1)
    (hall : ∀ k, (w k).card ≠ 2 ∨ k ∈ sides w i → ∃ z ∈ Z, z.1 = k) :
    (∃ z ∈ Z, ∃ z' ∈ Z, (𝔾).Adj (u z.1 z.2) (u z'.1 z'.2)) ∨
    (∃ z ∈ Z, ∃ k, (w k).card = 2 ∧ (∀ z' ∈ Z, z'.1 ≠ k) ∧ (𝔾).Adj (u z.1 z.2) (n k)) ∨
    ∃ i' r r', i' ≠ i ∧ Pair p q e (n 0) i' r r' ∧ (∃ z ∈ Z, (𝔾).Adj (u z.1 z.2) r) ∧ ∃ z ∈ Z, (𝔾).Adj (u z.1 z.2) r' := by
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2, n3⟩ := hno
  let U : Set V := {v | ∃ z ∈ Z, v = u z.1 z.2}
  -- the plane rays with the value 1
  let H : Set V := {v | (∃ k, (w k).card = 2 ∧ (∀ z ∈ Z, z.1 ≠ k) ∧ v = n k) ∨
    ∃ i' r r', i' ≠ i ∧ Pair p q e (n 0) i' r r' ∧ ((v = r ∧ ∀ z ∈ Z, ¬(𝔾).Adj (u z.1 z.2) r) ∨ (v = r' ∧ ∃ z ∈ Z, (𝔾).Adj (u z.1 z.2) r))}
  have hHU : ∀ v ∈ H, ∀ z ∈ Z, ¬(𝔾).Adj (u z.1 z.2) v := by
    rintro v (⟨k, h1, h2, rfl⟩ | ⟨i', r, r', h1, h2, ⟨rfl, h3⟩ | ⟨rfl, z', h3, h4⟩⟩) z hz ha
    exacts [n2 z hz k h1 h2 ha, h3 z hz ha, n3 i' r v h1 h2 ⟨z', h3, h4⟩ z hz ha]
  have hHp : ∀ v ∈ H, ∃ i', i' ≠ i ∧ Pln x A i' v := by
    rintro v (⟨k, h1, h2, rfl⟩ | ⟨i', r, r', h1, h2, h3⟩)
    · refine ⟨_, fun h => ?_, P.n_pln h1⟩
      obtain ⟨z, hz, h'⟩ := hall k (Or.inr (mem_sides.2 ⟨h1, h⟩))
      exact h2 z hz h'
    · have := P.two_pln S (P.pair_two h2)
      refine ⟨i', h1, ?_⟩
      rcases h3 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [this.1, this.2.1]
  -- the two members of a pair do not both have the value 1
  have hpair : ∀ i' r r', Pair p q e (n 0) i' r r' → r ∈ H → r' ∉ H := by
    intro i' r r' t hr hr'
    have tw := P.pair_two t
    obtain ⟨p1, p2, p3⟩ := P.two_pln S tw
    have uniq : ∀ i'' s s', Pair p q e (n 0) i'' s s' → i'' = i' → s = r ∧ s' = r' := by
      rintro i'' s s' (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩) rfl <;> rcases t with ⟨k, k1, k2⟩ | ⟨k, k1, k2⟩ <;> first
        | exact ⟨h1.trans k1.symm, h2.trans k2.symm⟩
        | (rw [h] at k; exact absurd k (by decide))
    -- why `r'` has the value 1
    rcases hr' with ⟨k, h1, h2, h3⟩ | ⟨i'', s, s', h1, h2, h3⟩
    · -- a missed side base with third ray `r'`: `r'` is `q` or `e`
      have := P.n_ne k h1
      rcases t with ⟨-, -, h⟩ | ⟨-, -, h⟩
      exacts [this.2.1 (h3.symm.trans h), this.2.2 (h3.symm.trans h)]
    · have pl : Pln x A i'' r' := by
        have := P.two_pln S (P.pair_two h2)
        rcases h3 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [this.1, this.2.1]
      obtain ⟨rfl, rfl⟩ := uniq i'' s s' h2 (P.pln_only S.square pl p2.1).symm
      rcases h3 with ⟨h, -⟩ | ⟨-, z, hz, h⟩
      · exact p3.ne h.symm
      · exact hHU s hr z hz h
  obtain ⟨t, ht, hmt⟩ := miss S.ks ({A i} ∪ U ∪ H) (by
    have s1 : ∀ a ∈ U, ¬(𝔾).Adj (A i) a := by rintro a ⟨z, hz, rfl⟩; exact P.u_ax (hw z hz) i
    have s2 : ∀ a ∈ H, ¬(𝔾).Adj (A i) a := fun a ha h => by
      obtain ⟨i', h1, h2⟩ := hHp a ha; exact h1 (P.pln_only S.square h2 h).symm
    have s3 : ∀ a ∈ U, ∀ b ∈ U, ¬(𝔾).Adj a b := by rintro a ⟨z, hz, rfl⟩ b ⟨z', hz', rfl⟩; exact n1 z hz z' hz'
    have s4 : ∀ a ∈ U, ∀ b ∈ H, ¬(𝔾).Adj a b := by rintro a ⟨z, hz, rfl⟩ b hb; exact hHU b hb z hz
    have s5 : ∀ a ∈ H, ∀ b ∈ H, ¬(𝔾).Adj a b := fun a ha b hb h => by
      obtain ⟨i1, -, h1⟩ := hHp a ha
      obtain ⟨i2, -, h2⟩ := hHp b hb
      rcases two_pair (P.pln_two S h1 h2 h).2 with h | h
      exacts [hpair _ _ _ h ha hb, hpair _ _ _ h hb ha]
    rintro a ((rfl | ha) | ha) b ((rfl | hb) | hb) h
    exacts [h.ne rfl, s1 b hb h, s2 b hb h, s1 a ha h.symm, s3 a ha b hb h, s4 a ha b hb h, s2 a ha h.symm, s4 b hb a ha h.symm, s5 a ha b hb h])
  have pr : ∀ i' r r', Pair p q e (n 0) i' r r' → t = {A i', r, r'} → False := by
    intro i' r r' h2 h3
    by_cases hi : i' = i
    · subst hi; exact hmt (A i') (by simp [h3]) (Or.inl (Or.inl rfl))
    by_cases h : ∃ z ∈ Z, (𝔾).Adj (u z.1 z.2) r
    · exact hmt r' (by simp [h3]) (Or.inr (Or.inr ⟨i', r, r', hi, h2, Or.inr ⟨rfl, h⟩⟩))
    · push Not at h
      exact hmt r (by simp [h3]) (Or.inr (Or.inr ⟨i', r, r', hi, h2, Or.inl ⟨rfl, h⟩⟩))
  rcases (P.bases_iff t).1 ht with h | h | h | ⟨k, h⟩
  · exact hmt (A i) (h ▸ mem_frame.2 ⟨i, rfl⟩) (Or.inl (Or.inl rfl))
  · exact pr 0 p q (Or.inl ⟨rfl, rfl, rfl⟩) h
  · exact pr 1 (n 0) e (Or.inr ⟨rfl, rfl, rfl⟩) h
  · by_cases hz : ∃ z ∈ Z, z.1 = k
    · obtain ⟨z, hz, rfl⟩ := hz
      exact hmt _ (h ▸ P.u_mem (hw z hz)) (Or.inl (Or.inr ⟨z, hz, rfl⟩))
    · have h2 : (w k).card = 2 := by by_contra h2; exact hz (hall k (Or.inl h2))
      push Not at hz
      exact hmt _ (h ▸ n_mem h2) (Or.inr (Or.inl ⟨k, h2, hz, rfl⟩))

end Position

end LastPattern
