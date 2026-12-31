import LastPattern.Eight

/-!
# Every system of line 4 has a position of one of the twenty forms (056j, section 4)
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LastPattern

open EndPrices
open TwoMoreLines
open SixResidual (HasKind InOct pos)
open TwelveInterior (Pl dot)

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {x : V → E} {a b c d e y : V}

local notation "𝔾" => orthGraph x

theorem side_iff : ∀ v i, ((word v).card = 2 ∧ plane (word v) = i) ↔ ∃ b, v = .inr (i, b) := by decide
theorem card_flip : ∀ d v, (word (flipK d v)).card = (word v).card := by decide
theorem plane_flip : ∀ d v, (word v).card = 2 → plane (word (flipK d v)) = plane (word v) := by decide
theorem xor_xor : ∀ q d : Fin 4, (q ^^^ d) ^^^ d = q := by decide
theorem card_two : ∀ v, (word v).card = 2 ↔ ∃ i b, v = .inr (i, b) := by decide
theorem pos_word : ∀ i b, ∃ q ∈ word (.inr (i, b)), pos q i = b := by decide

theorem mem_sides {w : Fin 8 → Finset (Fin 4)} {i : Fin 3} {k : Fin 8} : k ∈ sides w i ↔ (w k).card = 2 ∧ plane (w k) = i := by
  simp [sides]

namespace Named

/-- The labels of the eight bases are the numbers of `sides_count`. -/
theorem label_count (N : Named x a b c d e y) (κ : Fin 8 ≃ N.eight) {g : Fin 8 → Fin 3 → V} {w : Fin 8 → Fin 4 ⊕ (Fin 3 × Bool)}
    {el : Fin 8 → Fin 4 → V} {nn : Fin 8 → V} (hk : ∀ k, Kind N (κ k).1 (g k) (w k) (el k) (nn k)) (i : Fin 3) :
    (Finset.univ.filter fun k => ∃ b, w k = .inr (i, b)).card = ({t ∈ N.eight | ∃ h ∈ t, (𝔾).Adj (N.ax i) h} : Finset (Finset V)).card := by
  refine Finset.card_bij (fun k _ => (κ k).1) (fun k h => ?_) (fun k _ k' _ h => κ.injective (Subtype.ext h)) fun t ht => ?_
  · obtain ⟨b', hb⟩ := (Finset.mem_filter.1 h).2
    have := (hk k).side i b' hb
    exact Finset.mem_filter.2 ⟨(κ k).2, _, this.1, this.2.1⟩
  · obtain ⟨h1, h, h2, h3⟩ := Finset.mem_filter.1 ht
    obtain ⟨k, hk'⟩ := κ.surjective ⟨t, h1⟩
    have e : (κ k).1 = t := by rw [hk']
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hk k).only h (e ▸ h2) i h3).2⟩, e⟩

/-- **The position.** -/
theorem exists_position (N : Named x a b c d e y) (S : Covered11 x) (hy : (𝔾).Adj y a ∨ (𝔾).Adj y b ∨ (𝔾).Adj y c)
    (h9 : 9 ≤ kk 𝔾 a + kk 𝔾 b + (mm 𝔾 c + qq 𝔾 c)) : ∃ F ∈ forms, ∃ (f : Fin 3 → E) (A : Fin 3 → V) (p q e : V) (n : Fin 8 → V)
      (u : Fin 8 → Fin 4 → V), Position x F.1 (fun k => F.2.getD k ∅) f A p q e n u ∧ n 1 = y := by
  have hf := S.flat
  obtain ⟨p, q, hW, hWB, hWD, pp, pq⟩ := N.wing hf
  have h8 := N.eight_card hf hW hWB S.eleven
  obtain ⟨j, hj⟩ : ∃ j, (𝔾).Adj (N.ax j) y := by
    rcases hy with h | h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩]
  -- the three special bases
  obtain ⟨T1, T2, hT1, hT2, hT, y1, y2⟩ := two_bases hf N.sy
  have ey : ∀ t ∈ bases 𝔾, y ∈ t → t ∈ N.eight := fun t ht yt =>
    N.mem_eight.2 ⟨ht, (N.iso t ht yt).1, (N.iso t ht yt).2.1, N.y_apart hf (by simp) ht yt⟩
  obtain ⟨D', hD', dD, hne⟩ : ∃ D' ∈ bases 𝔾, d ∈ D' ∧ D' ≠ {b, d, e} := by
    obtain ⟨s, t, hs, ht, hst, ds, dt⟩ := two_bases hf N.sd
    by_cases k : s = {b, d, e}
    · exact ⟨t, ht, dt, fun h => hst (k.trans h.symm)⟩
    · exact ⟨s, hs, ds, k⟩
  have eD : D' ∈ N.eight := by
    refine N.mem_eight.2 ⟨hD', fun h => N.ad _ hD' h dD, fun h => ?_, fun h => ?_⟩
    · rcases third hf N.B N.D hD' (u := b) (by simp) (by simp) h N.BD with k | k
      · exact N.ad _ N.B (by simp) (k ▸ dD)
      · exact hne k
    · exact N.ad _ N.B (by simp) (base_eq' hf N.c_priv hD' N.B h (by simp) ▸ dD)
  have dy : ∀ t ∈ bases 𝔾, y ∈ t → D' ≠ t := fun t ht yt k => (N.iso t ht yt).2.2 (k ▸ dD)
  -- the order of the eight
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin 8 ≃ N.eight, (κ 0).1 = D' ∧ (κ 1).1 = T1 ∧ (κ 2).1 = T2 := by
    let s : Fin 8 → Finset V := fun k => if k = 0 then D' else if k = 1 then T1 else T2
    obtain ⟨κ, hκ⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin 8) (t := N.eight) (by simp [h8]) (s := {0, 1, 2}) (f := s)
      (by
        intro t ht
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ht
        obtain ⟨k, rfl | rfl | rfl, rfl⟩ := ht
        exacts [eD, ey T1 hT1 y1, ey T2 hT2 y2])
      (by
        intro k hk k' hk' h
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hk hk'
        have n1 := dy T1 hT1 y1
        have n2 := dy T2 hT2 y2
        rcases hk with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;> simp [s] at h <;> first
          | rfl
          | exact absurd h n1
          | exact absurd h n2
          | exact absurd h.symm n1
          | exact absurd h.symm n2
          | exact absurd h hT
          | exact absurd h.symm hT)
    exact ⟨κ, hκ 0 (by simp), hκ 1 (by simp), hκ 2 (by simp)⟩
  choose g w el nn hk using fun k => N.kind S.ks (κ k).2
  obtain ⟨n0, b0, w0⟩ := (hk 0).only d (hκ.1 ▸ dD) 1 N.bd
  obtain ⟨n1, b1, w1⟩ := (hk 1).only y (hκ.2.1 ▸ y1) j hj
  obtain ⟨n2, b2, w2⟩ := (hk 2).only y (hκ.2.2 ▸ y2) j hj
  -- the two bases through `y` have the same word
  have hb : b2 = b1 := by
    obtain ⟨q1, hq1, s1⟩ := pos_word j b1
    obtain ⟨q2, hq2, s2⟩ := pos_word j b2
    have o1 := (hk 1).oct q1 (w1 ▸ hq1)
    have o2 := (hk 2).oct q2 (w2 ▸ hq2)
    have py : Pl j (N.co y) := n1 ▸ ((hk 1).side j b1 w1).2.2
    have orth : ∀ k, (κ k).1 ∈ bases 𝔾 → y ∈ (κ k).1 → ∀ v ∈ (κ k).1, ∀ r, InOct r (N.co v) → dot (N.co y) (N.co v) = 0 := by
      intro k hk yk v hv r hr
      rw [N.co_dot S.ks]
      exact (adj_of hk yk hv (by rintro rfl; exact hr.ne j py.1)).2
    have := same_sign py o1.2 o2.2 (orth 1 (N.mem_eight.1 (κ 1).2).1 (hκ.2.1 ▸ y1) _ o1.1 _ o1.2)
      (orth 2 (N.mem_eight.1 (κ 2).2).1 (hκ.2.2 ▸ y2) _ o2.1 _ o2.2)
    rw [← s1, ← s2, this]
  subst hb
  obtain ⟨c1, c2⟩ := N.sides_count S
  have lc := N.label_count κ hk
  have hone : (Finset.univ.filter fun k => ∃ m, w k = .inl m).card ≤ 1 := by
    have e : (Finset.univ.filter fun k => ∃ m, w k = .inl m).card + ∑ i, (Finset.univ.filter fun k => ∃ b, w k = .inr (i, b)).card = 8 := by
      rw [← Finset.card_biUnion, ← Finset.card_union_of_disjoint]
      · rw [show (_ ∪ _ : Finset (Fin 8)) = Finset.univ from ?_]; rfl
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, iff_true]
        rcases w k with m | ⟨i, b⟩
        exacts [Or.inl ⟨m, rfl⟩, Or.inr ⟨i, b, rfl⟩]
      · refine Finset.disjoint_left.2 fun k h h' => ?_
        obtain ⟨m, hm⟩ := (Finset.mem_filter.1 h).2
        obtain ⟨i, -, h'⟩ := Finset.mem_biUnion.1 h'
        obtain ⟨b, hb⟩ := (Finset.mem_filter.1 h').2
        rw [hm] at hb; simp at hb
      · intro i _ i' _ hii
        refine Finset.disjoint_left.2 fun k h h' => hii ?_
        obtain ⟨b, hb⟩ := (Finset.mem_filter.1 h).2
        obtain ⟨b', hb'⟩ := (Finset.mem_filter.1 h').2
        rw [hb] at hb'; simp at hb'; exact hb'.1
    rw [Finset.sum_congr rfl fun i _ => lc i] at e
    omega
  have hall := fun i b => N.all_kinds S.ks (κ := fun k => (κ k).1) (fun t ht => by
    obtain ⟨k, hk⟩ := κ.surjective ⟨t, ht⟩; exact ⟨k, by rw [hk]⟩) hk hone i b
  obtain ⟨F, hF, rfl, δ, σ, s0, s1, s2, hw⟩ := forms_complete w j b0 b2 w0 w1 w2 hall (fun i => by
    have := c1 i; rw [← lc i] at this; convert this) (by convert hone)
  -- facts on the renamed bases
  have mw : ∀ (k : Fin 8) c, c ∈ F.2.getD k ∅ → (c ^^^ δ) ∈ word (w (σ k)) := fun k c hc => by
    rw [hw, mem_word_flip] at hc; exact hc
  have two : ∀ k : Fin 8, (F.2.getD k ∅).card = 2 → ∃ i b, w (σ k) = .inr (i, b) := fun k h => by
    rw [hw, card_flip, card_two] at h; exact h
  have sd : ∀ i (k : Fin 8), k ∈ sides (fun k => F.2.getD k ∅) i ↔ ∃ b, w (σ k) = .inr (i, b) := fun i k => by
    rw [mem_sides, ← side_iff]
    simp only [hw, card_flip]
    exact and_congr_right fun h => by rw [plane_flip _ _ h]
  have hbase : ∀ k, baseOf (fun k => F.2.getD k ∅) (fun k => nn (σ k)) (fun k c => el (σ k) (c ^^^ δ)) k = (κ (σ k)).1 := fun k => by
    rw [(hk (σ k)).eq]
    unfold baseOf
    simp only [hw, card_flip]
    congr 1
    ext v
    simp only [Finset.mem_image, mem_word_flip]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨_, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨c ^^^ δ, by rwa [xor_xor], by rw [xor_xor]⟩
  have nine : ∀ k, (κ k).1 ∈ N.nine := fun k => by
    obtain ⟨h1, h2, h3, h4⟩ := N.mem_eight.1 (κ k).2
    exact N.mem_nine.2 ⟨fun h => h3 (h ▸ by simp), fun h => h2 (h ▸ by simp), h1⟩
  have onlyT : ∀ k, y ∈ (κ k).1 → k = 1 ∨ k = 2 := fun k hy => by
    rcases third hf hT1 hT2 (N.mem_eight.1 (κ k).2).1 y1 y2 hy hT with h | h
    · left; exact κ.injective (Subtype.ext (h.trans hκ.2.1.symm))
    · right; exact κ.injective (Subtype.ext (h.trans hκ.2.2.symm))
  have share : ∀ k k' v, v ∈ (κ k).1 → v ∈ (κ k').1 → k ≠ k' → v = y := fun k k' v h h' hne =>
    N.nine_share hf (nine k) (nine k') (fun h => hne (κ.injective (Subtype.ext h))) h h'
  have py : Pl F.1 (N.co y) := n1 ▸ ((hk 1).side F.1 b2 w1).2.2
  refine ⟨F, hF, fun i => (SixResidual.sg δ i * ‖x (N.ax i)‖⁻¹) • x (N.ax i), N.ax, p, q, e, fun k => nn (σ k), fun k c => el (σ k) (c ^^^ δ), ?_, by
    show nn (σ 1) = y; rw [s1, n1]⟩
  refine
    { ne_zero := S.ks.ne_zero
      not_parallel := S.ks.not_parallel
      axis := fun i => ⟨_, mul_ne_zero (SixResidual.sg_ne _ _) (N.fr_ne S.ks i), rfl⟩
      octant := fun k c hc => ?_
      side := fun i k hk' => ?_
      bases_iff := fun t => ?_
      isolated := by show nn (σ 1) = nn (σ 2); rw [s1, s2, ← n1, ← n2]
      isolated_sides := ⟨(sd _ _).2 ⟨b2, by rw [s1, w1]⟩, (sd _ _).2 ⟨b2, by rw [s2, w2]⟩⟩
      marked_side := (sd _ _).2 ⟨b0, by rw [s0, w0]⟩
      u_inj := fun k c hc k' c' hc' h => ?_
      n_inj := fun k k' h2 h2' h => ?_
      n_ne := fun k h2 => ?_ }
  · have := oct_flip δ ((hk (σ k)).oct _ (mw k c hc)).2
    rw [xor_xor] at this
    convert this using 2 with i
    simp only [Named.co, TwelveInterior.coords, Named.fr, real_inner_smul_left]; ring
  · obtain ⟨b, hb⟩ := (sd i k).1 hk'
    exact ((hk (σ k)).side i b hb).2.1
  · constructor
    · intro ht
      rcases N.bases_cases hf hW hWB t ht with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr (Or.inl ?_))
        show t = {b, nn (σ 0), e}
        rw [s0, ← n0]; exact h
      · obtain ⟨k, hk'⟩ := κ.surjective ⟨t, h⟩
        refine Or.inr (Or.inr (Or.inr ⟨σ.symm k, ?_⟩))
        rw [hbase, Equiv.apply_symm_apply, hk']
    · rintro (rfl | rfl | rfl | ⟨k, rfl⟩)
      · exact N.B
      · exact hW
      · show ({b, nn (σ 0), e} : Finset V) ∈ bases 𝔾
        rw [s0, ← n0]; exact N.D
      · rw [hbase]; exact (N.mem_eight.1 (κ _).2).1
  · have o := (hk (σ k)).oct _ (mw k c hc)
    have o' := (hk (σ k')).oct _ (mw k' c' hc')
    have hkk : k = k' := by
      by_contra hne
      have h := share _ _ _ o.1 (h ▸ o'.1) (σ.injective.ne hne)
      exact o.2.ne F.1 (h ▸ py.1)
    subst hkk
    refine ⟨rfl, ?_⟩
    have := oct_unique o.2 (h ▸ o'.2)
    rw [← xor_xor c δ, this, xor_xor]
  · obtain ⟨i, b, hb⟩ := two k h2
    obtain ⟨i', b', hb'⟩ := two k' h2'
    have o := ((hk (σ k)).side i b hb).1
    have o' := ((hk (σ k')).side i' b' hb').1
    by_contra hne
    push Not at hne
    have hy := share _ _ _ o (h ▸ o') (σ.injective.ne hne.1)
    have q1 := onlyT _ (hy ▸ o)
    have q2 := onlyT _ (hy ▸ h ▸ o')
    have back : ∀ k, σ k = 1 ∨ σ k = 2 → k = 1 ∨ k = 2 := fun k h => by
      rcases h with h | h
      exacts [Or.inl (σ.injective (h.trans s1.symm)), Or.inr (σ.injective (h.trans s2.symm))]
    have q1 := back _ q1
    have q2 := back _ q2
    rcases q1 with rfl | rfl <;> rcases q2 with rfl | rfl
    exacts [hne.1 rfl, hne.2.1 rfl rfl, hne.2.2 rfl rfl, hne.1 rfl]
  · obtain ⟨i, b', hb⟩ := two k h2
    have o := ((hk (σ k)).side i b' hb).1
    obtain ⟨h1, h2, h3, h4⟩ := N.mem_eight.1 (κ (σ k)).2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at o
    · exact h2 (base_eq' hf pp h1 hW o (by simp) ▸ by simp)
    · exact h2 (base_eq' hf pq h1 hW o (by simp) ▸ by simp)
    · exact h3 (base_eq' hf N.e_priv h1 N.D o (by simp) ▸ by simp)

end Named

end LastPattern
