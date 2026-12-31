import ParityBlocks.Profiles

/-!
# Separation for three or four rays (057zzaz, section 1)

READ THIS.  `separated`: a smallest list of bases whose boundary is not geometric, with three or four rays, has a separated boundary, if one and two rays are impossible (057zzay).
The text says that after the exchange "a geometric result would put the new boundary in the plane through v, w".  That is not so for three rays, where the result is a basis; there `v` and `w` themselves are at a
right angle, and then `w` would be the removed ray.  The proof here covers both cases (`exchange`).
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare third same noSquare)
open EvenBases (mult used mem_used)
open ListedSigns (frameGraph)

namespace ParityBlocks

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)} {S : Finset V}

theorem card_symm4 {C D : Finset V} (hC : C.card = 3) (hD : D.card = 3) (i : (C ∩ D).card = 1) : (symmDiff C D).card = 4 := by
  have := symm_card C D; omega

/-- **The exchange does not give a geometric boundary.** -/
theorem exchange (sq : NoSquare (orthGraph x)) {B s t : Finset V} {v w u a b : V} (hs : (orthGraph x).IsNClique 3 s) (ht : (orthGraph x).IsNClique 3 t) (es : s = {v, u, a}) (et : t = {w, u, b}) (ab : a ≠ b)
    (au : a ≠ u) (bu : b ≠ u) (av : a ≠ v) (vu : v ≠ u) (bv : b ≠ v) (aB : a ∈ B) (bB : b ∈ B) (vB : v ∉ B) (g : Geometric x S B) : False := by
  have m1 : v ∈ s ∧ u ∈ s ∧ a ∈ s := by rw [es]; simp
  have m2 : u ∈ t ∧ b ∈ t := by rw [et]; simp
  have oau := hs.isClique m1.2.2 m1.2.1 au
  have oav := hs.isClique m1.2.2 m1.1 av
  have ovu := hs.isClique m1.1 m1.2.1 vu
  have obu := ht.isClique m2.2 m2.1 bu
  have no : ¬(orthGraph x).Adj a b := fun k => bv (sq a u b v au k obu.symm oav ovu.symm)
  have key : ∀ C D : Finset V, (orthGraph x).IsNClique 3 C → (orthGraph x).IsNClique 3 D → (C ∩ D).card = 1 → B = symmDiff C D → a ∈ C → a ∉ D → False := fun C D hC hD i e aC aD => by
    have bs : b ∈ symmDiff C D := e ▸ bB
    rcases mem_symmDiff.1 bs with ⟨bC, -⟩ | ⟨bD, bC⟩
    · exact no (hC.isClique aC bC ab)
    · obtain ⟨c, hc⟩ := card_eq_one.1 i
      have hc' : c ∈ C ∩ D := hc ▸ mem_singleton_self c
      obtain ⟨cC, cD⟩ := mem_inter.1 hc'
      have ca : a ≠ c := fun k => aD (k ▸ cD)
      have cb : b ≠ c := fun k => bC (k ▸ cC)
      have cu : c = u := sq a b c u ab (hC.isClique aC cC ca) (hD.isClique bD cD cb) oau obu
      subst cu
      have vC : v ∈ C := third sq hC aC cC ca oav ovu.symm
      have vD : v ∈ D := by
        by_contra k; exact vB (e ▸ mem_symmDiff.2 (Or.inl ⟨vC, k⟩))
      have : v ∈ C ∩ D := mem_inter.2 ⟨vC, vD⟩
      rw [hc, mem_singleton] at this; exact vu this
  rcases g with ⟨c, -⟩ | ⟨C, D, hC, hD, -, -, i, e⟩
  · exact no (c.isClique aB bB ab)
  · rcases mem_symmDiff.1 (e ▸ aB) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key C D hC hD i e h1 h2
    · exact key D C hD hC (by rwa [inter_comm]) (by rwa [symmDiff_comm]) h1 h2

/-- **057zzaz, section 1.** -/
theorem separated (hx : RealRays x) {b : ℕ} (b34 : b = 3 ∨ b = 4) (h : Exceptional x S b T) (small : ∀ T' ⊆ T, (boundary T').card ≠ 1 ∧ (boundary T').card ≠ 2)
    (min : ∀ T' ⊆ T, T'.card < T.card → ∀ b', 3 ≤ b' → b' ≤ b → ¬Exceptional x S b' T') : Separated T := by
  have sq := noSquare hx.1 hx.2
  have ap : ∀ v ∈ boundary T, ∀ w ∈ boundary T, ¬(frameGraph T).Adj v w := by
    rintro v hv w hw ⟨vw, t, ht, vt, wt⟩
    have i2 : 2 ≤ (boundary T ∩ t).card := by
      rw [← card_pair vw]; exact card_le_card (insert_subset (mem_inter.2 ⟨hv, vt⟩) (singleton_subset_iff.2 (mem_inter.2 ⟨hw, wt⟩)))
    have ct := (h.base t ht).card_eq
    have i3 : (boundary T ∩ t).card ≤ 3 := ct ▸ card_le_card inter_subset_right
    have e := boundary_erase ht
    have c := symm_card (boundary T) t
    have sm := small _ (erase_subset t T); have sz := h.size
    rw [e] at sm
    have : b = 3 ∧ (boundary T ∩ t).card = 3 ∨ b = 4 ∧ (boundary T ∩ t).card = 2 := by omega
    rcases this with ⟨b3, i⟩ | ⟨b4, i⟩
    · have e1 : boundary T ∩ t = t := eq_of_subset_of_card_le inter_subset_right (by omega)
      have e2 : boundary T ∩ t = boundary T := eq_of_subset_of_card_le inter_subset_left (by omega)
      have : boundary T = t := e2.symm.trans e1
      exact h.not (Or.inl ⟨this ▸ h.base t ht, this ▸ h.inside t ht⟩)
    · have c3 : (boundary (T.erase t)).card = 3 := by rw [e]; omega
      have g : Geometric x S (boundary (T.erase t)) := by
        by_contra k
        exact min _ (erase_subset _ _) (card_erase_lt_of_mem ht) 3 le_rfl (by omega) ⟨h.base.sub (erase_subset _ _), fun s hs => h.inside s (mem_of_mem_erase hs), c3, k⟩
      rcases g with ⟨g1, g2⟩ | ⟨C, D, hC, hD, -, -, i', e'⟩
      · refine h.not (Or.inr ⟨_, t, g1, h.base t ht, g2, h.inside t ht, ?_, by rw [e, symmDiff_symmDiff_cancel_right]⟩)
        have : boundary (T.erase t) ∩ t = t \ boundary T := by
          rw [e]; ext z; simp only [mem_inter, mem_symmDiff, mem_sdiff]; tauto
        have k := card_sdiff_add_card_inter t (boundary T)
        rw [inter_comm] at k; rw [this]; omega
      · have := card_symm4 hC.card_eq hD.card_eq i'
        rw [← e'] at this; omega
  refine ⟨ap, fun v hv w hw vw u ⟨h1, h2⟩ => ?_⟩
  obtain ⟨s, hs, t, ht, a, c, es, et, ac, ha, hc, hu, au, cu, av, cw, e⟩ := swap sq h.base hv hw vw ap h1 h2
  have card : (boundary ((T.erase s).erase t)).card = b := by
    have w1 : w ∈ (boundary T).erase v := mem_erase.2 ⟨vw.symm, hw⟩
    have c1 := card_erase_add_one hv; have c2 := card_erase_add_one w1
    rw [e, card_insert_of_notMem, card_insert_of_notMem, ← h.size]
    · omega
    · exact fun k => hc (mem_of_mem_erase (mem_of_mem_erase k))
    · rw [mem_insert, not_or]; exact ⟨ac, fun k => ha (mem_of_mem_erase (mem_of_mem_erase k))⟩
  have sub : (T.erase s).erase t ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
  have g : Geometric x S (boundary ((T.erase s).erase t)) := by
    by_contra k
    exact min _ sub ((card_erase_lt_of_mem ht).trans (card_erase_lt_of_mem hs)) b (by omega) le_rfl ⟨h.base.sub sub, fun r hr => h.inside r (sub hr), card, k⟩
  have cv : c ≠ v := fun k => hc (k ▸ hv)
  refine exchange sq (h.base s hs) (h.base t (mem_of_mem_erase ht)) es et ac au cu av h1.1 cv (by rw [e]; simp) (by rw [e]; simp) ?_ g
  rw [e]; simp [av.symm, cv.symm]

end ParityBlocks
