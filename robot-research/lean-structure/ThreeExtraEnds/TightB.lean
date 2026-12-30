import ThreeExtraEnds.TightA

/-!
# The tight case, one of `Dg`, `Dh` a single base: `Tight.single_g`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)} {Dh Dg : Finset (Finset V)}

namespace Tight
variable (Q : Tight G T h g p q S P C Dh Dg)
include Q

/-- `one` in the form used here. -/
theorem fin {B : Finset V} (hB : Dg = {B}) {c : Set V} (hc : Ind G c) (hp : ∀ v ∈ c, v ≠ p) (h1 : ∃ a ∈ B.erase g, a ∈ c)
    (hK : ∀ K ∈ far S P, ∃ v ∈ bd K, v ∈ c) : False := by
  obtain ⟨a, ha, hac⟩ := h1
  obtain ⟨a1, a2⟩ := Finset.mem_erase.1 ha
  exact Q.one hB a2 a1 hc hac (fun h => hp p h rfl) fun K hK' => by obtain ⟨v, h1, h2⟩ := hK K hK'; exact ⟨v, mem_bd.1 h1, h2⟩

/-- The singles of `far` other than `F`. -/
theorem fix_of {F : Finset (Finset V)} (hF : F ∈ far S P) (hs : ∀ K ∈ (far S P).erase F, K.card = 1) (hg : Dg.card = 1)
    (hb : 11 ≤ F.card ∨ (7 ≤ F.card ∧ 2 ≤ ((far S P).erase F).card) ∨ (9 ≤ F.card ∧ Dh.card ≠ 1) ∨ (4 ≤ ((far S P).erase F).card ∧ F.card ≠ 1)) : False := by
  refine Q.fix hF ?_
  obtain ⟨c1, c2, c3⟩ := Q.count
  have b := Q.bases
  have r2 := (Q.rho_one (Q.memP Q.mg) hg).1
  have hm := Q.mid_le
  have cc := Q.cost.2
  have e1 := Finset.add_sum_erase _ rho hF
  have e2 := Finset.add_sum_erase _ (fun K => K.card) hF
  have r3 : ∑ K ∈ (far S P).erase F, rho K = 3 * ((far S P).erase F).card := by
    rw [Finset.sum_congr rfl fun K hK => (Q.rho_one (mem_far.1 (Finset.mem_of_mem_erase hK)).1 (hs K hK)).1, Finset.sum_const, smul_eq_mul, mul_comm]
  have r4 : ∑ K ∈ (far S P).erase F, K.card = ((far S P).erase F).card := by
    rw [Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul, mul_one]
  have tF := Q.table (mem_far.1 hF).1
  have tD := Q.table (Q.memP Q.mh)
  rw [← e2, r4] at b
  rw [← e1, r3] at c1
  have hm' := hm (by omega)
  omega

set_option maxHeartbeats 2000000 in
/-- **One part with more than one base in `far`.** -/
theorem oneF {B : Finset V} (hB : Dg = {B}) {F : Finset (Finset V)} (hF : F ∈ far S P) (hF1 : F.card ≠ 1)
    (hs : ∀ K ∈ (far S P).erase F, K.card = 1) (hpB : p ∈ B → Dh.card ≠ 1) : False := by
  have hg1 : Dg.card = 1 := by rw [hB]; simp
  have big := Q.fix_of hF hs hg1
  have hG := Q.square
  have mg := Q.memP Q.mg
  have fF := (mem_far.1 hF).1
  have hFN := (mem_far.1 hF).2
  obtain ⟨B', hB', clB, bdB⟩ := Q.sing mg hg1
  obtain rfl : B' = B := by rw [hB] at hB'; exact (Finset.singleton_injective hB').symm
  have bdB' : B' = bd Dg := bdB.symm
  have tF := Q.table fF
  -- how many singles
  have hk : ((far S P).erase F).card ≤ 3 ∧ (Dh.card ≠ 1 → ((far S P).erase F).card ≤ 2 ∧ (F.card = 7 → ((far S P).erase F).card ≤ 1)) := by
    have h4 : ¬4 ≤ ((far S P).erase F).card := fun h => big (Or.inr (Or.inr (Or.inr ⟨h, hF1⟩)))
    obtain ⟨c1, c2, c3⟩ := Q.count
    have r2 := (Q.rho_one mg hg1).1
    have e1 := Finset.add_sum_erase _ rho hF
    have r3 : ∑ K ∈ (far S P).erase F, rho K = 3 * ((far S P).erase F).card := by
      rw [Finset.sum_congr rfl fun K hK => (Q.rho_one (mem_far.1 (Finset.mem_of_mem_erase hK)).1 (hs K hK)).1, Finset.sum_const, smul_eq_mul, mul_comm]
    have tD := Q.table (Q.memP Q.mh)
    omega
  have nF : Dg ≠ F := fun e => hF1 (e ▸ hg1)
  -- the singles
  have sg : ∀ K ∈ (far S P).erase F, ∃ L, Cl G L ∧ bd K = L ∧ K ∈ P ∧ K ≠ F ∧ Dg ≠ K := fun K hK => by
    obtain ⟨n, h1⟩ := Finset.mem_erase.1 hK
    obtain ⟨L, h2, h3, h4⟩ := Q.sing (mem_far.1 h1).1 (hs K hK)
    exact ⟨L, h3, h4, (mem_far.1 h1).1, n, fun e => (mem_far.1 h1).2 (e ▸ Q.mg)⟩
  by_cases hp : p ∈ B'
  · -- one ray of `B'` is left
    have hD := hpB hp
    obtain ⟨k1, k2⟩ := hk.2 hD
    have h9 : F.card = 5 ∨ F.card = 7 := by
      by_contra hn; exact big (by omega)
    obtain ⟨z, hz, z1, z2⟩ := Cl.nonempty_erase clB.1 g p
    have zb : z ∈ bd Dg := bdB' ▸ hz
    have pb : p ∈ bd Dg := bdB' ▸ hp
    have np : ∀ K ∈ P, Dg ≠ K → ∀ v ∈ bd K, v ≠ p := fun K hK n v hv e => Finset.disjoint_left.1 (Q.pdisj mg hK n) pb (e ▸ hv)
    obtain ⟨f1, f2⟩ := Q.hit mg fF nF hF1 zb (subset_refl (bd F))
    have hX2 : 2 ≤ ((bd F).filter fun u => ¬G.Adj z u).card := by omega
    have lf : ∀ K ∈ (far S P).erase F, 2 ≤ ((bd K).filter fun u => ¬G.Adj z u).card ∧ (bd K).card = 3 ∧ Cl G (bd K) := fun K hK => by
      obtain ⟨L, l1, l2, l3, l4, l5⟩ := sg K hK
      have := Cl.left hG l1 (subset_refl L) (z := z) fun hzL => Finset.disjoint_left.1 (Q.pdisj mg l3 l5) zb (l2 ▸ hzL)
      rw [l2]; exact ⟨by have := l1.1; omega, l1.1, l1⟩
    have hc3 : ((far S P).erase F).card = 0 ∨ ((far S P).erase F).card = 1 ∨ ((far S P).erase F).card = 2 := by omega
    rcases hc3 with e | e | e
    · obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < ((bd F).filter fun u => ¬G.Adj z u).card)
      obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
      refine Q.fin hB (ind_two x2) ?_ ⟨z, Finset.mem_erase.2 ⟨z1, hz⟩, by simp⟩ fun K hK => ?_
      · rintro v (rfl | rfl)
        · exact z2
        · exact np F fF nF _ x1
      · have : K = F := by
          by_contra n
          have := Finset.mem_erase.2 ⟨n, hK⟩
          rw [Finset.card_eq_zero.1 e] at this; simp at this
        exact ⟨x, this ▸ x1, by simp⟩
    · obtain ⟨K, hKe⟩ := Finset.card_eq_one.1 e
      have hK : K ∈ (far S P).erase F := by rw [hKe]; simp
      obtain ⟨L, l1, l2, l3, l4, l5⟩ := sg K hK
      obtain ⟨x, hx, y, hy, hxy⟩ := free_pair hG hX2 (lf K hK).1
      obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
      obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
      refine Q.fin hB (ind_three x2 y2 hxy) ?_ ⟨z, Finset.mem_erase.2 ⟨z1, hz⟩, by simp⟩ fun K' hK' => ?_
      · rintro v (rfl | rfl | rfl)
        · exact z2
        · exact np F fF nF _ x1
        · exact np K l3 l5 _ y1
      · by_cases n : K' = F
        · exact ⟨x, n ▸ x1, by simp⟩
        · have := Finset.mem_erase.2 ⟨n, hK'⟩
          rw [hKe, Finset.mem_singleton] at this
          exact ⟨y, this ▸ y1, by simp⟩
    · obtain ⟨K, K', nK, hKe⟩ := Finset.card_eq_two.1 e
      have hK : K ∈ (far S P).erase F := by rw [hKe]; simp
      have hK' : K' ∈ (far S P).erase F := by rw [hKe]; simp
      obtain ⟨L, l1, l2, l3, l4, l5⟩ := sg K hK
      obtain ⟨L', m1, m2, m3, m4, m5⟩ := sg K' hK'
      obtain ⟨o1, o2, o3⟩ := lf K hK
      obtain ⟨o4, o5, o6⟩ := lf K' hK'
      obtain ⟨x, hx, a, ha, b, hb, h1, h2, h3⟩ := pick2 hG o3.1 o6.1 o3.2 o6.2 (Q.dj l3 m3 nK subset_rfl subset_rfl)
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) o1 o4 hX2
        (fun y hy h => Q.dj fF l3 (Ne.symm l4) (Finset.filter_subset _ _) subset_rfl y hy h)
        (fun y hy h => Q.dj fF m3 (Ne.symm m4) (Finset.filter_subset _ _) subset_rfl y hy h)
      obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      refine Q.fin hB (ind_four x2 a2 h1 b2 h2 h3) ?_ ⟨z, Finset.mem_erase.2 ⟨z1, hz⟩, by simp⟩ fun K₂ hK₂ => ?_
      · rintro v (rfl | rfl | rfl | rfl)
        · exact z2
        · exact np F fF nF _ x1
        · exact np K l3 l5 _ a1
        · exact np K' m3 m5 _ b1
      · by_cases n : K₂ = F
        · exact ⟨x, n ▸ x1, by simp⟩
        · have := Finset.mem_erase.2 ⟨n, hK₂⟩
          rw [hKe] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact ⟨a, a1, by simp⟩
          · exact ⟨b, b1, by simp⟩
  · -- two rays of `B'` are left
    have hA : 2 ≤ (B'.erase g).card := by have := Finset.pred_card_le_card_erase (s := B') (a := g); have := clB.1; omega
    have npA : ∀ v ∈ B'.erase g, v ≠ p := fun v hv e => hp (e ▸ Finset.mem_of_mem_erase hv)
    have h9 : F.card ≤ 9 := by by_contra hn; exact big (by omega)
    have h7 : 7 ≤ F.card → ((far S P).erase F).card ≤ 1 := fun h => by by_contra hn; exact big (by omega)
    have hX := erase_card (X := bd F) p
    have subA : B'.erase g ⊆ bd Dg := bdB' ▸ Finset.erase_subset _ _
    have subX : (bd F).erase p ⊆ bd F := Finset.erase_subset _ _
    have hX2 : 2 ≤ ((bd F).erase p).card := by split_ifs at hX <;> omega
    have ex : ∀ {K}, K ∈ P → K ≠ F → (if p ∈ bd K then 1 else 0) + (if p ∈ bd F then 1 else 0) ≤ 1 := fun {K} hK n => Q.excl hK fF n p
    have kc : ∀ {K}, K ∈ (far S P).erase F → 2 ≤ ((bd K).erase p).card ∧ (p ∉ bd K → 3 ≤ ((bd K).erase p).card) := fun {K} hK => by
      obtain ⟨L, l1, l2, l3, l4, l5⟩ := sg K hK
      have h1 := erase_card (X := bd K) p
      have h2 : (bd K).card = 3 := l2 ▸ l1.1
      split_ifs at h1 with h3
      · exact ⟨by omega, fun h => absurd h3 h⟩
      · exact ⟨by omega, fun _ => by omega⟩
    have fin' : ∀ c : Set V, Ind G c → (∀ v ∈ c, v ∈ B'.erase g ∨ ∃ K ∈ far S P, v ∈ (bd K).erase p) → (∃ a ∈ B'.erase g, a ∈ c) →
        (∀ K ∈ far S P, ∃ v ∈ (bd K).erase p, v ∈ c) → False := fun c hc h1 h2 h3 =>
      Q.fin hB hc (fun v hv => (h1 v hv).elim (npA v) fun ⟨K, _, h⟩ => (Finset.mem_erase.1 h).1) h2 fun K hK => by
        obtain ⟨v, h4, h5⟩ := h3 K hK; exact ⟨v, Finset.mem_of_mem_erase h4, h5⟩
    have hc4 : ((far S P).erase F).card = 0 ∨ ((far S P).erase F).card = 1 ∨ ((far S P).erase F).card = 2 ∨ ((far S P).erase F).card = 3 := by omega
    rcases hc4 with e | e | e | e
    · obtain ⟨a, ha, x, hx, hax⟩ := free_pair hG hA hX2
      refine fin' _ (ind_two hax) ?_ ⟨a, ha, by simp⟩ fun K hK => ?_
      · rintro v (rfl | rfl)
        · exact Or.inl ha
        · exact Or.inr ⟨F, hF, hx⟩
      · have : K = F := by
          by_contra n
          have := Finset.mem_erase.2 ⟨n, hK⟩
          rw [Finset.card_eq_zero.1 e] at this; simp at this
        exact ⟨x, this ▸ hx, by simp⟩
    · obtain ⟨K, hKe⟩ := Finset.card_eq_one.1 e
      have hK : K ∈ (far S P).erase F := by rw [hKe]; simp
      have hKf := Finset.mem_of_mem_erase hK
      obtain ⟨L, l1, l2, l3, l4, l5⟩ := sg K hK
      subst l2
      obtain ⟨x, hx, a, ha, b, hb, h1, h2, h3⟩ := pick2 hG clB.1 l1.1 clB.2 l1.2 (Q.dj mg l3 l5 bdB'.subset subset_rfl)
        (Finset.erase_subset _ _) (Finset.erase_subset _ _) hA (kc hK).1 hX2
        (fun y hy h => Q.dj fF mg nF.symm subX bdB'.subset y hy h)
        (fun y hy h => Q.dj fF l3 (Ne.symm l4) subX subset_rfl y hy h)
      refine fin' _ (ind_three h1 h2 h3) ?_ ⟨a, ha, by simp⟩ fun K' hK' => ?_
      · rintro v (rfl | rfl | rfl)
        · exact Or.inr ⟨F, hF, hx⟩
        · exact Or.inl ha
        · exact Or.inr ⟨K, hKf, hb⟩
      · by_cases n : K' = F
        · exact ⟨x, n ▸ hx, by simp⟩
        · have := Finset.mem_erase.2 ⟨n, hK'⟩
          rw [hKe, Finset.mem_singleton] at this
          exact ⟨b, this ▸ hb, by simp⟩
    · -- the row 2,2,3 | 3
      have h5 : F.card = 5 := by by_contra hn; have := h7 (by omega); omega
      have hX3 : 3 ≤ ((bd F).erase p).card := by split_ifs at hX <;> omega
      have key : ∀ K K', K ∈ (far S P).erase F → K' ∈ (far S P).erase F → K ≠ K' → (∀ K₂ ∈ (far S P).erase F, K₂ = K ∨ K₂ = K') → p ∉ bd K' → False := by
        intro K K' hK hK' nK hall hpK
        obtain ⟨L, l1, l2, l3, l4, l5⟩ := sg K hK
        obtain ⟨L', m1, m2, m3, m4, m5⟩ := sg K' hK'
        subst l2; subst m2
        obtain ⟨c, h1, h2, h3, h4, h6, h8⟩ := rowA hG clB l1 m1 (Q.dj mg l3 l5 bdB'.subset subset_rfl) (Q.dj mg m3 m5 bdB'.subset subset_rfl)
          (Q.dj l3 m3 nK subset_rfl subset_rfl) (Finset.erase_subset g B') (Finset.erase_subset p _) (Finset.erase_subset p _) hA (kc hK).1 ((kc hK').2 hpK) hX3
          (Q.dj mg fF nF bdB'.subset subX) (Q.dj l3 fF l4 subset_rfl subX) (Q.dj m3 fF m4 subset_rfl subX)
          (Q.cap5 mg fF nF h5 bdB'.subset subX) (Q.cap5 l3 fF l4 h5 subset_rfl subX) (Q.cap5 m3 fF m4 h5 subset_rfl subX)
        refine fin' c h1 (fun v hv => ?_) h3 fun K₂ hK₂ => ?_
        · rcases h2 v hv with h | h | h | h
          · exact Or.inl h
          · exact Or.inr ⟨K, Finset.mem_of_mem_erase hK, h⟩
          · exact Or.inr ⟨K', Finset.mem_of_mem_erase hK', h⟩
          · exact Or.inr ⟨F, hF, h⟩
        · by_cases n : K₂ = F
          · exact n ▸ h8
          · rcases hall K₂ (Finset.mem_erase.2 ⟨n, hK₂⟩) with rfl | rfl <;> assumption
      obtain ⟨K, K', nK, hKe⟩ := Finset.card_eq_two.1 e
      have hK : K ∈ (far S P).erase F := by rw [hKe]; simp
      have hK' : K' ∈ (far S P).erase F := by rw [hKe]; simp
      by_cases hpK : p ∈ bd K'
      · refine key K' K hK' hK nK.symm (fun K₂ h => by rw [hKe] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; exact h.symm) fun h => ?_
        have := Q.excl (sg K hK).choose_spec.2.2.1 (sg K' hK').choose_spec.2.2.1 nK p
        rw [ite_eq_left h, ite_eq_left hpK] at this; omega
      · exact key K K' hK hK' nK (fun K₂ h => by rw [hKe] at h; simpa using h) hpK
    · -- the rows 2,2,3,3 | 5 and 2,3,3,3 | 3
      have h5 : F.card = 5 := by by_contra hn; have := h7 (by omega); omega
      have hb5 : (bd F).card = 5 := by omega
      have key : ∀ K₁ K₂ K₃, K₁ ∈ (far S P).erase F → K₂ ∈ (far S P).erase F → K₃ ∈ (far S P).erase F → K₁ ≠ K₂ → K₁ ≠ K₃ → K₂ ≠ K₃ →
          (∀ K ∈ (far S P).erase F, K = K₁ ∨ K = K₂ ∨ K = K₃) → p ∉ bd K₂ → p ∉ bd K₃ → False := by
        intro K₁ K₂ K₃ hK₁ hK₂ hK₃ n12 n13 n23 hall hp2 hp3
        obtain ⟨L, l1, l2, l3, l4, l5⟩ := sg K₁ hK₁
        obtain ⟨L', m1, m2, m3, m4, m5⟩ := sg K₂ hK₂
        obtain ⟨L'', o1, o2, o3, o4, o5⟩ := sg K₃ hK₃
        subst l2; subst m2; subst o2
        have fin2 : ∀ {c : Set V}, Ind G c → (∀ v ∈ c, v ∈ B'.erase g ∨ v ∈ (bd K₁).erase p ∨ v ∈ (bd K₂).erase p ∨ v ∈ (bd K₃).erase p ∨ v ∈ (bd F).erase p) →
            (∃ v ∈ B'.erase g, v ∈ c) → (∃ v ∈ (bd K₁).erase p, v ∈ c) → (∃ v ∈ (bd K₂).erase p, v ∈ c) → (∃ v ∈ (bd K₃).erase p, v ∈ c) →
            (∃ v ∈ (bd F).erase p, v ∈ c) → False := fun {c} h1 h2 h3 h4 h5 h6 h7 => by
          refine fin' c h1 (fun v hv => ?_) h3 fun K hK => ?_
          · rcases h2 v hv with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr ⟨K₁, Finset.mem_of_mem_erase hK₁, h⟩
            · exact Or.inr ⟨K₂, Finset.mem_of_mem_erase hK₂, h⟩
            · exact Or.inr ⟨K₃, Finset.mem_of_mem_erase hK₃, h⟩
            · exact Or.inr ⟨F, hF, h⟩
          · by_cases n : K = F
            · exact n ▸ h7
            · rcases hall K (Finset.mem_erase.2 ⟨n, hK⟩) with rfl | rfl | rfl <;> assumption
        by_cases hp1 : p ∈ bd K₁
        · have hX5 : 5 ≤ ((bd F).erase p).card := by
            have := ex l3 l4
            rw [ite_eq_left hp1] at this
            split_ifs at this hX <;> omega
          obtain ⟨c, h1, h2, h3, h4, h5, h6, h7⟩ := row4 hG fitB (fun g => Rows.RowB.choice) (by norm_num) clB l1 m1 o1
            (Q.dj mg l3 l5 bdB'.subset subset_rfl) (Q.dj mg m3 m5 bdB'.subset subset_rfl) (Q.dj mg o3 o5 bdB'.subset subset_rfl)
            (Q.dj l3 m3 n12 subset_rfl subset_rfl) (Q.dj l3 o3 n13 subset_rfl subset_rfl) (Q.dj m3 o3 n23 subset_rfl subset_rfl)
            (Finset.erase_subset g B') (Finset.erase_subset p _) (Finset.erase_subset p _) (Finset.erase_subset p _) hA (kc hK₁).1 ((kc hK₂).2 hp2) ((kc hK₃).2 hp3) hX5
            (Q.dj mg fF nF bdB'.subset subX) (Q.dj l3 fF l4 subset_rfl subX) (Q.dj m3 fF m4 subset_rfl subX) (Q.dj o3 fF o4 subset_rfl subX)
            (Q.cap5 mg fF nF h5 bdB'.subset subX) (Q.cap5 l3 fF l4 h5 subset_rfl subX) (Q.cap5 m3 fF m4 h5 subset_rfl subX) (Q.cap5 o3 fF o4 h5 subset_rfl subX)
          exact fin2 h1 h2 h3 h4 h5 h6 h7
        · have hX3 : 3 ≤ ((bd F).erase p).card := by split_ifs at hX <;> omega
          obtain ⟨c, h1, h2, h3, h4, h5, h6, h7⟩ := row4 hG fitT (fun g => Rows.RowT.choice) (by norm_num) clB l1 m1 o1
            (Q.dj mg l3 l5 bdB'.subset subset_rfl) (Q.dj mg m3 m5 bdB'.subset subset_rfl) (Q.dj mg o3 o5 bdB'.subset subset_rfl)
            (Q.dj l3 m3 n12 subset_rfl subset_rfl) (Q.dj l3 o3 n13 subset_rfl subset_rfl) (Q.dj m3 o3 n23 subset_rfl subset_rfl)
            (Finset.erase_subset g B') (Finset.erase_subset p _) (Finset.erase_subset p _) (Finset.erase_subset p _) hA ((kc hK₁).2 hp1) ((kc hK₂).2 hp2) ((kc hK₃).2 hp3) hX3
            (Q.dj mg fF nF bdB'.subset subX) (Q.dj l3 fF l4 subset_rfl subX) (Q.dj m3 fF m4 subset_rfl subX) (Q.dj o3 fF o4 subset_rfl subX)
            (Q.cap5 mg fF nF h5 bdB'.subset subX) (Q.cap5 l3 fF l4 h5 subset_rfl subX) (Q.cap5 m3 fF m4 h5 subset_rfl subX) (Q.cap5 o3 fF o4 h5 subset_rfl subX)
          exact fin2 h1 h2 h3 h4 h5 h6 h7
      obtain ⟨K₁, K₂, K₃, n12, n13, n23, hKe⟩ := Finset.card_eq_three.1 e
      have h1 : K₁ ∈ (far S P).erase F := by rw [hKe]; simp
      have h2 : K₂ ∈ (far S P).erase F := by rw [hKe]; simp
      have h3 : K₃ ∈ (far S P).erase F := by rw [hKe]; simp
      have hall : ∀ K ∈ (far S P).erase F, K = K₁ ∨ K = K₂ ∨ K = K₃ := fun K h => by rw [hKe] at h; simpa using h
      have mP : ∀ {K}, K ∈ (far S P).erase F → K ∈ P := fun h => (mem_far.1 (Finset.mem_of_mem_erase h)).1
      have x12 := Q.excl (mP h1) (mP h2) n12 p
      have x13 := Q.excl (mP h1) (mP h3) n13 p
      have x23 := Q.excl (mP h2) (mP h3) n23 p
      by_cases y2 : p ∈ bd K₂
      · refine key K₂ K₁ K₃ h2 h1 h3 n12.symm n23 n13 (fun K h => by have := hall K h; tauto) (fun h => ?_) fun h => ?_
        · rw [ite_eq_left h, ite_eq_left y2] at x12; omega
        · rw [ite_eq_left h, ite_eq_left y2] at x23; omega
      by_cases y3 : p ∈ bd K₃
      · refine key K₃ K₁ K₂ h3 h1 h2 n13.symm n23.symm n12 (fun K h => by have := hall K h; tauto) (fun h => ?_) fun h => ?_
        · rw [ite_eq_left h, ite_eq_left y3] at x13; omega
        · exact y2 h
      · exact key K₁ K₂ K₃ h1 h2 h3 n12 n13 n23 hall y2 y3

set_option maxHeartbeats 2000000 in
/-- **Two parts with more than one base in `far`.** -/
theorem twoF {B : Finset V} (hB : Dg = {B}) (hh : Dh.card = 1) {F J : Finset (Finset V)} (hF : F ∈ far S P) (hJ : J ∈ far S P) (nFJ : F ≠ J)
    (hF1 : F.card ≠ 1) (hJ1 : J.card ≠ 1) (hp : p ∉ B) : False := by
  have hg1 : Dg.card = 1 := by rw [hB]; simp
  have hG := Q.square
  have mg := Q.memP Q.mg
  have fF := (mem_far.1 hF).1
  have fJ := (mem_far.1 hJ).1
  obtain ⟨B', hB', clB, bdB⟩ := Q.sing mg hg1
  obtain rfl : B' = B := by rw [hB] at hB'; exact (Finset.singleton_injective hB').symm
  have bdB' : B' = bd Dg := bdB.symm
  have tF := Q.table fF
  have tJ := Q.table fJ
  have hJ' := Finset.mem_erase.2 ⟨nFJ.symm, hJ⟩
  -- at most one more part, a single one
  set O := ((far S P).erase F).erase J with hO
  have hk : F.card ≤ 7 ∧ J.card ≤ 7 ∧ O.card ≤ 1 ∧ (∀ K ∈ O, K.card = 1) ∧ (O.card = 1 → F.card = 5 ∧ J.card = 5) := by
    obtain ⟨c1, c2, c3⟩ := Q.count
    have r2 := (Q.rho_one mg hg1).1
    have r1 := (Q.rho_one (Q.memP Q.mh) hh).1
    have e1 := Finset.add_sum_erase _ rho hF
    have e2 := Finset.add_sum_erase _ rho hJ'
    have mP : ∀ K ∈ O, K ∈ P := fun K hK => (mem_far.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK))).1
    have h3 := Finset.card_nsmul_le_sum O rho 3 fun D hD => by have := Q.table (mP D hD); omega
    rw [smul_eq_mul] at h3
    change _ ≤ ∑ x ∈ O, rho x at h3
    rw [← hO] at e2
    refine ⟨by omega, by omega, by omega, fun K hK => ?_, fun h => by omega⟩
    have := Finset.single_le_sum (f := rho) (fun _ _ => Nat.zero_le _) hK
    have := Q.table (mP K hK)
    omega
  obtain ⟨hF7, hJ7, hO1, hOs, hO5⟩ := hk
  have nF : Dg ≠ F := fun e => hF1 (e ▸ hg1)
  have nJ : Dg ≠ J := fun e => hJ1 (e ▸ hg1)
  have hA : 2 ≤ (B'.erase g).card := by have := Finset.pred_card_le_card_erase (s := B') (a := g); have := clB.1; omega
  have npA : ∀ v ∈ B'.erase g, v ≠ p := fun v hv e => hp (e ▸ Finset.mem_of_mem_erase hv)
  have subA : B'.erase g ⊆ bd Dg := bdB' ▸ Finset.erase_subset _ _
  have sub : ∀ D : Finset (Finset V), (bd D).erase p ⊆ bd D := fun D => Finset.erase_subset _ _
  have ex := Q.excl fF fJ nFJ p
  have eF := erase_card (X := bd F) p
  have eJ := erase_card (X := bd J) p
  have part : ∀ K ∈ far S P, K = F ∨ K = J ∨ K ∈ O := fun K hK => by
    by_cases n : K = F
    · exact Or.inl n
    by_cases n' : K = J
    · exact Or.inr (Or.inl n')
    · exact Or.inr (Or.inr (Finset.mem_erase.2 ⟨n', Finset.mem_erase.2 ⟨n, hK⟩⟩))
  have fin' : ∀ c : Set V, Ind G c → (∀ v ∈ c, v ∈ B'.erase g ∨ ∃ K, v ∈ (bd K).erase p) → (∃ a ∈ B'.erase g, a ∈ c) →
      (∀ K ∈ far S P, ∃ v ∈ (bd K).erase p, v ∈ c) → False := fun c hc h1 h2 h3 =>
    Q.fin hB hc (fun v hv => (h1 v hv).elim (npA v) fun ⟨K, h⟩ => (Finset.mem_erase.1 h).1) h2 fun K hK => by
      obtain ⟨v, h4, h5⟩ := h3 K hK; exact ⟨v, Finset.mem_of_mem_erase h4, h5⟩
  have hO2 : O.card = 0 ∨ O.card = 1 := by omega
  rcases hO2 with e | e
  · -- no single part
    have bad : ∀ D ∈ P, Dg ≠ D → D.card ≠ 1 → D.card ≤ 7 → 5 ≤ (bd D).card →
        (B'.filter fun a => (((bd D).erase p).filter fun x => ¬G.Adj a x).card ≤ 1).card ≤ (if p ∈ bd D then 1 else 0) := fun D hD n h1 h7 h5 => by
      have hc := erase_card (X := bd D) p
      split_ifs at hc ⊢ with hpD
      · exact few_bad hG clB.1 clB.2 (by omega) fun v hv hvB => Q.dj hD mg n.symm (sub D) bdB'.subset v hv hvB
      · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a ha hle => ?_)).le
        have := Q.hit mg hD n h1 (bdB' ▸ ha) (sub D)
        omega
    have bF := bad F fF nF hF1 hF7 (by omega)
    have bJ := bad J fJ nJ hJ1 hJ7 (by omega)
    obtain ⟨a, ha, a1, a2⟩ : ∃ a ∈ B'.erase g, 2 ≤ (((bd F).erase p).filter fun x => ¬G.Adj a x).card ∧ 2 ≤ (((bd J).erase p).filter fun x => ¬G.Adj a x).card := by
      by_contra! hcon
      have hs : B'.erase g ⊆ (B'.filter fun a => (((bd F).erase p).filter fun x => ¬G.Adj a x).card ≤ 1) ∪
          (B'.filter fun a => (((bd J).erase p).filter fun x => ¬G.Adj a x).card ≤ 1) := fun a ha => by
        by_cases k : 2 ≤ (((bd F).erase p).filter fun x => ¬G.Adj a x).card
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase ha, by have := hcon a ha k; omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase ha, by omega⟩)
      have := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := free_pair hG a1 a2
    obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
    obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
    refine fin' _ (ind_three x2 y2 hxy) ?_ ⟨a, ha, by simp⟩ fun K hK => ?_
    · rintro v (rfl | rfl | rfl)
      · exact Or.inl ha
      · exact Or.inr ⟨F, x1⟩
      · exact Or.inr ⟨J, y1⟩
    · rcases part K hK with rfl | rfl | h
      · exact ⟨x, x1, by simp⟩
      · exact ⟨y, y1, by simp⟩
      · rw [Finset.card_eq_zero.1 e] at h; simp at h
  · -- one single part: the rows 2,2 | 5,5 and 2,3 | 4,5
    obtain ⟨f5, j5⟩ := hO5 e
    obtain ⟨K, hKe⟩ := Finset.card_eq_one.1 e
    have hK : K ∈ O := by rw [hKe]; simp
    obtain ⟨n1, hK2⟩ := Finset.mem_erase.1 hK
    obtain ⟨n2, hKf⟩ := Finset.mem_erase.1 hK2
    have fK := (mem_far.1 hKf).1
    obtain ⟨L, -, clL, bL⟩ := Q.sing fK (hOs K hK)
    subst bL
    have nK : Dg ≠ K := fun e => (mem_far.1 hKf).2 (e ▸ Q.mg)
    have eK := erase_card (X := bd K) p
    have cK := clL.1
    have dBK := Q.dj mg fK nK bdB'.subset (subset_refl (bd K))
    have fin3 : ∀ {c : Set V}, Ind G c → (∀ v ∈ c, v ∈ B'.erase g ∨ v ∈ (bd K).erase p ∨ v ∈ (bd F).erase p ∨ v ∈ (bd J).erase p) →
        (∃ v ∈ B'.erase g, v ∈ c) → (∃ v ∈ (bd K).erase p, v ∈ c) → (∃ v ∈ (bd F).erase p, v ∈ c) → (∃ v ∈ (bd J).erase p, v ∈ c) → False :=
      fun {c} h1 h2 h3 h4 h5 h6 => by
        refine fin' c h1 (fun v hv => ?_) h3 fun K' hK' => ?_
        · rcases h2 v hv with h | h | h | h
          · exact Or.inl h
          · exact Or.inr ⟨K, h⟩
          · exact Or.inr ⟨F, h⟩
          · exact Or.inr ⟨J, h⟩
        · rcases part K' hK' with rfl | rfl | h
          · exact h5
          · exact h6
          · rw [hKe, Finset.mem_singleton] at h; exact h ▸ h4
    have dAF := Q.dj mg fF nF bdB'.subset (sub F)
    have dAJ := Q.dj mg fJ nJ bdB'.subset (sub J)
    have dKF := Q.dj fK fF n2 (subset_refl (bd K)) (sub F)
    have dKJ := Q.dj fK fJ n1 (subset_refl (bd K)) (sub J)
    have dFJ := Q.dj fF fJ nFJ (sub F) (sub J)
    have cAF := Q.cap5 mg fF nF f5 bdB'.subset (sub F)
    have cAJ := Q.cap5 mg fJ nJ j5 bdB'.subset (sub J)
    have cKF := Q.cap5 fK fF n2 f5 (subset_refl (bd K)) (sub F)
    have cKJ := Q.cap5 fK fJ n1 j5 (subset_refl (bd K)) (sub J)
    have cFJ := Q.cap5 fF fJ nFJ j5 (sub F) (sub J)
    have cJF := Q.cap5 fJ fF nFJ.symm f5 (sub J) (sub F)
    have xF := Q.excl fK fF n2 p
    have xJ := Q.excl fK fJ n1 p
    by_cases hpK : p ∈ bd K
    · rw [ite_eq_left hpK] at xF xJ eK
      obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := row2 hG fitC (fun g => Rows.RowC.choice) (by norm_num) (by norm_num) clB clL dBK (Finset.erase_subset g B')
        (Finset.erase_subset p _) hA (by omega) (by omega) (by omega) dAF dKF dAJ dKJ dFJ cAF cKF cJF cAJ cKJ cFJ
      exact fin3 h1 h2 h3 h4 h5 h6
    · rw [ite_eq_right hpK] at xF xJ eK
      by_cases hpF : p ∈ bd F
      · rw [ite_eq_left hpF] at ex eF
        obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := row2 hG fitD (fun g => Rows.RowD.choice) (by norm_num) (by norm_num) clB clL dBK (Finset.erase_subset g B')
          (Finset.erase_subset p _) hA (by omega) (by omega) (by omega) dAF dKF dAJ dKJ dFJ cAF cKF cJF cAJ cKJ cFJ
        exact fin3 h1 h2 h3 h4 h5 h6
      · rw [ite_eq_right hpF] at ex eF
        have : 4 ≤ ((bd J).erase p).card := by split_ifs at eJ <;> omega
        obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := row2 hG fitD (fun g => Rows.RowD.choice) (by norm_num) (by norm_num) clB clL dBK (Finset.erase_subset g B')
          (Finset.erase_subset p _) hA (by omega) this (by omega) dAJ dKJ dAF dKF dFJ.symm cAJ cKJ cFJ cAF cKF cJF
        exact fin3 h1 (fun v hv => by have := h2 v hv; tauto) h3 h4 h6 h5

/-- **`Dg` a single base** and `p` not in it, or `Dh` not single. -/
theorem single_g (hg : Dg.card = 1) (hor : p ∉ bd Dg ∨ Dh.card ≠ 1) : False := by
  obtain ⟨B, hB, clB, bdB⟩ := Q.sing (Q.memP Q.mg) hg
  rw [bdB] at hor
  have ng : ¬Inside g Dg := fun hi => Two.inside_ne hi hg
  by_cases hall : ∀ K ∈ far S P, K.card = 1
  · by_cases h6 : (far S P).card ≤ 6
    · exact Q.few ng hg hall h6
    by_cases hh : Dh.card = 1
    · exact Q.many hh hg hall (by omega)
    · obtain ⟨c1, c2, c3⟩ := Q.count
      have r2 := (Q.rho_one (Q.memP Q.mg) hg).1
      have r3 : ∑ K ∈ far S P, rho K = 3 * (far S P).card := by
        rw [Finset.sum_congr rfl fun K hK => (Q.rho_one (mem_far.1 hK).1 (hall K hK)).1, Finset.sum_const, smul_eq_mul, mul_comm]
      have := Q.table (Q.memP Q.mh)
      omega
  push Not at hall
  obtain ⟨F, hF, hF1⟩ := hall
  by_cases hs : ∀ K ∈ (far S P).erase F, K.card = 1
  · exact Q.oneF hB hF hF1 hs fun hp => hor.resolve_left (not_not.2 hp)
  push Not at hs
  obtain ⟨J, hJ, hJ1⟩ := hs
  obtain ⟨n, hJ⟩ := Finset.mem_erase.1 hJ
  have hh : Dh.card = 1 := by
    by_contra hh
    obtain ⟨c1, c2, c3⟩ := Q.count
    have e1 := Finset.add_sum_erase _ rho hF
    have e2 := Finset.add_sum_erase _ rho (Finset.mem_erase.2 ⟨n, hJ⟩)
    have := Q.table (Q.memP Q.mh)
    have := Q.table (Q.memP Q.mg)
    have := Q.table (mem_far.1 hF).1
    have := Q.table (mem_far.1 hJ).1
    omega
  exact Q.twoF hB hh hF hJ n.symm hF1 hJ1 (hor.resolve_right fun h => h hh)

end Tight

/-- **The tight case with a single base touched by `h` or `g`.** -/
theorem Tight.no_single (Q : Tight G T h g p q S P C Dh Dg) (h1 : Dh.card = 1 ∨ Dg.card = 1) : False := by
  by_cases hg : Dg.card = 1
  · by_cases hor : p ∉ bd Dg ∨ Dh.card ≠ 1
    · exact Q.single_g hg hor
    push Not at hor
    obtain ⟨hp, hh⟩ := hor
    by_cases hq : q ∉ bd Dh
    · exact Q.swap.single_g hh (Or.inl hq)
    push Not at hq
    -- `h`, `p`, `g`, `q` is a ring of four
    have mh := Q.memP Q.mh
    have mg := Q.memP Q.mg
    obtain ⟨B, hB, clB, bB⟩ := Q.sing mh hh
    obtain ⟨B', hB', clB', bB'⟩ := Q.sing mg hg
    have hhB : h ∈ bd Dh := by
      obtain ⟨A, hA, -, -, a, -⟩ := Q.th
      rw [bB]; rw [hB, Finset.mem_singleton] at hA; exact hA ▸ a
    have hgB : g ∈ bd Dg := by
      obtain ⟨A, hA, -, -, a, -⟩ := Q.tg
      rw [bB']; rw [hB', Finset.mem_singleton] at hA; exact hA ▸ a
    have ne : ∀ {a b}, a ∈ bd Dh → b ∈ bd Dg → a ≠ b := fun h1 h2 e => Finset.disjoint_left.1 (Q.pdisj mh mg Q.ne) h1 (e ▸ h2)
    have B1 := (part_mem Q.strict mh (show B ∈ Dh by rw [hB]; simp)).1
    have B2 := (part_mem Q.strict mg (show B' ∈ Dg by rw [hB']; simp)).1
    have sh : ∀ {v : V} {D : Finset (Finset V)}, D ∈ P → Touch S v D → IsShared T v := fun hD ⟨A, hA, X, n, a, b, r⟩ =>
      ⟨A, (part_mem Q.strict hD hA).1, X, r.elim (fun r => (part_mem Q.strict hD r).1) fun r => Q.strict.parts.sub r, n, a, b⟩
    have hq' : q ≠ h := fun e => Q.two.priv_q (e ▸ sh mh Q.th)
    have hp' : p ≠ g := fun e => Q.two.priv_p (e ▸ sh mg Q.tg)
    rcases Q.square h p g q Q.two.adj_h (clB'.2 p (bB' ▸ hp) g (bB' ▸ hgB) hp') Q.two.adj_g (clB.2 q (bB ▸ hq) h (bB ▸ hhB) hq') with e | e
    · exact ne hhB hgB e
    · exact ne hq hp e.symm
  · exact Q.swap.single_g (h1.resolve_right hg) (Or.inr hg)

end ThreeExtraEnds
