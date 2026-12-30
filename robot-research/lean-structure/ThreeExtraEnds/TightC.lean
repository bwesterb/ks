import ThreeExtraEnds.TightB

/-!
# The tight case, `Dh` and `Dg` with more than one base; `no_tight`

`U` = the boundary rays of the parts in `N` that lie in no base of `S`; one of them, not `p` or `q`, finishes `N` (`Tight.ray`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)} {Dh Dg : Finset (Finset V)}

/-- `X` without `p` and `q`. -/
noncomputable def wo (p q : V) (X : Finset V) : Finset V := (X.erase p).erase q

theorem mem_wo {X : Finset V} {v : V} : v ∈ wo p q X ↔ v ∈ X ∧ v ≠ p ∧ v ≠ q := by simp only [wo, Finset.mem_erase]; tauto

theorem wo_sub (X : Finset V) : wo p q X ⊆ X := fun v hv => (mem_wo.1 hv).1

theorem card_wo (X : Finset V) : X.card ≤ (wo p q X).card + (if p ∈ X then 1 else 0) + (if q ∈ X then 1 else 0) := by
  have h1 := Tight.erase_card (X := X) p
  have h2 := Tight.erase_card (X := X.erase p) q
  have h3 : (if q ∈ X.erase p then 1 else 0) ≤ (if q ∈ X then 1 else 0) := by
    split_ifs with a b
    · exact le_rfl
    · exact absurd (Finset.mem_of_mem_erase a) b
    all_goals omega
  unfold wo; omega

/-- A clique of three keeps two rays, or it contains `p` and `q`. -/
theorem wo_clique {L : Finset V} (h3 : L.card = 3) : 2 ≤ (wo p q L).card ∨ (p ∈ L ∧ q ∈ L ∧ p ≠ q) := by
  by_cases e : p ∈ L ∧ q ∈ L ∧ p ≠ q
  · exact Or.inr e
  left
  by_cases e' : p = q
  · subst e'
    have : wo p p L = L.erase p := by ext v; rw [mem_wo, Finset.mem_erase]; tauto
    rw [this]
    have := Finset.pred_card_le_card_erase (s := L) (a := p)
    omega
  · have := card_wo (p := p) (q := q) L
    split_ifs at this <;> first | omega | tauto

namespace Tight
variable (Q : Tight G T h g p q S P C Dh Dg)
include Q

/-- `ray` in the form used here. -/
theorem fin2 {D : Finset (Finset V)} (hD : D ∈ nbh (baseGraph V) P S) {c : Set V} (hc : Ind G c) (hp : ∀ v ∈ c, v ≠ p ∧ v ≠ q)
    (h1 : ∃ y ∈ slot S D, y ∈ c) (hK : ∀ K ∈ far S P, ∃ v ∈ bd K, v ∈ c) : False := by
  obtain ⟨y, hy, hyc⟩ := h1
  obtain ⟨y1, y2⟩ := mem_slot.1 hy
  exact Q.ray hD y1 y2 hc hyc (fun e => (hp p e).1 rfl) (fun e => (hp q e).2 rfl) fun K hK' => by
    obtain ⟨v, h1, h2⟩ := hK K hK'; exact ⟨v, mem_bd.1 h1, h2⟩

/-- **A part with more slots than hits.** -/
theorem roomy (hh : Dh.card ≠ 1) (hg : Dg.card ≠ 1) (hk : 3 ≤ ∑ K ∈ far S P, rho K) : ∃ D ∈ nbh (baseGraph V) P S,
    (D.card = 1 ∧ 2 ≤ (slot S D).card) ∨ (D.card ≠ 1 ∧ D.card ≤ 2 * (slot S D).card) := by
  by_contra! hcon
  obtain ⟨c1, c2, c3⟩ := Q.count
  have tD := Q.table (Q.memP Q.mh)
  have tG := Q.table (Q.memP Q.mg)
  have s1 := Q.slots
  have m := Q.card_mid
  have d1 := (hcon Dh Q.mh).2 hh
  have d2 := (hcon Dg Q.mg).2 hg
  have e1 := Q.slot_lt Q.mh
  have e2 := Q.slot_lt Q.mg
  have hmid : ∀ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, (bd D).card = 3 ∧ (slot S D).card ≤ 1 := fun D hD => by
    have h1 := Finset.single_le_sum (f := rho) (fun _ _ => Nat.zero_le _) hD
    have t := Q.table (Q.memP (Q.mid_mem hD).1)
    have := (hcon D (Q.mid_mem hD).1).1
    omega
  have f1 : ∑ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, (bd D).card = 3 * (((nbh (baseGraph V) P S).erase Dh).erase Dg).card := by
    rw [Finset.sum_congr rfl fun D hD => (hmid D hD).1, Finset.sum_const, smul_eq_mul, mul_comm]
  have f2 := Finset.sum_le_card_nsmul (((nbh (baseGraph V) P S).erase Dh).erase Dg) (fun D => (slot S D).card) 1 fun D hD => (hmid D hD).2
  rw [smul_eq_mul] at f2
  omega

/-- All slots. -/
noncomputable def _root_.ThreeExtraEnds.allSlots (S : Finset (Finset V)) (P : Finset (Finset (Finset V))) : Finset V :=
  (nbh (baseGraph V) P S).biUnion (slot S)

theorem slots_card : (allSlots S P).card = (slot S Dh).card + (slot S Dg).card + ∑ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, (slot S D).card := by
  unfold allSlots
  rw [Finset.card_biUnion (t := slot S) fun D hD D' hD' n => show Disjoint (slot S D) (slot S D') from
    (Q.pdisj (Q.memP hD) (Q.memP hD') n).mono Finset.sdiff_subset Finset.sdiff_subset]
  have k3 := Finset.add_sum_erase _ (fun D => (slot S D).card) Q.mh
  have k4 := Finset.add_sum_erase _ (fun D => (slot S D).card) (Finset.mem_erase.2 ⟨Q.ne.symm, Q.mg⟩)
  omega

theorem slots_dj {K : Finset (Finset V)} (hK : K ∈ far S P) {X : Finset V} (hX : X ⊆ bd K) : Dj (allSlots S P) X := fun v h1 h2 => by
  obtain ⟨D, hD, h1⟩ := Finset.mem_biUnion.1 h1
  exact Q.dj (Q.memP hD) (mem_far.1 hK).1 (fun e => (mem_far.1 hK).2 (e ▸ hD)) (Finset.sdiff_subset (s := bd D)) hX v h1 h2

/-- At least three slots; at least seven when both parts have at least five boundary rays. -/
theorem slots_ge (hh : Dh.card ≠ 1) (hg : Dg.card ≠ 1) : 3 ≤ (allSlots S P).card ∧ ((bd Dh).card + (bd Dg).card ≤ (allSlots S P).card + 3) := by
  rw [Q.slots_card]
  obtain ⟨c1, c2, c3⟩ := Q.count
  have tD := Q.table (Q.memP Q.mh)
  have tG := Q.table (Q.memP Q.mg)
  have s1 := Q.slots
  have m := Q.card_mid
  have hmid : ∀ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, 3 ≤ (bd D).card := fun D hD => by
    have h1 := Finset.single_le_sum (f := rho) (fun _ _ => Nat.zero_le _) hD
    have t := Q.table (Q.memP (Q.mid_mem hD).1)
    omega
  have f2 := Finset.card_nsmul_le_sum (((nbh (baseGraph V) P S).erase Dh).erase Dg) (fun D => (bd D).card) 3 hmid
  rw [smul_eq_mul] at f2
  omega

set_option maxHeartbeats 2000000 in
/-- **The tight case with two parts of more than one base.** -/
theorem both_big (hh : Dh.card ≠ 1) (hg : Dg.card ≠ 1) : False := by
  have hG := Q.square
  obtain ⟨c1, c2, c3⟩ := Q.count
  have tD := Q.table (Q.memP Q.mh)
  have tG := Q.table (Q.memP Q.mg)
  obtain ⟨u1, u2⟩ := Q.slots_ge hh hg
  have mU : ∀ {y}, y ∈ allSlots S P → ∃ D ∈ nbh (baseGraph V) P S, y ∈ slot S D := fun hy => Finset.mem_biUnion.1 hy
  have cU := card_wo (p := p) (q := q) (allSlots S P)
  have r3 := Finset.card_nsmul_le_sum (far S P) rho 3 fun D hD => by have := Q.table (mem_far.1 hD).1; omega
  rw [smul_eq_mul] at r3
  change _ ≤ ∑ x ∈ far S P, rho x at r3
  by_cases hs : ∃ F ∈ far S P, F.card ≠ 1
  · -- three parts of five bases
    obtain ⟨F, hF, hF1⟩ := hs
    have tF := Q.table (mem_far.1 hF).1
    have e1 := Finset.add_sum_erase _ rho hF
    have e2 := Finset.card_nsmul_le_sum ((far S P).erase F) rho 3 fun D hD => by have := Q.table (mem_far.1 (Finset.mem_of_mem_erase hD)).1; omega
    rw [smul_eq_mul] at e2
    change _ ≤ ∑ x ∈ (far S P).erase F, rho x at e2
    have cF := card_wo (p := p) (q := q) (bd F)
    obtain ⟨y, hy, x, hx, hyx⟩ := free_pair hG (X := wo p q (allSlots S P)) (Y := wo p q (bd F)) (by split_ifs at cU <;> omega) (by split_ifs at cF <;> omega)
    obtain ⟨y1, y2⟩ := mem_wo.1 hy
    obtain ⟨x1, x2⟩ := mem_wo.1 hx
    obtain ⟨D, hD, hyD⟩ := mU y1
    refine Q.fin2 hD (ind_two hyx) (by rintro v (rfl | rfl) <;> assumption) ⟨y, hyD, by simp⟩ fun K hK => ?_
    have : K = F := by
      by_contra n
      have h1 := Finset.card_pos.2 ⟨K, Finset.mem_erase.2 ⟨n, hK⟩⟩
      omega
    exact ⟨x, this ▸ x1, by simp⟩
  push Not at hs
  have sg : ∀ K ∈ far S P, Cl G (bd K) := fun K hK => by
    obtain ⟨B, h1, h2, h3⟩ := Q.sing (mem_far.1 hK).1 (hs K hK); exact h3 ▸ h2
  have djK : ∀ {K K'}, K ∈ far S P → K' ∈ far S P → K ≠ K' → Dj (bd K) (bd K') := fun h1 h2 n =>
    Q.dj (mem_far.1 h1).1 (mem_far.1 h2).1 n subset_rfl subset_rfl
  -- a ray `z` of a single part of `far` and a slot not joined to it
  have room : ∀ {K z}, K ∈ far S P → z ∈ bd K → ∃ D ∈ nbh (baseGraph V) P S, ∃ y ∈ slot S D, ¬G.Adj z y := fun {K z} hK hz => by
    have h3 : 3 ≤ ∑ K ∈ far S P, rho K := by have := Finset.card_pos.2 ⟨K, hK⟩; omega
    obtain ⟨D, hD, h1⟩ := Q.roomy hh hg h3
    have n : K ≠ D := fun e => (mem_far.1 hK).2 (e ▸ hD)
    refine ⟨D, hD, ?_⟩
    suffices 0 < ((slot S D).filter fun u => ¬G.Adj z u).card by
      obtain ⟨y, hy⟩ := Finset.card_pos.1 this; exact ⟨y, (Finset.mem_filter.1 hy).1, (Finset.mem_filter.1 hy).2⟩
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨B, h1, h2, h3⟩ := Q.sing (Q.memP hD) a
      have := Cl.left hG h2 (X := slot S D) (h3 ▸ Finset.sdiff_subset) (z := z) fun hzB =>
        Finset.disjoint_left.1 (Q.pdisj (mem_far.1 hK).1 (Q.memP hD) n) hz (h3 ▸ hzB)
      omega
    · have := Q.hit (mem_far.1 hK).1 (Q.memP hD) n a hz (X := slot S D) Finset.sdiff_subset
      omega
  have slne : ∀ {K D y}, K ∈ far S P → D ∈ nbh (baseGraph V) P S → y ∈ slot S D → y ∉ bd K := fun {K D y} hK hD hy h =>
    Finset.disjoint_left.1 (Q.pdisj (Q.memP hD) (mem_far.1 hK).1 fun e => (mem_far.1 hK).2 (e ▸ hD)) (Finset.sdiff_subset hy) h
  -- `p`, `q` in one single part
  have two : ∀ {K}, K ∈ far S P → p ∈ bd K → q ∈ bd K → ∃ z ∈ bd K, (z ≠ p ∧ z ≠ q) ∧ (∀ K' ∈ far S P, K' ≠ K → ∀ v ∈ bd K', v ≠ p ∧ v ≠ q) ∧
      (∀ D ∈ nbh (baseGraph V) P S, ∀ v ∈ slot S D, v ≠ p ∧ v ≠ q) := fun {K} hK hp hq => by
    obtain ⟨z, hz, z1, z2⟩ := Cl.nonempty_erase (sg K hK).1 p q
    exact ⟨z, hz, ⟨z1, z2⟩, fun K' hK' n v hv => ⟨fun e => djK hK' hK n v hv (e ▸ hp), fun e => djK hK' hK n v hv (e ▸ hq)⟩,
      fun D hD v hv => ⟨fun e => slne hK hD hv (e ▸ hp), fun e => slne hK hD hv (e ▸ hq)⟩⟩
  have hk : (far S P).card = 0 ∨ (far S P).card = 1 ∨ (far S P).card = 2 ∨ (far S P).card = 3 := by omega
  rcases hk with e | e | e | e
  · obtain ⟨y, hy⟩ := Finset.card_pos.1 (by split_ifs at cU <;> omega : 0 < (wo p q (allSlots S P)).card)
    obtain ⟨y1, y2⟩ := mem_wo.1 hy
    obtain ⟨D, hD, hyD⟩ := mU y1
    refine Q.fin2 hD (c := {y}) (by rintro a rfl b rfl e; exact e.ne rfl) (by rintro v rfl; exact y2) ⟨y, hyD, rfl⟩ fun K hK => ?_
    rw [Finset.card_eq_zero.1 e] at hK; simp at hK
  · obtain ⟨K, hKe⟩ := Finset.card_eq_one.1 e
    have hK : K ∈ far S P := by rw [hKe]; simp
    have hall : ∀ K' ∈ far S P, K' = K := fun K' h => by rw [hKe] at h; simpa using h
    rcases wo_clique (p := p) (q := q) (sg K hK).1 with h2 | ⟨h1, h2, -⟩
    · obtain ⟨y, hy⟩ := Finset.card_pos.1 (by split_ifs at cU <;> omega : 0 < (wo p q (allSlots S P)).card)
      obtain ⟨y1, y2⟩ := mem_wo.1 hy
      obtain ⟨D, hD, hyD⟩ := mU y1
      have := Cl.left hG (sg K hK) (wo_sub (p := p) (q := q) (bd K)) (slne hK hD hyD)
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < ((wo p q (bd K)).filter fun u => ¬G.Adj y u).card)
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨a3, a4⟩ := mem_wo.1 a1
      exact Q.fin2 hD (ind_two a2) (by rintro v (rfl | rfl) <;> assumption) ⟨y, hyD, by simp⟩ fun K' hK' => ⟨a, hall K' hK' ▸ a3, by simp⟩
    · obtain ⟨z, hz, z1, z2, z3⟩ := two hK h1 h2
      obtain ⟨D, hD, y, hy, hzy⟩ := room hK hz
      exact Q.fin2 hD (ind_two hzy) (by rintro v (rfl | rfl); exacts [z1, z3 D hD _ hy]) ⟨y, hy, by simp⟩ fun K' hK' => ⟨z, hall K' hK' ▸ hz, by simp⟩
  · have key : ∀ K K', K ∈ far S P → K' ∈ far S P → K ≠ K' → (∀ K₂ ∈ far S P, K₂ = K ∨ K₂ = K') → p ∈ bd K → q ∈ bd K → False := by
      intro K K' hK hK' nK hall h1 h2
      obtain ⟨z, hz, z1, z2, z3⟩ := two hK h1 h2
      obtain ⟨D, hD, y, hy, hzy⟩ := room hK hz
      have l1 := Cl.left hG (sg K' hK') (subset_refl _) (djK hK hK' nK z hz)
      have l2 := Cl.left hG (sg K' hK') (Finset.filter_subset (fun u => ¬G.Adj z u) _) (slne hK' hD hy)
      have := (sg K' hK').1
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < (((bd K').filter fun u => ¬G.Adj z u).filter fun u => ¬G.Adj y u).card)
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨a1, a3⟩ := Finset.mem_filter.1 a1
      refine Q.fin2 hD (ind_three hzy a3 a2) (by rintro v (rfl | rfl | rfl); exacts [z1, z3 D hD _ hy, z2 K' hK' nK.symm _ a1]) ⟨y, hy, by simp⟩ fun K₂ hK₂ => ?_
      rcases hall K₂ hK₂ with rfl | rfl
      · exact ⟨z, hz, by simp⟩
      · exact ⟨a, a1, by simp⟩
    obtain ⟨K, K', nK, hKe⟩ := Finset.card_eq_two.1 e
    have hK : K ∈ far S P := by rw [hKe]; simp
    have hK' : K' ∈ far S P := by rw [hKe]; simp
    have hall : ∀ K₂ ∈ far S P, K₂ = K ∨ K₂ = K' := fun K₂ h => by rw [hKe] at h; simpa using h
    rcases wo_clique (p := p) (q := q) (sg K hK).1 with h1 | ⟨h1, h2, -⟩
    swap
    · exact key K K' hK hK' nK hall h1 h2
    rcases wo_clique (p := p) (q := q) (sg K' hK').1 with h2 | ⟨h2, h3, -⟩
    swap
    · exact key K' K hK' hK nK.symm (fun K₂ h => (hall K₂ h).symm) h2 h3
    obtain ⟨y, hy, a, ha, b, hb, h1, h2, h3⟩ := pick2 hG (sg K hK).1 (sg K' hK').1 (sg K hK).2 (sg K' hK').2 (djK hK hK' nK) (wo_sub _) (wo_sub _) h1 h2
      (Y := wo p q (allSlots S P)) (by split_ifs at cU <;> omega) (fun y hy => Q.slots_dj hK subset_rfl y (wo_sub _ hy)) (fun y hy => Q.slots_dj hK' subset_rfl y (wo_sub _ hy))
    obtain ⟨y1, y2⟩ := mem_wo.1 hy
    obtain ⟨a1, a2⟩ := mem_wo.1 ha
    obtain ⟨b1, b2⟩ := mem_wo.1 hb
    obtain ⟨D, hD, hyD⟩ := mU y1
    refine Q.fin2 hD (ind_three h1 h2 h3) (by rintro v (rfl | rfl | rfl) <;> assumption) ⟨y, hyD, by simp⟩ fun K₂ hK₂ => ?_
    rcases hall K₂ hK₂ with rfl | rfl
    · exact ⟨a, a1, by simp⟩
    · exact ⟨b, b1, by simp⟩
  · -- two parts of five bases and three single ones
    have h55 : Dh.card = 5 ∧ Dg.card = 5 ∧ (bd Dh).card = 5 ∧ (bd Dg).card = 5 := by omega
    obtain ⟨h5, g5, bh, bg⟩ := h55
    have hU7 : 7 ≤ (slot S Dh).card + (slot S Dg).card := by
      have h1 := Q.slots_card
      have h2 : ((nbh (baseGraph V) P S).erase Dh).erase Dg = ∅ := Finset.card_eq_zero.1 (by have := Q.card_mid; omega)
      rw [h2, Finset.sum_empty] at h1; omega
    have sm := Q.slot_lt Q.mh
    have sm' := Q.slot_lt Q.mg
    have key : ∀ K₁ K₂ K₃, K₁ ∈ far S P → K₂ ∈ far S P → K₃ ∈ far S P → K₁ ≠ K₂ → K₁ ≠ K₃ → K₂ ≠ K₃ → (∀ K ∈ far S P, K = K₁ ∨ K = K₂ ∨ K = K₃) →
        p ∈ bd K₁ → q ∈ bd K₁ → False := by
      intro K₁ K₂ K₃ m1 m2 m3 n12 n13 n23 hall hp hq
      obtain ⟨z, hz, z1, z2, z3⟩ := two m1 hp hq
      obtain ⟨D, hD, hD5, hD4⟩ : ∃ D ∈ nbh (baseGraph V) P S, D.card = 5 ∧ 4 ≤ (slot S D).card := by
        by_cases h4 : 4 ≤ (slot S Dh).card
        · exact ⟨Dh, Q.mh, h5, h4⟩
        · exact ⟨Dg, Q.mg, g5, by omega⟩
      have n1 : ∀ {K}, K ∈ far S P → K ≠ D := fun hK e => (mem_far.1 hK).2 (e ▸ hD)
      have hh := Q.hit (mem_far.1 m1).1 (Q.memP hD) (n1 m1) (by omega) hz (X := slot S D) Finset.sdiff_subset
      have l2 := Cl.left hG (sg K₂ m2) (subset_refl _) (djK m1 m2 n12 z hz)
      have l3 := Cl.left hG (sg K₃ m3) (subset_refl _) (djK m1 m3 n13 z hz)
      have q2 := (sg K₂ m2).1
      have q3 := (sg K₃ m3).1
      obtain ⟨y, hy, a, ha, b, hb, h1, h2, h3⟩ := pick2 hG q2 q3 (sg K₂ m2).2 (sg K₃ m3).2 (djK m2 m3 n23) (Finset.filter_subset (fun u => ¬G.Adj z u) _)
        (Finset.filter_subset (fun u => ¬G.Adj z u) _) (by omega) (by omega) (Y := (slot S D).filter fun u => ¬G.Adj z u) (by omega)
        (fun y hy => slne m2 hD (Finset.mem_filter.1 hy).1) (fun y hy => slne m3 hD (Finset.mem_filter.1 hy).1)
      obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      refine Q.fin2 hD (ind_four y2 a2 h1 b2 h2 h3) (by rintro v (rfl | rfl | rfl | rfl); exacts [z1, z3 D hD _ y1, z2 K₂ m2 n12.symm _ a1, z2 K₃ m3 n13.symm _ b1])
        ⟨y, y1, by simp⟩ fun K hK => ?_
      rcases hall K hK with rfl | rfl | rfl
      · exact ⟨z, hz, by simp⟩
      · exact ⟨a, a1, by simp⟩
      · exact ⟨b, b1, by simp⟩
    have key2 : ∀ K₁ K₂ K₃, K₁ ∈ far S P → K₂ ∈ far S P → K₃ ∈ far S P → K₁ ≠ K₂ → K₁ ≠ K₃ → K₂ ≠ K₃ → (∀ K ∈ far S P, K = K₁ ∨ K = K₂ ∨ K = K₃) →
        2 ≤ (wo p q (bd K₁)).card → 2 ≤ (wo p q (bd K₂)).card → p ∉ bd K₃ → q ∉ bd K₃ → False := by
      intro K₁ K₂ K₃ m1 m2 m3 n12 n13 n23 hall w1 w2 hp hq
      have w3 := card_wo (p := p) (q := q) (bd K₃)
      rw [ite_eq_right hp, ite_eq_right hq, (sg K₃ m3).1] at w3
      obtain ⟨D, hD, hD5, hD4⟩ : ∃ D ∈ nbh (baseGraph V) P S, D.card = 5 ∧ 3 ≤ (wo p q (slot S D)).card := by
        by_contra! hcon
        have h1 := hcon Dh Q.mh h5
        have h2 := hcon Dg Q.mg g5
        have h3 := card_wo (p := p) (q := q) (slot S Dh)
        have h4 := card_wo (p := p) (q := q) (slot S Dg)
        have ex : ∀ v, (if v ∈ slot S Dh then 1 else 0) + (if v ∈ slot S Dg then 1 else 0) ≤ 1 := fun v => by
          have h1 := Q.pdisj (Q.memP Q.mh) (Q.memP Q.mg) Q.ne
          split_ifs with a b
          · exact absurd (Finset.sdiff_subset b) (Finset.disjoint_left.1 h1 (Finset.sdiff_subset a))
          all_goals omega
        have := ex p; have := ex q
        omega
      have n1 : ∀ {K}, K ∈ far S P → K ≠ D := fun hK e => (mem_far.1 hK).2 (e ▸ hD)
      have sX : wo p q (slot S D) ⊆ bd D := (wo_sub _).trans Finset.sdiff_subset
      have dX : ∀ {K}, K ∈ far S P → Dj (bd K) (wo p q (slot S D)) := fun hK => Q.dj (mem_far.1 hK).1 (Q.memP hD) (n1 hK) subset_rfl sX
      have cX : ∀ {K}, K ∈ far S P → Cap G (bd K) (wo p q (slot S D)) := fun hK => Q.cap5 (mem_far.1 hK).1 (Q.memP hD) (n1 hK) hD5 subset_rfl sX
      obtain ⟨c, h1, h2, h3, h4, h6, h8⟩ := rowA hG (sg K₁ m1) (sg K₂ m2) (sg K₃ m3) (djK m1 m2 n12) (djK m1 m3 n13) (djK m2 m3 n23)
        (wo_sub (p := p) (q := q) _) (wo_sub (p := p) (q := q) _) (wo_sub (p := p) (q := q) _) w1 w2 (by omega) hD4 (dX m1) (dX m2) (dX m3) (cX m1) (cX m2) (cX m3)
      have im : ∀ {X : Finset V}, (∃ v ∈ wo p q X, v ∈ c) → ∃ v ∈ X, v ∈ c := fun ⟨v, a, b⟩ => ⟨v, wo_sub _ a, b⟩
      refine Q.fin2 hD h1 (fun v hv => ?_) (im h8) fun K hK => ?_
      · rcases h2 v hv with h | h | h | h <;> exact (mem_wo.1 h).2
      · rcases hall K hK with rfl | rfl | rfl
        · exact im h3
        · exact im h4
        · exact im h6
    obtain ⟨K₁, K₂, K₃, n12, n13, n23, hKe⟩ := Finset.card_eq_three.1 e
    have h1 : K₁ ∈ far S P := by rw [hKe]; simp
    have h2 : K₂ ∈ far S P := by rw [hKe]; simp
    have h3 : K₃ ∈ far S P := by rw [hKe]; simp
    have hall : ∀ K ∈ far S P, K = K₁ ∨ K = K₂ ∨ K = K₃ := fun K h => by rw [hKe] at h; simpa using h
    have a213 := fun K h => (show K = K₂ ∨ K = K₁ ∨ K = K₃ by have := hall K h; tauto)
    have a312 := fun K h => (show K = K₃ ∨ K = K₁ ∨ K = K₂ by have := hall K h; tauto)
    have a132 := fun K h => (show K = K₁ ∨ K = K₃ ∨ K = K₂ by have := hall K h; tauto)
    have a231 := fun K h => (show K = K₂ ∨ K = K₃ ∨ K = K₁ by have := hall K h; tauto)
    rcases wo_clique (p := p) (q := q) (sg K₁ h1).1 with w1 | ⟨w1, w2, -⟩
    swap
    · exact key K₁ K₂ K₃ h1 h2 h3 n12 n13 n23 hall w1 w2
    rcases wo_clique (p := p) (q := q) (sg K₂ h2).1 with w2 | ⟨w2, w3, -⟩
    swap
    · exact key K₂ K₁ K₃ h2 h1 h3 n12.symm n23 n13 a213 w2 w3
    rcases wo_clique (p := p) (q := q) (sg K₃ h3).1 with w3 | ⟨w3, w4, -⟩
    swap
    · exact key K₃ K₁ K₂ h3 h1 h2 n13.symm n23.symm n12 a312 w3 w4
    have dd : ∀ {K K' v}, K ∈ far S P → K' ∈ far S P → K ≠ K' → v ∈ bd K → v ∉ bd K' := fun a b n hv => djK a b n _ hv
    by_cases p3 : p ∈ bd K₃ ∨ q ∈ bd K₃
    · by_cases p2 : p ∈ bd K₂ ∨ q ∈ bd K₂
      · refine key2 K₂ K₃ K₁ h2 h3 h1 n23 n12.symm n13.symm a231 w2 w3 (fun hp => ?_) fun hq => ?_
        · have a := dd h1 h2 n12 hp; have b := dd h1 h3 n13 hp
          have c := p3.resolve_left b; have d := p2.resolve_left a
          exact dd h2 h3 n23 d c
        · have a := dd h1 h2 n12 hq; have b := dd h1 h3 n13 hq
          have c := p3.resolve_right b; have d := p2.resolve_right a
          exact dd h2 h3 n23 d c
      · push Not at p2
        exact key2 K₁ K₃ K₂ h1 h3 h2 n13 n12 n23.symm a132 w1 w3 p2.1 p2.2
    · push Not at p3
      exact key2 K₁ K₂ K₃ h1 h2 h3 n12 n13 n23 hall w1 w2 p3.1 p3.2

end Tight

/-- **The set `S` of a minimal list is empty.** -/
theorem no_tight (Q : Tight G T h g p q S P C Dh Dg) : False := by
  by_cases h1 : Dh.card = 1 ∨ Dg.card = 1
  · exact Q.no_single h1
  · push Not at h1; exact Q.both_big h1.1 h1.2

theorem Min.S_empty (E : Min G T h g p q) (hs : Strict (baseGraph V) T S P C) : S = ∅ := by
  by_contra hne
  obtain ⟨Dh, Dg, Q⟩ := E.tight hs (Finset.nonempty_iff_ne_empty.2 hne)
  exact no_tight Q

end ThreeExtraEnds
