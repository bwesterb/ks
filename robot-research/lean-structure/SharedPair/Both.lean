import SharedPair.Special

/-!
# Avoiding `h` and `g` at once

`F` factor-critical with at least three boundary rays; `S`, `P`, `C` belong to the matchings of `F` without `h` and `g`.  Either some boundary
ray is safe for both at once (`Joint`), or `P` has at least `|S| + 3` parts (`joint_or`).  The second needs five boundary rays (`joint_three`)
and for seven bases it is only possible for the graph of three paths 2, 3, 3 with `h`, `g` in the middle of the two paths of length three (`theta`).
-/

set_option linter.unusedSimpArgs false

open Classical
open SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside
open NoFourfold (NoSquare)

namespace SharedPair
variable {V : Type} {G : SimpleGraph V} {F : Finset (Finset V)} {S C : Finset (Finset V)} {P : Finset (Finset (Finset V))} {h g : V}

/-- Without the base of `v` the rest has a matching that avoids both `h` and `g`. -/
def Joint (h g : V) (F : Finset (Finset V)) (v : V) : Prop := IsBoundary F v ∧ ∃ A ∈ F, v ∈ A ∧ Matchable (Use fun w => w ≠ h ∧ w ≠ g) (F.erase A)

section
variable (Q : Cut G F (fun w => w ≠ h ∧ w ≠ g) S P C) (crit : FactorCritical (baseGraph V) F) (odd : Odd F.card) (b3 : 3 ≤ (bd F).card)
include Q crit odd b3

theorem joint_or : (∃ v, Joint h g F v) ∨ (S.card + 3 ≤ P.card ∧ (∀ D ∈ P, 2 ≤ (cut F D).card) ∧
    ∑ D ∈ P, (cut F D).card + (cut F C).card + ((bd F).filter fun v => ∃ B ∈ S, v ∈ B).card ≤ 3 * S.card + 4 ∧ ∑ D ∈ P, (pri F D).card ≤ (bd F).card ∧
    3 * P.card ≤ ∑ D ∈ P, (pri F D).card + ∑ D ∈ P, (cut F D).card) := by
  have hs := Q.strict
  have ch := Q.charge (N := {h, g}) fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; by_contra! n; exact hv n
  have ch2 : ({h, g} : Finset V).card ≤ 2 := Finset.card_le_two
  have co := Q.count
  obtain ⟨ce, hce⟩ := Q.evC
  obtain ⟨fo, hfo⟩ := odd
  have par : (∑ D ∈ P, D.card) % 2 = P.card % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun D hD => Nat.odd_iff.1 (hs.parts.part D hD).2]
    simp
  have pos : P.card ≤ ∑ D ∈ P, D.card := by
    have := Finset.card_nsmul_le_sum P (fun D => D.card) 1 fun D hD => (hs.parts.part D hD).2.pos
    simpa using this
  have sub : ∀ D ∈ P, D ⊆ F := fun D hD A hA => (Q.mem hD hA).1
  have sC : C ⊆ F := fun A hA => (Finset.mem_sdiff.1 (hs.subC hA)).1
  have parD : ∀ D ∈ P, ((pri F D).card + (cut F D).card) % 2 = 1 := fun D hD => by
    have a := cut_add F D
    have b := Q.set.card_rays (sub D hD)
    obtain ⟨k, hk⟩ := (hs.parts.part D hD).2
    omega
  have n1 : 1 ≤ P.card := by
    by_contra h0
    have : P.card = 0 := by omega
    rw [Finset.card_eq_zero] at this; subst this
    have hS : S = ∅ := by
      by_contra n
      have := hs.strict S subset_rfl (Finset.nonempty_iff_ne_empty.2 n)
      simp [nbh] at this
    subst hS; simp at co; omega
  have nS : S.card + 1 ≤ P.card := by
    rcases S.eq_empty_or_nonempty with rfl | h
    · simpa using n1
    · exact (hs.strict S subset_rfl h).trans_le (Finset.card_le_card (Finset.filter_subset _ _))
  have expo : P.card = S.card + 1 → ∀ D ∈ P, (pri F D).Nonempty → ∃ v, Joint h g F v := fun hn D hD ⟨v, hv⟩ => by
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hv
    obtain ⟨A, hA, vA⟩ := (mem_bd.1 a1).1
    exact ⟨v, mem_bd.1 a2, A, sub D hD hA, vA, Q.exposed hn hD hA⟩
  by_cases hF : F ∈ P
  · left
    have h1 : P = {F} := Finset.eq_singleton_iff_unique_mem.2 ⟨hF, fun D hD => by
      obtain ⟨A, hA⟩ := Finset.card_pos.1 (hs.parts.part D hD).2.pos
      exact hs.parts.disj D hD F hF A hA (sub D hD hA)⟩
    have e1 : ∑ D ∈ P, D.card = F.card := by rw [h1, Finset.sum_singleton]
    have hc1 : P.card = 1 := by rw [h1]; rfl
    refine expo (by omega) F hF ?_
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (bd F).card)
    exact ⟨v, Finset.mem_filter.2 ⟨hv, hv⟩⟩
  have two : ∀ D ∈ P, 2 ≤ (cut F D).card := fun D hD => two_cut Q.set crit (sub D hD) (Finset.card_pos.1 (hs.parts.part D hD).2.pos) fun e => hF (e ▸ hD)
  have s2 := Finset.card_nsmul_le_sum P (fun D => (pri F D).card + (cut F D).card) 3 fun D hD => by have := two D hD; have := parD D hD; omega
  rw [Finset.sum_add_distrib, smul_eq_mul] at s2
  by_cases hn : P.card = S.card + 1
  · left
    by_contra hno
    have p0 : ∀ D ∈ P, (pri F D).card = 0 := fun D hD => by
      rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]; exact fun h => hno (expo hn D hD h)
    rw [Finset.sum_congr rfl p0] at s2
    simp only [Finset.sum_const_zero, zero_add] at s2
    have hC : C = ∅ := by
      by_contra n
      have := two_cut Q.set crit sC (Finset.nonempty_iff_ne_empty.2 n) fun e => by rw [e] at hce; omega
      omega
    have h1 : bd F ⊆ (bd F).filter fun v => ∃ B ∈ S, v ∈ B := fun v hv => by
      obtain ⟨⟨A, hA, vA⟩, hu⟩ := mem_bd.1 hv
      refine Finset.mem_filter.2 ⟨hv, A, ?_, vA⟩
      by_contra hS
      rcases hs.cover A hA hS with ⟨D, hD, h⟩ | h
      · have := Finset.card_eq_zero.1 (p0 D hD)
        have h2 : v ∈ pri F D := Finset.mem_filter.2 ⟨mem_bd.2 ⟨⟨A, h, vA⟩, fun X hX Y hY => hu X (sub D hD hX) Y (sub D hD hY)⟩, hv⟩
        rw [this] at h2; simp at h2
      · rw [hC] at h; simp at h
    have := Finset.card_le_card h1
    omega
  · right
    refine ⟨by omega, two, by omega, ?_, by omega⟩
    rw [← Finset.card_biUnion fun D hD D' hD' n => Finset.disjoint_left.2 fun v a b => by
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 a
      obtain ⟨b1, -⟩ := Finset.mem_filter.1 b
      obtain ⟨A, hA, vA⟩ := (mem_bd.1 a1).1
      obtain ⟨B, hB, vB⟩ := (mem_bd.1 b1).1
      exact n (hs.parts.disj D hD D' hD' A hA ((mem_bd.1 a2).2 A (sub D hD hA) B (sub D' hD' hB) vA vB ▸ hB))]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun D _ v hv => (Finset.mem_filter.1 hv).2)

/-- **Three boundary rays**: `h` and `g` can be avoided at once. -/
theorem joint_three (h3 : (bd F).card = 3) : ∃ v, Joint h g F v := by
  rcases joint_or Q crit odd b3 with h | ⟨h1, -, h2, h4, h5⟩
  · exact h
  · omega

end

/-- The graph of three paths of lengths 2, 3, 3: bases `A`; `B`, `C`; `D`, `E` between `U` and `W`; `h` joins `B`, `C`, `g` joins `D`, `E`. -/
structure Theta (F : Finset (Finset V)) (h g : V) (a a₁ a₂ b b₁ c c₁ d d₁ e e₁ : V) : Prop where
  nd : [({a, a₁, a₂} : Finset V), {b, b₁, h}, {c, h, c₁}, {d, d₁, g}, {e, g, e₁}, {a₁, b₁, d₁}, {a₂, c₁, e₁}].Nodup
  mA : {a, a₁, a₂} ∈ F
  mB : {b, b₁, h} ∈ F
  mC : {c, h, c₁} ∈ F
  mD : {d, d₁, g} ∈ F
  mE : {e, g, e₁} ∈ F
  mU : {a₁, b₁, d₁} ∈ F
  mW : {a₂, c₁, e₁} ∈ F
  pa : IsBoundary F a
  pb : IsBoundary F b
  pc : IsBoundary F c
  pd : IsBoundary F d
  pe : IsBoundary F e

/-- **Seven bases**: `h` and `g` can be avoided at once, or `F` is the graph of three paths. -/
theorem theta (Q : Cut G F (fun w => w ≠ h ∧ w ≠ g) S P C) (crit : FactorCritical (baseGraph V) F) (h7 : F.card = 7) (b3 : 3 ≤ (bd F).card) :
    (∃ v, Joint h g F v) ∨ ∃ a a₁ a₂ b b₁ c c₁ d d₁ e e₁, Theta F h g a a₁ a₂ b b₁ c c₁ d d₁ e e₁ := by
  rcases joint_or Q crit (by rw [h7]; decide) b3 with j | ⟨h1, two, h2, -, -⟩
  · exact Or.inl j
  right
  have hs := Q.strict
  have co := Q.count
  have pos : P.card ≤ ∑ D ∈ P, D.card := by
    have := Finset.card_nsmul_le_sum P (fun D => D.card) 1 fun D hD => (hs.parts.part D hD).2.pos
    simpa using this
  have s1 := Finset.card_nsmul_le_sum P (fun D => (cut F D).card) 2 two
  rw [smul_eq_mul] at s1
  have t2 : S.card = 2 := by omega
  have m5 : P.card = 5 := by omega
  have allD : ∀ D ∈ P, D.card = 1 ∧ (cut F D).card = 2 := fun D hD => by
    have a := Finset.add_sum_erase P (fun D => D.card) hD
    have b := Finset.card_nsmul_le_sum (P.erase D) (fun D => D.card) 1 fun X hX => (hs.parts.part X (Finset.mem_of_mem_erase hX)).2.pos
    have a' := Finset.add_sum_erase P (fun D => (cut F D).card) hD
    have b' := Finset.card_nsmul_le_sum (P.erase D) (fun D => (cut F D).card) 2 fun X hX => two X (Finset.mem_of_mem_erase hX)
    rw [smul_eq_mul, Finset.card_erase_of_mem hD] at b b'
    have := (hs.parts.part D hD).2.pos
    have := two D hD
    constructor <;> omega
  set Y := F \ S with hY
  have cY : Y.card = 5 := by rw [hY, Finset.card_sdiff_of_subset hs.parts.sub]; omega
  have C0 : C = ∅ := Finset.card_eq_zero.1 (by omega)
  have lone : ∀ {X}, X ∈ Y → {X} ∈ P := fun {X} hX => by
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hX
    obtain ⟨D, hD, h⟩ := (hs.cover X a b).resolve_right (by simp [C0])
    obtain ⟨Z, rfl⟩ := Finset.card_eq_one.1 (allD D hD).1
    rwa [Finset.mem_singleton.1 h]
  have YF : ∀ {X}, X ∈ Y → X ∈ F := fun h => (Finset.mem_sdiff.1 h).1
  have SF : ∀ {X}, X ∈ S → X ∈ F := fun h => hs.parts.sub h
  have nSY : ∀ {X Z}, X ∈ S → Z ∈ Y → X ≠ Z := fun h h' e => (Finset.mem_sdiff.1 h').2 (e ▸ h)
  have third_base : ∀ {A B X : Finset V}, A ∈ F → B ∈ F → X ∈ F → A ≠ B → ∀ {v : V}, v ∈ A → v ∈ B → v ∈ X → X = A ∨ X = B := fun {A B X} hA hB hX n {v} a b x => by
    rcases Q.set.plain.two A hA B hB X hX v a b x with e | e | e
    exacts [absurd e n, Or.inl e.symm, Or.inr e.symm]
  -- a member of `Y`: one boundary ray and two others, each `h`, `g` or in a member of `S`
  have look : ∀ {X}, X ∈ Y → ∃ v u u', X = {v, u, u'} ∧ u ≠ u' ∧ IsBoundary F v ∧ (∀ w ∈ ({u, u'} : Finset V), (w = h ∨ w = g ∨ ∃ B ∈ S, w ∈ B) ∧ w ∈ X) := fun {X} hX => by
    have a := cut_add F {X}
    have b := (allD _ (lone hX)).2
    have e : bd ({X} : Finset (Finset V)) = X := by
      ext v; rw [mem_bd]; constructor
      · rintro ⟨⟨A, hA, hv⟩, -⟩; exact Finset.mem_singleton.1 hA ▸ hv
      · exact fun hv => ⟨⟨X, by simp, hv⟩, fun Y hY Z hZ _ _ => (Finset.mem_singleton.1 hY).trans (Finset.mem_singleton.1 hZ).symm⟩
    rw [e, Q.set.three X (YF hX)] at a
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (by omega : (pri F {X}).card = 1)
    obtain ⟨u, u', n, hu⟩ := Finset.card_eq_two.1 b
    refine ⟨v, u, u', ?_, n, mem_bd.1 (Finset.mem_filter.1 (hv ▸ Finset.mem_singleton_self v : v ∈ pri F {X})).2, fun w hw => ?_⟩
    · have : X = pri F {X} ∪ cut F {X} := by unfold pri cut; rw [Finset.filter_union_filter_not_eq, e]
      rw [this, hv, hu]; rfl
    · rw [← hu] at hw
      obtain ⟨A, hA, B, hB, vA, vB, -, nB⟩ := mem_cut (Finset.singleton_subset_iff.2 (YF hX)) hw
      obtain rfl := Finset.mem_singleton.1 hA
      refine ⟨?_, vA⟩
      by_contra! hc
      exact (Q.closedQ (Finset.mem_insert_of_mem (lone hX)) (Finset.mem_singleton_self _) hB (fun hS => hc.2.2 B hS vB) nB vA vB) ⟨hc.1, hc.2.1⟩
  -- at most one member without `h` and `g`
  obtain ⟨S₁, S₂, nS, hSe⟩ := Finset.card_eq_two.1 t2
  have inS : ∀ {B}, B ∈ S → B = S₁ ∨ B = S₂ := fun h => by rw [hSe] at h; simpa using h
  have free : ∀ {X}, X ∈ Y → h ∉ X → g ∉ X → ∃ v u u', X = {v, u, u'} ∧ IsBoundary F v ∧ u ∈ S₁ ∧ u' ∈ S₂ := fun {X} hX nh ng => by
    obtain ⟨v, u, u', e, n, hb, hw⟩ := look hX
    have key : ∀ w ∈ ({u, u'} : Finset V), (w ∈ S₁ ∨ w ∈ S₂) ∧ w ∈ X := fun w hwm => by
      obtain ⟨a, b⟩ := hw w hwm
      rcases a with rfl | rfl | ⟨B, hB, hwB⟩
      · exact (nh b).elim
      · exact (ng b).elim
      · rcases inS hB with rfl | rfl
        exacts [⟨Or.inl hwB, b⟩, ⟨Or.inr hwB, b⟩]
    obtain ⟨a1, a2⟩ := key u (by simp)
    obtain ⟨b1, b2⟩ := key u' (by simp)
    have nX : ∀ {B}, B ∈ S → u ∈ B → u' ∈ B → False := fun {B} hB h1 h2 => n (Q.set.one_ray' (YF hX) (SF hB) (nSY hB hX).symm a2 h1 b2 h2)
    rcases a1 with a1 | a1 <;> rcases b1 with b1 | b1
    · exact (nX (by rw [hSe]; simp) a1 b1).elim
    · exact ⟨v, u, u', e, hb, a1, b1⟩
    · exact ⟨v, u', u, by rw [e]; congr 1; exact Finset.pair_comm _ _, hb, b1, a1⟩
    · exact (nX (by rw [hSe]; simp) a1 b1).elim
  have S1 : S₁ ∈ S := by rw [hSe]; simp
  have S2 : S₂ ∈ S := by rw [hSe]; simp
  have cl := Q.set.plain.clique
  have uniq : ∀ {X X'}, X ∈ Y → X' ∈ Y → h ∉ X → g ∉ X → h ∉ X' → g ∉ X' → X = X' := fun {X X'} hX hX' a1 a2 b1 b2 => by
    by_contra n
    obtain ⟨v, u, u', rfl, -, h1, h2⟩ := free hX a1 a2
    obtain ⟨w, z, z', rfl, -, h3, h4⟩ := free hX' b1 b2
    have k1 : u ≠ z := fun e => (third_base (YF hX) (YF hX') (SF S1) n (by simp : u ∈ ({v, u, u'} : Finset V)) (by simp [e]) h1).elim (nSY S1 hX) (nSY S1 hX')
    have k2 : u' ≠ z' := fun e => (third_base (YF hX) (YF hX') (SF S2) n (by simp : u' ∈ ({v, u, u'} : Finset V)) (by simp [e]) h2).elim (nSY S2 hX) (nSY S2 hX')
    have k3 : ∀ {t : V}, t ∈ S₁ → t ∈ S₂ → ∀ {X}, X ∈ Y → t ∉ X := fun {t} t1 t2 {X} hX t3 => (third_base (SF S1) (SF S2) (YF hX) nS t1 t2 t3).elim (fun e => nSY S1 hX e.symm) fun e => nSY S2 hX e.symm
    rcases Q.set.square u z z' u' (cl _ (SF S1) u h1 z h3 k1) (cl _ (YF hX') z (by simp) z' (by simp) fun e => k3 h3 (e ▸ h4) hX' (by simp))
      (cl _ (SF S2) z' h4 u' h2 k2.symm) (cl _ (YF hX) u' (by simp) u (by simp) fun e => k3 (e ▸ h1) h2 hX (by simp)) with e | e
    · exact k3 h1 (e ▸ h4) hX (by simp)
    · exact k3 h3 (e ▸ h2) hX' (by simp)
  have two_of : ∀ v, (Y.filter (v ∈ ·)).card ≤ 2 := fun v => by
    by_contra hcon
    obtain ⟨A, B, C, a, b, c, n1, n2, n3⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
    simp only [Finset.mem_filter] at a b c
    rcases Q.set.plain.two A (YF a.1) B (YF b.1) C (YF c.1) v a.2 b.2 c.2 with e | e | e
    exacts [n1 e, n2 e, n3 e]
  have f0 : (Y.filter fun X => h ∉ X ∧ g ∉ X).card ≤ 1 := Finset.card_le_one.2 fun X hX X' hX' => by
    obtain ⟨a, b, c⟩ := Finset.mem_filter.1 hX
    obtain ⟨a', b', c'⟩ := Finset.mem_filter.1 hX'
    exact uniq a a' b c b' c'
  have ce : Y = (Y.filter fun X => h ∉ X ∧ g ∉ X) ∪ (Y.filter (h ∈ ·) ∪ Y.filter (g ∈ ·)) := by
    ext X; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have c1 := Finset.card_union_le (Y.filter fun X => h ∉ X ∧ g ∉ X) (Y.filter (h ∈ ·) ∪ Y.filter (g ∈ ·))
  have c2 := Finset.card_union_add_card_inter (Y.filter (h ∈ ·)) (Y.filter (g ∈ ·))
  rw [← ce, cY] at c1
  have fh := two_of h
  have fg := two_of g
  obtain ⟨X₀, h0⟩ := Finset.card_pos.1 (by omega : 0 < (Y.filter fun X => h ∉ X ∧ g ∉ X).card)
  obtain ⟨X₁, X₂, n12, hh⟩ := Finset.card_eq_two.1 (by omega : (Y.filter (h ∈ ·)).card = 2)
  obtain ⟨X₃, X₄, n34, hg⟩ := Finset.card_eq_two.1 (by omega : (Y.filter (g ∈ ·)).card = 2)
  have dis : ∀ X ∈ Y, h ∈ X → g ∉ X := fun X hX a b => by
    have : X ∈ Y.filter (h ∈ ·) ∩ Y.filter (g ∈ ·) := Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hX, a⟩, Finset.mem_filter.2 ⟨hX, b⟩⟩
    have := Finset.card_pos.2 ⟨X, this⟩; omega
  obtain ⟨x0, x0h, x0g⟩ := Finset.mem_filter.1 h0
  obtain ⟨x1, x1h⟩ := Finset.mem_filter.1 (by rw [hh]; simp : X₁ ∈ Y.filter (h ∈ ·))
  obtain ⟨x2, x2h⟩ := Finset.mem_filter.1 (by rw [hh]; simp : X₂ ∈ Y.filter (h ∈ ·))
  obtain ⟨x3, x3g⟩ := Finset.mem_filter.1 (by rw [hg]; simp : X₃ ∈ Y.filter (g ∈ ·))
  obtain ⟨x4, x4g⟩ := Finset.mem_filter.1 (by rw [hg]; simp : X₄ ∈ Y.filter (g ∈ ·))
  -- the members with one of the two rays, call it `r`
  have one : ∀ {r X}, X ∈ Y → r ∈ X → (r = h ∧ g ∉ X ∨ r = g ∧ h ∉ X) → ∃ v u, X = {v, u, r} ∧ IsBoundary F v ∧ (u ∈ S₁ ∨ u ∈ S₂) := fun {r X} hX hr hrr => by
    obtain ⟨v, u, u', e, n, hb, hw⟩ := look hX
    have nrS : ∀ B ∈ S, r ∉ B := fun B hB rB => by
      rcases hrr with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (third_base (YF x1) (YF x2) (SF hB) n12 x1h x2h rB).elim (nSY hB x1) (nSY hB x2)
      · exact (third_base (YF x3) (YF x4) (SF hB) n34 x3g x4g rB).elim (nSY hB x3) (nSY hB x4)
    have nrv : r ≠ v := fun e' => by
      subst e'
      rcases hrr with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact n12 (hb.2 X₁ (YF x1) X₂ (YF x2) x1h x2h)
      · exact n34 (hb.2 X₃ (YF x3) X₄ (YF x4) x3g x4g)
    have key : ∀ w ∈ ({u, u'} : Finset V), w ≠ r → w ∈ S₁ ∨ w ∈ S₂ := fun w hwm nw => by
      obtain ⟨a, b⟩ := hw w hwm
      rcases a with a | a | ⟨B, hB, hwB⟩
      · rcases hrr with ⟨c, -⟩ | ⟨-, c⟩
        exacts [(nw (a.trans c.symm)).elim, (c (a ▸ b)).elim]
      · rcases hrr with ⟨-, c⟩ | ⟨c, -⟩
        exacts [(c (a ▸ b)).elim, (nw (a.trans c.symm)).elim]
      · rcases inS hB with rfl | rfl
        exacts [Or.inl hwB, Or.inr hwB]
    rw [e] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr
    · exact (nrv hr).elim
    · exact ⟨v, u', by rw [e, hr]; congr 1; exact Finset.pair_comm _ _, hb, key u' (by simp) (hr ▸ n.symm)⟩
    · exact ⟨v, u, by rw [e, hr], hb, key u (by simp) (hr ▸ n)⟩
  -- the two ends go to different members of `S`
  have diff : ∀ {r v u v' u' B : _}, ({v, u, r} : Finset V) ∈ Y → ({v', u', r} : Finset V) ∈ Y → ({v, u, r} : Finset V) ≠ {v', u', r} → B ∈ S → u ∈ B → u' ∈ B → False :=
    fun {r v u v' u' B} hX hX' n hB h1 h2 => by
      have k1 : u ≠ u' := fun e => (third_base (YF hX) (YF hX') (SF hB) n (by simp : u ∈ ({v, u, r} : Finset V)) (by simp [e]) h1).elim (nSY hB hX) (nSY hB hX')
      have k2 : r ∉ B := fun h => (third_base (YF hX) (YF hX') (SF hB) n (by simp : r ∈ ({v, u, r} : Finset V)) (by simp) h).elim (nSY hB hX) (nSY hB hX')
      obtain ⟨w, wB, n1, n2, -⟩ := third (Q.set.three B (SF hB)) h1 h2 k1
      have k3 : u ≠ r := fun e => k2 (e ▸ h1)
      have k4 : u' ≠ r := fun e => k2 (e ▸ h2)
      rcases Q.set.square u w u' r (cl _ (SF hB) u h1 w wB n1.symm) (cl _ (SF hB) w wB u' h2 n2) (cl _ (YF hX') u' (by simp) r (by simp) k4) (cl _ (YF hX) r (by simp) u (by simp) k3.symm) with e | e
      · exact k1 e
      · exact k2 (e ▸ wB)
  -- order them
  have ord : ∀ {r X X'}, X ∈ Y → X' ∈ Y → X ≠ X' → r ∈ X → r ∈ X' → (r = h ∧ g ∉ X ∨ r = g ∧ h ∉ X) → (r = h ∧ g ∉ X' ∨ r = g ∧ h ∉ X') →
      ∃ v u v' u', ({v, u, r} : Finset V) ∈ Y ∧ ({v', r, u'} : Finset V) ∈ Y ∧ ({v, u, r} : Finset V) ≠ {v', r, u'} ∧ IsBoundary F v ∧ IsBoundary F v' ∧ u ∈ S₁ ∧ u' ∈ S₂ :=
    fun {r X X'} hX hX' n hr hr' a a' => by
      obtain ⟨v, u, rfl, b1, b2⟩ := one hX hr a
      obtain ⟨v', u', rfl, b1', b2'⟩ := one hX' hr' a'
      rcases b2 with b2 | b2 <;> rcases b2' with b2' | b2'
      · exact (diff hX hX' n S1 b2 b2').elim
      · exact ⟨v, u, v', u', hX, by rwa [Finset.pair_comm r u'], by rwa [Finset.pair_comm r u'], b1, b1', b2, b2'⟩
      · exact ⟨v', u', v, u, hX', by rwa [Finset.pair_comm r u], by rw [Finset.pair_comm r u]; exact n.symm, b1', b1, b2', b2⟩
      · exact (diff hX hX' n S2 b2 b2').elim
  obtain ⟨a, a₁, a₂, rfl, pa, ha1, ha2⟩ := free x0 x0h x0g
  obtain ⟨b, b₁, c, c₁, mB, mC, nBC, pb, pc, hb1, hc1⟩ := ord x1 x2 n12 x1h x2h (Or.inl ⟨rfl, dis _ x1 x1h⟩) (Or.inl ⟨rfl, dis _ x2 x2h⟩)
  obtain ⟨d, d₁, e, e₁, mD, mE, nDE, pd, pe, hd1, he1⟩ := ord x3 x4 n34 x3g x4g (Or.inr ⟨rfl, fun h => dis _ x3 h x3g⟩) (Or.inr ⟨rfl, fun h => dis _ x4 h x4g⟩)
  -- three rays of a member of `S`, from three members of `Y`
  have trip : ∀ {B X X' X'' u u' u''}, B ∈ S → X ∈ Y → X' ∈ Y → X'' ∈ Y → X ≠ X' → X ≠ X'' → X' ≠ X'' → u ∈ X → u' ∈ X' → u'' ∈ X'' → u ∈ B → u' ∈ B → u'' ∈ B → ({u, u', u''} : Finset V) = B :=
    fun {B X X' X'' u u' u''} hB hX hX' hX'' n1 n2 n3 a1 a2 a3 b1 b2 b3 => by
      have k : ∀ {X X' u u'}, X ∈ Y → X' ∈ Y → X ≠ X' → u ∈ X → u' ∈ X' → u ∈ B → u ≠ u' := fun hX hX' n a a' b e =>
        (third_base (YF hX) (YF hX') (SF hB) n a (e ▸ a') b).elim (nSY hB hX) (nSY hB hX')
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Q.set.three B (SF hB), Finset.card_eq_three.2 ⟨u, u', u'', k hX hX' n1 a1 a2 b1, k hX hX'' n2 a1 a3 b1, k hX' hX'' n3 a2 a3 b2, rfl⟩]
  have ne : ∀ {X X' : Finset V} {r : V}, r ∈ X → r ∉ X' → X' ≠ X := fun a b e => b (e ▸ a)
  have hB : h ∈ ({b, b₁, h} : Finset V) := by simp
  have hC : h ∈ ({c, h, c₁} : Finset V) := by simp
  have gD : g ∈ ({d, d₁, g} : Finset V) := by simp
  have gE : g ∈ ({e, g, e₁} : Finset V) := by simp
  have eU := trip S1 x0 mB mD (ne hB x0h) (ne gD x0g) (ne gD (dis _ mB hB)) (by simp) (by simp) (by simp) ha1 hb1 hd1
  have eW := trip S2 x0 mC mE (ne hC x0h) (ne gE x0g) (ne gE (dis _ mC hC)) (by simp) (by simp) (by simp) ha2 hc1 he1
  refine ⟨a, a₁, a₂, b, b₁, c, c₁, d, d₁, e, e₁, ?_, YF x0, YF mB, YF mC, YF mD, YF mE, eU ▸ SF S1, eW ▸ SF S2, pa, pb, pc, pd, pe⟩
  rw [eU, eW]
  have q : ∀ {X B}, X ∈ Y → B ∈ S → X ≠ B := fun a b => (nSY b a).symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨ne hB x0h, ne hC x0h, ne gD x0g, ne gE x0g, q x0 S1, q x0 S2⟩, ⟨nBC, ne gD (dis _ mB hB), ne gE (dis _ mB hB), q mB S1, q mB S2⟩,
    ⟨ne gD (dis _ mC hC), ne gE (dis _ mC hC), q mC S1, q mC S2⟩, ⟨nDE, q mD S1, q mD S2⟩, ⟨q mE S1, q mE S2⟩, nS⟩

/-- Three disjoint pairs. -/
theorem three_pairs {H : SimpleGraph (Finset V)} {U : Finset (Finset V)} (hU : U.card = 6) {a a' b b' c c' : Finset V}
    (nd : [a, a', b, b', c, c'].Nodup) (hs : ∀ x ∈ [a, a', b, b', c, c'], x ∈ U) (h1 : H.Adj a a') (h2 : H.Adj b b') (h3 : H.Adj c c') : Matchable H U := by
  have e : U = ({a, a'} ∪ {b, b'}) ∪ {c, c'} := by
    symm; refine Finset.eq_of_subset_of_card_le (fun x hx => hs x ?_) ?_
    · simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, or_assoc] using hx
    · have := List.toFinset_card_of_nodup nd
      rw [hU]
      refine le_of_eq (this.symm.trans (congrArg _ ?_))
      ext x; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨-, a1, a2, a3, a4⟩, ⟨a7, a8, a9, a10⟩, ⟨-, a13, a14⟩, ⟨a17, a18⟩, -⟩ := nd
  rw [e]
  refine munion (munion (pair_match h1) (pair_match h2) ?_) (pair_match h3) ?_
  all_goals
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hx'
  · rcases hx with rfl | rfl <;> rcases hx' with e | e <;> exact absurd e (by assumption)
  · rcases hx with (rfl | rfl) | (rfl | rfl) <;> rcases hx' with e | e <;> exact absurd e (by assumption)

/-- In the graph of three paths `a`, `b`, `c` are safe for `h`. -/
theorem Theta.safe {a a₁ a₂ b b₁ c c₁ d d₁ e e₁ : V} (K : Theta F h g a a₁ a₂ b b₁ c c₁ d d₁ e e₁) (Z : Setting G F) (h7 : F.card = 7) :
    Two.Safe h F a ∧ Two.Safe h F b ∧ Two.Safe h F c := by
  have nd := K.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, ⟨n7, n8, n9, n10, n11⟩, ⟨n12, n13, n14, n15⟩, ⟨n16, n17, n18⟩, ⟨n19, n20⟩, n21, -⟩ := nd
  have hB : h ∈ ({b, b₁, h} : Finset V) := by simp
  have hC : h ∈ ({c, h, c₁} : Finset V) := by simp
  have no : ∀ {X : Finset V}, X ∈ F → ({b, b₁, h} : Finset V) ≠ X → ({c, h, c₁} : Finset V) ≠ X → h ∉ X := fun hX a b k => by
    rcases Z.plain.two _ K.mB _ K.mC _ hX h hB hC k with e | e | e
    exacts [n7 e, a e, b e]
  have hA := no K.mA (Ne.symm n1) (Ne.symm n2)
  have hD := no K.mD n8 n12
  have hU := no K.mU n10 n14
  have hW := no K.mW n11 n15
  have nh : ∀ {X : Finset V} {w : V}, h ∉ X → w ∈ X → w ≠ h := fun a b e => a (e ▸ b)
  have six : ∀ {X}, X ∈ F → (F.erase X).card = 6 := fun hX => by rw [Finset.card_erase_of_mem hX, h7]
  have DE : (Use (· ≠ h)).Adj ({d, d₁, g} : Finset V) {e, g, e₁} := ⟨n16, g, nh hD (by simp), by simp, by simp⟩
  have BU : (Use (· ≠ h)).Adj ({b, b₁, h} : Finset V) {a₁, b₁, d₁} := ⟨n10, b₁, nh hU (by simp), by simp, by simp⟩
  have CW : (Use (· ≠ h)).Adj ({c, h, c₁} : Finset V) {a₂, c₁, e₁} := ⟨n15, c₁, nh hW (by simp), by simp, by simp⟩
  have AU : (Use (· ≠ h)).Adj ({a, a₁, a₂} : Finset V) {a₁, b₁, d₁} := ⟨n5, a₁, nh hU (by simp), by simp, by simp⟩
  have AW : (Use (· ≠ h)).Adj ({a, a₁, a₂} : Finset V) {a₂, c₁, e₁} := ⟨n6, a₂, nh hW (by simp), by simp, by simp⟩
  have er : ∀ {X Y : Finset V}, X ∈ F → X ≠ Y → X ∈ F.erase Y := fun a b => Finset.mem_erase.2 ⟨b, a⟩
  refine ⟨⟨K.pa, _, K.mA, by simp, three_pairs (six K.mA) ?_ ?_ BU CW DE⟩, ⟨K.pb, _, K.mB, by simp, three_pairs (six K.mB) ?_ ?_ AU CW DE⟩,
    ⟨K.pc, _, K.mC, by simp, three_pairs (six K.mC) ?_ ?_ AW BU DE⟩⟩
  any_goals
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, Ne.symm n7, Ne.symm n10, Ne.symm n11, Ne.symm n14, Ne.symm n15, Ne.symm n17,
      Ne.symm n18, Ne.symm n19, Ne.symm n20, Ne.symm n21, Ne.symm n5, Ne.symm n6, not_false_eq_true, and_self]
  all_goals
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  · rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [er K.mB (Ne.symm n1), er K.mU (Ne.symm n5), er K.mC (Ne.symm n2), er K.mW (Ne.symm n6), er K.mD (Ne.symm n3), er K.mE (Ne.symm n4)]
  · rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [er K.mA n1, er K.mU (Ne.symm n10), er K.mC (Ne.symm n7), er K.mW (Ne.symm n11), er K.mD (Ne.symm n8), er K.mE (Ne.symm n9)]
  · rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [er K.mA n2, er K.mW (Ne.symm n15), er K.mB n7, er K.mU (Ne.symm n14), er K.mD (Ne.symm n12), er K.mE (Ne.symm n13)]

end SharedPair
