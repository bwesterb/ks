import SharedPair.Common

/-!
# A boundary ray that is safe for `h` and safe for `g`

`common_safe`: `F` factor-critical, at most nine bases, `h`, `g` two rays inside, at least three boundary rays and two of them safe for `g`:
some boundary ray is safe for both, each by itself.  If more than half are safe for each this is clear; the exceptional nine bases of
`Common.lean` are done by hand (`One.special`).
-/

open Classical
open SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside

namespace SharedPair
variable {V : Type} {G : SimpleGraph V} {F : Finset (Finset V)} {S C : Finset (Finset V)} {P : Finset (Finset (Finset V))} {h g : V}

theorem pair_match {W : Type*} [DecidableEq W] {H : SimpleGraph W} {a b : W} (e : H.Adj a b) : Matchable H {a, b} := by
  refine ⟨fun z => if z = a then b else a, fun z hz => ?_⟩
  have n := e.ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl
  · simp [e, n.symm]
  · simp [e.symm, n.symm]

/-- Four disjoint pairs. -/
theorem four_pairs {H : SimpleGraph (Finset V)} {U : Finset (Finset V)} (hU : U.card = 8) {a a' b b' c c' d d' : Finset V}
    (nd : [a, a', b, b', c, c', d, d'].Nodup) (hs : ∀ x ∈ [a, a', b, b', c, c', d, d'], x ∈ U) (h1 : H.Adj a a') (h2 : H.Adj b b') (h3 : H.Adj c c')
    (h4 : H.Adj d d') : Matchable H U := by
  have e : U = ({a, a'} ∪ {b, b'}) ∪ ({c, c'} ∪ {d, d'}) := by
    symm; refine Finset.eq_of_subset_of_card_le (fun x hx => hs x ?_) ?_
    · simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, or_assoc] using hx
    · have := List.toFinset_card_of_nodup nd
      rw [hU]
      refine le_of_eq (this.symm.trans (congrArg _ ?_))
      ext x; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨-, a1, a2, a3, a4, a5, a6⟩, ⟨a7, a8, a9, a10, a11, a12⟩, ⟨-, a13, a14, a15, a16⟩, ⟨a17, a18, a19, a20⟩, ⟨-, a21, a22⟩, ⟨a23, a24⟩, -⟩ := nd
  rw [e]
  refine munion (munion (pair_match h1) (pair_match h2) ?_) (munion (pair_match h3) (pair_match h4) ?_) ?_
  all_goals
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hx'
  · rcases hx with rfl | rfl <;> rcases hx' with e | e <;> exact absurd e (by assumption)
  · rcases hx with rfl | rfl <;> rcases hx' with e | e <;> exact absurd e (by assumption)
  · rcases hx with (rfl | rfl) | (rfl | rfl) <;> rcases hx' with (e | e) | (e | e) <;> exact absurd e (by assumption)

theorem three_in_two {W : Type*} [DecidableEq W] {S : Finset W} (hS : S.card ≤ 2) {a b c : W} (h1 : a ∈ S) (h2 : b ∈ S) (h3 : c ∈ S) (n1 : a ≠ b) (n2 : a ≠ c) (n3 : b ≠ c) :
    False := by
  have := Finset.two_lt_card_iff.2 ⟨a, b, c, h1, h2, h3, n1, n2, n3⟩; omega

namespace One
variable (Q : One G F h S P C)
include Q

/-- Two bases share at most one ray. -/
theorem one_ray {A B : Finset V} (hA : A ∈ F) (hB : B ∈ F) (n : A ≠ B) {a b : V} (a1 : a ∈ A) (a2 : a ∈ B) (b1 : b ∈ A) (b2 : b ∈ B) : a = b :=
  Q.set.one_ray' hA hB n a1 a2 b1 b2

theorem third_base {A B X : Finset V} (hA : A ∈ F) (hB : B ∈ F) (hX : X ∈ F) (n : A ≠ B) {v : V} (a : v ∈ A) (b : v ∈ B) (x : v ∈ X) : X = A ∨ X = B := by
  rcases Q.set.plain.two A hA B hB X hX v a b x with e | e | e
  exacts [absurd e n, Or.inl e.symm, Or.inr e.symm]

set_option maxHeartbeats 1000000 in
/-- **The exceptional kind.** -/
theorem special (K : Special F S P C) (hne : h ≠ g) {a b : V} (nab : a ≠ b) (sa : Two.Safe g F a) (sb : Two.Safe g F b) :
    ∃ v, Two.Safe h F v ∧ Two.Safe g F v := by
  by_contra! hcon
  have hs := Q.strict
  have hn : P.card = S.card + 1 := by rw [K.p3, K.s2]
  have SF : ∀ B ∈ S, B ∈ F := fun B hB => hs.parts.sub hB
  have CF : ∀ B ∈ C, B ∈ F ∧ B ∉ S := fun B hB => Finset.mem_sdiff.1 (hs.subC hB)
  set U := P.biUnion id with hU
  have mU : ∀ {X}, X ∈ U → ∃ D ∈ P, X ∈ D := fun h => Finset.mem_biUnion.1 h
  have UF : ∀ X ∈ U, X ∈ F ∧ X ∉ S ∧ X ∉ C := fun X hX => by
    obtain ⟨D, hD, h⟩ := mU hX; exact ⟨(Q.mem hD h).1, (Q.mem hD h).2, hs.disjC D hD X h⟩
  have U3 : U.card = 3 := by
    have e : (P.biUnion id).card = ∑ D ∈ P, D.card := Finset.card_biUnion fun D hD D' hD' n => Finset.disjoint_left.2 fun A a b => n (hs.parts.disj D hD D' hD' A a b)
    rw [hU, e, Finset.sum_congr rfl K.one, Finset.sum_const, K.p3]; rfl
  have F9 : F.card = 9 := by
    have := Q.count; rw [K.s2, K.c4, Finset.sum_congr rfl K.one, Finset.sum_const, K.p3] at this; simpa using this.symm
  have cov : ∀ X ∈ F, X ∈ S ∨ X ∈ U ∨ X ∈ C := fun X hX => by
    by_cases h1 : X ∈ S
    · exact Or.inl h1
    · rcases hs.cover X hX h1 with ⟨D, hD, h⟩ | h
      · exact Or.inr (Or.inl (Finset.mem_biUnion.2 ⟨D, hD, h⟩))
      · exact Or.inr (Or.inr h)
  -- a single part
  have lone : ∀ {X}, X ∈ U → {X} ∈ P := fun {X} hX => by
    obtain ⟨D, hD, h⟩ := mU hX
    obtain ⟨Y, rfl⟩ := Finset.card_eq_one.1 (K.one D hD)
    rwa [Finset.mem_singleton.1 h]
  have toS : ∀ {X}, X ∈ U → ∀ {Y}, Y ∈ F → Y ≠ X → ∀ {v}, v ∈ X → v ∈ Y → v ≠ h → Y ∈ S := fun {X} hX {Y} hY n {v} vX vY nv => by
    by_contra hn
    exact nv (Q.closedQ (Finset.mem_insert_of_mem (lone hX)) (Finset.mem_singleton_self X) hY hn (by simpa using n) vX vY)
  have CtoS : ∀ {X}, X ∈ C → ∀ {Y}, Y ∈ F → Y ∉ C → ∀ {v}, v ∈ X → v ∈ Y → v ≠ h → Y ∈ S := fun {X} hX {Y} hY n {v} vX vY nv => by
    by_contra hn
    exact nv (Q.closedQ (Finset.mem_insert_self C P) hX hY hn n vX vY)
  have noU : ∀ X ∈ U, ¬Matchable (Use (· ≠ g)) (F.erase X) := fun X hX hM => by
    have h1 := cut_add F {X}
    have h2 := K.cutD _ (lone hX)
    have h3 : bd ({X} : Finset (Finset V)) = X := by
      ext v; rw [mem_bd]; constructor
      · rintro ⟨⟨A, hA, hv⟩, -⟩; exact Finset.mem_singleton.1 hA ▸ hv
      · exact fun hv => ⟨⟨X, by simp, hv⟩, fun Y hY Z hZ _ _ => (Finset.mem_singleton.1 hY).trans (Finset.mem_singleton.1 hZ).symm⟩
    rw [h3, Q.set.three X (UF X hX).1] at h1
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (pri F {X}).card)
    obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
    rw [h3] at v1
    exact hcon v ⟨mem_bd.1 v2, X, (UF X hX).1, v1, Q.exposed hn (lone hX) (Finset.mem_singleton_self X)⟩ ⟨mem_bd.1 v2, X, (UF X hX).1, v1, hM⟩
  -- `h` lies in two of the single parts
  obtain ⟨B₀, hB0⟩ := Finset.card_pos.1 (by rw [K.s2]; norm_num : 0 < S.card)
  obtain ⟨X1, hX1, X2, hX2, n12, h1, h2⟩ : ∃ X1 ∈ U, ∃ X2 ∈ U, X1 ≠ X2 ∧ h ∈ X1 ∧ h ∈ X2 := by
    obtain ⟨m, hm⟩ := Q.crit B₀ (SF B₀ hB0)
    have mm : ∀ X ∈ U, X ∈ F.erase B₀ := fun X hX => Finset.mem_erase.2 ⟨fun e => (UF X hX).2.1 (e ▸ hB0), (UF X hX).1⟩
    have c1 : (U.filter fun X => m X ∈ S).card ≤ (S.erase B₀).card := Finset.card_le_card_of_injOn m (fun X hX => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hX
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (hm X (mm X a)).1).1, b⟩) fun X hX Y hY e => by
      have a := (hm X (mm X (Finset.mem_filter.1 hX).1)).2.2
      have b := (hm Y (mm Y (Finset.mem_filter.1 hY).1)).2.2
      rw [← a, ← b]; exact congrArg m e
    rw [Finset.card_erase_of_mem hB0, K.s2] at c1
    have c2 := Finset.card_filter_add_card_filter_not (s := U) fun X => m X ∈ S
    obtain ⟨X1, a1, X2, a2, n⟩ := Finset.one_lt_card.1 (by omega : 1 < (U.filter fun X => ¬m X ∈ S).card)
    have key : ∀ X ∈ U.filter (fun X => ¬m X ∈ S), X ∈ U ∧ h ∈ X := fun X hX => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hX
      refine ⟨a, ?_⟩
      obtain ⟨c, ⟨d, v, v1, v2⟩, -⟩ := hm X (mm X a)
      by_contra hh
      exact b (toS a (Finset.mem_of_mem_erase c) d.symm v1 v2 fun e => hh (e ▸ v1))
    exact ⟨X1, (key X1 a1).1, X2, (key X2 a2).1, n, (key X1 a1).2, (key X2 a2).2⟩
  obtain ⟨X3, hX3, n13, n23, allU⟩ : ∃ X3 ∈ U, X3 ≠ X1 ∧ X3 ≠ X2 ∧ ∀ X ∈ U, X = X1 ∨ X = X2 ∨ X = X3 := by
    obtain ⟨X3, a, b, c, d⟩ := third U3 hX1 hX2 n12; exact ⟨X3, a, b, c, d⟩
  have hh : ∀ X ∈ F, h ∈ X → X = X1 ∨ X = X2 := fun X hX hx => Q.third_base (UF _ hX1).1 (UF _ hX2).1 hX n12 h1 h2 hx
  have h3 : h ∉ X3 := fun hx => (hh X3 (UF _ hX3).1 hx).elim n13 n23
  have hC : ∀ X ∈ C, h ∉ X := fun X hX hx => (hh X (CF X hX).1 hx).elim (fun e => (UF _ hX1).2.2 (e ▸ hX)) fun e => (UF _ hX2).2.2 (e ▸ hX)
  -- the matching without `X3` that avoids `h`
  obtain ⟨m, hm⟩ := Q.exposed hn (lone hX3) (Finset.mem_singleton_self X3)
  have m1 := hm X1 (Finset.mem_erase.2 ⟨n13.symm, (UF _ hX1).1⟩)
  have m2 := hm X2 (Finset.mem_erase.2 ⟨n23.symm, (UF _ hX2).1⟩)
  set B1 := m X1 with hB1
  set B2 := m X2 with hB2
  obtain ⟨a1, ⟨d1, α1, α1h, α1X, α1B⟩, e1⟩ := m1
  obtain ⟨a2, ⟨d2, α2, α2h, α2X, α2B⟩, e2⟩ := m2
  have B1S : B1 ∈ S := toS hX1 (Finset.mem_of_mem_erase a1) d1.symm α1X α1B α1h
  have B2S : B2 ∈ S := toS hX2 (Finset.mem_of_mem_erase a2) d2.symm α2X α2B α2h
  have nB : B1 ≠ B2 := fun e => n12 (by rw [← e1, ← e2, e])
  have allS : ∀ B ∈ S, B = B1 ∨ B = B2 := fun B hB => by
    by_contra! hc; exact three_in_two K.s2.le B1S B2S hB nB hc.1.symm hc.2.symm
  -- `g` lies in two bases of `C`
  obtain ⟨g1, hg1, g2, hg2, ng, gg1, gg2⟩ : ∃ g1 ∈ C, ∃ g2 ∈ C, g1 ≠ g2 ∧ g ∈ g1 ∧ g ∈ g2 := by
    have use : ∀ X ∈ U, ∃ A ∈ F.erase X, ∃ B ∈ F.erase X, A ≠ B ∧ g ∈ A ∧ g ∈ B := fun X hX => by
      by_contra! hc
      exact noU X hX (matchable_use (Matchable.mono (H := Use (· ≠ h)) (H' := baseGraph V) (fun _ _ ⟨n, v, _, h1, h2⟩ => ⟨n, v, h1, h2⟩)
        (Q.exposed hn (lone hX) (Finset.mem_singleton_self X))) fun v hv ⟨A, hA, B, hB, n, h1, h2⟩ => by
          obtain rfl : v = g := by_contra hv
          exact hc A hA B hB n h1 h2)
    have gU : ∀ X ∈ U, g ∉ X := fun X hX hgX => by
      obtain ⟨A, hA, B, hB, n, h1, h2⟩ := use X hX
      rcases Q.third_base (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB) (UF X hX).1 n h1 h2 hgX with e | e
      · exact (Finset.mem_erase.1 hA).1 e.symm
      · exact (Finset.mem_erase.1 hB).1 e.symm
    -- the matching `m` uses `g`
    obtain ⟨A, hA, gA, gB⟩ : ∃ A ∈ F.erase X3, g ∈ A ∧ g ∈ m A := by
      by_contra! hc
      refine noU X3 hX3 ⟨m, fun A hA => ?_⟩
      obtain ⟨c1, ⟨c2, v, c3, c4, c5⟩, c6⟩ := hm A hA
      exact ⟨c1, ⟨c2, v, fun e => hc A hA (e ▸ c4) (e ▸ c5), c4, c5⟩, c6⟩
    obtain ⟨c1, ⟨c2, -⟩, c6⟩ := hm A hA
    have inC : ∀ A ∈ F.erase X3, g ∈ A → g ∈ m A → A ∈ C := fun A hA gA gB => by
      rcases cov A (Finset.mem_of_mem_erase hA) with h | h | h
      · exfalso
        rcases allS A h with rfl | rfl
        · rw [e1] at gB; exact gU _ hX1 gB
        · rw [e2] at gB; exact gU _ hX2 gB
      · exact absurd gA (gU A h)
      · exact h
    exact ⟨A, inC A hA gA gB, m A, inC _ c1 gB (by rw [c6]; exact gA), c2, gA, gB⟩
  have gC : ∀ X ∈ F, g ∈ X → X ∈ C := fun X hX gX => by
    rcases Q.third_base (CF _ hg1).1 (CF _ hg2).1 hX ng gg1 gg2 gX with rfl | rfl <;> assumption
  have gS : ∀ X ∈ S, g ∉ X := fun X hX gX => (CF X (gC X (SF X hX) gX)).2 hX
  -- `X3` is joined to both members of `S`
  have toX3 : ∀ B ∈ S, ∃ v, v ∈ X3 ∧ v ∈ B := by
    have h2 := K.cutD _ (lone hX3)
    obtain ⟨u, hu, u', hu', n⟩ := Finset.one_lt_card.1 (by omega : 1 < (cut F {X3}).card)
    have sub : ({X3} : Finset (Finset V)) ⊆ F := by simpa using (UF _ hX3).1
    have get : ∀ u ∈ cut F {X3}, u ∈ X3 ∧ ∃ B ∈ S, u ∈ B := fun u hu => by
      obtain ⟨A, hA, B, hB, vA, vB, -, nB⟩ := mem_cut sub hu
      rw [Finset.mem_singleton] at hA; subst hA
      exact ⟨vA, B, toS hX3 hB (by simpa using nB) vA vB fun e => h3 (e ▸ vA), vB⟩
    obtain ⟨u1, Y, hY, u2⟩ := get u hu
    obtain ⟨u1', Y', hY', u2'⟩ := get u' hu'
    have nY : Y ≠ Y' := fun e => n (Q.one_ray (UF _ hX3).1 (SF Y hY) (fun e => (UF _ hX3).2.1 (e ▸ hY)) u1 u2 u1' (e ▸ u2'))
    intro B hB
    by_cases k : B = Y
    · exact ⟨u, u1, k ▸ u2⟩
    by_cases k' : B = Y'
    · exact ⟨u', u1', k' ▸ u2'⟩
    exact (three_in_two K.s2.le hB hY hY' k k' nY).elim
  obtain ⟨β1, β1X, β1B⟩ := toX3 B1 B1S
  obtain ⟨β2, β2X, β2B⟩ := toX3 B2 B2S
  -- the rays between `S` and `C`
  have γ : ∀ {B X α β}, B ∈ S → X ∈ U → X ≠ X3 → α ∈ X → α ∈ B → β ∈ X3 → β ∈ B → ∀ Y ∈ C, ∀ Y' ∈ C, ∀ v v', v ∈ Y → v ∈ B → v' ∈ Y' → v' ∈ B → v = v' :=
    fun {B X α β} hB hX nX αX αB βX βB Y hY Y' hY' v v' vY vB vY' vB' => by
      have nAB : α ≠ β := fun e => by
        rcases Q.third_base (UF _ hX).1 (UF _ hX3).1 (SF B hB) nX αX (e ▸ βX) αB with k | k
        · exact (UF _ hX).2.1 (k ▸ hB)
        · exact (UF _ hX3).2.1 (k ▸ hB)
      obtain ⟨w, -, -, -, hw⟩ := third (Q.set.three B (SF B hB)) αB βB nAB
      have key : ∀ Y ∈ C, ∀ v, v ∈ Y → v ∈ B → v = w := fun Y hY v vY vB => by
        have no : ∀ Z ∈ U, v ∉ Z := fun Z hZ vZ => by
          rcases Q.third_base (UF _ hZ).1 (SF B hB) (CF Y hY).1 (fun e => (UF _ hZ).2.1 (e ▸ hB)) vZ vB vY with k | k
          · exact (UF _ hZ).2.2 (k ▸ hY)
          · exact (CF Y hY).2 (k ▸ hB)
        rcases hw v vB with rfl | rfl | k
        · exact (no _ hX αX).elim
        · exact (no _ hX3 βX).elim
        · exact k
      rw [key Y hY v vY vB, key Y' hY' v' vY' vB']
  have γ1 := γ B1S hX1 n13.symm α1X α1B β1X β1B
  have γ2 := γ B2S hX2 n23.symm α2X α2B β2X β2B
  have toC : ∀ B ∈ S, ∃ c ∈ C, ∃ v, v ∈ c ∧ v ∈ B := by
    obtain ⟨u, hu, u', hu', n⟩ := Finset.one_lt_card.1 (by rw [K.cutC]; norm_num : 1 < (cut F C).card)
    have get : ∀ u ∈ cut F C, ∃ c ∈ C, ∃ B ∈ S, u ∈ c ∧ u ∈ B := fun u hu => by
      obtain ⟨A, hA, B, hB, vA, vB, -, nB⟩ := mem_cut (fun X hX => (CF X hX).1) hu
      exact ⟨A, hA, B, CtoS hA hB nB vA vB fun e => hC A hA (e ▸ vA), vA, vB⟩
    obtain ⟨c, hc, Y, hY, u1, u2⟩ := get u hu
    obtain ⟨c', hc', Y', hY', u1', u2'⟩ := get u' hu'
    have nY : Y ≠ Y' := fun e => by
      subst e
      rcases allS Y hY with rfl | rfl
      · exact n (γ1 c hc c' hc' u u' u1 u2 u1' u2')
      · exact n (γ2 c hc c' hc' u u' u1 u2 u1' u2')
    intro B hB
    by_cases k : B = Y
    · exact ⟨c, hc, u, u1, k ▸ u2⟩
    by_cases k' : B = Y'
    · exact ⟨c', hc', u', u1', k' ▸ u2'⟩
    exact (three_in_two K.s2.le hB hY hY' k k' nY).elim
  obtain ⟨c1, hc1, w1, w1c, w1B⟩ := toC B1 B1S
  obtain ⟨c2, hc2, w2, w2c, w2B⟩ := toC B2 B2S
  -- each member of `C` has at most two shared rays
  have bdC : ∀ Y ∈ C, ∃ v ∈ Y, IsBoundary F v := by
    have le1 : ∀ A ∈ F, (A.filter (IsBoundary F)).card ≤ 1 := fun A hA => bd_le_one Q.set subset_rfl Q.crit Q.ne1 hA
    intro Y hY
    by_contra! hc
    have h1 : pri F C ⊆ (C.erase Y).biUnion fun A => A.filter (IsBoundary F) := fun v hv => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hv
      obtain ⟨A, hA, vA⟩ := (mem_bd.1 a).1
      exact Finset.mem_biUnion.2 ⟨A, Finset.mem_erase.2 ⟨fun e => hc v (e ▸ vA) (mem_bd.1 b), hA⟩, Finset.mem_filter.2 ⟨vA, mem_bd.1 b⟩⟩
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_biUnion_le).trans (Finset.sum_le_card_nsmul (C.erase Y) _ 1 fun A hA => le1 A (CF A (Finset.mem_of_mem_erase hA)).1))
    rw [K.priC, Finset.card_erase_of_mem hY, K.c4] at h2
    simp at h2
  have deg2 : ∀ Y ∈ C, ∀ Z1 ∈ F, ∀ Z2 ∈ F, ∀ Z3 ∈ F, Y ≠ Z1 → Y ≠ Z2 → Y ≠ Z3 → Z1 ≠ Z2 → Z1 ≠ Z3 → Z2 ≠ Z3 → ∀ u1 u2 u3, u1 ∈ Y → u1 ∈ Z1 → u2 ∈ Y → u2 ∈ Z2 → u3 ∈ Y →
      u3 ∈ Z3 → False := fun Y hY Z1 z1 Z2 z2 Z3 z3 n1 n2 n3 n12 n13 n23 u1 u2 u3 a1 b1 a2 b2 a3 b3 => by
    have YF := (CF Y hY).1
    obtain ⟨v, vY, -, hv⟩ := bdC Y hY
    have ne : ∀ {Z Z' u u'}, Z ∈ F → Z' ∈ F → Y ≠ Z → Y ≠ Z' → Z ≠ Z' → u ∈ Y → u ∈ Z → u' ∈ Z' → u ≠ u' := fun {Z Z' u u'} hZ hZ' n n' m a b c e => by
      rcases Q.set.plain.two Y YF Z hZ Z' hZ' u a b (e ▸ c) with k | k | k
      exacts [n k, n' k, m k]
    have h4 : ({v, u1, u2, u3} : Finset V) ⊆ Y := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have nv : ∀ {Z u}, Z ∈ F → Y ≠ Z → u ∈ Y → u ∈ Z → v ≠ u := fun {Z u} hZ n a b e => n (hv Y YF Z hZ vY (e ▸ b))
    have := Finset.card_le_card h4
    rw [Q.set.three Y YF, Finset.card_insert_of_notMem (by simp [nv z1 n1 a1 b1, nv z2 n2 a2 b2, nv z3 n3 a3 b3]),
      Finset.card_eq_three.2 ⟨u1, u2, u3, ne z1 z2 n1 n2 n12 a1 b1 b2, ne z1 z3 n1 n3 n13 a1 b1 b3, ne z2 z3 n2 n3 n23 a2 b2 b3, rfl⟩] at this
    omega
  have nCS : ∀ {Y B}, Y ∈ C → B ∈ S → Y ≠ B := fun hY hB e => (CF _ hY).2 (e ▸ hB)
  have nCU : ∀ {Y B}, Y ∈ C → B ∈ U → Y ≠ B := fun hY hB e => (UF _ hB).2.2 (e ▸ hY)
  have nSU : ∀ {Y B}, Y ∈ S → B ∈ U → Y ≠ B := fun hY hB e => (UF _ hB).2.1 (e ▸ hY)
  have ncc : c1 ≠ c2 := fun e => by
    obtain ⟨n, hn⟩ := hs.matched
    obtain ⟨p1, ⟨p2, v, -, v1, v2⟩, -⟩ := hn c1 hc1
    exact deg2 c1 hc1 B1 (SF _ B1S) B2 (SF _ B2S) (n c1) (CF _ p1).1 (nCS hc1 B1S) (nCS hc1 B2S) p2 nB (nCS p1 B1S).symm (nCS p1 B2S).symm w1 w2 v w1c w1B (e ▸ w2c) w2B v1 v2
  have E8 : (F.erase X3).card = 8 := by rw [Finset.card_erase_of_mem (UF _ hX3).1, F9]
  have ers : ∀ {Y}, Y ∈ F → Y ≠ X3 → Y ∈ F.erase X3 := fun h n => Finset.mem_erase.2 ⟨n, h⟩
  -- first new matching
  have new1 : ∀ r ∈ C, ∀ s ∈ C, r ≠ s → r ≠ c1 → r ≠ c2 → s ≠ c1 → s ≠ c2 → (∃ v, v ≠ g ∧ v ∈ r ∧ v ∈ s) → False := fun r hr s hs' n r1 r2 s1 s2 hv => by
    refine noU X3 hX3 (four_pairs E8 (a := X1) (a' := X2) (b := B1) (b' := c1) (c := B2) (c' := c2) (d := r) (d' := s) ?_ ?_ ⟨n12, h, hne, h1, h2⟩
      ⟨(nCS hc1 B1S).symm, w1, fun e => gS B1 B1S (e ▸ w1B), w1B, w1c⟩ ⟨(nCS hc2 B2S).symm, w2, fun e => gS B2 B2S (e ▸ w2B), w2B, w2c⟩ ⟨n, hv⟩)
    · simp [n12, (nSU B1S hX1).symm, (nSU B2S hX1).symm, (nSU B1S hX2).symm, (nSU B2S hX2).symm, (nCU hc1 hX1).symm, (nCU hc2 hX1).symm, (nCU hr hX1).symm, (nCU hs' hX1).symm,
        (nCU hc1 hX2).symm, (nCU hc2 hX2).symm, (nCU hr hX2).symm, (nCU hs' hX2).symm, (nCS hc1 B1S).symm, (nCS hc2 B1S).symm, (nCS hr B1S).symm, (nCS hs' B1S).symm,
        nCS hc1 B2S, (nCS hc2 B2S).symm, (nCS hr B2S).symm, (nCS hs' B2S).symm, nB, ncc, r1.symm, r2.symm, s1.symm, s2.symm, n]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [ers (UF _ hX1).1 n13.symm, ers (UF _ hX2).1 n23.symm, ers (SF _ B1S) (nSU B1S hX3), ers (CF _ hc1).1 (nCU hc1 hX3), ers (SF _ B2S) (nSU B2S hX3),
        ers (CF _ hc2).1 (nCU hc2 hX3), ers (CF _ hr).1 (nCU hr hX3), ers (CF _ hs').1 (nCU hs' hX3)]
  -- second new matching
  have gU : ∀ X ∈ U, g ∉ X := fun X hX gX => (UF X hX).2.2 (gC X (UF X hX).1 gX)
  have new2 : ∀ r ∈ C, ∀ s ∈ C, r ≠ s → r ≠ c1 → r ≠ c2 → s ≠ c1 → s ≠ c2 → (∃ v, v ≠ g ∧ v ∈ c1 ∧ v ∈ r) → (∃ v, v ≠ g ∧ v ∈ c2 ∧ v ∈ s) → False :=
    fun r hr s hs' n r1 r2 s1 s2 hv hv' => by
    refine noU X3 hX3 (four_pairs E8 (a := X1) (a' := B1) (b := X2) (b' := B2) (c := c1) (c' := r) (d := c2) (d' := s) ?_ ?_ ⟨(nSU B1S hX1).symm, α1, fun e => gU _ hX1 (e ▸ α1X), α1X, α1B⟩
      ⟨(nSU B2S hX2).symm, α2, fun e => gU _ hX2 (e ▸ α2X), α2X, α2B⟩ ⟨r1.symm, hv⟩ ⟨s2.symm, hv'⟩)
    · simp [n12, (nSU B1S hX1).symm, (nSU B2S hX1).symm, nSU B1S hX2, (nSU B2S hX2).symm, (nCU hc1 hX1).symm, (nCU hc2 hX1).symm, (nCU hr hX1).symm, (nCU hs' hX1).symm,
        (nCU hc1 hX2).symm, (nCU hc2 hX2).symm, (nCU hr hX2).symm, (nCU hs' hX2).symm, (nCS hc1 B1S).symm, (nCS hc2 B1S).symm, (nCS hr B1S).symm, (nCS hs' B1S).symm,
        (nCS hc1 B2S).symm, (nCS hc2 B2S).symm, (nCS hr B2S).symm, (nCS hs' B2S).symm, nB, ncc, r1.symm, r2, s1.symm, s2.symm, n]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [ers (UF _ hX1).1 n13.symm, ers (SF _ B1S) (nSU B1S hX3), ers (UF _ hX2).1 n23.symm, ers (SF _ B2S) (nSU B2S hX3), ers (CF _ hc1).1 (nCU hc1 hX3),
        ers (CF _ hr).1 (nCU hr hX3), ers (CF _ hc2).1 (nCU hc2 hX3), ers (CF _ hs').1 (nCU hs' hX3)]
  -- a base of a ray safe for `g`
  have only4 : ∀ {p q r s t : Finset V}, p ∈ C → q ∈ C → r ∈ C → s ∈ C → p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s → t ∈ C → t = p ∨ t = q ∨ t = r ∨ t = s :=
    fun {p q r s t} hp hq hr hs n1 n2 n3 n4 n5 n6 ht => by
      by_contra! hc
      have h5 : ({t, p, q, r, s} : Finset (Finset V)) ⊆ C := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card h5
      rw [K.c4, Finset.card_insert_of_notMem (by simp [hc]), Finset.card_insert_of_notMem (by simp [n1, n2, n3]), Finset.card_eq_three.2 ⟨q, r, s, n4, n5, n6, rfl⟩] at this
      omega
  have step : ∀ {v}, Two.Safe g F v → ∃ W ∈ C, v ∈ W ∧ W ≠ c1 ∧ W ≠ c2 ∧ ∃ s ∈ C, s ≠ W ∧ s ≠ c1 ∧ s ≠ c2 ∧ ((∃ v, v ≠ g ∧ v ∈ c1 ∧ v ∈ s) ∨ ∃ v, v ≠ g ∧ v ∈ c2 ∧ v ∈ s) := by
    rintro v ⟨bv, W, hW, vW, hM⟩
    have hWC : W ∈ C := by
      rcases cov W hW with k | k | k
      · exact (K.noS W k v vW (mem_bd.2 bv)).elim
      · exact (noU W k hM).elim
      · exact k
    obtain ⟨M, hM⟩ := hM
    have eW : ∀ {Y}, Y ∈ F → Y ≠ W → Y ∈ F.erase W := fun h n => Finset.mem_erase.2 ⟨n, h⟩
    have eU : ∀ {Y}, Y ∈ U → Y ∈ F.erase W := fun h => eW (UF _ h).1 (nCU hWC h).symm
    have inj : ∀ {Y Y'}, Y ∈ F.erase W → Y' ∈ F.erase W → M Y = M Y' → Y = Y' := fun hY hY' e => by rw [← (hM _ hY).2.2, ← (hM _ hY').2.2, e]
    have MS : ∀ {Y}, Y ∈ U → M Y ∈ S ∨ (h ∈ Y ∧ h ∈ M Y) := fun {Y} hY => by
      obtain ⟨p1, ⟨p2, w, -, w1, w2⟩, -⟩ := hM Y (eU hY)
      by_cases e : w = h
      · exact Or.inr ⟨e ▸ w1, e ▸ w2⟩
      · exact Or.inl (toS hY (Finset.mem_of_mem_erase p1) p2.symm w1 w2 e)
    have M3 : M X3 ∈ S := (MS hX3).resolve_right fun k => h3 k.1
    have M12 : M X1 = X2 := by
      by_contra n
      have k1 : M X1 ∈ S := (MS hX1).resolve_right fun k => by
        obtain ⟨p1, ⟨p2, -⟩, -⟩ := hM X1 (eU hX1)
        exact (hh _ (Finset.mem_of_mem_erase p1) k.2).elim p2.symm n
      have k2 : M X2 ∈ S := (MS hX2).resolve_right fun k => by
        obtain ⟨p1, ⟨p2, -⟩, p3⟩ := hM X2 (eU hX2)
        refine (hh _ (Finset.mem_of_mem_erase p1) k.2).elim (fun e => n ?_) p2.symm
        rw [← p3, e]
      exact three_in_two K.s2.le k1 k2 M3 (fun e => n12 (inj (eU hX1) (eU hX2) e)) (fun e => n13.symm (inj (eU hX1) (eU hX3) e)) fun e => n23.symm (inj (eU hX2) (eU hX3) e)
    have M21 : M X2 = X1 := by rw [← M12]; exact (hM X1 (eU hX1)).2.2
    have notU : ∀ {Y}, Y ∈ F.erase W → Y ∉ U → Y ≠ M X3 → M Y ∉ U := fun {Y} hY nY n3 hU => by
      have p := (hM Y hY).2.2
      rcases allU _ hU with e | e | e
      · rw [e, M12] at p; exact nY (p ▸ hX2)
      · rw [e, M21] at p; exact nY (p ▸ hX1)
      · rw [e] at p; exact n3 p.symm
    -- the two members of `S` one after the other
    have main : ∀ {Bi Bj ci cj wi wj : _}, Bi ∈ S → Bj ∈ S → Bi ≠ Bj → (∀ B ∈ S, B = Bi ∨ B = Bj) → ci ∈ C → cj ∈ C → ci ≠ cj → wi ∈ ci → wi ∈ Bi → wj ∈ cj → wj ∈ Bj →
        (∀ Y ∈ C, ∀ Y' ∈ C, ∀ v v', v ∈ Y → v ∈ Bj → v' ∈ Y' → v' ∈ Bj → v = v') → M X3 = Bi →
        (∀ r ∈ C, ∀ s ∈ C, r ≠ s → r ≠ ci → r ≠ cj → s ≠ ci → s ≠ cj → (∃ v, v ≠ g ∧ v ∈ r ∧ v ∈ s) → False) →
        W ≠ ci ∧ W ≠ cj ∧ ∃ s ∈ C, s ≠ W ∧ s ≠ ci ∧ s ≠ cj ∧ ∃ v, v ≠ g ∧ v ∈ ci ∧ v ∈ s := by
      intro Bi Bj ci cj wi wj hBi hBj nij all hci hcj ncij wic wiB wjc wjB hγ e3 hnew
      have Bje : Bj ∈ F.erase W := eW (SF _ hBj) (nCS hWC hBj).symm
      have Bie : Bi ∈ F.erase W := eW (SF _ hBi) (nCS hWC hBi).symm
      obtain ⟨p1, ⟨p2, w, wg, w1, w2⟩, p3⟩ := hM Bj Bje
      have MBi : M Bi = X3 := by rw [← e3]; exact (hM X3 (eU hX3)).2.2
      have hMj : M Bj ∈ C := by
        rcases cov _ (Finset.mem_of_mem_erase p1) with k | k | k
        · rcases all _ k with e | e
          · rw [e, MBi] at p3; exact (nSU hBj hX3 p3.symm).elim
          · exact (p2 e.symm).elim
        · exact (notU Bje (fun k => (nSU hBj k) rfl) (e3 ▸ nij.symm) k).elim
        · exact k
      have hj : M Bj = cj := by
        have := hγ _ hMj cj hcj w wj w2 w1 wjc wjB
        subst this
        rcases Q.third_base (CF _ hcj).1 (SF _ hBj) (CF _ hMj).1 (nCS hcj hBj) wjc wjB w2 with e | e
        · exact e
        · exact (nCS hMj hBj e).elim
      have nWj : W ≠ cj := fun e => (Finset.mem_erase.1 p1).1 (hj.trans e.symm)
      have Mcj : M cj = Bj := by rw [← hj]; exact p3
      -- the partner of another member of `C`
      have part : ∀ r ∈ C, r ≠ W → r ≠ cj → M r ∈ C ∧ M r ≠ r ∧ M r ≠ W ∧ M r ≠ cj ∧ ∃ v, v ≠ g ∧ v ∈ r ∧ v ∈ M r := fun r hr rW rj => by
        have re := eW (CF _ hr).1 rW
        obtain ⟨q1, ⟨q2, v, vg, v1, v2⟩, q3⟩ := hM r re
        have hMr : M r ∈ C := by
          rcases cov _ (Finset.mem_of_mem_erase q1) with k | k | k
          · rcases all _ k with e | e
            · rw [e, MBi] at q3; exact (nCU hr hX3 q3.symm).elim
            · rw [e, hj] at q3; exact (rj q3.symm).elim
          · exact (notU re (fun k => nCU hr k rfl) (e3 ▸ nCS hr hBi) k).elim
          · exact k
        refine ⟨hMr, q2.symm, (Finset.mem_erase.1 q1).1, fun e => ?_, v, vg, v1, v2⟩
        rw [e, Mcj] at q3; exact nCS hr hBj q3.symm
      have nWi : W ≠ ci := fun e => by
        obtain ⟨r, hr⟩ := Finset.card_pos.1 (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ncij.symm, hcj⟩), Finset.card_erase_of_mem hci, K.c4]; norm_num : 0 < ((C.erase ci).erase cj).card)
        obtain ⟨r1, r2⟩ := Finset.mem_erase.1 hr
        obtain ⟨r2, r3⟩ := Finset.mem_erase.1 r2
        obtain ⟨s1, s2, s3, s4, s5⟩ := part r r3 (e ▸ r2) r1
        exact hnew r r3 (M r) s1 s2.symm r2 r1 (e ▸ s3) s4 s5
      obtain ⟨s1, s2, s3, s4, s5⟩ := part ci hci nWi.symm ncij
      exact ⟨nWi, nWj, M ci, s1, s3, s2, s4, s5⟩
    rcases allS _ M3 with e | e
    · obtain ⟨k1, k2, s, k3, k4, k5, k6, k7⟩ := main B1S B2S nB allS hc1 hc2 ncc w1c w1B w2c w2B γ2 e new1
      exact ⟨W, hWC, vW, k1, k2, s, k3, k4, k5, k6, Or.inl k7⟩
    · obtain ⟨k1, k2, s, k3, k4, k5, k6, k7⟩ := main B2S B1S nB.symm (fun B hB => (allS B hB).symm) hc2 hc1 ncc.symm w2c w2B w1c w1B γ1 e
        fun r hr s hs n r1 r2 s1 s2 => new1 r hr s hs n r2 r1 s2 s1
      exact ⟨W, hWC, vW, k2, k1, s, k3, k4, k6, k5, Or.inr k7⟩
  obtain ⟨W, hW, aW, x1, x2, s, hs1, s1, s2, s3, ks⟩ := step sa
  obtain ⟨W', hW', bW', x1', x2', s', hs1', s1', s2', s3', ks'⟩ := step sb
  have nWW : W ≠ W' := fun e => nab (Finset.card_le_one.1 (bd_le_one Q.set subset_rfl Q.crit Q.ne1 (CF _ hW).1) a (Finset.mem_filter.2 ⟨aW, sa.1⟩) b
    (Finset.mem_filter.2 ⟨e ▸ bW', sb.1⟩))
  have es : s = W' := by
    rcases only4 hc1 hc2 hW hW' ncc x1.symm x1'.symm x2.symm x2'.symm nWW hs1 with e | e | e | e
    exacts [(s2 e).elim, (s3 e).elim, (s1 e).elim, e]
  have es' : s' = W := by
    rcases only4 hc1 hc2 hW hW' ncc x1.symm x1'.symm x2.symm x2'.symm nWW hs1' with e | e | e | e
    exacts [(s2' e).elim, (s3' e).elim, e, (s1' e).elim]
  subst es es'
  rcases ks with ⟨v, vg, v1, v2⟩ | ⟨v, vg, v1, v2⟩ <;> rcases ks' with ⟨u, ug, u1, u2⟩ | ⟨u, ug, u1, u2⟩
  · exact deg2 c1 hc1 B1 (SF _ B1S) s (CF _ hs1).1 s' (CF _ hs1').1 (nCS hc1 B1S) s2.symm s2'.symm (nCS hs1 B1S).symm (nCS hs1' B1S).symm s1 w1 v u w1c w1B v1 v2 u1 u2
  · exact new2 s hs1 s' hs1' s1 s2 s3 s2' s3' ⟨v, vg, v1, v2⟩ ⟨u, ug, u1, u2⟩
  · exact new2 s' hs1' s hs1 s1.symm s2' s3' s2 s3 ⟨u, ug, u1, u2⟩ ⟨v, vg, v1, v2⟩
  · exact deg2 c2 hc2 B2 (SF _ B2S) s (CF _ hs1).1 s' (CF _ hs1').1 (nCS hc2 B2S) s3.symm s3'.symm (nCS hs1 B2S).symm (nCS hs1' B2S).symm s1 w2 v u w2c w2B v1 v2 u1 u2

end One

/-- **A boundary ray safe for `h` and safe for `g`.** -/
theorem common_safe (Z : Setting G F) (hc : FactorCritical (baseGraph V) F) (h9 : F.card ≤ 9) (ho : Odd F.card) (h1 : F.card ≠ 1) (hb : 3 ≤ (bd F).card) (hne : h ≠ g)
    (ha : ∃ a b, a ≠ b ∧ Two.Safe h F a ∧ Two.Safe h F b) (hg : ∃ a b, a ≠ b ∧ Two.Safe g F a ∧ Two.Safe g F b) :
    ∃ v, Two.Safe h F v ∧ Two.Safe g F v := by
  obtain ⟨S, P, C, hs⟩ := exists_strict (Use (· ≠ h)) F
  obtain ⟨S', P', C', hs'⟩ := exists_strict (Use (· ≠ g)) F
  have Q : One G F h S P C := ⟨Z, hc, h9, ho, h1, hb, hs⟩
  have Q' : One G F g S' P' C' := ⟨Z, hc, h9, ho, h1, hb, hs'⟩
  obtain ⟨a, b, n, sa, sb⟩ := ha
  obtain ⟨a', b', n', sa', sb'⟩ := hg
  rcases Q.half.2 with k | k
  swap; · exact Q.special k hne n' sa' sb'
  rcases Q'.half.2 with k' | k'
  swap; · obtain ⟨v, v1, v2⟩ := Q'.special k' hne.symm n sa sb; exact ⟨v, v2, v1⟩
  by_contra! hcon
  have d : Disjoint (One.safe h F) (One.safe g F) := Finset.disjoint_left.2 fun v v1 v2 => hcon v (Finset.mem_filter.1 v1).2 (Finset.mem_filter.1 v2).2
  have := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) : One.safe h F ∪ One.safe g F ⊆ bd F)
  rw [Finset.card_union_of_disjoint d] at this
  omega

end SharedPair
