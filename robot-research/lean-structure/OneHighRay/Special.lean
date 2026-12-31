import OneHighRay.Setup

/-!
# The second special kind of lists

`High.tough`: three bases through `h`, one larger part of five or seven bases and five or four single bases.  A choice with a prescribed boundary
ray of the larger part either contains `h`, or its shared mates of `h` stay; if they are in the way (`stuck`), another ray of the base through
`h` is prescribed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds ThreeExtraEnds
open NoFourfold (NoSquare)

namespace OneHighRay
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {S C : Finset (Finset V)} {P : Finset (Finset (Finset V))} {h : V}

namespace High
variable (E : High G T h) (hs : Strict (baseGraph V) (low T h) S P C)
include E hs

/-- **A given ray `e`, a boundary ray of `F` and a ray in each base of `L`.** -/
theorem helper {F : Finset (Finset V)} (hF : F ∈ P) (f1 : F.card ≠ 1) (b5 : 5 ≤ (bd F).card) {L : Finset (Finset V)} (LT : L ⊆ T) {e : V}
    (eF : ∀ A ∈ F, e ∉ A) (eL : ∀ A ∈ L, e ∉ A) (hd : F.card + L.card ≤ 8 ∨ F.card = 7 ∧ L.card ≤ 2)
    (dL : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Dj A B) (dF : ∀ A ∈ L, Dj A (bd F)) :
    ∃ c : Set V, Ind G c ∧ e ∈ c ∧ (∃ v ∈ c, IsBoundary F v) ∧ ∀ A ∈ L, ∃ v ∈ A, v ∈ c := by
  have Q := E.pos hs
  by_cases h8 : F.card + L.card ≤ 8
  · obtain ⟨c, h1, h2, h3⟩ := E.fix (F ∪ L) (Finset.union_subset (fun A hA => (mem_low.1 (Q.mem hF hA).1).1) LT) e
      (fun A hA => (Finset.mem_union.1 hA).elim (eF A) (eL A)) ((Finset.card_union_le _ _).trans h8)
    exact ⟨c, h1, h2, Q.bd_of hF h1 fun A hA => h3 A (Finset.mem_union_left _ hA), fun A hA => h3 A (Finset.mem_union_right _ hA)⟩
  · have h7 : F.card = 7 := by omega
    obtain ⟨A, B, n, hL⟩ := Finset.card_eq_two.1 (show L.card = 2 by omega)
    have mA : A ∈ L := by rw [hL]; simp
    have mB : B ∈ L := by rw [hL]; simp
    have e2 : ∀ X ∈ L, 2 ≤ (X.filter fun u => ¬G.Adj e u).card := fun X hX => by
      have h3 := E.three X (LT hX)
      have s := Finset.card_filter_add_card_filter_not (s := X) (fun u => G.Adj e u)
      have : (X.filter fun u => G.Adj e u).card ≤ 1 := Finset.card_le_one.2 fun u hu v hv =>
        hit_le E.square h3 (E.clique X (LT hX)) (eL X hX) (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2
      omega
    have f2 : 2 ≤ ((bd F).filter fun u => ¬G.Adj e u).card := by
      have := Q.hits hF f1 (v := e) (fun hh => by obtain ⟨A, hA, h1⟩ := mem_biU.1 hh; exact eF A hA h1)
      have s := Finset.card_filter_add_card_filter_not (s := bd F) (fun u => G.Adj e u)
      omega
    obtain ⟨y, hy, a, ha, b, hb, n1, n2, n3⟩ := pick2 E.square (E.three A (LT mA)) (E.three B (LT mB)) (E.clique A (LT mA)) (E.clique B (LT mB)) (dL A mA B mB n)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (e2 A mA) (e2 B mB) f2
      (fun y hy h => dF A mA y h (Finset.mem_filter.1 hy).1) (fun y hy h => dF B mB y h (Finset.mem_filter.1 hy).1)
    obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    refine ⟨{v | v = e ∨ v = y ∨ v = a ∨ v = b}, ?_, Or.inl rfl, ⟨y, Or.inr (Or.inl rfl), mem_bd.1 y1⟩, fun X hX => ?_⟩
    · have key := ind_three n1 n2 n3
      have ke : ∀ w, w = y ∨ w = a ∨ w = b → ¬G.Adj e w := by rintro w (rfl | rfl | rfl) <;> assumption
      rintro v (rfl | v1) w (rfl | w1) g
      · exact G.loopless.irrefl _ g
      · exact ke w w1 g
      · exact ke v v1 g.symm
      · exact key v (by simpa using v1) w (by simpa using w1) g
    · rw [hL] at hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      exacts [⟨a, a1, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨b, b1, Or.inr (Or.inr (Or.inr rfl))⟩]

/-- The data of the special kind: `F` with five bases and five single bases or with seven bases and four. -/
structure Shape (F : Finset (Finset V)) : Prop where
  mem : F ∈ P
  one : F.card ≠ 1
  five : 5 ≤ (bd F).card
  single : ∀ D ∈ P.erase F, D.card = 1
  num : F.card = 5 ∧ (P.erase F).card = 5 ∨ F.card = 7 ∧ (P.erase F).card = 4
  C0 : C = ∅
  st : (star T h).card = 3

omit E hs in
/-- The bases of single parts. -/
theorem card_bases {R : Finset (Finset (Finset V))} (h1 : ∀ D ∈ R, D.card = 1) : (R.biUnion id).card ≤ R.card := by
  refine Finset.card_biUnion_le.trans ?_
  rw [Finset.sum_congr rfl fun D hD => (h1 D hD : (id D).card = 1)]; simp

/-- **Two shared mates in the way**: `m₁ ∈ D₁`, `m₂ ∈ D₂`, and `W` has only one part more than it needs. -/
theorem stuck {F : Finset (Finset V)} (Y : Shape (T := T) (P := P) (C := C) (h := h) F) {D₁ D₂ : Finset (Finset V)} (d1 : D₁ ∈ P) (d2 : D₂ ∈ P) (nD : D₁ ≠ D₂) {m₁ m₂ : V}
    (b1 : IsBoundary D₁ m₁) (b2 : IsBoundary D₂ m₂) (hz : zset G T h = {m₁, m₂}) {B₁ B₂ : Finset V} (hB1 : B₁ ∈ star T h) (hB2 : B₂ ∈ star T h)
    (nB : B₁ ≠ B₂) (mB1 : m₁ ∈ B₁) (mB2 : m₂ ∈ B₂) {W : Finset (Finset V)} (hW : W ⊆ S) (W0 : W.Nonempty)
    (w1 : D₁ ∈ nbh (baseGraph V) P W) (w2 : D₂ ∈ nbh (baseGraph V) P W) (hcard : (nbh (baseGraph V) P W).card = W.card + 1) : Col G T := by
  have Q := E.pos hs
  obtain ⟨t1, hB1h⟩ := mem_star.1 hB1
  obtain ⟨t2, hB2h⟩ := mem_star.1 hB2
  have zm : ∀ w, w ∈ zset G T h ↔ w = m₁ ∨ w = m₂ := fun w => by rw [hz]; simp
  have z1 : m₁ ∈ zset G T h := (zm _).2 (Or.inl rfl)
  have z2 : m₂ ∈ zset G T h := (zm _).2 (Or.inr rfl)
  have h1 : m₁ ≠ h := fun e => (mem_zset.1 z1).2.ne e.symm
  have h2 : m₂ ≠ h := fun e => (mem_zset.1 z2).2.ne e.symm
  have bdj : ∀ {D D'}, D ∈ P → D' ∈ P → ∀ {w}, IsBoundary D w → IsBoundary D' w → D = D' := by
    rintro D D' hD hD' w ⟨⟨A, hA, v1⟩, _⟩ ⟨⟨B, hB, v2⟩, _⟩
    exact Q.disj hD hD' hA hB v1 v2
  have m12 : m₁ ≠ m₂ := fun e => nD (bdj d1 d2 b1 (e ▸ b2))
  have b1' := b1
  have b2' := b2
  obtain ⟨⟨E₁, hE1, mE1⟩, -⟩ := b1'
  obtain ⟨⟨E₂, hE2, mE2⟩, -⟩ := b2'
  have lE1 := Q.mem d1 hE1
  have lE2 := Q.mem d2 hE2
  -- the only bases with `m₁` and `m₂`
  have uniq : ∀ {m}, m ∈ zset G T h → ∀ {X}, X ∈ low T h → m ∈ X → ∀ {X'}, X' ∈ low T h → m ∈ X' → X' = X := fun hm X hX mX X' hX' mX' => by
    by_contra n; exact E.priv hm ⟨_, hX', _, hX, n, mX', mX⟩
  -- two bases through `h`
  have st : ∀ {X X' w}, X ∈ star T h → X' ∈ star T h → X ≠ X' → w ∈ X → w ∈ X' → w = h := fun hX hX' n w1 w2 =>
    E.share (mem_star.1 hX).1 (mem_star.1 hX').1 n w1 (mem_star.1 hX).2 w2 (mem_star.1 hX').2
  set N := nbh (baseGraph V) P W with hN
  have NP : N ⊆ P := Finset.filter_subset _ _
  have ntot : P.card = (P.erase F).card + 1 := by have := Finset.card_erase_add_one Y.mem; omega
  by_cases hab : F ∈ N ∨ 2 ≤ W.card
  · -- (a) the third ray of `B₁`
    obtain ⟨n₁, k1, k2, k3, -⟩ := third (E.three B₁ t1) hB1h mB1 h1.symm
    have nlow : ∀ A ∈ low T h, n₁ ∉ A := fun A hA hn => by
      rcases (zm _).1 (E.in_zset hA hB1 hn k1) with e | e
      · exact k3 e
      · exact k2 (st hB1 hB2 nB k1 (e ▸ mB2))
    obtain ⟨B₃, hB3⟩ := Finset.card_eq_one.1 (show (((star T h).erase B₁).erase B₂).card = 1 by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨nB.symm, hB2⟩), Finset.card_erase_of_mem hB1, Y.st])
    obtain ⟨n32, h3⟩ := Finset.mem_erase.1 (show B₃ ∈ ((star T h).erase B₁).erase B₂ by rw [hB3]; simp)
    obtain ⟨n31, h3⟩ := Finset.mem_erase.1 h3
    obtain ⟨t3, hB3h⟩ := mem_star.1 h3
    have low3 : ∀ {w}, w ∈ B₃ → ∀ A ∈ low T h, w ∉ A := fun {w} hw A hA hn => by
      rcases (zm _).1 (E.in_zset hA h3 hn hw) with e | e
      · exact h1 (st h3 hB1 n31 (e ▸ hw) mB1)
      · exact h2 (st h3 hB2 n32 (e ▸ hw) mB2)
    have n3 : n₁ ∉ B₃ := fun e => k2 (st hB1 h3 n31.symm k1 e)
    obtain ⟨cH, i1, i2, i3, i4⟩ : ∃ c : Set V, Ind G c ∧ n₁ ∈ c ∧ (∃ w ∈ B₃, w ∈ c) ∧ ∀ D ∈ P, D ∉ N → ∃ v ∈ c, IsBoundary D v := by
      by_cases hFN : F ∈ N
      · obtain ⟨c, c1, c2, c3⟩ := E.fix (insert B₃ ((P \ N).biUnion id)) (by
          intro A hA
          rcases Finset.mem_insert.1 hA with rfl | hA
          · exact t3
          · obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
            exact (mem_low.1 (Q.mem (Finset.mem_sdiff.1 hD).1 hA).1).1) n₁ (by
          intro A hA
          rcases Finset.mem_insert.1 hA with rfl | hA
          · exact n3
          · obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
            exact nlow A (Q.mem (Finset.mem_sdiff.1 hD).1 hA).1) (by
          have q1 := card_bases (R := P \ N) fun D hD => by
            obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hD
            exact Y.single D (Finset.mem_erase.2 ⟨fun e => b (e ▸ hFN), a⟩)
          have q2 := Finset.card_sdiff_add_card_eq_card NP
          have q3 := Finset.card_insert_le B₃ ((P \ N).biUnion id)
          have q4 := W0.card_pos
          have q5 := Y.num
          omega)
        exact ⟨c, c1, c2, c3 B₃ (Finset.mem_insert_self _ _), fun D hD hn => Q.bd_of hD c1 fun A hA =>
          c3 A (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨D, Finset.mem_sdiff.2 ⟨hD, hn⟩, hA⟩))⟩
      · have hW2 : 2 ≤ W.card := hab.resolve_left hFN
        have mR : ∀ {D}, D ∈ (P \ N).erase F → D ∈ P ∧ D ∉ N ∧ D ≠ F := fun hD => by
          obtain ⟨a, b⟩ := Finset.mem_erase.1 hD
          obtain ⟨c, d⟩ := Finset.mem_sdiff.1 b
          exact ⟨c, d, a⟩
        have mL : ∀ {A}, A ∈ insert B₃ (((P \ N).erase F).biUnion id) → A = B₃ ∨ ∃ D ∈ (P \ N).erase F, A ∈ D := fun hA => by
          rcases Finset.mem_insert.1 hA with e | hA
          · exact Or.inl e
          · obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA; exact Or.inr ⟨D, hD, hA⟩
        obtain ⟨c, c1, c2, c3, c4⟩ := E.helper hs Y.mem Y.one Y.five (L := insert B₃ (((P \ N).erase F).biUnion id)) (e := n₁)
          (fun A hA => by
            rcases mL hA with rfl | ⟨D, hD, hA⟩
            · exact t3
            · exact (mem_low.1 (Q.mem (mR hD).1 hA).1).1)
          (fun A hA => nlow A (Q.mem Y.mem hA).1)
          (fun A hA => by
            rcases mL hA with rfl | ⟨D, hD, hA⟩
            · exact n3
            · exact nlow A (Q.mem (mR hD).1 hA).1)
          (by
            have q1 := card_bases (R := (P \ N).erase F) fun D hD => Y.single D (Finset.mem_erase.2 ⟨(mR hD).2.2, (mR hD).1⟩)
            have q2 := Finset.card_sdiff_add_card_eq_card NP
            have q3 := Finset.card_insert_le B₃ (((P \ N).erase F).biUnion id)
            have q4 := Finset.card_erase_add_one (Finset.mem_sdiff.2 ⟨Y.mem, hFN⟩)
            have q5 := Y.num
            omega)
          (fun A hA B hB n v v1 v2 => by
            rcases mL hA with rfl | ⟨D, hD, hA1⟩ <;> rcases mL hB with rfl | ⟨D', hD', hB1⟩
            · exact n rfl
            · exact low3 v1 B (Q.mem (mR hD').1 hB1).1 v2
            · exact low3 v2 A (Q.mem (mR hD).1 hA1).1 v1
            · obtain rfl := Q.disj (mR hD).1 (mR hD').1 hA1 hB1 v1 v2
              have := Y.single D (Finset.mem_erase.2 ⟨(mR hD).2.2, (mR hD).1⟩)
              exact n (Finset.card_le_one.1 this.le A hA1 B hB1))
          (fun A hA v v1 v2 => by
            obtain ⟨X, hX, v3⟩ := (mem_bd.1 v2).1
            rcases mL hA with rfl | ⟨D, hD, hA⟩
            · exact low3 v1 X (Q.mem Y.mem hX).1 v3
            · exact (mR hD).2.2 (Q.disj (mR hD).1 Y.mem hA hX v1 v3))
        refine ⟨c, c1, c2, c4 B₃ (Finset.mem_insert_self _ _), fun D hD hn => ?_⟩
        by_cases e : D = F
        · exact e ▸ c3
        · exact Q.bd_of hD c1 fun A hA => c4 A (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨D, Finset.mem_erase.2 ⟨e, Finset.mem_sdiff.2 ⟨hD, hn⟩⟩, hA⟩))
    have hh : h ∉ cH := fun e => i1 h e n₁ i2 (E.clique B₁ t1 h hB1h n₁ k1 k2.symm)
    have nm : ∀ w ∈ cH, (w = n₁ ∨ w ∈ B₃ ∨ ∃ D ∈ P, D ∉ N ∧ IsBoundary D w) → ¬G.Adj m₂ w := fun w hw h' e => by
      have hwT : ∃ X ∈ T, w ∈ X := by
        rcases h' with rfl | h' | ⟨D, hD, -, h'⟩
        · exact ⟨B₁, t1, k1⟩
        · exact ⟨B₃, t3, h'⟩
        · obtain ⟨X, hX, h''⟩ := h'.1; exact ⟨X, (mem_low.1 (Q.mem hD hX).1).1, h''⟩
      obtain ⟨X, hX, hwX⟩ := hwT
      rcases E.only B₂ t2 E₂ (mem_low.1 lE2.1).1 (fun e => (mem_low.1 lE2.1).2 (e ▸ hB2h)) m₂ h2 mB2 mE2 X hX w hwX e with r | r
      · rcases h' with rfl | h' | ⟨D, hD, hn, h'⟩
        · exact k2 (st hB1 hB2 nB k1 r)
        · exact hh (st h3 hB2 n32 h' r ▸ hw)
        · obtain ⟨X, hX, h''⟩ := h'.1
          rcases (zm _).1 (E.in_zset (Q.mem hD hX).1 hB2 h'' r) with rfl | rfl
          · exact hn (bdj hD d1 h' b1 ▸ w1)
          · exact G.loopless.irrefl _ e
      · rcases h' with rfl | h' | ⟨D, hD, hn, h'⟩
        · exact nlow _ lE2.1 r
        · exact low3 h' _ lE2.1 r
        · obtain ⟨X, hX, h''⟩ := h'.1
          exact hn (Q.disj hD d2 hX hE2 h'' r ▸ w2)
    have kd : ∀ D ∈ P, Kept ({m₂} : Set V) D ↔ D = D₂ := fun D hD =>
      ⟨fun ⟨m, hm, h'⟩ => by rw [Set.mem_singleton_iff] at hm; exact bdj hD d2 h' (hm ▸ b2), fun e => ⟨m₂, rfl, e ▸ b2⟩⟩
    have hd2 : ∀ M ⊆ P, M.card ≤ (M.filter fun D => ¬Kept ({m₂} : Set V) D).card + 1 := fun M hM => by
      have q := Finset.card_filter_add_card_filter_not (s := M) (fun D => Kept ({m₂} : Set V) D)
      have : (M.filter fun D => Kept ({m₂} : Set V) D).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
        obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
        obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
        rw [(kd a (hM a1)).1 a2, (kd b (hM b1)).1 b2]
      omega
    refine E.closeT hs (c := {w | (w ∈ cH ∧ (w = n₁ ∨ w ∈ B₃ ∨ ∃ D ∈ P, D ∉ N ∧ IsBoundary D w)) ∨ w = m₂}) (K := {m₂}) (W := W) ?_ (fun w hw => Or.inr hw) ?_ hW
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro v (⟨v1, v2⟩ | rfl) w (⟨w1, w2⟩ | rfl) e
      exacts [i1 v v1 w w1 e, nm v v1 v2 e.symm, nm w w1 w2 e, G.loopless.irrefl _ e]
    · rintro w (⟨-, rfl | h' | ⟨D, hD, -, h'⟩⟩ | rfl)
      · exact ⟨B₁, t1, k1⟩
      · exact ⟨B₃, t3, h'⟩
      · obtain ⟨X, hX, h''⟩ := h'.1; exact ⟨X, (mem_low.1 (Q.mem hD hX).1).1, h''⟩
      · exact ⟨B₂, t2, mB2⟩
    · rintro m rfl
      exact ⟨E₂, lE2.1, mE2, fun X hX hmX => uniq z2 lE2.1 mE2 hX hmX, by rw [Y.C0]; simp, fun e => lE2.2 (hW e)⟩
    · rintro D hD m rfl m' rfl _ _; rfl
    · intro X hX
      rcases X.eq_empty_or_nonempty with rfl | hn
      · simp
      · have := hs.strict X (hX.trans hW) hn
        have := hd2 (nbh (baseGraph V) P X) (Finset.filter_subset _ _)
        omega
    · have q := Finset.card_filter_add_card_filter_not (s := N) (fun D => Kept ({m₂} : Set V) D)
      have : 0 < (N.filter fun D => Kept ({m₂} : Set V) D).card := Finset.card_pos.2 ⟨D₂, Finset.mem_filter.2 ⟨w2, (kd D₂ d2).2 rfl⟩⟩
      rw [← hN]; omega
    · intro X hX hX'
      rcases X.eq_empty_or_nonempty with rfl | hn
      · simp
      have q1 := hs.strict (X ∪ W) (Finset.union_subset hX hW) (hn.mono Finset.subset_union_left)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun A h1 h2 => (hX' A h1).1 h2)] at q1
      have q2 : nbh (baseGraph V) P (X ∪ W) ⊆ ((nbh (baseGraph V) P X).filter fun D => ¬Kept ({m₂} : Set V) D ∧ D ∉ N) ∪ N := fun D hD => by
        by_cases hDN : D ∈ N
        · exact Finset.mem_union_right _ hDN
        obtain ⟨p1, s, s1, p2⟩ := mem_nbh.1 hD
        refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_nbh.2 ⟨p1, s, ?_, p2⟩, fun k => hDN ((kd D p1).1 k ▸ w2), hDN⟩)
        exact (Finset.mem_union.1 s1).resolve_right fun h' => hDN (mem_nbh.2 ⟨p1, s, h', p2⟩)
      have q3 := (Finset.card_le_card q2).trans (Finset.card_union_le _ _)
      rw [← hN]; omega
    · intro D hD _ hn
      obtain ⟨v, v1, v2⟩ := i4 D hD hn
      exact ⟨v, Or.inl ⟨v1, Or.inr (Or.inr ⟨D, hD, hn, v2⟩)⟩, v2⟩
    · intro B hB
      by_cases e1 : B = B₁
      · exact ⟨n₁, e1 ▸ k1, Or.inl ⟨i2, Or.inl rfl⟩, Or.inr nlow⟩
      by_cases e2 : B = B₂
      · exact ⟨m₂, e2 ▸ mB2, Or.inr rfl, Or.inl rfl⟩
      have : B ∈ ((star T h).erase B₁).erase B₂ := Finset.mem_erase.2 ⟨e2, Finset.mem_erase.2 ⟨e1, hB⟩⟩
      rw [hB3, Finset.mem_singleton] at this
      subst this
      obtain ⟨w, w1, w2⟩ := i3
      exact ⟨w, w1, Or.inl ⟨w2, Or.inr (Or.inl w1)⟩, Or.inr (low3 w1)⟩
  · -- (b) one base `A` with `D₁` and `D₂`
    push Not at hab
    obtain ⟨hFN, hW1⟩ := hab
    obtain ⟨A, hA⟩ := Finset.card_eq_one.1 (show W.card = 1 by have := W0.card_pos; omega)
    have AS : A ∈ S := hW (by rw [hA]; simp)
    have lA := hs.parts.sub AS
    have eN : N = {D₁, D₂} := (Finset.eq_of_subset_of_card_le (fun D hD => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD; rcases hD with rfl | rfl <;> assumption) (by rw [Finset.card_pair nD, hcard]; omega)).symm
    have nF1 : D₁ ≠ F := fun e => hFN (e ▸ w1)
    have nF2 : D₂ ≠ F := fun e => hFN (e ▸ w2)
    have c1 := Y.single D₁ (Finset.mem_erase.2 ⟨nF1, d1⟩)
    have c2 := Y.single D₂ (Finset.mem_erase.2 ⟨nF2, d2⟩)
    have one1 : ∀ X ∈ D₁, X = E₁ := fun X hX => Finset.card_le_one.1 c1.le X hX E₁ hE1
    have one2 : ∀ X ∈ D₂, X = E₂ := fun X hX => Finset.card_le_one.1 c2.le X hX E₂ hE2
    have touch : ∀ D ∈ P, D ∉ N → ∀ X ∈ D, ∀ w ∈ A, w ∉ X := fun D hD hn X hX w w1 w2 =>
      hn (mem_nbh.2 ⟨hD, A, by rw [hA]; simp, X, hX, fun e => (Q.mem hD hX).2 (e ▸ AS), w, w1, w2⟩)
    obtain ⟨a₁, a1A, a1E⟩ : ∃ a, a ∈ A ∧ a ∈ E₁ := by
      obtain ⟨-, s, s1, X, hX, -, a, h1, h2⟩ := mem_nbh.1 w1
      rw [hA, Finset.mem_singleton] at s1
      exact ⟨a, s1 ▸ h1, one1 X hX ▸ h2⟩
    obtain ⟨a₂, a2A, a2E⟩ : ∃ a, a ∈ A ∧ a ∈ E₂ := by
      obtain ⟨-, s, s1, X, hX, -, a, h1, h2⟩ := mem_nbh.1 w2
      rw [hA, Finset.mem_singleton] at s1
      exact ⟨a, s1 ▸ h1, one2 X hX ▸ h2⟩
    have nA1 : A ≠ E₁ := fun e => lE1.2 (e ▸ AS)
    have nA2 : A ≠ E₂ := fun e => lE2.2 (e ▸ AS)
    have na1 : a₁ ≠ m₁ := fun e => nA1 (uniq z1 lE1.1 mE1 lA (e ▸ a1A))
    have a2z : a₂ ∉ zset G T h := fun hh => E.priv hh ⟨A, lA, E₂, lE2.1, nA2, a2A, a2E⟩
    obtain ⟨e₁, e1E, e1a, e1m, -⟩ := third (E.set.three E₁ lE1.1) a1E mE1 na1
    have e1A : e₁ ∉ A := fun hh => e1a (E.set.share lA lE1.1 nA1 hh a1A e1E a1E)
    have e1D : ∀ D ∈ P, D ≠ D₁ → ∀ X ∈ D, e₁ ∉ X := fun D hD n X hX hh => n (Q.disj hD d1 hX hE1 hh e1E)
    set R := ((P.erase F).erase D₁).erase D₂ with hR
    have mR : ∀ {D}, D ∈ R ↔ D ≠ D₂ ∧ D ≠ D₁ ∧ D ≠ F ∧ D ∈ P := fun {D} => by simp [hR]
    have Rc : R.card = (P.erase F).card - 2 := by
      rw [hR, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨nD.symm, Finset.mem_erase.2 ⟨nF2, d2⟩⟩), Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨nF1, d1⟩)]; omega
    have R1 : ∀ D ∈ R, D.card = 1 := fun D hD => Y.single D (Finset.mem_erase.2 ⟨(mR.1 hD).2.2.1, (mR.1 hD).2.2.2⟩)
    obtain ⟨cH, i1, i2, i3, i4⟩ := E.helper hs Y.mem Y.one Y.five (L := R.biUnion id) (e := e₁)
      (fun X hX => by
        obtain ⟨D, hD, hX⟩ := Finset.mem_biUnion.1 hX
        exact (mem_low.1 (Q.mem (mR.1 hD).2.2.2 hX).1).1)
      (e1D F Y.mem nF1.symm)
      (fun X hX => by
        obtain ⟨D, hD, hX⟩ := Finset.mem_biUnion.1 hX
        exact e1D D (mR.1 hD).2.2.2 (mR.1 hD).2.1 X hX)
      (by have q1 := card_bases R1; have q2 := Y.num; omega)
      (fun X hX X' hX' n v v1 v2 => by
        obtain ⟨D, hD, hX⟩ := Finset.mem_biUnion.1 hX
        obtain ⟨D', hD', hX'⟩ := Finset.mem_biUnion.1 hX'
        obtain rfl := Q.disj (mR.1 hD).2.2.2 (mR.1 hD').2.2.2 hX hX' v1 v2
        exact n (Finset.card_le_one.1 (R1 D hD).le X hX X' hX'))
      (fun X hX v v1 v2 => by
        obtain ⟨D, hD, hX⟩ := Finset.mem_biUnion.1 hX
        obtain ⟨X', hX', v3⟩ := (mem_bd.1 v2).1
        exact (mR.1 hD).2.2.1 (Q.disj (mR.1 hD).2.2.2 Y.mem hX hX' v1 v3))
    have na : ∀ w ∈ cH, (w = e₁ ∨ ∃ D ∈ P, D ≠ D₁ ∧ D ≠ D₂ ∧ IsBoundary D w) → ¬G.Adj a₂ w := fun w hw h' e => by
      have hwT : ∃ X ∈ low T h, w ∈ X := by
        rcases h' with rfl | ⟨D, hD, -, -, h'⟩
        · exact ⟨E₁, lE1.1, e1E⟩
        · obtain ⟨X, hX, h''⟩ := h'.1; exact ⟨X, (Q.mem hD hX).1, h''⟩
      obtain ⟨X, hX, hwX⟩ := hwT
      rcases E.set.plain.only A lA E₂ lE2.1 nA2 a₂ a2A a2E X hX w hwX e with r | r
      · rcases h' with rfl | ⟨D, hD, n1, n2, h'⟩
        · exact e1A r
        · obtain ⟨X, hX, h''⟩ := h'.1
          exact touch D hD (by rw [eN]; simp [n1, n2]) X hX w r h''
      · rcases h' with rfl | ⟨D, hD, n1, n2, h'⟩
        · exact e1D D₂ d2 nD.symm E₂ hE2 r
        · obtain ⟨X, hX, h''⟩ := h'.1
          exact n2 (Q.disj hD d2 hX hE2 h'' r)
    have a2b : IsBoundary D₂ a₂ := ⟨⟨E₂, hE2, a2E⟩, fun X hX X' hX' _ _ => (one2 X hX).trans (one2 X' hX').symm⟩
    have e1b : IsBoundary D₁ e₁ := ⟨⟨E₁, hE1, e1E⟩, fun X hX X' hX' _ _ => (one1 X hX).trans (one1 X' hX').symm⟩
    refine E.of_good hs ⟨{w | (w ∈ cH ∧ (w = e₁ ∨ ∃ D ∈ P, D ≠ D₁ ∧ D ≠ D₂ ∧ IsBoundary D w)) ∨ w = a₂}, ?_, ?_, fun D hD => ?_⟩
    · rintro v (⟨v1, v2⟩ | rfl) w (⟨w1, w2⟩ | rfl) e
      exacts [i1 v v1 w w1 e, na v v1 v2 e.symm, na w w1 w2 e, G.loopless.irrefl _ e]
    · rintro z hz (⟨-, h'⟩ | rfl)
      · rcases (zm _).1 hz with rfl | rfl <;> rcases h' with e | ⟨D, hD, n1, n2, h'⟩
        · exact e1m e.symm
        · exact n1 (bdj hD d1 h' b1)
        · exact e1D D₂ d2 nD.symm E₂ hE2 (e ▸ mE2)
        · exact n2 (bdj hD d2 h' b2)
      · exact a2z hz
    · by_cases n1 : D = D₁
      · exact ⟨e₁, Or.inl ⟨i2, Or.inl rfl⟩, n1 ▸ e1b⟩
      by_cases n2 : D = D₂
      · exact ⟨a₂, Or.inr rfl, n2 ▸ a2b⟩
      obtain ⟨v, v1, v2⟩ : ∃ v ∈ cH, IsBoundary D v := by
        by_cases e : D = F
        · exact e ▸ i3
        · exact Q.bd_of hD i1 fun X hX => i4 X (Finset.mem_biUnion.2 ⟨D, mR.2 ⟨n2, n1, e, hD⟩, hX⟩)
      exact ⟨v, Or.inl ⟨v1, Or.inr ⟨D, hD, n1, n2, v2⟩⟩, v2⟩

/-- **The case `Tough`.** -/
theorem tough (hp : Pos.Tough P (zset G T h)) : Col G T := by
  obtain ⟨F, hF, hone, ⟨D₀, hD0, hz0⟩, hnum⟩ := hp
  have Q := E.pos hs
  have r3 := E.r3
  have cnt := E.count
  have ml := E.mates_le
  have Z2 := E.Z2
  have pr := E.parts_rays hs
  have f1 : F.card ≠ 1 := by omega
  have tF := Q.table hF f1
  have s1 : ∑ D ∈ P, (D.biUnion id).card = (F.biUnion id).card + 3 * (P.erase F).card := by
    rw [← Finset.add_sum_erase _ _ hF, Finset.sum_congr rfl (g := fun _ => 3) fun D hD => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    obtain ⟨B, h3, h4, -⟩ := Q.single (Finset.mem_of_mem_erase hD) (hone D hD)
    rw [h3, Finset.singleton_biUnion]; exact E.set.three B h4
  have C0 : C = ∅ := by
    by_contra hC
    obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.2 hC
    have h3 := E.set.three B (Finset.mem_sdiff.1 (hs.subC hB)).1
    have := Finset.card_le_card (Finset.subset_biUnion_of_mem id hB)
    simp only [id] at this
    omega
  have Y : Shape (T := T) (P := P) (C := C) (h := h) F := ⟨hF, f1, by omega, hone, by omega, C0, by omega⟩
  obtain ⟨z₀, z0D, z0Z⟩ := Finset.not_disjoint_iff.1 hz0
  have nD0 : D₀ ≠ F := (Finset.mem_erase.1 hD0).1
  -- at most one ray of `Z` in the larger part
  have F1 : ∀ m ∈ zset G T h, ∀ m' ∈ zset G T h, m ∈ bd F → m' ∈ bd F → m = m' := fun m hm m' hm' b b' => by
    by_contra n
    have nz : ∀ {w}, w ∈ bd F → w ≠ z₀ := fun hw e => Q.dj (Finset.mem_of_mem_erase hD0) hF nD0 z₀ z0D (e ▸ hw)
    have : ({m, m', z₀} : Finset V) ⊆ zset G T h := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨m, m', z₀, n, nz b, nz b', rfl⟩] at this
    omega
  -- the choice
  obtain ⟨v, hv⟩ : ∃ v, v ∈ bd F := Finset.card_pos.1 (by have := Y.five; omega)
  have vF := mem_bd.1 hv
  obtain ⟨c₀, h1, h2, h3⟩ := E.fix ((star T h ∪ (P.erase F).biUnion id).filter fun A => v ∉ A) (fun A hA => by
      rcases Finset.mem_union.1 (Finset.mem_filter.1 hA).1 with hA | hA
      · exact (mem_star.1 hA).1
      · obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
        exact (mem_low.1 (Q.mem (Finset.mem_of_mem_erase hD) hA).1).1) v (fun A hA => (Finset.mem_filter.1 hA).2) (by
      have q1 := Finset.card_le_card (Finset.filter_subset (fun A => v ∉ A) (star T h ∪ (P.erase F).biUnion id))
      have q2 := Finset.card_union_le (star T h) ((P.erase F).biUnion id)
      have q3 := card_bases hone
      have := Y.st
      omega)
  have h3' : ∀ A, A ∈ star T h ∨ A ∈ (P.erase F).biUnion id → ∃ w ∈ A, w ∈ c₀ := fun A hA => by
    by_cases e : v ∈ A
    · exact ⟨v, e, h2⟩
    · exact h3 A (Finset.mem_filter.2 ⟨Finset.mem_union.2 hA, e⟩)
  have hbd : ∀ D ∈ P, ∃ w ∈ c₀, IsBoundary D w := fun D hD => by
    by_cases e : D = F
    · exact ⟨v, h2, e ▸ vF⟩
    · exact Q.bd_of hD h1 fun A hA => h3' A (Or.inr (Finset.mem_biUnion.2 ⟨D, Finset.mem_erase.2 ⟨e, hD⟩, hA⟩))
  by_cases hh : h ∈ c₀
  · exact E.of_good hs ⟨c₀, h1, fun z hz hzc => h1 h hh z hzc (mem_zset.1 hz).2, hbd⟩
  set K : Set V := {m | m ∈ c₀ ∧ m ∈ mates G T h} with hK
  have KZ : ∀ m ∈ K, m ∈ zset G T h := fun m hm => (mem_mates.1 hm.2).1
  have kone : ∀ D ∈ P, ∀ m ∈ K, ∀ m' ∈ K, IsBoundary D m → IsBoundary D m' → m = m' := fun D hD m hm m' hm' b b' => by
    by_cases e : D = F
    · subst e; exact F1 m (KZ m hm) m' (KZ m' hm') (mem_bd.2 b) (mem_bd.2 b')
    · have := Q.zone hD (hone D (Finset.mem_erase.2 ⟨e, hD⟩))
      exact Finset.card_le_one.1 this m (Finset.mem_inter.2 ⟨mem_bd.2 b, KZ m hm⟩) m' (Finset.mem_inter.2 ⟨mem_bd.2 b', KZ m' hm'⟩)
  have e0 : nbh (baseGraph V) P ∅ = ∅ := by ext D; simp [mem_nbh]
  by_cases H : ∀ X ⊆ S, X.card ≤ ((nbh (baseGraph V) P X).filter fun D => ¬Kept K D).card
  · refine E.closeT hs (c := {w | w ∈ c₀ ∧ ∃ A ∈ T, w ∈ A}) (K := K) (W := ∅) (fun a ha b hb => h1 a ha.1 b hb.1) (fun m hm => ⟨hm.1, ?_⟩) (fun u hu => hu.2)
      (Finset.empty_subset _) (fun m hm => ?_) kone (fun X hX => by rw [Finset.subset_empty.1 hX]; simp) (by rw [e0]; simp) (fun X hX _ => ?_) (fun D hD _ _ => ?_) (fun B hB => ?_)
    · obtain ⟨⟨A, hA, h'⟩, -⟩ := mem_zset.1 (KZ m hm); exact ⟨A, (mem_low.1 hA).1, h'⟩
    · obtain ⟨⟨A, hA, h'⟩, -⟩ := mem_zset.1 (KZ m hm)
      refine ⟨A, hA, h', fun B hB hmB => ?_, by rw [C0]; simp, by simp⟩
      by_contra n; exact E.priv (KZ m hm) ⟨B, hB, A, hA, n, hmB, h'⟩
    · rw [e0]; simpa using H X hX
    · obtain ⟨w, w1, w2⟩ := hbd D hD
      obtain ⟨A, hA, h'⟩ := w2.1
      exact ⟨w, ⟨w1, A, (mem_low.1 (Q.mem hD hA).1).1, h'⟩, w2⟩
    · obtain ⟨w, w1, w2⟩ := h3' B (Or.inl hB)
      refine ⟨w, w1, ⟨w2, B, (mem_star.1 hB).1, w1⟩, ?_⟩
      by_cases g : ∃ A ∈ low T h, w ∈ A
      · obtain ⟨A, hA, h'⟩ := g
        exact Or.inl ⟨w2, mem_mates.2 ⟨E.in_zset hA hB h' w1, B, hB, w1⟩⟩
      · push Not at g; exact Or.inr g
  · push Not at H
    obtain ⟨W, hW, hlt⟩ := H
    have W0 : W.Nonempty := Finset.card_pos.1 (by omega)
    have hst := hs.strict W hW W0
    have q := Finset.card_filter_add_card_filter_not (s := nbh (baseGraph V) P W) (fun D => Kept K D)
    obtain ⟨D₁, hD1, D₂, hD2, nD⟩ := Finset.one_lt_card.1 (show 1 < ((nbh (baseGraph V) P W).filter fun D => Kept K D).card by omega)
    obtain ⟨w1, m₁, hm1, b1⟩ := Finset.mem_filter.1 hD1
    obtain ⟨w2, m₂, hm2, b2⟩ := Finset.mem_filter.1 hD2
    have d1 := (mem_nbh.1 w1).1
    have d2 := (mem_nbh.1 w2).1
    have bdj : ∀ {D D'}, D ∈ P → D' ∈ P → ∀ {w}, IsBoundary D w → IsBoundary D' w → D = D' := by
      rintro D D' hD hD' w ⟨⟨A, hA, v1⟩, _⟩ ⟨⟨B, hB, v2⟩, _⟩
      exact Q.disj hD hD' hA hB v1 v2
    have m12 : m₁ ≠ m₂ := fun e => nD (bdj d1 d2 b1 (e ▸ b2))
    have hz : zset G T h = {m₁, m₂} := (Finset.eq_of_subset_of_card_le (by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl
      exacts [KZ _ hm1, KZ _ hm2]) (by rw [Finset.card_pair m12]; exact Z2)).symm
    have k2 : ((nbh (baseGraph V) P W).filter fun D => Kept K D).card ≤ 2 := by
      refine (Finset.card_le_card (t := {D₁, D₂}) fun D hD => ?_).trans Finset.card_le_two
      obtain ⟨a, m, hm, b⟩ := Finset.mem_filter.1 hD
      have := KZ m hm
      rw [hz] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl
      · exact Or.inl (bdj (mem_nbh.1 a).1 d1 b b1)
      · exact Or.inr (bdj (mem_nbh.1 a).1 d2 b b2)
    obtain ⟨B₁, hB1, mB1⟩ := (mem_mates.1 hm1.2).2
    obtain ⟨B₂, hB2, mB2⟩ := (mem_mates.1 hm2.2).2
    have nB : B₁ ≠ B₂ := fun e => h1 m₁ hm1.1 m₂ hm2.1 (E.clique B₁ (mem_star.1 hB1).1 m₁ mB1 m₂ (e ▸ mB2) m12)
    exact E.stuck hs Y d1 d2 nD b1 b2 hz hB1 hB2 nB mB1 mB2 hW W0 w1 w2 (by omega)

/-- **All cases.** -/
theorem col : Col G T := by
  rcases (E.pos hs).choose with h | h | h
  · exact E.of_good hs h
  · exact E.sole hs h
  · exact E.tough hs h

end High

/-- **Every list with one high ray of this kind has a colouring.** -/
theorem High.colouring (E : High G T h) : Col G T := by
  obtain ⟨S, P, C, hs⟩ := exists_strict (baseGraph V) (low T h)
  exact E.col hs

end OneHighRay
