import OneHighRay.Choose

/-!
# The list with the bases through `h`

`High G T h`: what is used of the list; `low T h`: its bases that miss `h`; `zset G T h`: the rays of these that are orthogonal to `h`.
`High.count`: the bases that miss `h` have at most `30 - 2 r + z` rays.  `High.closeT`: from a choice to a colouring.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds ThreeExtraEnds
open NoFourfold (NoSquare)

namespace OneHighRay
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {S C : Finset (Finset V)} {P : Finset (Finset (Finset V))} {h : V}

/-- The bases that miss `h`. -/
noncomputable def low (T : Finset (Finset V)) (h : V) : Finset (Finset V) := T.filter fun A => h ∉ A
/-- The bases through `h`. -/
noncomputable def star (T : Finset (Finset V)) (h : V) : Finset (Finset V) := T.filter fun A => h ∈ A
/-- The rays orthogonal to `h` in the bases that miss `h`. -/
noncomputable def zset (G : SimpleGraph V) (T : Finset (Finset V)) (h : V) : Finset V := ((low T h).biUnion id).filter fun w => G.Adj h w
/-- The shared mates of `h`. -/
noncomputable def mates (G : SimpleGraph V) (T : Finset (Finset V)) (h : V) : Finset V := (zset G T h).filter fun w => ∃ B ∈ star T h, w ∈ B

/-- A colouring. -/
def Col (G : SimpleGraph V) (T : Finset (Finset V)) : Prop := ∃ c : Set V, Ind G c ∧ ∀ A ∈ T, ∃ v ∈ A, v ∈ c

theorem mem_low {A : Finset V} : A ∈ low T h ↔ A ∈ T ∧ h ∉ A := Finset.mem_filter
theorem mem_star {A : Finset V} : A ∈ star T h ↔ A ∈ T ∧ h ∈ A := Finset.mem_filter
theorem mem_zset {w : V} : w ∈ zset G T h ↔ (∃ A ∈ low T h, w ∈ A) ∧ G.Adj h w := by rw [zset, Finset.mem_filter, mem_biU]
theorem mem_mates {w : V} : w ∈ mates G T h ↔ w ∈ zset G T h ∧ ∃ B ∈ star T h, w ∈ B := Finset.mem_filter

/-- **What is used of the list.** -/
structure High (G : SimpleGraph V) (T : Finset (Finset V)) (h : V) : Prop where
  square : NoSquare G
  three : ∀ t ∈ T, t.card = 3
  clique : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b
  only : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ∀ v, v ≠ h → v ∈ A → v ∈ B → ∀ C ∈ T, ∀ w ∈ C, G.Adj v w → w ∈ A ∨ w ∈ B
  set : Setting G (low T h)
  fix : Fixed8 G T
  nine : ∀ D ⊆ low T h, D.card = 9 → (∀ B ∈ D, Matchable (baseGraph V) (D.erase B)) → 5 ≤ (bd D).card
  rays : (T.biUnion id).card ≤ 31
  r3 : 3 ≤ (star T h).card
  Z2 : (zset G T h).card ≤ 2

namespace High
variable (E : High G T h)
include E

theorem share {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (n : A ≠ B) {u v : V} (h1 : u ∈ A) (h2 : v ∈ A) (h3 : u ∈ B) (h4 : v ∈ B) : u = v := by
  by_contra huv
  obtain ⟨w, hw, w1, w2, hall⟩ := third (E.three A hA) h1 h2 huv
  by_cases hwB : w ∈ B
  · refine n (Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [E.three A hA, E.three B hB]))
    rcases hall z hz with rfl | rfl | rfl <;> assumption
  · exact huv (hit_le E.square (E.three B hB) (E.clique B hB) hwB h3 h4 (E.clique A hA w hw u h1 w1) (E.clique A hA w hw v h2 w2))

/-- A mate of `h` in a base that misses `h`. -/
theorem in_zset {A B : Finset V} (hA : A ∈ low T h) (hB : B ∈ star T h) {w : V} (h1 : w ∈ A) (h2 : w ∈ B) : w ∈ zset G T h := by
  obtain ⟨b1, b2⟩ := mem_star.1 hB
  exact mem_zset.2 ⟨⟨A, hA, h1⟩, E.clique B b1 h b2 w h2 fun e => (mem_low.1 hA).2 (e ▸ h1)⟩

theorem priv {z : V} (hz : z ∈ zset G T h) : ¬IsShared (low T h) z := fun ⟨A, hA, B, hB, n, h1, h2⟩ => by
  obtain ⟨X, hX⟩ := Finset.card_pos.1 (show 0 < (star T h).card by have := E.r3; omega)
  obtain ⟨x1, x2⟩ := mem_star.1 hX
  obtain ⟨a1, a2⟩ := mem_low.1 hA
  obtain ⟨b1, b2⟩ := mem_low.1 hB
  rcases E.only A a1 B b1 n z (fun e => a2 (e ▸ h1)) h1 h2 X x1 h x2 (mem_zset.1 hz).2.symm with r | r
  · exact a2 r
  · exact b2 r

/-- **The rays of the bases that miss `h`.** -/
theorem count : ((low T h).biUnion id).card + 2 * (star T h).card ≤ 30 + (mates G T h).card := by
  set R := (star T h).biUnion fun B => B.erase h with hR
  have c1 : R.card = 2 * (star T h).card := by
    rw [hR, Finset.card_biUnion fun A hA B hB n => Finset.disjoint_left.2 fun v v1 v2 => ?_, Finset.sum_congr rfl fun B hB => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    · obtain ⟨b1, b2⟩ := mem_star.1 hB
      rw [Finset.card_erase_of_mem b2, E.three B b1]
    · obtain ⟨n1, a⟩ := Finset.mem_erase.1 v1
      exact n1 (E.share (mem_star.1 hA).1 (mem_star.1 hB).1 n a (mem_star.1 hA).2 (Finset.mem_erase.1 v2).2 (mem_star.1 hB).2)
  have c2 : (R ∩ (low T h).biUnion id).card ≤ (mates G T h).card := Finset.card_le_card fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hv
    obtain ⟨B, hB, h1⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨A, hA, h2⟩ := mem_biU.1 h2
    have h1 := Finset.mem_of_mem_erase h1
    exact mem_mates.2 ⟨E.in_zset hA hB h2 h1, B, hB, h1⟩
  have c3 : (insert h (R ∪ (low T h).biUnion id)).card ≤ (T.biUnion id).card := Finset.card_le_card fun v hv => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · obtain ⟨X, hX⟩ := Finset.card_pos.1 (show 0 < (star T v).card by have := E.r3; omega)
      exact mem_biU.2 ⟨X, mem_star.1 hX⟩
    · rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨B, hB, h1⟩ := Finset.mem_biUnion.1 hv
        exact mem_biU.2 ⟨B, (mem_star.1 hB).1, Finset.mem_of_mem_erase h1⟩
      · obtain ⟨B, hB, h1⟩ := mem_biU.1 hv
        exact mem_biU.2 ⟨B, (mem_low.1 hB).1, h1⟩
  rw [Finset.card_insert_of_notMem (fun hh => by
    rcases Finset.mem_union.1 hh with hh | hh
    · obtain ⟨B, hB, h1⟩ := Finset.mem_biUnion.1 hh; exact (Finset.mem_erase.1 h1).1 rfl
    · obtain ⟨B, hB, h1⟩ := mem_biU.1 hh; exact (mem_low.1 hB).2 h1)] at c3
  have := Finset.card_union_add_card_inter R ((low T h).biUnion id)
  have := E.rays
  omega

theorem mates_le : (mates G T h).card ≤ (zset G T h).card := Finset.card_le_card (Finset.filter_subset _ _)

variable (hs : Strict (baseGraph V) (low T h) S P C)
include hs

theorem pos : Pos G (low T h) S P C h (zset G T h) where
  set := E.set
  strict := hs
  rays := by have := E.count; have := E.mates_le; have := E.r3; have := E.Z2; omega
  miss := fun A hA => (mem_low.1 hA).2
  mZ := fun w => mem_zset
  Z2 := E.Z2
  priv := fun z hz => E.priv hz
  fix := fun F hF => E.fix F (hF.trans (Finset.filter_subset _ _))
  nine := E.nine

/-- The rays of the parts and of `C`. -/
theorem parts_rays : ∑ D ∈ P, (D.biUnion id).card + (C.biUnion id).card ≤ ((low T h).biUnion id).card := by
  have Q := E.pos hs
  refine (Nat.add_le_add_right (Q.listP.sum_rays (Exc.dec hs)) _).trans ?_
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset (Finset.biUnion_subset_biUnion_of_subset_left _ Q.subP)
      (Finset.biUnion_subset_biUnion_of_subset_left _ fun A hA => (Finset.mem_sdiff.1 (hs.subC hA)).1))
  · refine Finset.disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨A, hA, h1⟩ := mem_biU.1 hv
    obtain ⟨B, hB, h2⟩ := mem_biU.1 hv'
    obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
    exact hs.disjC D hD B (hs.parts.closed D hD A hA B (hs.subC hB) ⟨fun e => hs.disjC D hD A hA (e ▸ hB), v, h1, h2⟩) hB

/-- **From a choice to a colouring of the whole list.** -/
theorem closeT {c K : Set V} (hc : Ind G c) (hKc : K ⊆ c) (cT : ∀ u ∈ c, ∃ A ∈ T, u ∈ A)
    {W : Finset (Finset V)} (hWS : W ⊆ S)
    (kbase : ∀ m ∈ K, ∃ A ∈ low T h, m ∈ A ∧ (∀ B ∈ low T h, m ∈ B → B = A) ∧ A ∉ C ∧ A ∉ W)
    (kone : ∀ D ∈ P, ∀ m ∈ K, ∀ m' ∈ K, IsBoundary D m → IsBoundary D m' → m = m')
    (hallW : ∀ X ⊆ W, X.card ≤ ((nbh (baseGraph V) P X).filter fun D => ¬Kept K D).card)
    (tight : ((nbh (baseGraph V) P W).filter fun D => ¬Kept K D).card ≤ W.card)
    (hallS : ∀ X ⊆ S, (∀ A ∈ X, A ∉ W ∧ ∀ m ∈ K, m ∉ A) →
      X.card ≤ ((nbh (baseGraph V) P X).filter fun D => ¬Kept K D ∧ D ∉ nbh (baseGraph V) P W).card)
    (hch : ∀ D ∈ P, ¬Kept K D → D ∉ nbh (baseGraph V) P W → ∃ v ∈ c, IsBoundary D v)
    (hst : ∀ B ∈ star T h, ∃ w ∈ B, w ∈ c ∧ (w ∈ K ∨ ∀ A ∈ low T h, w ∉ A)) : Col G T := by
  obtain ⟨c', h1, h2, h3, h4, -⟩ := closing E.set hs hc hKc hWS kbase kone hallW tight hallS hch fun u hu hn w ⟨A, hA, B, hB, n, w1, w2⟩ e => by
    obtain ⟨X, hX, hux⟩ := cT u hu
    rcases E.only A (mem_low.1 hA).1 B (mem_low.1 hB).1 n w (fun e => (mem_low.1 hA).2 (e ▸ w1)) w1 w2 X hX u hux e.symm with r | r
    · exact hn A hA r
    · exact hn B hB r
  refine ⟨c', h1, fun A hA => ?_⟩
  by_cases hh : h ∈ A
  · obtain ⟨w, w1, w2, w3⟩ := hst A (mem_star.2 ⟨hA, hh⟩)
    exact ⟨w, w1, w3.elim (fun k => h3 k) (h4 w w2)⟩
  · exact h2 A (mem_low.2 ⟨hA, hh⟩)

/-- **Boundary rays outside `Z` for all parts: a colouring with `h`.** -/
theorem of_good (hg : Good G P (zset G T h)) : Col G T := by
  obtain ⟨c, c1, c2, c3⟩ := hg
  have Q := E.pos hs
  obtain ⟨X, hX⟩ := Finset.card_pos.1 (show 0 < (star T h).card by have := E.r3; omega)
  have key : ∀ v, (∃ D ∈ P, IsBoundary D v) → ∃ A ∈ low T h, v ∈ A := fun v ⟨D, hD, hv⟩ => Q.bdT hD (mem_bd.2 hv)
  have nh : ∀ v ∈ c, (∃ D ∈ P, IsBoundary D v) → ¬G.Adj h v := fun v hv hb e => c2 v (mem_zset.2 ⟨key v hb, e⟩) hv
  have e0 : nbh (baseGraph V) P ∅ = ∅ := by ext D; simp [mem_nbh]
  refine E.closeT hs (c := {v | (v ∈ c ∧ ∃ D ∈ P, IsBoundary D v) ∨ v = h}) (K := ∅) (W := ∅) ?_ (Set.empty_subset _) ?_ (Finset.empty_subset _)
    (fun m hm => absurd hm (by simp)) (fun D _ m hm => absurd hm (by simp)) (fun X hX => by rw [Finset.subset_empty.1 hX]; simp) (by rw [e0]; simp) ?_ ?_ ?_
  · rintro v (⟨v1, v2⟩ | rfl) w (⟨w1, w2⟩ | rfl) e
    exacts [c1 v v1 w w1 e, nh v v1 v2 e.symm, nh w w1 w2 e, G.loopless.irrefl _ e]
  · rintro v (⟨-, v2⟩ | rfl)
    · obtain ⟨A, hA, h1⟩ := key v v2; exact ⟨A, (mem_low.1 hA).1, h1⟩
    · exact ⟨X, mem_star.1 hX⟩
  · intro Y hY _
    rw [Finset.filter_true_of_mem fun D _ => ⟨fun ⟨m, hm, _⟩ => absurd hm (by simp), by rw [e0]; simp⟩]
    rcases Y.eq_empty_or_nonempty with rfl | hn
    · simp
    · exact (hs.strict Y hY hn).le
  · intro D hD _ _
    obtain ⟨v, v1, v2⟩ := c3 D hD
    exact ⟨v, Or.inl ⟨v1, D, hD, v2⟩, v2⟩
  · exact fun B hB => ⟨h, (mem_star.1 hB).2, Or.inr rfl, Or.inr fun A hA => (mem_low.1 hA).2⟩

/-! ### One boundary ray in the large part -/

/-- **The case `Sole`.** -/
theorem sole (hp : Pos.Sole P) : Col G T := by
  obtain ⟨F, hF, f11, b1, hone⟩ := hp
  have Q := E.pos hs
  have r3 := E.r3
  have cnt := E.count
  have ml := E.mates_le
  have z2 := E.Z2
  have pr := E.parts_rays hs
  have FT : F ⊆ low T h := fun A hA => (Q.mem hF hA).1
  have er := E.set.card_rays FT
  have CT : C ⊆ low T h := fun A hA => (Finset.mem_sdiff.1 (hs.subC hA)).1
  have ec := cost E.set CT
  obtain ⟨k, hk⟩ := even_of_matchable hs.matched
  have eP : P = insert F (P.erase F) := (Finset.insert_erase hF).symm
  have s1 : ∑ D ∈ P, (D.biUnion id).card = (F.biUnion id).card + 3 * (P.erase F).card := by
    rw [← Finset.add_sum_erase _ _ hF, Finset.sum_congr rfl fun D hD => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    obtain ⟨B, h3, h4, -⟩ := Q.single (Finset.mem_of_mem_erase hD) (hone D hD)
    rw [h3, Finset.singleton_biUnion]; exact E.set.three B h4
  have sS : S.card ≤ (P.erase F).card := by
    rcases S.eq_empty_or_nonempty with e | e
    · rw [e]; simp
    · have h1 := hs.strict S subset_rfl e
      have h2 := Finset.card_le_card (Finset.filter_subset (fun D => ∃ s ∈ S, ∃ a ∈ D, (baseGraph V).Adj s a) P)
      rw [Finset.card_erase_of_mem hF]
      change S.card < (P.filter _).card at h1
      omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 b1
  have vF : IsBoundary F v := mem_bd.1 (by rw [hv]; simp)
  obtain ⟨A₀, hA0, vA0⟩ := vF.1
  -- the bases outside `F`
  have c1 : (T \ F).card ≤ (star T h).card + (S.card + ((P.erase F).card + C.card)) := by
    have : T \ F ⊆ star T h ∪ (S ∪ ((P.erase F).biUnion id ∪ C)) := fun A hA => by
      obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hA
      by_cases hh : h ∈ A
      · exact Finset.mem_union_left _ (mem_star.2 ⟨a1, hh⟩)
      refine Finset.mem_union_right _ ?_
      by_cases hS : A ∈ S
      · exact Finset.mem_union_left _ hS
      refine Finset.mem_union_right _ ?_
      rcases hs.cover A (mem_low.2 ⟨a1, hh⟩) hS with ⟨D, hD, h1⟩ | h1
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨D, Finset.mem_erase.2 ⟨fun e => a2 (e ▸ h1), hD⟩, h1⟩)
      · exact Finset.mem_union_right _ h1
    have h1 := Finset.card_le_card this
    have h2 := Finset.card_union_le (star T h) (S ∪ ((P.erase F).biUnion id ∪ C))
    have h3 := Finset.card_union_le S ((P.erase F).biUnion id ∪ C)
    have h4 := Finset.card_union_le ((P.erase F).biUnion id) C
    have h5 : ((P.erase F).biUnion id).card ≤ (P.erase F).card := by
      refine Finset.card_biUnion_le.trans ?_
      rw [Finset.sum_congr rfl fun D hD => (hone D hD : (id D).card = 1)]; simp
    omega
  have c8 : (T \ F).card ≤ 8 := by
    by_contra hlt
    -- the only case for the count
    have hx : (star T h).card = 3 ∧ (P.erase F).card = 3 ∧ S.card = 3 ∧ C.card = 0 := by
      have hC : C.card = 0 ∨ C.card = 2 ∨ C.card = 4 ∨ C.card = 6 ∨ 8 ≤ C.card := by omega
      rcases hC with e | e | e | e | e
      · omega
      · have := ec.1 e; omega
      · have := ec.2.1 e; omega
      · have := ec.2.2.1 e; omega
      · have := ec.2.2.2 e; omega
    obtain ⟨x1, x2, x3, x4⟩ := hx
    have mz : mates G T h = zset G T h := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have Z2' : (zset G T h).card = 2 := by omega
    have full : (P.biUnion id).biUnion id = (low T h).biUnion id := by
      refine Finset.eq_of_subset_of_card_le (Finset.biUnion_subset_biUnion_of_subset_left _ Q.subP) ?_
      have := Q.listP.sum_rays (Exc.dec hs)
      omega
    have inP : ∀ w, (∃ A ∈ low T h, w ∈ A) → ∃ D ∈ P, ∃ B ∈ D, w ∈ B := fun w hw => by
      have := mem_biU.2 hw
      rw [← full] at this
      obtain ⟨B, hB, h1⟩ := mem_biU.1 this
      obtain ⟨D, hD, hB⟩ := Finset.mem_biUnion.1 hB
      exact ⟨D, hD, B, hB, h1⟩
    have k1 : (S.biUnion id).card = 9 := by
      have dj : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint (id A) (id B) := fun A hA B hB n => Finset.disjoint_left.2 fun w w1 w2 => by
        obtain ⟨D, hD, X, hX, w3⟩ := inP w ⟨A, hs.parts.sub hA, w1⟩
        have := Q.mem hD hX
        rcases E.set.plain.two A (hs.parts.sub hA) B (hs.parts.sub hB) X this.1 w w1 w2 w3 with e | e | e
        · exact n e
        · exact this.2 (e ▸ hA)
        · exact this.2 (e ▸ hB)
      rw [Finset.card_biUnion dj, Finset.sum_congr rfl (g := fun _ => 3) fun A hA => (E.set.three A (hs.parts.sub hA) : (id A).card = 3), Finset.sum_const, x3]; rfl
    have k2 : S.biUnion id ∪ zset G T h ⊆ P.biUnion bd := fun w hw => by
      have hw' : ∃ A ∈ low T h, w ∈ A := by
        rcases Finset.mem_union.1 hw with h1 | h1
        · obtain ⟨A, hA, h1⟩ := mem_biU.1 h1; exact ⟨A, hs.parts.sub hA, h1⟩
        · exact (mem_zset.1 h1).1
      obtain ⟨D, hD, B, hB, h2⟩ := inP w hw'
      refine Finset.mem_biUnion.2 ⟨D, hD, mem_bd.2 ⟨⟨B, hB, h2⟩, fun X hX Y hY x y => ?_⟩⟩
      by_contra n
      have hX' := Q.mem hD hX
      have hY' := Q.mem hD hY
      rcases Finset.mem_union.1 hw with h1 | h1
      · obtain ⟨A, hA, h1⟩ := mem_biU.1 h1
        rcases E.set.plain.two X hX'.1 Y hY'.1 A (hs.parts.sub hA) w x y h1 with e | e | e
        · exact n e
        · exact hX'.2 (e ▸ hA)
        · exact hY'.2 (e ▸ hA)
      · exact E.priv h1 ⟨X, hX'.1, Y, hY'.1, n, x, y⟩
    have k3 : Disjoint (S.biUnion id) (zset G T h) := Finset.disjoint_left.2 fun w h1 h2 => by
      obtain ⟨A, hA, h1⟩ := mem_biU.1 h1
      obtain ⟨D, hD, X, hX, w3⟩ := inP w ⟨A, hs.parts.sub hA, h1⟩
      have := Q.mem hD hX
      exact E.priv h2 ⟨A, hs.parts.sub hA, X, this.1, fun e => this.2 (e ▸ hA), h1, w3⟩
    have k4 := Finset.card_le_card k2
    rw [Finset.card_union_of_disjoint k3, k1, Z2'] at k4
    have k5 : (P.biUnion bd).card ≤ ∑ D ∈ P, (bd D).card := Finset.card_biUnion_le
    rw [← Finset.add_sum_erase _ _ hF, b1, Finset.sum_congr rfl fun D hD => (Q.sing (Finset.mem_of_mem_erase hD) (hone D hD)).1, Finset.sum_const, x2] at k5
    simp at k5
    omega
  obtain ⟨c, h1, h2, h3⟩ := E.fix ((T \ F).filter fun A => v ∉ A) (fun A hA => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hA).1).1) v
    (fun A hA => (Finset.mem_filter.1 hA).2) ((Finset.card_le_card (Finset.filter_subset _ _)).trans c8)
  have h3' : ∀ A ∈ T, A ∉ F → ∃ w ∈ A, w ∈ c := fun A hA hn => by
    by_cases e : v ∈ A
    · exact ⟨v, e, h2⟩
    · exact h3 A (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hA, hn⟩, e⟩)
  have MT : ∀ A ∈ F.erase A₀, A ∈ low T h := fun A hA => FT (Finset.mem_of_mem_erase hA)
  obtain ⟨c', g1, g2, g3, -⟩ := weave (G := G) (hs.critical F hF A₀ hA0) (b := {w | w ∈ c ∧ (∃ A ∈ T, w ∈ A) ∧ ∀ A ∈ F.erase A₀, w ∉ A})
    (fun a ha b hb => h1 a ha.1 b hb.1)
    (fun A hA B hB C hC => E.set.plain.two A (MT A hA) B (MT B hB) C (MT C hC))
    (fun A hA B hB n u v h1 h2 h3 h4 => E.set.share (MT A hA) (MT B hB) n h1 h2 h3 h4)
    (fun A hA B hB n w h1 h2 u hu e => by
      have : ∃ C ∈ T, u ∈ C := hu.elim (fun h => h.2.1) fun ⟨C, hC, h⟩ => ⟨C, (mem_low.1 (MT C hC)).1, h⟩
      obtain ⟨C, hC, h'⟩ := this
      exact E.only A (mem_low.1 (MT A hA)).1 B (mem_low.1 (MT B hB)).1 n w (fun e => (mem_low.1 (MT A hA)).2 (e ▸ h1)) h1 h2 C hC u h' e)
    (fun w hw => hw.2.2)
  refine ⟨c', g1, fun A hA => ?_⟩
  by_cases hAF : A ∈ F
  · by_cases e : A = A₀
    · exact ⟨v, e ▸ vA0, g2 ⟨h2, ⟨A, hA, e ▸ vA0⟩, fun B hB hvB => (Finset.mem_erase.1 hB).1 (vF.2 B (Finset.mem_of_mem_erase hB) A₀ hA0 hvB vA0)⟩⟩
    · exact g3 A (Finset.mem_erase.2 ⟨e, hAF⟩)
  · obtain ⟨w, w1, w2⟩ := h3' A hA hAF
    refine ⟨w, w1, g2 ⟨w2, ⟨A, hA, w1⟩, fun B hB hwB => ?_⟩⟩
    obtain ⟨nB, hB'⟩ := Finset.mem_erase.1 hB
    have : IsBoundary F w := ⟨⟨B, hB', hwB⟩, fun X hX Y hY x y => by
      by_contra n
      have hX' := mem_low.1 (FT hX)
      have hY' := mem_low.1 (FT hY)
      by_cases hh : h ∈ A
      · have n0 : w ≠ h := fun e => hX'.2 (e ▸ x)
        rcases E.only X hX'.1 Y hY'.1 n w n0 x y A hA h hh (E.clique A hA w w1 h hh n0) with r | r
        · exact hX'.2 r
        · exact hY'.2 r
      · rcases E.set.plain.two X (FT hX) Y (FT hY) A (mem_low.2 ⟨hA, hh⟩) w x y w1 with e | e | e
        · exact n e
        · exact hAF (e ▸ hX)
        · exact hAF (e ▸ hY)⟩
    have := mem_bd.2 this
    rw [hv, Finset.mem_singleton] at this
    subst this
    exact nB (vF.2 B hB' A₀ hA0 hwB vA0)

end High

end OneHighRay
