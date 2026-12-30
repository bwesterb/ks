import ThreeExtraEnds.TightBase
import ThreeExtraEnds.RowUse

/-!
# The tight case, one of `Dg`, `Dh` a single base

`p` in no ray of the single base `Dg` (`caseA`), or `p` in it and `Dh` not single (`caseB`); all parts in `far` are finished by one ray
each, from the rows of `RowUse.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)} {Dh Dg : Finset (Finset V)}

theorem Cl.nonempty_erase {B : Finset V} (h3 : B.card = 3) (a b : V) : ∃ z ∈ B, z ≠ a ∧ z ≠ b := by
  have h1 := Finset.pred_card_le_card_erase (s := B) (a := a)
  have h2 := Finset.pred_card_le_card_erase (s := B.erase a) (a := b)
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < ((B.erase a).erase b).card)
  obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hz
  obtain ⟨h4, h5⟩ := Finset.mem_erase.1 h4
  exact ⟨z, h5, h4, h3⟩

theorem ind_two {a b : V} (h1 : ¬G.Adj a b) : Ind G {a, b} := by
  rintro u (rfl | rfl) v (rfl | rfl) huv <;> first | exact huv.ne rfl | exact h1 huv | exact h1 huv.symm

theorem ind_three {a b d : V} (h1 : ¬G.Adj a b) (h2 : ¬G.Adj a d) (h3 : ¬G.Adj b d) : Ind G {a, b, d} := by
  rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) huv <;>
    first | exact huv.ne rfl | exact absurd huv ‹_› | exact absurd huv.symm ‹_›

theorem ind_four {a b d e : V} (h1 : ¬G.Adj a b) (h2 : ¬G.Adj a d) (h3 : ¬G.Adj b d) (h4 : ¬G.Adj a e) (h5 : ¬G.Adj b e) (h6 : ¬G.Adj d e) :
    Ind G {a, b, d, e} := by
  rintro u (rfl | rfl | rfl | rfl) v (rfl | rfl | rfl | rfl) huv <;>
    first | exact huv.ne rfl | exact absurd huv ‹_› | exact absurd huv.symm ‹_›

/-- The rays of `X` not joined to `z`, for `z` outside a clique `K ⊇ X`: at most one is lost. -/
theorem Cl.left (hG : NoSquare G) {K X : Finset V} (hK : Cl G K) (hX : X ⊆ K) {z : V} (hz : z ∉ K) :
    X.card ≤ (X.filter fun u => ¬G.Adj z u).card + 1 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := X) (fun u => G.Adj z u)
  have h2 : (X.filter fun u => G.Adj z u).card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
    obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
    obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
    exact hit_le hG hK.1 hK.2 hz (hX u1) (hX v1) u2 v2
  omega

namespace Tight
variable (Q : Tight G T h g p q S P C Dh Dg)
include Q

theorem square : NoSquare G := Q.two.square

/-- A single part. -/
theorem sing {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : ∃ B, D = {B} ∧ Cl G B ∧ bd D = B := by
  obtain ⟨B, hB, hBT, h3, h4⟩ := Q.twoR.single Q.rest hD h1
  refine ⟨B, hB, ⟨h3, Q.two.clique B (Finset.mem_sdiff.1 hBT).1⟩, ?_⟩
  ext v; rw [mem_bd]; refine ⟨fun h => ?_, h4 v⟩
  obtain ⟨A, hA, hv⟩ := h.1
  rw [hB, Finset.mem_singleton] at hA; exact hA ▸ hv

theorem dj {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') {X Y : Finset V} (hX : X ⊆ bd D) (hY : Y ⊆ bd D') : Dj X Y :=
  fun v h1 h2 => Finset.disjoint_left.1 (Q.pdisj hD hD' n) (hX h1) (hY h2)

/-- Hits of a boundary ray on another part. -/
theorem hit {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') (h1 : D'.card ≠ 1) {z : V} (hz : z ∈ bd D) {X : Finset V} (hX : X ⊆ bd D') :
    2 * (X.filter fun u => G.Adj z u).card + 1 ≤ D'.card ∧ X.card = (X.filter fun u => G.Adj z u).card + (X.filter fun u => ¬G.Adj z u).card := by
  have h2 := Q.twoR.hits Q.rest hD hD' n h1 (mem_bd.1 hz)
  have h3 := Finset.card_le_card (Finset.filter_subset_filter (fun u => G.Adj z u) hX)
  exact ⟨by omega, (Finset.card_filter_add_card_filter_not _).symm⟩

theorem cap5 {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') (h5 : D'.card = 5) {X Y : Finset V} (hY : Y ⊆ bd D) (hX : X ⊆ bd D') :
    Cap G Y X := fun z hz => by
  have := (Q.hit hD hD' n (by omega) (hY hz) hX).1; omega

omit Q in
theorem erase_card {X : Finset V} (v : V) : X.card ≤ (X.erase v).card + (if v ∈ X then 1 else 0) := by
  split_ifs with e
  · have := Finset.card_erase_add_one e; omega
  · rw [Finset.erase_eq_of_notMem e]; omega

theorem excl {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') (v : V) :
    (if v ∈ bd D then 1 else 0) + (if v ∈ bd D' then 1 else 0) ≤ 1 := by
  split_ifs with a b
  · exact absurd b (Finset.disjoint_left.1 (Q.pdisj hD hD' n) a)
  all_goals omega

/-- `far` has no other parts than singles: at most six of them. -/
theorem few (hn : ¬Inside g Dg) (h1 : Dg.card = 1) (hs : ∀ K ∈ far S P, K.card = 1) (h6 : (far S P).card ≤ 6) : False :=
  Q.whole hn (by rw [h1, Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul]; omega)

/-- **All parts single, at least seven in `far`**: there is a further ray, a contradiction to 30 (or at most ten bases). -/
theorem many (hh : Dh.card = 1) (hg : Dg.card = 1) (hs : ∀ K ∈ far S P, K.card = 1) (h7 : 7 ≤ (far S P).card) : False := by
  obtain ⟨c1, c2, c3⟩ := Q.count
  have b := Q.bases
  have mh := Q.memP Q.mh
  have mg := Q.memP Q.mg
  have r1 := (Q.rho_one mh hh).1
  have r2 := (Q.rho_one mg hg).1
  have r3 : ∑ K ∈ far S P, rho K = 3 * (far S P).card := by
    rw [Finset.sum_congr rfl fun K hK => (Q.rho_one (mem_far.1 hK).1 (hs K hK)).1, Finset.sum_const, smul_eq_mul, mul_comm]
  have r4 : ∑ K ∈ far S P, K.card = (far S P).card := by
    rw [Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul, mul_one]
  have hmid := Q.mid_le (by omega)
  have cc := Q.cost.2
  have hC : C.card = 0 := by omega
  by_cases h10 : T.card ≤ 10
  · exact Q.min.bad (Q.two.ten T subset_rfl h10)
  -- all 30 rays are rays of the parts
  have hall : ∀ A ∈ S, ∀ v ∈ A, ∃ D ∈ nbh (baseGraph V) P S, ∃ B ∈ D, v ∈ B := by
    intro A hA v hv
    by_contra! hcon
    have hAT := Q.strict.parts.sub hA
    have h1 : insert v ((P.biUnion id).biUnion id) ⊆ T.biUnion id := by
      refine Finset.insert_subset (mem_biU.2 ⟨A, hAT, hv⟩) fun u hu => ?_
      obtain ⟨B, hB, hu⟩ := mem_biU.1 hu
      obtain ⟨D, hD, hB⟩ := Finset.mem_biUnion.1 hB
      exact mem_biU.2 ⟨B, (part_mem Q.strict hD hB).1, hu⟩
    have h2 : v ∉ (P.biUnion id).biUnion id := fun hu => by
      obtain ⟨B, hB, hu⟩ := mem_biU.1 hu
      obtain ⟨D, hD, hB⟩ := Finset.mem_biUnion.1 hB
      by_cases hDN : D ∈ nbh (baseGraph V) P S
      · exact hcon D hDN B hB hu
      · exact Q.free hD hDN hB hA hu hv
    have h3 := (Finset.card_le_card h1).trans Q.two.card
    rw [Finset.card_insert_of_notMem h2] at h3
    have h4 := (Q.twoR.setD Q.rest).sum_rays (Two.dec Q.rest)
    have h5 := Q.split rho
    unfold rho at h5 r1 r2 r3 c1 c2
    omega
  have nh : ¬Inside h Dh := fun hi => Two.inside_ne hi hh
  have ng : ¬Inside g Dg := fun hi => Two.inside_ne hi hg
  -- a base of `S` contains `h` and `g`
  have both : ∀ A ∈ S, h ∈ A ∧ g ∈ A := by
    intro A hA
    have hAT := Q.strict.parts.sub hA
    have h3 := Q.two.three A hAT
    set M := ((nbh (baseGraph V) P S).erase Dh).erase Dg with hM
    have hM1 : M.card ≤ 1 := by have := Q.card_mid; rw [← hM] at this; omega
    have hsub : A ⊆ (({h, g} : Finset V).filter fun v => v ∈ A) ∪ A.filter fun v => ∃ D ∈ M, ∃ B ∈ D, v ∈ B := fun v hv => by
      obtain ⟨D, hD, B, hB, hvB⟩ := hall A hA v hv
      by_cases e : D = Dh
      · subst e
        have := Q.only_h nh B hB A hA v hvB hv
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨by simp [this], hv⟩)
      by_cases e' : D = Dg
      · subst e'
        have := Q.only_g ng B hB A hA v hvB hv
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨by simp [this], hv⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, D, Finset.mem_erase.2 ⟨e', Finset.mem_erase.2 ⟨e, hD⟩⟩, B, hB, hvB⟩)
    have h4 : (A.filter fun v => ∃ D ∈ M, ∃ B ∈ D, v ∈ B).card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
      obtain ⟨u1, D, hD, B, hB, u2⟩ := Finset.mem_filter.1 hu
      obtain ⟨v1, D', hD', B', hB', v2⟩ := Finset.mem_filter.1 hv
      obtain rfl := Finset.card_le_one.1 hM1 D hD D' hD'
      obtain ⟨m1, m2, m3⟩ := Q.mid_mem hD
      have hD1 : D.card = 1 := by
        have t := Q.table (Q.memP m1)
        have e : M = {D} := Finset.eq_singleton_iff_unique_mem.2 ⟨hD, fun X hX => Finset.card_le_one.1 hM1 X hX D hD⟩
        rw [e, Finset.sum_singleton] at c1
        omega
      obtain ⟨X, rfl⟩ := Finset.card_eq_one.1 hD1
      rw [Finset.mem_singleton] at hB hB'
      subst hB'; subst hB
      have hBT := part_mem Q.strict (Q.memP m1) (Finset.mem_singleton_self B)
      by_contra n
      obtain ⟨w, hw, w1, w2, -⟩ := third h3 u1 v1 n
      by_cases hwB : w ∈ B
      · exact hBT.2 (by
          have : A = B := by
            refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [h3, Q.two.three B hBT.1])
            by_contra hxB
            have a1 := Q.two.clique A hAT x hx u u1 fun e => hxB (e ▸ u2)
            have a2 := Q.two.clique A hAT x hx v v1 fun e => hxB (e ▸ v2)
            exact n (hit_le Q.square (Q.two.three B hBT.1) (Q.two.clique B hBT.1) hxB u2 v2 a1 a2)
          exact this ▸ hA)
      · have a1 := Q.two.clique A hAT w hw u u1 w1
        have a2 := Q.two.clique A hAT w hw v v1 w2
        exact n (hit_le Q.square (Q.two.three B hBT.1) (Q.two.clique B hBT.1) hwB u2 v2 a1 a2)
    have h5 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h6 : ({h, g} : Finset V).card ≤ 2 := Finset.card_le_two
    have h7 := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun v => v ∈ A) ({h, g} : Finset V)) (by omega)
    rw [Finset.filter_eq_self] at h7
    exact ⟨h7 h (by simp), h7 g (by simp)⟩
  -- one member is not enough, two members share two rays
  have hS : S.card = 1 ∨ S.card = 2 := by omega
  rcases hS with e | e
  · obtain ⟨A, hA⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    have h3 := Q.two.three A (Q.strict.parts.sub hA)
    obtain ⟨z, hz, z1, z2⟩ := Cl.nonempty_erase h3 h g
    obtain ⟨D, hD, B, hB, hvB⟩ := hall A hA z hz
    have hM : ((nbh (baseGraph V) P S).erase Dh).erase Dg = ∅ := Finset.card_eq_zero.1 (by have := Q.card_mid; omega)
    by_cases e1 : D = Dh
    · subst e1; exact z1 (Q.only_h nh B hB A hA z hvB hz)
    by_cases e2 : D = Dg
    · subst e2; exact z2 (Q.only_g ng B hB A hA z hvB hz)
    have : D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg := Finset.mem_erase.2 ⟨e2, Finset.mem_erase.2 ⟨e1, hD⟩⟩
    rw [hM] at this; simp at this
  · obtain ⟨A, A', n, e'⟩ := Finset.card_eq_two.1 e
    have a1 : A ∈ S := by rw [e']; simp
    have a2 : A' ∈ S := by rw [e']; simp
    obtain ⟨X, hX, -, -, hhX, -⟩ := Q.th
    have x1 := part_mem Q.strict mh hX
    rcases Q.two.two A (Q.strict.parts.sub a1) A' (Q.strict.parts.sub a2) X x1.1 h (both A a1).1 (both A' a2).1 hhX with r | r | r
    · exact n r
    · exact x1.2 (r ▸ a1)
    · exact x1.2 (r ▸ a2)

end Tight

end ThreeExtraEnds
