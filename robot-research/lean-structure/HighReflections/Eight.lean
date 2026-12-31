import HighReflections.Paths

/-!
# One high ray, eight ordinary rays, five bases with two and three with three shared rays: impossible

Not in the text, which excludes this case (29 rays, 13 and 14 bases) with its table `D'`.  Only the counts and "no ring of four" are used.
-/

open scoped InnerProductSpace

namespace HighReflections

open Classical TriangleRules
open FlatBudget HighMultiplicity
open NoFourfold (Covered Shared through)

variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma swap (W : Finset V) (F : Finset (Finset V)) : ∑ v ∈ W, (through F v).card = ∑ B ∈ F, (B.filter (· ∈ W)).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := F) (fun v B => v ∈ B)
  refine h.trans (Finset.sum_congr rfl fun B _ => ?_)
  congr 1; ext v; simp only [Finset.bipartiteBelow, Finset.mem_filter]; tauto

lemma through_split {F K : Finset (Finset V)} (h : K ⊆ F) (v : V) : (through F v).card = (through K v).card + (through (F \ K) v).card := by
  unfold through
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_sdiff_of_subset h]
  exact Finset.disjoint_filter_filter Finset.disjoint_sdiff

variable [Fintype V]

theorem no_eight (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (h9 : numSh T = 9) (h5 : bases T 2 = 5) (h3 : bases T 3 = 3)
    {a : V} (ha : Shared T a) (one : ∀ v, Shared T v → v ≠ a → mult T v = 2) : False := by
  have hL : Linear T := linear_of_embedding hx hT
  set D := big T 2 with hD
  have DT : ∀ {B}, B ∈ D → B ∈ T := fun h => (Finset.mem_filter.1 h).1
  have cD : D.card = 8 := by rw [hD, card_big_two hT, h5, h3]
  set Sh : Finset V := Finset.univ.filter (Shared T) with hSh
  have mSh : ∀ v, v ∈ Sh ↔ Shared T v := fun v => by simp [hSh]
  have sD : ∑ v ∈ Sh, (through D v).card = 19 := by
    simp only [hD, big_two hT]
    rw [Finset.sum_add_distrib, sum_occ, sum_occ, h5, h3]
  -- the bases through `a`, its mates, the other rays
  set X := D.filter (a ∈ ·) with hX
  set S := D \ X with hS
  have XD : X ⊆ D := Finset.filter_subset _ _
  have aS : ∀ {B}, B ∈ S → a ∉ B := fun h h' => (Finset.mem_sdiff.1 h).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 h).1, h'⟩)
  have SD : ∀ {B}, B ∈ S → B ∈ D := fun h => (Finset.mem_sdiff.1 h).1
  have cS : S.card + X.card = 8 := by rw [← cD]; exact Finset.card_sdiff_add_card_eq_card XD
  have cX : X.card = occ T 2 a + occ T 3 a := by rw [← big_two hT]; rfl
  set M := mates T a with hM
  have cM : M.card = occ T 2 a + 2 * occ T 3 a := by rw [hM, card_mates hL, (zz_eq hT ha).1]
  have adj : ∀ {y}, y ∈ M → G.Adj a y := fun h => (mates_adj hT h).1
  have MS : M ⊆ Sh.erase a := fun y hy => Finset.mem_erase.2 ⟨(adj hy).ne', (mSh y).2 (mates_adj hT hy).2⟩
  set N := Sh.erase a \ M with hN
  have cN : N.card + M.card = 8 := by
    rw [hN, Finset.card_sdiff_add_card_eq_card MS, Finset.card_erase_of_mem ((mSh a).2 ha)]
    change numSh T - 1 = 8; omega
  have two : ∀ v ∈ Sh.erase a, (through D v).card ≤ 2 := fun v hv => by
    obtain ⟨n, hv⟩ := Finset.mem_erase.1 hv
    rw [← one v ((mSh v).1 hv) n]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have xM : ∀ y ∈ M, (through X y).card = 1 := fun y hy => by
    obtain ⟨t, ht, h1, h2, n, sy⟩ := mem_mates.1 hy
    refine Finset.card_eq_one.2 ⟨t, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun s hs => ?_⟩⟩
    · refine mem_through.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ht, ?_⟩, h1⟩, h2⟩
      refine (Finset.card_pair n).symm.le.trans (Finset.card_le_card fun q hq => ?_)
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Finset.mem_filter.2 ⟨h2, sy⟩
      · rw [Finset.mem_singleton.1 hq]; exact Finset.mem_filter.2 ⟨h1, ha⟩
    · obtain ⟨hs, ys⟩ := mem_through.1 hs
      obtain ⟨hs, as⟩ := Finset.mem_filter.1 hs
      exact hL.eq (DT hs) ht n ys as h2 h1
  have xN : ∀ v ∈ N, (through X v).card = 0 := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨n, h1⟩ := Finset.mem_erase.1 h1
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun B hB => h2 ?_)
    obtain ⟨hB, vB⟩ := mem_through.1 hB
    obtain ⟨hB, aB⟩ := Finset.mem_filter.1 hB
    exact mem_mates.2 ⟨B, DT hB, aB, vB, n, (mSh v).1 h1⟩
  have sp : ∀ v, (through D v).card = (through X v).card + (through S v).card := through_split XD
  -- the sum over all shared rays
  have total : X.card + M.card + (∑ y ∈ M, (through S y).card + ∑ v ∈ N, (through S v).card) = 19 := by
    rw [← sD, ← Finset.add_sum_erase _ _ ((mSh a).2 ha), ← Finset.sum_sdiff MS, sp a]
    have e0 : (through S a).card = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun B hB => aS (mem_through.1 hB).1 (mem_through.1 hB).2)
    have e1 : (through X a).card = X.card := congrArg _ (Finset.filter_true_of_mem fun B hB => (Finset.mem_filter.1 hB).2)
    have e2 : ∑ y ∈ M, (through D y).card = M.card + ∑ y ∈ M, (through S y).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y hy => by rw [sp, xM y hy]
    have e3 : ∑ y ∈ N, (through D y).card = ∑ y ∈ N, (through S y).card := Finset.sum_congr rfl fun y hy => by rw [sp, xN y hy, zero_add]
    rw [e0, e1, e2]; change _ = _ + (∑ y ∈ N, (through D y).card + _); rw [e3]; omega
  -- the bases with a mate of `a`
  set A := S.filter fun B => ∃ y ∈ M, y ∈ B with hA
  have AS : A ⊆ S := Finset.filter_subset _ _
  have uniq : ∀ {B y y'}, B ∈ S → y ∈ M → y' ∈ M → y ∈ B → y' ∈ B → y = y' := fun {B y y'} hB hy hy' h h' => by
    by_contra n
    obtain ⟨w, h1, h2, e⟩ := TakeOver.third (hT B (DT (SD hB))) h h' n
    have : a = w := square hx (adj hy).symm (adj hy') h2 h1.symm n
    exact aS hB (by rw [this, e]; simp)
  have cA : ∑ y ∈ M, (through S y).card = A.card := by
    rw [swap, Finset.card_eq_sum_ones, hA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun B hB => ?_
    split_ifs with h
    · obtain ⟨y, hy, yB⟩ := h
      exact Finset.card_eq_one.2 ⟨y, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨yB, hy⟩, fun y' h' =>
        uniq hB (Finset.mem_filter.1 h').2 hy (Finset.mem_filter.1 h').1 yB⟩⟩
    · exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun y hy => h ⟨y, (Finset.mem_filter.1 hy).2, (Finset.mem_filter.1 hy).1⟩)
  have oneA : ∀ v ∈ N, (through A v).card ≤ 1 := fun v hv => by
    refine Finset.card_le_one.2 fun B hB B' hB' => ?_
    obtain ⟨hB, vB⟩ := mem_through.1 hB
    obtain ⟨hB', vB'⟩ := mem_through.1 hB'
    obtain ⟨hB, y, hy, yB⟩ := Finset.mem_filter.1 hB
    obtain ⟨hB', y', hy', yB'⟩ := Finset.mem_filter.1 hB'
    have vM := (Finset.mem_sdiff.1 hv).2
    have av : a ≠ v := fun e => aS hB (e ▸ vB)
    have n : v ≠ y := fun e => vM (e ▸ hy)
    have n' : v ≠ y' := fun e => vM (e ▸ hy')
    have := square hx (adj hy) ((hT B (DT (SD hB))).isClique yB vB n.symm) ((hT B' (DT (SD hB'))).isClique vB' yB' n') (adj hy').symm av
    subst this
    exact hL.eq (DT (SD hB)) (DT (SD hB')) n vB yB vB' yB'
  have spA := through_split AS
  have cR : (S \ A).card + A.card = S.card := Finset.card_sdiff_add_card_eq_card AS
  have up : ∑ v ∈ N, (through (S \ A) v).card ≤ 3 * (S \ A).card := by
    rw [swap, mul_comm, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun B hB => (Finset.card_filter_le _ _).trans (hT B (DT (SD (Finset.mem_sdiff.1 hB).1))).card_eq.le
  have sumA : ∑ v ∈ N, (through S v).card = ∑ v ∈ N, (through A v).card + ∑ v ∈ N, (through (S \ A) v).card := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => spA v
  have sA1 : ∑ v ∈ N, (through A v).card ≤ N.card := by rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum oneA
  have le2 : ∀ v ∈ N, (through S v).card ≤ 2 := fun v hv => by have := two v (Finset.mem_sdiff.1 hv).1; have := sp v; omega
  have s2 : ∑ v ∈ N, (through S v).card ≤ N.card * 2 := by rw [← smul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ le2
  have AM : A.card ≤ M.card := by
    rw [← cA, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun y hy => ?_
    have := two y (MS hy); have := sp y; have := xM y hy; omega
  have n5 : N.card = 5 := by omega
  have a3 : A.card = 3 := by omega
  have r2 : (S \ A).card = 2 := by omega
  have eq2 : ∀ v ∈ N, (through S v).card = 2 := fun v hv => by
    by_contra h
    have := Finset.sum_lt_sum le2 ⟨v, hv, lt_of_le_of_ne (le2 v hv) h⟩
    rw [Finset.sum_const, smul_eq_mul] at this; omega
  -- the two bases without a mate
  obtain ⟨D1, D2, n12, eR⟩ := Finset.card_eq_two.1 r2
  have h1 : D1 ∈ S \ A := by rw [eR]; simp
  have h2 : D2 ∈ S \ A := by rw [eR]; simp
  have T1 := DT (SD (Finset.mem_sdiff.1 h1).1)
  have T2 := DT (SD (Finset.mem_sdiff.1 h2).1)
  have ATT : ∀ {B}, B ∈ A → B ∈ T := fun h => DT (SD (AS h))
  have th : ∀ v, through (S \ A) v = ({D1, D2} : Finset (Finset V)).filter (v ∈ ·) := fun v => by rw [← eR]; rfl
  set P := N.filter fun v => v ∈ D1 ∧ v ∉ D2 with hP
  set Q := N.filter fun v => v ∈ D2 ∧ v ∉ D1 with hQ
  set W := N.filter fun v => v ∈ D1 ∧ v ∈ D2 with hW
  have some' : ∀ v ∈ N, v ∈ D1 ∨ v ∈ D2 := fun v hv => by
    by_contra h
    push Not at h
    have : (through (S \ A) v).card = 0 := by rw [th]; exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 (by simp [h.1, h.2]))
    have := oneA v hv; have := eq2 v hv; have := spA v; omega
  have cPQ : N.card = P.card + (Q.card + W.card) := by
    rw [hP, hQ, hW, Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := some' v hv
    by_cases q1 : v ∈ D1 <;> by_cases q2 : v ∈ D2 <;> simp [q1, q2] at this ⊢
  have cW : W.card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
    by_contra n
    obtain ⟨-, u1, u2⟩ := Finset.mem_filter.1 hu
    obtain ⟨-, v1, v2⟩ := Finset.mem_filter.1 hv
    exact n12 (hL.eq T1 T2 n u1 v1 u2 v2)
  have att : ∀ v, v ∈ P ∪ Q → ∃ B ∈ A, v ∈ B := fun v hv => by
    have hN' : v ∈ N ∧ (through (S \ A) v).card ≤ 1 := by
      rw [th]
      rcases Finset.mem_union.1 hv with h | h <;> obtain ⟨h, q1, q2⟩ := Finset.mem_filter.1 h <;> refine ⟨h, ?_⟩ <;>
        simp [Finset.filter_insert, Finset.filter_singleton, q1, q2]
    have := eq2 v hN'.1; have := spA v
    obtain ⟨B, hB⟩ := Finset.card_pos.1 (by omega : 0 < (through A v).card)
    exact ⟨B, (mem_through.1 hB).1, (mem_through.1 hB).2⟩
  have : Nonempty (Finset V) := ⟨D1⟩
  choose! f fA fm using att
  have fA1 : ∀ v ∈ P ∪ Q, f v ≠ D1 ∧ f v ≠ D2 := fun v hv => ⟨fun e => (Finset.mem_sdiff.1 h1).2 (e ▸ fA v hv), fun e => (Finset.mem_sdiff.1 h2).2 (e ▸ fA v hv)⟩
  have iP : Set.InjOn f P := fun u hu v hv e => by
    by_contra n
    have hu' := Finset.mem_union_left Q (Finset.mem_coe.1 hu)
    have hv' := Finset.mem_union_left Q (Finset.mem_coe.1 hv)
    have a1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2.1
    have a2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2.1
    exact (fA1 u hu').1 (hL.eq (ATT (fA u hu')) T1 n (fm u hu') (e ▸ fm v hv') a1 a2)
  have iQ : Set.InjOn f Q := fun u hu v hv e => by
    by_contra n
    have hu' := Finset.mem_union_right P (Finset.mem_coe.1 hu)
    have hv' := Finset.mem_union_right P (Finset.mem_coe.1 hv)
    have a1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2.1
    have a2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2.1
    exact (fA1 u hu').2 (hL.eq (ATT (fA u hu')) T2 n (fm u hu') (e ▸ fm v hv') a1 a2)
  have un : (P.image f ∪ Q.image f).card ≤ 3 := by
    rw [← a3]
    refine Finset.card_le_card (Finset.union_subset (fun B hB => ?_) fun B hB => ?_) <;> obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hB
    · exact fA v (Finset.mem_union_left _ hv)
    · exact fA v (Finset.mem_union_right _ hv)
  have ui := Finset.card_union_add_card_inter (P.image f) (Q.image f)
  rw [Finset.card_image_of_injOn iP, Finset.card_image_of_injOn iQ] at ui
  -- a common attached base for a ray of `P` and one of `Q`
  have com : ∀ {B}, B ∈ P.image f ∩ Q.image f → B ∈ T ∧ B ≠ D1 ∧ ∃ u ∈ P, ∃ v ∈ Q, u ∈ B ∧ v ∈ B := fun {B} hB => by
    obtain ⟨h, h'⟩ := Finset.mem_inter.1 hB
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨v, hv, e⟩ := Finset.mem_image.1 h'
    have hu' := Finset.mem_union_left Q hu
    exact ⟨ATT (fA u hu'), (fA1 u hu').1, u, hu, v, hv, fm u hu', e ▸ fm v (Finset.mem_union_right P hv)⟩
  have cl : ∀ {B p q}, B ∈ T → p ∈ B → q ∈ B → p ≠ q → G.Adj p q := fun hB h h' n => (hT _ hB).isClique h h' n
  rcases Nat.lt_or_ge W.card 1 with w0 | w1
  · obtain ⟨B, hB, B', hB', BB⟩ := Finset.one_lt_card.1 (by omega : 1 < (P.image f ∩ Q.image f).card)
    obtain ⟨tB, bn, u, hu, v, hv, uB, vB⟩ := com hB
    obtain ⟨tB', bn', u', hu', v', hv', uB', vB'⟩ := com hB'
    obtain ⟨-, u1, u2⟩ := Finset.mem_filter.1 hu
    obtain ⟨-, v2, v1⟩ := Finset.mem_filter.1 hv
    obtain ⟨-, u1', u2'⟩ := Finset.mem_filter.1 hu'
    obtain ⟨-, v2', v1'⟩ := Finset.mem_filter.1 hv'
    have uv : u ≠ v := fun e => v1 (e ▸ u1)
    have uv' : u' ≠ v' := fun e => v1' (e ▸ u1')
    have c1 : u ≠ v' := fun e => v1' (e ▸ u1)
    have c2 : v ≠ u' := fun e => v1 (e ▸ u1')
    have inA : ∀ {B}, B ∈ P.image f ∩ Q.image f → B ∈ A := fun hB => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hB).1; exact fA p (Finset.mem_union_left _ hp)
    have uu : u ≠ u' := fun e => BB (Finset.card_le_one.1 (oneA u (Finset.mem_filter.1 hu).1) B (mem_through.2 ⟨inA hB, uB⟩) B'
      (mem_through.2 ⟨inA hB', by rw [e]; exact uB'⟩))
    have vv : v ≠ v' := fun e => BB (Finset.card_le_one.1 (oneA v (Finset.mem_filter.1 hv).1) B (mem_through.2 ⟨inA hB, vB⟩) B'
      (mem_through.2 ⟨inA hB', by rw [e]; exact vB'⟩))
    exact c2 (square hx (cl tB uB vB uv) (cl T2 v2 v2' vv) (cl tB' vB' uB' uv'.symm) (cl T1 u1' u1 uu.symm) c1)
  · obtain ⟨B, hB⟩ := Finset.card_pos.1 (by omega : 0 < (P.image f ∩ Q.image f).card)
    obtain ⟨w, hw⟩ := Finset.card_pos.1 w1
    obtain ⟨tB, bn, u, hu, v, hv, uB, vB⟩ := com hB
    obtain ⟨-, u1, u2⟩ := Finset.mem_filter.1 hu
    obtain ⟨-, v2, v1⟩ := Finset.mem_filter.1 hv
    obtain ⟨-, w1, w2⟩ := Finset.mem_filter.1 hw
    have uv : u ≠ v := fun e => v1 (e ▸ u1)
    have uw : u ≠ w := fun e => u2 (e ▸ w2)
    have vw : v ≠ w := fun e => v1 (e ▸ w1)
    obtain ⟨t, t1, t2, e⟩ := TakeOver.third (hT B tB) uB vB uv
    have : w = t := square hx (cl T1 u1 w1 uw) (cl T2 w2 v2 vw.symm) t2 t1.symm uv
    exact bn (hL.eq tB T1 uw uB (by rw [this, e]; simp) u1 w1)

end HighReflections
