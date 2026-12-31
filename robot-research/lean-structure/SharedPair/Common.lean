import SharedPair.Base
import ThreeExtraEnds.Main

/-!
# Safe boundary rays: more than half of them, or one kind of nine bases

`F` factor-critical with `h` inside.  The matchings of `F` without `h` split it into `S`, odd parts `P` and `C` (`Strict`).  Every boundary ray in a
part is safe.  Counting the rays that leave the parts (at least two each, `two_cut`; at most `3 |S| + 2` in all, `charge`) shows, for at most nine
bases, that more than half of the boundary rays are safe, or `Special`: `|S| = 2`, three single bases, `C` four bases with one boundary ray each.
-/

open Classical
open SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside

namespace SharedPair
variable {V : Type} {G : SimpleGraph V} {F : Finset (Finset V)} {S C : Finset (Finset V)} {P : Finset (Finset (Finset V))} {h : V}

/-- The rays by which `D` hangs together with the rest of `F`. -/
noncomputable def cut (F D : Finset (Finset V)) : Finset V := (bd D).filter (· ∉ bd F)
/-- The boundary rays of `D` that are boundary rays of `F`. -/
noncomputable def pri (F D : Finset (Finset V)) : Finset V := (bd D).filter (· ∈ bd F)

theorem cut_add (F D : Finset (Finset V)) : (pri F D).card + (cut F D).card = (bd D).card := Finset.card_filter_add_card_filter_not _

theorem mem_cut {D : Finset (Finset V)} (hD : D ⊆ F) {v : V} (hv : v ∈ cut F D) : ∃ A ∈ D, ∃ B ∈ F, v ∈ A ∧ v ∈ B ∧ A ≠ B ∧ B ∉ D := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
  obtain ⟨⟨A, hA, vA⟩, hu⟩ := mem_bd.1 h1
  refine ⟨A, hA, ?_⟩
  by_contra! hcon
  have key : ∀ B ∈ F, v ∈ B → B = A := fun B hB vB => by
    by_contra n
    exact n (hu B (hcon B hB vA vB (Ne.symm n)) A hA vB vA)
  exact h2 (mem_bd.2 ⟨⟨A, hD hA, vA⟩, fun X hX Y hY x y => by rw [key X hX x, key Y hY y]⟩)

theorem cut_of (Z : Setting G F) {D : Finset (Finset V)} (hD : D ⊆ F) {A B : Finset V} (hA : A ∈ D) (hB : B ∈ F) (hBD : B ∉ D) {v : V} (vA : v ∈ A) (vB : v ∈ B) :
    v ∈ cut F D := by
  have n : A ≠ B := fun e => hBD (e ▸ hA)
  refine Finset.mem_filter.2 ⟨mem_bd.2 ⟨⟨A, hA, vA⟩, ?_⟩, fun h => n ((mem_bd.1 h).2 A (hD hA) B hB vA vB)⟩
  have key : ∀ X ∈ D, v ∈ X → X = A := fun X hX vX => by
    rcases Z.plain.two X (hD hX) A (hD hA) B hB v vX vA vB with e | e | e
    · exact e
    · exact absurd (e ▸ hX) hBD
    · exact absurd e n
  intro X hX Y hY x y; rw [key X hX x, key Y hY y]

/-- **No bridge**: a proper part of `F` hangs on at least two rays. -/
theorem two_cut (Z : Setting G F) (hc : FactorCritical (baseGraph V) F) {D : Finset (Finset V)} (hD : D ⊆ F) (h1 : D.Nonempty) (h2 : D ≠ F) : 2 ≤ (cut F D).card := by
  by_contra hcon
  have le1 := Finset.card_le_one.1 (by omega : (cut F D).card ≤ 1)
  obtain ⟨X₀, hX0, nX0⟩ : ∃ X ∈ F, X ∉ D := by by_contra! h; exact h2 (hD.antisymm h)
  rcases Nat.even_or_odd D.card with ev | od
  · obtain ⟨B, hB, hBc⟩ : ∃ B ∈ D, ∀ v ∈ cut F D, v ∈ B := by
      rcases (cut F D).eq_empty_or_nonempty with e | ⟨v, hv⟩
      · obtain ⟨B, hB⟩ := h1; exact ⟨B, hB, by simp [e]⟩
      · obtain ⟨A, hA, -, -, vA, -⟩ := mem_cut hD hv
        exact ⟨A, hA, fun w hw => le1 v hv w hw ▸ vA⟩
    obtain ⟨m, hm⟩ := hc B (hD hB)
    have := even_of_matchable (H := baseGraph V) (U := D.erase B) ⟨m, fun X hX => by
      obtain ⟨n, hXD⟩ := Finset.mem_erase.1 hX
      obtain ⟨a, b, c⟩ := hm X (Finset.mem_erase.2 ⟨n, hD hXD⟩)
      obtain ⟨a1, a2⟩ := Finset.mem_erase.1 a
      refine ⟨Finset.mem_erase.2 ⟨a1, ?_⟩, b, c⟩
      by_contra hn
      obtain ⟨n', w, w1, w2⟩ := b
      have hw := cut_of Z hD hXD a2 hn w1 w2
      exact n ((mem_bd.1 (Finset.mem_filter.1 hw).1).2 X hXD B hB w1 (hBc w hw))⟩
    rw [Finset.card_erase_of_mem hB] at this
    have := Finset.card_pos.2 h1
    obtain ⟨a, ha⟩ := ev; obtain ⟨b, hb⟩ := ‹Even (D.card - 1)›; omega
  · obtain ⟨B, hB, nB, hBc⟩ : ∃ B ∈ F, B ∉ D ∧ ∀ v ∈ cut F D, v ∈ B := by
      rcases (cut F D).eq_empty_or_nonempty with e | ⟨v, hv⟩
      · exact ⟨X₀, hX0, nX0, by simp [e]⟩
      · obtain ⟨A, hA, B, hB, -, vB, -, nB⟩ := mem_cut hD hv
        exact ⟨B, hB, nB, fun w hw => le1 v hv w hw ▸ vB⟩
    obtain ⟨m, hm⟩ := hc B hB
    refine Nat.not_even_iff_odd.2 od (even_of_matchable (H := baseGraph V) ⟨m, fun X hX => ?_⟩)
    obtain ⟨a, b, c⟩ := hm X (Finset.mem_erase.2 ⟨fun e => nB (e ▸ hX), hD hX⟩)
    obtain ⟨a1, a2⟩ := Finset.mem_erase.1 a
    refine ⟨?_, b, c⟩
    by_contra hn
    obtain ⟨n', w, w1, w2⟩ := b
    have hw := cut_of Z hD hX a2 hn w1 w2
    rcases Z.plain.two X (hD hX) B hB _ a2 w w1 (hBc w hw) w2 with e | e | e
    · exact nB (e ▸ hX)
    · exact n' e
    · exact a1 e.symm

/-- The matchings of `F` with rays from `U`. -/
structure Cut (G : SimpleGraph V) (F : Finset (Finset V)) (U : V → Prop) (S : Finset (Finset V)) (P : Finset (Finset (Finset V))) (C : Finset (Finset V)) : Prop where
  set : Setting G F
  strict : Strict (Use U) F S P C

namespace Cut
variable {U : V → Prop} (Q : Cut G F U S P C)
include Q

theorem mem {D : Finset (Finset V)} (hD : D ∈ P) {A : Finset V} (hA : A ∈ D) : A ∈ F ∧ A ∉ S := Finset.mem_sdiff.1 ((Q.strict.parts.part D hD).1 hA)

theorem evC : Even C.card := even_of_matchable Q.strict.matched

theorem nCP : C ∉ P := fun hC => Nat.not_even_iff_odd.2 (Q.strict.parts.part C hC).2 Q.evC

/-- `P` and `C` together. -/
theorem memQ {Z : Finset (Finset V)} (hZ : Z ∈ insert C P) {A : Finset V} (hA : A ∈ Z) : A ∈ F ∧ A ∉ S := by
  rcases Finset.mem_insert.1 hZ with rfl | hZ
  · exact Finset.mem_sdiff.1 (Q.strict.subC hA)
  · exact Q.mem hZ hA

theorem disjQ {Z Z' : Finset (Finset V)} (hZ : Z ∈ insert C P) (hZ' : Z' ∈ insert C P) {A : Finset V} (hA : A ∈ Z) (hA' : A ∈ Z') : Z = Z' := by
  rcases Finset.mem_insert.1 hZ with e | a <;> rcases Finset.mem_insert.1 hZ' with e' | a'
  · rw [e, e']
  · exact (Q.strict.disjC _ a' A hA' (e ▸ hA)).elim
  · exact (Q.strict.disjC _ a A hA (e' ▸ hA')).elim
  · exact Q.strict.parts.disj _ a _ a' A hA hA'

theorem closedQ {Z : Finset (Finset V)} (hZ : Z ∈ insert C P) {A X : Finset V} (hA : A ∈ Z) (hX : X ∈ F) (hXS : X ∉ S) (hXZ : X ∉ Z) {v : V} (vA : v ∈ A) (vX : v ∈ X) :
    ¬U v := by
  intro n
  have nAX : A ≠ X := fun e => hXZ (e ▸ hA)
  obtain ⟨A1, A2⟩ := Q.memQ hZ hA
  rcases Finset.mem_insert.1 hZ with rfl | hZ
  · rcases Q.strict.cover X hX hXS with ⟨D, hD, h⟩ | h
    · exact Q.strict.disjC D hD A (Q.strict.parts.closed D hD X h A (Finset.mem_sdiff.2 ⟨A1, A2⟩) ⟨nAX.symm, v, n, vX, vA⟩) hA
    · exact hXZ h
  · exact hXZ (Q.strict.parts.closed _ hZ A hA X (Finset.mem_sdiff.2 ⟨hX, hXS⟩) ⟨nAX, v, n, vA, vX⟩)

/-- The boundary rays of `F` at `S`. -/
theorem charge {N : Finset V} (hN : ∀ v, ¬U v → v ∈ N) : ∑ D ∈ P, (cut F D).card + (cut F C).card + ((bd F).filter fun v => ∃ B ∈ S, v ∈ B).card ≤ 3 * S.card + 2 * N.card := by
  set W := F.biUnion id with hW
  have inU : ∀ B ∈ F, ∀ v ∈ B, v ∈ W := fun B hB v hv => mem_biU.2 ⟨B, hB, hv⟩
  have SF : ∀ B ∈ S, B ∈ F := fun B hB => Q.strict.parts.sub hB
  have re : ∀ X ⊆ W, X.card = ∑ v ∈ W, if v ∈ X then 1 else 0 := fun X hX => by
    rw [← Finset.card_filter]; congr 1; ext v; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hX h, h⟩, fun h => h.2⟩
  have sQ : ∀ Z ∈ insert C P, Z ⊆ F := fun Z hZ A hA => (Q.memQ hZ hA).1
  have cU : ∀ Z ∈ insert C P, cut F Z ⊆ W := fun Z hZ v hv => by
    obtain ⟨-, -, B, hB, -, h2, -⟩ := mem_cut (sQ Z hZ) hv; exact inU B hB v h2
  have e1 : ∑ D ∈ P, (cut F D).card + (cut F C).card = ∑ Z ∈ insert C P, (cut F Z).card := by rw [Finset.sum_insert Q.nCP, add_comm]
  have e2 : 3 * S.card = ∑ B ∈ S, B.card := by rw [Finset.sum_congr rfl fun B hB => Q.set.three B (SF B hB), Finset.sum_const, smul_eq_mul, mul_comm]
  have e3 : ∑ v ∈ W, (if v ∈ N then 2 else 0) ≤ 2 * N.card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left 2 (Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2)
  rw [e1, e2, Finset.sum_congr rfl fun Z hZ => re _ (cU Z hZ), Finset.sum_congr (rfl : S = S) fun B hB => re B (inU B (SF B hB)),
    re ((bd F).filter _) (fun v hv => by obtain ⟨A, hA, h⟩ := (mem_bd.1 (Finset.mem_filter.1 hv).1).1; exact inU A hA v h), Finset.sum_comm, Finset.sum_comm (s := S)]
  refine le_trans ?_ (Nat.add_le_add_left e3 _)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← Finset.card_filter, ← Finset.card_filter]
  set M := (insert C P).filter fun Z => v ∈ cut F Z with hM
  by_cases hb : v ∈ bd F
  · have : M.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun Z _ h => (Finset.mem_filter.1 h).2 hb
    rw [this]
    split_ifs with a <;> try omega
    all_goals
      obtain ⟨-, B, hB, vB⟩ := Finset.mem_filter.1 a
      have := Finset.card_pos.2 (⟨B, Finset.mem_filter.2 ⟨hB, vB⟩⟩ : (S.filter fun B => v ∈ B).Nonempty)
      omega
  rw [ite_eq_right fun a => hb (Finset.mem_filter.1 a).1]
  have get : ∀ Z ∈ M, Z ∈ insert C P ∧ ∃ A ∈ Z, A ∈ F ∧ A ∉ S ∧ v ∈ A := fun Z hZ => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hZ
    obtain ⟨A, hA, -, -, vA, -⟩ := mem_cut (sQ Z a) b
    exact ⟨a, A, hA, (Q.memQ a hA).1, (Q.memQ a hA).2, vA⟩
  have n2 : M.card ≤ 2 := by
    by_contra hcon
    obtain ⟨D₁, D₂, D₃, h1, h2, h3, n12, n13, n23⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
    obtain ⟨p1, A₁, a1, f1, -, v1⟩ := get _ h1
    obtain ⟨p2, A₂, a2, f2, -, v2⟩ := get _ h2
    obtain ⟨p3, A₃, a3, f3, -, v3⟩ := get _ h3
    rcases Q.set.plain.two A₁ f1 A₂ f2 A₃ f3 v v1 v2 v3 with e | e | e
    · exact n12 (Q.disjQ p1 p2 a1 (e ▸ a2))
    · exact n13 (Q.disjQ p1 p3 a1 (e ▸ a3))
    · exact n23 (Q.disjQ p2 p3 a2 (e ▸ a3))
  by_cases eh : v ∈ N
  · rw [ite_eq_left eh]; omega
  rcases M.eq_empty_or_nonempty with e | ⟨Z, hZ⟩
  · rw [e]; simp
  obtain ⟨hZQ, hZv⟩ := Finset.mem_filter.1 hZ
  obtain ⟨A, hA, B, hB, vA, vB, nAB, nB⟩ := mem_cut (sQ Z hZQ) hZv
  have hBS : B ∈ S := by
    by_contra n; exact eh (hN v (Q.closedQ hZQ hA hB n nB vA vB))
  have n1 : M.card ≤ 1 := Finset.card_le_one.2 fun X hX Y hY => by
    have key : ∀ X ∈ M, X = Z := fun X hX => by
      obtain ⟨p1, A₁, a1, f1, s1, v1⟩ := get _ hX
      rcases Q.set.plain.two A₁ f1 A (Q.memQ hZQ hA).1 B hB v v1 vA vB with e | e | e
      · exact Q.disjQ p1 hZQ a1 (e ▸ hA)
      · exact absurd (e ▸ hBS) s1
      · exact absurd e nAB
    rw [key X hX, key Y hY]
  have := Finset.card_pos.2 (⟨B, Finset.mem_filter.2 ⟨hBS, vB⟩⟩ : (S.filter fun B => v ∈ B).Nonempty)
  omega

theorem count : S.card + ∑ D ∈ P, D.card + C.card = F.card := by
  have hs := Q.strict
  have e1 : (P.biUnion id).card = ∑ D ∈ P, D.card := Finset.card_biUnion fun D hD D' hD' n =>
    Finset.disjoint_left.2 fun A a b => n (hs.parts.disj D hD D' hD' A a b)
  have d1 : Disjoint S (P.biUnion id) := Finset.disjoint_left.2 fun A a b => by
    obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 b; exact (Q.mem hD h).2 a
  have d2 : Disjoint (S ∪ P.biUnion id) C := Finset.disjoint_left.2 fun A a b => by
    rcases Finset.mem_union.1 a with a | a
    · exact (Finset.mem_sdiff.1 (hs.subC b)).2 a
    · obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 a; exact hs.disjC D hD A h b
  have eq : F = S ∪ P.biUnion id ∪ C := by
    ext A; simp only [Finset.mem_union]
    constructor
    · intro hA
      by_cases hS : A ∈ S
      · exact Or.inl (Or.inl hS)
      · rcases hs.cover A hA hS with ⟨D, hD, h⟩ | h
        · exact Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨D, hD, h⟩))
        · exact Or.inr h
    · rintro ((a | a) | a)
      · exact hs.parts.sub a
      · obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 a; exact (Q.mem hD h).1
      · exact (Finset.mem_sdiff.1 (hs.subC a)).1
  conv_rhs => rw [eq, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, e1]

/-- **The exposed bases**: without a base of a part the rest has a matching that avoids `h`. -/
theorem exposed (hn : P.card = S.card + 1) {D : Finset (Finset V)} (hD : D ∈ P) {A : Finset V} (hA : A ∈ D) : Matchable (Use U) (F.erase A) := by
  have hs := Q.strict
  have dc : Decomposition (Use U) (S ∪ (P.erase D).biUnion id) S (P.erase D) :=
    { sub := Finset.subset_union_left
      part := fun X hX => ⟨fun a ha => Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨X, hX, ha⟩), (Q.mem (Finset.mem_of_mem_erase hX) ha).2⟩,
        (hs.parts.part X (Finset.mem_of_mem_erase hX)).2⟩
      disj := fun X hX Y hY => hs.parts.disj X (Finset.mem_of_mem_erase hX) Y (Finset.mem_of_mem_erase hY)
      closed := fun X hX a ha b hb e => by
        obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hb
        obtain ⟨Y, hY, b3⟩ := Finset.mem_biUnion.1 ((Finset.mem_union.1 b1).resolve_left b2)
        exact hs.parts.closed X (Finset.mem_of_mem_erase hX) a ha b (Finset.mem_sdiff.2 ⟨(Q.mem (Finset.mem_of_mem_erase hY) b3).1, b2⟩) e
      cover := fun a ha n => by
        obtain ⟨Y, hY, b3⟩ := Finset.mem_biUnion.1 ((Finset.mem_union.1 ha).resolve_left n); exact ⟨Y, hY, b3⟩
      critical := fun X hX => hs.critical X (Finset.mem_of_mem_erase hX)
      hall := fun X hX => by
        rcases X.eq_empty_or_nonempty with rfl | hne
        · simp
        have h1 := hs.strict X hX hne
        have h2 : (nbh (Use U) P X).erase D ⊆ (P.erase D).filter fun D => ∃ s ∈ X, ∃ a ∈ D, (Use U).Adj s a := fun Y hY => by
          obtain ⟨a, b⟩ := Finset.mem_erase.1 hY
          obtain ⟨b, c⟩ := mem_nbh.1 b
          exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨a, b⟩, c⟩
        have h3 := Finset.card_le_card h2
        have h4 := Finset.pred_card_le_card_erase (s := nbh (Use U) P X) (a := D)
        omega }
  have m1 := dc.matchable (by rw [Finset.card_erase_of_mem hD]; omega)
  have m2 := munion m1 (hs.critical D hD A hA) (Finset.disjoint_left.2 fun X a b => by
    have bD := Finset.mem_of_mem_erase b
    rcases Finset.mem_union.1 a with a | a
    · exact (Q.mem hD bD).2 a
    · obtain ⟨Y, hY, c⟩ := Finset.mem_biUnion.1 a
      exact (Finset.mem_erase.1 hY).1 (hs.parts.disj Y (Finset.mem_of_mem_erase hY) D hD X c bD))
  have m3 := munion m2 hs.matched (Finset.disjoint_left.2 fun X a b => by
    rcases Finset.mem_union.1 a with a | a
    · rcases Finset.mem_union.1 a with a | a
      · exact (Finset.mem_sdiff.1 (hs.subC b)).2 a
      · obtain ⟨Y, hY, c⟩ := Finset.mem_biUnion.1 a; exact hs.disjC Y (Finset.mem_of_mem_erase hY) X c b
    · exact hs.disjC D hD X (Finset.mem_of_mem_erase a) b)
  convert m3 using 1
  ext X; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_biUnion, id]
  constructor
  · rintro ⟨n, hX⟩
    by_cases hS : X ∈ S
    · exact Or.inl (Or.inl (Or.inl hS))
    · rcases hs.cover X hX hS with ⟨Y, hY, hXY⟩ | hC
      · by_cases e : Y = D
        · exact Or.inl (Or.inr ⟨n, e ▸ hXY⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨Y, ⟨e, hY⟩, hXY⟩))
      · exact Or.inr hC
  · rintro (((hS | ⟨Y, ⟨e, hY⟩, hXY⟩) | ⟨n, hX⟩) | hC)
    · exact ⟨fun e => (Q.mem hD hA).2 (e ▸ hS), hs.parts.sub hS⟩
    · exact ⟨fun e' => e (hs.parts.disj Y hY D hD X hXY (e' ▸ hA)), (Q.mem hY hXY).1⟩
    · exact ⟨n, (Q.mem hD hX).1⟩
    · exact ⟨fun e => hs.disjC D hD A hA (e ▸ hC), (Finset.mem_sdiff.1 (hs.subC hC)).1⟩

end Cut

/-- The matchings of `F` that avoid `h`. -/
structure One (G : SimpleGraph V) (F : Finset (Finset V)) (h : V) (S : Finset (Finset V)) (P : Finset (Finset (Finset V))) (C : Finset (Finset V)) : Prop where
  set : Setting G F
  crit : FactorCritical (baseGraph V) F
  nine : F.card ≤ 9
  odd : Odd F.card
  ne1 : F.card ≠ 1
  bd3 : 3 ≤ (bd F).card
  strict : Strict (Use (· ≠ h)) F S P C

namespace One
variable (Q : One G F h S P C)
include Q

theorem toCut : Cut G F (· ≠ h) S P C := ⟨Q.set, Q.strict⟩
theorem mem {D : Finset (Finset V)} (hD : D ∈ P) {A : Finset V} (hA : A ∈ D) : A ∈ F ∧ A ∉ S := Q.toCut.mem hD hA
theorem closedQ {Z : Finset (Finset V)} (hZ : Z ∈ insert C P) {A X : Finset V} (hA : A ∈ Z) (hX : X ∈ F) (hXS : X ∉ S) (hXZ : X ∉ Z) {v : V} (vA : v ∈ A) (vX : v ∈ X) :
    v = h := not_not.1 (Q.toCut.closedQ hZ hA hX hXS hXZ vA vX)
theorem charge : ∑ D ∈ P, (cut F D).card + (cut F C).card + ((bd F).filter fun v => ∃ B ∈ S, v ∈ B).card ≤ 3 * S.card + 2 :=
  Q.toCut.charge (N := {h}) fun v hv => Finset.mem_singleton.2 (not_not.1 hv)
theorem evC : Even C.card := Q.toCut.evC
theorem count : S.card + ∑ D ∈ P, D.card + C.card = F.card := Q.toCut.count
theorem exposed (hn : P.card = S.card + 1) {D : Finset (Finset V)} (hD : D ∈ P) {A : Finset V} (hA : A ∈ D) : Matchable (Use (· ≠ h)) (F.erase A) :=
  Q.toCut.exposed hn hD hA

/-- The exceptional kind of nine bases. -/
structure Special (F : Finset (Finset V)) (S : Finset (Finset V)) (P : Finset (Finset (Finset V))) (C : Finset (Finset V)) : Prop where
  s2 : S.card = 2
  p3 : P.card = 3
  c4 : C.card = 4
  one : ∀ D ∈ P, D.card = 1
  priC : (pri F C).card = 4
  cutC : (cut F C).card = 2
  noS : ∀ B ∈ S, ∀ v ∈ B, v ∉ bd F
  cutD : ∀ D ∈ P, (cut F D).card = 2

/-- The safe boundary rays. -/
noncomputable def safe (h : V) (F : Finset (Finset V)) : Finset V := (bd F).filter fun v => Two.Safe h F v

/-- **More than half of the boundary rays are safe, or `F` is of the exceptional kind.** -/
theorem half : P.card = S.card + 1 ∧ ((bd F).card < 2 * (safe h F).card ∨ Special F S P C) := by
  have hs := Q.strict
  have ch := Q.charge
  have co := Q.count
  obtain ⟨ce, hce⟩ := Q.evC
  obtain ⟨fo, hfo⟩ := Q.odd
  have n9 := Q.nine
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
  have parC : ((pri F C).card + (cut F C).card) % 2 = 0 := by
    have a := cut_add F C
    have b := Q.set.card_rays sC
    omega
  have le1 : ∀ A ∈ F, (A.filter (IsBoundary F)).card ≤ 1 := fun A hA => bd_le_one Q.set subset_rfl Q.crit Q.ne1 hA
  have kC : (pri F C).card ≤ C.card := by
    have h1 : pri F C ⊆ C.biUnion fun A => A.filter (IsBoundary F) := fun v hv => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hv
      obtain ⟨A, hA, vA⟩ := (mem_bd.1 a).1
      exact Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_filter.2 ⟨vA, mem_bd.1 b⟩⟩
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le).trans ?_)
    refine (Finset.sum_le_card_nsmul C _ 1 fun A hA => le1 A (sC hA)).trans (by simp)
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
  -- the number of boundary rays
  set σ := (bd F).filter fun v => ∃ B ∈ S, v ∈ B with hσ
  have tot : (bd F).card ≤ σ.card + (pri F C).card + ∑ D ∈ P, (pri F D).card := by
    have h1 : bd F ⊆ σ ∪ pri F C ∪ P.biUnion fun D => pri F D := fun v hv => by
      obtain ⟨⟨A, hA, vA⟩, hu⟩ := mem_bd.1 hv
      have inZ : ∀ Z ⊆ F, A ∈ Z → v ∈ pri F Z := fun Z hZ hAZ => Finset.mem_filter.2 ⟨mem_bd.2 ⟨⟨A, hAZ, vA⟩, fun X hX Y hY => hu X (hZ hX) Y (hZ hY)⟩, hv⟩
      by_cases hS : A ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, A, hS, vA⟩))
      · rcases hs.cover A hA hS with ⟨D, hD, h⟩ | h
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, hD, inZ D (sub D hD) h⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (inZ C sC h))
    exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le))
  have many : P.card = S.card + 1 → ∑ D ∈ P, (pri F D).card ≤ (safe h F).card := fun hn => by
    rw [← Finset.card_biUnion fun D hD D' hD' n => Finset.disjoint_left.2 fun v a b => by
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 a
      obtain ⟨b1, -⟩ := Finset.mem_filter.1 b
      obtain ⟨A, hA, vA⟩ := (mem_bd.1 a1).1
      obtain ⟨B, hB, vB⟩ := (mem_bd.1 b1).1
      exact n (hs.parts.disj D hD D' hD' A hA ((mem_bd.1 a2).2 A (sub D hD hA) B (sub D' hD' hB) vA vB ▸ hB))]
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨D, hD, hv⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hv
    obtain ⟨A, hA, vA⟩ := (mem_bd.1 a1).1
    exact Finset.mem_filter.2 ⟨a2, mem_bd.1 a2, A, sub D hD hA, vA, Q.exposed hn hD hA⟩
  have c0 : C = ∅ → (cut F C).card = 0 ∧ (pri F C).card = 0 := fun e => by
    subst e; have : (bd (∅ : Finset (Finset V))) = ∅ := by ext v; simp [mem_bd, IsBoundary]
    simp [cut, pri, this]
  by_cases hF : F ∈ P
  · -- everything is one part
    have : P = {F} := Finset.eq_singleton_iff_unique_mem.2 ⟨hF, fun D hD => by
      obtain ⟨A, hA⟩ := Finset.card_pos.1 (hs.parts.part D hD).2.pos
      exact hs.parts.disj D hD F hF A hA (sub D hD hA)⟩
    have e1 : ∑ D ∈ P, D.card = F.card := by rw [this, Finset.sum_singleton]
    have hS : S.card = 0 := by omega
    have hC : C = ∅ := Finset.card_eq_zero.1 (by omega)
    have hn : P.card = S.card + 1 := by rw [this, hS]; rfl
    have := c0 hC
    have : σ.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro v - ⟨B, hB, -⟩; rw [Finset.card_eq_zero.1 hS] at hB; simp at hB
    have := many hn
    have := Q.bd3
    exact ⟨hn, Or.inl (by omega)⟩
  have two : ∀ D ∈ P, 2 ≤ (cut F D).card := fun D hD => two_cut Q.set Q.crit (sub D hD) (Finset.card_pos.1 (hs.parts.part D hD).2.pos) fun e => hF (e ▸ hD)
  have twoC : C.Nonempty → 2 ≤ (cut F C).card := fun h => two_cut Q.set Q.crit sC h fun e => by rw [e] at hce; omega
  have s1 := Finset.card_nsmul_le_sum P (fun D => (cut F D).card) 2 two
  have s2 := Finset.card_nsmul_le_sum P (fun D => (pri F D).card + (cut F D).card) 3 fun D hD => by have := two D hD; have := parD D hD; omega
  rw [Finset.sum_add_distrib] at s2
  rw [smul_eq_mul] at s1 s2
  have hn : P.card = S.card + 1 := by omega
  refine ⟨hn, ?_⟩
  have hm := many hn
  by_contra! hcon
  obtain ⟨g1, g2⟩ := hcon
  rcases C.eq_empty_or_nonempty with e | hne
  · have := c0 e; omega
  have t2 := twoC hne
  have cp := Finset.card_pos.2 hne
  have hc4 : C.card = 4 := by omega
  have hS2 : S.card = 2 := by omega
  have allD : ∀ D ∈ P, D.card = 1 ∧ (cut F D).card = 2 := fun D hD => by
    have a := Finset.add_sum_erase P (fun D => D.card) hD
    have b := Finset.card_nsmul_le_sum (P.erase D) (fun D => D.card) 1 fun X hX => (hs.parts.part X (Finset.mem_of_mem_erase hX)).2.pos
    have a' := Finset.add_sum_erase P (fun D => (cut F D).card) hD
    have b' := Finset.card_nsmul_le_sum (P.erase D) (fun D => (cut F D).card) 2 fun X hX => two X (Finset.mem_of_mem_erase hX)
    rw [smul_eq_mul, Finset.card_erase_of_mem hD] at b b'
    have := (hs.parts.part D hD).2.pos
    have := two D hD
    constructor <;> omega
  have hσ0 : σ.card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hσ0
  exact g2 ⟨hS2, by omega, hc4, fun D hD => (allD D hD).1, by omega, by omega, fun B hB v hv hb => hσ0 hb ⟨B, hB, hv⟩, fun D hD => (allD D hD).2⟩

end One

end SharedPair
