import SharedPair.Joined
import SharedPair.RowS

/-!
# `h` inside a part is impossible

The text uses math-model 041g, section 3, here.  `pick`: a safe ray of the part `F` that contains `h` and boundary rays of the others are
enough, wherever `g` lies.  `way`: so are at most seven bases in the other parts.  The hard case, two parts of five bases and three single
bases, is the row `RowS` (2, 2, 3, 3, 3 with the right angle `hg`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside
open NoFourfold (NoSquare)

namespace SharedPair
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g : V}

theorem off_le : off G h g ≤ G := fun _ _ e => e.1

namespace Least
variable {P : Finset (Finset (Finset V))} {C : Finset (Finset V)}
variable (E : Least G T h g) (hs : Strict (baseGraph V) T ∅ P C) {F : Finset (Finset V)} (hF : F ∈ P) (hh : Inside h F)
include E hs hF hh

omit E in
theorem not_C : ¬Inside h C := fun ⟨B, hB, _, _, _, hhB, _⟩ => by
  obtain ⟨A, hA, -, -, -, hhA, -⟩ := hh
  exact Two.disjC hs hF hA hB hhA hhB

omit E hF in
theorem bd_ne {v : V} (hv : IsBoundary F v) : v ≠ h := fun e => by
  obtain ⟨A₁, h1, A₂, h2, n, k1, k2⟩ := hh
  exact n (hv.2 A₁ h1 A₂ h2 (e ▸ k1) (e ▸ k2))

/-- **From a safe ray and boundary rays to a colouring.** -/
theorem pick {v : V} (hv : Two.Safe h F v) {c : Set V} (hc : Ind G c) (hvc : v ∈ c) (hm : ∀ D ∈ P, D ≠ F → ∃ v, IsBoundary D v ∧ v ∈ c) : False := by
  refine E.bad (E.close hs (ind_del hc h) (by simp) (fun D hD => ?_) (Joined.done_match hs.matched (not_C hs hF hh)))
  by_cases e : D = F
  · subst e
    obtain ⟨hb, A, hA, hvA, hM⟩ := hv
    exact Done.bd hb ⟨hvc, bd_ne hs hh hb⟩ hA hvA hM
  · obtain ⟨w, h1, h2⟩ := hm D hD e
    have hi : ¬Inside h D := fun h3 => e (E.setting.inside_unique hs hD hF h3 hh)
    refine Joined.done_bd hs hD h1 ⟨h2, fun e' => ?_⟩ hi
    obtain ⟨A, hA, hwA⟩ := h1.1
    exact E.inside_only (Two.subD hs hF) hh (Two.subD hs hD hA) (fun h => e (hs.parts.disj D hD F hF A hA h)) ((show w = h from e') ▸ hwA)

/-- **At least eight bases in the other parts.** -/
theorem way : 8 ≤ ∑ D ∈ P.erase F, D.card := by
  by_contra hcard
  obtain ⟨v, hv⟩ := E.setting.exists_safe hs hF hh
  obtain ⟨A, hA, hvA⟩ := hv.1.1
  obtain ⟨c, hc, hvc, hm⟩ := E.fixed ((P.erase F).biUnion id) (fun B hB => by
    obtain ⟨D, hD, hB⟩ := Finset.mem_biUnion.1 hB
    exact Two.subD hs (Finset.mem_of_mem_erase hD) hB) v (fun B hB hvB => by
      obtain ⟨D, hD, hB⟩ := Finset.mem_biUnion.1 hB
      obtain ⟨n, hD⟩ := Finset.mem_erase.1 hD
      exact n (E.setting.disj hs hD hF hB hA hvB hvA)) (Finset.card_biUnion_le.trans (by simp only [id]; omega))
  exact E.pick hs hF hh hv hc hvc fun D hD n => E.bd_of hs hD hc fun B hB => hm B (Finset.mem_biUnion.2 ⟨D, Finset.mem_erase.2 ⟨n, hD⟩, hB⟩)

omit hF hh in
/-- A clique of three as a list. -/
theorem list3 {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) :
    ∃ a b d : V, [a, b, d].Nodup ∧ (∀ v ∈ [a, b, d], IsBoundary D v) ∧ G.Adj a b ∧ G.Adj a d ∧ G.Adj b d := by
  obtain ⟨B, -, hBT, h3, h4⟩ := E.setting.single1 hs hD h1
  obtain ⟨a, b, d, n1, n2, n3, rfl⟩ := Finset.card_eq_three.1 h3
  have c := E.clique _ hBT
  exact ⟨a, b, d, by simp [n1, n2, n3], fun v hv => h4 v (by simpa using hv), c a (by simp) b (by simp) n1, c a (by simp) d (by simp) n2,
    c b (by simp) d (by simp) n3⟩

/-- **Two parts of five bases and three single bases**, `h` in one, `g` in the other. -/
theorem fives {J : Finset (Finset V)} (hJ : J ∈ P) (hg : Inside g J) (n : F ≠ J) (hF5 : F.card = 5 ∧ (bd F).card = 5) (hJ5 : J.card = 5 ∧ (bd J).card = 5)
    {K₁ K₂ K₃ : Finset (Finset V)} (m1 : K₁ ∈ P) (m2 : K₂ ∈ P) (m3 : K₃ ∈ P) (c1 : K₁.card = 1) (c2 : K₂.card = 1) (c3 : K₃.card = 1)
    (n12 : K₁ ≠ K₂) (n13 : K₁ ≠ K₃) (n23 : K₂ ≠ K₃) (hall : ∀ D ∈ P, D = F ∨ D = J ∨ D = K₁ ∨ D = K₂ ∨ D = K₃) : False := by
  have S := E.setting
  have S' : Setting (off G h g) T := S
  obtain ⟨a₁, a₂, a₃, na, ha, a12, a13, a23⟩ := E.list3 hs m1 c1
  obtain ⟨b₁, b₂, b₃, nb, hb, b12, b13, b23⟩ := E.list3 hs m2 c2
  obtain ⟨d₁, d₂, d₃, nd, hd, d12, d13, d23⟩ := E.list3 hs m3 c3
  obtain ⟨a, b, x, y, nF, iF, sa, sb, e1, e2, e3, e4, e5, e6⟩ := S.ends hs hF hF5 hh
  obtain ⟨a', b', x', y', nJ, iJ, sa', sb', f1, f2, f3, f4, f5, f6⟩ := S.ends hs hJ hJ5 hg
  have ap : ∀ {D D' : Finset (Finset V)}, D ∈ P → D' ∈ P → D ≠ D' → ∀ v, v ∈ D.biUnion id → v ∈ D'.biUnion id → False := fun hD hD' n v h1 h2 => by
    obtain ⟨A, hA, h1⟩ := mem_biU.1 h1
    obtain ⟨B, hB, h2⟩ := mem_biU.1 h2
    exact n (S.disj hs hD hD' hA hB h1 h2)
  have ib : ∀ {D : Finset (Finset V)} {v : V}, IsBoundary D v → v ∈ D.biUnion id := fun h => mem_biU.2 h.1
  have ne1 : ∀ {K D : Finset (Finset V)}, K.card = 1 → D.card = 5 → K ≠ D := fun h1 h2 e => by rw [e] at h1; omega
  have nd' : ([a₁, a₂, a₃] ++ ([b₁, b₂, b₃] ++ ([d₁, d₂, d₃] ++ ([a, b, h, x, y] ++ [a', b', g, x', y'])))).Nodup :=
    nodup5 na nb nd nF nJ (fun v p q => ap m1 m2 n12 v (ib (ha v p)) (ib (hb v q)))
      (fun v p q => ap m1 m3 n13 v (ib (ha v p)) (ib (hd v q))) (fun v p q => ap m1 hF (ne1 c1 hF5.1) v (ib (ha v p)) (iF v q))
      (fun v p q => ap m1 hJ (ne1 c1 hJ5.1) v (ib (ha v p)) (iJ v q)) (fun v p q => ap m2 m3 n23 v (ib (hb v p)) (ib (hd v q)))
      (fun v p q => ap m2 hF (ne1 c2 hF5.1) v (ib (hb v p)) (iF v q)) (fun v p q => ap m2 hJ (ne1 c2 hJ5.1) v (ib (hb v p)) (iJ v q))
      (fun v p q => ap m3 hF (ne1 c3 hF5.1) v (ib (hd v p)) (iF v q)) (fun v p q => ap m3 hJ (ne1 c3 hJ5.1) v (ib (hd v p)) (iJ v q))
      (fun v p q => ap hF hJ n v (iF v p) (iJ v q))
  obtain ⟨c, k1, -, k3⟩ := Rows.use E.square (fun g => Rows.RowS.choice) (fun i => ([a₁, a₂, a₃, b₁, b₂, b₃, d₁, d₂, d₃, a, b, h, x, y, a', b', g, x', y'] : List V).getD i h)
    (inj_of_nodup nd' h) (fun c hc => by
      simp only [Rows.RowS.shape, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [
        ⟨by decide, by decide, a12⟩, ⟨by decide, by decide, a13⟩, ⟨by decide, by decide, a23⟩, ⟨by decide, by decide, b12⟩,
        ⟨by decide, by decide, b13⟩, ⟨by decide, by decide, b23⟩, ⟨by decide, by decide, d12⟩, ⟨by decide, by decide, d13⟩,
        ⟨by decide, by decide, d23⟩, ⟨by decide, by decide, e1.1⟩, ⟨by decide, by decide, e2.1⟩, ⟨by decide, by decide, e3.1⟩,
        ⟨by decide, by decide, e4.1⟩, ⟨by decide, by decide, e5.1⟩, ⟨by decide, by decide, e6.1⟩, ⟨by decide, by decide, f1.1⟩,
        ⟨by decide, by decide, f2.1⟩, ⟨by decide, by decide, f3.1⟩, ⟨by decide, by decide, f4.1⟩, ⟨by decide, by decide, f5.1⟩,
        ⟨by decide, by decide, f6.1⟩, ⟨by decide, by decide, E.adj⟩]) (fun m hm => by simp [Rows.RowS.shape] at hm) (by decide)
  have j1 := k3 (0, 3) (by decide)
  have j2 := k3 (3, 6) (by decide)
  have j3 := k3 (6, 9) (by decide)
  have j4 := k3 (9, 11) (by decide)
  have j5 := k3 (14, 16) (by decide)
  have hu : ∃ u ∈ c, Two.Safe h F u := by
    obtain ⟨i, i1, i2, i3⟩ := j4
    simp only at i1 i2
    interval_cases i
    exacts [⟨a, i3, sa⟩, ⟨b, i3, sb⟩]
  have hv : ∃ u ∈ c, IsBoundary J u := by
    obtain ⟨i, i1, i2, i3⟩ := j5
    simp only at i1 i2
    interval_cases i
    exacts [⟨a', i3, sa'.1⟩, ⟨b', i3, sb'.1⟩]
  obtain ⟨u, u1, u2⟩ := hu
  refine E.pick hs hF hh u2 k1 u1 fun D hD nD => ?_
  rcases hall D hD with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl nD
  · obtain ⟨v, v1, v2⟩ := hv; exact ⟨v, v2, v1⟩
  · obtain ⟨i, i1, i2, i3⟩ := j1
    simp only at i1 i2
    interval_cases i
    exacts [⟨a₁, ha _ (by simp), i3⟩, ⟨a₂, ha _ (by simp), i3⟩, ⟨a₃, ha _ (by simp), i3⟩]
  · obtain ⟨i, i1, i2, i3⟩ := j2
    simp only at i1 i2
    interval_cases i
    exacts [⟨b₁, hb _ (by simp), i3⟩, ⟨b₂, hb _ (by simp), i3⟩, ⟨b₃, hb _ (by simp), i3⟩]
  · obtain ⟨i, i1, i2, i3⟩ := j3
    simp only at i1 i2
    interval_cases i
    exacts [⟨d₁, hd _ (by simp), i3⟩, ⟨d₂, hd _ (by simp), i3⟩, ⟨d₃, hd _ (by simp), i3⟩]

omit hF hh in
/-- `h` and `g` are not in the same part of five bases: the bases of `h` and of `g` do not meet, and are not both met by the fifth. -/
theorem not_same5 (h5 : F.card = 5 ∧ (bd F).card = 5) (hF : F ∈ P) (hh : Inside h F) (hg : Inside g F) : False := by
  have hT := Two.subD hs hF
  obtain ⟨A₁, h1, A₂, h2, n, k1, k2⟩ := hh
  obtain ⟨B₁, h3, B₂, h4, n', k3, k4⟩ := hg
  -- no common ray
  have far : ∀ A ∈ F, ∀ B ∈ F, h ∈ A → g ∈ B → A ≠ B ∧ ¬(baseGraph V).Adj A B := fun A hA B hB hhA hgB => by
    have ne : A ≠ B := fun e => E.away A (hT hA) hhA (e ▸ hgB)
    refine ⟨ne, fun ⟨_, v, v1, v2⟩ => ?_⟩
    have vh : v ≠ h := fun e => E.away B (hT hB) (e ▸ v2) hgB
    have vg : v ≠ g := fun e => E.away A (hT hA) hhA (e ▸ v1)
    -- the third ray of `A` is orthogonal to `h` and `v`, as `g` is
    obtain ⟨w, w1, w2, w3, -⟩ := third (E.three A (hT hA)) v1 hhA vh
    have c := E.clique A (hT hA)
    exact nosq E.square (a := w) (b := g) (fun e => E.away A (hT hA) hhA (e ▸ w1)) vh (c w w1 v v1 w2) (c w w1 h hhA w3)
      (E.clique B (hT hB) g hgB v v2 vg.symm) E.adj.symm
  have nb2 : ∀ A ∈ F, (nb F A).card = 2 := fun A hA => by
    obtain ⟨v, hv, hb⟩ := E.setting.one_each hs hF h5 A hA
    have a := E.setting.deg_add hT hA
    have b := bd_le_one E.setting hT (hs.critical F hF) (by omega) hA
    have := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, hb⟩⟩
    omega
  -- `A₁` has a second neighbour, and so has `A₂`: both are the fifth base
  have five : ∀ X ∈ F, X ≠ A₁ → X ≠ A₂ → X ≠ B₁ → X ≠ B₂ → ∀ Y ∈ F, Y = A₁ ∨ Y = A₂ ∨ Y = B₁ ∨ Y = B₂ ∨ Y = X := fun X hX x1 x2 x3 x4 Y hY => by
    by_contra! hcon
    have hsub : ({A₁, A₂, B₁, B₂, X, Y} : Finset (Finset V)) ⊆ F := by
      intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    have a1 := (far A₁ h1 B₁ h3 k1 k3).1; have a2 := (far A₁ h1 B₂ h4 k1 k4).1
    have a3 := (far A₂ h2 B₁ h3 k2 k3).1; have a4 := (far A₂ h2 B₂ h4 k2 k4).1
    rw [Finset.card_insert_of_notMem (by simp [n, a1, a2, x1.symm, hcon.1.symm]), Finset.card_insert_of_notMem (by simp [a3, a4, x2.symm, hcon.2.1.symm]),
      Finset.card_insert_of_notMem (by simp [n', x3.symm, hcon.2.2.1.symm]), Finset.card_insert_of_notMem (by simp [x4.symm, hcon.2.2.2.1.symm]),
      Finset.card_pair (Ne.symm hcon.2.2.2.2)] at this
    omega
  have a12 : (baseGraph V).Adj A₁ A₂ := ⟨n, h, k1, k2⟩
  obtain ⟨X, hX, x2⟩ := Finset.exists_mem_ne (by rw [nb2 A₁ h1]; norm_num : 1 < (nb F A₁).card) A₂
  obtain ⟨hX, x0⟩ := mem_nb.1 hX
  have x3 : X ≠ B₁ := fun e => (far A₁ h1 B₁ h3 k1 k3).2 (e ▸ x0)
  have x4 : X ≠ B₂ := fun e => (far A₁ h1 B₂ h4 k1 k4).2 (e ▸ x0)
  obtain ⟨Y, hY, y1⟩ := Finset.exists_mem_ne (by rw [nb2 A₂ h2]; norm_num : 1 < (nb F A₂).card) A₁
  obtain ⟨hY, y0⟩ := mem_nb.1 hY
  rcases five X hX x0.ne' x2 x3 x4 Y hY with e | e | e | e | e
  · exact y1 e
  · exact y0.ne' e
  · exact (far A₂ h2 B₁ h3 k2 k3).2 (e ▸ y0)
  · exact (far A₂ h2 B₂ h4 k2 k4).2 (e ▸ y0)
  · exact Setting.no_triangle E.setting (hT h1) (hT h2) (hT hX) a12 (e ▸ y0) x0.symm

omit hF hh in
theorem apart3 {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) {r : V} (hr : r ∉ D.biUnion id) :
    ∃ B, B ∈ T ∧ B.card = 3 ∧ (∀ v ∈ B, IsBoundary D v) ∧ (B.filter fun a => (off G h g).Adj r a).card ≤ 1 := by
  obtain ⟨B, hB, hBT, h3, h4⟩ := E.setting.single1 hs hD h1
  exact ⟨B, hBT, h3, h4, Finset.card_le_one.2 fun u hu v hv => E.setting.hit_eq hBT (fun h => hr (mem_biU.2 ⟨B, by rw [hB]; simp, h⟩))
    (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hv).2⟩

/-- `pick` for sets without an edge of `off G h g`: such a set of boundary rays does not contain `h`. -/
theorem pick' {v : V} (hv : Two.Safe h F v) {c : Set V} (hc : Ind (off G h g) c) (hvc : v ∈ c) (hm : ∀ D ∈ P, D ≠ F → ∃ v, IsBoundary D v ∧ v ∈ c) : False := by
  refine E.pick hs hF hh hv (c := c \ {h}) (ind_of_off (fun a ha b hb => hc a ha.1 b hb.1) (by simp)) ⟨hvc, bd_ne hs hh hv.1⟩ fun D hD n => ?_
  obtain ⟨w, h1, h2⟩ := hm D hD n
  refine ⟨w, h1, h2, fun e' => ?_⟩
  obtain ⟨A, hA, hwA⟩ := h1.1
  exact E.inside_only (Two.subD hs hF) hh (Two.subD hs hD hA) (fun h => n (hs.parts.disj D hD F hF A hA h)) ((show w = h from e') ▸ hwA)

/-- **`h` inside a part is impossible.** -/
theorem inside_part : False := by
  have S := E.setting
  obtain ⟨u, hu⟩ := S.exists_safe hs hF hh
  obtain ⟨O, N, mO, mN, h30, hsum, hT⟩ := S.sums hs E.card
  have hFN : F ∈ N := (mN F).2 ⟨hF, Two.inside_ne hh⟩
  have hN := fun D (hD : D ∈ N) => S.table' hs ((mN D).1 hD).1 ((mN D).1 hD).2
  have hNP := fun D (hD : D ∈ N) => ((mN D).1 hD).1
  have all := fun D (hD : D ∈ N) => E.all_but hs (hNP D hD)
  have way := E.way hs hF hh
  have r0 := Finset.add_sum_erase P (fun D => D.card) hF
  have r1 := Finset.add_sum_erase N (fun D => D.card) hFN
  have r2 := Finset.add_sum_erase N (fun D => (D.biUnion id).card) hFN
  have hcard := Finset.card_erase_add_one hFN
  have tF := hN F hFN
  have aF := all F hFN
  have rest : ∀ D ∈ P, D ∉ N → D ∈ O := fun D hD h1 => (mO D).2 ⟨hD, by by_contra h2; exact h1 ((mN D).2 ⟨hD, h2⟩)⟩
  have ap : ∀ {D D' : Finset (Finset V)}, D ∈ P → D' ∈ P → D ≠ D' → ∀ v, IsBoundary D v → v ∉ D'.biUnion id := fun hD hD' n v h1 => S.bd_out hs hD hD' n h1
  -- `C`: at least two bases and five rays, or nothing
  have hC : (2 ≤ C.card ∧ 5 ≤ (C.biUnion id).card ∧ (4 ≤ C.card → 9 ≤ (C.biUnion id).card)) ∨ C.card = 0 := by
    by_cases hg : Inside g C
    · obtain ⟨c2, c4, c6, c8⟩ := cost S (D := C) (Two.subC hs)
      obtain ⟨k, hk⟩ := even_of_matchable hs.matched
      obtain ⟨A, hA, -⟩ := hg
      have := Finset.card_pos.2 ⟨A, hA⟩
      left; omega
    · right; rw [E.C_empty hs (not_C hs hF hh) hg, Finset.card_empty]
  have hN3 : N.card ≤ 3 := by
    have := Finset.card_nsmul_le_sum N (fun D => (D.biUnion id).card) 10 fun D hD => by have := hN D hD; omega
    rw [smul_eq_mul] at this
    omega
  have hcases : (N.erase F).card = 0 ∨ (N.erase F).card = 1 ∨ (N.erase F).card = 2 := by omega
  rcases hcases with e | e | e
  · have e' := Finset.card_eq_zero.1 e
    rw [e', Finset.sum_empty] at r1 r2
    omega
  · obtain ⟨J, e'⟩ := Finset.card_eq_one.1 e
    rw [e', Finset.sum_singleton] at r1 r2
    have hJ : J ∈ N.erase F := by rw [e']; simp
    obtain ⟨nJ, hJ⟩ := Finset.mem_erase.1 hJ
    have tJ := hN J hJ
    have wJ := all J hJ
    have hJP := hNP J hJ
    have two : ∀ D ∈ P, D ∉ O → D = F ∨ D = J := fun D hD h1 => by
      by_cases n : D = F
      · exact Or.inl n
      · have : D ∈ N.erase F := Finset.mem_erase.2 ⟨n, by by_contra h2; exact h1 (rest D hD h2)⟩
        rw [e', Finset.mem_singleton] at this
        exact Or.inr this
    have h0 := S.hits hs hJP ((mN J).1 hJ).2 (ap hF hJP nJ.symm u hu.1)
    have h0' := Finset.card_filter_add_card_filter_not (s := bd J) (fun w => (off G h g).Adj u w)
    by_cases c3 : O.card = 0
    · obtain ⟨u', nu, hu'⟩ := S.exists_safe_ne hs hF hh (by omega) u
      obtain ⟨v, hv, w, hw, hvw⟩ := free_pair S.square (X := {u', u}) (Y := bd J) (by rw [Finset.card_pair nu]) (by omega)
      have hv' : Two.Safe h F v := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      refine E.pick' hs hF hh hv' (c := {v, w}) (ind_two hvw) (by simp) fun D hD n => ?_
      obtain rfl := (two D hD (by rw [Finset.card_eq_zero.1 c3]; simp)).resolve_left n
      exact ⟨w, mem_bd.1 hw, by simp⟩
    by_cases c4 : O.card = 1
    · obtain ⟨X, hX⟩ := Finset.card_eq_one.1 c4
      have hXO : X ∈ O := by rw [hX]; simp
      obtain ⟨hXP, hX1⟩ := (mO X).1 hXO
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < ((bd J).filter fun w => ¬(off G h g).Adj u w).card)
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hw
      have nXF : X ≠ F := fun e => (mN F).1 hFN |>.2 (e ▸ hX1)
      have nXJ : X ≠ J := fun e => (mN J).1 hJ |>.2 (e ▸ hX1)
      obtain ⟨B, -, hB3, hBb, b1⟩ := E.apart3 hs hXP hX1 (ap hF hXP nXF.symm u hu.1)
      obtain ⟨B', -, hB3', hBb', b2⟩ := E.apart3 hs hXP hX1 (ap hJP hXP nXJ.symm w (mem_bd.1 q1))
      have eB : B' = B := by
        obtain ⟨Y, hY⟩ := Finset.card_eq_one.1 hX1
        have : ∀ Z : Finset V, (∀ v ∈ Z, IsBoundary X v) → Z ⊆ Y := fun Z hZ v hv => by
          obtain ⟨A, hA, h⟩ := (hZ v hv).1; rw [hY, Finset.mem_singleton] at hA; exact hA ▸ h
        have hY3 : Y.card = 3 := E.three Y (Two.subD hs hXP (by rw [hY]; simp))
        rw [Finset.eq_of_subset_of_card_le (this B hBb) (by omega), Finset.eq_of_subset_of_card_le (this B' hBb') (by omega)]
      subst eB
      obtain ⟨a, ha, a1, a2⟩ : ∃ a ∈ B', ¬(off G h g).Adj u a ∧ ¬(off G h g).Adj w a := by
        by_contra! hcon
        have h1 : B' ⊆ (B'.filter fun a => (off G h g).Adj u a) ∪ (B'.filter fun a => (off G h g).Adj w a) := fun a ha => by
          by_cases g' : (off G h g).Adj u a
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, g'⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, hcon a ha g'⟩)
        have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        omega
      refine E.pick' hs hF hh hu (c := {u, w, a}) (ind_three q2 a1 a2) (by simp) fun D hD n => ?_
      by_cases g' : D ∈ O
      · rw [hX, Finset.mem_singleton] at g'
        subst g'; exact ⟨a, hBb a ha, by simp⟩
      · rcases two D hD g' with g' | rfl
        · exact absurd g' n
        · exact ⟨w, mem_bd.1 q1, by simp⟩
    · -- two parts of five bases, three single bases
      have hF5 : F.card = 5 ∧ (bd F).card = 5 := by omega
      have hJ5 : J.card = 5 ∧ (bd J).card = 5 := by omega
      have hO3 : O.card = 3 := by omega
      have hC0 : C = ∅ := Finset.card_eq_zero.1 (by omega)
      obtain ⟨K₁, K₂, K₃, n12, n13, n23, hO⟩ := Finset.card_eq_three.1 hO3
      have m := fun K (hK : K ∈ O) => (mO K).1 hK
      have m1 := m K₁ (by rw [hO]; simp); have m2 := m K₂ (by rw [hO]; simp); have m3 := m K₃ (by rw [hO]; simp)
      have all5 : ∀ D ∈ P, D = F ∨ D = J ∨ D = K₁ ∨ D = K₂ ∨ D = K₃ := fun D hD => by
        by_cases g' : D ∈ O
        · rw [hO] at g'; simp only [Finset.mem_insert, Finset.mem_singleton] at g'; exact Or.inr (Or.inr g')
        · exact (two D hD g').imp id Or.inl
      have single : ∀ {K : Finset (Finset V)}, K.card = 1 → ¬Inside g K := fun h1 hi => Two.inside_ne hi h1
      have hgJ : Inside g J := by
        rcases S.inside_or hs E.swap.shared with ⟨D, hD, hg⟩ | hg
        · rcases all5 D hD with rfl | rfl | rfl | rfl | rfl
          · exact (E.not_same5 hs hF5 hF hh hg).elim
          · exact hg
          · exact (single m1.2 hg).elim
          · exact (single m2.2 hg).elim
          · exact (single m3.2 hg).elim
        · obtain ⟨A, hA, -⟩ := hg; rw [hC0] at hA; simp at hA
      exact E.fives hs hF hh hJP hgJ nJ.symm hF5 hJ5 m1.1 m2.1 m3.1 m1.2 m2.2 m3.2 n12 n13 n23 all5
  · obtain ⟨J, K, nJK, e'⟩ := Finset.card_eq_two.1 e
    rw [e', Finset.sum_pair nJK] at r1 r2
    have hJ : J ∈ N.erase F := by rw [e']; simp
    have hK : K ∈ N.erase F := by rw [e']; simp
    obtain ⟨nJ, hJ⟩ := Finset.mem_erase.1 hJ
    obtain ⟨nK, hK⟩ := Finset.mem_erase.1 hK
    have tJ := hN J hJ
    have tK := hN K hK
    have hO : O = ∅ := Finset.card_eq_zero.1 (by omega)
    have l1 := S.hits hs (hNP J hJ) ((mN J).1 hJ).2 (ap hF (hNP J hJ) nJ.symm u hu.1)
    have l2 := Finset.card_filter_add_card_filter_not (s := bd J) (fun w => (off G h g).Adj u w)
    have m1 := S.hits hs (hNP K hK) ((mN K).1 hK).2 (ap hF (hNP K hK) nK.symm u hu.1)
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < ((bd J).filter fun w => ¬(off G h g).Adj u w).card)
    obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hw
    have h1 := S.hits hs (hNP K hK) ((mN K).1 hK).2 (ap (hNP J hJ) (hNP K hK) nJK w (mem_bd.1 q1))
    obtain ⟨r, hr, r3, r4⟩ : ∃ r ∈ bd K, ¬(off G h g).Adj u r ∧ ¬(off G h g).Adj w r := by
      by_contra! hcon
      have h2 : bd K ⊆ ((bd K).filter fun x => (off G h g).Adj u x) ∪ ((bd K).filter fun x => (off G h g).Adj w x) := fun x hx => by
        by_cases g' : (off G h g).Adj u x
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, g'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hcon x hx g'⟩)
      have := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
      omega
    refine E.pick' hs hF hh hu (c := {u, w, r}) (ind_three q2 r3 r4) (by simp) fun D hD n => ?_
    have : D ∈ N.erase F := Finset.mem_erase.2 ⟨n, by by_contra g'; have := rest D hD g'; rw [hO] at this; simp at this⟩
    rw [e'] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact ⟨w, mem_bd.1 q1, by simp⟩
    · exact ⟨r, mem_bd.1 hr, by simp⟩

end Least

end SharedPair
