import NoFourfoldRay.Statement

/-! # No fourfold ray at fourteen bases on twenty-nine rays (math-model 092h): main theorems

READ THIS.  `theorem092h`, `consequences`.  Hypotheses: `NineFromFourteen.Given` (092e with what it uses), 092g (`InteriorBases.Runs`), 057zk (`TwoRays`), 093, 030i and the three rows. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases Together)
open CommonMate (extraDeg Extra)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open NineOff (numB one_le TwoRays)
open InteriorBases (touch inner sides)
open NineFromFourteen (Given)

namespace NoFourfoldRay

variable {V : Type} [Fintype V] {x : V → E}

theorem uniq (h : IsKS x) {s t : Finset V} (hs : s ∈ bases (orthGraph x)) (ht : t ∈ bases (orthGraph x)) {a b : V} (ab : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) : s = t :=
  TwoThreefold.base_eq (TwoThreefold.noSquare h) hs ht ab as bs at' bt

/-- A base without `v` that contains a neighbour of `v` outside `F` is a side. -/
theorem side_of (h : IsKS x) {F t : Finset V} (hF : F ∈ bases (orthGraph x)) (ht : t ∈ bases (orthGraph x)) {v m : V} (vF : v ∈ F) (mF : m ∉ F) (a : (orthGraph x).Adj v m) (vt : v ∉ t) (mt : m ∈ t) : t ∈ sides x F v := by
  refine mem_filter.2 ⟨ht, disjoint_left.2 fun w wt wF => ?_, m, mt, a⟩
  have vw : v ≠ w := fun e => vt (e ▸ wt)
  have wm : w ≠ m := fun e => mF (e ▸ wF)
  have T := TwoThreefold.triangle ((mem_bases.1 hF).1 v vF w wF vw) a ((mem_bases.1 ht).1 w wt m mt wm)
  exact mF (uniq h T hF vw (by simp) (by simp) vF wF ▸ (by simp : m ∈ ({v, w, m} : Finset V)))

/-- **Rule 2.** -/
theorem two_extras (Z : ForcedOne.OneNeeds 25) (hc : RayCritical x) (h29 : Fintype.card V = 29) {v : V} (v2 : 2 ≤ mul (orthGraph x) v) (z : sharedMates (orthGraph x) v = 0) : 2 ≤ extraDeg (orthGraph x) v := by
  have h := hc.ks
  by_contra k
  set D : Finset V := insert v ({w | (orthGraph x).Adj v w ∧ Together (orthGraph x) v w} : Finset V) with hD
  have priv : ∀ w, (orthGraph x).Adj v w → Together (orthGraph x) v w → mul (orthGraph x) w ≤ 1 := fun w a b => by
    by_contra q
    exact filter_eq_empty_iff.1 (card_eq_zero.1 z) (mem_univ w) ⟨a, b, by omega⟩
  have D5 : 5 ≤ #D := by
    rw [NineOff.mul_eq] at v2
    obtain ⟨A, hA, B, hB, AB⟩ := one_lt_card.1 v2
    obtain ⟨A1, A2⟩ := mem_filter.1 hA; obtain ⟨B1, B2⟩ := mem_filter.1 hB
    have sub : A ∪ B ⊆ D := fun w hw => by
      by_cases e : w = v
      · exact e ▸ mem_insert_self _ _
      · refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rcases mem_union.1 hw with q | q
        exacts [⟨(mem_bases.1 A1).1 v A2 w q (Ne.symm e), A, A1, A2, q⟩, ⟨(mem_bases.1 B1).1 v B2 w q (Ne.symm e), B, B1, B2, q⟩]
    have i : #(A ∩ B) ≤ 1 := by
      by_contra q
      obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (not_le.1 q)
      rw [mem_inter] at ha hb
      exact AB (uniq h A1 B1 ab ha.1 hb.1 ha.2 hb.2)
    have := card_union_add_card_inter A B
    rw [(mem_bases.1 A1).2, (mem_bases.1 B1).2] at this
    have := card_le_card sub; omega
  have sole : ∃ y, y ∉ D ∧ ∀ w, w ∉ D → (orthGraph x).Adj v w → w = y := by
    have ex : ∀ w, w ∉ D → (orthGraph x).Adj v w → Extra (orthGraph x) v w := fun w hw a => ⟨a, fun t => hw (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, a, t⟩))⟩
    by_cases e : ∃ y, y ∉ D ∧ (orthGraph x).Adj v y
    · obtain ⟨y, hy, a⟩ := e
      refine ⟨y, hy, fun w hw b => ?_⟩
      by_contra n
      have : 1 < extraDeg (orthGraph x) v := one_lt_card.2 ⟨w, by simpa using ex w hw b, y, by simpa using ex y hy a, n⟩
      omega
    · push Not at e
      have big : ∃ y, y ∉ D := by
        by_contra q; push Not at q
        have a : #D = 29 := by rw [← h29, ← card_univ]; congr 1; ext w; simp [q w]
        -- then all rays are `v` and its mates, and all bases contain `v`
        refine absurd (h.uncolourable {v} fun a ha b hb n => absurd (ha.trans hb.symm) n) ?_
        rintro ⟨p, q', r, pq, pr, qr, o1, o2, o3, hp, hq, hr⟩
        have t : ({p, q', r} : Finset V) ∈ bases (orthGraph x) := TwoThreefold.triangle ⟨pq, o1⟩ ⟨pr, o2⟩ ⟨qr, o3⟩
        obtain ⟨ap, tp⟩ := (mem_filter.1 ((mem_insert.1 (q p)).resolve_left hp)).2
        have m1 := priv p ap tp
        obtain ⟨s, sb, vs, ps⟩ := tp
        rw [NineOff.mul_eq] at m1
        have : v ∈ ({p, q', r} : Finset V) := card_le_one.1 m1 s (mem_filter.2 ⟨sb, ps⟩) _ (mem_filter.2 ⟨t, by simp⟩) ▸ vs
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl
        exacts [hp rfl, hq rfl, hr rfl]
      obtain ⟨y, hy⟩ := big
      exact ⟨y, hy, fun w hw b => absurd b (e w hw)⟩
  obtain ⟨y, hy, sole⟩ := sole
  obtain ⟨c, hc', yc⟩ := SmallCuts.one_zero (A := {w | w ∉ D}) h.isRays Z (by
    have e : {w | w ∉ D} = ((Dᶜ : Finset V) : Set V) := by ext w; simp
    rw [e, Set.ncard_coe_finset, card_compl, h29]; omega) (a := y) hy
  have far : ∀ w ∈ c, ¬(orthGraph x).Adj v w := fun w hw a => yc (sole w (hc'.subset hw) a ▸ hw)
  obtain ⟨p, q, r, pq, pr, qr, o1, o2, o3, hp, hq, hr⟩ := h.uncolourable (insert v c) fun a ha b hb n o => by
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact n rfl
    · exact far b hb ⟨n, o⟩
    · exact far a ha ⟨n.symm, by rw [real_inner_comm]; exact o⟩
    · exact hc'.not_orth a ha b hb n o
  have t : ({p, q, r} : Finset V) ∈ bases (orthGraph x) := TwoThreefold.triangle ⟨pq, o1⟩ ⟨pr, o2⟩ ⟨qr, o3⟩
  have key : ∀ w ∈ ({p, q, r} : Finset V), w ∉ insert v c := fun w hw => by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have vt : v ∉ ({p, q, r} : Finset V) := fun k => key v k (Set.mem_insert _ _)
  have out : ∀ w ∈ ({p, q, r} : Finset V), w ∉ D := fun w hw k => by
    have wv : w ≠ v := fun e => vt (e ▸ hw)
    obtain ⟨a, s, sb, vs, ws⟩ := (mem_filter.1 ((mem_insert.1 k).resolve_left wv)).2
    have m1 := priv w a ⟨s, sb, vs, ws⟩
    rw [NineOff.mul_eq] at m1
    exact vt (card_le_one.1 m1 s (mem_filter.2 ⟨sb, ws⟩) _ (mem_filter.2 ⟨t, hw⟩) ▸ vs)
  obtain ⟨i, hi⟩ := hc'.meets ![p, q, r] (fun i j ij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact o1 | exact o2 | exact o3 | exact (real_inner_comm _ _).trans o1 | exact (real_inner_comm _ _).trans o2 | exact (real_inner_comm _ _).trans o3)
    fun i => out _ (by fin_cases i <;> simp)
  exact key _ (by fin_cases i <;> simp) (Set.mem_insert_of_mem _ hi)

/-- **046f, the part used**: an ordinary ray without an extra neighbour has shared mates in both of its bases or in neither; here: if `X` is a shared mate of `Y` in `{X, Y, Z}`, with `Z` private, then `Y` has an extra
neighbour or a shared mate outside that base. -/
theorem second_mate (hc : RayCritical x) {X Y Z : V} (hF : {X, Y, Z} ∈ bases (orthGraph x)) (XY : X ≠ Y) (XZ : X ≠ Z) (YZ : Y ≠ Z) (Z1 : mul (orthGraph x) Z = 1) :
    ∃ m, m ∉ ({X, Y, Z} : Finset V) ∧ (orthGraph x).Adj Y m ∧ (¬Together (orthGraph x) Y m ∨ 2 ≤ mul (orthGraph x) m) := by
  have h := hc.ks
  by_contra no
  push Not at no
  obtain ⟨c, -, ind, cov⟩ := hc.needed Z
  have d := (mem_bases.1 hF).1
  have onlyZ : ∀ s ∈ bases (orthGraph x), Z ∈ s → s = {X, Y, Z} := fun s hs zs => by
    rw [NineOff.mul_eq] at Z1
    exact card_le_one.1 Z1.le s (mem_filter.2 ⟨hs, zs⟩) _ (mem_filter.2 ⟨hF, by simp⟩)
  have fin : ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬(orthGraph x).Adj v w) → (∀ s ∈ bases (orthGraph x), ∃ v ∈ s, v ∈ c) → False := fun c h1 h2 => by
    obtain ⟨u, v, w, uv, uw, vw, a, b, d, hu, hv, hw⟩ := h.uncolourable c fun v hv w hw hne h0 => h1 v hv w hw ⟨hne, h0⟩
    obtain ⟨y, hy, hyc⟩ := h2 {u, v, w} (TwoThreefold.triangle ⟨uv, a⟩ ⟨uw, b⟩ ⟨vw, d⟩)
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> contradiction
  by_cases hit : ∃ w ∈ ({X, Y, Z} : Finset V), w ∈ c
  · exact fin c ind fun s hs => by
      by_cases zs : Z ∈ s
      · rw [onlyZ s hs zs]; exact hit
      · exact cov s hs zs
  push Not at hit
  refine fin (insert Y {w | w ∈ c ∧ ¬(orthGraph x).Adj Y w}) ?_ fun s hs => ?_
  · rintro a (rfl | ha) b (rfl | hb) k
    exacts [k.ne rfl, hb.2 k, ha.2 k.symm, ind a ha.1 b hb.1 k]
  · by_cases ys : Y ∈ s
    · exact ⟨Y, ys, Or.inl rfl⟩
    have zs : Z ∉ s := fun q => ys (onlyZ s hs q ▸ by simp)
    obtain ⟨w, ws, wc⟩ := cov s hs zs
    refine ⟨w, ws, Or.inr ⟨wc, fun a => ?_⟩⟩
    obtain ⟨⟨r, rb, yr, wr⟩, w1⟩ := no w (fun q => hit w q wc) a
    rw [NineOff.mul_eq] at w1
    exact ys (card_le_one.1 (Nat.lt_succ_iff.1 w1) r (mem_filter.2 ⟨rb, wr⟩) s (mem_filter.2 ⟨hs, ws⟩) ▸ yr)

theorem other_base {v m : V} (m2 : 2 ≤ mul (orthGraph x) m) (h : IsKS x) (n : v ≠ m) : ∃ t ∈ bases (orthGraph x), m ∈ t ∧ v ∉ t := by
  rw [NineOff.mul_eq] at m2
  obtain ⟨A, hA, B, hB, AB⟩ := one_lt_card.1 m2
  obtain ⟨A1, A2⟩ := mem_filter.1 hA; obtain ⟨B1, B2⟩ := mem_filter.1 hB
  by_cases q : v ∈ A
  · exact ⟨B, B1, B2, fun k => AB (uniq h A1 B1 n q A2 k B2)⟩
  · exact ⟨A, A1, A2, q⟩

/-- **Section 1, the side counts.** -/
theorem side_counts (hc : RayCritical x) {X Y Z : V} (hF : {X, Y, Z} ∈ bases (orthGraph x)) (XY : X ≠ Y) (XZ : X ≠ Z) (YZ : Y ≠ Z) (Z1 : mul (orthGraph x) Z = 1) (z3 : 3 ≤ sharedMates (orthGraph x) X)
    (one : ∀ t ∈ bases (orthGraph x), X ∈ t → ∀ a ∈ t, ∀ b ∈ t, a ≠ X → b ≠ X → 2 ≤ mul (orthGraph x) a → 2 ≤ mul (orthGraph x) b → a = b) :
    2 ≤ (sides x {X, Y, Z} X).card ∧ 1 ≤ (sides x {X, Y, Z} Y).card ∧ 1 ≤ (sides x {X, Y, Z} Z).card := by
  have h := hc.ks
  refine ⟨?_, ?_, ?_⟩
  · -- the shared mates outside `F`
    set S : Finset V := {w | (orthGraph x).Adj X w ∧ Together (orthGraph x) X w ∧ 2 ≤ mul (orthGraph x) w} with hS
    have c3 : 3 ≤ #S := by rw [hS]; unfold sharedMates at z3; convert z3
    have cI : #(S.filter fun w => w ∈ ({X, Y, Z} : Finset V)) ≤ 1 := card_le_one.2 fun a ha b hb => by
      obtain ⟨a1, a2⟩ := mem_filter.1 ha; obtain ⟨b1, b2⟩ := mem_filter.1 hb
      have a3 := (mem_filter.1 a1).2; have b3 := (mem_filter.1 b1).2
      exact one _ hF (by simp) a a2 b b2 a3.1.ne' b3.1.ne' a3.2.2 b3.2.2
    have cc := card_filter_add_card_filter_not (s := S) fun w => w ∈ ({X, Y, Z} : Finset V)
    have ex : ∀ w ∈ S.filter fun w => w ∉ ({X, Y, Z} : Finset V), ∃ t ∈ bases (orthGraph x), w ∈ t ∧ X ∉ t := fun w hw => by
      have := (mem_filter.1 (mem_filter.1 hw).1).2
      exact other_base this.2.2 h this.1.ne
    choose! f f1 f2 f3 using ex
    refine le_trans (b := #(S.filter fun w => w ∉ ({X, Y, Z} : Finset V))) (by omega) (card_le_card_of_injOn f (fun w hw => ?_) fun a ha b hb e => ?_)
    · have := (mem_filter.1 (mem_filter.1 (mem_coe.1 hw)).1).2
      exact mem_coe.2 (side_of h hF (f1 w hw) (by simp) (mem_filter.1 (mem_coe.1 hw)).2 this.1 (f3 w hw) (f2 w hw))
    · have a3 := (mem_filter.1 (mem_filter.1 (mem_coe.1 ha)).1).2; have b3 := (mem_filter.1 (mem_filter.1 (mem_coe.1 hb)).1).2
      by_contra n
      have T := TwoThreefold.triangle a3.1 b3.1 ((mem_bases.1 (f1 a ha)).1 a (f2 a ha) b (e ▸ f2 b hb) n)
      exact n (one _ T (by simp) a (by simp) b (by simp) a3.1.ne' b3.1.ne' a3.2.2 b3.2.2)
  · obtain ⟨m, mF, a, k⟩ := second_mate hc hF XY XZ YZ Z1
    have : ∃ t ∈ bases (orthGraph x), m ∈ t ∧ Y ∉ t := by
      rcases k with k | k
      · obtain ⟨t, ht, mt⟩ := SixUntouched.covered_of hc m
        exact ⟨t, ht, mt, fun q => k ⟨t, ht, q, mt⟩⟩
      · exact other_base k h a.ne
    obtain ⟨t, ht, mt, yt⟩ := this
    exact card_pos.2 ⟨t, side_of h hF ht (by simp) mF a yt mt⟩
  · obtain ⟨m, hm⟩ := card_pos.1 (LooseFull.private_extra hc Z1)
    obtain ⟨a, k⟩ := (mem_filter.1 hm).2
    obtain ⟨t, ht, mt⟩ := SixUntouched.covered_of hc m
    exact card_pos.2 ⟨t, side_of h hF ht (by simp) (fun q => k ⟨_, hF, by simp, q⟩) a (fun q => k ⟨t, ht, q, mt⟩) mt⟩

/-- **The theorem of 092h.** -/
theorem theorem092h (D : Given) (G : InteriorBases.Runs) (TR : TwoRays) (Z : ForcedOne.OneNeeds 25) (A : Theorem030i) (R : Runs) : Theorem092h := by
  intro V _ x hc h29 hT X
  have h := hc.ks
  by_contra k
  have X4 : mul (orthGraph x) X = 4 := by have := NineFromFourteen.le_four D hc (by omega) hT X; omega
  obtain ⟨-, z3, e0⟩ := NineFromFourteen.fourfold_counts D hc (by omega) hT X4
  have sev : ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v ≤ 7 := fun t ht => NineFromFourteen.base_seven D hc (by omega) hT ht
  have sev' : ∀ u v w, {u, v, w} ∈ bases (orthGraph x) → u ≠ v → u ≠ w → v ≠ w → mul (orthGraph x) u + mul (orthGraph x) v + mul (orthGraph x) w ≤ 7 := fun u v w ht a b c => by
    rw [← NineFromFourteen.sum3 _ a b c]; exact sev _ ht
  have one : ∀ t ∈ bases (orthGraph x), X ∈ t → ∀ a ∈ t, ∀ b ∈ t, a ≠ X → b ≠ X → 2 ≤ mul (orthGraph x) a → 2 ≤ mul (orthGraph x) b → a = b := fun t ht Xt a ha b hb aX bX a2 b2 => by
    by_contra n
    have d := (mem_bases.1 ht).1
    have := sev' X a b (TwoThreefold.triangle (d X Xt a ha aX.symm) (d X Xt b hb bX.symm) (d a ha b hb n)) aX.symm bX.symm n
    omega
  have gl : ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v = 7 → ∑ v ∈ t, (touch x v).card ≤ 14 := fun t ht q => (InteriorBases.three_interior D.cited G hc h29 hT ht q).2
  have eqg : ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v = 7 → (inner x t).card + ∑ v ∈ t, (touch x v).card = 17 := fun t ht q => (InteriorBases.counts D.cited h h29 hT ht q).2.1
  -- the bases through `X` with sum seven; take one with the least number of bases of interiors
  let L : Finset (Finset V) := {t ∈ bases (orthGraph x) | X ∈ t ∧ ∑ v ∈ t, mul (orthGraph x) v = 7}
  have third : ∀ Y, (orthGraph x).Adj X Y → Together (orthGraph x) X Y → 2 ≤ mul (orthGraph x) Y → ∃ W, {X, Y, W} ∈ bases (orthGraph x) ∧ X ≠ W ∧ Y ≠ W ∧ mul (orthGraph x) Y = 2 ∧ mul (orthGraph x) W = 1 := fun Y a b c => by
    rcases NineOff.extra_or_base a with q | ⟨W, hW, h1, h2, h3⟩
    · exact absurd b q.2
    · have := sev' X Y W hW h1 h2 h3; have := one_le hc W
      exact ⟨W, hW, h2, h3, by omega, by omega⟩
  have Lne : L.Nonempty := by
    obtain ⟨Y, hY⟩ := card_pos.1 (show 0 < sharedMates (orthGraph x) X by omega)
    obtain ⟨a, b, c⟩ := (mem_filter.1 hY).2
    obtain ⟨W, hW, h2, h3, h4, h5⟩ := third Y a b c
    exact ⟨_, mem_filter.2 ⟨hW, by simp, by rw [NineFromFourteen.sum3 _ a.ne h2 h3]; omega⟩⟩
  obtain ⟨F, hF, least⟩ := exists_min_image L (fun t => (inner x t).card) Lne
  obtain ⟨Fb, XF, F7⟩ := mem_filter.1 hF
  obtain ⟨Y, W, rfl, XY, XW, YW, Y2, W1⟩ : ∃ Y W, F = {X, Y, W} ∧ X ≠ Y ∧ X ≠ W ∧ Y ≠ W ∧ mul (orthGraph x) Y = 2 ∧ mul (orthGraph x) W = 1 := by
    obtain ⟨d, c3⟩ := mem_bases.1 Fb
    obtain ⟨a, b, ab, e⟩ := card_eq_two.1 (show #(F.erase X) = 2 by rw [card_erase_of_mem XF]; omega)
    have ha := mem_erase.1 (e ▸ mem_insert_self a {b} : a ∈ F.erase X); have hb := mem_erase.1 (e ▸ mem_insert_of_mem (mem_singleton_self b) : b ∈ F.erase X)
    have eF : F = {X, a, b} := by rw [← insert_erase XF, e]
    have s := F7; rw [eF, NineFromFourteen.sum3 _ ha.1.symm hb.1.symm ab] at s
    have := one_le hc a; have := one_le hc b
    by_cases q : mul (orthGraph x) a = 2
    · exact ⟨a, b, eF, ha.1.symm, hb.1.symm, ab, q, by omega⟩
    · exact ⟨b, a, by rw [eF, pair_comm], hb.1.symm, ha.1.symm, ab.symm, by omega, by omega⟩
  have sc := side_counts hc Fb XY XW YW W1 (by omega) one
  have cs := InteriorBases.counts D.cited h h29 hT Fb F7
  have g3 := (InteriorBases.three_interior D.cited G hc h29 hT Fb F7).1
  have cX := cs.1 X (by simp); have cY := cs.1 Y (by simp); have cW := cs.1 W (by simp)
  have tot := cs.2.1
  rw [NineFromFourteen.sum3 _ XY XW YW] at tot
  have dg : ∀ v, 3 ≤ mul (orthGraph x) v → (orthGraph x).degree v ≤ 8 := fun v v3 => by have := A V x h v (by omega); omega
  have dX := NineOff.degree_ge h X
  have I : ∀ g, (inner x {X, Y, W}).card = g → Input x X Y W g := fun g hg => by
    refine ⟨hc, h29, hT, Fb, ⟨X4, Y2, W1⟩, hg, fun v n => by have := TR x h (by omega) v X n; omega, ⟨by have := dg X (by omega); omega, by omega, by omega⟩, sc, sev, fun v v2 v0 => two_extras Z hc h29 v2 v0,
      fun u v a => by have := NineFromFourteen.extra_bound D hc (by omega) (by omega) a; omega, dg, fun t ht t7 => ?_⟩
    split_ifs with Xt
    · have := least t (mem_filter.2 ⟨ht, Xt, t7⟩)
      have := eqg t ht t7; omega
    · exact gl t ht t7
  rcases (show (inner x {X, Y, W}).card = 3 ∨ (inner x {X, Y, W}).card = 4 ∨ (inner x {X, Y, W}).card = 5 by omega) with q | q | q
  exacts [R.three V x X Y W (I 3 q), R.four V x X Y W (I 4 q), R.five V x X Y W (I 5 q)]

/-- **The consequences.** -/
theorem consequences (D : Given) (T : Theorem092h) : Consequences := by
  intro V _ x hc h29 hT
  have m3 := T V x hc h29 hT
  have sev : ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v ≤ 7 := fun t ht => NineFromFourteen.base_seven D hc (by omega) hT ht
  refine ⟨fun t ht => ⟨sev t ht, fun t7 => ?_⟩, fun u v hu hv a => ?_, ?_⟩
  · obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := card_eq_three.1 (mem_bases.1 ht).2
    rw [NineFromFourteen.sum3 _ uv uw vw] at t7
    have := m3 u; have := m3 v; have := m3 w; have := one_le hc u; have := one_le hc v; have := one_le hc w
    have p1 : ({u, v, w} : Finset V) = {u, w, v} := by ext z; simp; tauto
    have p2 : ({u, v, w} : Finset V) = {v, u, w} := by ext z; simp; tauto
    have p3 : ({u, v, w} : Finset V) = {v, w, u} := by ext z; simp; tauto
    have p4 : ({u, v, w} : Finset V) = {w, u, v} := by ext z; simp; tauto
    by_cases e1 : mul (orthGraph x) u = 3
    · by_cases e2 : mul (orthGraph x) v = 1
      · exact ⟨u, w, v, p1, e1, by omega⟩
      · exact ⟨u, v, w, rfl, e1, by omega⟩
    · by_cases e2 : mul (orthGraph x) v = 3
      · by_cases e3 : mul (orthGraph x) u = 1
        · exact ⟨v, w, u, p3, e2, by omega⟩
        · exact ⟨v, u, w, p2, e2, by omega⟩
      · exact ⟨w, u, v, p4, by omega, by omega⟩
  · obtain ⟨z, hz, -⟩ := NineFromFourteen.threefold_pair D hc (by omega) hT hu hv a
    exact ⟨_, hz, by simp, by simp⟩
  · have s : ∑ v, mul (orthGraph x) v = 42 := by
      have := NineFromFourteen.sum_bases (x := x) fun _ => 1
      simp only [mul_one] at this
      rw [this, sum_congr rfl fun t ht => show ∑ v ∈ t, 1 = 3 by rw [← card_eq_sum_ones]; exact (mem_bases.1 ht).2, sum_const]
      have e : #(bases (orthGraph x)) = 14 := hT
      rw [e]; rfl
    have a : (∑ v : V, 1) = 29 := by rw [← card_eq_sum_ones, card_univ, h29]
    simp only [card_filter]
    have e1 : (∑ v, if mul (orthGraph x) v = 1 then 1 else 0) + (∑ v, if mul (orthGraph x) v = 2 then 1 else 0) + (∑ v, if mul (orthGraph x) v = 3 then 1 else 0) = 29 := by
      rw [← a, ← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_
      have := m3 v; have := one_le hc v; split_ifs <;> omega
    have e2 : (∑ v, if mul (orthGraph x) v = 1 then 1 else 0) + 2 * (∑ v, if mul (orthGraph x) v = 2 then 1 else 0) + 3 * (∑ v, if mul (orthGraph x) v = 3 then 1 else 0) = 42 := by
      rw [← s, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_
      have := m3 v; have := one_le hc v; split_ifs <;> omega
    constructor <;> omega

end NoFourfoldRay
