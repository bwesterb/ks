import SixStarts.Main

/-!
# A small step before a large block (math-model 034e, "A small step just before a large block")

`S ⊂ S'` a step with three new vertices, chosen when no start without known neighbour gives more than three
(`Small`).  `D` a later block with known set `W ⊇ S'`, all of whose contacts go to `S'`, some of them to
`S' \ S`.  `claim`: the number of right angles inside `D` is at most `3|D|/2` if every vertex of `D` has a
known neighbour, and at most `(3|D| + 5)/2` if one has none (`pairs` counts ordered pairs).
-/

namespace FiveStarts

open Classical NoFourfold SevenStarts SixStarts

section
variable {V : Type} {G : SimpleGraph V}

/-- `v` is unknown and has no known neighbour. -/
def Deep (G : SimpleGraph V) (S : Finset V) (v : V) : Prop := v ∉ S ∧ ∀ s ∈ S, ¬G.Adj v s

/-- The vertices of `D` without a neighbour in `S`. -/
noncomputable def bare (G : SimpleGraph V) (S D : Finset V) : Finset V := D.filter fun v => ∀ w ∈ S, ¬G.Adj v w

lemma mem_bare {S D : Finset V} {v : V} : v ∈ bare G S D ↔ v ∈ D ∧ ∀ w ∈ S, ¬G.Adj v w := by simp [bare]

lemma pairs_le_mul {P Q : Finset V} {c : ℕ} (h : ∀ v ∈ P, dg G Q v ≤ c) : pairs G P Q ≤ c * P.card := by
  rw [pairs_dg, mul_comm, ← smul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ h

lemma dg_sub {P Q R : Finset V} (h : R ⊆ P ∪ Q) (v : V) : dg G R v ≤ dg G P v + dg G Q v := by
  unfold dg
  refine (Finset.card_le_card fun u hu => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  rcases Finset.mem_union.1 (h h1) with h1 | h1
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2⟩)

/-- `v` is joined to at most one vertex of each label. -/
lemma dg_label (hN : NoSquare G) {F L : Finset V} {lab : V → V} {v : V}
    (h : ∀ u ∈ F, G.Adj v u → lab u ∈ L ∧ G.Adj u (lab u)) (hv : v ∉ L) : dg G F v ≤ L.card := by
  refine Finset.card_le_card_of_injOn lab (fun u hu => ?_) fun u hu w hw e => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu; exact (h u h1 h2).1
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hw
    have a := h u h1 h2
    have b := h w h3 h4
    rcases hN v u (lab u) w h2 a.2 (e ▸ b.2.symm) h4.symm with e | e
    · exact absurd (e ▸ a.1) hv
    · exact e

variable [Fintype V]

/-- No start without known neighbour gives more than three new vertices. -/
def Small (G : SimpleGraph V) (S : Finset V) : Prop := ∀ v, Deep G S v → (cl G (insert v S)).card ≤ S.card + 3

lemma sub_cl (S : Finset V) (v : V) : S ⊆ cl G (insert v S) := fun _ hu => mem_cl.2 (.known (Or.inr hu))

lemma self_cl (S : Finset V) (v : V) : v ∈ cl G (insert v S) := mem_cl.2 (.known (Or.inl rfl))

/-- A vertex with a known neighbour, joined to a new vertex, is new. -/
lemma grow {S : Finset V} {v x s w : V} (hs : s ∈ S) (xs : G.Adj x s) (hw : w ∈ cl G (insert v S)) (wS : w ∉ S)
    (xw : G.Adj x w) : x ∈ cl G (insert v S) :=
  closed_cl (G := G) (insert v S) s (sub_cl S v hs) w hw x (by rintro rfl; exact wS hs) xs xw

lemma Small.few {S : Finset V} (h : Small G S) {v : V} (hv : Deep G S v) {F : Finset V}
    (hF : ∀ u ∈ F, u ∈ cl G (insert v S) ∧ u ∉ S) : F.card ≤ 3 := by
  have h1 : F ∪ S ⊆ cl G (insert v S) := Finset.union_subset (fun u hu => (hF u hu).1) (sub_cl S v)
  have h2 := Finset.card_le_card h1
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun u hu => (hF u hu).2)] at h2
  have := h v hv; omega

/-- **A block is connected**: a part closed under neighbours is everything. -/
lemma block_connected {S : Finset V} {v : V} (hS : Closed G S) {P : Finset V}
    (hP : P ⊆ cl G (insert v S) \ S) (h0 : P.Nonempty)
    (h : ∀ u ∈ P, ∀ w ∈ cl G (insert v S) \ S, G.Adj u w → w ∈ P) : P = cl G (insert v S) \ S := by
  set S' := cl G (insert v S) with hS'
  have key : ∀ P ⊆ S' \ S, (∀ u ∈ P, ∀ w ∈ S' \ S, G.Adj u w → w ∈ P) → v ∈ S ∪ P → S' \ S ⊆ P := by
    intro P hP h hv
    have c : Closed G (S ∪ P) := by
      have sub : S ∪ P ⊆ S' := Finset.union_subset (sub_cl S v) fun u hu => (Finset.mem_sdiff.1 (hP hu)).1
      have one : ∀ p ∈ P, ∀ u ∈ S', G.Adj u p → u ∈ S ∪ P := fun p hp u hu up => by
        by_cases uS : u ∈ S
        · exact Finset.mem_union_left _ uS
        · exact Finset.mem_union_right _ (h p hp u (Finset.mem_sdiff.2 ⟨hu, uS⟩) up.symm)
      intro a ha b hb u ab ua ub
      have hu := closed_cl (G := G) (insert v S) a (sub ha) b (sub hb) u ab ua ub
      rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_union.1 hb with hb | hb
        · exact Finset.mem_union_left _ (hS a ha b hb u ab ua ub)
        · exact one b hb u hu ub
      · exact one a ha u hu ua
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hu
    have := c.built ((mem_cl.1 h1).mono fun w hw => (Built.known (by
      rcases hw with rfl | hw
      · exact Finset.mem_coe.2 hv
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ hw)) : Built G (S ∪ P : Finset V) w))
    exact (Finset.mem_union.1 this).resolve_left h2
  by_cases hv : v ∈ S ∪ P
  · exact Finset.Subset.antisymm hP (key P hP h hv)
  · exfalso
    obtain ⟨p, hp⟩ := h0
    have vS : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
    have vP : v ∉ P := fun h => hv (Finset.mem_union_right _ h)
    have := key ((S' \ S) \ P) Finset.sdiff_subset (fun u hu w hw uw => Finset.mem_sdiff.2 ⟨hw, fun hwP =>
      (Finset.mem_sdiff.1 hu).2 (h w hwP u (Finset.mem_sdiff.1 hu).1 uw.symm)⟩)
      (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨self_cl S v, vS⟩, vP⟩)) (hP hp)
    exact (Finset.mem_sdiff.1 this).2 hp

omit [Fintype V] in
/-- Four different things are not among at most three. -/
lemma four_absurd {F : Finset V → Prop} (h : ∀ K, F K → K.card ≤ 3) {a b c d : V} (hF : F {a, b, c, d})
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : False := by
  have := h _ hF
  rw [Finset.card_insert_of_notMem (by simp [ab, ac, ad]), Finset.card_insert_of_notMem (by simp [bc, bd]),
    Finset.card_pair cd] at this
  omega

lemma Small.four {S : Finset V} (h : Small G S) {v : V} (hv : Deep G S v) {a b c d : V}
    (ha : a ∈ cl G (insert v S)) (hb : b ∈ cl G (insert v S)) (hc : c ∈ cl G (insert v S))
    (hd : d ∈ cl G (insert v S)) (aS : a ∉ S) (bS : b ∉ S) (cS : c ∉ S) (dS : d ∉ S)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : False := by
  refine four_absurd (F := fun K => ∀ u ∈ K, u ∈ cl G (insert v S) ∧ u ∉ S) (fun K hK => h.few hv hK)
    ?_ ab ac ad bc bd cd
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  exacts [⟨ha, aS⟩, ⟨hb, bS⟩, ⟨hc, cS⟩, ⟨hd, dS⟩]

/-- **The claim of 034e**, for a block `D` of any size. -/
theorem claim (hN : NoSquare G) {S S' W D : Finset V} (hS : Closed G S) (hSS : S ⊆ S') (hSW : S' ⊆ W)
    (hW : Closed G W) (hd : Disjoint D W) (small : Small G S) (c3 : (S' \ S).card = 3)
    (base : (new G S S').Nonempty) (touchC : ∃ c ∈ S' \ S, ∃ s ∈ S, G.Adj c s)
    (con : ∀ P ⊆ D, P.Nonempty → (∀ u ∈ P, ∀ w ∈ D, G.Adj u w → w ∈ P) → P = D)
    (late : ∀ v ∈ D, ∀ w ∈ W, G.Adj v w → w ∈ S') (hit : ∃ v ∈ D, ∃ c ∈ S' \ S, G.Adj v c)
    (h1 : (bare G W D).card ≤ 1) :
    pairs G D D ≤ 3 * D.card + 5 * (bare G W D).card := by
  set C := S' \ S with hC
  set Z := bare G W D with hZ
  set X := D.filter fun v => ∃ c ∈ C, G.Adj v c with hX
  set Y := D.filter fun v => ∃ s ∈ S, G.Adj v s with hY
  have nW : ∀ v ∈ D, v ∉ W := fun v hv => Finset.disjoint_left.1 hd hv
  have CW : ∀ c ∈ C, c ∈ W := fun c hc => hSW (Finset.mem_sdiff.1 hc).1
  have CS : ∀ c ∈ C, c ∉ S := fun c hc => (Finset.mem_sdiff.1 hc).2
  have SW : ∀ s ∈ S, s ∈ W := fun s hs => hSW (hSS hs)
  have nS : ∀ v ∈ D, v ∉ S := fun v hv h => nW v hv (SW v h)
  have nC : ∀ v ∈ D, v ∉ C := fun v hv h => nW v hv (CW v h)
  have XD : ∀ v ∈ X, v ∈ D := fun v hv => (Finset.mem_filter.1 hv).1
  have YD : ∀ v ∈ Y, v ∈ D := fun v hv => (Finset.mem_filter.1 hv).1
  -- the labels
  obtain ⟨x0, hx0, c0, hc0, xc0⟩ := hit
  have : Nonempty V := ⟨x0⟩
  choose! lab hl hl' using fun v (hv : v ∈ X) => (Finset.mem_filter.1 hv).2
  have deepX : ∀ x ∈ X, Deep G S x := fun x hx => ⟨nS x (XD x hx), fun s hs xs =>
    CS _ (hl x hx) (hW.one_neighbour (nW x (XD x hx)) (CW _ (hl x hx)) (SW s hs) (hl' x hx) xs ▸ hs)⟩
  have deepZ : ∀ z ∈ Z, Deep G S z := fun z hz =>
    ⟨nS z (mem_bare.1 hz).1, fun s hs => (mem_bare.1 hz).2 s (SW s hs)⟩
  have XY : ∀ x ∈ X, x ∉ Y := fun x hx hy => by
    obtain ⟨-, s, hs, h⟩ := Finset.mem_filter.1 hy
    exact (deepX x hx).2 s hs h
  have ne : ∀ {a b}, a ∈ D → b ∈ C → a ≠ b := fun ha hb e => nC _ ha (e ▸ hb)
  -- the three kinds
  have split : ∀ v ∈ D, v ∉ Z → v ∉ Y → v ∈ X := by
    intro v hv hz hy
    have : ∃ w ∈ W, G.Adj v w := by
      by_contra hc; push Not at hc; exact hz (mem_bare.2 ⟨hv, hc⟩)
    obtain ⟨w, hw, vw⟩ := this
    refine Finset.mem_filter.2 ⟨hv, w, Finset.mem_sdiff.2 ⟨late v hv w hw vw, fun h => ?_⟩, vw⟩
    exact hy (Finset.mem_filter.2 ⟨hv, w, h, vw⟩)
  -- every vertex of `D` is reached from a deep one
  have reach : ∀ y ∈ D, ∃ v, Deep G S v ∧ y ∈ cl G (insert v S) := by
    have e := con (D.filter fun y => ∃ v, Deep G S v ∧ y ∈ cl G (insert v S)) (Finset.filter_subset _ _)
      ⟨x0, Finset.mem_filter.2 ⟨hx0, x0, deepX x0 (Finset.mem_filter.2 ⟨hx0, c0, hc0, xc0⟩), self_cl S x0⟩⟩
      (by
        intro u hu w hw uw
        obtain ⟨uD, v, hv, uv⟩ := Finset.mem_filter.1 hu
        refine Finset.mem_filter.2 ⟨hw, ?_⟩
        by_cases h : ∃ s ∈ S, G.Adj w s
        · obtain ⟨s, hs, ws⟩ := h
          exact ⟨v, hv, grow hs ws uv (nS u uD) uw.symm⟩
        · push Not at h
          exact ⟨w, ⟨nS w hw, h⟩, self_cl S w⟩)
    intro y hy
    rw [← e] at hy; exact (Finset.mem_filter.1 hy).2
  have growY : ∀ {v u y}, y ∈ Y → u ∈ cl G (insert v S) → u ∉ S → G.Adj u y → y ∈ cl G (insert v S) := by
    intro v u y hy hu uS uy
    obtain ⟨-, s, hs, ys⟩ := Finset.mem_filter.1 hy
    exact grow hs ys hu uS uy.symm
  have deepY : ∀ {v y}, Deep G S v → y ∈ Y → v ≠ y := by
    rintro v y hv hy rfl
    obtain ⟨-, s, hs, ys⟩ := Finset.mem_filter.1 hy
    exact hv.2 s hs ys
  -- degrees that hold in both cases
  have yy : ∀ y ∈ Y, dg G Y y ≤ 1 := by
    intro y hy
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ha, ya⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, yb⟩ := Finset.mem_filter.1 hb
    by_contra ab
    obtain ⟨v, hv, yv⟩ := reach y (YD y hy)
    have yS := nS y (YD y hy)
    exact small.four hv (self_cl S v) yv (growY ha yv yS ya) (growY hb yv yS yb) hv.1 yS (nS a (YD a ha))
      (nS b (YD b hb)) (deepY hv hy) (deepY hv ha) (deepY hv hb) ya.ne yb.ne ab
  have deg2 : ∀ v, Deep G S v → dg G Y v ≤ 2 := by
    intro v hv
    have h := small.few hv (F := insert v (Y.filter fun y => G.Adj v y)) (by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ⟨self_cl S u, hv.1⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
        exact ⟨growY h1 (self_cl S v) hv.1 h2, nS u (YD u h1)⟩)
    rw [Finset.card_insert_of_notMem (fun h => G.loopless.irrefl v (Finset.mem_filter.1 h).2)] at h
    exact Nat.le_of_succ_le_succ h
  -- a start with a label that has a known neighbour
  have deg1 : ∀ x ∈ X, (∃ s ∈ S, G.Adj (lab x) s) → dg G Y x ≤ 1 := by
    rintro x hx ⟨s, hs, ls⟩
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ha, xa⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, xb⟩ := Finset.mem_filter.1 hb
    by_contra ab
    have hv := deepX x hx
    exact small.four hv (self_cl S x) (grow hs ls (self_cl S x) hv.1 (hl' x hx).symm)
      (growY ha (self_cl S x) hv.1 xa) (growY hb (self_cl S x) hv.1 xb) hv.1 (CS _ (hl x hx)) (nS a (YD a ha))
      (nS b (YD b hb)) (hl' x hx).ne xa.ne xb.ne (ne (YD a ha) (hl x hx)).symm (ne (YD b hb) (hl x hx)).symm ab
  -- neighbours in `X` with adjacent labels do not occur
  have same : ∀ x ∈ X, ∀ u ∈ X, G.Adj x u → ¬G.Adj (lab x) (lab u) := by
    intro x hx u hu xu ll
    rcases hN x u (lab u) (lab x) xu (hl' u hu) ll.symm (hl' x hx).symm with e | e
    · exact ne (XD x hx) (hl u hu) e
    · exact ne (XD u hu) (hl x hx) e
  -- sums
  have ZD : Z ⊆ D := fun v hv => (mem_bare.1 hv).1
  have g1 := pairs_grow (G := G) (Finset.sdiff_subset : D \ Z ⊆ D)
  rw [Finset.sdiff_sdiff_eq_self ZD] at g1
  have cN := Finset.card_sdiff_add_card_eq_card ZD
  have zz : pairs G Z Z = 0 := by
    unfold pairs
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.card_le_one.1 h1 a ha b hb]; simp
  have NX : D \ Z ⊆ X ∪ Y := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    by_cases h : v ∈ Y
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (split v h1 h2 h)
  have XN : X ⊆ D \ Z := fun v hv => Finset.mem_sdiff.2 ⟨XD v hv, fun h => by
    obtain ⟨-, c, hc, vc⟩ := Finset.mem_filter.1 hv
    exact (mem_bare.1 h).2 c (CW c hc) vc⟩
  have hx0X : x0 ∈ X := Finset.mem_filter.2 ⟨hx0, c0, hc0, xc0⟩
  have z5 : ∀ z ∈ Z, dg G (D \ Z) z ≤ 5 := fun z hz => by
    have a := dg_sub (G := G) NX z
    have b := deg2 z (deepZ z hz)
    have c := dg_label hN (F := X) (L := C) (lab := lab) (v := z) (fun u hu _ => ⟨hl u hu, hl' u hu⟩)
      (nC z (ZD hz))
    omega
  have pz := pairs_le_mul z5
  by_cases tri : G.IsNClique 3 C
  · -- `C` a triangle
    have xx : ∀ x ∈ X, ∀ u ∈ X, G.Adj x u → lab u = lab x := fun x hx u hu xu => by
      by_contra h
      exact same x hx u hu xu (tri.isClique (hl x hx) (hl u hu) (Ne.symm h))
    have dx : ∀ x ∈ X, dg G X x ≤ 1 := fun x hx => by
      have := dg_label hN (F := X) (L := {lab x}) (lab := lab) (v := x)
        (fun u hu xu => ⟨by rw [xx x hx u hu xu]; simp, hl' u hu⟩)
        (by simpa using ne (XD x hx) (hl x hx))
      simpa using this
    set L := C.filter fun c => ¬∃ s ∈ S, G.Adj c s with hL
    have L2 : L.card ≤ 2 := by
      obtain ⟨c, hc, h⟩ := touchC
      have : L ⊂ C := Finset.filter_ssubset.2 ⟨c, hc, not_not.2 h⟩
      have := Finset.card_lt_card this; omega
    have dy : ∀ y ∈ Y, dg G (D \ Z) y ≤ 3 := by
      intro y hy
      have a := dg_sub (G := G) NX y
      by_cases h0 : dg G Y y = 0
      · have c := dg_label hN (F := X) (L := C) (lab := lab) (v := y) (fun u hu _ => ⟨hl u hu, hl' u hu⟩)
          (nC y (YD y hy))
        omega
      · obtain ⟨y', hy'⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
        obtain ⟨hy', yy'⟩ := Finset.mem_filter.1 hy'
        have c := dg_label hN (F := X) (L := L) (lab := lab) (v := y) (fun u hu yu => ⟨by
          refine Finset.mem_filter.2 ⟨hl u hu, ?_⟩
          rintro ⟨s, hs, ls⟩
          have hv := deepX u hu
          have yv := growY hy (self_cl S u) hv.1 yu.symm
          exact small.four hv (self_cl S u) (grow hs ls (self_cl S u) hv.1 (hl' u hu).symm) yv
            (growY hy' yv (nS y (YD y hy)) yy') hv.1 (CS _ (hl u hu)) (nS y (YD y hy)) (nS y' (YD y' hy'))
            (hl' u hu).ne (deepY hv hy) (deepY hv hy') (ne (YD y hy) (hl u hu)).symm
            (ne (YD y' hy') (hl u hu)).symm yy'.ne, hl' u hu⟩)
          (fun h => nC y (YD y hy) (Finset.mem_filter.1 h).1)
        have := yy y hy
        omega
    have d3 : ∀ v ∈ D \ Z, dg G (D \ Z) v ≤ 3 := fun v hv => by
      rcases Finset.mem_union.1 (NX hv) with h | h
      · have := dg_sub (G := G) NX v
        have := dx v h; have := deg2 v (deepX v h); omega
      · exact dy v h
    set A := X.filter fun x => ∃ s ∈ S, G.Adj (lab x) s with hA
    rcases Finset.eq_empty_or_nonempty A with h0 | ⟨a, ha⟩
    · have z4 : ∀ z ∈ Z, dg G (D \ Z) z ≤ 4 := fun z hz => by
        have a := dg_sub (G := G) NX z
        have b := deg2 z (deepZ z hz)
        have c := dg_label hN (F := X) (L := L) (lab := lab) (v := z) (fun u hu _ => ⟨Finset.mem_filter.2
          ⟨hl u hu, fun h => by
            have : u ∈ A := Finset.mem_filter.2 ⟨hu, h⟩
            rw [h0] at this; simp at this⟩, hl' u hu⟩)
          (fun h => nC z (ZD hz) (Finset.mem_filter.1 h).1)
        omega
      have := pairs_le_mul z4
      have := pairs_le_mul d3
      omega
    · obtain ⟨aX, as⟩ := Finset.mem_filter.1 ha
      have two : pairs G (D \ Z) (D \ Z) + 2 ≤ 3 * (D \ Z).card := by
        have lift : ∀ f : V → ℕ, (∀ v ∈ D \ Z, dg G (D \ Z) v + f v ≤ 3) →
            pairs G (D \ Z) (D \ Z) + ∑ v ∈ D \ Z, f v ≤ 3 * (D \ Z).card := fun f hf => by
          rw [pairs_dg, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ hf
        by_cases one : ∀ b ∈ A, b = a
        · have l := lift (fun v => if v = a then 2 else 0) (fun v hv => by
            split_ifs with h
            · subst h
              have h1 := dg_sub (G := G) NX v
              have h2 := deg1 v aX as
              have h3 : dg G X v = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu vu => by
                have := one u (Finset.mem_filter.2 ⟨hu, by rw [xx v aX u hu vu]; exact as⟩)
                exact vu.ne this.symm)
              omega
            · exact d3 v hv)
          rw [Finset.sum_ite_eq' , ite_eq_left (XN aX)] at l
          exact l
        · push Not at one
          obtain ⟨b, hb, ba⟩ := one
          have l := lift (fun v => if v ∈ A then 1 else 0) (fun v hv => by
            split_ifs with h
            · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
              have := dg_sub (G := G) NX v
              have := deg1 v h1 h2
              have := dx v h1
              omega
            · exact d3 v hv)
          have s2 : 2 ≤ ∑ v ∈ D \ Z, if v ∈ A then 1 else 0 := by
            rw [← Finset.card_filter, ← Finset.card_pair ba]
            refine Finset.card_le_card fun v hv => ?_
            have : v ∈ A := by
              rcases Finset.mem_insert.1 hv with rfl | hv
              · exact hb
              · exact Finset.mem_singleton.1 hv ▸ ha
            exact Finset.mem_filter.2 ⟨XN (Finset.mem_filter.1 this).1, this⟩
          omega
      omega
  · -- `C` a path; it completes a base, so two joined members have a common known neighbour
    obtain ⟨t, ht⟩ := base
    have t2 : (t ∩ C).card = 2 := by
      have h2 : 2 ≤ (t ∩ C).card := new_two hS ht
      by_contra hne
      have e : t ∩ C = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [(new_clique ht).1.card_eq]; omega)
      have e' : t = C := Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 e)
        (by rw [(new_clique ht).1.card_eq, c3])
      exact tri (e' ▸ (new_clique ht).1)
    obtain ⟨p, q, pq, e⟩ := Finset.card_eq_two.1 t2
    have pr := new2_pr (Finset.mem_filter.2 ⟨ht, t2⟩) (e ▸ by simp : p ∈ t ∩ C) (e ▸ by simp : q ∈ t ∩ C) pq
    obtain ⟨pC, qC, pq', s, hs, ps, qs⟩ := pr
    obtain ⟨w, wC, hw⟩ : ∃ w ∈ C, ∀ c ∈ C, c ≠ w → c = p ∨ c = q := by
      have : ({p, q} : Finset V) ⊆ C := by
        intro u hu; rcases Finset.mem_insert.1 hu with rfl | hu
        exacts [pC, Finset.mem_singleton.1 hu ▸ qC]
      have h1 := Finset.card_sdiff_of_subset this
      rw [c3, Finset.card_pair pq] at h1
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
      refine ⟨w, (Finset.mem_sdiff.1 (hw ▸ Finset.mem_singleton_self w)).1, fun c hc cw => ?_⟩
      by_contra h
      have : c ∈ C \ {p, q} := Finset.mem_sdiff.2 ⟨hc, by simpa using h⟩
      rw [hw] at this; exact cw (Finset.mem_singleton.1 this)
    set X1 := X.filter fun x => lab x = w with hX1
    have m1 : ∀ x ∈ X \ X1, x ∈ X ∧ (lab x = p ∨ lab x = q) := fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
      exact ⟨h1, hw _ (hl x h1) fun h => h2 (Finset.mem_filter.2 ⟨h1, h⟩)⟩
    have X1X : X1 ⊆ X := Finset.filter_subset _ _
    -- no edges from the labels `p`, `q` to `Y`
    have none : ∀ y ∈ Y, dg G (X \ X1) y = 0 := by
      intro y hy
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x hx yx => ?_)
      obtain ⟨hxX, hlab⟩ := m1 x hx
      have hv := deepX x hxX
      have yv := growY hy (self_cl S x) hv.1 yx.symm
      have both : p ∈ cl G (insert x S) ∧ q ∈ cl G (insert x S) := by
        have hh := hl' x hxX
        rcases hlab with h | h <;> rw [h] at hh
        · have a := grow hs ps (self_cl S x) hv.1 hh.symm
          exact ⟨a, grow hs qs a (CS p pC) pq'.symm⟩
        · have a := grow hs qs (self_cl S x) hv.1 hh.symm
          exact ⟨grow hs ps a (CS q qC) pq', a⟩
      exact small.four hv (self_cl S x) both.1 both.2 yv hv.1 (CS p pC) (CS q qC) (nS y (YD y hy))
        (ne (XD x hxX) pC) (ne (XD x hxX) qC) (deepY hv hy) pq (ne (YD y hy) pC).symm (ne (YD y hy) qC).symm
    have to1 : ∀ v ∈ D, dg G X1 v ≤ 1 := fun v hv => by
      have := dg_label hN (F := X1) (L := {w}) (lab := lab) (v := v)
        (fun u hu _ => ⟨by simpa using (Finset.mem_filter.1 hu).2, hl' u (X1X hu)⟩)
        (by simpa using ne hv wC)
      simpa using this
    have in0 : ∀ x ∈ X \ X1, dg G (X \ X1) x ≤ 1 := fun x hx => by
      obtain ⟨hxX, h1⟩ := m1 x hx
      have := dg_label hN (F := X \ X1) (L := {lab x}) (lab := lab) (v := x)
        (fun u hu xu => ⟨by
          obtain ⟨huX, h2⟩ := m1 u hu
          have := same x hxX u huX xu
          rw [Finset.mem_singleton]
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at this ⊢
          · exact absurd pq' this
          · exact absurd pq'.symm this, hl' u (m1 u hu).1⟩)
        (by simpa using ne (XD x hxX) (hl x hxX))
      simpa using this
    have eX : (D \ Z) \ Y = X := by
      ext v
      constructor
      · intro hv
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
        exact (Finset.mem_union.1 (NX h1)).resolve_right h2
      · exact fun hv => Finset.mem_sdiff.2 ⟨XN hv, XY v hv⟩
    have YN : Y ⊆ D \ Z := fun v hv => Finset.mem_sdiff.2 ⟨YD v hv, fun h => by
      obtain ⟨-, s, hs, vs⟩ := Finset.mem_filter.1 hv
      exact (mem_bare.1 h).2 s (SW s hs) vs⟩
    have g2 := pairs_grow (G := G) YN
    rw [eX, pairs_comm X Y] at g2
    have cY := Finset.card_sdiff_add_card_eq_card YN
    rw [eX] at cY
    have g3 := pairs_grow (G := G) X1X
    have cX := Finset.card_sdiff_add_card_eq_card X1X
    have b1 := pairs_le_mul yy
    have b2 := pairs_le_mul in0
    have b3 := pairs_le_mul fun v (hv : v ∈ X1) => to1 v (XD v (X1X hv))
    have b4 := pairs_le_mul fun v (hv : v ∈ X \ X1) => to1 v (XD v (m1 v hv).1)
    have b5 := pairs_le_mul (G := G) (P := Y) (Q := X) (c := 1) fun y hy => by
      have : dg G X y ≤ _ := dg_sub (G := G) (P := X1) (Q := X \ X1) (R := X)
        (by rw [Finset.union_sdiff_of_subset X1X]) y
      have := to1 y (YD y hy); have := none y hy; omega
    rcases Finset.eq_empty_or_nonempty X1 with h0 | h0
    · have e1 : pairs G (X \ X1) X1 = 0 := by rw [h0]; simp [pairs]
      have e2 : pairs G Y X = 0 := by
        rw [pairs_dg]
        refine Finset.sum_eq_zero fun y hy => ?_
        have := none y hy; rwa [h0, Finset.sdiff_empty] at this
      have : 0 < X.card := Finset.card_pos.2 ⟨x0, hx0X⟩
      omega
    · have := Finset.card_pos.2 h0
      omega

end

end FiveStarts
