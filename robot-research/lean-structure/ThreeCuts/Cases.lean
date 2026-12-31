import ThreeCuts.Count

/-!
# The common perpendicular and the four cases (sections 2 and 3 of 056as)

`Fr x a b e`: `a` is the text's `X`, `b` a ray not at a right angle to it in at least three bases, `e` their frame; at most two cuts.  The text's `H` is a ray on the axis 2 and
`A` a ray on the axis 1, if there is one.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open TwoThreefold hiding sides triples
open CommonMate
open TwoHighStars (Geo sides triples axial untouched geo base_private)

namespace ThreeCuts

open Place

variable {V : Type} [Fintype V] {x : V → E} {a b : V} {e : Fin 3 → E}

local notation "𝔾" => orthGraph x

/-- The frame of `X = a` and `W = b`. -/
structure Fr (x : V → E) (a b : V) (e : Fin 3 → E) : Prop where
  few : Few x a
  act : Act (orthGraph x) a b
  high : 3 ≤ mul (orthGraph x) b
  he : Orthonormal ℝ e
  pa : placeOf x e a = axis 0
  pb : ∃ s, placeOf x e b = plane 2 s
  six : ∀ i : Fin 3, i ≠ 0 → 6 ≤ (untouched (orthGraph x) (placeOf x e) i).card

/-- **`t(H) ≥ 6`, and the same at `A`**, present or not: a ray on one of these axes is at a right angle to `X`, so it is in at most two bases. -/
theorem exists_fr (S : Few x a) (H : SixLow) (hb : Act 𝔾 a b) (h3 : 3 ≤ mul 𝔾 b) : ∃ e, Fr x a b e := by
  obtain ⟨e, he, pa, pb⟩ := exists_frame S.ks hb.1.symm hb.2
  refine ⟨e, S, hb, h3, he, pa, pb, fun i hi => ?_⟩
  rw [untouched_dir S.ks he]
  refine H x S.ks S.sys.order (e i) (he.ne_zero i) fun v ⟨r, hr⟩ => S.nbr_le ?_
  exact ((geo S.ks he).axis_axis pa (axis_of_line S.ks he hr)).2 hi.symm

namespace Fr
variable (F : Fr x a b e)
include F

local notation "pl" => placeOf x e

lemma P : Geo 𝔾 (placeOf x e) (logOf x e) := geo F.few.ks F.he
lemma sq : TwoThreefold.NoSquare 𝔾 := noSquare F.few.ks

lemma not_both {t : Finset V} (ht : t ∈ bases 𝔾) (h1 : a ∈ t) (h2 : b ∈ t) : False := F.act.2 (adj_mem ht h1 h2 F.act.1.symm)

/-- **"All seven bases through `X` or `W` are touched", and no others**; `W` is in exactly three bases. -/
theorem seven : mul 𝔾 b = 3 ∧ ∀ t ∈ bases 𝔾, t ∉ untouched 𝔾 (placeOf x e) 2 → a ∈ t ∨ b ∈ t := by
  obtain ⟨s, pb⟩ := F.pb
  set A := (bases 𝔾).filter fun t => a ∈ t
  set B := (bases 𝔾).filter fun t => b ∈ t
  set U := untouched 𝔾 (placeOf x e) 2
  have cA : A.card = 4 := F.few.four
  have cB : 3 ≤ B.card := F.high
  have dAB : Disjoint A B := Finset.disjoint_left.2 fun t h1 h2 => F.not_both (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have dU : Disjoint (A ∪ B) U := Finset.disjoint_left.2 fun t h1 h2 => by
    obtain ⟨-, h2⟩ := Finset.mem_filter.1 h2
    rcases Finset.mem_union.1 h1 with h | h
    exacts [(h2 a (Finset.mem_filter.1 h).2).1 0 F.pa, (h2 b (Finset.mem_filter.1 h).2).2 s pb]
  have sub : A ∪ B ∪ U ⊆ bases 𝔾 := Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have c := Finset.card_le_card sub
  have cs : (A ∪ B ∪ U).card = A.card + B.card + U.card := by rw [Finset.card_union_of_disjoint dU, Finset.card_union_of_disjoint dAB]
  have c6 : 6 ≤ U.card := F.six 2 (by decide)
  have c13 := F.few.sys.thirteen
  refine ⟨show B.card = 3 by omega, fun t ht hU => ?_⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  rw [← eq] at ht
  rcases Finset.mem_union.1 ht with h | h
  · rcases Finset.mem_union.1 h with h | h
    exacts [Or.inl (Finset.mem_filter.1 h).2, Or.inr (Finset.mem_filter.1 h).2]
  · exact absurd h hU

/-- **The six bases avoiding `X` and `W` also avoid `H`, `A` and every ray in the plane of `X` and `W`.** -/
theorem touch {t : Finset V} (ht : t ∈ bases 𝔾) {v : V} (hv : v ∈ t) (h : (∃ j, pl v = axis j) ∨ ∃ s, pl v = plane 2 s) : a ∈ t ∨ b ∈ t :=
  F.seven.2 t ht fun hU => by
    obtain ⟨-, h2⟩ := Finset.mem_filter.1 hU
    rcases h with ⟨j, h⟩ | ⟨s, h⟩
    exacts [(h2 v hv).1 j h, (h2 v hv).2 s h]

/-- The common neighbours of `X` and `W` are on the axis 2. -/
lemma common (v : V) : (𝔾).Adj a v ∧ (𝔾).Adj b v ↔ pl v = axis 2 := by
  obtain ⟨s, pb⟩ := F.pb
  constructor
  · rintro ⟨h1, h2⟩
    rcases (F.P.axis_adj 0 a F.pa v).1 h1 with ⟨j, hj, h⟩ | ⟨s', h⟩
    · have := (F.P.axis_plane h pb).1 h2.symm
      rw [h, this]
    · exact absurd (F.P.plane_adj b v 2 0 s s' h2 pb h).1 (by decide)
  · intro h
    exact ⟨(F.P.axis_axis F.pa h).2 (by decide), ((F.P.axis_plane h pb).2 rfl).symm⟩

/-- Two axes in a base: the third is there too. -/
lemma third_axis {t : Finset V} (ht : t ∈ bases 𝔾) {u v : V} {i j k : Fin 3} (hu : u ∈ t) (hv : v ∈ t) (pu : pl u = axis i) (pv : pl v = axis j)
    (hij : i ≠ j) (hk : k ≠ i ∧ k ≠ j) : ∃ w ∈ t, pl w = axis k := by
  obtain ⟨w, hw, wu, wv⟩ := third ht u v
  refine ⟨w, hw, ?_⟩
  have h1 := adj_mem ht hu hw wu.symm
  have h2 := adj_mem ht hv hw wv.symm
  rcases (F.P.axis_adj i u pu w).1 h1 with ⟨n, hn, h⟩ | ⟨s, h⟩
  · have := (F.P.axis_axis pv h).1 h2
    have : n = k := by clear * - hij hk hn this; revert i j k n; decide
    rw [h, this]
  · exact absurd ((F.P.axis_plane pv h).1 h2).symm hij

/-- A base with a ray on the axis 1 contains `X`: that ray is not at a right angle to `W`. -/
lemma axis1_base {v : V} (hv : pl v = axis 1) {t : Finset V} (ht : t ∈ bases 𝔾) (vt : v ∈ t) : a ∈ t := by
  obtain ⟨s, pb⟩ := F.pb
  refine (F.touch ht vt (Or.inl ⟨1, hv⟩)).resolve_right fun h => ?_
  exact absurd ((F.P.axis_plane hv pb).1 (adj_mem ht vt h (by rintro rfl; rw [pb] at hv; cases hv))) (by decide)

/-- **`A` occurs only if `H` and `X` are mates, and then `A` is private.** -/
theorem axis1 {v : V} (hv : pl v = axis 1) : mul 𝔾 v = 1 ∧ ∃ h, pl h = axis 2 ∧ Together 𝔾 h a := by
  have va : v ≠ a := by rintro rfl; rw [F.pa] at hv; cases hv
  constructor
  · refine le_antisymm (Finset.card_le_one.2 fun s hs t ht => ?_) (F.few.sys.one_le v)
    obtain ⟨hs, vs⟩ := Finset.mem_filter.1 hs
    obtain ⟨ht, vt⟩ := Finset.mem_filter.1 ht
    exact base_eq F.sq hs ht va vs (F.axis1_base hv hs vs) vt (F.axis1_base hv ht vt)
  · obtain ⟨t, ht, vt⟩ := F.few.sys.base_of v
    have h := F.axis1_base hv ht vt
    obtain ⟨w, wt, hw⟩ := F.third_axis ht h vt F.pa hv (by decide) (k := 2) (by decide)
    exact ⟨w, hw, t, ht, wt, h⟩

/-! ### The numbers of sides -/

/-- The bases that contain `W` and `H`: none or one. -/
noncomputable def joint (x : V → E) (b : V) (e : Fin 3 → E) : Finset (Finset V) :=
  (bases (orthGraph x)).filter fun t => b ∈ t ∧ ∃ v ∈ t, placeOf x e v = axis 2

omit F in
lemma mem_joint {t : Finset V} : t ∈ joint x b e ↔ t ∈ bases 𝔾 ∧ b ∈ t ∧ ∃ v ∈ t, pl v = axis 2 := Finset.mem_filter

omit F in
lemma mem_sides {t : Finset V} {i : Fin 3} : t ∈ sides 𝔾 (placeOf x e) i ↔ t ∈ bases 𝔾 ∧ (∀ v ∈ t, ∀ j, pl v ≠ axis j) ∧ ∃ v ∈ t, ∃ s, pl v = plane i s :=
  Finset.mem_filter

/-- The axes of a base that misses `X`: only `H`, and then `W` is there. -/
lemma axes_off {t : Finset V} (ht : t ∈ bases 𝔾) (h : a ∉ t) {v : V} (hv : v ∈ t) {j : Fin 3} (hj : pl v = axis j) : j = 2 ∧ b ∈ t := by
  refine ⟨?_, (F.touch ht hv (Or.inl ⟨j, hj⟩)).resolve_left h⟩
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl
  exacts [absurd (F.P.axis_one 0 v a hj F.pa ▸ hv) h, absurd (F.axis1_base hj ht hv) h, rfl]

/-- **"In plane 3 the only normal on sides is `W`"** (label 2 here): the sides are the bases with `W` and without `H`. -/
theorem side2_iff {t : Finset V} : t ∈ sides 𝔾 (placeOf x e) 2 ↔ t ∈ bases 𝔾 ∧ b ∈ t ∧ ∀ v ∈ t, pl v ≠ axis 2 := by
  obtain ⟨s, pb⟩ := F.pb
  rw [mem_sides]
  constructor
  · rintro ⟨ht, h1, v, hv, s', hs⟩
    exact ⟨ht, (F.touch ht hv (Or.inr ⟨s', hs⟩)).resolve_left fun h => h1 a h 0 F.pa, fun v hv => h1 v hv 2⟩
  · rintro ⟨ht, hb, h2⟩
    refine ⟨ht, fun v hv j hj => ?_, b, hb, s, pb⟩
    exact h2 v hv ((F.axes_off ht (fun h => F.not_both ht h hb) hv hj).1 ▸ hj)

/-- **"The sides of plane 1 are precisely the two cuts except where one is the base through `H` and `W`"** (label 0 here). -/
theorem side0_iff {t : Finset V} : t ∈ sides 𝔾 (placeOf x e) 0 ↔ t ∈ cuts 𝔾 a ∧ ∀ v ∈ t, pl v ≠ axis 2 := by
  rw [mem_sides, mem_cuts]
  constructor
  · rintro ⟨ht, h1, v, hv, s, hs⟩
    exact ⟨⟨ht, fun h => h1 a h 0 F.pa, v, hv, (F.P.axis_plane F.pa hs).2 rfl⟩, fun v hv => h1 v hv 2⟩
  · rintro ⟨⟨ht, h, v, hv, o⟩, h2⟩
    have no : ∀ v ∈ t, ∀ j, pl v ≠ axis j := fun v hv j hj => h2 v hv ((F.axes_off ht h hv hj).1 ▸ hj)
    refine ⟨ht, no, v, hv, ?_⟩
    rcases (F.P.axis_adj 0 a F.pa v).1 o with ⟨j, -, hj⟩ | hs
    exacts [absurd hj (no v hv j), hs]

/-- Every base with a ray of the plane 1, on no axis, is a side. -/
lemma side1_of {t : Finset V} (ht : t ∈ bases 𝔾) {v : V} (hv : v ∈ t) {s : Bool} (hs : pl v = plane 1 s) : t ∈ sides 𝔾 (placeOf x e) 1 := by
  obtain ⟨s', pb⟩ := F.pb
  have ha : a ∉ t := fun h => absurd ((F.P.axis_plane F.pa hs).1 (adj_mem ht h hv (by rintro rfl; rw [F.pa] at hs; cases hs))) (by decide)
  have hb : b ∉ t := fun h => absurd (F.P.same_plane ht h hv pb hs) (by decide)
  exact mem_sides.2 ⟨ht, fun w hw j hj => hb (F.axes_off ht ha hw hj).2, v, hv, s, hs⟩

/-- **The counts of the table**, with `q = 0, 1` the number of bases through `H` and `W`: `s₃ = 3 - q`, `s₁ = 2 - q`, `s₂ + (interior triples) = 4 + q`. -/
theorem counts : (sides 𝔾 (placeOf x e) 2).card + (joint x b e).card = 3 ∧ (sides 𝔾 (placeOf x e) 0).card + (joint x b e).card = 2 ∧
    (sides 𝔾 (placeOf x e) 1).card + (triples 𝔾 (placeOf x e)).card = 4 + (joint x b e).card := by
  have dis : ∀ i, Disjoint (sides 𝔾 (placeOf x e) i) (joint x b e) := fun i => Finset.disjoint_left.2 fun t h1 h2 => by
    obtain ⟨-, -, v, hv, h⟩ := mem_joint.1 h2
    exact (mem_sides.1 h1).2.1 v hv 2 h
  have c2 : (sides 𝔾 (placeOf x e) 2).card + (joint x b e).card = 3 := by
    rw [← Finset.card_union_of_disjoint (dis 2)]
    refine Eq.trans ?_ F.seven.1
    rw [TwoHighStars.mul_def]
    congr 1; ext t
    rw [Finset.mem_union, F.side2_iff, mem_joint, Finset.mem_filter]
    by_cases h : ∃ v ∈ t, pl v = axis 2
    · have h' : ¬∀ v ∈ t, pl v ≠ axis 2 := fun k => by obtain ⟨v, hv, h⟩ := h; exact k v hv h
      tauto
    · have h' : ∀ v ∈ t, pl v ≠ axis 2 := fun v hv k => h ⟨v, hv, k⟩
      tauto
  have c0 : (sides 𝔾 (placeOf x e) 0).card + (joint x b e).card = 2 := by
    rw [← Finset.card_union_of_disjoint (dis 0)]
    refine Eq.trans ?_ F.few.two_eq.1
    congr 1; ext t
    rw [Finset.mem_union, F.side0_iff, mem_joint]
    constructor
    · rintro (h | ⟨ht, hb, v, hv, h⟩)
      · exact h.1
      · exact mem_cuts.2 ⟨ht, fun k => F.not_both ht k hb, v, hv, ((F.common v).2 h).1⟩
    · intro h
      by_cases k : ∃ v ∈ t, pl v = axis 2
      · obtain ⟨v, hv, k⟩ := k
        obtain ⟨ht, ha, -⟩ := mem_cuts.1 h
        exact Or.inr ⟨ht, (F.axes_off ht ha hv k).2, v, hv, k⟩
      · exact Or.inl ⟨h, fun v hv k' => k ⟨v, hv, k'⟩⟩
  have cx : (axial 𝔾 (placeOf x e)).card = 4 + (joint x b e).card := by
    have : axial 𝔾 (placeOf x e) = ((bases 𝔾).filter fun t => a ∈ t) ∪ joint x b e := by
      ext t
      rw [axial, Finset.mem_filter, Finset.mem_union, Finset.mem_filter, mem_joint]
      constructor
      · rintro ⟨ht, v, hv, j, hj⟩
        by_cases h : a ∈ t
        · exact Or.inl ⟨ht, h⟩
        · obtain ⟨rfl, hb⟩ := F.axes_off ht h hv hj
          exact Or.inr ⟨ht, hb, v, hv, hj⟩
      · rintro (⟨ht, h⟩ | ⟨ht, -, v, hv, h⟩)
        exacts [⟨ht, a, h, 0, F.pa⟩, ⟨ht, v, hv, 2, h⟩]
    rw [this, Finset.card_union_of_disjoint]
    · congr 1; exact F.few.four
    · exact Finset.disjoint_left.2 fun t h1 h2 => F.not_both (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2 (mem_joint.1 h2).2.1
  have sp := F.P.split
  rw [F.few.sys.thirteen] at sp
  exact ⟨c2, c0, by omega⟩

/-! ### `H` is absent -/

/-- **Case 0**: `A` is absent too.  By the frame lemma there are four interior triples and no sides in the plane 1. -/
theorem case0 (hn : ∀ v, pl v ≠ axis 2) : Case0 𝔾 (placeOf x e) := by
  have q : (joint x b e).card = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun t ht => by
    obtain ⟨-, -, v, -, h⟩ := mem_joint.1 ht; exact hn v h)
  have c := F.counts
  have c4 := TwoHighStars.four_triples F.few.ks F.he ⟨2, hn⟩
  exact ⟨fun v hv => by obtain ⟨-, h, k, -⟩ := F.axis1 hv; exact hn h k, hn, by omega, by omega, by omega, by omega⟩

/-! ### `H` is a ray -/

section Normal
variable {h : V} (ph : placeOf x e h = axis 2)
include ph

lemma ah : (𝔾).Adj h a := ((F.common h).2 ph).1.symm
lemma bh : (𝔾).Adj h b := ((F.common h).2 ph).2.symm

/-- **"If `H` is present then it belongs to a base through `X` or `W`"**, and to no other base. -/
theorem h_base {t : Finset V} (ht : t ∈ bases 𝔾) (hh : h ∈ t) : a ∈ t ∨ b ∈ t := F.touch ht hh (Or.inl ⟨2, ph⟩)

/-- **`r(H) + k(H) = 7`.** -/
theorem h_seven : load 𝔾 h + mul 𝔾 h = 7 := by
  rw [← touched_card F.sq h]
  have e' : touched 𝔾 h = ((bases 𝔾).filter fun t => a ∈ t) ∪ (bases 𝔾).filter fun t => b ∈ t := by
    ext t
    rw [mem_touched, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨ht, y, hy, o⟩
      have := F.touch ht hy ((F.P.axis_adj 2 h ph y).1 o |>.imp (fun ⟨j, _, k⟩ => ⟨j, k⟩) id)
      exact this.imp (fun k => ⟨ht, k⟩) fun k => ⟨ht, k⟩
    · rintro (⟨ht, k⟩ | ⟨ht, k⟩)
      exacts [⟨ht, a, k, F.ah ph⟩, ⟨ht, b, k, F.bh ph⟩]
  rw [e', Finset.card_union_of_disjoint]
  · have h1 : ((bases 𝔾).filter fun t => a ∈ t).card = 4 := F.few.four
    have h2 : ((bases 𝔾).filter fun t => b ∈ t).card = 3 := F.seven.1
    omega
  · exact Finset.disjoint_left.2 fun t h1 h2 => F.not_both (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2

/-- **"… giving the private mates in the table and excluding all further extras at `H`"**: every other neighbour of `H` is private, and in a base with `H`. -/
theorem h_nbr {u : V} (o : (𝔾).Adj h u) (ua : u ≠ a) (ub : u ≠ b) : mul 𝔾 u = 1 ∧ Together 𝔾 h u := by
  have key : ∀ {t}, t ∈ bases 𝔾 → u ∈ t → a ∈ t ∨ b ∈ t := fun ht hu =>
    F.touch ht hu ((F.P.axis_adj 2 h ph u).1 o |>.imp (fun ⟨j, _, k⟩ => ⟨j, k⟩) id)
  have both : ∀ {s t}, s ∈ bases 𝔾 → t ∈ bases 𝔾 → u ∈ s → u ∈ t → a ∈ s → b ∈ t → False := fun hs ht us ut as bt =>
    o.ne (F.P.axis_one 2 h u ph ((F.common u).1 ⟨adj_mem hs as us ua.symm, adj_mem ht bt ut ub.symm⟩))
  constructor
  · refine le_antisymm (Finset.card_le_one.2 fun s hs t ht => ?_) (F.few.sys.one_le u)
    obtain ⟨hs, us⟩ := Finset.mem_filter.1 hs
    obtain ⟨ht, ut⟩ := Finset.mem_filter.1 ht
    rcases key hs us with k | k <;> rcases key ht ut with k' | k'
    exacts [base_eq F.sq hs ht ua us k ut k', (both hs ht us ut k k').elim, (both ht hs ut us k' k).elim, base_eq F.sq hs ht ub us k ut k']
  · obtain ⟨t, ht, ut⟩ := F.few.sys.base_of u
    rcases key ht ut with k | k
    exacts [⟨t, ht, close F.sq ht ut k ua o (F.ah ph), ut⟩, ⟨t, ht, close F.sq ht ut k ub o (F.bh ph), ut⟩]

lemma joint_iff {t : Finset V} : t ∈ joint x b e ↔ t ∈ bases 𝔾 ∧ b ∈ t ∧ h ∈ t := by
  rw [mem_joint]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨v, hv, k⟩ => F.P.axis_one 2 v h k ph ▸ hv, fun k => ⟨h, k, ph⟩⟩

lemma joint_card : (joint x b e).card = if Together 𝔾 h b then 1 else 0 := by
  split_ifs with t
  · obtain ⟨t, ht, h1, h2⟩ := t
    refine Finset.card_eq_one.2 ⟨t, Finset.eq_singleton_iff_unique_mem.2 ⟨(F.joint_iff ph).2 ⟨ht, h2, h1⟩, fun s hs => ?_⟩⟩
    obtain ⟨hs, s1, s2⟩ := (F.joint_iff ph).1 hs
    exact base_eq F.sq hs ht (F.bh ph).ne s2 s1 h1 h2
  · exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun s hs => by
      obtain ⟨hs, s1, s2⟩ := (F.joint_iff ph).1 hs
      exact t ⟨s, hs, s2, s1⟩)

/-- `r(H)` is the number of its bases with `X` plus that with `W`. -/
lemma mul_h : mul 𝔾 h = (if Together 𝔾 h a then 1 else 0) + if Together 𝔾 h b then 1 else 0 := by
  have hb := F.joint_card ph
  have ha : ((bases 𝔾).filter fun t => a ∈ t ∧ h ∈ t).card = if Together 𝔾 h a then 1 else 0 := by
    split_ifs with t
    · obtain ⟨t, ht, h1, h2⟩ := t
      refine Finset.card_eq_one.2 ⟨t, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ht, h2, h1⟩, fun s hs => ?_⟩⟩
      obtain ⟨hs, s1, s2⟩ := Finset.mem_filter.1 hs
      exact base_eq F.sq hs ht (F.ah ph).ne s2 s1 h1 h2
    · exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun s hs => by
        obtain ⟨hs, s1, s2⟩ := Finset.mem_filter.1 hs
        exact t ⟨s, hs, s2, s1⟩)
  rw [← ha, ← hb, ← Finset.card_union_of_disjoint, TwoHighStars.mul_def]
  · congr 1; ext t
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, F.joint_iff ph]
    constructor
    · rintro ⟨ht, hh⟩
      exact (F.h_base ph ht hh).imp (fun k => ⟨ht, k, hh⟩) fun k => ⟨ht, k, hh⟩
    · rintro (⟨ht, -, k⟩ | ⟨ht, -, k⟩) <;> exact ⟨ht, k⟩
  · exact Finset.disjoint_left.2 fun t h1 h2 => F.not_both (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2.1 ((F.joint_iff ph).1 h2).2.1

/-- `A` is a ray if `H` and `X` are mates. -/
lemma exists_axis1 (ha : Together 𝔾 h a) : ∃ c, pl c = axis 1 := by
  obtain ⟨t, ht, h1, h2⟩ := ha
  obtain ⟨w, -, hw⟩ := F.third_axis ht h1 h2 ph F.pa (by decide) (k := 1) (by decide)
  exact ⟨w, hw⟩

/-- `A` is absent if they are not. -/
lemma no_axis1 (ha : ¬Together 𝔾 h a) (v : V) : pl v ≠ axis 1 := fun hv => by
  obtain ⟨-, h', p, t⟩ := F.axis1 hv
  exact ha (F.P.axis_one 2 h' h p ph ▸ t)

/-- The third ray `D` of the base through `H` and `W`. -/
lemma exists_d (hb : Together 𝔾 h b) : ∃ d, {h, b, d} ∈ bases 𝔾 ∧ mul 𝔾 d = 1 := by
  obtain ⟨t, ht, h1, h2⟩ := hb
  obtain ⟨d, hd, dh, db⟩ := third ht h b
  have o := adj_mem ht h1 hd dh.symm
  refine ⟨d, triangle (F.bh ph) o (adj_mem ht h2 hd db.symm), (F.h_nbr ph o ?_ db).1⟩
  rintro rfl
  exact F.not_both ht hd h2

/-! ### Rule B at the base `X, A, H` -/

section Base
variable {c : V} (pc : placeOf x e c = axis 1)
include pc

lemma off_axes {t : Finset V} (_ : t ∈ bases 𝔾) (k : ∀ v ∈ t, v ≠ h ∧ v ≠ a ∧ v ≠ c) {v : V} (hv : v ∈ t) (j : Fin 3) : pl v ≠ axis j := fun hj => by
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl
  exacts [(k v hv).2.1 (F.P.axis_one 0 v a hj F.pa), (k v hv).2.2 (F.P.axis_one 1 v c hj pc), (k v hv).1 (F.P.axis_one 2 v h hj ph)]

/-- The bases of Rule B are interior triples. -/
lemma away_sub {p q r : V} (hm : ∀ v, v = h ∨ v = a ∨ v = c → v = p ∨ v = q ∨ v = r) : TriangleRules.away 𝔾 p q r ⊆ triples 𝔾 (placeOf x e) := fun t ht => by
  obtain ⟨ht, k⟩ := Finset.mem_filter.1 ht
  have ht : t ∈ bases 𝔾 := by rw [bases_clique]; exact ht
  have k' : ∀ v ∈ t, ∀ u, u = h ∨ u = a ∨ u = c → v ≠ u ∧ ¬(𝔾).Adj u v := fun v hv u hu => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := k v hv
    rcases hm u hu with rfl | rfl | rfl
    exacts [⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩]
  refine Finset.mem_filter.2 ⟨ht, fun v hv => ?_⟩
  rcases hp : pl v with j | ⟨j, s⟩ | q'
  · exact absurd hp (F.off_axes ph pc ht (fun v hv => ⟨(k' v hv h (by simp)).1, (k' v hv a (by simp)).1, (k' v hv c (by simp)).1⟩) hv j)
  · exfalso
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl
    exacts [(k' v hv a (by simp)).2 ((F.P.axis_plane F.pa hp).2 rfl), (k' v hv c (by simp)).2 ((F.P.axis_plane pc hp).2 rfl),
      (k' v hv h (by simp)).2 ((F.P.axis_plane ph hp).2 rfl)]
  · exact ⟨q', rfl⟩

/-- "Just one plane 3 normal is used." -/
lemma side_h : (side 𝔾 h c a).Subsingleton := by
  have key : ∀ u ∈ side 𝔾 h c a, u = b := by
    rintro u ⟨o, t, ht, ut, hh, k⟩
    have ht : t ∈ bases 𝔾 := SimpleGraph.mem_cliqueFinset_iff.2 ht
    have := F.touch ht ut ((F.P.axis_adj 2 h ph u).1 o |>.imp (fun ⟨j, _, k⟩ => ⟨j, k⟩) id)
    have bt := this.resolve_left fun h => (k a h).2.1 rfl
    by_contra n
    exact hh (close F.sq ht ut bt n o (F.bh ph))
  exact fun u hu v hv => (key u hu).trans (key v hv).symm

/-- With a base through `H` and `W`, plane 1 "uses just one normal on sides". -/
lemma side_a (hb : Together 𝔾 h b) : (side 𝔾 a h c).Subsingleton := by
  have c0 := F.counts.2.1
  rw [F.joint_card ph, if_pos hb] at c0
  have mem : ∀ u ∈ side 𝔾 a h c, ∃ t ∈ sides 𝔾 (placeOf x e) 0, u ∈ t ∧ (𝔾).Adj a u := by
    rintro u ⟨o, t, ht, ut, ha, k⟩
    have ht : t ∈ bases 𝔾 := SimpleGraph.mem_cliqueFinset_iff.2 ht
    exact ⟨t, F.side0_iff.2 ⟨mem_cuts.2 ⟨ht, ha, u, ut, o⟩, fun v hv k' => (k v hv).1 (F.P.axis_one 2 v h k' ph)⟩, ut, o⟩
  intro u hu v hv
  obtain ⟨s, hs, us, ou⟩ := mem u hu
  obtain ⟨t, ht, vt, ov⟩ := mem v hv
  have := Finset.card_le_one.1 (by omega : (sides 𝔾 (placeOf x e) 0).card ≤ 1) s hs t ht
  subst this
  exact one_horizontal F.few.ks (F.side0_iff.1 hs).1 us vt ou ov

/-- "… if the two plane 2 normals coincide" (plane 1 here). -/
lemma side_c (h2 : (sides 𝔾 (placeOf x e) 1).card ≤ 2) {v : V} {s : Bool} (hs : pl v = plane 1 s) (hv : 2 ≤ mul 𝔾 v) : (side 𝔾 c h a).Subsingleton := by
  have eq : (bases 𝔾).filter (fun t => v ∈ t) = sides 𝔾 (placeOf x e) 1 :=
    Finset.eq_of_subset_of_card_le (fun t ht => F.side1_of (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2 hs) (h2.trans hv)
  have key : ∀ u ∈ side 𝔾 c h a, u = v := by
    rintro u ⟨o, t, ht, ut, hc, k⟩
    have ht : t ∈ bases 𝔾 := SimpleGraph.mem_cliqueFinset_iff.2 ht
    have no : ∀ w ∈ t, ∀ j, pl w ≠ axis j := fun w hw => F.off_axes ph pc ht (fun w hw => ⟨(k w hw).1, (k w hw).2.1, fun e => hc (e ▸ hw)⟩) hw
    rcases (F.P.axis_adj 1 c pc u).1 o with ⟨j, -, hj⟩ | ⟨s', hs'⟩
    · exact absurd hj (no u ut j)
    · have := F.side1_of ht ut hs'
      rw [← eq] at this
      by_contra n
      exact hc (close F.sq ht ut (Finset.mem_filter.1 this).2 n o ((F.P.axis_plane pc hs).2 rfl))
  exact fun u hu w hw => (key u hu).trans (key w hw).symm

lemma tri : (𝔾).Adj h c ∧ (𝔾).Adj h a ∧ (𝔾).Adj c a :=
  ⟨(F.P.axis_axis ph pc).2 (by decide), F.ah ph, (F.P.axis_axis pc F.pa).2 (by decide)⟩

omit ph pc in
lemma ruleB {p q r : V} (h1 : (𝔾).Adj p q) (h2 : (𝔾).Adj p r) (h3 : (𝔾).Adj q r) :
    ((side 𝔾 p q r).Subsingleton → 2 ≤ (TriangleRules.away 𝔾 p q r).card) ∧
    ((side 𝔾 p q r).Subsingleton → (side 𝔾 q p r).Subsingleton → 3 ≤ (TriangleRules.away 𝔾 p q r).card) :=
  (ruleBCount 𝔾 x F.few.ks.embedding (fun _ _ hab h => ⟨hab.symm, h⟩) F.few.ks.uncol p q r h1 h2 h3).2

/-- **"The private ray `A` needs an extra neighbour by criticality.  Such neighbours give the sides of plane 2"** (plane 1 here). -/
theorem one_side1 : 1 ≤ (sides 𝔾 (placeOf x e) 1).card := by
  obtain ⟨m, h', ph', tA⟩ := F.axis1 pc
  obtain rfl := F.P.axis_one 2 h' h ph' ph
  obtain ⟨w, o, hw⟩ := private_extra F.few.sys.critical F.few.ks m
  obtain ⟨t, ht, wt⟩ := F.few.sys.base_of w
  obtain ⟨s, hs, s1, s2⟩ := tA
  have cs : c ∈ s := close F.sq hs s1 s2 (F.ah ph).ne (F.tri ph pc).1.symm (F.tri ph pc).2.2
  rcases (F.P.axis_adj 1 c pc w).1 o with ⟨j, hj, h1⟩ | ⟨s', h1⟩
  · exfalso
    have : j = 0 ∨ j = 2 := by clear * - hj; revert j; decide
    rcases this with rfl | rfl
    exacts [hw ⟨s, hs, cs, F.P.axis_one 0 w a h1 F.pa ▸ s2⟩, hw ⟨s, hs, cs, F.P.axis_one 2 w h' h1 ph ▸ s1⟩]
  · exact Finset.card_pos.2 ⟨t, F.side1_of ht wt h1⟩

/-- **Case 1.** -/
theorem case1 (hb : ¬Together 𝔾 h b) : Case1 𝔾 (placeOf x e) := by
  obtain ⟨m, h', ph', tA⟩ := F.axis1 pc
  obtain rfl := F.P.axis_one 2 h' h ph' ph
  have mh := F.mul_h ph
  rw [if_pos tA, if_neg hb] at mh
  obtain ⟨c2, c0, c1⟩ := F.counts
  rw [F.joint_card ph, if_neg hb] at c2 c0 c1
  obtain ⟨o1, o2, o3⟩ := F.tri ph pc
  have g2 := ((F.ruleB o1 o2 o3).1 (F.side_h ph pc)).trans (Finset.card_le_card (F.away_sub ph pc (by tauto)))
  have s1 := F.one_side1 ph pc
  refine ⟨⟨c, h', pc, ph, m, mh⟩, ?_⟩
  by_cases k : (sides 𝔾 (placeOf x e) 1).card = 1
  · left; exact ⟨by omega, by omega, by omega, by omega⟩
  · right
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun v s hs => ?_⟩
    have := F.few.sys.one_le v
    by_contra n
    have g3 := ((F.ruleB o1 o2 o3).2 (F.side_h ph pc) (F.side_c ph pc (by omega) hs (by omega))).trans (Finset.card_le_card (F.away_sub ph pc (by tauto)))
    omega

/-- **Case 2.** -/
theorem case2 (hb : Together 𝔾 h b) : Case2 𝔾 (placeOf x e) b := by
  obtain ⟨m, h', ph', tA⟩ := F.axis1 pc
  obtain rfl := F.P.axis_one 2 h' h ph' ph
  have mh := F.mul_h ph
  rw [if_pos tA, if_pos hb] at mh
  obtain ⟨c2, c0, c1⟩ := F.counts
  rw [F.joint_card ph, if_pos hb] at c2 c0 c1
  obtain ⟨o1, o2, o3⟩ := F.tri ph pc
  have sh : (side 𝔾 h' a c).Subsingleton := by
    have : side 𝔾 h' a c = side 𝔾 h' c a := by
      unfold side; ext u
      exact and_congr_right fun _ => exists_congr fun t => by
        refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun v _ => ?_
        tauto
    rw [this]; exact F.side_h ph pc
  have g3 := ((F.ruleB o2 o1 o3.symm).2 sh (F.side_a ph pc hb)).trans (Finset.card_le_card (F.away_sub ph pc (by tauto)))
  have s1 := F.one_side1 ph pc
  obtain ⟨d, hd, md⟩ := F.exists_d ph hb
  refine ⟨⟨c, h', d, pc, ph, hd, m, mh, md⟩, ?_⟩
  by_cases k : (sides 𝔾 (placeOf x e) 1).card = 1
  · left; exact ⟨by omega, by omega, by omega, by omega⟩
  · right; exact ⟨by omega, by omega, by omega, by omega⟩

end Base

/-- **Case 3**, with the frame lemma for the unlisted frame. -/
theorem case3 (ha : ¬Together 𝔾 h a) : Case3 𝔾 (placeOf x e) b := by
  have na := F.no_axis1 ph ha
  have hb : Together 𝔾 h b := by
    obtain ⟨t, ht, k⟩ := F.few.sys.base_of h
    exact ((F.h_base ph ht k).imp (fun q => ha ⟨t, ht, k, q⟩) fun q => ⟨t, ht, k, q⟩).resolve_left id
  have mh := F.mul_h ph
  rw [if_neg ha, if_pos hb] at mh
  obtain ⟨c2, c0, c1⟩ := F.counts
  rw [F.joint_card ph, if_pos hb] at c2 c0 c1
  have c4 := TwoHighStars.four_triples F.few.ks F.he ⟨1, na⟩
  obtain ⟨d, hd, md⟩ := F.exists_d ph hb
  refine ⟨na, ⟨h, d, ph, hd, mh, md⟩, ?_⟩
  by_cases k : (sides 𝔾 (placeOf x e) 1).card = 0
  · left; exact ⟨by omega, by omega, by omega, by omega⟩
  · right; exact ⟨by omega, by omega, by omega, by omega⟩

end Normal

/-- **"The cases are exhaustive."** -/
theorem cases : Case0 𝔾 (placeOf x e) ∨ Case1 𝔾 (placeOf x e) ∨ Case2 𝔾 (placeOf x e) b ∨ Case3 𝔾 (placeOf x e) b := by
  by_cases hn : ∃ h, pl h = axis 2
  · obtain ⟨h, ph⟩ := hn
    by_cases ha : Together 𝔾 h a
    · obtain ⟨c, pc⟩ := F.exists_axis1 ph ha
      by_cases hb : Together 𝔾 h b
      exacts [Or.inr (Or.inr (Or.inl (F.case2 ph pc hb))), Or.inr (Or.inl (F.case1 ph pc hb))]
    · exact Or.inr (Or.inr (Or.inr (F.case3 ph ha)))
  · push Not at hn
    exact Or.inl (F.case0 hn)

end Fr
end ThreeCuts
