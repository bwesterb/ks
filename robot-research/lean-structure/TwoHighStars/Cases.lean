import TwoHighStars.Pair

/-!
# The four cases (math-model 056v, sections 2 and 3)

`Fr x a b e`: the frame of a pair of high rays `a`, `b` for the order `(a, b)`: `a` is the axis 0, `b` lies in the plane 2.  The names of the text:
`x = a`, `y = b`, and `h` is a ray on the axis 2, if there is one.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open SevenApart30
open TwoThreefold CommonMate

namespace TwoHighStars

open Place

/-- Disjoint conditions: the numbers of members of `T` add up to at most `|T|`. -/
lemma count_le {α : Type} {n : ℕ} (T : Finset α) (Q : Fin n → α → Prop) (h : ∀ t ∈ T, ∀ i j, i < j → Q i t → Q j t → False) :
    ∑ i, (T.filter (Q i)).card ≤ T.card := by
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card fun t ht => by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 ht; exact (Finset.mem_filter.1 hi).1
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨ht, h1⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, h2⟩ := Finset.mem_filter.1 h2
    rcases lt_or_gt_of_ne hij with q | q
    exacts [h t ht i j q h1 h2, h t ht j i q h2 h1]

lemma cross_swap' (p q : E) : TriangleRules.cross q p = -TriangleRules.cross p q := by
  ext i
  fin_cases i <;> simp [TriangleRules.cross] <;> ring

variable {V : Type} [Fintype V] {x : V → E} {a b : V} {e : Fin 3 → E}

local notation "𝔾" => orthGraph x

/-- The frame of the pair `(a, b)`. -/
structure Fr (x : V → E) (a b : V) (e : Fin 3 → E) : Prop where
  pair : Pair x a b
  he : Orthonormal ℝ e
  pa : placeOf x e a = axis 0
  pb : ∃ s, placeOf x e b = plane 2 s
  nrm : ∃ r : ℝ, r ≠ 0 ∧ e 2 = r • TriangleRules.cross (x a) (x b)

theorem exists_fr (S : Pair x a b) : ∃ e, Fr x a b e := by
  obtain ⟨e, h1, h2, h3, h4⟩ := S.exists_frame; exact ⟨e, S, h1, h2, h3, h4⟩

lemma adj_mem {t : Finset V} (ht : t ∈ bases 𝔾) {u v : V} (hu : u ∈ t) (hv : v ∈ t) (h : u ≠ v) : (𝔾).Adj u v := (mem_bases.1 ht).1 u hu v hv h

namespace Fr
variable (F : Fr x a b e)
include F

local notation "pl" => placeOf x e

lemma P : Geo 𝔾 (placeOf x e) (logOf x e) := geo F.pair.ks F.he

lemma sq : TwoThreefold.NoSquare 𝔾 := F.pair.sq

lemma not_both {t : Finset V} (ht : t ∈ bases 𝔾) (h1 : a ∈ t) (h2 : b ∈ t) : False := F.pair.apart (adj_mem ht h1 h2 F.pair.ne)

lemma base_of (v : V) : ∃ t ∈ bases 𝔾, v ∈ t := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (F.pair.one_le v); exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩

/-- The common neighbours of the high rays are on the axis 2. -/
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

/-- A neighbour of the axis `i` is no interior ray. -/
lemma not_inner {i : Fin 3} {u v : V} (pu : pl u = axis i) (h : (𝔾).Adj u v) (q : Fin 4) : pl v ≠ inner q := fun hv => F.P.axis_inner pu hv h

lemma three_ax : ((bases 𝔾).filter fun t => a ∈ t).card = 3 := F.pair.ma
lemma three_b : ((bases 𝔾).filter fun t => b ∈ t).card = 3 := F.pair.mb

/-- A base with `b` and without the common normal has no axis: it is a side of label 2. -/
lemma side_b {t : Finset V} (ht : t ∈ bases 𝔾) (hb : b ∈ t) (hh : ∀ v ∈ t, pl v ≠ axis 2) : t ∈ sides 𝔾 (placeOf x e) 2 := by
  obtain ⟨s, pb⟩ := F.pb
  refine Finset.mem_filter.2 ⟨ht, fun v hv j hj => ?_, b, hb, s, pb⟩
  by_cases h2 : j = 2
  · exact hh v hv (h2 ▸ hj)
  · have vb : v ≠ b := by rintro rfl; rw [pb] at hj; cases hj
    exact h2 ((F.P.axis_plane hj pb).1 (adj_mem ht hv hb vb))

/-- A base without an axis that contains a neighbour of the axis `i` is a side of label `i`. -/
lemma side_of {t : Finset V} (ht : t ∈ bases 𝔾) (hn : ∀ v ∈ t, ∀ j, pl v ≠ axis j) {i : Fin 3} {u v : V} (pu : pl u = axis i) (hv : v ∈ t)
    (o : (𝔾).Adj u v) : t ∈ sides 𝔾 (placeOf x e) i := by
  refine Finset.mem_filter.2 ⟨ht, hn, v, hv, ?_⟩
  rcases (F.P.axis_adj i u pu v).1 o with ⟨j, -, h⟩ | h
  exacts [absurd h (hn v hv j), h]

/-- The rays at a right angle to the third axis. -/
lemma flat {v : V} (h : pl v = axis 1 ∨ pl v = axis 0 ∨ ∃ s, pl v = plane 2 s) : ⟪TriangleRules.cross (x a) (x b), x v⟫_ℝ = 0 := by
  have P := full_placed F.pair.ks F.he
  have o : (orthGraph (Full x e)).Adj (ax x e 2) (Sum.inl v) := by
    refine (P.axis_adj 2 _).2 ?_
    rcases h with h | h | h
    · exact Or.inl ⟨1, by decide, (inl_ax F.pair.ks F.he 1 v).1 h⟩
    · exact Or.inl ⟨0, by decide, (inl_ax F.pair.ks F.he 0 v).1 h⟩
    · exact Or.inr h
  have := (adj_axis (ks_rays (full_ks F.pair.ks F.he)) ax_line 2 _).1 o
  obtain ⟨r, r0, hr⟩ := F.nrm
  rw [hr, real_inner_smul_left] at this
  exact (mul_eq_zero.1 this).resolve_left r0

lemma flat_not_inner {v : V} (h : ⟪TriangleRules.cross (x a) (x b), x v⟫_ℝ = 0) (q : Fin 4) : pl v ≠ inner q := by
  intro hv
  have P := full_placed F.pair.ks F.he
  obtain ⟨r, -, hr⟩ := F.nrm
  have o : (orthGraph (Full x e)).Adj (ax x e 2) (Sum.inl v) := by
    refine (adj_axis (ks_rays (full_ks F.pair.ks F.he)) ax_line 2 _).2 ?_
    change ⟪e 2, x v⟫_ℝ = 0
    rw [hr, real_inner_smul_left, h, mul_zero]
  rcases (P.axis_adj 2 _).1 o with ⟨j, -, h⟩ | ⟨s, h⟩
  · have := (inl_ax F.pair.ks F.he j v).2 h
    rw [hv] at this; cases this
  · have h : pl v = plane 2 s := h
    rw [hv] at h; cases h

/-! ### Case A: the common normal is absent -/

section NoNormal
variable (hn : ∀ v, placeOf x e v ≠ axis 2)
include hn

/-- Section 2, A: **a base away from both stars with a ray of `span (a, b)` contains a neighbour of `a`.** -/
lemma hit {t : Finset V} (ht : t ∈ bases 𝔾) (at' : a ∉ t) (bt : b ∉ t) {w : V} (hw : w ∈ t)
    (fw : ⟪TriangleRules.cross (x a) (x b), x w⟫_ℝ = 0) : ∃ u ∈ t, (𝔾).Adj a u := by
  by_contra hno
  push Not at hno
  have hc : ∀ v, ¬((𝔾).Adj a v ∧ (𝔾).Adj b v) := fun v h => hn v ((F.common v).1 h)
  have k := F.pair.load_two_of hc
  rw [load_eq F.sq, touched, Finset.filter_filter] at k
  have c4 := four_triples F.pair.ks F.he ⟨2, hn⟩
  let Q : Fin 5 → Finset V → Prop := ![fun s => a ∈ s, fun s => b ∈ s, fun s => ∀ v ∈ s, ∃ q, pl v = inner q,
    fun s => (∃ y ∈ s, (𝔾).Adj a y) ∧ a ∉ s, fun s => s = t]
  have := count_le (bases 𝔾) Q (by
    intro s hs i j hij h1 h2
    have e1 : a ∈ s → b ∈ s → False := F.not_both hs
    have e2 : ∀ v ∈ s, (pl v = axis 0 ∨ (∃ s, pl v = plane 2 s) ∨ (𝔾).Adj a v ∨ v = w) → (∀ v ∈ s, ∃ q, pl v = inner q) → False := by
      intro v hv h h'
      obtain ⟨q, hq⟩ := h' v hv
      rcases h with h | ⟨s, h⟩ | h | rfl
      · rw [h] at hq; cases hq
      · rw [h] at hq; cases hq
      · exact F.not_inner F.pa h q hq
      · exact F.flat_not_inner fw q hq
    have e3 : b ∈ s → (∃ y ∈ s, (𝔾).Adj a y) → False := by
      rintro h ⟨y, hy, o⟩
      have : b ≠ y := by rintro rfl; exact F.pair.apart o
      exact hc y ⟨o, adj_mem hs h hy this⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact e1 h1 h2
      | exact e2 a h1 (Or.inl F.pa) h2
      | exact h2.2 h1
      | exact at' (h2 ▸ h1)
      | exact e2 b h1 (Or.inr (Or.inl F.pb)) h2
      | exact e3 h1 h2.1
      | exact bt (h2 ▸ h1)
      | (obtain ⟨y, hy, o⟩ := h2.1; exact e2 y hy (Or.inr (Or.inr (Or.inl o))) h1)
      | exact e2 w (by rw [show s = t from h2]; exact hw) (Or.inr (Or.inr (Or.inr rfl))) h1
      | (obtain ⟨y, hy, o⟩ := h1.1; exact hno y (by rw [← show s = t from h2]; exact hy) o))
  rw [F.pair.twelve.twelve, Fin.sum_univ_five] at this
  have c1 : ((bases 𝔾).filter (Q 0)).card = 3 := by convert F.three_ax; exact Iff.rfl
  have c2 : ((bases 𝔾).filter (Q 1)).card = 3 := by convert F.three_b; exact Iff.rfl
  have c3 : 4 ≤ ((bases 𝔾).filter (Q 2)).card := by unfold triples at c4; convert c4; exact Iff.rfl
  have c4 : ((bases 𝔾).filter (Q 3)).card = 2 := by convert k; exact Iff.rfl
  have c5 : ((bases 𝔾).filter (Q 4)).card = 1 := by
    exact Finset.card_eq_one.2 ⟨t, by
      ext s; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ ht, h⟩⟩⟩
  omega

/-- **`a` of the text is absent** (the direction of `span (x, y)` at a right angle to `x`); the argument uses the frames of both orders. -/
lemma no_a_of {e' : Fin 3 → E} (F' : Fr x b a e') (v : V) : pl v ≠ axis 1 := by
  intro hv
  obtain ⟨s, pb⟩ := F.pb
  have hc : ∀ v, ¬((𝔾).Adj a v ∧ (𝔾).Adj b v) := fun v h => hn v ((F.common v).1 h)
  obtain ⟨t, ht, vt⟩ := F.base_of v
  have at' : a ∉ t := fun h => by
    obtain ⟨w, -, hw⟩ := F.third_axis ht h vt F.pa hv (by decide) (k := 2) (by decide); exact hn w hw
  have nvb : ¬(𝔾).Adj v b := fun o => absurd ((F.P.axis_plane hv pb).1 o) (by decide)
  have bt : b ∉ t := fun h => nvb (adj_mem ht vt h (by rintro rfl; rw [pb] at hv; cases hv))
  obtain ⟨u, hu, o⟩ := F'.hit (fun w hw => hc w ((F'.common w).2 hw).symm) ht bt at' vt (by
    rw [cross_swap', inner_neg_left, F.flat (Or.inl hv), neg_zero])
  have uv : v ≠ u := by rintro rfl; exact nvb o.symm
  rcases (F.P.axis_adj 1 v hv u).1 (adj_mem ht vt hu uv) with ⟨j, hj, h⟩ | ⟨s', h⟩
  · have : j = 0 ∨ j = 2 := by clear * - hj; revert j; decide
    rcases this with rfl | rfl
    · exact at' (F.P.axis_one 0 u a h F.pa ▸ hu)
    · exact hn u h
  · exact absurd (F.P.plane_adj b u 2 1 s s' o pb h).1 (by decide)

/-- **Case A.** -/
theorem caseA {e' : Fin 3 → E} (F' : Fr x b a e') (hm : sharedMates 𝔾 b ≤ sharedMates 𝔾 a) : CaseA 𝔾 (placeOf x e) a b := by
  have na := F.no_a_of hn F'
  have hc : ∀ v, ¬((𝔾).Adj a v ∧ (𝔾).Adj b v) := fun v h => hn v ((F.common v).1 h)
  have k := F.pair.load_two_of hc
  have k' := F'.pair.load_two_of fun v h => hc v h.symm
  have c4 := four_triples F.pair.ks F.he ⟨2, hn⟩
  have sp := F.P.split
  rw [F.pair.twelve.twelve] at sp
  have ax0 : ∀ {v : V} {j : Fin 3}, pl v = axis j → v = a := fun {v j} h => by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl
    exacts [F.P.axis_one 0 v a h F.pa, absurd h (na v), absurd h (hn v)]
  have c1 : (axial 𝔾 (placeOf x e)).card = 3 := by
    rw [← F.three_ax]; unfold axial
    congr 1; refine Finset.filter_congr fun t _ => ⟨fun ⟨v, hv, j, hj⟩ => ax0 hj ▸ hv, fun h => ⟨a, h, 0, F.pa⟩⟩
  have c2 : 3 ≤ (sides 𝔾 (placeOf x e) 2).card := by
    refine F.three_b.ge.trans (Finset.card_le_card fun t ht => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact F.side_b h1 h2 fun v _ => hn v
  have c0 : 2 ≤ (sides 𝔾 (placeOf x e) 0).card := by
    exact k.ge.trans (load_le F.sq fun t ht h1 ⟨w, hw, o⟩ => F.side_of ht (fun v hv j hj => h1 (ax0 hj ▸ hv)) F.pa hw o)
  exact ⟨na, hn, by omega, ⟨k, k'⟩, hm⟩

end NoNormal

/-! ### The common normal `h` is a ray -/

section Normal
variable {h : V} (ph : placeOf x e h = axis 2)
include ph

lemma ah : (𝔾).Adj h a := ((F.common h).2 ph).1.symm
lemma bh : (𝔾).Adj h b := ((F.common h).2 ph).2.symm

lemma h_ne : h ≠ a ∧ h ≠ b := ⟨(F.ah ph).ne, (F.bh ph).ne⟩

/-- `h` is in a base with `a` iff the axis 1 is a ray. -/
lemma together_iff : Together 𝔾 h a ↔ ∃ v, pl v = axis 1 := by
  constructor
  · rintro ⟨t, ht, h1, h2⟩
    obtain ⟨w, -, hw⟩ := F.third_axis ht h1 h2 ph F.pa (by decide) (k := 1) (by decide)
    exact ⟨w, hw⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, triangle (F.ah ph) ((F.P.axis_axis ph hv).2 (by decide)) ((F.P.axis_axis F.pa hv).2 (by decide)), by simp, by simp⟩

/-- `k(h)` counts at least the two high rays. -/
lemma cost_le : cost 𝔾 h a + cost 𝔾 h b ≤ load 𝔾 h := by
  have := cost_sum_le (G := 𝔾) (v := h) (S := {a, b}) (by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl; exacts [F.ah ph, F.bh ph])
  rwa [Finset.sum_pair F.pair.ne] at this

/-- Without the axis 1 the axes are `a` and `h`. -/
lemma axes_of (na : ∀ v, pl v ≠ axis 1) {v : V} {j : Fin 3} (hv : pl v = axis j) : v = a ∨ v = h := by
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl
  exacts [Or.inl (F.P.axis_one 0 v a hv F.pa), absurd hv (na v), Or.inr (F.P.axis_one 2 v h hv ph)]

/-- Without the axis 1 the stars of `a` and `h` are disjoint. -/
lemma axial_of (na : ∀ v, pl v ≠ axis 1) : (axial 𝔾 (placeOf x e)).card = 3 + mul 𝔾 h := by
  have hn : ¬Together 𝔾 h a := fun t => by obtain ⟨v, hv⟩ := (F.together_iff ph).1 t; exact na v hv
  rw [← F.three_ax, mul_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext t
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, axial, Finset.mem_filter]
    constructor
    · rintro ⟨h1, v, hv, j, hj⟩
      rcases F.axes_of ph na hj with rfl | rfl
      exacts [Or.inl ⟨h1, hv⟩, Or.inr ⟨h1, hv⟩]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [⟨h1, a, h2, 0, F.pa⟩, ⟨h1, h, h2, 2, ph⟩]
  · rw [Finset.disjoint_left]
    intro t h1 h2
    exact hn ⟨t, (Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).2, (Finset.mem_filter.1 h1).2⟩

/-- Without the axis 1: `k(a) ≤ r(h) + s₁` (text), sides of label 0 here. -/
lemma load_a_le (na : ∀ v, pl v ≠ axis 1) : load 𝔾 a ≤ mul 𝔾 h + (sides 𝔾 (placeOf x e) 0).card := by
  rw [mul_def]
  refine (load_le F.sq (S := (bases 𝔾).filter (fun t => h ∈ t) ∪ sides 𝔾 (placeOf x e) 0) fun t ht h1 ⟨w, hw, o⟩ => ?_).trans
    (Finset.card_union_le _ _)
  by_cases hh : h ∈ t
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, hh⟩)
  · refine Finset.mem_union_right _ (F.side_of ht (fun v hv j hj => ?_) F.pa hw o)
    rcases F.axes_of ph na hj with rfl | rfl
    exacts [h1 hv, hh hv]

/-- The sides of label 2 at `b`. -/
lemma sides_b_ge : cost 𝔾 h b ≤ (sides 𝔾 (placeOf x e) 2).card := by
  rw [cost_eq F.sq (F.bh ph)]
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
  exact F.side_b h1 h2 fun v hv hj => h3 (F.P.axis_one 2 v h hj ph ▸ hv)

lemma extra_of {v : V} (o : (𝔾).Adj h v) (hn : ¬Together 𝔾 h v) : Extra 𝔾 v h := ⟨o.symm, fun t => hn (together_symm t)⟩

/-- **Case B.** -/
theorem caseB (ha : ¬Together 𝔾 h a) (hb : ¬Together 𝔾 h b) (hm : sharedMates 𝔾 b ≤ sharedMates 𝔾 a) : CaseB 𝔾 (placeOf x e) a b := by
  have na : ∀ v, pl v ≠ axis 1 := fun v hv => ha ((F.together_iff ph).2 ⟨v, hv⟩)
  have c := F.cost_le ph
  rw [cost_extra ha, cost_extra hb, F.pair.ma, F.pair.mb] at c
  have l1 := F.pair.load1 h
  have r1 := F.pair.one_le h
  have la := F.pair.load2 (F.extra_of ph (F.ah ph) ha)
  have lb := F.pair.load2 (F.extra_of ph (F.bh ph) hb)
  have ga := (F.pair.high F.pair.ma).trans (load_ge F.pair.one_le a)
  have gb := (F.pair.high F.pair.mb).trans (load_ge F.pair.one_le b)
  have c4 := four_triples F.pair.ks F.he ⟨1, na⟩
  have sp := F.P.split
  have ax := F.axial_of ph na
  have s0 := F.load_a_le ph na
  have s2 := F.sides_b_ge ph
  rw [cost_extra hb, F.pair.mb] at s2
  rw [F.pair.twelve.twelve] at sp
  exact ⟨na, ⟨h, ph, by omega, ha, hb⟩, by omega, by omega, hm⟩

/-- **Case C.** -/
theorem caseC (ha : ¬Together 𝔾 h a) (hb : Together 𝔾 h b) : CaseC 𝔾 (placeOf x e) a b := by
  have na : ∀ v, pl v ≠ axis 1 := fun v hv => ha ((F.together_iff ph).2 ⟨v, hv⟩)
  have c := F.cost_le ph
  rw [cost_extra ha, cost_mate hb, F.pair.ma, F.pair.mb] at c
  have l1 := F.pair.load1 h
  have r1 := F.pair.one_le h
  have ex := F.extra_of ph (F.ah ph) ha
  have ga := (Nat.add_le_add_right (F.pair.high F.pair.ma) _).trans (load_ge_extra F.pair.one_le ex)
  have c4 := four_triples F.pair.ks F.he ⟨1, na⟩
  have sp := F.P.split
  have ax := F.axial_of ph na
  have s0 := F.load_a_le ph na
  have s2 := F.sides_b_ge ph
  rw [cost_mate hb, F.pair.mb] at s2
  rw [F.pair.twelve.twelve] at sp
  refine ⟨na, h, ph, hb, ha, ?_, ?_⟩
  · -- the limit of section 4 for `k(y)`
    obtain ⟨t, ht, h1, h2⟩ := hb
    obtain ⟨w, hw, w1, w2⟩ := third ht h b
    have e' : ({b, h, w} : Finset V) = t := by
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [(mem_bases.1 ht).2, Finset.card_eq_three.2 ⟨b, h, w, (F.bh ph).ne', w2.symm, w1.symm, rfl⟩]
    have act : Act 𝔾 b a := ⟨F.pair.ne, fun o => F.pair.apart o.symm⟩
    have hB : ({b, h, w} : Finset V) ∈ bases 𝔾 := by rw [e']; exact ht
    have le := (twelve_example F.pair.ks F.pair.twelve.twelve act F.pair.mb F.pair.ma hB ex).1
    by_cases l3 : load 𝔾 b = 3
    · right
      refine ⟨l3, ?_⟩
      obtain ⟨-, -, u, u1, u2, -⟩ := twelve_example_private F.pair.ks F.pair.twelve.order F.pair.twelve.twelve act F.pair.mb F.pair.ma hB ex l3
      exact Finset.one_lt_card.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, u2⟩, a,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, F.ah ph, ha⟩, u1⟩
    · left; omega
  · have : mul 𝔾 h = 1 ∨ mul 𝔾 h = 2 := by omega
    rcases this with r | r
    · right; omega
    · left; omega

/-- **Case D**: `c` is a ray on the axis 1 in one base only. -/
theorem caseD (ha : Together 𝔾 h a) (hb : Together 𝔾 h b) {c : V} (pc : pl c = axis 1) (hc : mul 𝔾 c = 1) : CaseD 𝔾 (placeOf x e) a b := by
  have ac : (𝔾).Adj a c := (F.P.axis_axis F.pa pc).2 (by decide)
  have hc' : (𝔾).Adj h c := (F.P.axis_axis ph pc).2 (by decide)
  have hA := triangle (F.ah ph) hc' ac
  set A : Finset V := {h, a, c} with eA
  have hhA : h ∈ A := by simp [eA]
  have haA : a ∈ A := by simp [eA]
  have hcA : c ∈ A := by simp [eA]
  obtain ⟨B, hB, hhB, hbB⟩ := hb
  have aB : a ∉ B := fun q => F.not_both hB q hbB
  have bA : b ∉ A := fun q => F.not_both hA haA q
  have AB : A ≠ B := by rintro q; exact aB (q ▸ haA)
  have cbase : ∀ {t}, t ∈ bases 𝔾 → c ∈ t → t = A := fun ht q => base_private hc ht hA q hcA
  -- `r(h) = 2`: the bases of `h` are `A` and `B`
  have mh : mul 𝔾 h = 2 := by
    refine le_antisymm (F.pair.others h (F.h_ne ph).1 (F.h_ne ph).2).2 ?_
    exact Finset.one_lt_card.2 ⟨A, Finset.mem_filter.2 ⟨hA, hhA⟩, B, Finset.mem_filter.2 ⟨hB, hhB⟩, AB⟩
  have hbase : ∀ {t}, t ∈ bases 𝔾 → h ∈ t → t = A ∨ t = B := fun {t} ht q => by
    have e' : (bases 𝔾).filter (fun t => h ∈ t) = {A, B} := by
      refine (Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        exacts [Finset.mem_filter.2 ⟨hA, hhA⟩, Finset.mem_filter.2 ⟨hB, hhB⟩]
      · rw [Finset.card_pair AB]; exact mh.le
    have : t ∈ (bases 𝔾).filter fun t => h ∈ t := Finset.mem_filter.2 ⟨ht, q⟩
    rw [e'] at this; simpa using this
  have axes : ∀ {v j}, pl v = axis j → v = a ∨ v = c ∨ v = h := fun {v j} hv => by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl
    exacts [Or.inl (F.P.axis_one 0 v a hv F.pa), Or.inr (Or.inl (F.P.axis_one 1 v c hv pc)), Or.inr (Or.inr (F.P.axis_one 2 v h hv ph))]
  -- a base without `a`, other than `B`, has no axis
  have noax : ∀ {t}, t ∈ bases 𝔾 → a ∉ t → t ≠ B → ∀ v ∈ t, ∀ j, pl v ≠ axis j := fun {t} ht h1 h2 v hv j hj => by
    rcases axes hj with rfl | rfl | rfl
    · exact h1 hv
    · exact h1 (cbase ht hv ▸ haA)
    · rcases hbase ht hv with q | q
      exacts [h1 (q ▸ haA), h2 q]
  have cax : (axial 𝔾 (placeOf x e)).card = 4 := by
    have : axial 𝔾 (placeOf x e) = insert B ((bases 𝔾).filter fun t => a ∈ t) := by
      ext t
      rw [axial, Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨ht, v, hv, j, hj⟩
        by_contra hno
        push Not at hno
        exact noax ht (fun q => hno.2 ht q) hno.1 v hv j hj
      · rintro (rfl | ⟨ht, q⟩)
        exacts [⟨hB, h, hhB, 2, ph⟩, ⟨ht, a, q, 0, F.pa⟩]
    rw [this, Finset.card_insert_of_notMem (show B ∉ (bases 𝔾).filter fun t => a ∈ t from fun q => aB (Finset.mem_filter.1 q).2), F.three_ax]
  have sp := F.P.split
  rw [F.pair.twelve.twelve, cax] at sp
  have s2 := F.sides_b_ge ph
  rw [cost_mate ⟨B, hB, hhB, hbB⟩, F.pair.mb] at s2
  have l1 := F.pair.load1 h
  have side_no : ∀ {t i}, t ∈ sides 𝔾 (placeOf x e) i → t ∈ bases 𝔾 ∧ (∀ v ∈ t, ∀ j, pl v ≠ axis j) ∧ ∃ v ∈ t, ∃ s, pl v = plane i s :=
    fun q => Finset.mem_filter.1 q
  have sideB : ∀ {i}, B ∉ sides 𝔾 (placeOf x e) i := fun {i} q => (side_no q).2.1 h hhB 2 ph
  have sideA : ∀ {i t}, t ∈ sides 𝔾 (placeOf x e) i → a ∉ t := fun {i t} q q' => (side_no q).2.1 a q' 0 F.pa
  -- `s₃ ≤ 3`
  have s2' : (sides 𝔾 (placeOf x e) 2).card ≤ 3 := by
    have c2 := cost_eq F.sq (F.ah ph)
    rw [cost_mate ha, F.pair.ma] at c2
    have := le_load F.sq (v := h) (S := ((bases 𝔾).filter fun t => a ∈ t ∧ h ∉ t) ∪ sides 𝔾 (placeOf x e) 2) fun t ht => by
      rcases Finset.mem_union.1 ht with q | q
      · obtain ⟨q1, q2, q3⟩ := Finset.mem_filter.1 q
        exact ⟨q1, q3, a, q2, F.ah ph⟩
      · obtain ⟨q1, q2, v, q3, s, q4⟩ := side_no q
        exact ⟨q1, fun q' => q2 h q' 2 ph, v, q3, (F.P.axis_plane ph q4).2 rfl⟩
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro t q1 q2; exact sideA q2 (Finset.mem_filter.1 q1).2.1), ← c2] at this
    omega
  -- `s₁ = k(x) - 1`
  have l0 : load 𝔾 a = (sides 𝔾 (placeOf x e) 0).card + 1 := by
    rw [← Finset.card_insert_of_notMem (sideB (i := 0))]
    refine le_antisymm (load_le F.sq fun t ht h1 ⟨w, hw, o⟩ => ?_) (le_load F.sq fun t ht => ?_)
    · by_cases q : t = B
      · exact Finset.mem_insert.2 (Or.inl q)
      · exact Finset.mem_insert.2 (Or.inr (F.side_of ht (noax ht h1 q) F.pa hw o))
    · rcases Finset.mem_insert.1 ht with rfl | q
      · exact ⟨hB, aB, h, hhB, (F.ah ph).symm⟩
      · obtain ⟨q1, -, v, q3, s, q4⟩ := side_no q
        exact ⟨q1, sideA q, v, q3, (F.P.axis_plane F.pa q4).2 rfl⟩
  have la := F.pair.load1 a
  have ga := (F.pair.high F.pair.ma).trans (load_ge F.pair.one_le a)
  rw [F.pair.ma] at la
  -- `s₂ ≤ k(a) - 3`
  have s1' : (sides 𝔾 (placeOf x e) 1).card ≤ 3 := by
    have c2 := cost_eq F.sq ac.symm
    rw [cost_mate ⟨A, hA, hcA, haA⟩, F.pair.ma] at c2
    have := le_load F.sq (v := c) (S := insert B (((bases 𝔾).filter fun t => a ∈ t ∧ c ∉ t) ∪ sides 𝔾 (placeOf x e) 1)) fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact ⟨hB, fun q => AB (cbase hB q).symm, h, hhB, hc'.symm⟩
      rcases Finset.mem_union.1 ht with q | q
      · obtain ⟨q1, q2, q3⟩ := Finset.mem_filter.1 q
        exact ⟨q1, q3, a, q2, ac.symm⟩
      · obtain ⟨q1, q2, v, q3, s, q4⟩ := side_no q
        exact ⟨q1, fun q' => q2 c q' 1 pc, v, q3, (F.P.axis_plane pc q4).2 rfl⟩
    rw [Finset.card_insert_of_notMem (by
        rw [Finset.mem_union]; rintro (q | q)
        exacts [aB (Finset.mem_filter.1 q).2.1, sideB q]),
      Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro t q1 q2; exact sideA q2 (Finset.mem_filter.1 q1).2.1), ← c2] at this
    have := F.pair.load1 c
    omega
  -- `1 ≤ s₂`: the extra neighbour of the private axis 1
  have s1 : 1 ≤ (sides 𝔾 (placeOf x e) 1).card := by
    obtain ⟨w, o, hw⟩ := private_extra F.pair.twelve.critical F.pair.ks hc
    obtain ⟨t, ht, wt⟩ := F.base_of w
    have ha' : a ∉ t := fun q => by
      have wa : a ≠ w := by rintro rfl; exact hw ⟨A, hA, hcA, haA⟩
      rcases (F.P.axis_adj 1 c pc w).1 o with ⟨j, -, hj⟩ | ⟨s, hs⟩
      · rcases axes hj with q | q | q
        exacts [wa q.symm, o.ne q.symm, hw (q ▸ ⟨A, hA, hcA, hhA⟩)]
      · exact absurd ((F.P.axis_plane F.pa hs).1 (adj_mem ht q wt wa)) (by decide)
    have tB : t ≠ B := by
      rintro rfl
      have wh : h ≠ w := by rintro rfl; exact hw ⟨A, hA, hcA, hhA⟩
      rcases (F.P.axis_adj 1 c pc w).1 o with ⟨j, -, hj⟩ | ⟨s, hs⟩
      · rcases axes hj with q | q | q
        exacts [hw (q ▸ ⟨A, hA, hcA, haA⟩), o.ne q.symm, wh q.symm]
      · exact absurd ((F.P.axis_plane ph hs).1 (adj_mem ht hhB wt wh)) (by decide)
    exact Finset.card_pos.2 ⟨t, F.side_of ht (noax ht ha' tB) pc wt o⟩
  exact ⟨⟨c, h, pc, ph, hc, mh, ⟨B, hB, hhB, hbB⟩, ha⟩, by omega, by omega, by omega, by omega⟩

/-- Section 3, D: of the third rays of the two bases at `h` one is in one base only. -/
theorem private_third (ha : Together 𝔾 h a) (hb : Together 𝔾 h b) {c d : V} (hc : (𝔾).Adj h c ∧ (𝔾).Adj a c) (hd : (𝔾).Adj h d ∧ (𝔾).Adj b d) :
    mul 𝔾 c = 1 ∨ mul 𝔾 d = 1 := by
  have cd : c ≠ d := by
    rintro rfl
    have := (F.common c).1 ⟨hc.2, hd.2⟩
    exact hc.1.ne (F.P.axis_one 2 h c ph this)
  have ca : c ≠ a := hc.2.ne'
  have db : d ≠ b := hd.2.ne'
  have cb : c ≠ b := by rintro rfl; exact F.pair.apart hc.2
  have da : d ≠ a := by rintro rfl; exact F.pair.apart hd.2.symm
  have := cost_sum_le (G := 𝔾) (v := h) (S := {a, b, c, d}) (by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl; exacts [F.ah ph, F.bh ph, hc.1, hd.1])
  rw [Finset.sum_insert (by simp [F.pair.ne, ca.symm, da.symm]), Finset.sum_insert (by simp [cb.symm, db.symm]), Finset.sum_pair cd,
    cost_mate ha, cost_mate hb, cost_mate ⟨_, triangle (F.ah ph) hc.1 hc.2, by simp, by simp⟩,
    cost_mate ⟨_, triangle (F.bh ph) hd.1 hd.2, by simp, by simp⟩, F.pair.ma, F.pair.mb] at this
  have l1 := F.pair.load1 h
  have r1 := F.pair.one_le c
  have r2 := F.pair.one_le d
  have mh : 2 ≤ mul 𝔾 h := by
    obtain ⟨A, hA, a1, a2⟩ := ha
    obtain ⟨B, hB, b1, b2⟩ := hb
    exact Finset.one_lt_card.2 ⟨A, Finset.mem_filter.2 ⟨hA, a1⟩, B, Finset.mem_filter.2 ⟨hB, b1⟩, by rintro rfl; exact F.not_both hA a2 b2⟩
  omega

end Normal
end Fr
end TwoHighStars
