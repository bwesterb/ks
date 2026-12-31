import StarsApart.Contacts
import NineRequired.Main
import CubicArrows.Twelve

/-!
# Three targets on nine bases (section 4)

The input "eight bases never force a ray to 0" (027c of the text) is `NineRequired.exists_choice`, a finished theorem; nothing is assumed.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows Classical

namespace StarsApart

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {X Y Z W : V} {B : Finset V}

/-- **The situation of section 4.**  At most nine bases; every colouring (a set without a right angle that meets every base) contains at least two of the
three targets `X`, `Y`, `Z`; `W` is a fourth ray, and no two of the four rays are at a right angle; the base `B` contains none of the four, and every other
base contains one of them.  (The text: exactly two bases through each of the four and all leaves private.  That is not needed.) -/
structure Situation (x : V → E) (F : Finset (Finset V)) (X Y Z W : V) (B : Finset V) : Prop where
  rays : IsRays x
  base : ∀ t ∈ F, IsBase x t
  nine : F.card ≤ 9
  two : ∀ c : Set V, NoRightAngle x c → (∀ t ∈ F, ∃ a ∈ t, a ∈ c) → (X ∈ c ∨ Y ∈ c) ∧ (X ∈ c ∨ Z ∈ c) ∧ (Y ∈ c ∨ Z ∈ c)
  XY : ⟪x X, x Y⟫_ℝ ≠ 0
  XZ : ⟪x X, x Z⟫_ℝ ≠ 0
  YZ : ⟪x Y, x Z⟫_ℝ ≠ 0
  WX : ⟪x W, x X⟫_ℝ ≠ 0
  WY : ⟪x W, x Y⟫_ℝ ≠ 0
  WZ : ⟪x W, x Z⟫_ℝ ≠ 0
  neXY : X ≠ Y
  neXZ : X ≠ Z
  neYZ : Y ≠ Z
  neWX : W ≠ X
  neWY : W ≠ Y
  neWZ : W ≠ Z
  memB : B ∈ F
  outX : X ∉ B
  outY : Y ∉ B
  outZ : Z ∉ B
  outW : W ∉ B
  cover : ∀ t ∈ F, X ∈ t ∨ Y ∈ t ∨ Z ∈ t ∨ W ∈ t ∨ t = B

/-- `W` hits a leaf of the star through `P`. -/
def Hits (x : V → E) (F : Finset (Finset V)) (W P : V) : Prop := ∃ a, LeafAt (F : Set (Finset V)) P a ∧ ⟪x W, x a⟫_ℝ = 0

/-- `W` and `P` hit two different rays of `B`. -/
def DifferentSlots (x : V → E) (B : Finset V) (W P : V) : Prop := ∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧ ⟪x W, x b⟫_ℝ = 0 ∧ ⟪x P, x b'⟫_ℝ = 0

theorem ns {a b : E} (h : ⟪a, b⟫_ℝ ≠ 0) : ⟪b, a⟫_ℝ ≠ 0 := by rwa [real_inner_comm]

theorem Situation.swap (S : Situation x F X Y Z W B) : Situation x F Y X Z W B :=
  { S with
    two := fun c h h' => by obtain ⟨a, b, d⟩ := S.two c h h'; exact ⟨a.symm, d, b⟩
    XY := ns S.XY, XZ := S.YZ, YZ := S.XZ, WX := S.WY, WY := S.WX, neXY := S.neXY.symm, neXZ := S.neYZ, neYZ := S.neXZ, neWX := S.neWY, neWY := S.neWX, outX := S.outY, outY := S.outX
    cover := fun t ht => by have := S.cover t ht; tauto }

theorem Situation.turn (S : Situation x F X Y Z W B) : Situation x F X Z Y W B :=
  { S with
    two := fun c h h' => by obtain ⟨a, b, d⟩ := S.two c h h'; exact ⟨b, a, d.symm⟩
    XY := S.XZ, XZ := S.XY, YZ := ns S.YZ, WY := S.WZ, WZ := S.WY, neXY := S.neXZ, neXZ := S.neXY, neYZ := S.neYZ.symm, neWY := S.neWZ, neWZ := S.neWY, outY := S.outZ, outZ := S.outY
    cover := fun t ht => by have := S.cover t ht; tauto }

/-- No two targets have a common perpendicular in a base of the list. -/
theorem Situation.no_common (S : Situation x F X Y Z W B) {h : V} {t : Finset V} (ht : t ∈ F) (hh : h ∈ t) (h1 : ⟪x X, x h⟫_ℝ = 0) (h2 : ⟪x Y, x h⟫_ℝ = 0) :
    False := by
  have hlt : (F.filter fun t => h ∉ t).card < F.card := Finset.card_lt_card (Finset.filter_ssubset.2 ⟨t, ht, fun k => k hh⟩)
  obtain ⟨c, nr, hc, mt⟩ := NineRequired.exists_choice (F := F.filter fun t => h ∉ t) S.rays (v := h)
    (fun s hs => by rw [Finset.mem_filter] at hs; exact ⟨S.base s hs.1, hs.2⟩) (by have := S.nine; omega)
  have out : ∀ P, ⟪x P, x h⟫_ℝ = 0 → P ∉ c := fun P hP k => nr P k h hc (by rintro rfl; exact S.rays.ne_zero _ (inner_self_eq_zero.1 hP)) hP
  have := (S.two c nr fun s hs => by
    by_cases k : h ∈ s
    · exact ⟨h, k, hc⟩
    · exact mt s (Finset.mem_filter.2 ⟨hs, k⟩)).1
  exact this.elim (out X h1) (out Y h2)

/-- **If `W` hits no leaf at `X` and none at `Y`, then `W` and `Z` hit two different rays of `B`.** -/
theorem Situation.slots (S : Situation x F X Y Z W B) (hX : ¬Hits x F W X) (hY : ¬Hits x F W Y) : DifferentSlots x B W Z := by
  by_contra n
  have hB := S.base B S.memB
  have uW : ∀ {b b'}, b ∈ B → b' ∈ B → ⟪x W, x b⟫_ℝ = 0 → ⟪x W, x b'⟫_ℝ = 0 → b = b' := fun h h' => NineRequired.separate S.rays hB S.outW h h'
  have uZ : ∀ {b b'}, b ∈ B → b' ∈ B → ⟪x Z, x b⟫_ℝ = 0 → ⟪x Z, x b'⟫_ℝ = 0 → b = b' := fun h h' => NineRequired.separate S.rays hB S.outZ h h'
  have WZ : ∀ {b b'}, b ∈ B → b' ∈ B → ⟪x W, x b⟫_ℝ = 0 → ⟪x Z, x b'⟫_ℝ = 0 → b = b' := fun h h' o o' => by
    by_contra k; exact n ⟨_, h, _, h', k, o, o'⟩
  -- at most one ray of `B` is blocked
  obtain ⟨e, he, free⟩ : ∃ e ∈ B, ∀ b ∈ B, b ≠ e → ⟪x W, x b⟫_ℝ ≠ 0 ∧ ⟪x Z, x b⟫_ℝ ≠ 0 := by
    by_cases k : ∃ e ∈ B, ⟪x W, x e⟫_ℝ = 0
    · obtain ⟨e, he, o⟩ := k
      exact ⟨e, he, fun b hb nb => ⟨fun o' => nb (uW hb he o' o), fun o' => nb (WZ he hb o o').symm⟩⟩
    by_cases k' : ∃ e ∈ B, ⟪x Z, x e⟫_ℝ = 0
    · obtain ⟨e, he, o⟩ := k'
      exact ⟨e, he, fun b hb nb => ⟨fun o' => k ⟨b, hb, o'⟩, fun o' => nb (uZ hb he o' o)⟩⟩
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by rw [hB.2]; norm_num : 0 < B.card)
    exact ⟨e, he, fun b hb _ => ⟨fun o' => k ⟨b, hb, o'⟩, fun o' => k' ⟨b, hb, o'⟩⟩⟩
  obtain ⟨f, hf, nf⟩ := another hB e
  obtain ⟨g, hg, ng, nfg, -⟩ := split hB he hf nf.symm
  let T : Set (Finset V) := {t | t ∈ F ∧ (X ∈ t ∨ Y ∈ t)}
  have St : Stars x X Y T := ⟨S.rays, S.neXY, fun t h => S.base t h.1, fun t h => h.2, fun t h k => S.XY (base_orth (S.base t h.1) k.1 k.2 S.neXY)⟩
  have lift : ∀ {P a}, LeafAt T P a → LeafAt (F : Set (Finset V)) P a := fun ⟨t, h, k⟩ => ⟨t, h.1, k⟩
  obtain ⟨c, nr, hI, cX, cY, mt, b, hb, bc⟩ := extend St (I := {W, Z})
    (by rintro a (rfl | rfl) b (rfl | rfl) k
        exacts [absurd rfl k, S.WZ, ns S.WZ, absurd rfl k])
    (by rintro (h | h); exacts [S.neWX h.symm, S.neXZ h]) (by rintro (h | h); exacts [S.neWY h.symm, S.neYZ h])
    (by
      rintro i (rfl | rfl) a la o
      · rcases (St.leaf_iff a).1 la with h | h
        exacts [hX ⟨a, lift h, o⟩, hY ⟨a, lift h, o⟩]
      · rcases (St.leaf_iff a).1 la with h | h
        · obtain ⟨t, ht, -, ha, -⟩ := lift h
          exact S.turn.no_common ht ha (sy (St.leaf_perp h)) o
        · obtain ⟨t, ht, -, ha, -⟩ := lift h
          exact S.swap.turn.no_common ht ha (sy (St.symm.leaf_perp h)) o)
    hB S.outX S.outY hf hg nfg.symm
    (by rintro i (rfl | rfl); exacts [(free f hf nf).1, (free f hf nf).2]) (by rintro i (rfl | rfl); exacts [(free g hg ng).1, (free g hg ng).2])
  have := (S.two c nr fun t ht => by
    rcases S.cover t ht with h | h | h | h | rfl
    exacts [mt t ⟨ht, Or.inl h⟩, mt t ⟨ht, Or.inr h⟩, ⟨Z, h, hI (Or.inr rfl)⟩, ⟨W, h, hI (Or.inl rfl)⟩, ⟨b, hb, bc⟩]).1
  exact this.elim cX cY

/-- **Section 4.**  `W` hits a leaf in at least one target star; and if it hits leaves in only one of them, say at `Z`, then `W` and `Z` hit two different
rays of `B` (likewise for `X` and for `Y`). -/
theorem Situation.test (S : Situation x F X Y Z W B) :
    (Hits x F W X ∨ Hits x F W Y ∨ Hits x F W Z) ∧
    (¬Hits x F W X → ¬Hits x F W Y → DifferentSlots x B W Z) ∧
    (¬Hits x F W X → ¬Hits x F W Z → DifferentSlots x B W Y) ∧
    (¬Hits x F W Y → ¬Hits x F W Z → DifferentSlots x B W X) := by
  refine ⟨?_, S.slots, S.turn.slots, S.swap.turn.slots⟩
  by_contra n
  push Not at n
  obtain ⟨nX, nY, nZ⟩ := n
  have hB := S.base B S.memB
  obtain ⟨b, hb, z, hz, bz, o, oz⟩ := S.slots nX nY
  obtain ⟨b1, hb1, y, hy, by', o1, oy⟩ := S.turn.slots nX nZ
  obtain ⟨b2, hb2, w, hw, bw, o2, ow⟩ := S.swap.turn.slots nY nZ
  obtain rfl := NineRequired.separate S.rays hB S.outW hb hb1 o o1
  obtain rfl := NineRequired.separate S.rays hB S.outW hb hb2 o o2
  obtain ⟨d, hd, -, -, all⟩ := split hB hb hz bz
  have hy' := (all y hy).resolve_left (Ne.symm by')
  have hw' := (all w hw).resolve_left (Ne.symm bw)
  rcases hy' with rfl | rfl
  · exact S.swap.turn.no_common S.memB hz oy oz
  · rcases hw' with rfl | rfl
    · exact S.turn.no_common S.memB hz ow oz
    · exact S.no_common S.memB hy ow oy

/-! ### The counting of the last paragraph -/

/-- The rays of the list, as a finite set. -/
noncomputable def raysOf (F : Finset (Finset V)) : Finset V := F.biUnion id

theorem mem_raysOf {v : V} : v ∈ raysOf F ↔ ∃ t ∈ F, v ∈ t := by simp [raysOf]

theorem coe_raysOf : (raysOf F : Set V) = cover F := by ext v; simp [raysOf, CubicArrows.cover]

theorem mult_pos {v : V} (h : v ∈ raysOf F) : 1 ≤ mult F v := by
  obtain ⟨t, ht, hv⟩ := mem_raysOf.1 h
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩

theorem sum_mult (hF : ∀ t ∈ F, IsBase x t) : ∑ v ∈ raysOf F, mult F v = 3 * F.card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := raysOf F) (t := F) (fun v t => v ∈ t)
  have e : ∀ t ∈ F, ((raysOf F).filter fun v => v ∈ t).card = 3 := by
    intro t ht
    rw [← (hF t ht).2]; congr 1; ext v
    rw [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨mem_raysOf.2 ⟨t, ht, h⟩, h⟩⟩
  calc ∑ v ∈ raysOf F, mult F v = ∑ t ∈ F, ((raysOf F).filter fun v => v ∈ t).card := h
    _ = 3 * F.card := by rw [Finset.sum_congr rfl e, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The last paragraph of section 4.**  Nine bases on 23 rays; three targets, no two at a right angle, at least two of them 1 in every colouring; each target
lies in two bases, and all its neighbours among the 23 rays are private.  Then there are `W`, which lies in two bases, and a base `B` as above. -/
theorem situation_of_count (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card = 9) (h23 : (cover F).ncard = 23)
    (two : ∀ c : Set V, NoRightAngle x c → (∀ t ∈ F, ∃ a ∈ t, a ∈ c) → (X ∈ c ∨ Y ∈ c) ∧ (X ∈ c ∨ Z ∈ c) ∧ (Y ∈ c ∨ Z ∈ c))
    (XY : ⟪x X, x Y⟫_ℝ ≠ 0) (XZ : ⟪x X, x Z⟫_ℝ ≠ 0) (YZ : ⟪x Y, x Z⟫_ℝ ≠ 0) (neXY : X ≠ Y) (neXZ : X ≠ Z) (neYZ : Y ≠ Z)
    (mX : mult F X = 2) (mY : mult F Y = 2) (mZ : mult F Z = 2)
    (priv : ∀ P, P = X ∨ P = Y ∨ P = Z → ∀ w ∈ cover F, ⟪x P, x w⟫_ℝ = 0 → mult F w = 1) :
    ∃ W B, mult F W = 2 ∧ Situation x F X Y Z W B := by
  have hc : (raysOf F).card = 23 := by rw [← h23, ← coe_raysOf, Set.ncard_coe_finset]
  have hs := sum_mult hF
  have mem : ∀ {P}, mult F P = 2 → P ∈ raysOf F := fun {P} h => by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < (F.filter fun t => P ∈ t).card by have : mult F P = 2 := h; unfold mult at this; omega)
    rw [Finset.mem_filter] at ht; exact mem_raysOf.2 ⟨t, ht⟩
  -- the rays outside the targets have exactly one repetition
  let R := (((raysOf F).erase X).erase Y).erase Z
  have hY : Y ∈ (raysOf F).erase X := Finset.mem_erase.2 ⟨neXY.symm, mem mY⟩
  have hZ : Z ∈ ((raysOf F).erase X).erase Y := Finset.mem_erase.2 ⟨neYZ.symm, Finset.mem_erase.2 ⟨neXZ.symm, mem mZ⟩⟩
  have s1 := Finset.add_sum_erase (raysOf F) (mult F) (mem mX)
  have s2 := Finset.add_sum_erase _ (mult F) hY
  have s3 := Finset.add_sum_erase _ (mult F) hZ
  have c1 := Finset.card_erase_of_mem (mem mX)
  have c2 := Finset.card_erase_of_mem hY
  have c3 := Finset.card_erase_of_mem hZ
  have hR : R.card = 20 := by simp only [R]; omega
  have hRs : ∑ v ∈ R, mult F v = 21 := by simp only [R]; omega
  have pos : ∀ v ∈ R, 1 ≤ mult F v := fun v hv => mult_pos (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
  obtain ⟨W, hW, hW2⟩ : ∃ W ∈ R, 1 < mult F W := by
    by_contra n; push Not at n
    have : ∑ v ∈ R, mult F v ≤ ∑ v ∈ R, 1 := Finset.sum_le_sum n
    rw [Finset.sum_const, smul_eq_mul, mul_one] at this; omega
  have mW : mult F W = 2 := by
    have h1 := Finset.add_sum_erase R (mult F) hW
    have h2 : ∑ v ∈ R.erase W, 1 ≤ ∑ v ∈ R.erase W, mult F v := Finset.sum_le_sum fun v hv => pos v (Finset.mem_of_mem_erase hv)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hW] at h2
    omega
  have hW' := hW
  simp only [R, Finset.mem_erase] at hW'
  obtain ⟨WZ, WY, WX, WF⟩ := hW'
  have Wo : ∀ P, P = X ∨ P = Y ∨ P = Z → ⟪x W, x P⟫_ℝ ≠ 0 := fun P hP o => by
    have := priv P hP W (by rw [← coe_raysOf]; exact WF) (sy o); omega
  have wX := Wo X (Or.inl rfl)
  have wY := Wo Y (Or.inr (Or.inl rfl))
  have wZ := Wo Z (Or.inr (Or.inr rfl))
  -- the bases through different ones of the four rays are different
  have dis : ∀ {P Q : V}, P ≠ Q → ⟪x P, x Q⟫_ℝ ≠ 0 → Disjoint (F.filter fun t => P ∈ t) (F.filter fun t => Q ∈ t) := fun n o =>
    Finset.disjoint_left.2 fun t h1 h2 => by rw [Finset.mem_filter] at h1 h2; exact o (base_orth (hF t h1.1) h1.2 h2.2 n)
  let G := ((F.filter fun t => X ∈ t) ∪ (F.filter fun t => Y ∈ t)) ∪ ((F.filter fun t => Z ∈ t) ∪ (F.filter fun t => W ∈ t))
  have hG : G.card = 8 := by
    have e1 : (F.filter fun t => X ∈ t).card = 2 := mX
    have e2 : (F.filter fun t => Y ∈ t).card = 2 := mY
    have e3 : (F.filter fun t => Z ∈ t).card = 2 := mZ
    have e4 : (F.filter fun t => W ∈ t).card = 2 := mW
    simp only [G]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (dis neXY XY), Finset.card_union_of_disjoint (dis WZ.symm (ns wZ)), e1, e2, e3, e4]
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨dis neXZ XZ, dis (Ne.symm WX) (ns wX)⟩, dis neYZ YZ, dis (Ne.symm WY) (ns wY)⟩
  have GF : G ⊆ F := by intro t; simp only [G, Finset.mem_union, Finset.mem_filter]; tauto
  have hd : (F \ G).card = 1 := by have := Finset.card_sdiff_add_card_eq_card GF; omega
  obtain ⟨B, hB⟩ := Finset.card_eq_one.1 hd
  have mB : ∀ t, t ∈ F \ G ↔ t = B := fun t => by rw [hB, Finset.mem_singleton]
  have hB' := (mB B).2 rfl
  simp only [G, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter] at hB' mB
  refine ⟨W, B, mW, ⟨hx, hF, h9.le, two, XY, XZ, YZ, wX, wY, wZ, neXY, neXZ, neYZ, WX, WY, WZ, hB'.1, ?_, ?_, ?_, ?_, fun t ht => ?_⟩⟩
  · exact fun h => hB'.2 (Or.inl (Or.inl ⟨hB'.1, h⟩))
  · exact fun h => hB'.2 (Or.inl (Or.inr ⟨hB'.1, h⟩))
  · exact fun h => hB'.2 (Or.inr (Or.inl ⟨hB'.1, h⟩))
  · exact fun h => hB'.2 (Or.inr (Or.inr ⟨hB'.1, h⟩))
  · by_cases h1 : X ∈ t
    · exact Or.inl h1
    by_cases h2 : Y ∈ t
    · exact Or.inr (Or.inl h2)
    by_cases h3 : Z ∈ t
    · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : W ∈ t
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    refine Or.inr (Or.inr (Or.inr (Or.inr ((mB t).1 ⟨ht, ?_⟩))))
    rintro ((h | h) | h | h)
    exacts [h1 h.2, h2 h.2, h3 h.2, h4 h.2]

/-- **The example of the text**, for a list `F₀` of twelve bases without a colouring: three nonmutual targets of 056bh with the predecessor sets `BC`, `AC`,
`AB`, such that the nine bases other than `A`, `B`, `C` have 23 rays, contain each target twice, and the neighbours of the targets on them are private.  Then
the test applies to some ray `W` in two of the nine bases and some base `D`. -/
theorem triangle_test {F₀ : Finset (Finset V)} (h : Listed x F₀) (hT : F₀.card = 12) {A B C : Finset V} (n₁ : Nonmutual x F₀ X) (n₂ : Nonmutual x F₀ Y)
    (n₃ : Nonmutual x F₀ Z) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (e₁ : pred x F₀ {X} = {B, C}) (e₂ : pred x F₀ {Y} = {A, C})
    (e₃ : pred x F₀ {Z} = {A, B}) (h23 : (cover (F₀ \ {A, B, C})).ncard = 23)
    (mX : mult (F₀ \ {A, B, C}) X = 2) (mY : mult (F₀ \ {A, B, C}) Y = 2) (mZ : mult (F₀ \ {A, B, C}) Z = 2)
    (priv : ∀ P, P = X ∨ P = Y ∨ P = Z → ∀ w ∈ cover (F₀ \ {A, B, C}), ⟪x P, x w⟫_ℝ = 0 → mult (F₀ \ {A, B, C}) w = 1) :
    ∃ W D, mult (F₀ \ {A, B, C}) W = 2 ∧ Situation x (F₀ \ {A, B, C}) X Y Z W D := by
  obtain ⟨-, two, -, o1, o2, o3⟩ := triangle h hT n₁ n₂ n₃ hAB hAC hBC e₁ e₂ e₃
  have ne : ∀ {y z : V} {P Q : Finset (Finset V)}, pred x F₀ {y} = P → pred x F₀ {z} = Q → P ≠ Q → y ≠ z := by
    rintro y z P Q h1 h2 n rfl; exact n (h1.symm.trans h2)
  have d1 : ({B, C} : Finset (Finset V)) ≠ {A, C} := by
    intro k
    have : B ∈ ({A, C} : Finset (Finset V)) := by rw [← k]; simp
    simp [hAB.symm, hBC] at this
  have d2 : ({B, C} : Finset (Finset V)) ≠ {A, B} := by
    intro k
    have : C ∈ ({A, B} : Finset (Finset V)) := by rw [← k]; simp
    simp [hAC.symm, hBC.symm] at this
  have d3 : ({A, C} : Finset (Finset V)) ≠ {A, B} := by
    intro k
    have : C ∈ ({A, B} : Finset (Finset V)) := by rw [← k]; simp
    simp [hAC.symm, hBC.symm] at this
  have n12 := ne e₁ e₂ d1
  have n13 := ne e₁ e₃ d2
  have n23 := ne e₂ e₃ d3
  have sub : ({A, B, C} : Finset (Finset V)) ⊆ F₀ := by
    have p1 : ({B, C} : Finset (Finset V)) ⊆ F₀ := e₁ ▸ Finset.filter_subset _ _
    have p2 : ({A, C} : Finset (Finset V)) ⊆ F₀ := e₂ ▸ Finset.filter_subset _ _
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [p2 (by simp), p1 (by simp), p1 (by simp)]
  have c3 : ({A, B, C} : Finset (Finset V)).card = 3 := Finset.card_eq_three.2 ⟨A, B, C, hAB, hAC, hBC, rfl⟩
  refine situation_of_count h.rays (base_rest h) (by have := card_rest sub; omega) h23 (fun c nr mt => two c ⟨fun a ha b hb k => nr a ha b hb k.1 k.2, mt⟩)
    (fun o => o1 ⟨n12, o⟩) (fun o => o2 ⟨n13, o⟩) (fun o => o3 ⟨n23, o⟩) n12 n13 n23 mX mY mZ priv

end StarsApart
