import SixUntouched.Reduce
import SixResidual.Main
import SixResidual.Patterns

/-! # A direction that is not a ray (057zg, section 1): `n ≥ 2 T + 7` for critical families of any order -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open Classical

namespace SixUntouched

open TwoThreefold (bases mul load free NoSquare mem_bases triangle mem_free third close base_eq Together)

variable {V : Type} [Fintype V] {x : V → E} {p a b : E}

section vectors
omit [Fintype V]

theorem cross_orth (u w : E) : ⟪u, BowTies.cross u w⟫_ℝ = 0 ∧ ⟪w, BowTies.cross u w⟫_ℝ = 0 := by
  constructor <;> rw [real_inner_comm] <;> simp [BowTies.cross, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- Axes with the first on a given horizontal line. -/
theorem axes_on (hp : p ≠ 0) {h : E} (h0 : h ≠ 0) (o : ⟪p, h⟫_ℝ = 0) : ∃ b, Axes p (‖h‖⁻¹ • h) b := by
  have n1 : ∀ {v : E}, v ≠ 0 → ‖‖v‖⁻¹ • v‖ = 1 := fun hv => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  obtain ⟨b, b1, b2, b3⟩ := third_unit (n1 hp) (n1 h0) (by rw [real_inner_smul_left, real_inner_smul_right, o, mul_zero, mul_zero])
  refine ⟨b, n1 h0, b1, b3, by rw [real_inner_smul_right, o, mul_zero], ?_⟩
  rw [real_inner_smul_left] at b2
  exact (mul_eq_zero.1 b2).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hp))

theorem on_second (hp : p ≠ 0) (A : Axes p a b) {v : E} (h1 : ⟪v, a⟫_ℝ = 0) (h2 : ⟪p, v⟫_ℝ = 0) : v = ⟪v, b⟫_ℝ • b := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), Axes.inner hp A]
  have bb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, A.norm_b, one_pow]
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact A.ab
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1, h2, bb, ba, A.pb]
  ring

theorem frame_of (hp : p ≠ 0) (A : Axes p a b) : Orthonormal ℝ ![‖p‖⁻¹ • p, a, b] := by
  have n1 : ‖‖p‖⁻¹ • p‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]
  have pa : ⟪‖p‖⁻¹ • p, a⟫_ℝ = 0 := by rw [real_inner_smul_left, A.pa, mul_zero]
  have pb : ⟪‖p‖⁻¹ • p, b⟫_ℝ = 0 := by rw [real_inner_smul_left, A.pb, mul_zero]
  constructor
  · intro i; fin_cases i; exacts [n1, A.norm_a, A.norm_b]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact pa
      | exact pb
      | exact A.ab
      | (rw [real_inner_comm]; exact pa)
      | (rw [real_inner_comm]; exact pb)
      | (rw [real_inner_comm]; exact A.ab)

end vectors

/-- No ray on the line of `p`. -/
def Absent (x : V → E) (p : E) : Prop := ∀ v, ∀ r : ℝ, x v ≠ r • p

/-- **The frame lemma**: in every frame through an absent `p` at least four untouched bases avoid the other two planes too. -/
theorem four_off (hK : IsKS x) (hp : p ≠ 0) (no : Absent x p) (A : Axes p a b) :
    4 ≤ {t ∈ untouched x (allBases x) p | ∀ u ∈ t, ⟪a, x u⟫_ℝ ≠ 0 ∧ ⟪b, x u⟫_ℝ ≠ 0}.card := by
  have he := frame_of hp A
  refine (TwoHighStars.four_triples hK he ⟨0, fun v h => ?_⟩).trans (Finset.card_le_card fun t ht => ?_)
  · obtain ⟨r, hr⟩ := SixResidual.onLine_of_ax he ((TwoThreefold.place_axis (TwelveInterior.coords_ne he (hK.ne_zero v))).1 h)
    exact no v (r * ‖p‖⁻¹) (by rw [mul_smul]; exact hr)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    have k : ∀ u ∈ t, ∀ i, ⟪(![‖p‖⁻¹ • p, a, b] : Fin 3 → E) i, x u⟫_ℝ ≠ 0 := fun u hu => (TwoHighStars.inner_iff hK he u).1 (h2 u hu)
    refine Finset.mem_filter.2 ⟨mem_untouched.2 ⟨h1, fun u hu h => k u hu 0 ?_⟩, fun u hu => ⟨k u hu 1, k u hu 2⟩⟩
    change ⟪‖p‖⁻¹ • p, x u⟫_ℝ = 0
    rw [real_inner_smul_left, h, mul_zero]

/-- In every such frame all but `u - 4` of the `u` untouched bases avoid the two other planes. -/
theorem near (hK : IsKS x) (hp : p ≠ 0) (no : Absent x p) (A : Axes p a b) :
    {t ∈ untouched x (allBases x) p | ∃ u ∈ t, ⟪a, x u⟫_ℝ = 0 ∨ ⟪b, x u⟫_ℝ = 0}.card + 4 ≤ (untouched x (allBases x) p).card := by
  have h4 := four_off hK hp no A
  rw [← Finset.card_filter_add_card_filter_not (s := untouched x (allBases x) p) (fun t => ∃ u ∈ t, ⟪a, x u⟫_ℝ = 0 ∨ ⟪b, x u⟫_ℝ = 0)]
  refine Nat.add_le_add_left (h4.trans (Finset.card_le_card fun t ht => ?_)) _
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  refine Finset.mem_filter.2 ⟨h1, ?_⟩
  rintro ⟨u, hu, h | h⟩
  exacts [(h2 u hu).1 h, (h2 u hu).2 h]

/-- **An absent direction leaves at least five bases untouched** (any order), and with exactly five no ray repeats. -/
theorem mult_absent (hK : IsKS x) (hp : p ≠ 0) (no : Absent x p) (v : V) : mult x (allBases x) p v + 4 ≤ (untouched x (allBases x) p).card := by
  have c := cross_orth p (x v)
  have n : BowTies.cross p (x v) ≠ 0 := ProjectedSigns.cross_ne hp (no v)
  obtain ⟨b, A⟩ := axes_on hp n c.1
  refine le_trans (Nat.add_le_add_right (Finset.card_le_card fun t ht => ?_) 4) (near hK hp no A)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  refine Finset.mem_filter.2 ⟨h1, v, h2, Or.inl ?_⟩
  rw [real_inner_smul_left, real_inner_comm, c.2, mul_zero]

/-- The untouched bases around a horizontal or a pair of horizontals. -/
theorem near_mates (hK : IsKS x) (hp : p ≠ 0) (no : Absent x p) {h h' : V} (m : Mates x p h h') :
    {t ∈ untouched x (allBases x) p | ∃ u ∈ t, Orth x h u ∨ Orth x h' u}.card + 4 ≤ (untouched x (allBases x) p).card := by
  obtain ⟨b, A⟩ := axes_on hp (hK.ne_zero h) m.1
  refine le_trans (Nat.add_le_add_right (Finset.card_le_card fun t ht => ?_) 4) (near hK hp no A)
  obtain ⟨h1, u, hu, h2⟩ := Finset.mem_filter.1 ht
  refine Finset.mem_filter.2 ⟨h1, u, hu, ?_⟩
  have left : Orth x h u → ⟪‖x h‖⁻¹ • x h, x u⟫_ℝ = 0 := fun o => by rw [real_inner_smul_left, show ⟪x h, x u⟫_ℝ = 0 from o, mul_zero]
  rcases h2 with h2 | h2
  · exact Or.inl (left h2)
  · rcases m.2.2 with rfl | o
    · exact Or.inl (left h2)
    · right
      have e := on_second hp A (v := x h') (by rw [real_inner_smul_right, real_inner_comm, show ⟪x h, x h'⟫_ℝ = 0 from o, mul_zero]) m.2.1
      have h2 : ⟪x h', x u⟫_ℝ = 0 := h2
      rw [e, real_inner_smul_left] at h2
      refine (mul_eq_zero.1 h2).resolve_left fun k => hK.ne_zero h' ?_
      rw [e, k, zero_smul]

/-- If all horizontals are on two perpendicular lines, at least six bases are untouched (056). -/
theorem few_horizontals (hK : IsKS x) (hp : p ≠ 0) (A : Axes p a b) (h : ∀ k, Horizontal x p k → (∃ r : ℝ, x k = r • a) ∨ ∃ r : ℝ, x k = r • b) :
    6 ≤ (untouched x (allBases x) p).card := by
  refine (SixResidual.main_ks SixResidual.threePatterns hK (frame_of hp A)).trans (Finset.card_le_card fun t ht => ?_)
  obtain ⟨h1, h2⟩ := SixResidual.mem_residual.1 ht
  refine mem_untouched.2 ⟨h1, fun u hu k => ?_⟩
  rcases h u k with h | h
  · exact h2 u hu 1 h
  · exact h2 u hu 2 h

/-- **057zg, section 1**: a critical family of any order with a direction on no ray that leaves at most five bases untouched has at least `2 T + 7` rays. -/
theorem external (hc : OneCut.RayCritical x) (hp : p ≠ 0) (no : Absent x p) (h5 : (untouched x (allBases x) p).card ≤ 5) :
    2 * (bases (orthGraph x)).card + 7 ≤ Fintype.card V := by
  have hK := hc.ks
  have hx : IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩
  have hT := allBases_bases x
  have sq := TwoThreefold.noSquare hK
  have act : ∀ {u}, ¬Horizontal x p u → Active x p u := fun h => ⟨h, no _⟩
  -- exactly five, all fifteen anchors different
  have U5 : (untouched x (allBases x) p).card = 5 := by
    have h4 := four_off hK hp no (exists_axes hp).choose_spec.choose_spec
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h4)
    have ht := (Finset.mem_filter.1 ht).1
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < t.card by rw [(hT t (mem_untouched.1 ht).1).2]; norm_num)
    have := mult_absent hK hp no u
    have : 0 < mult x (allBases x) p u := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hu⟩⟩
    omega
  let A := usedRays x (allBases x) p
  have A15 : A.card = 15 := by
    have s := sum_used (x := x) (p := p) hT
    rw [U5, Finset.sum_congr rfl fun u hu => show mult x (allBases x) p u = 1 by
      have := mult_absent hK hp no u; have := mem_used.1 hu; omega, Finset.sum_const, smul_eq_mul, mul_one] at s
    exact s
  -- the sides
  let S := bases (orthGraph x) \ untouched x (allBases x) p
  have cS : S.card + 5 = (bases (orthGraph x)).card := by
    rw [← U5]; exact Finset.card_sdiff_add_card_eq_card (fun t ht => (mem_untouched.1 ht).1)
  have side : ∀ t ∈ S, ∃ h ∈ t, Horizontal x p h ∧ ∀ u ∈ t, u ≠ h → ¬Horizontal x p u := by
    intro t ht
    obtain ⟨t1, t2⟩ := Finset.mem_sdiff.1 ht
    have : ∃ h ∈ t, Horizontal x p h := by
      by_contra c
      push Not at c
      exact t2 (mem_untouched.2 ⟨t1, c⟩)
    obtain ⟨h, hh, hh'⟩ := this
    refine ⟨h, hh, hh', fun u hu n hu' => ?_⟩
    obtain ⟨w, hw, w1, w2⟩ := third t1 h u
    have adj := (mem_bases.1 t1).1
    -- the third ray is at a right angle to both, so on the line of `p`
    obtain ⟨r, hr⟩ := perp_unique (hx.ne_zero h) hp (hx.not_parallel h u n.symm) hh' hu' (c := x w) (adj w hw h hh w1).2 (adj w hw u hu w2).2
    exact no w r hr
  have foot : ∀ {t s : Finset V} {u : V}, t ∈ S → s ∈ S → u ∈ t → u ∈ s → ¬Horizontal x p u → t = s := by
    intro t s u ht hs ut us nu
    obtain ⟨h, h1, h2, -⟩ := side t ht
    obtain ⟨k, k1, k2, -⟩ := side s hs
    have t1 := (Finset.mem_sdiff.1 ht).1
    have s1 := (Finset.mem_sdiff.1 hs).1
    have hu : h ≠ u := by rintro rfl; exact nu h2
    have ku : k ≠ u := by rintro rfl; exact nu k2
    have e := foot_unique hx hp (act nu) h2 k2 ((mem_bases.1 t1).1 h h1 u ut hu).2 ((mem_bases.1 s1).1 k k1 u us ku).2
    exact base_eq sq t1 s1 hu h1 ut (e ▸ k1) us
  -- the active rays in sides
  let O := S.biUnion fun t => t.filter fun u => ¬Horizontal x p u
  have cO : O.card = 2 * S.card := by
    rw [Finset.card_biUnion, Finset.sum_const_nat (m := 2), mul_comm]
    · intro t ht
      obtain ⟨h, h1, h2, h3⟩ := side t ht
      have : (t.filter fun u => ¬Horizontal x p u) = t.erase h := by
        ext u
        rw [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun k => ⟨fun e => k.2 (e ▸ h2), k.1⟩, fun k => ⟨k.2, h3 u k.2 k.1⟩⟩
      rw [this, Finset.card_erase_of_mem h1, (mem_bases.1 (Finset.mem_sdiff.1 ht).1).2]
    · intro t ht s hs n
      rw [Function.onFun, Finset.disjoint_left]
      intro u h1 h2
      exact n (foot ht hs (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h2).1 (Finset.mem_filter.1 h1).2)
  let H := Finset.univ.filter fun h => Horizontal x p h
  let Z := A ∩ O
  have total : 15 + 2 * S.card + H.card ≤ Fintype.card V + Z.card := by
    have d : Disjoint (A ∪ O) H := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have h2 := (Finset.mem_filter.1 h2).2
      rcases Finset.mem_union.1 h1 with h1 | h1
      · obtain ⟨t, t1, t2⟩ := Finset.mem_biUnion.1 h1
        exact (mem_untouched.1 t1).2 u t2 h2
      · obtain ⟨t, t1, t2⟩ := Finset.mem_biUnion.1 h1
        exact (Finset.mem_filter.1 t2).2 h2
    have c1 := Finset.card_le_univ ((A ∪ O) ∪ H)
    rw [Finset.card_union_of_disjoint d] at c1
    have c2 := Finset.card_union_add_card_inter A O
    change _ + Z.card = _ at c2
    omega
  -- feet and partners of the anchors in sides
  have feet : ∀ z : V, ∃ f g, z ∈ Z → Horizontal x p f ∧ Horizontal x p g ∧ Orth x f z ∧ Orth x f g := by
    intro z
    by_cases hz : z ∈ Z
    swap
    · exact ⟨z, z, fun h => absurd h hz⟩
    obtain ⟨z1, z2⟩ := Finset.mem_inter.1 hz
    obtain ⟨t, t1, t2⟩ := Finset.mem_biUnion.1 z2
    obtain ⟨t2, t3⟩ := Finset.mem_filter.1 t2
    obtain ⟨h, h1, h2, h3⟩ := side t t1
    have tb := (Finset.mem_sdiff.1 t1).1
    have hz' : h ≠ z := by rintro rfl; exact t3 h2
    have oz := (mem_bases.1 tb).1 h h1 z t2 hz'
    suffices k : ∃ g, Horizontal x p g ∧ Orth x h g by
      obtain ⟨g, g1, g2⟩ := k
      exact ⟨h, g, fun _ => ⟨h2, g1, oz.2, g2⟩⟩
    by_contra alone
    push Not at alone
    have nm := near_mates hK hp no (Mates.refl h2)
    rw [U5] at nm
    have only : ∀ y ∈ A, Orth x h y → y = z := by
      intro y hy o
      obtain ⟨r, r1, r2⟩ := Finset.mem_biUnion.1 hy
      obtain ⟨s, s1, s2⟩ := Finset.mem_biUnion.1 z1
      have := Finset.card_le_one.1 (Nat.le_of_add_le_add_right (nm.trans (by norm_num : 5 ≤ 1 + 4))) r (Finset.mem_filter.2 ⟨r1, y, r2, Or.inl o⟩) s
        (Finset.mem_filter.2 ⟨s1, z, s2, Or.inl oz.2⟩)
      subst this
      exact one_per_base hx hT hp r1 r2 s2 ⟨act ((mem_untouched.1 r1).2 y r2), act t3, Or.inr ⟨h, h, Mates.refl h2, o, oz.2⟩⟩
    -- the bases of the other neighbours contain `h`
    have thr : ∀ y, (orthGraph x).Adj h y → y ≠ z → ∀ s ∈ bases (orthGraph x), y ∈ s → h ∈ s := by
      intro y o n s s1 s2
      have ny : ¬Horizontal x p y := fun k => alone y k o.2
      have hs : s ∈ S := Finset.mem_sdiff.2 ⟨s1, fun k => n (only y (Finset.mem_biUnion.2 ⟨s, k, s2⟩) o.2)⟩
      obtain ⟨k, k1, k2, -⟩ := side s hs
      have ky : k ≠ y := by rintro rfl; exact ny k2
      rwa [foot_unique hx hp (act ny) h2 k2 o.2 ((mem_bases.1 s1).1 k k1 y s2 ky).2]
    rcases extra_of hc h with e | ⟨-, e⟩
    · obtain ⟨y, hy⟩ := Finset.card_pos.1 e
      obtain ⟨-, y1, y2⟩ := Finset.mem_filter.1 hy
      by_cases n : y = z
      · subst n; exact y2 ⟨t, tb, h1, t2⟩
      · obtain ⟨s, s1, s2⟩ := covered_of hc y
        exact y2 ⟨s, s1, thr y y1 n s s1 s2, s2⟩
    · obtain ⟨y, hy, n⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le (by norm_num) e) z
      obtain ⟨-, y1, -, y2⟩ := Finset.mem_filter.1 hy
      rw [mul_eq] at y2
      obtain ⟨r, hr, s, hs, rs⟩ := Finset.one_lt_card.1 (Nat.lt_of_lt_of_le (by norm_num) y2)
      obtain ⟨r1, r2⟩ := Finset.mem_filter.1 hr
      obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
      exact rs (base_eq sq r1 s1 y1.1 (thr y y1 n r r1 r2) r2 (thr y y1 n s s1 s2) s2)
  choose f g hf using feet
  have apart : ∀ z ∈ Z, ∀ z' ∈ Z, Mates x p (f z) (f z') → z = z' := by
    intro z hz z' hz' m
    have nm := near_mates hK hp no m
    rw [U5] at nm
    obtain ⟨r, r1, r2⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hz).1
    obtain ⟨s, s1, s2⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hz').1
    have := Finset.card_le_one.1 (Nat.le_of_add_le_add_right (nm.trans (by norm_num : 5 ≤ 1 + 4))) r (Finset.mem_filter.2 ⟨r1, z, r2, Or.inl (hf z hz).2.2.1⟩) s
      (Finset.mem_filter.2 ⟨s1, z', s2, Or.inr (hf z' hz').2.2.1⟩)
    subst this
    exact one_per_base hx hT hp r1 r2 s2 ⟨act ((mem_untouched.1 r1).2 z r2), act ((mem_untouched.1 r1).2 z' s2), Or.inr ⟨f z, f z', m, (hf z hz).2.2.1, (hf z' hz').2.2.1⟩⟩
  have two : 2 * Z.card ≤ H.card := by
    have fi : Set.InjOn f Z := fun z hz z' hz' e => apart z hz z' hz' ⟨(hf z hz).1, (hf z' hz').1, Or.inl e⟩
    have gi : Set.InjOn g Z := fun z hz z' hz' e => fi hz hz' (mate_unique hx hp (hf z hz).2.1 (hf z hz).1 (hf z' hz').1 (osymm (hf z hz).2.2.2)
      (e ▸ osymm (hf z' hz').2.2.2))
    have d : Disjoint (Z.image f) (Z.image g) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨z', hz', e⟩ := Finset.mem_image.1 h2
      have o := (hf z' hz').2.2.2
      rw [e] at o
      have := apart z' hz' z hz ⟨(hf z' hz').1, (hf z hz).1, Or.inr o⟩
      subst this
      exact hK.ne_zero (f z') (inner_self_eq_zero.1 o)
    have := Finset.card_le_card (s := Z.image f ∪ Z.image g) (t := H) (Finset.union_subset (fun u hu => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hf z hz).1⟩) fun u hu => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hf z hz).2.1⟩)
    rw [Finset.card_union_of_disjoint d, Finset.card_image_of_injOn fi, Finset.card_image_of_injOn gi] at this
    omega
  -- one group of horizontals is not enough
  have more : Z.card + 2 ≤ H.card := by
    by_contra c
    have six : ∃ a b, Axes p a b ∧ ∀ k, Horizontal x p k → (∃ r : ℝ, x k = r • a) ∨ ∃ r : ℝ, x k = r • b := by
      have on : ∀ h, x h = ‖x h‖ • (‖x h‖⁻¹ • x h) := fun h => by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hK.ne_zero h)), one_smul]
      by_cases hZ : Z.card = 0
      · have h1 : H.card ≤ 1 := by omega
        rcases H.eq_empty_or_nonempty with e | ⟨h, hh⟩
        · obtain ⟨a, b, B⟩ := exists_axes hp
          refine ⟨a, b, B, fun k hk => ?_⟩
          have : k ∈ H := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
          rw [e] at this; exact absurd this (Finset.notMem_empty _)
        · obtain ⟨b, B⟩ := axes_on hp (hK.ne_zero h) (Finset.mem_filter.1 hh).2
          refine ⟨_, b, B, fun k hk => Or.inl ⟨‖x h‖, ?_⟩⟩
          rw [Finset.card_le_one.1 h1 k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩) h hh]; exact on h
      · obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hZ)
        obtain ⟨f1, g1, -, o⟩ := hf z hz
        obtain ⟨b, B⟩ := axes_on hp (hK.ne_zero (f z)) f1
        refine ⟨_, b, B, fun k hk => ?_⟩
        have fg : f z ≠ g z := fun e => hK.ne_zero (f z) (inner_self_eq_zero.1 (by
          have o : ⟪x (f z), x (g z)⟫_ℝ = 0 := o
          rw [← e] at o; exact o))
        have sub : ({f z, g z} : Finset V) = H := Finset.eq_of_subset_of_card_le (by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, f1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, g1⟩]) (by rw [Finset.card_pair fg]; omega)
        have hk : k ∈ H := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
        rw [← sub] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Or.inl ⟨_, on _⟩
        · exact Or.inr ⟨_, on_second hp B (by rw [real_inner_smul_right, real_inner_comm, show ⟪x (f z), x (g z)⟫_ℝ = 0 from o, mul_zero]) g1⟩
    obtain ⟨a, b, B, k⟩ := six
    have := few_horizontals hK hp B k
    omega
  omega

end SixUntouched
