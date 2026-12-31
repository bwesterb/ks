import OutsideTwoPlanes.Main

/-! # Twelve instead of eleven (math-model 057zo and 057zp): everything but the two searches -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies FifteenActive TwoThreefold

namespace OutsideTwoPlanes

variable {V : Type} [Fintype V] {x : V → E} {X Y : E}

set_option linter.unusedSectionVars false

lemma mem_normals {v : V} : v ∈ normals x X Y ↔ ⟪x v, X⟫_ℝ = 0 ∧ ⟪x v, Y⟫_ℝ = 0 := by simp [normals]

lemma normals_le (S : Dirs x X Y) : (normals x X Y).card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
  rw [mem_normals] at hu hv
  by_contra n
  obtain ⟨r, e⟩ := perp_unique S.X0 (S.rays.ne_zero u) S.ne hu.1 hu.2 hv.1 hv.2
  exact S.rays.not_parallel u v n r e

/-- **"`e = H`, since `h` must occur in a basis if present"**: here `H ≤ e`, both normals absent. -/
lemma normals_common (S : Dirs x X Y) (hX : Absent x X) (hY : Absent x Y) (hb : ∀ v, ∃ s ∈ bases (orthGraph x), v ∈ s) :
    (normals x X Y).card ≤ (common x X Y).card := by
  rcases Finset.eq_empty_or_nonempty (normals x X Y) with h | ⟨h, hh⟩
  · rw [h]; simp
  · refine (normals_le S).trans (Finset.card_pos.2 ?_)
    obtain ⟨s, hs, h1⟩ := hb h
    obtain ⟨a, b⟩ := mem_normals.1 hh
    refine ⟨s, mem_common.2 ⟨hs, h, h1, ⟨a, b⟩, fun z hz => ?_⟩⟩
    obtain ⟨n, zs⟩ := Finset.mem_erase.1 hz
    exact mem_off.2 ⟨⟨fun o => n (one_perp S.rays S.X0 hs (fun w _ => hX w) zs h1 o a), hX z⟩,
      fun o => n (one_perp S.rays S.Y0 hs (fun w _ => hY w) zs h1 o b), hY z⟩

lemma common_normals (h : (common x X Y).card ≤ 1) : (common x X Y).card ≤ (normals x X Y).card := by
  rcases Finset.eq_empty_or_nonempty (common x X Y) with e | ⟨s, hs⟩
  · rw [e]; simp
  · obtain ⟨-, h', -, h2, -⟩ := mem_common.1 hs
    exact h.trans (Finset.card_pos.2 ⟨h', mem_normals.2 h2⟩)

/-- **The four places**: with both normals absent the family is `F`, the two sets of leaves and `h`. -/
lemma order_eq (hX : Absent x X) (hY : Absent x Y) :
    Fintype.card V = (off x X Y).card + (leaves x X Y).card + (leaves x Y X).card + (normals x X Y).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (fun v => ⟪x v, X⟫_ℝ = 0)
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun v : V => ⟪x v, X⟫_ℝ = 0) (fun v => ⟪x v, Y⟫_ℝ = 0)
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun v : V => ¬⟪x v, X⟫_ℝ = 0) (fun v => ⟪x v, Y⟫_ℝ = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at h2 h3
  have e1 : off x X Y = Finset.univ.filter fun v => ¬⟪x v, X⟫_ℝ = 0 ∧ ¬⟪x v, Y⟫_ℝ = 0 := by
    ext v; simp only [mem_off, Active, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, hX v⟩, h.2, hY v⟩⟩
  have e2 : leaves x Y X = Finset.univ.filter fun v => ¬⟪x v, X⟫_ℝ = 0 ∧ ⟪x v, Y⟫_ℝ = 0 := by
    ext v; simp only [mem_leaves, Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  have e3 : leaves x X Y = Finset.univ.filter fun v => ⟪x v, X⟫_ℝ = 0 ∧ ¬⟪x v, Y⟫_ℝ = 0 := rfl
  have e4 : normals x X Y = Finset.univ.filter fun v => ⟪x v, X⟫_ℝ = 0 ∧ ⟪x v, Y⟫_ℝ = 0 := rfl
  rw [Finset.card_univ] at h1
  rw [e1, e2, e3, e4]
  omega

variable (h : Enumeration) (h16 : SeventeenActive.OnlyOne16) (h17 : EighteenActive.SelectionAt17)
include h h16 h17

/-- **Section 1 of 057zo**: eleven rays give the case `ElevenAbsent`, with at most `27 - e` rays. -/
theorem elevenAbsent_of (hc : OneCut.RayCritical x) (S : Dirs x X Y) (hX : Absent x X) (hY : Absent x Y) (h11 : (off x X Y).card = 11) :
    ElevenAbsent x X Y := by
  have hA := active18 h h16 h17
  have cX : Covered x X Y := covered_of hX (critical_base hc)
  have cY : Covered x Y X := covered_of hY (critical_base hc)
  have a1 := (final hA hc.ks S hX cX).1
  have a2 := (final hA hc.ks S.symm hY cY).1
  have b1 := one hc.ks S cX
  have b2 := one hc.ks S.symm cY
  have c1 := matching S
  have c2 := matching S.symm
  have d1 := two hc.ks S
  have d2 := two hc.ks S.symm
  rw [off_symm (X := Y)] at a2 b2 c2
  rw [common_symm (X := Y), singles_symm (X := Y)] at b2 c2
  rw [triples_symm (X := Y)] at d2
  have e1 : (common x X Y).card ≤ 1 := by omega
  have e2 := common_normals e1
  have e3 := normals_common S hX hY (critical_base hc)
  have o := order_eq (X := X) (Y := Y) hX hY
  have t := types S
  rw [Finset.filter_true_of_mem fun s _ w _ => ⟨hX w, hY w⟩] at t
  exact ⟨hc, S.X0, S.Y0, S.C, S.ne, hX, hY, h11, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega, e1, by omega, by omega, by omega, t,
    d1, d2, by omega, by omega, EighteenActive.degree_add_19_le h h16 h17 hc.ks⟩

/-- **Section 1 of 057zp**: eleven rays give the case `ElevenOne`. -/
theorem elevenOne_of (hc : OneCut.RayCritical x) (S : Dirs x X Y) (hX : Absent x X) (hY : ¬Absent x Y) (h11 : (off x X Y).card = 11) :
    ElevenOne x X Y := by
  have hA := active18 h h16 h17
  have cX : Covered x X Y := covered_of hX (critical_base hc)
  have a1 := (final hA hc.ks S hX cX).1
  have b1 := one hc.ks S cX
  have c1 := matching S
  have c2 := matching S.symm
  have d1 := two hc.ks S
  have d2 := two hc.ks S.symm
  rw [off_symm (X := Y), common_symm (X := Y), singles_symm (X := Y)] at c2
  rw [triples_symm (X := Y)] at d2
  have t := types S
  rw [Finset.filter_congr fun s _ => (forall₂_congr fun w _ => and_iff_right (hX w) :
    (∀ w ∈ s, (∀ r : ℝ, x w ≠ r • X) ∧ ∀ r : ℝ, x w ≠ r • Y) ↔ ∀ w ∈ s, ∀ r : ℝ, x w ≠ r • Y)] at t
  unfold Absent at hY
  push Not at hY
  exact ⟨hc, S.X0, S.Y0, S.C, S.ne, hX, hY, h11, ⟨by omega, by omega⟩, by omega, by omega, by omega, t, d1, d2, by omega, by omega,
    EighteenActive.degree_add_19_le h h16 h17 hc.ks⟩

/-- **057zo**, given its search: both normals absent, at least twelve rays.  Any finite order. -/
theorem twelve_absent (hs : NoElevenAbsent) (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (ne : ∀ r : ℝ, Y ≠ r • X) (hX : Absent x X) (hY : Absent x Y) :
    12 ≤ (off x X Y).card := by
  by_cases o : ⟪X, Y⟫_ℝ = 0
  · exact orthogonal hx X0 Y0 o
  by_contra lt
  obtain ⟨T, hT⟩ := TwoRings.exists_critical_sub hx
  have h1 := outside (active18 h h16 h17) hT.ks X0 Y0 ne (Or.inl fun v => hX v)
  have h2 := off_sub (x := x) (X := X) (Y := Y) T
  exact hs _ _ X Y (elevenAbsent_of h h16 h17 hT ⟨hT.ks.isRays, o, ne⟩ (fun v => hX v) (fun v => hY v) (by omega))

/-- **057zp**, given the two searches: at least one normal absent, at least twelve rays.  Any finite order. -/
theorem twelve_one (hs : NoElevenAbsent) (hs' : NoElevenOne) (hx : IsKS x) (X0 : X ≠ 0) (Y0 : Y ≠ 0) (ne : ∀ r : ℝ, Y ≠ r • X)
    (ha : Absent x X ∨ Absent x Y) : 12 ≤ (off x X Y).card := by
  by_cases o : ⟪X, Y⟫_ℝ = 0
  · exact orthogonal hx X0 Y0 o
  have main : ∀ {X Y : E}, ⟪X, Y⟫_ℝ ≠ 0 → X ≠ 0 → Y ≠ 0 → (∀ r : ℝ, Y ≠ r • X) → Absent x X → 12 ≤ (off x X Y).card := by
    intro X Y o X0 Y0 ne hX
    by_contra lt
    obtain ⟨T, hT⟩ := TwoRings.exists_critical_sub hx
    have h1 := outside (active18 h h16 h17) hT.ks X0 Y0 ne (Or.inl fun v => hX v)
    have h2 := off_sub (x := x) (X := X) (Y := Y) T
    by_cases hY : Absent (fun v : T => x v) Y
    · have := twelve_absent h h16 h17 hs hT.ks X0 Y0 ne (fun v => hX v) hY
      omega
    · exact hs' _ _ X Y (elevenOne_of h h16 h17 hT ⟨hT.ks.isRays, o, ne⟩ (fun v => hX v) hY (by omega))
  rcases ha with ha | ha
  · exact main o X0 Y0 ne ha
  · rw [off_symm]
    have S : Dirs x X Y := ⟨hx.isRays, o, ne⟩
    exact main S.symm.C Y0 X0 S.symm.ne ha

end OutsideTwoPlanes
