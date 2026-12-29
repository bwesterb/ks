import StarBases.Star

/-!
# General forms

* `star_component`: Theorem S without the hypothesis that the other bases are loose.
* `cell_lemma`: the cell lemma in any real inner product space, for any uncolourable family of
  sets of rays and any split into a core and the rest.
-/

open scoped InnerProductSpace Classical

namespace StarBases

open TenBases

/-- Taking a vector out of a system that is minimal gives a colouring of the rest in which the
vector has colour 0. -/
lemma erase_colouring {S : Finset E} (hKS : IsKS S) (hmin : ∀ S' ⊂ S, ¬IsKS S') {v : E}
    (hv : v ∈ S) : ∃ f : E → Bool, IsColouring (S.erase v) f ∧ f v = false := by
  have h := hmin _ (Finset.erase_ssubset hv)
  have : ∃ f, IsColouring (S.erase v) f := by
    by_contra hno
    exact h ⟨fun w hw => hKS.1 w (Finset.mem_of_mem_erase hw), hno⟩
  obtain ⟨f, h1, h2⟩ := this
  refine ⟨fun w => if w = v then false else f w, ⟨?_, ?_⟩, by simp⟩
  · intro a ha b hb hab
    simp only [Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hb, ite_false]
    exact h1 a ha b hb hab
  · intro b hb
    obtain ⟨w, hw, hfw⟩ := h2 b hb
    exact ⟨w, hw, by simpa [Finset.ne_of_mem_erase ((mem_bases.mp hb).1 hw)] using hfw⟩

lemma mem_bases_erase {S b : Finset E} {v : E} (hb : b ∈ bases S) (hv : v ∉ b) :
    b ∈ bases (S.erase v) := by
  obtain ⟨h1, h2, h3⟩ := mem_bases.mp hb
  exact mem_bases.mpr ⟨fun w hw => Finset.mem_erase.mpr ⟨by rintro rfl; exact hv hw, h1 hw⟩, h2, h3⟩

/-- In a minimal system every vector is in a base. -/
lemma min_in_base {S : Finset E} (hKS : IsKS S) (hmin : ∀ S' ⊂ S, ¬IsKS S') {v : E}
    (hv : v ∈ S) : ∃ b ∈ bases S, v ∈ b := by
  by_contra hno
  push Not at hno
  obtain ⟨f, ⟨h1, h2⟩, hf⟩ := erase_colouring hKS hmin hv
  refine hKS.2 ⟨f, ?_, fun b hb => h2 b (mem_bases_erase hb (hno b hb))⟩
  rintro a ha b hb hab ⟨h, h'⟩
  have ha' : a ≠ v := by rintro rfl; rw [hf] at h; exact absurd h (by simp)
  have hb' : b ≠ v := by rintro rfl; rw [hf] at h'; exact absurd h' (by simp)
  exact h1 a (Finset.mem_erase.mpr ⟨ha', ha⟩) b (Finset.mem_erase.mpr ⟨hb', hb⟩) hab ⟨h, h'⟩

/-- In a minimal system every ray `x ≠ z` of a base through `z` is orthogonal to a loose ray. -/
lemma min_label {S : Finset E} {z : E} (hKS : IsKS S) (hR : RaysDistinct S)
    (hmin : ∀ S' ⊂ S, ¬IsKS S') (hL : StarApart S z) :
    ∀ B ∈ star S z, ∀ x ∈ B, x ≠ z → (Nb S z x).Nonempty := by
  intro B hB x hx hxz
  by_contra hno
  rw [Finset.not_nonempty_iff_eq_empty] at hno
  have h0 := hKS.1
  obtain ⟨hBb, hzB⟩ := mem_star.mp hB
  obtain ⟨hBS, hB3, hBo⟩ := mem_bases.mp hBb
  have hxS := hBS hx
  obtain ⟨f, ⟨h1, h2⟩, hf⟩ := erase_colouring hKS hmin hxS
  -- `B` is the only base with `x`
  have honly : ∀ b ∈ bases S, x ∈ b → b = B := by
    intro b hb hxb
    by_cases hz : z ∈ b
    · exact bases_eq_of_two h0 hR hb hBb hz hxb hzB hx hxz.symm
    · exact absurd hxb (Finset.disjoint_left.mp
        (off_disjoint_star hL hB (mem_off.mpr ⟨hb, hz⟩)) hx)
  have hrest : ∀ b ∈ bases S, b ≠ B → ∃ v ∈ b, f v = true := fun b hb hne =>
    h2 b (mem_bases_erase hb fun h => hne (honly b hb h))
  have hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ x → b ≠ x → ⟪a, b⟫_ℝ = 0 → ¬(f a = true ∧ f b = true) :=
    fun a ha b hb ha' hb' hab =>
      h1 a (Finset.mem_erase.mpr ⟨ha', ha⟩) b (Finset.mem_erase.mpr ⟨hb', hb⟩) hab
  by_cases hcol : ∃ v ∈ B, f v = true
  · refine hKS.2 ⟨f, ?_, fun b hb => ?_⟩
    · rintro a ha b hb hab ⟨h, h'⟩
      have ha' : a ≠ x := by rintro rfl; rw [hf] at h; exact absurd h (by simp)
      have hb' : b ≠ x := by rintro rfl; rw [hf] at h'; exact absurd h' (by simp)
      exact hpair a ha b hb ha' hb' hab ⟨h, h'⟩
    · by_cases hbB : b = B
      · rw [hbB]; exact hcol
      · exact hrest b hb hbB
  · push Not at hcol
    -- no neighbour of `x` has colour 1
    have hnb : ∀ a ∈ S, ⟪a, x⟫_ℝ = 0 → f a ≠ true := by
      intro a ha hax hfa
      obtain ⟨C, hC, haC⟩ := min_in_base hKS hmin ha
      by_cases hz : z ∈ C
      · have haz : a ≠ z := by rintro rfl; exact hcol _ hzB hfa
        have hxC : x ∈ C := mem_base_of_orth h0 hR hC haC hz haz hxS
          (by rw [real_inner_comm]; exact hax) (hBo x hx z hzB hxz)
        rw [honly C hC hxC] at haC
        exact hcol a haC hfa
      · have : a ∈ Nb S z x := mem_Nb.mpr ⟨⟨C, mem_off.mpr ⟨hC, hz⟩, haC⟩, hax⟩
        rw [hno] at this
        exact absurd this (Finset.notMem_empty a)
    refine hKS.2 ⟨fun v => if v = x then true else f v, ?_, fun b hb => ?_⟩
    · intro a ha b hb hab
      by_cases ha' : a = x <;> by_cases hb' : b = x
      · subst ha'; subst hb'
        exact fun _ => h0 _ ha (inner_self_eq_zero.mp hab)
      · subst ha'
        simp only [ite_true, hb', ite_false]
        exact fun h => hnb b hb (by rw [real_inner_comm]; exact hab) h.2
      · subst hb'
        simp only [ite_true, ha', ite_false]
        exact fun h => hnb a ha hab h.1
      · simp only [ha', hb', ite_false]
        exact hpair a ha b hb ha' hb' hab
    · by_cases hbB : b = B
      · rw [hbB]; exact ⟨x, hx, by simp⟩
      · obtain ⟨v, hv, hfv⟩ := hrest b hb hbB
        have : v ≠ x := by rintro rfl; rw [hf] at hfv; exact absurd hfv (by simp)
        exact ⟨v, hv, by simpa [this] using hfv⟩

/-- A subsystem inherits the hypothesis. -/
lemma apart_mono {S' S : Finset E} {z : E} (h : S' ⊆ S) (hL : StarApart S z) : StarApart S' z :=
  fun b hb hz b' hb' hz' => hL b (bases_mono h hb) hz b' (bases_mono h hb') hz'

/-- Every system contains a minimal one. -/
lemma exists_min {S : Finset E} (hKS : IsKS S) : ∃ S' ⊆ S, IsKS S' ∧ ∀ T ⊂ S', ¬IsKS T := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : ∃ T ⊂ S, IsKS T
    · obtain ⟨T, hT, hKT⟩ := h
      obtain ⟨S', h1, h2, h3⟩ := ih T hT hKT
      exact ⟨S', h1.trans hT.subset, h2, h3⟩
    · push Not at h
      exact ⟨S, subset_rfl, hKS, h⟩

/-- **Theorem S, general form.**  In a Kochen-Specker system in which the bases through `z` share
no vector with the other bases, at least seven bases do not contain `z`.  The other bases may
share vectors with each other in any way. -/
theorem star_component (S : Finset E) (z : E) (hKS : IsKS S) (hL : StarApart S z) :
    7 ≤ (basesOff S z).card := by
  obtain ⟨S₁, hS₁, hKS₁, hR₁⟩ := exists_raysDistinct hKS
  obtain ⟨S₂, hS₂, hKS₂, hmin⟩ := exists_min hKS₁
  have hsub : S₂ ⊆ S := hS₂.trans hS₁
  have hR : RaysDistinct S₂ := fun v hv w hw => hR₁ v (hS₂ hv) w (hS₂ hw)
  have hL₂ := apart_mono hsub hL
  have hle : (basesOff S₂ z).card ≤ (basesOff S z).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (bases_mono hsub))
  refine le_trans ?_ hle
  by_contra hlt
  have h10 := ten_bases S₂ hKS₂
  have hsplit : (star S₂ z).card + (basesOff S₂ z).card = (bases S₂).card :=
    Finset.card_filter_add_card_filter_not _
  exact hlt (star_count hKS₂ hR hL₂ (by omega) (min_label hKS₂ hR hmin hL₂))

/-! ### The cell lemma -/

section Cell

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Two vectors both less than 45 degrees (as lines) from `p` are not orthogonal, in any real
inner product space. -/
lemma near_not_orth_gen {p v w : F} (hv : ‖p‖ ^ 2 * ‖v‖ ^ 2 < 2 * ⟪p, v⟫_ℝ ^ 2)
    (hw : ‖p‖ ^ 2 * ‖w‖ ^ 2 < 2 * ⟪p, w⟫_ℝ ^ 2) : ⟪v, w⟫_ℝ ≠ 0 := by
  intro h
  have hv0 : 0 < ‖v‖ ^ 2 := by
    rcases eq_or_ne v 0 with rfl | h
    · simp at hv
    · have := norm_pos_iff.mpr h; positivity
  have hw0 : 0 < ‖w‖ ^ 2 := by
    rcases eq_or_ne w 0 with rfl | h
    · simp at hw
    · have := norm_pos_iff.mpr h; positivity
  set a := ⟪p, v⟫_ℝ
  set b := ⟪p, w⟫_ℝ
  have hwv : ⟪w, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  have key := real_inner_self_nonneg (x := p - (a / ‖v‖ ^ 2) • v - (b / ‖w‖ ^ 2) • w)
  have e : ⟪p - (a / ‖v‖ ^ 2) • v - (b / ‖w‖ ^ 2) • w,
      p - (a / ‖v‖ ^ 2) • v - (b / ‖w‖ ^ 2) • w⟫_ℝ
      = ‖p‖ ^ 2 - a ^ 2 / ‖v‖ ^ 2 - b ^ 2 / ‖w‖ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      h, hwv, real_inner_self_eq_norm_sq, real_inner_comm p v, real_inner_comm p w]
    have nv : ‖v‖ ≠ 0 := by rintro h; rw [h] at hv0; norm_num at hv0
    have nw : ‖w‖ ≠ 0 := by rintro h; rw [h] at hw0; norm_num at hw0
    rw [show ⟪p, v⟫_ℝ = a from rfl, show ⟪p, w⟫_ℝ = b from rfl]
    field_simp
    ring
  rw [e] at key
  have h1 : ‖p‖ ^ 2 / 2 < a ^ 2 / ‖v‖ ^ 2 := by rw [lt_div_iff₀ hv0]; linarith
  have h2 : ‖p‖ ^ 2 / 2 < b ^ 2 / ‖w‖ ^ 2 := by rw [lt_div_iff₀ hw0]; linarith
  linarith

/-- **Cell lemma, general form.**  `S` a set of vectors of a real inner product space, `𝓑` any
family of subsets of `S` ("bases": sets that must contain a 1), such that no set `c` (the 1s) is
free of orthogonal pairs and meets every member of `𝓑`.  Split `S` into a core `K` and the rest.
If `p` is a direction such that every base not inside `K` has a vector outside `K` less than 45
degrees from `p`, then every colouring `c` of the core has a 1 that is orthogonal to one of these
vectors near `p`. -/
theorem cell_lemma (S : Set F) (𝓑 : Set (Set F)) (hS : ∀ b ∈ 𝓑, b ⊆ S)
    (huncol : ∀ c ⊆ S, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪v, w⟫_ℝ ≠ 0) → ∃ b ∈ 𝓑, Disjoint b c)
    (K : Set F) (p : F)
    (hp : ∀ b ∈ 𝓑, ¬b ⊆ K → ∃ v ∈ b, v ∉ K ∧ ‖p‖ ^ 2 * ‖v‖ ^ 2 < 2 * ⟪p, v⟫_ℝ ^ 2)
    (c : Set F) (hcK : c ⊆ S ∩ K) (hc : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪v, w⟫_ℝ ≠ 0)
    (hcb : ∀ b ∈ 𝓑, b ⊆ K → (b ∩ c).Nonempty) :
    ∃ v ∈ c, ∃ w ∈ S, w ∉ K ∧ ‖p‖ ^ 2 * ‖w‖ ^ 2 < 2 * ⟪p, w⟫_ℝ ^ 2 ∧ ⟪v, w⟫_ℝ = 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨b, hb, hd⟩ := huncol
    (c ∪ {w | w ∈ S ∧ w ∉ K ∧ ‖p‖ ^ 2 * ‖w‖ ^ 2 < 2 * ⟪p, w⟫_ℝ ^ 2})
    (Set.union_subset (fun v hv => (hcK hv).1) fun w hw => hw.1) (by
      rintro v (hv | hv) w (hw | hw) hne
      · exact hc v hv w hw hne
      · exact hno v hv w hw.1 hw.2.1 hw.2.2
      · rw [real_inner_comm]; exact hno w hw v hv.1 hv.2.1 hv.2.2
      · exact near_not_orth_gen hv.2.2 hw.2.2)
  by_cases hbK : b ⊆ K
  · obtain ⟨v, hv, hvc⟩ := hcb b hb hbK
    exact Set.disjoint_left.mp hd hv (Or.inl hvc)
  · obtain ⟨v, hv, hvK, hn⟩ := hp b hb hbK
    exact Set.disjoint_left.mp hd hv (Or.inr ⟨hS b hb hv, hvK, hn⟩)

end Cell

end StarBases
