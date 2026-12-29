import StarBases.General

/-!
# Theorem S: proofs of the statements of `StarBases/Statement.lean`
-/

open scoped InnerProductSpace Classical

namespace StarBases

open TenBases

/-- **Theorem S.** -/
theorem theoremS : TheoremS := fun S z hKS hL =>
  star_component S z hKS fun b hb hz b' hb' hz' =>
    (hL b hb hz).2 b' hb' (by rintro rfl; exact hz hz')

/-- `∑ k v = 3 T`. -/
lemma sum_k (S : Finset E) : ∑ v ∈ S, k S v = 3 * (bases S).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := bases S)
    (fun v b => v ∈ b)
  have h2 : ∀ b ∈ bases S, (Finset.bipartiteBelow (fun v b => v ∈ b) S b).card = 3 := by
    intro b hb
    obtain ⟨h1, h3, -⟩ := mem_bases.mp hb
    refine (congrArg Finset.card (Finset.ext fun v => ?_)).trans h3
    simp only [Finset.mem_bipartiteBelow]
    exact ⟨fun h => h.2, fun h => ⟨h1 h, h⟩⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm] at h
  exact h

/-- **Counting form of Theorem S.** -/
theorem theoremS_count : TheoremSCount := by
  intro S z hKS hin hlt
  have hpos : ∀ v ∈ S, 1 ≤ k S v := fun v hv => by
    obtain ⟨b, hb, hvb⟩ := hin v hv
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hvb⟩⟩
  have hsum := sum_k S
  have hz : z ∈ S := by
    by_contra hz
    have : k S z = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b hb h => hz ?_)
      exact (mem_bases.mp hb).1 h
    have : S.card ≤ ∑ v ∈ S, k S v := by simpa using Finset.card_nsmul_le_sum S (k S) 1 hpos
    omega
  -- every other ray is in one base only
  have hone : ∀ v ∈ S, v ≠ z → k S v ≤ 1 := by
    intro v hv hvz
    by_contra h
    have hv' : v ∈ S.erase z := Finset.mem_erase.mpr ⟨hvz, hv⟩
    have e1 := Finset.add_sum_erase S (k S) hz
    have e2 := Finset.add_sum_erase (S.erase z) (k S) hv'
    have e3 : ((S.erase z).erase v).card ≤ ∑ w ∈ (S.erase z).erase v, k S w := by
      simpa using Finset.card_nsmul_le_sum ((S.erase z).erase v) (k S) 1
        fun w hw => hpos w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hz] at e3
    omega
  have hL : ∀ b ∈ bases S, z ∉ b → IsLoose S b := by
    refine fun b hb hzb => ⟨hb, fun b' hb' hne => Finset.disjoint_left.mpr fun v hv hv' => ?_⟩
    have := hone v ((mem_bases.mp hb).1 hv) (by rintro rfl; exact hzb hv)
    exact hne (Finset.card_le_one.mp this b' (Finset.mem_filter.mpr ⟨hb', hv'⟩) b
      (Finset.mem_filter.mpr ⟨hb, hv⟩))
  have h7 := theoremS S z hKS hL
  have hsplit : k S z + (basesOff S z).card = (bases S).card :=
    Finset.card_filter_add_card_filter_not _
  omega

/-- **29 rays, 11 bases: no ray in five bases.** -/
theorem no_five_star : NoFiveStar := by
  intro S hKS hin hn hT z
  by_contra h
  have := theoremS_count S z hKS hin (by omega)
  omega

/-! ### The versions for graphs -/

section Graph

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {x : V → E}

lemma ks_inj (hKS : TriangleRules.IsKS x) : Function.Injective x := by
  intro v w h
  by_contra hne
  exact hKS.not_parallel v w hne 1 (by rw [one_smul, h])

lemma inj_image (hx : Function.Injective x) :
    Function.Injective (fun t : Finset V => t.image x) := Finset.image_injective hx

/-- The triangles of the orthogonality graph are the bases. -/
lemma bases_image (hx : Function.Injective x) :
    bases (Finset.univ.image x)
      = ((TriangleRules.orthGraph x).cliqueFinset 3).image (fun t => t.image x) := by
  ext b
  rw [mem_bases, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨t, -, rfl⟩ := Finset.subset_image_iff.mp h1
    refine ⟨t, ?_, rfl⟩
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
    rw [Finset.card_image_of_injective _ hx] at h2
    refine ⟨fun v hv w hw hne => ⟨hne, ?_⟩, h2⟩
    exact h3 _ (Finset.mem_image_of_mem x hv) _ (Finset.mem_image_of_mem x hw)
      fun h => hne (hx h)
  · rintro ⟨t, ht, rfl⟩
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at ht
    refine ⟨Finset.image_subset_image (Finset.subset_univ _), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hx, ht.2]
    · intro v' hv' w' hw' hne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
      exact (ht.1 hv hw fun h => hne (by rw [h])).2

/-- A system in the sense of `lean-rules` is one in the sense of `lean-ten-bases`. -/
lemma isKS_image (hKS : TriangleRules.IsKS x) : IsKS (Finset.univ.image x) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hv
    exact hKS.ne_zero v
  · rintro ⟨f, h1, h2⟩
    have hx := ks_inj hKS
    obtain ⟨u, v, w, huv, huw, hvw, o1, o2, o3, n1, n2, n3⟩ :=
      hKS.uncolourable {v | f (x v) = true} fun v hv w hw _ h =>
        h1 (x v) (by simp) (x w) (by simp) h ⟨hv, hw⟩
    have hb : ({x u, x v, x w} : Finset E) ∈ bases (Finset.univ.image x) := by
      rw [bases_image hx]
      refine Finset.mem_image.mpr ⟨{u, v, w}, ?_, by simp [Finset.image_insert]⟩
      exact TriangleRules.tri_of_adj (G := TriangleRules.orthGraph x) ⟨huv, o1⟩ ⟨huw, o2⟩ ⟨hvw, o3⟩
    obtain ⟨a, ha, hfa⟩ := h2 _ hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact n1 hfa
    · exact n2 hfa
    · exact n3 hfa

lemma mem_image_iff (hx : Function.Injective x) {t : Finset V} {z : V} :
    x z ∈ t.image x ↔ z ∈ t := by
  simp [hx.eq_iff]

/-- **Theorem S for graphs.** -/
theorem theoremS_graph : TheoremSGraph := by
  intro V _ x z hKS hL
  have hx := ks_inj hKS
  have h := theoremS (Finset.univ.image x) (x z) (isKS_image hKS) ?_
  · refine h.trans (le_of_eq ?_)
    unfold basesOff
    rw [bases_image hx, Finset.filter_image, Finset.card_image_of_injective _ (inj_image hx)]
    simp only [mem_image_iff hx]
  · intro b hb hz
    refine ⟨hb, fun b' hb' hne => ?_⟩
    rw [bases_image hx] at hb hb'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hb'
    rw [mem_image_iff hx] at hz
    exact (Finset.disjoint_image hx).mpr (hL t ht hz t' ht' fun h => hne (by rw [h]))

/-- **29 rays, 11 bases, for graphs.** -/
theorem no_five_star_graph : NoFiveStarGraph := by
  intro V _ x hKS hn hin hT z
  have hx := ks_inj hKS
  have h := no_five_star (Finset.univ.image x) (isKS_image hKS) ?_ ?_ ?_ (x z)
  · refine (le_of_eq ?_).trans h
    unfold k
    rw [bases_image hx, Finset.filter_image, Finset.card_image_of_injective _ (inj_image hx)]
    simp only [mem_image_iff hx]
  · intro v hv
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨t, ht, hvt⟩ := hin v
    exact ⟨t.image x, by rw [bases_image hx]; exact Finset.mem_image_of_mem _ ht,
      Finset.mem_image_of_mem x hvt⟩
  · rw [Finset.card_image_of_injective _ hx, Finset.card_univ, hn]
  · rw [bases_image hx, Finset.card_image_of_injective _ (inj_image hx), hT]

end Graph

end StarBases
