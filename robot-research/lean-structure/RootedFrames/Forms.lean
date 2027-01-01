import RootedFrames.Main

/-!
# From systems to a finite list of start forms

READ THIS.  `permute_frame`, `act_frame`: another order and other signs of the axes, and other names of the rays, change the labels by `act`.  `start_form`: a system without a colouring, seen from a base, gives a member of
any complete list of start forms.  `forms_suffice`: if the list is complete and the search excludes each of its members, every system of the class has a colouring.
-/

open scoped InnerProductSpace
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual TwoThreefold SevenApart30
open TwelveInterior hiding pos

namespace RootedFrames

open Place

section
variable {V : Type} {x : V → E} {e : Fin 3 → E}

theorem perm_others : ∀ (ρ : Equiv.Perm (Fin 3)) (j : Fin 3), (ρ.symm (ρ j + 1) = j + 1 ∧ ρ.symm (ρ j + 2) = j + 2) ∨ (ρ.symm (ρ j + 1) = j + 2 ∧ ρ.symm (ρ j + 2) = j + 1) := by decide +kernel
theorem perm_octant : ∀ (ρ : Equiv.Perm (Fin 3)) (q : Fin 4) (i : Fin 3), (Fin.cases 0 (fun i => (ρ i).succ) q : Fin 4) = i.succ ↔ q = (ρ.symm i).succ := by decide +kernel

/-- **Another order of the axes.** -/
theorem permute_frame (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) (ρ : Equiv.Perm (Fin 3)) (v : V) : placeOf x (e ∘ ρ.symm) v = permute ρ (placeOf x e v) := by
  have at' : ∀ i, at_ x (e ∘ ρ.symm) v i = at_ x e v (ρ.symm i) := fun i => rfl
  have ne : ∀ {i j}, i ≠ ρ j → ρ.symm i ≠ j := fun h k => h (by rw [← k, Equiv.apply_symm_apply])
  unfold placeOf
  rcases place_cases (coords_ne he (h0 v)) with ⟨j, a⟩ | ⟨j, a⟩ | ⟨q, a⟩
  · rw [place_of_ax a]
    exact place_of_ax ⟨by rw [at', Equiv.symm_apply_apply]; exact a.1, fun i hi => by rw [at']; exact a.2 _ (ne hi)⟩
  · have b : Pl (ρ j) (at_ x (e ∘ ρ.symm) v) := ⟨by rw [at', Equiv.symm_apply_apply]; exact a.1, fun i hi => by rw [at']; exact a.2 _ (ne hi)⟩
    rw [place_of_pl a, place_of_pl b]
    simp only [permute]; congr 2
    rw [at', at']
    rcases perm_others ρ j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    rw [mul_comm]
  · rw [place_of_oct a]
    obtain ⟨s, hs⟩ := a
    refine place_of_oct ⟨s, fun i => ?_⟩
    have := hs (ρ.symm i)
    rw [at']; unfold SixResidual.sg at this ⊢
    simp only [perm_octant ρ q i]; exact this

/-- **Other names, another order and other signs**: the labels change by `act`. -/
theorem act_frame (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) (σ : Equiv.Perm V) (ρ : Equiv.Perm (Fin 3)) (r : Fin 4) {F : Fin 3 → V} (hF : ∀ i, OnLine x (e i) (F i)) (hs : ∀ i, σ (F (ρ i)) = F i) :
    ∃ e' : Fin 3 → E, Orthonormal ℝ e' ∧ (∀ i, OnLine (x ∘ σ) (e' i) (F i)) ∧ placeOf (x ∘ σ) e' = act σ ρ r (placeOf x e) := by
  have o : Orthonormal ℝ (e ∘ ρ.symm) := he.comp _ ρ.symm.injective
  obtain ⟨e', he', l, s⟩ := shift_frame (x := x ∘ σ) (fun v => h0 (σ v)) o r
  refine ⟨e', he', fun i => (l i _).2 ?_, funext fun v => ?_⟩
  · have k := hs (ρ.symm i); rw [Equiv.apply_symm_apply] at k
    have := hF (ρ.symm i); rw [← k] at this; exact this
  · rw [s v]; exact congrArg (shift r) (permute_frame h0 he ρ (σ v))

section
variable [Fintype V] [DecidableEq V] {F : Fin 3 → V} {L : List (V × V × V)}

omit [Fintype V] in
theorem IsSymm.iff {σ : Equiv.Perm V} {ρ : Equiv.Perm (Fin 3)} (h : IsSymm F L σ ρ) (t : Finset V) : t.map σ.toEmbedding ∈ basesOf L ↔ t ∈ basesOf L := by
  refine ⟨fun ht => ?_, h.bases t⟩
  have inj : Function.Injective fun t : Finset V => t.map σ.toEmbedding := Finset.map_injective _
  have e : (basesOf L).image (fun t => t.map σ.toEmbedding) = basesOf L :=
    Finset.eq_of_subset_of_card_le (fun u hu => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu; exact h.bases w hw) (by rw [Finset.card_image_of_injective _ inj])
  rw [← e] at ht
  obtain ⟨u, hu, k⟩ := Finset.mem_image.1 ht
  exact inj k ▸ hu

omit [Fintype V] [DecidableEq V] in
theorem clique_map (σ : Equiv.Perm V) (t : Finset V) : (orthGraph (x ∘ σ)).IsNClique 3 t ↔ (orthGraph x).IsNClique 3 (t.map σ.toEmbedding) := by
  rw [SimpleGraph.isNClique_iff, SimpleGraph.isNClique_iff, Finset.card_map]
  refine and_congr_left fun _ => ⟨fun h a ha b hb n => ?_, fun h a ha b hb n => ?_⟩
  · obtain ⟨a, ma, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha); obtain ⟨b, mb, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    exact ⟨n, (h (Finset.mem_coe.2 ma) (Finset.mem_coe.2 mb) fun k => n (by rw [k])).2⟩
  · exact ⟨n, (h (Finset.mem_coe.2 (Finset.mem_map_of_mem _ ha)) (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hb)) fun k => n (σ.injective k)).2⟩

omit [Fintype V] in
theorem Exact.comp (h : Exact x L) {σ : Equiv.Perm V} {ρ : Equiv.Perm (Fin 3)} (s : IsSymm F L σ ρ) : Exact (x ∘ σ) L := fun t => by rw [clique_map, h, s.iff]

omit [Fintype V] in
theorem coloured_comp {σ : Equiv.Perm V} {ρ : Equiv.Perm (Fin 3)} (s : IsSymm F L σ ρ) (h : Coloured (x ∘ σ) (basesOf L)) : Coloured x (basesOf L) := by
  obtain ⟨c, hc, m⟩ := h
  refine ⟨{v | σ.symm v ∈ c}, fun v hv w hw a => hc _ hv _ hw ⟨fun k => a.1 (σ.symm.injective k), ?_⟩, fun t ht => ?_⟩
  · simpa using a.2
  · have k : (t.map σ.symm.toEmbedding).map σ.toEmbedding = t := by ext v; simp
    obtain ⟨v, hv, l⟩ := m (t.map σ.symm.toEmbedding) ((s.iff _).1 (by rw [k]; exact ht))
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    exact ⟨w, hw, l⟩

/-- **A system without a colouring gives a start form in the list.**  `P`: the class of systems (for instance: critical), not changed by other names of the rays; `K`: conditions on the labels that the systems of the class
satisfy; `S`: a complete list of forms.  Then some system of the class without a colouring, the same up to names, has labels in `S`. -/
theorem start_form {P : (V → E) → Prop} (hP : ∀ x (σ : Equiv.Perm V), P x → P (x ∘ σ)) {K : (V → Place) → Prop}
    (hK : ∀ x e, Cutting.IsRays x → P x → Exact x L → ¬Coloured x (basesOf L) → Orthonormal ℝ e → (∀ i, OnLine x (e i) (F i)) → K (placeOf x e)) {S : Set (V → Place)} (hS : Complete F L K S)
    (hF : Finset.univ.image F ∈ basesOf L) (hi : Function.Injective F) (hx : Cutting.IsRays x) (px : P x) (ex : Exact x L) (hU : ¬Coloured x (basesOf L)) :
    ∃ (σ : Equiv.Perm V) (e : Fin 3 → E), Orthonormal ℝ e ∧ (∀ i, OnLine (x ∘ σ) (e i) (F i)) ∧ placeOf (x ∘ σ) e ∈ S ∧ Cutting.IsRays (x ∘ σ) ∧ P (x ∘ σ) ∧ Exact (x ∘ σ) L ∧ ¬Coloured (x ∘ σ) (basesOf L) := by
  have o : ∀ i j, i ≠ j → ⟪x (F i), x (F j)⟫_ℝ = 0 := fun i j ij =>
    (((ex _).2 hF).1 (Finset.mem_coe.2 (Finset.mem_image_of_mem F (Finset.mem_univ i))) (Finset.mem_coe.2 (Finset.mem_image_of_mem F (Finset.mem_univ j))) fun h => ij (hi h)).2
  obtain ⟨e, he, l, p⟩ := exists_passes hx (fun t ht => (ex t).2 ht) hU o
  obtain ⟨σ, ρ, r, s, m⟩ := hS _ p (hK x e hx px ex hU he l)
  obtain ⟨e', he', l', k⟩ := act_frame hx.ne_zero he σ ρ r l s.frame
  exact ⟨σ, e', he', l', k ▸ m, ⟨fun v => hx.ne_zero _, fun v w n => hx.not_parallel _ _ fun h => n (σ.injective h)⟩, hP x σ px, ex.comp s, fun h => hU (coloured_comp s h)⟩

/-- **Searching the forms suffices**: if the list `S` is complete, the systems of the class satisfy the further rules `R`, and the search excludes each form of `S`, then every system of the class with exactly these bases has a
colouring. -/
theorem forms_suffice {P : (V → E) → Prop} (hP : ∀ x (σ : Equiv.Perm V), P x → P (x ∘ σ)) {K : (V → Place) → Prop}
    (hK : ∀ x e, Cutting.IsRays x → P x → Exact x L → ¬Coloured x (basesOf L) → Orthonormal ℝ e → (∀ i, OnLine x (e i) (F i)) → K (placeOf x e)) {S : Set (V → Place)} (hS : Complete F L K S)
    {R : SimpleGraph V → (V → Place) → (Fin 3 → V → ℝ) → Prop}
    (hR : ∀ x e, Cutting.IsRays x → P x → Exact x L → ¬Coloured x (basesOf L) → Orthonormal ℝ e → (∀ i, OnLine x (e i) (F i)) → R (orthGraph x) (placeOf x e) (logOf x e))
    (search : ∀ lab ∈ S, FormExcluded F L R lab) (hF : Finset.univ.image F ∈ basesOf L) (hi : Function.Injective F) (hx : Cutting.IsRays x) (px : P x) (ex : Exact x L) : Coloured x (basesOf L) := by
  by_contra hU
  obtain ⟨σ, e, he, l, m, hx', px', ex', hU'⟩ := start_form hP hK hS hF hi hx px ex hU
  exact search _ m _ _ (placed_of hx' he l) ex' (hR _ e hx' px' ex' hU' he l) (not_coloured.1 hU')

end
end

end RootedFrames
