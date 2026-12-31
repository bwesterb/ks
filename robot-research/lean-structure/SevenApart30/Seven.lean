import SevenApart30.Budget

/-!
# Six remaining bases on at most thirty rays satisfy `Six` (math-model 056e, sections 2 and 3)
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos

namespace SevenApart30

section Count
variable {W : Type} [Fintype W] {y : W → E} {A : Finset (Finset W)} {e : Fin 3 → E}

/-- 027c for any line: at least nine listed bases avoid it. -/
lemma line_bound [Nonempty W] (hy : Cutting.IsRays y) (hA : Realizes y A) (hK : VectorUncolourable y A) (p : E) :
    SixResidual.mult y A p + 9 ≤ A.card := by
  by_cases h : ∃ v, OnLine y p v
  · obtain ⟨v, hv⟩ := h
    have h1 : SixResidual.mult y A p = times A v := by
      unfold SixResidual.mult times
      congr 1; ext t
      simp only [Finset.mem_filter, and_congr_right_iff]
      exact fun _ => ⟨fun ⟨w, hw, h⟩ => onLine_unique hy hv h ▸ hw, fun h => ⟨_, h, hv⟩⟩
    rw [h1]; exact ray_bound hA hy hK v
  · have h1 : SixResidual.mult y A p = 0 := by
      unfold SixResidual.mult
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)
      rintro ⟨v, -, hv⟩; exact h ⟨v, hv⟩
    have := ray_bound hA hy hK (Classical.arbitrary W)
    omega

lemma Listing.card {κ : Type*} [Fintype κ] {b : κ → Fin 3 → W} (B : Listing y A e b) :
    (residual y A e).card = Fintype.card κ := by
  rw [← Finset.card_univ]
  refine (Finset.card_bij (fun k _ => Finset.univ.image (b k)) (fun k _ => B.mem k) (fun k _ l _ => B.one k l) fun t ht => ?_).symm
  obtain ⟨k, hk⟩ := B.all t ht
  exact ⟨k, Finset.mem_univ _, hk⟩

/-- The frame is listed, if its rays are present and all bases through an axis are listed. -/
lemma frame_listed (hy : Cutting.IsRays y) (he : Orthonormal ℝ e) (hax : ∀ i, ∃ v, OnLine y (e i) v)
    (full : ∀ t ∈ allBases y, (∃ i, ∃ v ∈ t, OnLine y (e i) v) → t ∈ A) : Listed y A e := by
  choose p hp using hax
  have pi : Function.Injective p := fun j k h => by
    by_contra hjk
    exact (ax_of_onLine he (hy.ne_zero _) (hp j)).1 (by rw [h]; exact (ax_of_onLine he (hy.ne_zero _) (hp k)).2 j hjk)
  refine ⟨Finset.univ.image p, full _ (isBase_iff.2 ⟨by rw [Finset.card_image_of_injective _ pi]; rfl, ?_⟩)
    ⟨0, p 0, Finset.mem_image_of_mem _ (Finset.mem_univ _), hp 0⟩, fun i => ⟨p i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hp i⟩⟩
  intro v hv w hw hvw
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨r, hr⟩ := hp j; obtain ⟨s, hs⟩ := hp k
  rw [hr, hs, real_inner_smul_left, real_inner_smul_right, he.2 fun e => hvw (by rw [e]), mul_zero, mul_zero]

end Count

variable {V : Type} [Fintype V] {x : V → E} {L : Finset (Finset V)} {e : Fin 3 → E}

/-- Interior rays, plane rays and axes: every ray is counted at most once. -/
lemma count_rays (M : Finset Vec) : (M.filter Interior).card + ∑ i, (M.filter (Pl i)).card + ∑ i, (M.filter (Ax i)).card ≤ M.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin 3)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have ip : ∀ i, Interior u → ¬Pl i u := fun i h h' => h i h'.1
  have ia : ∀ i, Interior u → ¬Ax i u := fun i h h' => by obtain ⟨j, hj⟩ := exists_ne i; exact h j (h'.2 j hj)
  have pp : ∀ i j, i ≠ j → Pl i u → ¬Pl j u := fun i j hij h h' => hij (Pl.unique h h')
  have pa : ∀ i j, Pl i u → ¬Ax j u := fun i j h h' => by
    obtain ⟨k, h1, h2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * -; revert i j; decide
    exact h.2 k h1 (h'.2 k h2)
  have aa : ∀ i j, i ≠ j → Ax i u → ¬Ax j u := fun i j hij h h' => h.1 (h'.2 i hij)
  by_cases hI : Interior u
  · simp [hI, ip _ hI, ia _ hI]
  by_cases hP : ∃ i, Pl i u
  · obtain ⟨i, hi⟩ := hP
    have h2 := fun j => pa i j hi
    simp only [hI, h2, if_false]
    fin_cases i
    · have a : Pl 0 u := hi
      simp [a, pp 0 1 (by decide) a, pp 0 2 (by decide) a]
    · have a : Pl 1 u := hi
      simp [a, pp 1 0 (by decide) a, pp 1 2 (by decide) a]
    · have a : Pl 2 u := hi
      simp [a, pp 2 0 (by decide) a, pp 2 1 (by decide) a]
  push Not at hP
  simp only [hI, hP, if_false]
  by_cases a : Ax 0 u
  · simp [a, aa 0 1 (by decide) a, aa 0 2 (by decide) a]
  by_cases b : Ax 1 u
  · simp [a, b, aa 1 2 (by decide) b]
  by_cases c : Ax 2 u <;> simp [a, b, c]

variable {κ : Type*} {b : κ → Fin 3 → V}

/-- An interior ray that is kept belongs to a remaining base. -/
lemma kept_interior (hT : Realizes x L) (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) (B : Listing x L e b) {v : V}
    (h : Kept x L e v) (hv : Interior (at_ x e v)) : ∃ k j, b k j = v := by
  rcases h with ⟨i, hi⟩ | ⟨t, ht, hvt⟩
  · obtain ⟨j, hj⟩ := exists_ne i
    exact absurd ((ax_of_onLine he (hx.ne_zero v) hi).2 j hj) (hv j)
  · have hr : t ∈ residual x L e := mem_residual.2 ⟨ht, fun w hw i hi => by
      have a := ax_of_onLine he (hx.ne_zero w) hi
      by_cases hwv : w = v
      · subst hwv; obtain ⟨j, hj⟩ := exists_ne i; exact hv j (a.2 j hj)
      · exact hv i (a.zero ((orth_iff he).1 ((hT t ht).2.2 w hw v hvt hwv)))⟩
    obtain ⟨k, rfl⟩ := B.all t hr
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hvt
    exact ⟨k, j, hj⟩

/-- A base without an axis has at most one ray in a plane. -/
lemma one_plane (hT : Realizes x L) (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) (B : Listing x L e b) (k : κ) (i : Fin 3)
    {j j' : Fin 3} (h : Pl i (fam x e b k j)) (h' : Pl i (fam x e b k j')) : j = j' := by
  by_contra hj
  obtain ⟨l, h1, h2⟩ : ∃ l : Fin 3, j ≠ l ∧ j' ≠ l := by clear h h' hj; revert j j'; decide
  exact B.no_axis hT he k l i (ax_of_two (coords_ne he (hx.ne_zero _)) h h' (B.orth hT he k hj) (B.orth hT he k h1) (B.orth hT he k h2))

/-- A plane ray of a listed base belongs to a remaining base, or the base contains the axis and a perpendicular plane ray. -/
lemma plane_known (hT : Realizes x L) (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) (B : Listing x L e b) {i : Fin 3} {v : V}
    {t : Finset V} (ht : t ∈ L) (hvt : v ∈ t) (hv : Pl i (at_ x e v)) :
    (∃ k j, b k j = v) ∨ ∃ w ∈ t, Pl i (at_ x e w) ∧ ⟪x v, x w⟫_ℝ = 0 := by
  by_cases hr : t ∈ residual x L e
  · obtain ⟨k, rfl⟩ := B.all t hr
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hvt
    exact Or.inl ⟨k, j, hj⟩
  right
  rw [mem_residual] at hr; push Not at hr
  obtain ⟨a, ha, l, hl⟩ := hr ht
  have ax := ax_of_onLine he (hx.ne_zero a) hl
  have av : a ≠ v := by
    rintro rfl
    obtain ⟨k, h1, h2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ l := by clear * -; revert i l; decide
    exact hv.2 k h1 (ax.2 k h2)
  have li : l = i := by
    by_contra hli
    exact hv.2 l hli (ax.zero ((orth_iff he).1 ((hT t ht).2.2 a ha v hvt av)))
  subst li
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (s := t.erase a) (by rw [Finset.card_erase_of_mem ha, (hT t ht).1]; norm_num) v
  obtain ⟨hwa, hw⟩ := Finset.mem_erase.1 hw
  have o := (hT t ht).2.2 v hvt w hw hwv.symm
  have z := ax.zero ((orth_iff he).1 ((hT t ht).2.2 a ha w hw hwa.symm))
  refine ⟨w, hw, ?_, o⟩
  rcases hv.of_dot ((orth_iff he).1 o) (coords_ne he (hx.ne_zero w)) with a' | a' | a'
  exacts [absurd z (a' l), a', absurd z a'.1]

/-- **Sections 2 and 3 of 056e**: six remaining bases, four of them with three interior rays, on at most thirty rays. -/
theorem six_of (H : FourteenInterior) (hx : Cutting.IsRays x) (hT : Realizes x L) (hK : VectorUncolourable x L)
    (hn : Fintype.card V ≤ 30) (he : Orthonormal ℝ e) {b : Fin 6 → Fin 3 → V} (B : Listing x L e b) {g : Fin 4 → Fin 6} (hg : Function.Injective g)
    (hgi : ∀ m j, Interior (fam x e b (g m) j)) : ∃ N m k, Six (fam x e b) N m k := by
  have : Nonempty V := ⟨b 0 0⟩
  have : Nonempty (New x L e) := ⟨lift B 0 0⟩
  have hy := new_rays (L := L) hx he
  have hA := new_realizes hx hT he B
  have hKA := new_uncolourable hT hK B
  have BA := new_listing B
  have hax := new_axis (x := x) (L := L) (e := e)
  have full : ∀ t ∈ allBases (newRay x L e), (∃ i, ∃ v ∈ t, OnLine (newRay x L e) (e i) v) → t ∈ newList B :=
    fun t h1 h2 => Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2⟩)
  let N := planeRays (newRay x L e) e
  let mu : Fin 3 → ℕ := fun i => SixResidual.mult (newRay x L e) (newList B) (e i)
  have pc : ∀ i, 2 * mu i = (paired (N i)).card + 2 := fun i => paired_card hy hA he hax full i
  have lb : ∀ i, mu i + 9 ≤ (newList B).card := fun i => line_bound hy hA hKA (e i)
  have rc := residual_card hA hy he
  rw [BA.card, if_pos (frame_listed hy he hax full), Fintype.card_fin, Fin.sum_univ_three] at rc
  change 6 + (mu 0 + mu 1 + mu 2) = _ at rc
  have pl : Planes (fam x e b) N := planes_of hy he (lift B)
  have di : ∀ k l, k ≠ l → ∀ j j' i i', fam x e b k j = fam x e b l j' → fam x e b k i = fam x e b l i' → i = j := by
    intro k l hkl j j' i i' h1 h2
    have h1 : b k j = b l j' := at_inj hx he h1
    have h2 : b k i = b l i' := at_inj hx he h2
    by_contra hij
    exact hkl (B.one _ _ (EssentialBases.eq_of_common hx hT (B.base k) (B.base l) ((B.inj k).ne hij) (B.mem_base k i) (B.mem_base k j)
      (h2 ▸ B.mem_base l i') (h1 ▸ B.mem_base l j')))
  have kn : ∀ i, ∀ u ∈ N i, (∃ k j, fam x e b k j = u) ∨ ∃ h ∈ N i, dot u h = 0 := fun i u hu => by
    obtain ⟨v | j, hv, rfl⟩ := mem_planeRays.1 hu
    · have hv : Pl i (at_ x e v.1) := hv
      rcases v.2 with ⟨j, hj⟩ | ⟨t, ht, hvt⟩
      · exfalso
        have a := ax_of_onLine he (hx.ne_zero v.1) hj
        obtain ⟨k, h1, h2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * -; revert i j; decide
        exact hv.2 k h1 (a.2 k h2)
      · rcases plane_known hT hx he B ht hvt hv with ⟨k, j, hj⟩ | ⟨w, hw, h1, h2⟩
        · exact Or.inl ⟨k, j, congrArg (at_ x e) hj⟩
        · exact Or.inr ⟨at_ x e w, mem_planeRays.2 ⟨old w (Or.inr ⟨t, ht, hw⟩), h1, rfl⟩, (orth_iff he).1 h2⟩
    · exfalso
      have a : Ax (j : Fin 3) (coords e (e j)) := ⟨by simp [coords, he.ne_zero], fun l hl => he.2 hl⟩
      obtain ⟨k, h1, h2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * -; generalize (j : Fin 3) = j; revert i j; decide
      exact hv.2 k h1 (a.2 k h2)
  have bl : Blocked (fam x e b) N := blocked_of hy hA hKA he BA
  have we : ∀ i, Weights (fam x e b) (N i) i := weights_of hy hA hKA he BA
  -- the original list
  have hL : ∀ i, SixResidual.mult x L (e i) + 9 ≤ L.card := fun i => line_bound hx hT hK (e i)
  have rL := residual_card hT hx he
  rw [B.card, Fintype.card_fin, Fin.sum_univ_three] at rL
  have abs0 : ∀ i, Absent x e i → SixResidual.mult x L (e i) = 0 ∧ ¬Listed x L e := fun i h => by
    constructor
    · unfold SixResidual.mult
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => ?_)
      rintro ⟨v, -, hv⟩; exact h v hv
    · rintro ⟨t, -, ht⟩; obtain ⟨v, -, hv⟩ := ht i; exact h v hv
  have one_absent : ∀ i j, Absent x e i → Absent x e j → i = j := fun i j hi hj => by
    by_contra hij
    obtain ⟨z1, nl⟩ := abs0 i hi
    obtain ⟨z2, -⟩ := abs0 j hj
    rw [if_neg nl] at rL
    have h0 := hL 0; have h1 := hL 1; have h2 := hL 2
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at z1 z2; omega)
  -- all rays
  let M : Finset Vec := Finset.univ.image (at_ x e)
  have cM : M.card ≤ 30 := Finset.card_image_le.trans hn
  let R := (Finset.univ.image fun p : Fin 6 × Fin 3 => fam x e b p.1 p.2).filter Interior
  have hR : R.card ≤ (M.filter Interior).card := Finset.card_le_card fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h1
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h2⟩
  have old_of : ∀ i, ∀ h ∈ N i, ∃ v, Kept x L e v ∧ at_ x e v = h ∧ Pl i h := fun i h hh => by
    obtain ⟨v | j, hv, rfl⟩ := mem_planeRays.1 hh
    · exact ⟨v.1, v.2, rfl, hv⟩
    · exfalso
      have a : Ax (j : Fin 3) (coords e (e j)) := ⟨by simp [coords, he.ne_zero], fun l hl => he.2 hl⟩
      obtain ⟨k, h1, h2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * -; generalize (j : Fin 3) = j; revert i j; decide
      exact hv.2 k h1 (a.2 k h2)
  have hN : ∀ i, (N i).card ≤ (M.filter (Pl i)).card := fun i => Finset.card_le_card fun h hh => by
    obtain ⟨v, -, rfl, hv⟩ := old_of i h hh
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hv⟩
  have hX : ∀ i, ¬Absent x e i → 1 ≤ (M.filter (Ax i)).card := fun i h => by
    unfold Absent at h; push Not at h
    obtain ⟨v, hv⟩ := h
    exact Finset.card_pos.2 ⟨at_ x e v, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ax_of_onLine he (hx.ne_zero v) hv⟩⟩
  have cr := count_rays M
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at cr
  have hR0 := hR; have n0 := hN 0; have n1 := hN 1; have n2 := hN 2
  -- fourteen interior rays
  have m14 : 14 ≤ R.card := by
    have ks : IsKS fun v : {v // Kept x L e v} => x v := by
      refine ⟨fun v => hx.ne_zero v, fun v w hvw => hx.not_parallel v w fun e => hvw (Subtype.ext e), fun c hc => ?_⟩
      obtain ⟨t, ht, miss⟩ := hK {v | ∃ h : Kept x L e v, (⟨v, h⟩ : {v // Kept x L e v}) ∈ c} (by
        rintro v ⟨h, hv⟩ w ⟨h', hw⟩ hvw
        exact hc _ hv _ hw fun e => hvw (congrArg Subtype.val e))
      obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 (hT t ht).1
      have ho := (hT _ ht).2.2
      have kept : ∀ z ∈ ({u, v, w} : Finset V), Kept x L e z := fun z hz => Or.inr ⟨_, ht, hz⟩
      refine ⟨⟨u, kept u (by simp)⟩, ⟨v, kept v (by simp)⟩, ⟨w, kept w (by simp)⟩, fun e => uv (congrArg Subtype.val e),
        fun e => uw (congrArg Subtype.val e), fun e => vw (congrArg Subtype.val e), ho u (by simp) v (by simp) uv,
        ho u (by simp) w (by simp) uw, ho v (by simp) w (by simp) vw, fun h => miss u (by simp) ⟨_, h⟩,
        fun h => miss v (by simp) ⟨_, h⟩, fun h => miss w (by simp) ⟨_, h⟩⟩
    refine (H _ ks ((Fintype.card_subtype_le _).trans hn) e he).trans ?_
    refine Finset.card_le_card_of_injOn (fun v => at_ x e v.1) (fun v hv => ?_) fun v _ w _ h => Subtype.ext (at_inj hx he h)
    have hv := (Finset.mem_filter.1 hv).2
    obtain ⟨k, j, hkj⟩ := kept_interior hT hx he B v.2 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(k, j), Finset.mem_univ _, by simp only [fam, hkj]⟩, hv⟩
  have psub : ∀ i, (paired (N i)).card ≤ (N i).card := fun i => Finset.card_filter_le _ _
  -- the plane of an absent axis has at most one ray
  have thin : ∀ i, Absent x e i → (N i).card ≤ 1 := by
    intro i hi
    let O := (Finset.univ.image g)ᶜ
    have cO : O.card = 2 := by rw [Finset.card_compl, Finset.card_image_of_injective _ hg]; rfl
    let F : Fin 6 → Finset Vec := fun k => (Finset.univ.image (fam x e b k)).filter (Pl i)
    have F1 : ∀ k, (F k).card ≤ 1 := fun k => Finset.card_le_one.2 fun u hu v hv => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
      obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 h1'
      rw [one_plane hT hx he B k i h2 h2']
    have Fout : ∀ k, (∃ h, h ∈ F k) → k ∈ O := fun k ⟨h, hh⟩ => Finset.mem_compl.2 fun hk => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hh
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h1
      exact hgi m j i h2.1
    have sub : N i ⊆ O.biUnion F := fun h hh => by
      obtain ⟨v, kv, rfl, hv⟩ := old_of i h hh
      rcases kv with ⟨j, hj⟩ | ⟨t, ht, hvt⟩
      · exfalso
        have a := ax_of_onLine he (hx.ne_zero v) hj
        obtain ⟨k, h1, h2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * -; revert i j; decide
        exact hv.2 k h1 (a.2 k h2)
      · have hr : t ∈ residual x L e := mem_residual.2 ⟨ht, fun w hw j hj => by
          have a := ax_of_onLine he (hx.ne_zero w) hj
          by_cases hji : i = j
          · subst hji; exact hi w hj
          · by_cases hwv : w = v
            · subst hwv
              obtain ⟨k, h1, h2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * -; revert i j; decide
              exact hv.2 k h1 (a.2 k h2)
            · exact hv.2 j (Ne.symm hji) (a.zero ((orth_iff he).1 ((hT t ht).2.2 w hw v hvt hwv)))⟩
        obtain ⟨k, rfl⟩ := B.all t hr
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hvt
        have : at_ x e (b k j) ∈ F k := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem (fam x e b k) (Finset.mem_univ j), hv⟩
        exact Finset.mem_biUnion.2 ⟨k, Fout k ⟨_, this⟩, this⟩
    by_contra h2
    -- both other bases have a ray in the plane, so at most four bases are untouched
    have far4 : (far (fam x e b) i).card ≤ 4 := by
      have : far (fam x e b) i ⊆ Finset.univ.image g := fun k hk => by
        by_contra hkg
        have kO : k ∈ O := Finset.mem_compl.2 hkg
        have F0 : F k = ∅ := Finset.eq_empty_of_forall_notMem fun h hh => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hh
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h1
          exact (Finset.mem_filter.1 hk).2 j h2.1
        have a := Finset.card_le_card sub
        have b1 := (Finset.card_biUnion_le (s := O) (t := F))
        rw [← Finset.add_sum_erase _ _ kO, F0, Finset.card_empty, zero_add] at b1
        have b2 : ∑ k ∈ O.erase k, (F k).card ≤ (O.erase k).card * 1 := Finset.sum_le_card_nsmul _ _ _ fun k _ => F1 k
        rw [Finset.card_erase_of_mem kO, cO] at b2
        omega
      exact (Finset.card_le_card this).trans (by rw [Finset.card_image_of_injective _ hg]; rfl)
    -- so the three rays of a triple need three different plane rays
    have need : ∀ j, ∃ h ∈ N i, dot h (fam x e b (g 0) j) = 0 := fun j => by
      by_contra hno
      push Not at hno
      have a := (we i).alone (g 0) j (hgi 0 j) hno
      have : 1 ≤ ((far (fam x e b) i).filter fun l => ∃ j', fam x e b l j' = fam x e b (g 0) j).card :=
        Finset.card_pos.2 ⟨g 0, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => hgi 0 j i⟩, j, rfl⟩⟩
      omega
    choose f hf hf' using need
    have fi : Function.Injective f := fun j j' hjj => by
      by_contra hne
      obtain ⟨l, h1, h2⟩ : ∃ l : Fin 3, j ≠ l ∧ j' ≠ l := by clear * -; revert j j'; decide
      have sm := same_of_dot (pl.plane i _ (hf j)) (hf' j) (by rw [hjj]; exact hf' j')
      -- two orthogonal rays with parallel projections: the third one lies in the plane
      have p := pl.plane i _ (hf j)
      have o1 := B.orth hT he (g 0) h1
      have o2 := B.orth hT he (g 0) h2
      have o3 := B.orth hT he (g 0) hne
      have q1 := hf' j
      have q2 : dot (f j) (fam x e b (g 0) j') = 0 := by rw [hjj]; exact hf' j'
      obtain ⟨j₁, k₁, n1, n2, n3, -, hd⟩ := three i
      have s1 := sm j₁ k₁ n1 n2
      have wi := hgi 0 l i
      have vj := hgi 0 j' j₁
      have uu := EssentialBases.dot_self_ne (coords_ne he (hx.ne_zero (b (g 0) j)))
      change dot (fam x e b (g 0) j) (fam x e b (g 0) j) ≠ 0 at uu
      rw [hd] at o1 o2 o3 uu
      generalize fam x e b (g 0) j = u at *
      generalize fam x e b (g 0) j' = v at *
      generalize fam x e b (g 0) l = w at *
      have e1 : v i * u j₁ = u i * v j₁ := mul_left_cancel₀ wi (by linear_combination u j₁ * o2 - v j₁ * o1 - w k₁ * s1)
      exact uu ((mul_eq_zero.1 (show v j₁ * (u i * u i + u j₁ * u j₁ + u k₁ * u k₁) = 0 by
        linear_combination u j₁ * o3 - u i * e1 - u k₁ * s1)).resolve_left vj)
    have : 3 ≤ (N i).card := by
      have := Finset.card_le_card (s := Finset.univ.image f) (t := N i) fun h hh => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hh; exact hf j
      rwa [Finset.card_image_of_injective _ fi] at this
    have a := Finset.card_le_card sub
    have b1 := (Finset.card_biUnion_le (s := O) (t := F))
    have b2 : ∑ k ∈ O, (F k).card ≤ O.card * 1 := Finset.sum_le_card_nsmul _ _ _ fun k _ => F1 k
    omega
  have p0 := pc 0; have p1 := pc 1; have p2 := pc 2
  have s0 := psub 0; have s1 := psub 1; have s2 := psub 2
  have l0 := lb 0; have l1 := lb 1; have l2 := lb 2
  by_cases hab : ∃ i, Absent x e i
  · obtain ⟨i, hi⟩ := hab
    have others : ∀ j, j ≠ i → 1 ≤ (M.filter (Ax j)).card := fun j hj => hX j fun h => hj (one_absent j i h hi)
    have t1 := thin i hi
    have e0 : (N i).card = 0 → N i = ∅ := Finset.card_eq_zero.1
    have ax2 : 2 ≤ (M.filter (Ax 0)).card + (M.filter (Ax 1)).card + (M.filter (Ax 2)).card := by
      fin_cases i
      · have := others 1 (by decide); have := others 2 (by decide); omega
      · have := others 0 (by decide); have := others 2 (by decide); omega
      · have := others 0 (by decide); have := others 1 (by decide); omega
    refine ⟨N, R.card, fun i => mu i - 1, pl, kn, di, bl, we, rfl, fun i => ?_, ⟨m14, ?_⟩, fun j k hjk => ?_, ?_, fun h17 => ?_⟩
    · have := pc i; change (paired (N i)).card = _; omega
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at t1 <;> omega
    · fin_cases j <;> fin_cases k <;> first
        | exact absurd rfl hjk
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; omega)
    · by_cases hz : (N i).card = 0
      · right
        refine ⟨?_, i, e0 hz⟩
        omega
      · left
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at t1 hz ⊢ <;> omega
    · exfalso
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at t1 <;> omega
  · push Not at hab
    have x0 := hX 0 (hab 0); have x1 := hX 1 (hab 1); have x2 := hX 2 (hab 2)
    refine ⟨N, R.card, fun i => mu i - 1, pl, kn, di, bl, we, rfl, fun i => ?_, ⟨m14, ?_⟩, fun j k hjk => ?_, Or.inl ?_, fun h17 => ?_⟩
    · have := pc i; change (paired (N i)).card = _; omega
    · omega
    · fin_cases j <;> fin_cases k <;> first
        | exact absurd rfl hjk
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; omega)
    · omega
    · have q : ∀ i, (N i).card ≤ (paired (N i)).card := fun i => by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
      intro i h hh
      have := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (q i)
      rw [← this] at hh
      exact (Finset.mem_filter.1 hh).2

end SevenApart30
