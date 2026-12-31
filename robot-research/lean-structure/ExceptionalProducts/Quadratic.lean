import ExceptionalProducts.Shapes
import LinearRelations.Main
/-!
# Section 3 of 050c: one real quadratic field

From `LinearRelations` (049h, finished): `kRays ⊥ β x`, the rays with rational coordinate ratios in the basis `β`; `component x S v`; `allField ⊥ β x`, the field
of all coordinate ratios; `known_component`, `known_thirty`.  The only hypothesis is `ForcedZeroRule` (the searches of 051e), and only where at most
30 rays are used.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts LinearRelations
open CosineField (cosField cosSq)

namespace ExceptionalProducts

variable {V : Type} [Fintype V] {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

theorem repr_co (p : E) (i : Fin 3) : b.toBasis.repr p i = co b p i := by
  rw [OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]; rfl

theorem kray_of_ratio {K : Subfield ℝ} {p : E} {j : Fin 3} (hj : co b p j ≠ 0) (h : ∀ i, co b p i / co b p j ∈ K) : IsKRay K b.toBasis p :=
  ⟨fun e => hj (by rw [e]; simp [co]), _, inv_ne_zero hj, fun i => by rw [repr_co, ← div_eq_inv_mul]; exact h i⟩

theorem ratio_sign {K : Subfield ℝ} {s t : ℝ} (ht : t ≠ 0) (h : |s| = |t|) : s / t ∈ K := by
  rcases abs_eq_abs.1 h with rfl | rfl
  · rw [div_self ht]; exact K.one_mem
  · rw [neg_div, div_self ht]; exact K.neg_mem K.one_mem

theorem kray_ax {K : Subfield ℝ} {p : E} {i : Fin 3} (h : Ax i (co b p)) : IsKRay K b.toBasis p :=
  kray_of_ratio b h.1 fun j => by
    by_cases e : j = i
    · subst e; rw [div_self h.1]; exact K.one_mem
    · rw [h.2 j e, zero_div]; exact K.zero_mem

/-- A diagonal is rational. -/
theorem kray_diag {K : Subfield ℝ} {p : E} {i : Fin 3} (h : Pl i (co b p)) (e : ∀ j k, j ≠ i → k ≠ i → |co b p j| = |co b p k|) : IsKRay K b.toBasis p := by
  obtain ⟨j, k, d⟩ := ex_D i
  refine kray_of_ratio b (h.2 j d.1.symm) fun l => ?_
  by_cases q : l = i
  · subst q; rw [h.1, zero_div]; exact K.zero_mem
  · exact ratio_sign (h.2 j d.1.symm) (e l j q d.1.symm)

/-- `Xᵢ(u)` with `u` in `K`. -/
theorem kray_isX {K : Subfield ℝ} {p : E} {i : Fin 3} {u : ℝ} (h : IsX b p i u) (hu : u ∈ K) : IsKRay K b.toBasis p := by
  obtain ⟨j, k, d⟩ := ex_D i
  have I := h.interior
  have pr := h.param b d.1.symm
  obtain ⟨-, c, hc, e1, e2⟩ := h
  refine kray_of_ratio b (I j) fun l => ?_
  by_cases q : l = i
  · subst q
    have a : |co b p l / co b p j| = u := by rw [abs_div]; exact pr
    rcases abs_choice (co b p l / co b p j) with g | g <;> rw [g] at a
    · rw [a]; exact hu
    · rw [show co b p l / co b p j = -u by linarith]; exact K.neg_mem hu
  · exact ratio_sign (I j) (by rw [e2 l q, e2 j d.1.symm])

omit [Fintype V] in
/-- **Every base has a ray with rational coordinate ratios.** -/
theorem meets (h0 : ∀ v, x v ≠ 0) (he : EqualInBases b x) (K : Subfield ℝ) : MeetsBases x (kRays K b.toBasis x) := by
  intro u v w uv uw vw
  have sy : ∀ {v w : V}, ⟪x v, x w⟫_ℝ = 0 → ⟪x w, x v⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have inner : ∀ {u v w : V}, Interior b (x u) → ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 →
      IsKRay K b.toBasis (x u) ∨ IsKRay K b.toBasis (x v) ∨ IsKRay K b.toBasis (x w) := by
    intro u v w hu uv uw vw
    rcases base_kinds b h0 hu uv uw vw with ⟨hv, hw⟩ | ⟨hv, i, hw⟩ | ⟨hw, i, hv⟩
    · obtain ⟨i, _, _, -, h, -⟩ := interior_base b he hu hv hw uv uw vw
      exact .inl (kray_isX b h (K.div_mem K.one_mem (ofNat_mem K 2)))
    · exact .inr (.inr (kray_diag b hw (side_base b he hw hu hv uv uw vw).1))
    · exact .inr (.inl (kray_diag b hv (side_base b he hv hu hw uw uv (sy vw)).1))
  show IsKRay _ _ _ ∨ IsKRay _ _ _ ∨ IsKRay _ _ _
  rcases kind b (h0 u) with ⟨i, ku⟩ | ⟨i, ku⟩ | ku
  · exact .inl (kray_ax b ku)
  · rcases kind b (h0 v) with ⟨j, kv⟩ | ⟨j, kv⟩ | kv
    · exact .inr (.inl (kray_ax b kv))
    · rcases kind b (h0 w) with ⟨k, kw⟩ | ⟨k, kw⟩ | kw
      · exact .inr (.inr (kray_ax b kw))
      · have a1 := (orth_co b).1 uv.2; have a2 := (orth_co b).1 uw.2; have a3 := (orth_co b).1 vw.2
        have := pl_pl ku kv a1; subst this
        have := pl_pl kv kw a3; subst this
        obtain ⟨j, l, d⟩ := ex_D k
        rw [d.dot, ku.1] at a1 a2; rw [d.dot, kv.1] at a3
        exact (flat3 (a := co b (x v) j) (b := co b (x v) l) (c := co b (x w) j) (d := co b (x w) l) (x := co b (x u) j) (y := co b (x u) l)
          (kv.2 l d.2.1.symm) (kw.2 l d.2.1.symm) (ku.2 j d.1.symm) (by linarith) (by linarith) (by linarith)).elim
      · have := inner kw (sy uw.2) (sy vw.2) uv.2; tauto
    · have := inner kv (sy uv.2) vw.2 uw.2; tauto
  · exact inner ku uv.2 uw.2 vw.2

/-- **One quadratic extension**, at most 30 rays, a smallest system, any frame: either all rays have rational coordinate ratios, or the other rays form one
component with at least 14 rays; all coordinate ratios lie in one field `ℚ(√D)`, `D` positive and rational (`⊥` is the field of the rational numbers in `ℝ`). -/
theorem one_field (hR : ForcedZeroRule) (hx : IsSmallestKS x) (h30 : Fintype.card V ≤ 30) (he : EqualInBases b x) :
    (∀ v, ¬IsKRay ⊥ b.toBasis (x v) → 14 ≤ (component x (kRays ⊥ b.toBasis x) v).ncard) ∧
    ((orthGraph x).induce (kRays ⊥ b.toBasis x)ᶜ).Preconnected ∧
    (∃ D ∈ (⊥ : Subfield ℝ), 0 < D ∧ allField ⊥ b.toBasis x = rootsField ⊥ {D}) ∧
    (Fintype.card V ≤ (kRays ⊥ b.toBasis x).ncard + 13 → ∀ v, IsKRay ⊥ b.toBasis (x v)) :=
  known_thirty hR hx (gramIn_orthonormal ⊥ b) (meets b hx.ks.ne_zero he ⊥) h30

omit [Fintype V] in
/-- No three of the rays that are not rational are pairwise orthogonal. -/
theorem no_triangle (h0 : ∀ v, x v ≠ 0) (he : EqualInBases b x) {u v w : V} (hu : ¬IsKRay ⊥ b.toBasis (x u)) (hv : ¬IsKRay ⊥ b.toBasis (x v))
    (hw : ¬IsKRay ⊥ b.toBasis (x w)) : ¬((orthGraph x).Adj u v ∧ (orthGraph x).Adj u w ∧ (orthGraph x).Adj v w) := fun h => by
  rcases meets b h0 he ⊥ u v w h.1 h.2.1 h.2.2 with q | q | q
  exacts [hu q, hv q, hw q]

/-- **Seven bases with two private rays**: if some ray is not rational there are at least seven bases that contain two rays that lie in no other base. -/
theorem seven_bases (hR : ForcedZeroRule) (hx : IsSmallestKS x) (h30 : Fintype.card V ≤ 30) (he : EqualInBases b x)
    {v : V} (hv : ¬IsKRay ⊥ b.toBasis (x v)) :
    ∃ T : Finset (Finset V), 7 ≤ T.card ∧ ∀ t ∈ T, (orthGraph x).IsNClique 3 t ∧
      ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ ∀ t', (orthGraph x).IsNClique 3 t' → (p ∈ t' ∨ q ∈ t') → t' = t := by
  classical
  have hc := OneCut.rayCritical_of_smallest hx
  have hM := meets b hx.ks.ne_zero he ⊥
  have hO := oneInside_kRays (gramIn_orthonormal ⊥ b) hx.ks
  have hC := piece_component (x := x) (S := kRays ⊥ b.toBasis x) hv
  obtain ⟨m, h, P⟩ := exists_pairing hc hM hO
  have hD : ∀ w, w ∈ (component x (kRays ⊥ b.toBasis x) v).toFinset ↔ w ∈ component x (kRays ⊥ b.toBasis x) v := fun w => Set.mem_toFinset
  have h1 := card_pairs P hC _ hD
  have h14 := piece_fourteen hR hc hM hO hC h30
  rw [Set.ncard_eq_toFinset_card'] at h14
  refine ⟨(component x (kRays ⊥ b.toBasis x) v).toFinset.image P.base, by omega, fun t ht => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ht
  have hw := hC.sub w ((hD w).1 hw)
  have own : ∀ {p}, p ∉ kRays ⊥ b.toBasis x → ∀ t', (orthGraph x).IsNClique 3 t' → p ∈ t' → t' = P.base p := by
    intro p hp t' h3 hpt
    have h3' := SimpleGraph.is3Clique_iff.1 h3
    obtain ⟨a, c, d, ac, ad, cd, rfl⟩ := h3'
    have fin : ∀ {q r}, (orthGraph x).Adj p q → (orthGraph x).Adj p r → (orthGraph x).Adj q r → ({p, q, r} : Finset V) = P.base p := by
      intro q r pq pr qr
      rcases P.base_of hM hp pq pr qr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ext z <;> simp only [Pairing.mem_base, Finset.mem_insert, Finset.mem_singleton] <;> tauto
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpt
    rcases hpt with rfl | rfl | rfl
    · exact fin ac ad cd
    · rw [← fin ac.symm cd ad]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [← fin ad.symm cd.symm ac]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  refine ⟨P.base_clique hw, w, P.mem_base.2 (.inl rfl), m w, P.mem_base.2 (.inr (.inl rfl)), (P.vm w hw).ne, fun t' h3 h => ?_⟩
  rcases h with h | h
  · exact own hw t' h3 h
  · rw [own (P.mS w hw) t' h3 h, P.base_m hw]

/-! ### The field of squared cosines -/

omit [Fintype V] in
/-- The square of a coordinate ratio lies in `F`, in an actual basis. -/
theorem ratio_sq_mem (h0 : ∀ v, x v ≠ 0) (hb : ActualBasis b x) (v : V) (i j : Fin 3) : (co b (x v) i / co b (x v) j) ^ 2 ∈ cosField x := by
  have n : ‖x v‖ ^ 2 ≠ 0 := by have := norm_ne_zero_iff.2 (h0 v); positivity
  have := (cosField x).div_mem (co_sq_mem b hb v i) (co_sq_mem b hb v j)
  rwa [div_div_div_cancel_right₀ n, ← div_pow] at this

omit [Fintype V] in
/-- **Recovering `u`**: `Xᵢ(u)` and a diagonal in another plane `j` give `u ∈ F`. -/
theorem param_mem (h0 : ∀ v, x v ≠ 0) (hb : ActualBasis b x) {v n : V} {i j : Fin 3} {u : ℝ} (hv : IsX b (x v) i u) (ne : j ≠ i)
    (hn : Pl j (co b (x n))) (e : ∀ k l, k ≠ j → l ≠ j → |co b (x n) k| = |co b (x n) l|) : u ∈ cosField x := by
  obtain ⟨k, d⟩ := ex_D2 ne
  have I := hv.interior
  have vk : co b (x v) k ≠ 0 := I k
  have ni := hn.2 i d.1.symm
  set F := cosField x with hF
  set r := co b (x v) i / co b (x v) k with hr
  have r2 : r ^ 2 ∈ F := ratio_sq_mem b h0 hb v i k
  obtain ⟨ε, he, hk⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ co b (x n) k = ε * co b (x n) i := by
    rcases abs_eq_abs.1 (e k i d.2.1.symm d.1.symm) with q | q
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have ee : ε ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have eF : ε ∈ F := by rcases he with rfl | rfl; exacts [F.one_mem, F.neg_mem F.one_mem]
  have nn : ‖x v‖ ^ 2 ≠ 0 := by have := norm_ne_zero_iff.2 (h0 v); positivity
  have c1 : cosSq (x v) (x n) ∈ F := Subfield.subset_closure ⟨v, n, rfl⟩
  have c2 := F.div_mem c1 (co_sq_mem b hb v k)
  have val : cosSq (x v) (x n) / (co b (x v) k ^ 2 / ‖x v‖ ^ 2) = (r + ε) ^ 2 / 2 := by
    have n1 : ‖x n‖ ^ 2 = 2 * co b (x n) i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← co_dot b, d.dot, hn.1, hk]; linear_combination co b (x n) i ^ 2 * ee
    have i1 : ⟪x v, x n⟫_ℝ = co b (x n) i * (co b (x v) i + ε * co b (x v) k) := by rw [← co_dot b, d.dot, hn.1, hk]; ring
    unfold cosSq
    have n2 := norm_ne_zero_iff.2 (h0 v)
    rw [n1, i1, hr]; field_simp
  rw [val] at c2
  have rF : r ∈ F := by
    have : r = ε * (((r + ε) ^ 2 / 2) * 2 - r ^ 2 - 1) / 2 := by linear_combination (-r) * ee + (- ε / 2) * ee
    rw [this]
    exact F.div_mem (F.mul_mem eF (F.sub_mem (F.sub_mem (F.mul_mem c2 (ofNat_mem F 2)) r2) F.one_mem)) (ofNat_mem F 2)
  have a : |r| = u := by rw [hr, abs_div]; exact hv.param b d.2.2.symm
  rw [← a]; rcases abs_choice r with g | g <;> rw [g]
  exacts [rF, F.neg_mem rF]

/-- **The field of squared cosines is exactly the field of coordinates**, in an actual basis of a smallest system.  No bound on the number of rays, no search. -/
theorem fields_eq (hx : IsSmallestKS x) (hb : ActualBasis b x) (he : EqualInBases b x) : allField ⊥ b.toBasis x = cosField x := by
  classical
  have h0 := hx.ks.ne_zero
  have hG := gramIn_orthonormal ⊥ b
  refine le_antisymm (allField_le bot_le fun v₀ => ?_) (cosField_le_all hG h0)
  by_cases hv₀ : IsKRay ⊥ b.toBasis (x v₀)
  · rw [rayField_kray hv₀]; exact bot_le
  set S := kRays ⊥ b.toBasis x with hS
  have hc := OneCut.rayCritical_of_smallest hx
  have hM : MeetsBases x S := meets b h0 he ⊥
  have hO : OneInside x S := oneInside_kRays hG hx.ks
  have hC := piece_component (x := x) (S := S) (v := v₀) hv₀
  set C := component x S v₀ with hCd
  have T : Thick x := thick_of_critical hx.ks hc.needed
  have third := LinearRelations.third_of_critical hc
  obtain ⟨m, h, P⟩ := exists_pairing hc hM hO
  obtain ⟨D, hD, -, -, hf⟩ := component_quadratic hG h0 (noCollision_of_smallest hx) (v₀ := v₀) hv₀ (third v₀)
    fun w hw => (onKPlane_iff hG _).2 ⟨x (h w), P.hS w (hC.sub w hw), by rw [real_inner_comm]; exact (P.vh w (hC.sub w hw)).2⟩
  -- it is enough to find one ray of the component with coordinates in `F`
  suffices ∃ w ∈ C, IsKRay (cosField x) b.toBasis (x w) by
    obtain ⟨w, hw, k⟩ := this
    rw [hf v₀ (component_self (x := x) (S := S) hv₀), ← hf w hw]
    refine Subfield.closure_le.2 ?_
    rintro r (hr | ⟨i, j, rfl⟩)
    · exact (bot_le : (⊥ : Subfield ℝ) ≤ _) hr
    · obtain ⟨-, r, r0, q⟩ := k
      rw [← mul_div_mul_left _ _ r0]; exact (cosField x).div_mem (q i) (q j)
  by_contra no
  push Not at no
  -- an interior ray of the component has a diagonal in its own plane
  have sy : ∀ {v w : V}, ⟪x v, x w⟫_ℝ = 0 → ⟪x w, x v⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have dia : ∀ w ∈ C, Interior b (x w) → ∃ i u, IsX b (x w) i u ∧ Pl i (co b (x (h w))) ∧
      ∀ k l, k ≠ i → l ≠ i → |co b (x (h w)) k| = |co b (x (h w)) l| := by
    intro w hw hi
    have hwS := hC.sub w hw
    have a1 := (P.vm w hwS).2; have a2 := (P.vh w hwS).2; have a3 := (P.mh w hwS).2
    rcases base_kinds b h0 hi a1 a2 a3 with ⟨p, q⟩ | ⟨p, i, q⟩ | ⟨p, i, q⟩
    · obtain ⟨i, _, _, -, g, -⟩ := interior_base b he hi p q a1 a2 a3
      exact absurd (kray_isX b g ((⊥ : Subfield ℝ).div_mem (Subfield.one_mem _) (ofNat_mem _ 2))) hwS
    · obtain ⟨g1, u, g2, -⟩ := side_base b he q hi p a1 a2 a3; exact ⟨i, u, g2, q, g1⟩
    · exact absurd (kray_diag b q (side_base b he q hi p a2 a1 (sy a3)).1) (P.mS w hwS)
  -- a plane ray of the component has the axis as its normal, and an interior neighbour in the component
  have pla : ∀ w ∈ C, ∀ l, Pl l (co b (x w)) → Ax l (co b (x (h w))) ∧ ∃ z ∈ C, Interior b (x z) ∧ ⟪x w, x z⟫_ℝ = 0 := by
    intro w hw l kl
    have hwS := hC.sub w hw
    obtain ⟨a, r, r0, ha⟩ := hb l
    have axa : Ax l (co b (x a)) := by
      have e : ∀ t, co b (x a) t = r * (if t = l then 1 else 0) := fun t => by
        rw [ha, co_smul]; unfold co; rw [b.inner_eq_ite]
      exact ⟨by rw [e]; simpa using r0, fun t ht => by rw [e]; simp [ht]⟩
    have oa : ⟪x w, x a⟫_ℝ = 0 := by
      obtain ⟨j, k, d⟩ := ex_D l
      rw [orth_co b, d.dot, kl.1, axa.2 j d.1.symm, axa.2 k d.2.1.symm]; ring
    have aS : a ∈ S := kray_ax b axa
    have ah := P.normal w hwS a aS ⟨ne_of_orth h0 oa, oa⟩
    refine ⟨ah ▸ axa, ?_⟩
    obtain ⟨j, k, d⟩ := ex_D l
    obtain ⟨z, oz, iz⟩ := interior_neighbour b T w (i := j) (j := k) (k := l) d.r1 kl.1 (kl.2 j d.1.symm) (kl.2 k d.2.1.symm)
    refine ⟨z, hC.closed w hw z (fun zS => ?_) ⟨ne_of_orth h0 oz, oz⟩, iz, oz⟩
    have := P.normal w hwS z zS ⟨ne_of_orth h0 oz, oz⟩
    rw [this, ← ah] at iz
    exact iz j (axa.2 j d.1.symm)
  obtain ⟨w₀, hw₀, i₀, u₀, I₀⟩ : ∃ w ∈ C, ∃ i u, IsX b (x w) i u := by
    have hw := component_self (x := x) (S := S) hv₀
    rcases kind b (h0 v₀) with ⟨i, k⟩ | ⟨i, k⟩ | k
    · exact absurd (kray_ax b k) hv₀
    · obtain ⟨-, z, hz, iz, -⟩ := pla v₀ hw i k
      obtain ⟨i, u, g, -⟩ := dia z hz iz; exact ⟨z, hz, i, u, g⟩
    · obtain ⟨i, u, g, -⟩ := dia v₀ hw k; exact ⟨v₀, hw, i, u, g⟩
  have only : ∀ w ∈ C, Interior b (x w) → ∃ u, IsX b (x w) i₀ u ∧ Pl i₀ (co b (x (h w))) := by
    intro w hw hi
    obtain ⟨i, u, g1, g2, g3⟩ := dia w hw hi
    by_cases q : i = i₀
    · subst q; exact ⟨u, g1, g2⟩
    · exact absurd (kray_isX b I₀ (param_mem b h0 hb I₀ q g2 g3)) (no w₀ hw₀)
  obtain ⟨v, hv, s, hs, vs, nz⟩ := piece_normals_span hc hM hO hC (d := b i₀) (b.orthonormal.ne_zero i₀)
  have hvS := hC.sub v hv
  rw [P.normal v hvS s hs vs] at nz
  rcases kind b (h0 v) with ⟨l, k⟩ | ⟨l, k⟩ | k
  · exact hvS (kray_ax b k)
  · obtain ⟨ax, z, hz, iz, oz⟩ := pla v hv l k
    have : l = i₀ := by by_contra q; exact nz (ax.2 i₀ (Ne.symm q))
    subst this
    obtain ⟨u, g, -⟩ := only z hz iz
    obtain ⟨j, k', d⟩ := ex_D l
    have e := (ex_zero_iff (k.2 j d.1.symm) (k.2 k' d.2.1.symm)).1 (pl_diag d k ((isX_iff b).1 ⟨u, g⟩) ((orth_co b).1 oz))
    refine hvS (kray_diag b k fun a c ha hc => ?_)
    rcases d.cov a with rfl | rfl | rfl <;> rcases d.cov c with rfl | rfl | rfl <;> first | rfl | exact e | exact e.symm | exact absurd rfl ha | exact absurd rfl hc
  · obtain ⟨u, -, g⟩ := only v hv k
    exact nz g.1

/-- **Statement 2 of 050c**: at most 30 rays, a smallest system, an actual basis: the field of squared cosines is `ℚ(√D)`, `D` a positive rational number
(equal to `ℚ` if `D` is a square), and it is the field of all coordinate ratios. -/
theorem cosField_quadratic (hR : ForcedZeroRule) (hx : IsSmallestKS x) (h30 : Fintype.card V ≤ 30) (hb : ActualBasis b x) (he : EqualInBases b x) :
    ∃ D ∈ (⊥ : Subfield ℝ), 0 < D ∧ cosField x = rootsField ⊥ {D} ∧ allField ⊥ b.toBasis x = cosField x := by
  obtain ⟨D, h1, h2, h3⟩ := (one_field b hR hx h30 he).2.2.1
  exact ⟨D, h1, h2, by rw [← fields_eq b hx hb he, h3], fields_eq b hx hb he⟩

end ExceptionalProducts
