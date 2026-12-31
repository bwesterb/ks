import LinearRelations.Global
import LinearRelations.Size
import CosineField.Main

/-! # Known rays that meet every base, and squared cosines (049h, sections 3 and 4) -/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace LinearRelations

variable {V : Type} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {x : V → E}

/-! ### All `K`-rays together -/

theorem oneInside_kRays (hG : GramIn K b) (hx : IsKS x) : OneInside x (kRays K b x) := by
  intro v hv p hp q hq h1 h2
  by_contra hne
  exact hv (kray_of_two hG (hx.ne_zero v) hp hq (hx.not_parallel p q hne) h1.2 h2.2)

theorem onKPlane_kray (hG : GramIn K b) {p : E} (hp : IsKRay K b p) : OnKPlane K b p := by
  obtain ⟨q, kq, q0, c, -, rfl⟩ := hp.vec
  obtain ⟨e, _, ke, _, qe, _, hi⟩ := exists_plane hG kq q0
  refine (onKPlane_iff hG _).2 ⟨e, isKRay_iff.2 ⟨?_, e, ke, 1, (one_smul _ _).symm⟩, ?_⟩
  · rintro rfl; exact one_ne_zero (hi 1 0 (by simp)).1
  · rw [real_inner_smul_right, real_inner_comm, qe, mul_zero]

/-- If the `K`-rays meet every base, every ray lies on a `K`-plane. -/
theorem planes_of_meets [Fintype V] (hG : GramIn K b) (hx : OneCut.RayCritical x) (hM : MeetsBases x (kRays K b x)) (v : V) :
    OnKPlane K b (x v) := by
  by_cases hv : v ∈ kRays K b x
  · exact onKPlane_kray hG hv
  · obtain ⟨p, q, h1, h2, h3⟩ := Critical.in_triangle ⟨hx.ks.uncol, hx.needed⟩ v
    rcases hM v p q h1 h2 h3 with h | h | h
    · exact absurd h hv
    · exact (onKPlane_iff hG _).2 ⟨_, h, h1.symm.2⟩
    · exact (onKPlane_iff hG _).2 ⟨_, h, h2.symm.2⟩

theorem rootsField_square : rootsField K {1} = K := by
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    rintro r (hr | ⟨-, rfl, rfl⟩)
    exacts [hr, by rw [Real.sqrt_one]; exact K.one_mem]
  · exact fun r hr => Subfield.subset_closure (Or.inl hr)

theorem allField_known (h : ∀ v, v ∈ kRays K b x) : allField K b x = K :=
  le_antisymm (allField_le le_rfl fun v => (rayField_kray (h v)).le) fun _ hr => Subfield.subset_closure (Or.inl hr)

/-- **One quadratic extension is enough** for at most thirty rays, if the `K`-rays meet every base. -/
theorem known_quadratic [Fintype V] (hR : ForcedZeroRule) (hG : GramIn K b) (hx : IsSmallestKS x)
    (hM : MeetsBases x (kRays K b x)) (hn : Fintype.card V ≤ 30) :
    ∃ D ∈ K, 0 < D ∧ allField K b x = rootsField K {D} := by
  have hc := OneCut.rayCritical_of_smallest hx
  by_cases hall : ∀ v, v ∈ kRays K b x
  · exact ⟨1, K.one_mem, one_pos, by rw [rootsField_square, allField_known hall]⟩
  push Not at hall
  obtain ⟨v₀, h₀⟩ := hall
  obtain ⟨D, h1, h2, -, h4⟩ := component_quadratic hG hx.ks.ne_zero (noCollision_of_smallest hx) h₀ (third_of_critical hc v₀)
    fun v _ => planes_of_meets hG hc hM v
  have le : K ≤ rootsField K {D} := fun r hr => Subfield.subset_closure (Or.inl hr)
  refine ⟨D, h1, h2, le_antisymm (allField_le le fun v => ?_) ?_⟩
  · by_cases hv : v ∈ kRays K b x
    · rw [rayField_kray hv]; exact le
    · exact (h4 v ⟨h₀, hv, one_component hR hc hM (oneInside_kRays hG hx.ks) hn _ _⟩).le
  · rw [← h4 v₀ (component_self h₀)]; exact rayField_le_all v₀

/-- **No extension is needed** if at most thirteen rays are not `K`-rays. -/
theorem known_all [Fintype V] (hR : ForcedZeroRule) (hG : GramIn K b) (hx : IsSmallestKS x)
    (hM : MeetsBases x (kRays K b x)) (hn : Fintype.card V ≤ 30) (hS : Fintype.card V ≤ (kRays K b x).ncard + 13) (v : V) :
    IsKRay K b (x v) :=
  nothing_outside hR (OneCut.rayCritical_of_smallest hx) hM (oneInside_kRays hG hx.ks) hn hS v

/-! ### Squared cosines from coordinates -/

theorem smul_cosSq {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (p q : E) : cosSq (c • p) (d • q) = cosSq p q := by
  unfold cosSq
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, show c ^ 2 * (d ^ 2 * ⟪p, q⟫_ℝ ^ 2) = (c ^ 2 * d ^ 2) * ⟪p, q⟫_ℝ ^ 2 by ring,
    show c ^ 2 * ‖p‖ ^ 2 * (d ^ 2 * ‖q‖ ^ 2) = (c ^ 2 * d ^ 2) * (‖p‖ ^ 2 * ‖q‖ ^ 2) by ring,
    mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hd))]

theorem cosSq_kray (hG : GramIn K b) {p q : E} (hp : IsKRay K b p) (hq : IsKRay K b q) : cosSq p q ∈ K := by
  obtain ⟨p', kp, -, c, hc, rfl⟩ := hp.vec
  obtain ⟨q', kq, -, d, hd, rfl⟩ := hq.vec
  rw [smul_cosSq hc hd, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact K.div_mem (K.pow_mem (kp.inner hG kq) 2) (K.mul_mem (kp.inner hG kp) (kq.inner hG kq))

theorem kray_allField (h0 : ∀ v, x v ≠ 0) (v : V) : IsKRay (allField K b x) b (x v) := by
  obtain ⟨j, hj⟩ : ∃ j, b.repr (x v) j ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 v (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  exact ⟨h0 v, _, inv_ne_zero hj, fun i => by rw [← div_eq_inv_mul]; exact Subfield.subset_closure (Or.inr ⟨v, i, j, rfl⟩)⟩

/-- All squared cosines lie in the field of the projective coordinates, in every basis with `D` over `K`. -/
theorem cosField_le_all (hG : GramIn K b) (h0 : ∀ v, x v ≠ 0) : cosField x ≤ allField K b x := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨v, w, rfl⟩
  exact cosSq_kray (fun i j => Subfield.subset_closure (Or.inl (hG i j))) (kray_allField h0 v) (kray_allField h0 w)

/-! ### The coordinates of 049b -/

/-- The basis along the axes in which the coordinate `i` is divided by that of the unit vector of `u`. -/
theorem exists_basis {e : Fin 3 → E} (he : IsAxes e) {u : E} (hu : Interior e u) :
    ∃ β : Module.Basis (Fin 3) ℝ E, (∀ p i, β.repr p i = coord e p i / coord e u i * ‖u‖) ∧
      ∀ i j, ⟪β i, β j⟫_ℝ = if i = j then cosSq u (e i) else 0 := by
  obtain ⟨B, hB⟩ := he.basis
  have u0 : ‖u‖ ≠ 0 := by
    intro h
    rw [norm_eq_zero] at h
    exact hu 0 (by simp [coord, h])
  have un : ∀ i, IsUnit (coord e u i / ‖u‖) := fun i => (div_ne_zero (hu i) u0).isUnit
  refine ⟨B.toBasis.isUnitSMul un, fun p i => ?_, fun i j => ?_⟩
  · rw [Module.Basis.repr_isUnitSMul, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, real_inner_comm,
      ← coord_eq hB, Units.smul_def, Units.val_inv_eq_inv_val, IsUnit.unit_spec, smul_eq_mul]
    have := hu i
    field_simp
  · rw [Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply, OrthonormalBasis.coe_toBasis, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.1 B.orthonormal i j]
    split_ifs with h
    · subst h; rw [← coord_sq]; ring
    · ring

/-- Rays that can be rescaled to inner products in `K` are `K`-rays in that basis. -/
theorem kray_of_scaled {W : Type} {z : W → E} (h : Scaled z K) (h0 : ∀ v, z v ≠ 0) {a : Fin 3 → W} (ha : IsAxes (z ∘ a)) {u : W}
    (hu : Interior (z ∘ a) (z u)) {β : Module.Basis (Fin 3) ℝ E}
    (hβ : ∀ p i, β.repr p i = coord (z ∘ a) p i / coord (z ∘ a) (z u) i * ‖z u‖) (v : W) : IsKRay K β (z v) := by
  obtain ⟨l, hl, hK⟩ := h
  have u0 := norm_ne_zero_iff.2 (h0 u)
  refine ⟨h0 v, l v / (l u * ‖z u‖), div_ne_zero (hl v) (mul_ne_zero (hl u) u0), fun i => ?_⟩
  have m := K.div_mem (hK v (a i)) (hK u (a i))
  convert m using 1
  have := hl v; have := hl u; have := hl (a i)
  have n := norm_ne_zero_iff.2 (ha.ne_zero i)
  have hi := hu i
  rw [hβ]
  simp only [coord, Function.comp] at n hi ⊢
  have hi' : ⟪z u, z (a i)⟫_ℝ ≠ 0 := fun h => hi (by rw [h, zero_div])
  field_simp

/-- **The set-up of section 4**: in suitable coordinates the matrix `D` is diagonal over `K`, the rays of `Y` are `K`-rays, and the
coordinates of all rays generate exactly `F` over `K`. -/
theorem frame_coords (h0 : ∀ v, x v ≠ 0) {Y : Set V} (f : Frame x Y) : ∃ β : Module.Basis (Fin 3) ℝ E,
    GramIn (partField x Y) β ∧ (∀ v ∈ Y, IsKRay (partField x Y) β (x v)) ∧ allField (partField x Y) β x = cosField x := by
  obtain ⟨β, h1, h2⟩ := exists_basis f.sk.axes f.sk.inter
  have le : partField x Y ≤ cosField x := Subfield.closure_mono (by rintro r ⟨v, -, w, -, rfl⟩; exact ⟨v, w, rfl⟩)
  have mem : ∀ v ∈ Y, ∀ w ∈ Y, cosSq (x v) (x w) ∈ partField x Y := fun v hv w hw => Subfield.subset_closure ⟨v, hv, w, hw, rfl⟩
  have hG : GramIn (partField x Y) β := fun i j => by
    rw [h2]; split_ifs
    · exact mem _ f.u_mem _ (f.a_mem i)
    · exact Subfield.zero_mem _
  refine ⟨β, hG, fun v hv => ?_, le_antisymm (allField_le le fun v => ?_) (cosField_le_all hG h0)⟩
  · -- the subsystem on `Y`
    let z : {v // v ∈ Y} → E := fun v => x v.1
    let s : Skeleton z := ⟨fun i => ⟨f.sk.a i, f.a_mem i⟩, fun i => ⟨f.sk.h i, f.h_mem i⟩, ⟨f.sk.u, f.u_mem⟩, f.sk.axes, f.sk.zero,
      f.sk.ne, f.sk.inter⟩
    have e : cosField z = partField x Y := by
      refine congrArg Subfield.closure (Set.ext fun r => ?_)
      constructor
      · rintro ⟨v, w, rfl⟩; exact ⟨v.1, v.2, w.1, w.2, rfl⟩
      · rintro ⟨v, hv, w, hw, rfl⟩; exact ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl⟩
    have sc := s.scaled fun v => h0 v.1
    rw [e] at sc
    exact kray_of_scaled (z := z) sc (fun v => h0 v.1) s.axes s.inter h1 ⟨v, hv⟩
  · have k := kray_of_scaled (f.sk.scaled h0) h0 f.sk.axes f.sk.inter h1 v
    rw [← rayField_kray k]
    exact Subfield.closure_mono (Set.union_subset_union_left _ le)

/-- In a smallest system every base has the rays that `Frame` asks for; so `Y` can be found for every base. -/
theorem exists_frame [Fintype V] (hx : OneCut.RayCritical x) {a : Fin 3 → V} (ha : IsAxes (x ∘ a)) : ∃ s : Skeleton x, s.a = a := by
  have hc : Critical (orthGraph x) := ⟨hx.ks.uncol, hx.needed⟩
  have adj : ∀ i j, i ≠ j → (orthGraph x).Adj (a i) (a j) := fun i j hij => by
    have o : ⟪x (a i), x (a j)⟫_ℝ = 0 := ha.orth i j hij
    exact ⟨fun e => hx.ks.ne_zero (a i) (inner_self_eq_zero.1 (by nth_rw 2 [e]; exact o)), o⟩
  have : ∀ i, ∃ h, coord (x ∘ a) (x h) i = 0 ∧ ∀ j, j ≠ i → coord (x ∘ a) (x h) j ≠ 0 := by
    intro i
    obtain ⟨j, k, ij, ik, jk, all⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by revert i; decide
    obtain ⟨h, h1, h2, h3⟩ := hc.third (adj i j ij) (adj i k ik) (adj j k jk)
    refine ⟨h, plane_ray hx.ks ha h1.symm.2 fun l e => ?_⟩
    rcases all l with rfl | rfl | rfl
    exacts [h1.ne e.symm, h2 e, h3 e]
  choose h h0 h1 using this
  obtain ⟨u, hu⟩ := exists_interior hx.ks ha
  exact ⟨⟨a, h, u, ha, h0, h1, hu⟩, rfl⟩

/-! ### Section 4 -/

section
variable [Fintype V] {Y : Set V}

omit [Fintype V] in
theorem meets_mono {S T : Set V} (h : MeetsBases x S) (hST : S ⊆ T) : MeetsBases x T := fun p q r h1 h2 h3 =>
  (h p q r h1 h2 h3).imp (@hST _) (Or.imp (@hST _) (@hST _))

/-- **`F/K` is multiquadratic** for the field `K` of the squared cosines of a set `Y` that contains a frame and meets every
base; any number of rays. -/
theorem cos_multiquadratic (hx : IsSmallestKS x) (f : Frame x Y) (hY : MeetsBases x Y) :
    Multiquadratic (partField x Y) (cosField x) := by
  obtain ⟨β, hG, hk, e⟩ := frame_coords hx.ks.ne_zero f
  have hc := OneCut.rayCritical_of_smallest hx
  rw [← e]
  exact multiquadratic_of hG hx.ks.ne_zero (noCollision_of_smallest hx) (third_of_critical hc)
    (planes_of_meets hG hc (meets_mono hY hk))

/-- **If `[F : K]` is odd, `F = K`**; any number of rays. -/
theorem cos_odd (hx : IsSmallestKS x) (f : Frame x Y) (hY : MeetsBases x Y)
    (h : Odd ((partField x Y).relfinrank (cosField x))) : cosField x = partField x Y := by
  obtain ⟨n, hn⟩ := (cos_multiquadratic hx f hY).degree
  have n0 : n = 0 := by
    by_contra h0
    rw [hn] at h
    exact Nat.not_even_iff_odd.2 h ((Nat.even_pow).2 ⟨even_two, h0⟩)
  rw [n0, pow_zero, Subfield.relfinrank_eq_one_iff] at hn
  exact le_antisymm hn (Subfield.closure_mono (by rintro r ⟨v, -, w, -, rfl⟩; exact ⟨v, w, rfl⟩))

/-- **At most thirty rays: `F = K(√D)`.** -/
theorem cos_quadratic (hR : ForcedZeroRule) (hx : IsSmallestKS x) (f : Frame x Y) (hY : MeetsBases x Y)
    (hn : Fintype.card V ≤ 30) : ∃ D ∈ partField x Y, 0 < D ∧ cosField x = rootsField (partField x Y) {D} := by
  obtain ⟨β, hG, hk, e⟩ := frame_coords hx.ks.ne_zero f
  rw [← e]
  exact known_quadratic hR hG hx (meets_mono hY hk) hn

/-- **At most thirty rays, at most thirteen outside `Y`: `F = K`.** -/
theorem cos_all (hR : ForcedZeroRule) (hx : IsSmallestKS x) (f : Frame x Y) (hY : MeetsBases x Y)
    (hn : Fintype.card V ≤ 30) (hc : Fintype.card V ≤ Y.ncard + 13) : cosField x = partField x Y := by
  obtain ⟨β, hG, hk, e⟩ := frame_coords hx.ks.ne_zero f
  rw [← e]
  refine allField_known (known_all hR hG hx (meets_mono hY hk) hn (hc.trans ?_))
  exact Nat.add_le_add_right (Set.ncard_le_ncard hk (Set.toFinite _)) 13

end

/-- `[K(√D) : K]` is 1 or 2. -/
theorem degree_le_two {D : ℝ} (hD : D ∈ K) (h0 : 0 < D) : K.relfinrank (rootsField K {D}) ≤ 2 := by
  by_cases h : √D ∈ K
  · have : rootsField K {D} = K := by
      refine le_antisymm (Subfield.closure_le.2 ?_) fun r hr => Subfield.subset_closure (Or.inl hr)
      rintro r (hr | ⟨_, hd, rfl⟩)
      exacts [hr, by rw [Set.mem_singleton_iff.1 hd]; exact h]
    rw [this, Subfield.relfinrank_self]; norm_num
  · exact (degree_rootsField hD h0 h).le

end LinearRelations
