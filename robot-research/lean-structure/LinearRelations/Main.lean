import LinearRelations.Cosines

/-!
# A linear relation on every ray leaves only square roots: main theorems (math-model 049h)

`x` is a Kochen-Specker system of least size, `K` a subfield of the real numbers, `b` a basis with inner products in `K`.
The only hypothesis that rests on a computer search is `ForcedZeroRule` (051e), and it is written where it is used.

More statements, in the files named: `component_quadratic` (Flex: one component, for any `NoCollision` set of rays),
`two_placements`, `conjugate_placement` (Global), `piece_ten`, `piece_fourteen`, `piece_normals_span`, `three_inside`,
`one_component`, `nothing_outside` (Size: any set `S` of rays that meets every base), `cos_multiquadratic`, `cos_odd`,
`cos_quadratic`, `cos_all`, `frame_coords`, `exists_frame` (Cosines: section 4).
-/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace LinearRelations

variable {V : Type} [Fintype V] {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {x : V → E}

/-! ### Sections 1 and 2 -/

/-- **The theorem.**  Every ray lies on some `K`-plane.  Then (1) each ray has projective coordinates of degree 1 (exactly the
`K`-rays) or 2 over `K`; (2) all rays of a component of the rays that are not `K`-rays have the same field `K(√D)`; (3) the field of all
coordinates is multiquadratic over `K`. -/
theorem linear_relations (hx : IsSmallestKS x) (hG : GramIn K b) (hpl : ∀ v, OnKPlane K b (x v)) :
    (∀ v, (IsKRay K b (x v) ∧ rayField K b (x v) = K) ∨ (¬IsKRay K b (x v) ∧ K.relfinrank (rayField K b (x v)) = 2)) ∧
    (∀ v, ¬IsKRay K b (x v) → ∃ D ∈ K, 0 < D ∧ √D ∉ K ∧
      ∀ w ∈ component x (kRays K b x) v, rayField K b (x w) = rootsField K {D}) ∧
    Multiquadratic K (allField K b x) := by
  have h3 := third_of_critical (OneCut.rayCritical_of_smallest hx)
  have nc := noCollision_of_smallest hx
  have two : ∀ v, ¬IsKRay K b (x v) → ∃ D ∈ K, 0 < D ∧ √D ∉ K ∧
      ∀ w ∈ component x (kRays K b x) v, rayField K b (x w) = rootsField K {D} := fun v hv =>
    component_quadratic hG hx.ks.ne_zero nc (v₀ := v) hv (h3 v) fun w _ => hpl w
  refine ⟨fun v => ?_, two, multiquadratic_of hG hx.ks.ne_zero nc h3 hpl⟩
  by_cases hv : IsKRay K b (x v)
  · exact Or.inl ⟨hv, rayField_kray hv⟩
  · obtain ⟨D, h1, h2, h3, h4⟩ := two v hv
    exact Or.inr ⟨hv, by rw [h4 v (component_self (S := kRays K b x) hv)]; exact degree_rootsField h1 h2 h3⟩

theorem gramIn_orthonormal (K : Subfield ℝ) (B : OrthonormalBasis (Fin 3) ℝ E) : GramIn K B.toBasis := fun i j => by
  rw [B.coe_toBasis, orthonormal_iff_ite.1 B.orthonormal i j]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

/-- **Any one frame.**  If every ray has a linear relation over `K` between its coordinates in the orthonormal frame `B`, all squared
cosines lie in a real multiquadratic extension of `K`. -/
theorem cosines_of_frame (hx : IsSmallestKS x) (B : OrthonormalBasis (Fin 3) ℝ E) (h : ∀ v, OnKPlane K B.toBasis (x v)) :
    ∃ M, Multiquadratic K M ∧ cosField x ≤ M :=
  ⟨_, (linear_relations hx (gramIn_orthonormal K B) h).2.2, cosField_le_all (gramIn_orthonormal K B) hx.ks.ne_zero⟩

/-- **The contrapositive.**  If the squared cosines lie in no such field, then in *every* orthonormal frame some ray has three
coordinates that are linearly independent over `K`, and its perpendicular plane contains no `K`-ray. -/
theorem independent_coordinates (hx : IsSmallestKS x) (hF : ¬∃ M, Multiquadratic K M ∧ cosField x ≤ M)
    (B : OrthonormalBasis (Fin 3) ℝ E) : ∃ v, LinearIndependent K (fun i => B.repr (x v) i) ∧
      ∀ n, IsKRay K B.toBasis n → ⟪n, x v⟫_ℝ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hF (cosines_of_frame hx B fun v => ?_)
  by_contra hv
  obtain ⟨n, hn, h0⟩ := hcon v (by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    refine hv ⟨fun i => g i, fun i => (g i).2, fun h => hi (Subtype.ext (congrFun h i)), ?_⟩
    simpa [Subfield.smul_def] using hg)
  exact hv ((onKPlane_iff (gramIn_orthonormal K B) _).2 ⟨n, hn, h0⟩)

/-- A multiquadratic extension of `ℚ` with real roots is **totally real**: every embedding in the complex numbers is real. -/
theorem totally_real {M : Subfield ℝ} (h : Multiquadratic ⊥ M) (σ : M →+* ℂ) (r : M) : ∃ s : ℝ, σ r = s := by
  obtain ⟨D, -, hD, hM⟩ := h
  let R : Subfield ℂ := Complex.ofRealHom.fieldRange
  let T : Subfield ℝ := (R.comap σ).map M.subtype
  have rat : ∀ q : ℚ, (q : ℝ) ∈ T := fun q => ⟨(q : M), by
    show σ (q : M) ∈ R
    rw [map_ratCast]; exact ⟨(q : ℝ), by simp⟩, by simp⟩
  have bot : ∀ d ∈ (⊥ : Subfield ℝ), ∃ q : ℚ, (q : ℝ) = d := fun d hd => by
    have : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange := bot_le
    exact this hd
  have le : M ≤ T := by
    conv_lhs => rw [hM]
    refine Subfield.closure_le.2 ?_
    rintro s (hs | ⟨d, hd, rfl⟩)
    · obtain ⟨q, rfl⟩ := bot s hs; exact rat q
    · obtain ⟨d0, dK⟩ := hD d hd
      obtain ⟨q, rfl⟩ := bot d dK
      have mem : √(q : ℝ) ∈ M := by rw [hM]; exact Subfield.subset_closure (Or.inr ⟨_, hd, rfl⟩)
      refine ⟨⟨_, mem⟩, ?_, rfl⟩
      show σ ⟨√(q : ℝ), mem⟩ ∈ R
      have sq : (⟨√(q : ℝ), mem⟩ : M) ^ 2 = (q : M) := Subtype.ext (by simp [Real.sq_sqrt d0.le])
      have sq' : σ ⟨√(q : ℝ), mem⟩ ^ 2 = ((√(q : ℝ) : ℝ) : ℂ) ^ 2 := by
        rw [← map_pow, sq, map_ratCast, ← Complex.ofReal_pow, Real.sq_sqrt d0.le]; simp
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq' with e | e
      · exact ⟨_, e.symm⟩
      · exact ⟨-√(q : ℝ), by rw [e]; simp⟩
  obtain ⟨r', ⟨s, hs⟩, e⟩ := le r.2
  exact ⟨s, by rw [← show r' = r from Subtype.ext e]; exact hs.symm⟩

/-! ### Section 3 -/

/-- **The `K`-rays meet every base.**  No hypothesis on planes.  A component outside the `K`-rays has an even number of rays, at least
ten, and there are at least three `K`-rays (their directions next to the component span the space, `piece_normals_span`). -/
theorem known_component (hx : IsSmallestKS x) (hG : GramIn K b) (hM : MeetsBases x (kRays K b x)) {v : V}
    (hv : ¬IsKRay K b (x v)) : 10 ≤ (component x (kRays K b x) v).ncard ∧ Even (component x (kRays K b x) v).ncard ∧
      3 ≤ (kRays K b x).ncard := by
  have hc := OneCut.rayCritical_of_smallest hx
  have hO := oneInside_kRays hG hx.ks
  have p : Piece x (kRays K b x) (component x (kRays K b x) v) := piece_component hv
  exact ⟨(piece_ten hc hM hO p).1, (piece_ten hc hM hO p).2, three_inside hc hM hO p⟩

/-- **At most thirty rays.**  Every component outside the `K`-rays has at least fourteen rays, there is at most one, one quadratic
extension of `K` is enough for all coordinates, and with at most thirteen rays outside none is needed. -/
theorem known_thirty (hR : ForcedZeroRule) (hx : IsSmallestKS x) (hG : GramIn K b) (hM : MeetsBases x (kRays K b x))
    (hn : Fintype.card V ≤ 30) :
    (∀ v, ¬IsKRay K b (x v) → 14 ≤ (component x (kRays K b x) v).ncard) ∧
    ((orthGraph x).induce (kRays K b x)ᶜ).Preconnected ∧
    (∃ D ∈ K, 0 < D ∧ allField K b x = rootsField K {D}) ∧
    (Fintype.card V ≤ (kRays K b x).ncard + 13 → ∀ v, IsKRay K b (x v)) := by
  have hc := OneCut.rayCritical_of_smallest hx
  have hO := oneInside_kRays hG hx.ks
  exact ⟨fun v hv => piece_fourteen hR hc hM hO (piece_component (S := kRays K b x) hv) hn, one_component hR hc hM hO hn,
    known_quadratic hR hG hx hM hn, fun h v => known_all hR hG hx hM hn h v⟩

/-! ### Section 4 -/

/-- **Squared cosines.**  `Y` contains a base with a ray in each of its planes and an interior ray, and meets every base; `K` is the field of
the squared cosines within `Y`, `F` that of all.  `F/K` is multiquadratic; if `[F : K]` is odd it is 1; for at most thirty rays
`[F : K] ≤ 2`, and `F = K` if at most thirteen rays are outside `Y`. -/
theorem relative_cosines (hx : IsSmallestKS x) {Y : Set V} (f : Frame x Y) (hY : MeetsBases x Y) :
    Multiquadratic (partField x Y) (cosField x) ∧
    (Odd ((partField x Y).relfinrank (cosField x)) → cosField x = partField x Y) ∧
    (ForcedZeroRule → Fintype.card V ≤ 30 → (partField x Y).relfinrank (cosField x) ≤ 2 ∧
      (Fintype.card V ≤ Y.ncard + 13 → cosField x = partField x Y)) := by
  refine ⟨cos_multiquadratic hx f hY, cos_odd hx f hY, fun hR hn => ⟨?_, cos_all hR hx f hY hn⟩⟩
  obtain ⟨D, h1, h2, e⟩ := cos_quadratic hR hx f hY hn
  rw [e]; exact degree_le_two h1 h2

end LinearRelations
