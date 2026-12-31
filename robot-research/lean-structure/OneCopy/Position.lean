import OneCopy.Descriptions

/-! # The final position: exact calculations over `ℤ[√2]` in the kernel (049zze) -/

open TriangleRules BowTies BalancedCuts
open scoped Classical InnerProductSpace

namespace OneCopy

variable {g U V : E ≃ₗᵢ[ℝ] E}

def zeroN : Num := ⟨0, 0⟩

/-- `v` is in a base of the list. -/
def InBase (L : List Vec) (v : Vec) : Prop := ∃ a ∈ L, dot v a = zeroN ∧ ∃ b ∈ L, dot v b = zeroN ∧ dot a b = zeroN
instance (L : List Vec) : DecidablePred (InBase L) := fun _ => inferInstanceAs (Decidable (∃ a ∈ L, _))

theorem covered_list {L : List Vec} (hL : ∀ v ∈ L, Good v) {v : Vec} (hv : Good v) : Covered rep (rays g L) (pt g v) ↔ InBase L v := by
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2, h3⟩
    obtain ⟨a, ma, rfl⟩ := mem_rays.1 ha
    obtain ⟨b, mb, rfl⟩ := mem_rays.1 hb
    exact ⟨a, ma, (orth_pt hv (hL a ma)).1 h1, b, mb, (orth_pt hv (hL b mb)).1 h2, (orth_pt (hL a ma) (hL b mb)).1 h3⟩
  · rintro ⟨a, ma, h1, b, mb, h2, h3⟩
    exact ⟨_, mem_rays.2 ⟨a, ma, rfl⟩, _, mem_rays.2 ⟨b, mb, rfl⟩, (orth_pt hv (hL a ma)).2 h1, (orth_pt hv (hL b mb)).2 h2, (orth_pt (hL a ma) (hL b mb)).2 h3⟩

/-- The bodies are determined by the copy. -/
theorem bodies_eq (U : E ≃ₗᵢ[ℝ] E) : rays U bodyV = (copy U).filter fun p => ¬Covered rep (copy U) p := by
  ext p
  constructor
  · intro h; exact Finset.mem_filter.2 ⟨body_copy h, fun k => (covered_iff (body_copy h)).1 k h⟩
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    by_contra k; exact h2 ((covered_iff h1).2 k)

theorem bodies_list {L B : List Vec} (hL : ∀ v ∈ L, Good v) (hB : ∀ v ∈ L, ¬InBase L v ↔ v ∈ B) (hs : ∀ v ∈ B, v ∈ L) (e : copy V = rays g L) : rays V bodyV = rays g B := by
  rw [bodies_eq, e]
  ext p
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨v, hv, rfl⟩ := mem_rays.1 h1
    rw [covered_list hL (hL v hv)] at h2
    exact mem_rays.2 ⟨v, (hB v hv).1 h2, rfl⟩
  · intro h
    obtain ⟨v, hv, rfl⟩ := mem_rays.1 h
    refine Finset.mem_filter.2 ⟨mem_rays.2 ⟨v, hs v hv, rfl⟩, ?_⟩
    rw [covered_list hL (hL v (hs v hv))]
    exact (hB v (hs v hv)).2 hv

/-- Two rays of `Y` and two of `R Y`: `P = (1,-1,±1)` and `D = (1,-3±2√2,0)`. -/
def FL : List Vec := [whole (-1, 1, 1), whole (1, -1, 1), turn (1, -1, 1), turn (1, 1, -1)]
/-- The four common normals of a member of `P` and a member of `D`. -/
def SL : List Vec := [cross (whole (-1, 1, 1)) (turn (1, -1, 1)), cross (whole (-1, 1, 1)) (turn (1, 1, -1)), cross (whole (1, -1, 1)) (turn (1, -1, 1)), cross (whole (1, -1, 1)) (turn (1, 1, -1))]
def UL : List Vec := YV ++ YR
/-- The 23 different rays. -/
def UL' : List Vec := YV ++ YR.filter fun v => ¬InList YV v

theorem good_UL : ∀ v ∈ UL, Good v := by decide +kernel
theorem good_YR : ∀ v ∈ YR, Good v := fun v h => good_UL v (List.mem_append_right _ h)
theorem good_FL : ∀ v ∈ FL, Good v := by decide +kernel
theorem good_SL : ∀ v ∈ SL, Good v := by decide +kernel

theorem rays_append (L L' : List Vec) : rays g (L ++ L') = rays g L ∪ rays g L' := by
  ext p; simp only [Finset.mem_union, mem_rays, List.mem_append]
  constructor
  · rintro ⟨v, h | h, e⟩
    exacts [Or.inl ⟨v, h, e⟩, Or.inr ⟨v, h, e⟩]
  · rintro (⟨v, h, e⟩ | ⟨v, h, e⟩)
    exacts [⟨v, Or.inl h, e⟩, ⟨v, Or.inr h, e⟩]

theorem rays_sub {L L' : List Vec} (h1 : ∀ v ∈ L, Good v) (h2 : ∀ v ∈ L', Good v) (h : ∀ v ∈ L, InList L' v) : rays g L ⊆ rays g L' := fun p hp => by
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp
  obtain ⟨w, hw, e⟩ := h v hv
  exact mem_rays.2 ⟨w, hw, ((pt_eq (h1 v hv) (h2 w hw)).2 e).symm⟩

theorem apart_rays {L L' : List Vec} (h1 : ∀ v ∈ L, Good v) (h2 : ∀ v ∈ L', Good v) (h : ∀ v ∈ L, ¬InList L' v) {p : Ray} (hp : p ∈ rays g L) : p ∉ rays g L' := fun k => by
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp
  obtain ⟨w, hw, e⟩ := mem_rays.1 k
  exact h v hv ⟨w, hw, (pt_eq (h1 v hv) (h2 w hw)).1 e.symm⟩

/-- The common normals `S` that belong to `X`: the set `J`. -/
noncomputable def commons (U V : E ≃ₗᵢ[ℝ] E) (X : Finset Ray) : Finset Ray := X.filter (Common U V)

/-- What is calculated, for the copies `rays g YV` and `rays g YR`. -/
structure Position (U V : E ≃ₗᵢ[ℝ] E) (g : E ≃ₗᵢ[ℝ] E) : Prop where
  union : copy U ∪ copy V = rays g UL
  bodies : rays U bodyV ∪ rays V bodyV = rays g (bodyV ++ bodyR)

theorem position_of (h1 : copy U = rays g YV) (h2 : copy V = rays g YR) : Position U V g := by
  constructor
  · rw [h1, h2, UL, rays_append]
  · rw [rays_append, bodies_list (B := bodyV) good_YV (by decide +kernel) (by decide +kernel) h1, bodies_list (B := bodyR) good_YR (by decide +kernel) (by decide +kernel) h2]

theorem Final.position (h : Final U V) : ∃ g, Position U V g := by
  obtain ⟨g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨g, position_of h1 h2⟩
  · have := position_of h1 h2
    exact ⟨g, by rw [Finset.union_comm]; exact this.union, by rw [Finset.union_comm]; exact this.bodies⟩

theorem card_union (h : Position U V g) : (copy U ∪ copy V).card = 23 := by
  have g' : ∀ v ∈ UL', Good v := by decide +kernel
  have e : rays g UL = rays g UL' := Finset.Subset.antisymm (rays_sub good_UL g' (by decide +kernel)) (rays_sub g' good_UL (by decide +kernel))
  rw [h.union, e, card_rays g' (by decide +kernel)]
  decide +kernel

theorem card_inter (h : Position U V g) : (copy U ∩ copy V).card = 3 := by
  have := Finset.card_union_add_card_inter (copy U) (copy V)
  rw [card_union h, card_copy, card_copy] at this
  omega

theorem mem_FL_UL {p : Ray} (h : p ∈ rays g FL) : p ∈ rays g UL := rays_sub good_FL good_UL (by decide +kernel) h

theorem good_USL : ∀ v ∈ UL ++ SL, Good v := fun v h => (List.mem_append.1 h).elim (good_UL v) (good_SL v)

/-- **The four loose bodies**, with any of the common normals added. -/
theorem loose_eq (h : Position U V g) {J : Finset Ray} (hJ : J ⊆ rays g SL) : loose U V (copy U ∪ copy V ∪ J) = rays g FL := by
  ext p
  rw [loose, Finset.mem_filter, h.bodies, h.union]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨v, hv, rfl⟩ := mem_rays.1 h1
    have gv : Good v := (by decide +kernel : ∀ v ∈ bodyV ++ bodyR, Good v) v hv
    rcases (by decide +kernel : ∀ v ∈ bodyV ++ bodyR, InBase UL v ∨ v ∈ FL) v hv with k | k
    · exfalso
      obtain ⟨a, ha, b, hb, B⟩ := (covered_list (g := g) good_UL gv).2 k
      exact h2 ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, B⟩
    · exact mem_rays.2 ⟨v, k, rfl⟩
  · intro hp
    obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp
    refine ⟨mem_rays.2 ⟨v, (by decide +kernel : ∀ v ∈ FL, v ∈ bodyV ++ bodyR) v hv, rfl⟩, ?_⟩
    rintro ⟨a, ha, b, hb, B⟩
    have s : rays g UL ∪ J ⊆ rays g (UL ++ SL) := by rw [rays_append]; exact Finset.union_subset_union_right hJ
    exact (by decide +kernel : ∀ v ∈ FL, ¬InBase (UL ++ SL) v) v hv ((covered_list good_USL (good_FL v hv)).1 ⟨a, s ha, b, s hb, B⟩)

theorem card_FL : (rays g FL).card = 4 := card_rays good_FL (by decide +kernel)
theorem card_SL : (rays g SL).card = 4 := card_rays good_SL (by decide +kernel)

/-- **The common normals are the four listed.** -/
theorem common_iff (h : Position U V g) {r : Ray} : Common U V r ↔ r ∈ rays g SL := by
  have e : loose U V (copy U ∪ copy V) = rays g FL := by simpa using loose_eq h (Finset.empty_subset _)
  rw [Common, e, h.union]
  constructor
  · rintro ⟨h1, p, hp, q, hq, pq, o1, o2⟩
    have : r ∈ rays g (UL ++ SL) := normal_in good_FL good_FL good_USL (by decide +kernel) hp hq pq o1 o2
    rw [rays_append] at this
    exact (Finset.mem_union.1 this).resolve_left h1
  · intro h
    refine ⟨apart_rays good_SL good_UL (by decide +kernel) h, ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_rays.1 h
    obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := (by decide +kernel : ∀ v ∈ SL, ∃ a ∈ FL, ∃ b ∈ FL, cross a b ≠ zero3 ∧ dot v a = zeroN ∧ dot v b = zeroN) v hv
    exact ⟨_, mem_rays.2 ⟨a, ha, rfl⟩, _, mem_rays.2 ⟨b, hb, rfl⟩, fun k => h1 ((pt_eq (good_FL a ha) (good_FL b hb)).1 k), (orth_pt (good_SL v hv) (good_FL a ha)).2 h2, (orth_pt (good_SL v hv) (good_FL b hb)).2 h3⟩

/-! ### The matrix `R` -/

noncomputable def colR (i : Fin 3) : E := (2 : ℝ)⁻¹ • vec (turn (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i))

theorem colR_orthonormal : Orthonormal ℝ colR := by
  rw [orthonormal_iff_ite]
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  intro i j
  rw [colR, colR, inner_smul_left, inner_smul_right, inner_vec]
  fin_cases i <;> fin_cases j <;> simp [dot, turn, Num.val, Num.add, Num.mul] <;> norm_num

/-- **The matrix `R` of 049zze as an orthogonal map.** -/
noncomputable def matrixR : E ≃ₗᵢ[ℝ] E :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).equiv ((basisOfOrthonormalOfCardEqFinrank colR_orthonormal (by simp)).toOrthonormalBasis (by simpa using colR_orthonormal)) (Equiv.refl _)

theorem matrixR_basis (i : Fin 3) : matrixR (EuclideanSpace.single i 1) = colR i := by
  have := OrthonormalBasis.equiv_apply_basis (EuclideanSpace.basisFun (Fin 3) ℝ) ((basisOfOrthonormalOfCardEqFinrank colR_orthonormal (by simp)).toOrthonormalBasis (by simpa using colR_orthonormal)) (Equiv.refl _) i
  simpa [matrixR] using this

theorem matrixR_whole (z : ℤ × ℤ × ℤ) : matrixR (vec (whole z)) = (2 : ℝ)⁻¹ • vec (turn z) := by
  have e : vec (whole z) = (z.1 : ℝ) • EuclideanSpace.single 0 1 + (z.2.1 : ℝ) • EuclideanSpace.single 1 1 + (z.2.2 : ℝ) • EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [vec, whole, Num.val]
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, matrixR_basis, matrixR_basis, matrixR_basis]
  ext i; fin_cases i <;> simp [colR, vec, turn, Num.val] <;> ring

/-- The matrix, entry by entry. -/
theorem matrixR_apply (v : E) : matrixR v = !₂[(-√2 * v 0 + v 1 - v 2) / 2, (-√2 * v 0 - v 1 + v 2) / 2, (√2 * v 1 + √2 * v 2) / 2] := by
  have e : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 + v 2 • EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_add, map_smul, map_smul, map_smul, matrixR_basis, matrixR_basis, matrixR_basis]
  ext i; fin_cases i <;> simp [colR, vec, turn, Num.val] <;> ring

/-- The copy of `R`. -/
theorem copy_matrixR : copy matrixR = rays (.refl ℝ E) YR := by
  have e : YR = YZ.map turn := by decide +kernel
  have gt : ∀ z ∈ YZ, Good (turn z) ∧ Good (whole z) := by decide +kernel
  have key : ∀ z ∈ YZ, pt matrixR (whole z) = pt (.refl ℝ E) (turn z) := fun z hz => by
    obtain ⟨g1, g2⟩ := gt z hz
    obtain ⟨r, hr, e1⟩ := rep_pt (U := matrixR) g2
    obtain ⟨s, hs, e2⟩ := rep_pt (U := .refl ℝ E) g1
    by_contra n
    refine rep_rays.not_parallel _ _ (Ne.symm n) (r * 2⁻¹ * s⁻¹) ?_
    rw [e1, e2, matrixR_whole, smul_smul, smul_smul]
    simp only [LinearIsometryEquiv.coe_refl, id]
    congr 1; field_simp
  ext p
  rw [copy, YV_eq, e]
  simp only [mem_rays, List.mem_map]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (key z hz).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, key z hz⟩

/-- **The position exists**: `A = Y`, `B = R Y`. -/
theorem final_exists : Final (LinearIsometryEquiv.refl ℝ E) matrixR := ⟨.refl ℝ E, Or.inl ⟨rfl, copy_matrixR⟩⟩

end OneCopy
