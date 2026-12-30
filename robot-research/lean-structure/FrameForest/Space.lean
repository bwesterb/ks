import FrameForest.Forest
import FrameForest.Counts
import BowTies.Main

/-!
# From rays in space to the graph, and the forest inside a system
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace FrameForest

/-! ### Dimension three: `Side` is the same as `Flip` -/

section Dim3
variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {e : Fin 3 → H} {i : Fin 3} {u w : H}

/-- In dimension three, with three orthonormal axes, the two forms of a side edge are the same. -/
theorem side_iff_flip (hd : Module.finrank 𝕜 H = 3) (he : Orthonormal 𝕜 e) :
    Side 𝕜 e i u w ↔ Flip 𝕜 e i u w := by
  have : FiniteDimensional 𝕜 H := Module.finite_of_finrank_eq_succ hd
  constructor
  · rintro ⟨hu, hw, uw, h, h0, h1, h2, h3⟩
    refine ⟨hu, hw, uw, ?_⟩
    by_contra hc
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne i
    have li : LinearIndependent 𝕜 ![u, e i] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h4 := congrArg (fun v => ⟪e j, v⟫_𝕜) hst
      simp only [inner_add_right, inner_smul_right, he.2 hj, mul_zero, add_zero, inner_zero_right] at h4
      have hs := (mul_eq_zero.1 h4).resolve_right (hu j)
      rw [hs, zero_smul, zero_add] at hst
      exact ⟨hs, (smul_eq_zero.1 hst).resolve_right (he.ne_zero i)⟩
    have li3 : LinearIndependent 𝕜 ![w, u, e i] := by
      refine linearIndependent_finCons.2 ⟨li, fun hm => hc ?_⟩
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty] at hm
      obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 hm
      exact ⟨a, b, h.symm⟩
    have top := li3.span_eq_top_of_card_eq_finrank' (by rw [hd]; rfl)
    have : h ∈ (Submodule.span 𝕜 (Set.range ![w, u, e i]))ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨l, rfl⟩ := hv
        fin_cases l
        exacts [h2, h1, h3]
      | zero => exact inner_zero_right _
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
    rw [top, Submodule.top_orthogonal_eq_bot] at this
    exact h0 (by simpa using this)
  · rintro ⟨hu, hw, uw, a, b, rfl⟩
    refine ⟨hu, hw, uw, ?_⟩
    have : (Submodule.span 𝕜 {u, e i})ᗮ ≠ ⊥ := by
      intro h
      rw [Submodule.orthogonal_eq_bot_iff] at h
      have h1 := finrank_span_le_card (R := 𝕜) ({u, e i} : Set H)
      rw [h, finrank_top, hd] at h1
      have h2 : ({u, e i} : Set H).toFinset.card ≤ 2 := by
        rw [show ({u, e i} : Set H).toFinset = {u, e i} by ext; simp]; exact Finset.card_le_two
      omega
    obtain ⟨h, hm, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    rw [Submodule.mem_orthogonal'] at hm
    have h1 := hm u (Submodule.subset_span (by simp))
    have h2 := hm (e i) (Submodule.subset_span (by simp))
    exact ⟨h, h0, h1, by rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h2]; simp, h2⟩

/-- **The flip in three coordinates** (math-model 033): for a unit vector `u` with coordinates
`a = u 0`, `b = u 1`, `c = u 2`, the other end of a side edge with label `i` is on the line of
`u - (1 / conj (u i)) e i`; and that line does carry a side edge as soon as it is interior. -/
theorem flip_unit (hn : ‖u‖ = 1) (hu : Interior 𝕜 e u) :
    Flip 𝕜 e i u w ↔ Interior 𝕜 e w ∧ ∃ t : 𝕜, w = t • (u - (starRingEnd 𝕜 ⟪e i, u⟫_𝕜)⁻¹ • e i) := by
  rw [inner_conj_symm]
  constructor
  · intro h
    obtain ⟨t, -, ht⟩ := h.eq
    refine ⟨h.2.1, t, ?_⟩
    rw [ht, hn]; simp
  · rintro ⟨hw, t, rfl⟩
    refine ⟨hu, hw, ?_, t, -(t * (⟪u, e i⟫_𝕜)⁻¹), ?_⟩
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, inv_mul_cancel₀ (hu.ne_zero' i),
        inner_self_eq_norm_sq_to_K, hn]; simp
    · rw [smul_sub, smul_smul, neg_smul, sub_eq_add_neg]

/-- **The Markov equation** (math-model 033).  With `X i = |u i| / P`, `P = |u 0 u 1 u 2|`, `u` a unit
vector: `X 0² + X 1² + X 2² = X 0 X 1 X 2`.  In shares `q i = |u i|²`: `X i² = q i / (q 0 q 1 q 2)`. -/
theorem markov (hd : Module.finrank 𝕜 H = 3) (he : Orthonormal 𝕜 e) (hu : Interior 𝕜 e u)
    (X : Fin 3 → ℝ) (hX : ∀ i, X i = √(part 𝕜 e u i / height 𝕜 e u)) :
    X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = X 0 * X 1 * X 2 := by
  have p := part_pos hu
  have hh : height 𝕜 e u = part 𝕜 e u 0 * part 𝕜 e u 1 * part 𝕜 e u 2 := by
    simp [height, Fin.prod_univ_three]
  have hp : 0 < height 𝕜 e u := Finset.prod_pos fun i _ => p i
  have s1 : part 𝕜 e u 0 + part 𝕜 e u 1 + part 𝕜 e u 2 = 1 := by
    have : FiniteDimensional 𝕜 H := Module.finite_of_finrank_eq_succ hd
    let B := (OrthonormalBasis.mk he (by
      rw [he.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [hd]; rfl)]))
    have h1 := B.sum_sq_norm_inner_right u
    have hB : ∀ i, B i = e i := fun i => by simp [B]
    simp only [hB, Fin.sum_univ_three] at h1
    have : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 (hu.ne_zero 0)) 2
    unfold part; rw [← add_div, ← add_div, h1, div_self this.ne']
  have e1 : ∀ i, X i ^ 2 = part 𝕜 e u i / height 𝕜 e u := fun i => by
    rw [hX, Real.sq_sqrt (div_pos (p i) hp).le]
  have e2 : X 0 * X 1 * X 2 = 1 / height 𝕜 e u := by
    have n : ∀ i, 0 ≤ X i := fun i => by rw [hX]; positivity
    rw [← abs_of_nonneg (mul_nonneg (mul_nonneg (n 0) (n 1)) (n 2)), ← Real.sqrt_sq_eq_abs,
      mul_pow, mul_pow, e1, e1, e1, Real.sqrt_eq_iff_mul_self_eq (by have := p 0; have := p 1; have := p 2; positivity) (by positivity)]
    have := p 0; have := p 1; have := p 2
    rw [hh]; field_simp
  rw [e1, e1, e1, e2, ← add_div, ← add_div, s1]

/-- **The flip is the Vieta move** `X i ↦ (product of the other two) - X i`, the other two stay. -/
theorem vieta (he : Orthonormal 𝕜 e) (h : Flip 𝕜 e i u w) {j l : Fin 3} (hj : j ≠ i) (hl : l ≠ i)
    (hjl : j ≠ l) (X Y : Fin 3 → ℝ) (hX : ∀ i, X i = √(part 𝕜 e u i / height 𝕜 e u))
    (hY : ∀ i, Y i = √(part 𝕜 e w i / height 𝕜 e w)) :
    Y j = X j ∧ Y l = X l ∧ Y i = X j * X l - X i := by
  obtain ⟨h1, h2⟩ := h.parts he
  have p := part_pos h.1
  have p' := part_pos h.2.1 i
  rw [h1] at p'
  have hu : ∀ u, height 𝕜 e u = part 𝕜 e u i * part 𝕜 e u j * part 𝕜 e u l := by
    intro u
    have : (Finset.univ : Finset (Fin 3)) = {i, j, l} := by
      clear h1 h2 p p' h hX hY
      revert i j l; decide
    rw [height, this, Finset.prod_insert (by simp [hj.symm, hl.symm]), Finset.prod_pair hjl, mul_assoc]
  have hi := p i; have hj' := p j; have hl' := p l
  have sq : ∀ {x y : ℝ}, 0 ≤ y → x = y ^ 2 → √x = y := fun h e => by rw [e, Real.sqrt_sq h]
  refine ⟨?_, ?_, ?_⟩
  · rw [hX, hY, hu, hu, h1, h2 j hj, h2 l hl]; congr 1; field_simp
  · rw [hX, hY, hu, hu, h1, h2 j hj, h2 l hl]; congr 1; field_simp
  · rw [hX, hX, hX, hY, hu, hu, h1, h2 j hj, h2 l hl]
    set a := part 𝕜 e u i; set b := part 𝕜 e u j; set c := part 𝕜 e u l
    have e0 : 0 < √(b * c) := Real.sqrt_pos.2 (mul_pos hj' hl')
    have e00 : √(b * c) ^ 2 = b * c := Real.sq_sqrt (mul_pos hj' hl').le
    have x1 : √(a / (a * b * c)) = 1 / √(b * c) := by
      refine sq (by positivity) ?_
      rw [div_pow, e00]; field_simp
    have x2 : √(b / (a * b * c)) * √(c / (a * b * c)) = 1 / (a * √(b * c)) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine sq (by positivity) ?_
      rw [div_pow, mul_pow, e00]; field_simp
    have x3 : √((1 - a) / ((1 - a) * (b * (a / (1 - a))) * (c * (a / (1 - a))))) =
        (1 - a) / (a * √(b * c)) := by
      refine sq (by positivity) ?_
      rw [div_pow, mul_pow, e00]; field_simp
    rw [x1, x2, x3]; field_simp

end Dim3

/-! ### Systems of rays in `E` -/

variable {V : Type} {x : V → E} {b : Fin 3 → V}

theorem noSquare (hx : BowTies.IsRays x) : NoSquare (orthGraph x) := by
  intro a c d f hac hdf h1 h2 h3 h4
  exact BowTies.no_ring_of_four hx hac hdf h1.2 h3.symm.2 h4.2 h2.symm.2

/-- `Inner`: no coordinate is zero. -/
theorem inner_iff (hb : IsFrame (orthGraph x) b) {v : V} :
    Inner (orthGraph x) b v ↔ ∀ i, ⟪x (b i), x v⟫_ℝ ≠ 0 := by
  constructor
  · intro h i h0
    exact (h i).2 ⟨(h i).1.symm, h0⟩
  · intro h i
    refine ⟨?_, fun h0 => h i h0.2⟩
    rintro rfl
    obtain ⟨j, hj⟩ := exists_ne i
    exact h j (hb j i hj).2

/-- The unit vectors on the axes. -/
noncomputable def axes (x : V → E) (b : Fin 3 → V) (i : Fin 3) : E := (‖x (b i)‖⁻¹ : ℝ) • x (b i)

theorem axes_orthonormal (hx : BowTies.IsRays x) (hb : IsFrame (orthGraph x) b) :
    Orthonormal ℝ (axes x b) := by
  constructor
  · intro i
    rw [axes, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx.ne_zero _))]
  · intro i j hij
    simp only [axes, inner_smul_left, inner_smul_right, (hb i j hij).2, mul_zero]

/-- A side edge of the system is a side edge for the axes. -/
theorem sideEdges_le (hx : BowTies.IsRays x) (hb : IsFrame (orthGraph x) b) :
    sideEdges (orthGraph x) b ≤ sideGraph ℝ (axes x b) x := by
  rintro v w ⟨h1, h2, h3, h, h4, h5, h6⟩
  refine ⟨h3.1, Or.inl ?_⟩
  have int : ∀ {v}, Inner (orthGraph x) b v → Interior ℝ (axes x b) (x v) := by
    intro v hv i
    rw [axes, inner_smul_left]
    exact mul_ne_zero (by simpa using hx.ne_zero _) ((inner_iff hb).1 hv i)
  rw [inner_iff hb] at h4
  push Not at h4
  obtain ⟨i, hi⟩ := h4
  refine ⟨i, (side_iff_flip (by simp) (axes_orthonormal hx hb)).1
    ⟨int h1, int h2, h3.2, x h, hx.ne_zero h, ?_, ?_, ?_⟩⟩
  · rw [real_inner_comm]; exact h5.2
  · rw [real_inner_comm]; exact h6.2
  · rw [axes, inner_smul_right, real_inner_comm, hi, mul_zero]

/-- **The forest (math-model 033)** for rays in space: nothing is assumed about colourings. -/
theorem forest_real (hx : BowTies.IsRays x) (hb : IsFrame (orthGraph x) b) :
    (sideEdges (orthGraph x) b).IsAcyclic :=
  (forest (axes_orthonormal hx hb) (by simp) x hx.not_parallel).anti (sideEdges_le hx hb)

/-- The same for finite sets of interior rays: they cannot all have two side neighbours in the set. -/
theorem no_core_real (hx : BowTies.IsRays x) (hb : IsFrame (orthGraph x) b) (R : Finset V)
    (hR : R.Nonempty) (h : ∀ v ∈ R, ∃ w ∈ R, ∃ w' ∈ R, w ≠ w' ∧ (sideEdges (orthGraph x) b).Adj v w ∧
      (sideEdges (orthGraph x) b).Adj v w') : False :=
  no_core (axes_orthonormal hx hb) (by simp) x hx.not_parallel R hR fun v hv => by
    obtain ⟨w, hw, w', hw', h1, h2, h3⟩ := h v hv
    exact ⟨w, hw, w', hw', h1, sideEdges_le hx hb h2, sideEdges_le hx hb h3⟩

/-- **One root per tree**: with the axes, a ray determines every ray that is joined to it by side
edges. -/
theorem gen_of_reachable {G : SimpleGraph V} {S : Set V} (hS : NoSquare G)
    (hb : IsFrame G b) {v w : V} (h : (sideEdges G b).Reachable v w) (hv : Gen G (Set.range b ∪ S) v) :
    Gen G (Set.range b ∪ S) w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hv
  | @cons v u w h _ ih =>
    refine ih ?_
    obtain ⟨h1, h2, h3, h, h4, h5, h6⟩ := h
    have ha : ∀ i, h ≠ b i := by rintro i rfl; exact (h1 i).2 h5.symm
    obtain ⟨i, h7, -⟩ := plane_of_not_inner hb hS h4 ha
    have gh : Gen G (Set.range b ∪ S) h :=
      .perp (.start (Or.inl ⟨i, rfl⟩)) hv (h1 i).1.symm h7.symm h5.symm
    exact .perp hv gh h5.ne h3.symm h6

/-- **What `Gen` means**: two systems with the same right angles that agree (as lines) on the starting
rays agree on every generated ray.  Of `y` only: nonzero vectors with (at least) the right angles of `x`. -/
theorem Gen.determined {y : V → E} {S : Set V} (hx : BowTies.IsRays x)
    (hy : ∀ v w, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0)
    (hS : ∀ v ∈ S, ∃ r : ℝ, y v = r • x v) (h0 : ∀ v, y v ≠ 0) {v : V}
    (hv : Gen (orthGraph x) S v) : ∃ r : ℝ, y v = r • x v := by
  induction hv with
  | start h => exact hS _ h
  | @perp v u w _ _ huw h1 h2 ih1 ih2 =>
    obtain ⟨r, hr⟩ := ih1
    obtain ⟨s, hs⟩ := ih2
    have r0 : r ≠ 0 := by rintro rfl; exact h0 u (by rw [hr, zero_smul])
    have s0 : s ≠ 0 := by rintro rfl; exact h0 w (by rw [hs, zero_smul])
    have p1 : ⟪y v, x u⟫_ℝ = 0 := by
      have := hy _ _ h1; rw [hr, inner_smul_right] at this; exact (mul_eq_zero.1 this).resolve_left r0
    have p2 : ⟪y v, x w⟫_ℝ = 0 := by
      have := hy _ _ h2; rw [hs, inner_smul_right] at this; exact (mul_eq_zero.1 this).resolve_left s0
    exact BowTies.perp_unique (hx.ne_zero u) (hx.ne_zero v) (hx.not_parallel u w huw) h1.2 h2.2 p1 p2

end FrameForest
