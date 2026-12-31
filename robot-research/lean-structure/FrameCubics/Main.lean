import FrameCubics.Families

/-!
# Main theorems, 067 and 067i

* `completed_frames`: the frames of the perpendicular pairs of an uncolourable family span all
  harmonic cubics.  No hypothesis.
* `zonal_selection`, `triangle_selection` (Octant.lean): cases 1 and 2 of 067g.  No hypothesis.
* `listed_bases`: the listed bases alone have full rank, under `ZeroFramesColourable`.
* `repeated_basis` (and `four_neighbours`, Local.lean): two cases of this without a hypothesis.
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace FrameCubics

variable {V : Type*} {x : V → E} {T : Set (Finset V)} {C : E → E → E → ℝ}

/-- The polynomials of the frames of perpendicular pairs: two perpendicular rays of listed bases
and their third direction `w`. -/
def pairPolys (x : V → E) (T : Set (Finset V)) : Set (E → ℝ) :=
  {f | ∃ u v w, Covered T u ∧ Covered T v ∧ IsFrame (x u) (x v) w ∧ f = framePoly (x u) (x v) w}

/-- **067, first theorem.**  In every uncolourable family, finite or infinite, the polynomials of
the frames of the perpendicular pairs span all harmonic cubics; seven of them are independent. -/
theorem completed_frames (hB : Bases x T) (hU : Uncolourable x T) :
    Submodule.span ℝ (pairPolys x T) = harmonicCubics ∧
      ∃ f : Fin 7 → E → ℝ, (∀ i, f i ∈ pairPolys x T) ∧ LinearIndependent ℝ f := by
  let S : Set (E × E × E) := {F | ∃ u v, Covered T u ∧ Covered T v ∧ F.1 = x u ∧ F.2.1 = x v ∧ IsFrame F.1 F.2.1 F.2.2}
  have key := span_of_no_cubic S (fun F => F.1) (fun F => F.2.1) (fun F => F.2.2)
    (fun F hF => by obtain ⟨u, v, -, -, -, -, h⟩ := hF; exact h) ?_
  · have im : (fun F : E × E × E => framePoly F.1 F.2.1 F.2.2) '' S = pairPolys x T := by
      ext f
      constructor
      · rintro ⟨⟨a, b, c⟩, ⟨u, v, hu, hv, e1, e2, h⟩, rfl⟩
        simp only at e1 e2 h ⊢
        subst e1 e2
        exact ⟨u, v, c, hu, hv, h, rfl⟩
      · rintro ⟨u, v, w, hu, hv, h, rfl⟩
        exact ⟨(x u, x v, w), ⟨u, v, hu, hv, rfl, rfl, h⟩, rfl⟩
    rw [im] at key
    obtain ⟨h1, n, hn, h2⟩ := key
    exact ⟨h1, _, fun i => by rw [← im]; exact Set.mem_image_of_mem _ (hn i), h2⟩
  intro C hC hh hS
  have pair : ∀ u v w, Covered T u → Covered T v → IsFrame (x u) (x v) w → C (x u) (x v) w = 0 :=
    fun u v w hu hv h => hS (x u, x v, w) ⟨u, v, hu, hv, rfl, rfl, h⟩
  have van : Vanishes C x T := fun t ht a ha b hb c hc ab ac bc =>
    pair a b (x c) ⟨t, ht, ha⟩ ⟨t, ht, hb⟩ ⟨(hB t ht).2.1 a ha, (hB t ht).2.1 b hb, (hB t ht).2.1 c hc,
      (hB t ht).2.2 a ha b hb ab, (hB t ht).2.2 a ha c hc ac, (hB t ht).2.2 b hb c hc bc⟩
  -- some basis has no private ray
  have nb : ∃ t ∈ T, ∀ v ∈ t, ¬PrivateIn x T t v := by
    by_contra hn
    push Not at hn
    obtain ⟨c, hc⟩ := colouring_of_private hB hn
    exact hU c hc
  obtain ⟨t, ht, hp⟩ := nb
  -- all its rays are special
  have sp : ∀ v ∈ t, Special C (x v) := by
    intro v hv
    have := hp v hv
    rw [PrivateIn] at this
    push Not at this
    obtain ⟨w, hw, o, hn⟩ := this
    obtain ⟨a, b, va, vb, ab, hm, f⟩ := hB.split ht hv
    have ha := (hm a).2 (by simp)
    have hb := (hm b).2 (by simp)
    exact special_of_two hC f (pair v a _ ⟨t, ht, hv⟩ ⟨t, ht, ha⟩ f) o (hn a ha va.symm) (hn b hb vb.symm)
      fun z g => pair v w z ⟨t, ht, hv⟩ hw g
  by_contra h0
  push Not at h0
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [(hB t ht).1]; norm_num : 0 < t.card)
  obtain ⟨a, b, va, vb, ab, hm, f⟩ := hB.split ht hv
  obtain ⟨S, hS, -⟩ := triangle_selection hC hh h0 f (sp v hv) (sp a ((hm a).2 (by simp))) (sp b ((hm b).2 (by simp)))
  exact hU _ (hS.colouring hB van)

/-- **067i, the reduction.**  If the zero frames of every nonzero harmonic cubic have a common
selection, then in every uncolourable family the *listed* bases alone span all harmonic cubics, and
seven of them have independent polynomials. -/
theorem listed_bases (H : ZeroFramesColourable) (hB : Bases x T) (hU : Uncolourable x T) : FullRank x T := by
  refine fullRank_of_no_cubic hB fun C hC hh hv => ?_
  by_contra h0
  push Not at h0
  obtain ⟨S, hS⟩ := H C hC hh h0
  exact hU _ (hS.colouring hB hv)

/-- The hypothesis is needed only for cubics without a special triangle. -/
theorem zeroFramesColourable_iff : ZeroFramesColourable ↔
    ∀ C, IsCubic C → IsHarmonic C → (∃ a b c, C a b c ≠ 0) →
      (¬∃ a b c, IsFrame a b c ∧ Special C a ∧ Special C b ∧ Special C c) → ∃ S, IsSelection C S := by
  refine ⟨fun H C h1 h2 h3 _ => H C h1 h2 h3, fun H C h1 h2 h3 => ?_⟩
  by_cases h : ∃ a b c, IsFrame a b c ∧ Special C a ∧ Special C b ∧ Special C c
  · obtain ⟨a, b, c, f, sa, sb, sc⟩ := h
    obtain ⟨S, hS, -⟩ := triangle_selection h1 h2 h3 f sa sb sc
    exact ⟨S, hS⟩
  · exact H C h1 h2 h3 h

/-- `v` lies in two listed bases with different lines. -/
def Repeated (x : V → E) (T : Set (Finset V)) (v : V) : Prop :=
  ∃ t ∈ T, ∃ s ∈ T, v ∈ t ∧ v ∈ s ∧ ∃ w ∈ s, w ≠ v ∧ ∀ m ∈ t, ∀ r : ℝ, x w ≠ r • x m

theorem Repeated.special (hC : IsCubic C) (hB : Bases x T) (hv : Vanishes C x T) {v : V}
    (h : Repeated x T v) : Special C (x v) := by
  obtain ⟨t, ht, s, hs, vt, vs, w, ws, wv, hw⟩ := h
  obtain ⟨a, b, va, vb, ab, hm, f⟩ := hB.split ht vt
  have ha := (hm a).2 (by simp)
  have hb := (hm b).2 (by simp)
  refine special_of_two hC f (hv t ht v vt a ha b hb va vb ab) ((hB s hs).2.2 v vs w ws wv.symm) (hw a ha) (hw b hb)
    fun z g => ?_
  obtain ⟨p, q, vp, vq, pq, hm', f'⟩ := hB.split hs vs
  have hp := (hm' p).2 (by simp)
  have hq := (hm' q).2 (by simp)
  rcases (hm' w).1 ws with e | e | e
  · exact absurd e wv
  · subst e
    obtain ⟨r, hr⟩ := f'.third g.ac g.bc
    rw [hr, hC.smul3, hv s hs v vs w ws q hq vp vq pq, mul_zero]
  · subst e
    obtain ⟨r, hr⟩ := f'.rotate.swap.rotate.rotate.third g.ac g.bc
    rw [hr, hC.smul3, hv s hs v vs w ws p hp vq vp pq.symm, mul_zero]

/-- **Without a hypothesis:** an uncolourable family with a listed basis whose three rays all lie in
two different listed bases has full rank. -/
theorem repeated_basis (hB : Bases x T) (hU : Uncolourable x T) {t : Finset V} (ht : t ∈ T)
    (h : ∀ v ∈ t, Repeated x T v) : FullRank x T := by
  refine fullRank_of_no_cubic hB fun C hC hh hv => ?_
  by_contra h0
  push Not at h0
  obtain ⟨v, hvt⟩ := Finset.card_pos.1 (by rw [(hB t ht).1]; norm_num : 0 < t.card)
  obtain ⟨a, b, va, vb, ab, hm, f⟩ := hB.split ht hvt
  obtain ⟨S, hS, -⟩ := triangle_selection hC hh h0 f ((h v hvt).special hC hB hv)
    ((h a ((hm a).2 (by simp))).special hC hB hv) ((h b ((hm b).2 (by simp))).special hC hB hv)
  exact hU _ (hS.colouring hB hv)

/-! ### Zonal cubics -/

/-- The value of a zonal cubic on a frame. -/
theorem Zonal.value (hC : IsCubic C) {v : E} {k : ℝ}
    (hk : ∀ s, C s s s = k * (5 * ⟪v, s⟫_ℝ ^ 3 - 3 * ⟪v, v⟫_ℝ * ⟪v, s⟫_ℝ * ⟪s, s⟫_ℝ)) {a b c : E}
    (h : IsFrame a b c) : C a b c = 5 * k * (⟪v, a⟫_ℝ * ⟪v, b⟫_ℝ * ⟪v, c⟫_ℝ) := by
  have h1 := h.ab
  have h2 := h.ac
  have h3 := h.bc
  have h1' : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1
  have h2' : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h2
  have h3' : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h3
  have e1 := hk (a + b + c)
  have e2 := hk (a + b)
  have e3 := hk (a + c)
  have e4 := hk (b + c)
  have e5 := hk a
  have e6 := hk b
  have e7 := hk c
  simp only [hC.add, hC.add2, hC.add3, inner_add_left, inner_add_right, h1, h2, h3, h1', h2', h3'] at e1 e2 e3 e4 e5 e6 e7
  have s1 : C a c b = C a b c := hC.swap' _ _ _
  have s2 : C b a c = C a b c := hC.swap _ _ _
  have s3 : C b c a = C a b c := by rw [hC.swap', s2]
  have s4 : C c a b = C a b c := by rw [hC.swap, s1]
  have s5 : C c b a = C a b c := by rw [hC.swap', s4]
  rw [s1, s2, s3, s4, s5] at e1
  linear_combination (1 / 6 : ℝ) * (e1 - e2 - e3 - e4 + e5 + e6 + e7)

/-- Every direction is the third axis of an orthonormal basis. -/
theorem exists_pole {v : E} (hv : v ≠ 0) :
    ∃ u : OrthonormalBasis (Fin 3) ℝ E, v = ‖v‖ • u 2 := by
  suffices h : ∃ a b, IsFrame a b v by
    obtain ⟨a, b, f⟩ := h
    obtain ⟨u, -, -, h⟩ := f.onb
    exact ⟨u, h⟩
  by_cases h : v 0 = 0 ∧ v 1 = 0
  · refine ⟨WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], ?_, ?_, hv, ?_, ?_, ?_⟩
    · intro e; simpa using congrArg (fun y : E => y 0) e
    · intro e; simpa using congrArg (fun y : E => y 1) e
    all_goals rw [ip]; simp [h.1, h.2]
  · have n : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      rcases not_and_or.1 h with h | h <;> positivity
    refine ⟨WithLp.toLp 2 ![-v 1, v 0, 0], WithLp.toLp 2 ![-(v 0 * v 2), -(v 1 * v 2), v 0 ^ 2 + v 1 ^ 2], ?_, ?_, hv, ?_, ?_, ?_⟩
    · intro e
      have e0 := congrArg (fun y : E => y 0) e
      have e1 := congrArg (fun y : E => y 1) e
      simp at e0 e1
      exact h ⟨e1, e0⟩
    · intro e
      have e2 := congrArg (fun y : E => y 2) e
      simp at e2
      exact n.ne' e2
    all_goals rw [ip]; simp; try ring

/-- **067g, case 1, and 067j, zonal case.**  A nonzero zonal cubic has two coherent selections
without a common ray (so three, one used twice). -/
theorem zonal_selection (hC : IsCubic C) (h0 : ∃ a b c, C a b c ≠ 0) {v : E} (hz : Zonal C v) :
    ∃ S S', IsSelection C S ∧ IsSelection C S' ∧ Coherent S ∧ Coherent S' ∧ ∀ y, ¬(y ∈ S ∧ y ∈ S') := by
  obtain ⟨k, hk⟩ := hz
  -- the cubic is not 0
  have pol : (∀ s, C s s s = 0) → ∀ a b c, C a b c = 0 := by
    intro h a b c
    have e1 := h (a + b + c)
    have e2 := h (a + b)
    have e3 := h (a + c)
    have e4 := h (b + c)
    simp only [hC.add, hC.add2, hC.add3] at e1 e2 e3 e4
    have s1 : C a c b = C a b c := hC.swap' _ _ _
    have s2 : C b a c = C a b c := hC.swap _ _ _
    have s3 : C b c a = C a b c := by rw [hC.swap', s2]
    have s4 : C c a b = C a b c := by rw [hC.swap, s1]
    have s5 : C c b a = C a b c := by rw [hC.swap', s4]
    linarith [h a, h b, h c]
  obtain ⟨a, b, c, habc⟩ := h0
  have k0 : k ≠ 0 := by
    rintro rfl
    exact habc (pol (fun s => by rw [hk, zero_mul]) a b c)
  have v0 : v ≠ 0 := by
    rintro rfl
    exact habc (pol (fun s => by rw [hk]; simp) a b c)
  obtain ⟨u, hu⟩ := exists_pole v0
  have nv := norm_ne_zero_iff.2 v0
  have val : ∀ x y z, IsFrame x y z → C x y z = 0 → ⟪u 2, x⟫_ℝ * ⟪u 2, y⟫_ℝ * ⟪u 2, z⟫_ℝ = 0 := by
    intro x y z f e
    rw [Zonal.value hC hk f, hu] at e
    simp only [inner_smul_left, RCLike.conj_to_real] at e
    have : (5 * k * ‖v‖ ^ 3) * (⟪u 2, x⟫_ℝ * ⟪u 2, y⟫_ℝ * ⟪u 2, z⟫_ℝ) = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  -- the second basis: a quarter turn about the pole
  have f := onb_frame u
  have g : IsFrame (u 1) ((-1 : ℝ) • u 0) (u 2) :=
    ⟨f.ne_b, smul_ne_zero (by norm_num) f.ne_a, f.ne_c, by rw [inner_smul_right, real_inner_comm, f.ab, mul_zero],
      f.bc, by rw [inner_smul_left, f.ac, mul_zero]⟩
  obtain ⟨w, h1, h2, h3⟩ := g.onb
  rw [u.orthonormal.1 1, one_smul] at h1
  rw [norm_smul, u.orthonormal.1 0] at h2
  rw [u.orthonormal.1 2, one_smul] at h3
  norm_num at h2
  refine ⟨octSet u, octSet w, octSet_selection u (c0 := 0) (c1 := 0) (c2 := 1) le_rfl le_rfl zero_le_one (by norm_num) ?_,
    octSet_selection w (c0 := 0) (c1 := 0) (c2 := 1) le_rfl le_rfl zero_le_one (by norm_num) ?_,
    octSet_coherent u, octSet_coherent w, ?_⟩
  · intro x y z f e; rw [val x y z f e]; ring
  · intro x y z f e; rw [← h3, val x y z f e]; ring
  · rintro y ⟨⟨a0, a1, -, -⟩, ⟨b0, b1, -, -⟩⟩
    rw [← h1, ← h2] at b1
    rw [← h1] at b0
    rw [inner_neg_left] at b1
    have : ⟪u 0, y⟫_ℝ * ⟪u 1, y⟫_ℝ = 0 := le_antisymm (by linarith) a1
    exact (mul_ne_zero a0 b0) this

end FrameCubics
