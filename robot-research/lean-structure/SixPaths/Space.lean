import SixPaths.Labels
import SixPaths.StatementSpace
import FrameRings.Space

/-! # Section 1: real rays have a proper labelling with four labels -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies FrameRings

namespace SixPaths

variable {V : Type} {x : V → E}

theorem noSquare (hx : IsRays x) : NoSquare (orthGraph x) := OneCut.noSquare_orthGraph hx

/-- Some vector is at a right angle to none of finitely many nonzero vectors. -/
theorem exists_off {ι : Type} [Finite ι] (u : ι → E) (hu : ∀ i, u i ≠ 0) : ∃ w : E, ∀ i, ⟪u i, w⟫_ℝ ≠ 0 :=
  Module.Dual.exists_forall_ne_zero_of_forall_exists (fun i => (innerSL ℝ (u i)).toLinearMap) fun i =>
    ⟨u i, by simpa using hu i⟩

/-- **A generic frame**: for finitely many nonzero vectors there are three axes, none at a right angle to one of them. -/
theorem exists_generic {ι : Type} [Finite ι] (u : ι → E) (hu : ∀ i, u i ≠ 0) : ∃ f : Fin 3 → E, IsAxes f ∧ ∀ i j, ⟪u i, f j⟫_ℝ ≠ 0 := by
  -- `y i` is at a right angle to `u i`
  have ey : ∀ i, ∃ y : E, y ≠ 0 ∧ ⟪y, u i⟫_ℝ = 0 := fun i => by
    by_contra! hn
    have h : ∀ w : E, cross w (u i) = 0 := fun w => by
      by_contra h; exact hn _ h (cross_orth_right _ _)
    refine hu i ?_
    have h0 := h !₂[1, 0, 0]
    have h1 := h !₂[0, 1, 0]
    have a1 := congrFun (congrArg WithLp.ofLp h0) 1
    have a2 := congrFun (congrArg WithLp.ofLp h0) 2
    have a0 := congrFun (congrArg WithLp.ofLp h1) 2
    simp [cross] at a0 a1 a2
    ext j; fin_cases j <;> simp [a0, a1, a2]
  choose y y0 yu using ey
  obtain ⟨p, hp⟩ := exists_off (Sum.elim u y) (by rintro (i | i); exacts [hu i, y0 i])
  have p1 : ∀ i, ⟪u i, p⟫_ℝ ≠ 0 := fun i => hp (.inl i)
  have p2 : ∀ i, ⟪y i, p⟫_ℝ ≠ 0 := fun i => hp (.inr i)
  -- `u i × p` and `(u i × p) × p` are not zero
  have c1 : ∀ i, cross (u i) p ≠ 0 := fun i h => by
    have e : ⟪cross (cross (u i) p) (u i), y i⟫_ℝ = ⟪u i, u i⟫_ℝ * ⟪y i, p⟫_ℝ - ⟪u i, p⟫_ℝ * ⟪y i, u i⟫_ℝ := by
      simp only [inner_coord, cross]; simp; ring
    rw [h, yu, mul_zero, sub_zero] at e
    have : cross 0 (u i) = 0 := by ext j; fin_cases j <;> simp [cross]
    rw [this, inner_zero_left] at e
    exact mul_ne_zero (inner_self_ne_zero.2 (hu i)) (p2 i) e.symm
  have c2 : ∀ i, cross (cross (u i) p) p ≠ 0 := fun i h => by
    have e : ⟪cross (cross (u i) p) p, u i⟫_ℝ = -⟪cross (u i) p, cross (u i) p⟫_ℝ := by
      simp only [inner_coord, cross]; simp; ring
    rw [h, inner_zero_left] at e
    exact (real_inner_self_pos.2 (c1 i)).ne' (by linarith)
  obtain ⟨w, hw⟩ := exists_off (Sum.elim (fun i => cross (u i) p) fun i => cross (cross (u i) p) p) (by rintro (i | i); exacts [c1 i, c2 i])
  have w1 : ∀ i, ⟪u i, cross p w⟫_ℝ ≠ 0 := fun i => by
    have : ⟪u i, cross p w⟫_ℝ = ⟪cross (u i) p, w⟫_ℝ := by simp only [inner_coord, cross]; simp; ring
    rw [this]; exact hw (.inl i)
  have w2 : ∀ i, ⟪u i, cross p (cross p w)⟫_ℝ ≠ 0 := fun i => by
    have : ⟪u i, cross p (cross p w)⟫_ℝ = ⟪cross (cross (u i) p) p, w⟫_ℝ := by simp only [inner_coord, cross]; simp; ring
    rw [this]; exact hw (.inr i)
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · refine ⟨fun i => EuclideanSpace.single i 1, ⟨fun i => by simp, fun i j hij => by rw [EuclideanSpace.inner_single_left]; simp [hij]⟩, fun i => isEmptyElim i⟩
  · have nz : ∀ {z : E}, ⟪u i₀, z⟫_ℝ ≠ 0 → z ≠ 0 := by rintro z h rfl; simp at h
    refine ⟨![p, cross p w, cross p (cross p w)], ⟨fun j => ?_, fun i j hij => ?_⟩, fun i j => ?_⟩
    · fin_cases j; exacts [nz (p1 i₀), nz (w1 i₀), nz (w2 i₀)]
    · have a := cross_orth_left p w
      have b := cross_orth_left p (cross p w)
      have c := cross_orth_right p (cross p w)
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption | rwa [real_inner_comm]
    · fin_cases j; exacts [p1 i, w1 i, w2 i]

/-- The inner product from the products with three axes. -/
theorem inner_axes {f : Fin 3 → E} (hf : IsAxes f) (u w : E) :
    ⟪u, w⟫_ℝ = ∑ j, ⟪u, f j⟫_ℝ * ⟪w, f j⟫_ℝ / ⟪f j, f j⟫_ℝ := by
  have p := fun i => (inner_self_ne_zero (𝕜 := ℝ)).2 (hf.ne_zero i)
  have e : u = ∑ i, (⟪u, f i⟫_ℝ / ⟪f i, f i⟫_ℝ) • f i := by
    rw [← sub_eq_zero]
    refine hf.eq_zero fun j => ?_
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, div_mul_cancel₀ _ (p j), sub_self]
    · intro i _ hij; rw [real_inner_smul_left, hf.orth i j hij, mul_zero]
    · simp
  conv_lhs => rw [e, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_comm w]; ring

/-- **Two rays in the same octant (up to sign) of a generic frame are not at a right angle.** -/
theorem octant_ne {f : Fin 3 → E} (hf : IsAxes f) {u w : E} (hu : ∀ j, ⟪u, f j⟫_ℝ ≠ 0) (hw : ∀ j, ⟪w, f j⟫_ℝ ≠ 0) (o : ⟪u, w⟫_ℝ = 0) :
    octant f u ≠ octant f w := by
  intro e
  have q := fun i => real_inner_self_pos.2 (hf.ne_zero i)
  rw [inner_axes hf, Fin.sum_univ_three] at o
  have n0 := mul_ne_zero (hu 0) (hu 2)
  have n1 := mul_ne_zero (hu 1) (hu 2)
  have m0 := mul_ne_zero (hw 0) (hw 2)
  have m1 := mul_ne_zero (hw 1) (hw 2)
  have key : 0 < (⟪u, f 0⟫_ℝ * ⟪u, f 2⟫_ℝ) * (⟪w, f 0⟫_ℝ * ⟪w, f 2⟫_ℝ) ∧ 0 < (⟪u, f 1⟫_ℝ * ⟪u, f 2⟫_ℝ) * (⟪w, f 1⟫_ℝ * ⟪w, f 2⟫_ℝ) := by
    unfold octant at e
    constructor
    · rcases n0.lt_or_gt with a | a <;> rcases m0.lt_or_gt with b | b
      · exact mul_pos_of_neg_of_neg a b
      · rw [ite_eq_right (not_lt.2 a.le), ite_eq_left b] at e; split_ifs at e <;> exact absurd e (by decide)
      · rw [ite_eq_left a, ite_eq_right (not_lt.2 b.le)] at e; split_ifs at e <;> exact absurd e (by decide)
      · exact mul_pos a b
    · rcases n1.lt_or_gt with a | a <;> rcases m1.lt_or_gt with b | b
      · exact mul_pos_of_neg_of_neg a b
      · simp only [not_lt.2 a.le, b, ite_true, ite_false] at e; split_ifs at e <;> exact absurd e (by decide)
      · simp only [not_lt.2 b.le, a, ite_true, ite_false] at e; split_ifs at e <;> exact absurd e (by decide)
      · exact mul_pos a b
  have t := mul_self_pos.2 (mul_ne_zero (hu 2) (hw 2))
  have h0 := div_pos key.1 (q 0)
  have h1 := div_pos key.2 (q 1)
  have h2 := div_pos t (q 2)
  have : ⟪u, f 0⟫_ℝ * ⟪u, f 2⟫_ℝ * (⟪w, f 0⟫_ℝ * ⟪w, f 2⟫_ℝ) / ⟪f 0, f 0⟫_ℝ + ⟪u, f 1⟫_ℝ * ⟪u, f 2⟫_ℝ * (⟪w, f 1⟫_ℝ * ⟪w, f 2⟫_ℝ) / ⟪f 1, f 1⟫_ℝ +
      ⟪u, f 2⟫_ℝ * ⟪w, f 2⟫_ℝ * (⟪u, f 2⟫_ℝ * ⟪w, f 2⟫_ℝ) / ⟪f 2, f 2⟫_ℝ = (⟪u, f 2⟫_ℝ * ⟪w, f 2⟫_ℝ) * 0 := by rw [← o]; ring
  rw [mul_zero] at this
  linarith

/-- **Finitely many rays have a proper labelling with four labels**: the octants of a generic frame, up to sign. -/
theorem exists_octants [Finite V] (h0 : ∀ v, x v ≠ 0) : ∃ f : Fin 3 → E, IsAxes f ∧ ∀ v w, (orthGraph x).Adj v w → octant f (x v) ≠ octant f (x w) := by
  obtain ⟨f, hf, h⟩ := exists_generic x h0
  exact ⟨f, hf, fun v w o => octant_ne hf (h v) (h w) o.2⟩

/-- **Any set of rays, also an infinite one, has a proper labelling with four labels.** -/
theorem exists_labelling (h0 : ∀ v, x v ≠ 0) : Nonempty ((orthGraph x).Coloring (Fin 4)) := by
  refine SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom fun G' hG' => ?_
  have : Finite G'.verts := hG'
  have h := exists_octants (x := fun v : G'.verts => x v) fun v => h0 v
  exact ⟨fun v => octant h.choose (x v), fun {v w} o => h.choose_spec.2 v w ⟨fun e => (G'.adj_sub o).ne (congrArg Subtype.val e), (G'.adj_sub o).2⟩⟩

end SixPaths
