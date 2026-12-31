import CubicCurve.Pairs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Four vectors with all products -1 are a four-point probability space

and a cubic is determined on all frames, up to a factor, by three special directions of this kind.
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace CubicCurve

theorem ip (x y : E) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- Four vectors of ℝ³ satisfy a linear relation. -/
theorem relation (A : Fin 4 → E) : ∃ k : Fin 4 → ℝ, ∑ i, k i • A i = 0 ∧ ∃ i, k i ≠ 0 := by
  have : ¬LinearIndependent ℝ A := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
  rw [Fintype.linearIndependent_iff] at this
  push Not at this
  exact this

/-- Four vectors with all mutual products -1. -/
def IsQuad (A : Fin 4 → E) : Prop := ∀ i j, i ≠ j → ⟪A i, A j⟫_ℝ = -1

/-- The weights `1 / (|A i|² + 1)`. -/
noncomputable def wt (A : Fin 4 → E) (i : Fin 4) : ℝ := (⟪A i, A i⟫_ℝ + 1)⁻¹

variable {A : Fin 4 → E}

theorem wt_pos (A : Fin 4 → E) (i : Fin 4) : 0 < wt A i :=
  inv_pos.2 (by linarith [real_inner_self_nonneg (x := A i)])

theorem gram (h : IsQuad A) (i j : Fin 4) : ⟪A i, A j⟫_ℝ = (if i = j then (wt A i)⁻¹ else 0) - 1 := by
  by_cases e : i = j
  · subst e; simp [wt]
  · rw [h i j e]; simp [e]

theorem quad_sum (h : IsQuad A) : IsWeight (wt A) ∧ ∑ i, wt A i • A i = 0 := by
  obtain ⟨k, hk, i0, hi0⟩ := relation A
  have e : ∀ j, k j = (∑ i, k i) * wt A j := by
    intro j
    have := congrArg (fun x => ⟪x, A j⟫_ℝ) hk
    simp only [sum_inner, inner_smul_left, gram h, inner_zero_left, mul_sub, mul_ite, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one] at this
    simp only [RCLike.conj_to_real] at this
    have w := (wt_pos A j).ne'
    field_simp at this
    linarith
  set K := ∑ i, k i with hK
  have K0 : K ≠ 0 := fun h0 => hi0 (by rw [e, h0, zero_mul])
  refine ⟨⟨wt_pos A, ?_⟩, ?_⟩
  · have : K * ∑ i, wt A i = K * 1 := by
      rw [Finset.mul_sum, mul_one]
      nth_rw 2 [hK]
      exact Finset.sum_congr rfl fun i _ => (e i).symm
    exact mul_left_cancel₀ K0 this
  · have : K • ∑ i, wt A i • A i = 0 := by
      rw [Finset.smul_sum, ← hk]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← e i]
    exact (smul_eq_zero.1 this).resolve_left K0

/-- The coordinates `x ↦ (⟪A i, x⟫)`. -/
noncomputable def coord (A : Fin 4 → E) : E →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x i := ⟪A i, x⟫_ℝ
  map_add' x y := by funext i; simp [inner_add_right]
  map_smul' t x := by funext i; simp [inner_smul_right]

theorem coord_apply (A : Fin 4 → E) (x : E) (i : Fin 4) : coord A x i = ⟪A i, x⟫_ℝ := rfl

theorem coord_sum (h : IsQuad A) {f : Fin 4 → ℝ} (hf : mean (wt A) f = 0) :
    coord A (∑ i, (wt A i * f i) • A i) = f := by
  funext j
  have hf' : ∑ i, wt A i * f i = 0 := hf
  have w := (wt_pos A j).ne'
  simp only [coord_apply, inner_sum, inner_smul_right, gram h, mul_sub, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one, hf', sub_zero]
  field_simp

theorem coord_inj (h : IsQuad A) {x : E} (hx : coord A x = 0) : x = 0 := by
  have li : LinearIndependent ℝ (fun i : Fin 3 => A i.succ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have e : ∀ j : Fin 4, ∑ i : Fin 3, c i * ⟪A i.succ, A j⟫_ℝ = 0 := by
      intro j
      have := congrArg (fun x => ⟪x, A j⟫_ℝ) hc
      simpa [sum_inner, inner_smul_left] using this
    have e0 := e 0
    simp only [gram h, Fin.succ_ne_zero, ite_false, zero_sub, mul_neg, mul_one,
      Finset.sum_neg_distrib, neg_eq_zero] at e0
    intro j
    have ej := e j.succ
    simp only [gram h, Fin.succ_inj, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one, e0, sub_zero] at ej
    exact (mul_eq_zero.1 ej).resolve_right (inv_ne_zero (wt_pos A _).ne')
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp)
  have all : ∀ y ∈ Submodule.span ℝ (Set.range fun i : Fin 3 => A i.succ), ⟪y, x⟫_ℝ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact congrFun hx i.succ
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul t y _ hy => rw [inner_smul_left, hy, mul_zero]
  exact inner_self_eq_zero.1 (all x (sp ▸ Submodule.mem_top))

theorem coord_mean (h : IsQuad A) (x : E) : mean (wt A) (coord A x) = 0 := by
  have := congrArg (fun y => ⟪y, x⟫_ℝ) (quad_sum h).2
  simpa [mean, coord_apply, sum_inner, inner_smul_left] using this

theorem expand (h : IsQuad A) (x : E) : ∑ i, (wt A i * ⟪A i, x⟫_ℝ) • A i = x := by
  refine sub_eq_zero.1 (coord_inj h ?_)
  rw [map_sub]
  exact sub_eq_zero.2 (coord_sum h (coord_mean h x))

theorem isModel (h : IsQuad A) : IsModel (wt A) (coord A) where
  weight := (quad_sum h).1
  mean_zero := coord_mean h
  isometry x y := by
    nth_rw 2 [← expand h x]
    simp only [mean, Pi.mul_apply, coord_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun i _ => by ring
  onto f hf := ⟨_, coord_sum h hf⟩

theorem coord_A (h : IsQuad A) (i : Fin 4) : coord A (A i) = rayA (wt A) i := by
  funext j
  rw [coord_apply, gram h, rayA, Pi.sub_apply, Pi.one_apply, Pi.single_apply]
  by_cases e : j = i
  · subst e; simp
  · simp [e]

/-! ### Cubics -/

section
variable {C D : E → E → E → ℝ}

theorem IsCubic.comb (hC : IsCubic C) (hD : IsCubic D) (r : ℝ) :
    IsCubic fun x y z => C x y z - r * D x y z where
  add x x' y z := by simp only [hC.add, hD.add]; ring
  smul t x y z := by simp only [hC.smul, hD.smul]; ring
  swap x y z := by simp only [hC.swap x y z, hD.swap x y z]
  swap' x y z := by simp only [hC.swap' x y z, hD.swap' x y z]

/-- The trace form of `w`. -/
noncomputable def tr (w x y z : E) : ℝ :=
  ⟪w, x⟫_ℝ * ⟪y, z⟫_ℝ + ⟪w, y⟫_ℝ * ⟪x, z⟫_ℝ + ⟪w, z⟫_ℝ * ⟪x, y⟫_ℝ

theorem tr_cubic (w : E) : IsCubic (tr w) where
  add x x' y z := by simp only [tr, inner_add_left, inner_add_right]; ring
  smul t x y z := by
    simp only [tr, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  swap x y z := by simp only [tr, real_inner_comm x y]; ring
  swap' x y z := by simp only [tr, real_inner_comm y z]; ring

/-- The cubic of the model. -/
noncomputable def mc (p : Fin 4 → ℝ) (Φ : E →ₗ[ℝ] (Fin 4 → ℝ)) (x y z : E) : ℝ :=
  mean p (Φ x * Φ y * Φ z)

theorem mc_cubic (p : Fin 4 → ℝ) (Φ : E →ₗ[ℝ] (Fin 4 → ℝ)) : IsCubic (mc p Φ) where
  add x x' y z := by simp only [mc, map_add, add_mul, mean_add]
  smul t x y z := by simp only [mc, map_smul, smul_mul_assoc, mean_smul]
  swap x y z := by simp only [mc, mul_comm (Φ x)]
  swap' x y z := by simp only [mc, mul_assoc, mul_comm (Φ y)]

theorem IsCubic.add2 (h : IsCubic C) (x y y' z : E) : C x (y + y') z = C x y z + C x y' z := by
  rw [h.swap, h.add, h.swap y, h.swap y']

theorem IsCubic.add3 (h : IsCubic C) (x y z z' : E) : C x y (z + z') = C x y z + C x y z' := by
  rw [h.swap', h.add2, h.swap' x z, h.swap' x z']

theorem IsCubic.smul2 (h : IsCubic C) (t : ℝ) (x y z : E) : C x (t • y) z = t * C x y z := by
  rw [h.swap, h.smul, h.swap y]

theorem IsCubic.smul3 (h : IsCubic C) (t : ℝ) (x y z : E) : C x y (t • z) = t * C x y z := by
  rw [h.swap', h.smul2, h.swap' x z]

/-- On the plane of a special direction the form is scalar. -/
theorem Special.scalar (h : IsCubic C) {x : E} (hx : x ≠ 0) (s : Special C x) :
    ∃ c, ∀ y z, ⟪x, y⟫_ℝ = 0 → ⟪x, z⟫_ℝ = 0 → C x y z = c * ⟪y, z⟫_ℝ := by
  have : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩
  let b := (stdOrthonormalBasis ℝ (Submodule.span ℝ {x})ᗮ).reindex
    (finCongr (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (E := E) (n := 2) (v := x) hx))
  have bo : ∀ i, ⟪x, (b i : E)⟫_ℝ = 0 := fun i =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b i).2
  have ex : ∀ y, ⟪x, y⟫_ℝ = 0 → y = ⟪(b 0 : E), y⟫_ℝ • (b 0 : E) + ⟪(b 1 : E), y⟫_ℝ • (b 1 : E) := by
    intro y hy
    have := b.sum_repr ⟨y, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hy⟩
    have := congrArg (Subtype.val) this
    simpa [Fin.sum_univ_two, b.repr_apply_apply] using this.symm
  have on : ∀ i j, ⟪(b i : E), (b j : E)⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    simpa using this
  have n0 := on 0 0
  have n1 := on 1 1
  have n01 := on 0 1
  have n10 := on 1 0
  simp only [ite_true, zero_ne_one, one_ne_zero, ite_false] at n0 n1 n01 n10
  have c01 := s _ _ (bo 0) (bo 1) n01
  have cpm := s ((b 0 : E) + b 1) ((b 0 : E) + (-1 : ℝ) • (b 1 : E))
    (by rw [inner_add_right, bo, bo, add_zero])
    (by rw [inner_add_right, inner_smul_right, bo, bo]; ring)
    (by simp only [inner_add_right, inner_add_left, inner_smul_right, n0, n1, n01, n10]; ring)
  have c10 : C x (b 1) (b 0) = 0 := by rw [← h.swap', c01]
  simp only [h.add2, h.add3, h.smul3, c01, c10] at cpm
  refine ⟨C x (b 0) (b 0), fun y z hy hz => ?_⟩
  generalize (b 0 : E) = u at *
  generalize (b 1 : E) = w at *
  have e1 := ex y hy
  have e2 := ex z hz
  generalize ⟪u, y⟫_ℝ = y0 at *
  generalize ⟪w, y⟫_ℝ = y1 at *
  generalize ⟪u, z⟫_ℝ = z0 at *
  generalize ⟪w, z⟫_ℝ = z1 at *
  rw [e1, e2]
  simp only [h.add2, h.add3, h.smul2, h.smul3, c01, c10, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, n0, n1, n01, n10, RCLike.conj_to_real]
  linear_combination (-(y1 * z1)) * cpm

/-- The linear equations for the ten coefficients: only the solution 0. -/
theorem coeffs_zero (h : IsCubic C) {a b c s : E} {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hs : s = a + b + c)
    (ha : ∀ y z, (y = b ∨ y = c) → (z = b ∨ z = c) → C a y z = p * C s y z)
    (hb : ∀ y z, (y = a ∨ y = c) → (z = a ∨ z = c) → C b y z = q * C s y z)
    (hc : ∀ y z, (y = a ∨ y = b) → (z = a ∨ z = b) → C c y z = r * C s y z)
    (h0 : C a b c = 0) :
    C a a a = 0 ∧ C b b b = 0 ∧ C c c c = 0 ∧ C a a b = 0 ∧ C a a c = 0 ∧ C a b b = 0 ∧
      C b b c = 0 ∧ C a c c = 0 ∧ C b c c = 0 := by
  have a1 := ha b b (by simp) (by simp)
  have a2 := ha b c (by simp) (by simp)
  have a3 := ha c c (by simp) (by simp)
  have b1 := hb a a (by simp) (by simp)
  have b2 := hb a c (by simp) (by simp)
  have b3 := hb c c (by simp) (by simp)
  have c1 := hc a a (by simp) (by simp)
  have c2 := hc a b (by simp) (by simp)
  have c3 := hc b b (by simp) (by simp)
  simp only [hs, h.add] at a1 a2 a3 b1 b2 b3 c1 c2 c3
  have s1 : C b a a = C a a b := by rw [h.swap, h.swap']
  have s2 : C c a a = C a a c := by rw [h.swap, h.swap']
  have s3 : C c b b = C b b c := by rw [h.swap, h.swap']
  have s4 : C b a c = 0 := by rw [h.swap, h0]
  have s5 : C c a b = 0 := by rw [h.swap, h.swap', h0]
  have s6 : C b a b = C a b b := by rw [h.swap]
  have s7 : C c b c = C b c c := by rw [h.swap]
  have s8 : C c a c = C a c c := by rw [h.swap]
  have s9 : C c a a = C a a c := s2
  rw [h0, s7] at a2
  rw [s4, s8] at b2
  rw [s5, s6] at c2
  rw [s1, s2] at b1 c1
  rw [s3] at a1 c3
  have k1 : C b b c + C b c c = 0 := by
    have : p * (0 + C b b c + C b c c) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hp.ne']
  have k2 : C a a c + C a c c = 0 := by
    have : q * (C a a c + 0 + C a c c) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hq.ne']
  have k3 : C a a b + C a b b = 0 := by
    have : r * (C a a b + C a b b + 0) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hr.ne']
  -- `x, y, z` are the diagonal values of the form at `s`
  set x := C a a a + C a a b + C a a c with hx
  set y := C a b b + C b b b + C b b c with hy
  set z := C a c c + C b c c + C c c c with hz
  have l1 : r * y + q * z = 0 := by linarith
  have l2 : r * x + p * z = 0 := by linarith
  have l3 : q * x + p * y = 0 := by linarith
  have x0 : x = 0 := by
    have : 2 * (q * r) * x = 0 := by linear_combination q * l2 + r * l3 - p * l1
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have y0 : y = 0 := by
    rw [x0, mul_zero, zero_add] at l3
    exact (mul_eq_zero.1 l3).resolve_left hp.ne'
  have z0 : z = 0 := by
    rw [x0, mul_zero, zero_add] at l2
    exact (mul_eq_zero.1 l2).resolve_left hp.ne'
  rw [y0] at a1 c3
  rw [z0] at a3 b3
  rw [x0] at b1 c1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Three special directions determine the cubic on all frames up to a factor.** -/
theorem proportional (h : IsQuad A) (hC : IsCubic C) (hs : ∀ i : Fin 3, Special C (A i.succ)) :
    ∃ r, ∀ x y z, ⟪x, y⟫_ℝ = 0 → ⟪x, z⟫_ℝ = 0 → ⟪y, z⟫_ℝ = 0 →
      C x y z = r * mc (wt A) (coord A) x y z := by
  obtain ⟨hw, hA⟩ := quad_sum h
  set p := wt A with hp
  have pp := hw.pos
  have p1 := hw.sum_one
  have A0 : ∀ i, A i ≠ 0 := by
    intro i e
    have := h i (i + 1) (by simp)
    rw [e, inner_zero_left] at this
    norm_num at this
  choose c hc using fun i => (hs i).scalar hC (A0 _)
  -- the trace part
  obtain ⟨w, hw'⟩ := (isModel h).onto
    (Fin.cons (-(∑ i : Fin 3, p i.succ * c i) / p 0) c) (by
      rw [mean, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← hp]
      have := (pp 0).ne'
      field_simp
      ring)
  have wA : ∀ i : Fin 3, ⟪w, A i.succ⟫_ℝ = c i := by
    intro i
    rw [real_inner_comm, ← coord_apply, hw', Fin.cons_succ]
  -- the dual vectors
  set e : Fin 3 → E := fun i => p i.succ • (A i.succ - A 0) with he
  have es : A 0 = -(e 0 + e 1 + e 2) := by
    rw [Fin.sum_univ_four] at hA
    rw [Fin.sum_univ_four] at p1
    have : e 0 + e 1 + e 2 = (p 0 • A 0 + p 1 • A 1 + p 2 • A 2 + p 3 • A 3) -
        (p 0 + p 1 + p 2 + p 3) • A 0 := by
      simp only [he, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (2 : Fin 3).succ = 3 from rfl]
      module
    rw [this, hA, p1]; module
  have ae : ∀ i : Fin 3, e i = p i.succ • A i.succ + p i.succ • (e 0 + e 1 + e 2) := by
    intro i
    have : e 0 + e 1 + e 2 = -A 0 := by rw [es, neg_neg]
    rw [this, he]; simp only; module
  have orth : ∀ i j : Fin 3, i ≠ j → ⟪A i.succ, e j⟫_ℝ = 0 := by
    intro i j hij
    simp only [he, inner_smul_right, inner_sub_right]
    rw [h _ _ (fun q => hij (Fin.succ_injective _ q)), h _ _ (Fin.succ_ne_zero i)]; ring
  have eip : ∀ i j : Fin 3, i ≠ j → ⟪e i, e j⟫_ℝ = p i.succ * p j.succ / p 0 := by
    intro i j hij
    simp only [he, inner_smul_right, inner_sub_right, inner_smul_left, inner_sub_left,
      RCLike.conj_to_real]
    rw [h _ _ (fun q => hij (Fin.succ_injective _ q)), h _ _ (Fin.succ_ne_zero i),
      h _ _ (Fin.succ_ne_zero j).symm, gram h 0 0, ite_eq_left rfl, ← hp]
    field_simp
    ring
  -- both forms without their trace parts vanish on the planes of the three directions
  have hC0 := hC.comb (tr_cubic w) 1
  have hM0 := (mc_cubic p (coord A)).comb (tr_cubic (A 0)) 1
  set C0 : E → E → E → ℝ := fun x y z => C x y z - 1 * tr w x y z with dC
  set M0 : E → E → E → ℝ := fun x y z => mc p (coord A) x y z - 1 * tr (A 0) x y z with dM
  have vC : ∀ i : Fin 3, ∀ y z, ⟪A i.succ, y⟫_ℝ = 0 → ⟪A i.succ, z⟫_ℝ = 0 → C0 (A i.succ) y z = 0 := by
    intro i y z hy hz
    simp only [dC, tr, hc i y z hy hz, wA, hy, hz]; ring
  have vM : ∀ i : Fin 3, ∀ y z, ⟪A i.succ, y⟫_ℝ = 0 → ⟪A i.succ, z⟫_ℝ = 0 → M0 (A i.succ) y z = 0 := by
    intro i y z hy hz
    have e1 : coord A (A i.succ) * coord A y = (-1 : ℝ) • coord A y := by
      funext j
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      by_cases q : j = i.succ
      · rw [q, coord_apply A y, hy]; ring
      · rw [coord_apply A (A i.succ), h j i.succ q]
    simp only [dM, tr, mc, e1, mean_smul_mul]
    rw [(isModel h).isometry, h 0 i.succ (Fin.succ_ne_zero i).symm, hy, hz]; ring
  have M1 : M0 (e 0) (e 1) (e 2) = 2 * (p 1 * p 2 * p 3) / p 0 ^ 2 := by
    have ce : ∀ i : Fin 3, ∀ j : Fin 3, coord A (e i) j.succ = if j = i then 1 else 0 := by
      intro i j
      by_cases q : j = i
      · subst q
        simp only [he, coord_apply, inner_smul_right, inner_sub_right, gram h, ite_true,
          Fin.succ_ne_zero, ite_false, ← hp]
        have := (pp j.succ).ne'
        field_simp
        ring
      · rw [coord_apply, orth j i q, ite_eq_right q]
    have ce0 : ∀ i : Fin 3, coord A (e i) 0 = -(p i.succ / p 0) := by
      intro i
      simp only [he, coord_apply, inner_smul_right, inner_sub_right, gram h, ite_true,
        (Fin.succ_ne_zero i).symm, ite_false, ← hp]
      have := (pp 0).ne'
      field_simp
      ring
    have t0 : ∀ i, ⟪A 0, e i⟫_ℝ = -(p i.succ / p 0) := ce0
    simp only [dM, tr, mc, mean, Fin.sum_univ_succ (n := 3), Pi.mul_apply, ce, ce0, t0,
      eip 0 1 (by decide), eip 0 2 (by decide), eip 1 2 (by decide)]
    simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 from rfl]
    have := (pp 0).ne'
    simp
    field_simp
    ring
  have M1' : M0 (e 0) (e 1) (e 2) ≠ 0 := by
    rw [M1]
    exact (div_pos (mul_pos two_pos (mul_pos (mul_pos (pp 1) (pp 2)) (pp 3)))
      (pow_pos (pp 0) 2)).ne'
  set r := C0 (e 0) (e 1) (e 2) / M0 (e 0) (e 1) (e 2) with hr
  have hR := hC0.comb hM0 r
  set R : E → E → E → ℝ := fun x y z => C0 x y z - r * M0 x y z with dR
  have vR : ∀ i : Fin 3, ∀ y z, ⟪A i.succ, y⟫_ℝ = 0 → ⟪A i.succ, z⟫_ℝ = 0 →
      R (e i) y z = p i.succ * R (e 0 + e 1 + e 2) y z := by
    intro i y z hy hz
    rw [ae i, hR.add, hR.smul, hR.smul]
    simp only [dR, vC i y z hy hz, vM i y z hy hz]; ring
  have R0 : R (e 0) (e 1) (e 2) = 0 := by
    simp only [dR, hr]; field_simp; ring
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9⟩ := coeffs_zero hR (pp 1) (pp 2) (pp 3) rfl
    (fun y z hy hz => vR 0 y z (by rcases hy with rfl | rfl <;> exact orth _ _ (by decide))
      (by rcases hz with rfl | rfl <;> exact orth _ _ (by decide)))
    (fun y z hy hz => vR 1 y z (by rcases hy with rfl | rfl <;> exact orth _ _ (by decide))
      (by rcases hz with rfl | rfl <;> exact orth _ _ (by decide)))
    (fun y z hy hz => vR 2 y z (by rcases hy with rfl | rfl <;> exact orth _ _ (by decide))
      (by rcases hz with rfl | rfl <;> exact orth _ _ (by decide))) R0
  -- so `R = 0`
  have ex : ∀ x : E, ∃ s t u : ℝ, x = s • e 0 + t • e 1 + u • e 2 := by
    intro x
    refine ⟨⟪A 1, x⟫_ℝ, ⟪A 2, x⟫_ℝ, ⟪A 3, x⟫_ℝ, ?_⟩
    have h1 := coord_mean h x
    rw [mean, Fin.sum_univ_four] at h1
    simp only [coord_apply, ← hp] at h1
    nth_rw 1 [← expand h x]
    rw [Fin.sum_univ_four]
    simp only [he, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl,
      ← hp]
    have h2 : p 0 * ⟪A 0, x⟫_ℝ =
        -(p 1 * ⟪A 1, x⟫_ℝ + p 2 * ⟪A 2, x⟫_ℝ + p 3 * ⟪A 3, x⟫_ℝ) := by linarith
    rw [h2]; module
  have RR : ∀ x y z, R x y z = 0 := by
    intro x y z
    obtain ⟨x0, x1, x2, rfl⟩ := ex x
    obtain ⟨y0, y1, y2, rfl⟩ := ex y
    obtain ⟨u0, u1, u2, rfl⟩ := ex z
    generalize e 0 = a at *
    generalize e 1 = b at *
    generalize e 2 = c' at *
    have s1 : R a b a = 0 := by rw [hR.swap', z4]
    have s2 : R b a a = 0 := by rw [hR.swap, s1]
    have s3 : R a c' a = 0 := by rw [hR.swap', z5]
    have s4 : R c' a a = 0 := by rw [hR.swap, s3]
    have s5 : R b a b = 0 := by rw [hR.swap, z6]
    have s6 : R b b a = 0 := by rw [hR.swap', s5]
    have s7 : R b c' b = 0 := by rw [hR.swap', z7]
    have s8 : R c' b b = 0 := by rw [hR.swap, s7]
    have s9 : R c' a c' = 0 := by rw [hR.swap, z8]
    have s10 : R c' c' a = 0 := by rw [hR.swap', s9]
    have s11 : R c' b c' = 0 := by rw [hR.swap, z9]
    have s12 : R c' c' b = 0 := by rw [hR.swap', s11]
    have s13 : R a c' b = 0 := by rw [hR.swap', R0]
    have s14 : R b a c' = 0 := by rw [hR.swap, R0]
    have s15 : R b c' a = 0 := by rw [hR.swap', s14]
    have s16 : R c' a b = 0 := by rw [hR.swap, s13]
    have s17 : R c' b a = 0 := by rw [hR.swap', s16]
    simp only [hR.add, hR.add2, hR.add3, hR.smul, hR.smul2, hR.smul3,
      z1, z2, z3, z4, z5, z6, z7, z8, z9, R0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
      s14, s15, s16, s17]
    ring
  refine ⟨r, fun x y z h1 h2 h3 => ?_⟩
  have := RR x y z
  simp only [dR, dC, dM, tr, h1, h2, h3] at this
  linarith

end

end CubicCurve
