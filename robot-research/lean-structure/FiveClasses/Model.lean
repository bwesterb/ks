import FiveClasses.Parity
import CosineField.Main
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The intrinsic labels (081, section 1)

`exists_model`: rays with rational squared cosines have rational coordinates in a positive form of square determinant
(from `CosineField.scaled`, 049b).  `Model.inClass`: the class of `tan² θ` at a turn is the label of the pivot. -/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace FiveClasses

variable {V : Type}

/-- Rational coordinates `X v` for the rays `x v`: the form `p, q, pq` is the inner product up to factors `k v`. -/
structure Model (x : V → E) (p q : ℚ) (X : V → Q3) (k : V → ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  ne : ∀ v, X v ≠ 0
  hk : ∀ v, k v ≠ 0
  eq : ∀ v w, ((B p q (X v) (X w) : ℚ) : ℝ) = k v * k w * ⟪x v, x w⟫_ℝ

theorem exists_model {x : V → E} (hx : IsKS x) (hr : RationalSquaredCosines x) : ∃ p q X k, Model x p q X k := by
  obtain ⟨l, hl, hF⟩ := scaled hx
  have le : cosField x ≤ (algebraMap ℚ ℝ).fieldRange := by
    refine Subfield.closure_le.2 ?_
    rintro r ⟨v, w, rfl⟩
    obtain ⟨q, hq⟩ := hr v w
    exact ⟨q, by rw [hq]; rfl⟩
  have hg : ∀ v w, ∃ g : ℚ, (g : ℝ) = l v * l w * ⟪x v, x w⟫_ℝ := fun v w => by
    obtain ⟨g, hg⟩ := le (hF v w); exact ⟨g, by rw [← hg]; rfl⟩
  choose g hg using hg
  obtain ⟨T, hT⟩ := exists_minimalList hx
  obtain ⟨b, hb⟩ := hT.nonempty
  have ax := hT.axes b hb
  have pos : ∀ i, 0 < g (b i) (b i) := fun i => by
    have : (0 : ℝ) < g (b i) (b i) := by
      rw [hg, real_inner_self_eq_norm_sq]
      have := norm_pos_iff.2 (ax.ne_zero i); have h2 := hl (b i)
      have : 0 < ‖x (b i)‖ := this
      rw [← sq]; positivity
    exact_mod_cast this
  set n := fun i => g (b i) (b i) with hn
  have expand : ∀ v w, g v w = ∑ i, g v (b i) * g w (b i) / n i := by
    intro v w
    have : ((g v w : ℚ) : ℝ) = ((∑ i, g v (b i) * g w (b i) / n i : ℚ) : ℝ) := by
      push_cast
      rw [hg, ax.inner (x v) (x w), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := norm_ne_zero_iff.2 (ax.ne_zero i); have h2 := hl (b i)
      rw [hn]; dsimp only
      rw [hg, hg, hg, real_inner_self_eq_norm_sq]
      simp only [coord, Function.comp] at h1 ⊢
      field_simp
    exact_mod_cast this
  set D := n 0 * n 1 * n 2 with hD
  have p0 := pos 0; have p1 := pos 1; have p2 := pos 2
  have Dp : 0 < D := mul_pos (mul_pos p0 p1) p2
  have DR : (0 : ℝ) < D := by exact_mod_cast Dp
  set X : V → Q3 := fun v => ![g v (b 0) / n 0, g v (b 1) / n 1, g v (b 2) / (n 2 * (n 0 * n 1))] with hX
  have eq : ∀ v w, B (D * n 0) (D * n 1) (X v) (X w) = D * g v w := by
    intro v w
    rw [expand, Fin.sum_univ_three]
    have a0 := p0.ne'; have a1 := p1.ne'; have a2 := p2.ne'
    simp only [B, hX, hD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change n 0 ≠ 0 at a0; change n 1 ≠ 0 at a1; change n 2 ≠ 0 at a2
    field_simp
  refine ⟨D * n 0, D * n 1, X, fun v => l v * √(D : ℝ), mul_pos Dp p0, mul_pos Dp p1, fun v e => ?_, fun v =>
    mul_ne_zero (hl v) (Real.sqrt_pos.2 DR).ne', fun v w => ?_⟩
  · have h := eq v v
    rw [e] at h
    have : D * g v v = 0 := by rw [← h]; simp [B]
    have : g v v = 0 := (mul_eq_zero.1 this).resolve_left Dp.ne'
    have : (g v v : ℝ) = 0 := by exact_mod_cast this
    rw [hg] at this
    simp [hl v, hx.ne_zero v] at this
  · rw [eq]; push_cast; rw [hg]
    have := Real.mul_self_sqrt DR.le
    linear_combination (-(l v * l w * ⟪x v, x w⟫_ℝ)) * this

theorem cos_angle_sq (a b : E) : Real.cos (InnerProductGeometry.angle a b) ^ 2 = cosSq a b := by
  rw [InnerProductGeometry.cos_angle, cosSq, div_pow, mul_pow]

theorem tan_sq_of {θ : ℝ} (h : Real.cos θ ≠ 0) : Real.tan θ ^ 2 = (Real.cos θ ^ 2)⁻¹ - 1 := by
  rw [← Real.inv_one_add_tan_sq h, inv_inv]; ring

namespace Model
variable {x : V → E} {p q : ℚ} {X : V → Q3} {k : V → ℝ} (M : Model x p q X k)
include M

theorem orth (v w : V) : B p q (X v) (X w) = 0 ↔ ⟪x v, x w⟫_ℝ = 0 := by
  have := M.eq v w
  rw [← Rat.cast_eq_zero (α := ℝ), this]
  simp [M.hk v, M.hk w]

theorem Q_pos (v : V) : 0 < B p q (X v) (X v) := B_pos M.hp M.hq (M.ne v)

theorem cosSq_eq (v w : V) : cosSq (x v) (x w) =
    ((B p q (X v) (X w) ^ 2 / (B p q (X v) (X v) * B p q (X w) (X w)) : ℚ) : ℝ) := by
  have a := (M.Q_pos v).ne'; have b := (M.Q_pos w).ne'
  have a' : ((B p q (X v) (X v) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast a
  have b' : ((B p q (X w) (X w) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast b
  push_cast
  rw [M.eq] at a' b' ⊢
  rw [M.eq, M.eq]
  rw [real_inner_self_eq_norm_sq] at a' b' ⊢
  rw [real_inner_self_eq_norm_sq, cosSq]
  have := M.hk v; have := M.hk w
  have : ‖x v‖ ≠ 0 := fun h => a' (by rw [h]; ring)
  have : ‖x w‖ ≠ 0 := fun h => b' (by rw [h]; ring)
  field_simp

/-- `[cos² θ] = a(y) a(z)`. -/
theorem cos_class {v y z : V} (h : IsTurn x v y z) {c : ℚ} (hc : Real.cos (turnAngle x y z) ^ 2 = c) :
    c ≠ 0 ∧ cls c = lab p q (X y) * lab p q (X z) := by
  rw [turnAngle, cos_angle_sq, M.cosSq_eq] at hc
  replace hc := Rat.cast_injective hc
  have a := (M.Q_pos y).ne'; have b := (M.Q_pos z).ne'
  have o : B p q (X y) (X z) ≠ 0 := fun e => h.not_orth ((M.orth y z).1 e)
  have c0 : c ≠ 0 := by rw [← hc]; exact div_ne_zero (pow_ne_zero 2 o) (mul_ne_zero a b)
  refine ⟨c0, ?_⟩
  unfold lab
  rw [← cls_mul a b, cls_eq c0 (mul_ne_zero a b)]
  exact ⟨B p q (X y) (X z), by rw [← hc]; field_simp⟩

/-- **The label of the pivot**: at a turn `θ` through `v`, `tan² θ` is rational, positive and in the class of `Q(v)`. -/
theorem tan_class (hx : IsKS x) {v y z : V} (h : IsTurn x v y z) : ∃ t : ℚ, 0 < t ∧
    Real.tan (turnAngle x y z) ^ 2 = t ∧ cls t = lab p q (X v) := by
  have a := M.Q_pos y; have b := M.Q_pos z
  have o : B p q (X y) (X z) ≠ 0 := fun e => h.not_orth ((M.orth y z).1 e)
  have c0 : Real.cos (turnAngle x y z) ≠ 0 := by
    intro e
    have := cos_angle_sq (x y) (x z)
    rw [show InnerProductGeometry.angle (x y) (x z) = turnAngle x y z from rfl, e, cosSq, eq_comm] at this
    have n1 := norm_ne_zero_iff.2 (hx.ne_zero y); have n2 := norm_ne_zero_iff.2 (hx.ne_zero z)
    exact h.not_orth (by simpa [n1, n2, hx.ne_zero] using this)
  have hp := pivot ((M.orth v y).2 h.left) ((M.orth v z).2 h.right)
  -- `y` and `z` are not parallel
  have cr0 : B p q (X y) (X y) * B p q (X z) (X z) - B p q (X y) (X z) ^ 2 ≠ 0 := by
    intro e
    set r := B p q (X y) (X z) / B p q (X y) (X y) with hr
    have : X z = r • X y := by
      rw [← sub_eq_zero]
      apply eq_zero_of_B M.hp M.hq
      rw [B_sub, B_sub', B_sub', B_smul, B_smul', B_smul, B_smul', B_comm (X z) (X y), hr]
      field_simp
      linear_combination e
    -- then the real vectors are parallel as well
    have n0 : ⟪x z - (r * k y / k z) • x y, x z - (r * k y / k z) • x y⟫_ℝ = 0 := by
      have e1 := M.eq z z; have e2 := M.eq y z; have e3 := M.eq y y
      rw [this, B_smul, B_smul'] at e1
      rw [this, B_smul] at e2
      push_cast at e1 e2
      rw [e3] at e1 e2
      have ky := M.hk y; have kz := M.hk z
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, real_inner_comm (x y) (x z)]
      have a2 : ⟪x y, x z⟫_ℝ = r * k y / k z * ⟪x y, x y⟫_ℝ := by
        field_simp; apply mul_left_cancel₀ ky; linear_combination -e2
      have a1 : ⟪x z, x z⟫_ℝ = (r * k y / k z) ^ 2 * ⟪x y, x y⟫_ℝ := by
        field_simp; linear_combination -e1
      rw [a1, a2]; simp; ring
    exact hx.not_parallel y z h.ne _ (sub_eq_zero.1 (inner_self_eq_zero.1 n0))
  have dp : 0 < B p q (X y) (X y) * B p q (X z) (X z) - B p q (X y) (X z) ^ 2 := by
    refine lt_of_le_of_ne ?_ (Ne.symm cr0)
    have v0 := M.Q_pos v
    by_contra hh
    push Not at hh
    nlinarith [sq_nonneg (B p q (X v) (cr p q (X y) (X z)))]
  refine ⟨(B p q (X y) (X y) * B p q (X z) (X z) - B p q (X y) (X z) ^ 2) / B p q (X y) (X z) ^ 2, by positivity, ?_, ?_⟩
  · rw [tan_sq_of c0, turnAngle, cos_angle_sq, M.cosSq_eq, ← Rat.cast_inv, ← Rat.cast_one, ← Rat.cast_sub]
    congr 1
    field_simp
  · unfold lab
    rw [cls_eq (div_ne_zero cr0 (pow_ne_zero 2 o)) (M.Q_pos v).ne']
    exact ⟨B p q (X v) (cr p q (X y) (X z)) / B p q (X y) (X z), by rw [div_pow, ← hp]; ring⟩

theorem inClass (hx : IsKS x) {v y z : V} (h : IsTurn x v y z) {s : ℚ} (hs : s ≠ 0) :
    InClass s (Real.tan (turnAngle x y z) ^ 2) ↔ cls s = lab p q (X v) := by
  obtain ⟨t, t0, ht, hc⟩ := M.tan_class hx h
  rw [ht, ← hc]
  constructor
  · rintro ⟨r, hr, e⟩
    have : t = s * r ^ 2 := by exact_mod_cast e
    rw [this, cls_mul_sq hr]
  · intro e
    obtain ⟨r, hr⟩ := (cls_eq hs t0.ne').1 e
    have r0 : r ≠ 0 := by rintro rfl; exact (mul_ne_zero hs t0.ne') (by simpa using hr)
    refine ⟨r / s, div_ne_zero r0 hs, ?_⟩
    have : t = s * (r / s) ^ 2 := by rw [div_pow, ← hr]; field_simp
    exact_mod_cast this

/-- The class of `tan² θ` has a squarefree representative. -/
theorem exists_class (hx : IsKS x) {v y z : V} (h : IsTurn x v y z) : ∃ s : ℕ, Squarefree s ∧
    InClass s (Real.tan (turnAngle x y z) ^ 2) ∧ cls s = lab p q (X v) := by
  obtain ⟨t, t0, ht, hc⟩ := M.tan_class hx h
  obtain ⟨s, hs, r, hr, e⟩ := exists_squarefree t0
  have : InClass s (Real.tan (turnAngle x y z) ^ 2) := ⟨r, hr, by rw [ht, e]; push_cast; ring⟩
  exact ⟨s, hs, this, (M.inClass hx h (by exact_mod_cast hs.ne_zero)).1 this⟩

end Model

/-- Three pairwise orthogonal rays determine each other. -/
theorem uniq {x : V → E} (hx : IsKS x) {v p q n : V} (vp : ⟪x v, x p⟫_ℝ = 0) (vq : ⟪x v, x q⟫_ℝ = 0)
    (pq : ⟪x p, x q⟫_ℝ = 0) (vn : ⟪x v, x n⟫_ℝ = 0) (pn : ⟪x p, x n⟫_ℝ = 0) : n = q := by
  have ax : IsAxes (x ∘ ![v, p, q]) := by
    refine ⟨fun i => hx.ne_zero _, fun i j hij => ?_⟩
    have a := vp; have b := vq; have c := pq
    rw [real_inner_comm] at a b c
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  obtain ⟨r, hr⟩ := ax.eq_smul (l := 2) (p := x n) (fun m hm => by
    have a := vn; have b := pn
    rw [real_inner_comm] at a b
    fin_cases m
    · simp [coord, a]
    · simp [coord, b]
    · exact absurd rfl hm)
  by_contra h
  exact hx.not_parallel q n (Ne.symm h) r hr

/-- A finite part of the system in which no ray can be left out. -/
theorem exists_part {x : V → E} (hx : IsKS x) : ∃ s : Finset V, Tight fun v w : s => ⟪x v, x w⟫_ℝ = 0 := by
  classical
  obtain ⟨T, hT, hc⟩ := exists_finite hx
  refine exists_tight (R := fun v w => ⟪x v, x w⟫_ℝ = 0) (fun v w h => by rw [real_inner_comm]; exact h)
    (fun v h => hx.ne_zero v (inner_self_eq_zero.1 h)) (fun v p q n => uniq hx) (T.biUnion fun b => Finset.univ.image b) ?_
  intro c h
  obtain ⟨b, hb, hi⟩ := hc (Subtype.val '' c) (by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ _; exact h v hv w hw)
  have m : ∀ i, b i ∈ T.biUnion fun b => Finset.univ.image b := fun i =>
    Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have o := (hT b hb).orth
  refine ⟨⟨_, m 0⟩, ⟨_, m 1⟩, ⟨_, m 2⟩, o 0 1 (by decide), o 0 2 (by decide), o 1 2 (by decide), ?_, ?_, ?_⟩ <;>
    exact fun h => hi _ ⟨_, h, rfl⟩

end FiveClasses
