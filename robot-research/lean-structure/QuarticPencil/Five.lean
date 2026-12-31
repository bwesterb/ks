import QuarticPencil.Octic
import QuarticPencil.Family

/-!
# At most four special rays (P31, Theorem A)

`sumsToZero_of_five`: a quartic with five special rays sums to zero on every base.  `at_most_four`: in a
family that does not have full rank in degree four, among any five labels that each lie in three different
listed bases two are the same ray.

Proof as in P31, section 3: a special ray `y` gives two zeros `s` of the octic `q(m(s))` (the two points
of the conic `m·m = 0` on the line `m·y = 0`), the first axis gives one (the other is at infinity), zeros
of different rays are different.  Nine zeros: the octic is 0, so `Q` is `|s|² H(s,s)` on the diagonal, and
one base with sum zero gives trace zero.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics (IsFrame exp3 ip3 onb_self onb_ne Bases)
open QuarticMaximum Polynomial

namespace QuarticPencil

variable {Q : E → E → E → E → ℝ}

/-- A special ray and two vectors of the same length that form a frame with it. -/
theorem special_pair (hQ : IsQuartic Q) {y p r : E} {N : ℝ} (hN : N ≠ 0) (y0 : y ≠ 0) (yp : ⟪y, p⟫_ℝ = 0)
    (yr : ⟪y, r⟫_ℝ = 0) (pr : ⟪p, r⟫_ℝ = 0) (pp : ⟪p, p⟫_ℝ = N ^ 2) (rr : ⟪r, r⟫_ℝ = N ^ 2) (sp : Special Q y) :
    re4 Q p r = 0 ∧ im4 Q p r = 0 := by
  have ny := norm_ne_zero_iff.2 y0
  have tr : IsTriple (‖y‖⁻¹ • y) (N⁻¹ • p) (N⁻¹ • r) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [inner_smul_left, inner_smul_right, conj_trivial, yp, yr, pr, pp, rr, real_inner_self_eq_norm_sq,
        mul_zero] <;>
      field_simp
  obtain ⟨h1, h2, -⟩ := Special.three hQ tr ((special_smul hQ (inv_ne_zero ny)).2 sp)
  have e1 : re4 Q (N⁻¹ • p) (N⁻¹ • r) = N⁻¹ ^ 4 * re4 Q p r := by
    simp only [re4, hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4]; ring
  have e2 : im4 Q (N⁻¹ • p) (N⁻¹ • r) = N⁻¹ ^ 4 * im4 Q p r := by
    simp only [im4, hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4]; ring
  rw [e1] at h1
  rw [e2] at h2
  have n4 : N⁻¹ ^ 4 ≠ 0 := pow_ne_zero 4 (inv_ne_zero hN)
  exact ⟨(mul_eq_zero.1 h1).resolve_left n4, (mul_eq_zero.1 h2).resolve_left n4⟩

/-- The points of the conic on the line of `v`: `s = κ (v₁ + i v₂)` with `1 + 2 κ v₀ = κ² (v₁² + v₂²)`. -/
theorem root_of_kappa (U : OrthonormalBasis (Fin 3) ℝ E) (v : E) {κ : ℝ}
    (hκ : 1 + 2 * κ * ⟪U 0, v⟫_ℝ - κ ^ 2 * (⟪U 1, v⟫_ℝ ^ 2 + ⟪U 2, v⟫_ℝ ^ 2) = 0) :
    ⟪v, stereoA U (κ * ⟪U 1, v⟫_ℝ) (κ * ⟪U 2, v⟫_ℝ)⟫_ℝ = 0 ∧ ⟪v, stereoB U (κ * ⟪U 1, v⟫_ℝ) (κ * ⟪U 2, v⟫_ℝ)⟫_ℝ = 0 := by
  obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := stereo_coords U (κ * ⟪U 1, v⟫_ℝ) (κ * ⟪U 2, v⟫_ℝ)
  constructor
  · rw [ip3 U, a0, a1, a2]; linear_combination ⟪U 1, v⟫_ℝ * hκ
  · rw [ip3 U, b0, b1, b2]; linear_combination ⟪U 2, v⟫_ℝ * hκ

theorem kappa_plus {n g0 g1 g2 : ℝ} (hn : n ^ 2 = g0 ^ 2 + g1 ^ 2 + g2 ^ 2) (h : n - g0 ≠ 0) :
    1 + 2 * (1 / (n - g0)) * g0 - (1 / (n - g0)) ^ 2 * (g1 ^ 2 + g2 ^ 2) = 0 := by
  have : g1 ^ 2 + g2 ^ 2 = (n - g0) * (n + g0) := by linear_combination -hn
  rw [this]; field_simp; ring

theorem kappa_minus {n g0 g1 g2 : ℝ} (hn : n ^ 2 = g0 ^ 2 + g1 ^ 2 + g2 ^ 2) (h : n + g0 ≠ 0) :
    1 + 2 * (-(1 / (n + g0))) * g0 - (-(1 / (n + g0))) ^ 2 * (g1 ^ 2 + g2 ^ 2) = 0 := by
  have : g1 ^ 2 + g2 ^ 2 = (n + g0) * (n - g0) := by linear_combination -hn
  rw [this]; field_simp; ring

/-- Two rays through the same point of the conic are the same ray. -/
theorem same_root (U : OrthonormalBasis (Fin 3) ℝ E) (σ τ : ℝ) {y y' : E} (y0 : y ≠ 0)
    (h1 : ⟪y, stereoA U σ τ⟫_ℝ = 0) (h2 : ⟪y, stereoB U σ τ⟫_ℝ = 0) (h1' : ⟪y', stereoA U σ τ⟫_ℝ = 0)
    (h2' : ⟪y', stereoB U σ τ⟫_ℝ = 0) : ∃ r : ℝ, y' = r • y := by
  obtain ⟨ab, aa, bb⟩ := stereo_inner U σ τ
  have N : (1 + σ ^ 2 + τ ^ 2) ^ 2 ≠ 0 := by positivity
  have f : IsFrame (stereoA U σ τ) (stereoB U σ τ) y := by
    refine ⟨?_, ?_, y0, ab, by rw [real_inner_comm]; exact h1, by rw [real_inner_comm]; exact h2⟩
    · intro e; rw [e, inner_zero_left] at aa; exact N aa.symm
    · intro e; rw [e, inner_zero_left] at bb; exact N bb.symm
  exact f.third (by rw [real_inner_comm]; exact h1') (by rw [real_inner_comm]; exact h2')

/-- If `Q` is `|s|² H(s,s)` on the diagonal, its sum over a base is six times the trace of `H`. -/
theorem frameSum_const (hQ : IsQuartic Q) (U : OrthonormalBasis (Fin 3) ℝ E) {h00 h11 h22 h01 h02 h12 : ℝ}
    (tw : ∀ y, Q y y y y = traceForm (quadric U h00 h11 h22 h01 h02 h12) y y y y) {a b c : E} (f : IsFrame a b c) :
    frameSum Q a b c = 6 * (h00 + h11 + h22) := by
  obtain ⟨W, e1, e2, e3⟩ := f.onb
  rw [e1, e2, e3, frameSum_smul hQ (norm_ne_zero_iff.2 f.ne_a) (norm_ne_zero_iff.2 f.ne_b) (norm_ne_zero_iff.2 f.ne_c)]
  have td : ∀ (H : E → E → ℝ) (y : E), traceForm H y y y y = 6 * ⟪y, y⟫_ℝ * H y y := fun H y => by
    simp only [traceForm]; ring
  have cm : ∀ i k, ⟪U i, W k⟫_ℝ = ⟪W k, U i⟫_ℝ := fun i k => real_inner_comm _ _
  have i00 := ip3 W (U 0) (U 0)
  have i11 := ip3 W (U 1) (U 1)
  have i22 := ip3 W (U 2) (U 2)
  have i01 := ip3 W (U 0) (U 1)
  have i02 := ip3 W (U 0) (U 2)
  have i12 := ip3 W (U 1) (U 2)
  rw [onb_self] at i00 i11 i22
  rw [onb_ne U (show (0 : Fin 3) ≠ 1 by decide)] at i01
  rw [onb_ne U (show (0 : Fin 3) ≠ 2 by decide)] at i02
  rw [onb_ne U (show (1 : Fin 3) ≠ 2 by decide)] at i12
  unfold frameSum
  rw [tw, tw, tw, td, td, td, onb_self, onb_self, onb_self]
  simp only [quadric, cm]
  linear_combination (-6 * h00) * i00 + (-6 * h11) * i11 + (-6 * h22) * i22 + (-12 * h01) * i01 + (-12 * h02) * i02
    + (-12 * h12) * i12

/-- **At most four special rays** (P31, Theorem A).  If the quartic sums to zero on every base through
each of five different rays, it sums to zero on every base of ℝ³. -/
theorem sumsToZero_of_five (hQ : IsQuartic Q) (y : Fin 5 → E) (y0 : ∀ i, y i ≠ 0)
    (hd : ∀ i j, i ≠ j → ∀ r : ℝ, y i ≠ r • y j) (sy : ∀ i, Special Q (y i)) : SumsToZero Q := by
  -- an orthonormal basis with first axis on `y 0`
  obtain ⟨w, hw⟩ := FrameCubics.exists_pole (y0 0)
  obtain ⟨-, r1, -⟩ := FrameCubics.rot_apply w
  obtain ⟨q0, -, -⟩ := FrameCubics.rot_apply (FrameCubics.rot w)
  obtain ⟨U, hU⟩ : ∃ U : OrthonormalBasis (Fin 3) ℝ E, y 0 = ‖y 0‖ • U 0 :=
    ⟨FrameCubics.rot (FrameCubics.rot w), by rw [q0, r1]; exact hw⟩
  have n0 := norm_ne_zero_iff.2 (y0 0)
  have n01 := onb_ne U (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := onb_ne U (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := onb_ne U (show (1 : Fin 3) ≠ 2 by decide)
  have n10 := onb_ne U (show (1 : Fin 3) ≠ 0 by decide)
  have n20 := onb_ne U (show (2 : Fin 3) ≠ 0 by decide)
  have n21 := onb_ne U (show (2 : Fin 3) ≠ 1 by decide)
  -- coordinates of the four other rays
  obtain ⟨g0, hg0⟩ : ∃ g : Fin 4 → ℝ, ∀ i, g i = ⟪U 0, y i.succ⟫_ℝ := ⟨_, fun _ => rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : Fin 4 → ℝ, ∀ i, g i = ⟪U 1, y i.succ⟫_ℝ := ⟨_, fun _ => rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : Fin 4 → ℝ, ∀ i, g i = ⟪U 2, y i.succ⟫_ℝ := ⟨_, fun _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Fin 4 → ℝ, ∀ i, n i = ‖y i.succ‖ := ⟨_, fun _ => rfl⟩
  have nn : ∀ i, n i ≠ 0 := fun i => by rw [hn]; exact norm_ne_zero_iff.2 (y0 _)
  have sq : ∀ i, n i ^ 2 = g0 i ^ 2 + g1 i ^ 2 + g2 i ^ 2 := fun i => by
    rw [hn, hg0, hg1, hg2, ← real_inner_self_eq_norm_sq, ip3 U]; ring
  have off : ∀ i, ¬(g1 i = 0 ∧ g2 i = 0) := by
    rintro i ⟨e1, e2⟩
    have e := exp3 U (y i.succ)
    rw [← hg0, ← hg1, ← hg2, e1, e2, zero_smul, zero_smul, add_zero, add_zero] at e
    refine hd i.succ 0 (Fin.succ_ne_zero i) (g0 i / ‖y 0‖) ?_
    rw [e]; nth_rw 2 [hU]
    rw [smul_smul, div_mul_cancel₀ _ n0]
  have dm : ∀ i, n i - g0 i ≠ 0 ∧ n i + g0 i ≠ 0 := fun i => by
    have s := sq i
    have z : g0 i ^ 2 = n i ^ 2 → False := fun e => by
      have h1 : g1 i ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (g2 i)]) (sq_nonneg _)
      have h2 : g2 i ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (g1 i)]) (sq_nonneg _)
      exact off i ⟨(pow_eq_zero_iff two_ne_zero).1 h1, (pow_eq_zero_iff two_ne_zero).1 h2⟩
    constructor <;> intro e <;> refine z ?_
    · have : n i = g0 i := by linarith
      rw [this]
    · have : n i = -g0 i := by linarith
      rw [this]; ring
  -- nine zeros of the octic
  obtain ⟨κ, hκt, hκf⟩ : ∃ κ : Fin 4 → Bool → ℝ, (∀ i, κ i true = 1 / (n i - g0 i)) ∧
      ∀ i, κ i false = -(1 / (n i + g0 i)) :=
    ⟨fun i β => if β then 1 / (n i - g0 i) else -(1 / (n i + g0 i)), fun _ => rfl, fun _ => rfl⟩
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : Option (Fin 4 × Bool) → ℝ, σ none = 0 ∧ ∀ i β, σ (some (i, β)) = κ i β * g1 i :=
    ⟨fun j => j.elim 0 fun p => κ p.1 p.2 * g1 p.1, rfl, fun _ _ => rfl⟩
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ : Option (Fin 4 × Bool) → ℝ, τ none = 0 ∧ ∀ i β, τ (some (i, β)) = κ i β * g2 i :=
    ⟨fun j => j.elim 0 fun p => κ p.1 p.2 * g2 p.1, rfl, fun _ _ => rfl⟩
  obtain ⟨line, hl0, hl⟩ : ∃ line : Option (Fin 4 × Bool) → Fin 5, line none = 0 ∧ ∀ i β, line (some (i, β)) = i.succ :=
    ⟨fun j => j.elim 0 fun p => p.1.succ, rfl, fun _ _ => rfl⟩
  have root : ∀ j, ⟪y (line j), stereoA U (σ j) (τ j)⟫_ℝ = 0 ∧ ⟪y (line j), stereoB U (σ j) (τ j)⟫_ℝ = 0 := by
    intro j
    rcases j with _ | ⟨i, β⟩
    · obtain ⟨⟨a0, -, -⟩, b0, -, -⟩ := stereo_coords U 0 0
      rw [hl0, hσ0, hτ0, hU, inner_smul_left, inner_smul_left, a0, b0]
      simp
    · rw [hl, hσ, hτ, hg1, hg2]
      refine root_of_kappa U (y i.succ) ?_
      rw [← hg0, ← hg1, ← hg2]
      cases β
      · rw [hκf]; exact kappa_minus (sq i) (dm i).2
      · rw [hκt]; exact kappa_plus (sq i) (dm i).1
  have inj : Function.Injective fun j => (⟨σ j, τ j⟩ : ℂ) := by
    intro j j' e
    have e1 : σ j = σ j' := congrArg Complex.re e
    have e2 : τ j = τ j' := congrArg Complex.im e
    have ll : line j = line j' := by
      by_contra ne
      obtain ⟨r, hr⟩ := same_root U (σ j) (τ j) (y0 (line j)) (root j).1 (root j).2 (by rw [e1, e2]; exact (root j').1)
        (by rw [e1, e2]; exact (root j').2)
      exact hd _ _ (fun h => ne h.symm) r hr
    rcases j with _ | ⟨i, β⟩ <;> rcases j' with _ | ⟨i', β'⟩
    · rfl
    · rw [hl0, hl] at ll; exact absurd ll.symm (Fin.succ_ne_zero i')
    · rw [hl0, hl] at ll; exact absurd ll (Fin.succ_ne_zero i)
    · rw [hl, hl] at ll
      obtain rfl := Fin.succ_injective _ ll
      rw [hσ, hσ] at e1
      rw [hτ, hτ] at e2
      have kk : κ i β = κ i β' := by
        by_cases z : g1 i = 0
        · exact mul_right_cancel₀ (fun z' => off i ⟨z, z'⟩) e2
        · exact mul_right_cancel₀ z e1
      have t1 : κ i true * (n i - g0 i) = 1 := by rw [hκt]; field_simp [(dm i).1]
      have t2 : κ i false * (n i + g0 i) = -1 := by rw [hκf]; field_simp [(dm i).2]
      have tf : κ i true ≠ κ i false := by
        intro h
        rw [h] at t1
        have z : κ i false * n i = 0 := by linarith
        rcases mul_eq_zero.1 z with z | z
        · rw [z] at t1; simp at t1
        · exact nn i z
      cases β <;> cases β'
      · rfl
      · exact absurd kk.symm tf
      · exact absurd kk tf
      · rfl
  have zero : ∀ j, (octic Q U).eval (⟨σ j, τ j⟩ : ℂ) = 0 := by
    intro j
    obtain ⟨ab, aa, bb⟩ := stereo_inner U (σ j) (τ j)
    obtain ⟨h1, h2⟩ := special_pair hQ (N := 1 + σ j ^ 2 + τ j ^ 2) (by positivity) (y0 (line j)) (root j).1 (root j).2
      ab aa bb (sy (line j))
    rw [octic_eval hQ U, h1, h2]
    rfl
  have hP : octic Q U = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (octic Q U) inj zero
    (lt_of_le_of_lt (octic_degree Q U) (by simp))
  -- the coefficients
  have c := octic_coeff hP
  have r0 := congrArg Complex.re (c 0)
  have r1 := congrArg Complex.re (c 1)
  have r2 := congrArg Complex.re (c 2)
  have r3 := congrArg Complex.re (c 3)
  have r4 := congrArg Complex.re (c 4)
  have r5 := congrArg Complex.re (c 5)
  have r6 := congrArg Complex.re (c 6)
  have r7 := congrArg Complex.re (c 7)
  have r8 := congrArg Complex.re (c 8)
  have i0 := congrArg Complex.im (c 0)
  have i1 := congrArg Complex.im (c 1)
  have i2 := congrArg Complex.im (c 2)
  have i3 := congrArg Complex.im (c 3)
  have i4 := congrArg Complex.im (c 4)
  have i5 := congrArg Complex.im (c 5)
  have i6 := congrArg Complex.im (c 6)
  have i7 := congrArg Complex.im (c 7)
  have i8 := congrArg Complex.im (c 8)
  simp [octicCoeff] at r0 r1 r2 r3 r4 r5 r6 r7 r8 i0 i1 i2 i3 i5 i6 i7 i8
  clear i4 c hP zero inj root
  -- the quadric
  have w : ∀ i j k l : Fin 3, i ≤ j → j ≤ k → k ≤ l →
      Q (U i) (U j) (U k) (U l) = traceForm (quadric U (Q (U 0) (U 0) (U 0) (U 0) / 6) (Q (U 1) (U 1) (U 1) (U 1) / 6)
        (Q (U 2) (U 2) (U 2) (U 2) / 6) (Q (U 0) (U 0) (U 0) (U 1) / 3) (Q (U 0) (U 0) (U 0) (U 2) / 3)
        (Q (U 1) (U 1) (U 1) (U 2) / 3)) (U i) (U j) (U k) (U l) := by
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> intro h1 h2 h3 <;>
    first
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)
      | exact absurd h3 (by decide)
      | (simp [traceForm, quadric, n01, n02, n12, n10, n20, n21]; linarith)
  have tw := eq_on_diag hQ (quadric_isQuartic U _ _ _ _ _ _) U w
  -- one base with sum zero
  have f0 : IsFrame (y 0) (U 1) (U 2) := by
    have := frame_smul n0 (FrameCubics.onb_frame U)
    rwa [← hU] at this
  have t0 := sy 0 _ _ f0
  rw [frameSum_const hQ U tw f0] at t0
  intro a b c f
  rw [frameSum_const hQ U tw f, t0]

/-! ### Listed bases -/

variable {V : Type*} [DecidableEq V] {x : V → E} {T : Set (Finset V)}

/-- **Five rays in three listed bases each give full rank** (P31, corollary of Theorem A). -/
theorem fullRank_of_five (hB : Bases x T) (u : Fin 5 → V) (hd : ∀ i j, i ≠ j → ∀ r : ℝ, x (u i) ≠ r • x (u j))
    (h : ∀ i, InThree x T (u i)) : FullRank x T := by
  intro Q hQ hv
  exact sumsToZero_of_five hQ (fun i => x (u i)) (fun i => ((h i).special hB hQ hv).2) hd
    (fun i => ((h i).special hB hQ hv).1)

/-- **Theorem A of P31**: if the rank in degree four is not full, at most four rays lie in three or more
different listed bases: among five labels that do, two are the same ray. -/
theorem at_most_four (hB : Bases x T) (hr : ¬FullRank x T) (u : Fin 5 → V) (h : ∀ i, InThree x T (u i)) :
    ∃ i j, i ≠ j ∧ ∃ r : ℝ, x (u i) = r • x (u j) := by
  by_contra hc
  push Not at hc
  exact hr (fullRank_of_five hB u hc h)

end QuarticPencil
