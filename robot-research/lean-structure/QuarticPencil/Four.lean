import QuarticPencil.Pencil
import FrameCubics.Main

/-!
# A special ray with four special neighbours (P34, section 3 (b))

`sumsToZero_of_four`: then the quartic sums to zero on every base.  The proof finds the quadric `H` of
trace zero with `Q = |s|² H(s,s)` (polarised: `QuarticMaximum.traceForm H`) on the diagonal.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics (IsFrame exp3 ip3 onb_self onb_ne)
open QuarticMaximum

namespace QuarticPencil

variable {Q : E → E → E → E → ℝ}

/-! ### Two quartics that agree on sorted words of a basis agree on the diagonal -/

theorem traceForm_isQuartic {H : E → E → ℝ} (hadd : ∀ u u' v, H (u + u') v = H u v + H u' v)
    (hsmul : ∀ (r : ℝ) u v, H (r • u) v = r * H u v) (hsymm : ∀ u v, H u v = H v u) : IsQuartic (traceForm H) := by
  refine ⟨fun x x' y z w => ?_, fun r x y z w => ?_, fun x y z w => ?_, fun x y z w => ?_, fun x y z w => ?_⟩
  · simp only [traceForm, inner_add_left, hadd]; ring
  · simp only [traceForm, inner_smul_left, conj_trivial, hsmul]; ring
  · simp only [traceForm]; rw [real_inner_comm x y, hsymm y x]; ring
  · simp only [traceForm]; rw [real_inner_comm y z, hsymm z y]; ring
  · simp only [traceForm]; rw [real_inner_comm z w, hsymm w z]; ring

theorem quadric_isQuartic (u : OrthonormalBasis (Fin 3) ℝ E) (h00 h11 h22 h01 h02 h12 : ℝ) :
    IsQuartic (traceForm (quadric u h00 h11 h22 h01 h02 h12)) := by
  refine traceForm_isQuartic (fun y y' z => ?_) (fun r y z => ?_) (fun y z => ?_)
  · simp only [quadric, inner_add_right]; ring
  · simp only [quadric, inner_smul_right]; ring
  · simp only [quadric]; ring

theorem eq_on_diag {T : E → E → E → E → ℝ} (hQ : IsQuartic Q) (hT : IsQuartic T) (u : OrthonormalBasis (Fin 3) ℝ E)
    (h : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → Q (u i) (u j) (u k) (u l) = T (u i) (u j) (u k) (u l)) (y : E) :
    Q y y y y = T y y y y := by
  have all : ∀ i j k l, Q (u i) (u j) (u k) (u l) = T (u i) (u j) (u k) (u l) := by
    refine sorted_enough (fun i j k l => Q (u i) (u j) (u k) (u l) = T (u i) (u j) (u k) (u l)) ?_ ?_ ?_ h
    · intro i j k l e; rw [hQ.swap12, hT.swap12]; exact e
    · intro i j k l e; rw [hQ.swap23, hT.swap23]; exact e
    · intro i j k l e; rw [hQ.swap34, hT.swap34]; exact e
  rw [exp3 u y]
  simp only [hQ.add, hQ.add2, hQ.add3, hQ.add4, hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4,
    hT.add, hT.add2, hT.add3, hT.add4, hT.smul, hT.smul2, hT.smul3, hT.smul4, all]

/-! ### The two equations of a special neighbour -/

/-- A special ray `c u₁ + s u₂` next to the special ray `u₀` gives a zero of a quadratic form and of a cubic
form in `(c, s)` (P34, section 3: `C_u = 0` and `V_u = 0`). -/
theorem neighbour (hQ : IsQuartic Q) (u : OrthonormalBasis (Fin 3) ℝ E)
    (E1 : re4 Q (u 1) (u 2) = 0) (E2 : im4 Q (u 1) (u 2) = 0)
    (E3 : Q (u 0) (u 0) (u 0) (u 0) + 3 / 4 * mid Q (u 1) (u 2) = 0) {c s : ℝ} (k : c * c + s * s = 1)
    (sp : Special Q (c • u 1 + s • u 2)) :
    (-(Q (u 1) (u 1) (u 1) (u 1)) - 6 * Q (u 0) (u 0) (u 2) (u 2)) * c ^ 2
        + (12 * Q (u 0) (u 0) (u 1) (u 2) - 4 * Q (u 1) (u 1) (u 1) (u 2)) * (c * s)
        + (-(Q (u 2) (u 2) (u 2) (u 2)) - 6 * Q (u 0) (u 0) (u 1) (u 1)) * s ^ 2 = 0 ∧
      (Q (u 0) (u 0) (u 0) (u 2) - Q (u 0) (u 2) (u 2) (u 2)) * c ^ 3
        + (-(Q (u 0) (u 0) (u 0) (u 1)) + 3 * Q (u 0) (u 1) (u 2) (u 2)) * (c ^ 2 * s)
        + (Q (u 0) (u 0) (u 0) (u 2) - 3 * Q (u 0) (u 1) (u 1) (u 2)) * (c * s ^ 2)
        + (-(Q (u 0) (u 0) (u 0) (u 1)) + Q (u 0) (u 1) (u 1) (u 1)) * s ^ 3 = 0 := by
  have n01 := onb_ne u (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := onb_ne u (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := onb_ne u (show (1 : Fin 3) ≠ 2 by decide)
  have n10 := onb_ne u (show (1 : Fin 3) ≠ 0 by decide)
  have n20 := onb_ne u (show (2 : Fin 3) ≠ 0 by decide)
  have n21 := onb_ne u (show (2 : Fin 3) ≠ 1 by decide)
  have tr : IsTriple (c • u 1 + s • u 2) (u 0) (c • u 2 + (-s) • u 1) := by
    refine ⟨?_, onb_self u 0, ?_, ?_, ?_, ?_⟩ <;>
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, onb_self, n01, n02, n12, n10,
        n20, n21, conj_trivial] <;>
      first | ring1 | linear_combination k
  obtain ⟨F1, F2, -⟩ := Special.three hQ tr sp
  have e0 : Q (u 0) (u 0) (u 2) (u 1) = Q (u 0) (u 0) (u 1) (u 2) := hQ.swap34 _ _ _ _
  have e1 : Q (u 0) (u 2) (u 1) (u 2) = Q (u 0) (u 1) (u 2) (u 2) := hQ.swap23 _ _ _ _
  have e2 : Q (u 0) (u 2) (u 2) (u 1) = Q (u 0) (u 1) (u 2) (u 2) := by rw [hQ.swap34, e1]
  have e3 : Q (u 0) (u 1) (u 2) (u 1) = Q (u 0) (u 1) (u 1) (u 2) := hQ.swap34 _ _ _ _
  have e4 : Q (u 0) (u 2) (u 1) (u 1) = Q (u 0) (u 1) (u 1) (u 2) := by rw [hQ.swap23, e3]
  simp only [re4, im4, mid] at E1 E2 E3
  simp only [re4, im4, hQ.add, hQ.add2, hQ.add3, hQ.add4, hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4,
    v31a hQ (u 1) (u 2), v31b hQ (u 1) (u 2), v31c hQ (u 1) (u 2), hQ.w31a (u 1) (u 2), hQ.w31b (u 1) (u 2),
    hQ.w31c (u 1) (u 2), hQ.w22a (u 1) (u 2), hQ.w22b (u 1) (u 2), hQ.w22c (u 1) (u 2), hQ.w22d (u 1) (u 2),
    hQ.w22e (u 1) (u 2), e0, e1, e2, e3, e4] at F1 F2
  constructor
  · linear_combination F1 - E3 - (c ^ 3 * s) * E2 + (c ^ 2 * s ^ 2 - 1 / 4) * E1
      - (Q (u 1) (u 1) (u 1) (u 1) + Q (u 2) (u 2) (u 2) (u 2) + c ^ 2 * Q (u 2) (u 2) (u 2) (u 2)
        + s ^ 2 * Q (u 1) (u 1) (u 1) (u 1) - 4 * c * s * Q (u 1) (u 1) (u 1) (u 2)) * k
  · linear_combination (1 / 4 : ℝ) * F2 + (c * Q (u 0) (u 0) (u 0) (u 2) - s * Q (u 0) (u 0) (u 0) (u 1)) * k

/-! ### The theorem -/

/-- **Four special neighbours** (P34, section 3 (b)).  If the quartic sums to zero on every base through
`v` and on every base through each of four rays at right angles to `v` (four different rays), then it
sums to zero on every base of ℝ³. -/
theorem sumsToZero_of_four (hQ : IsQuartic Q) {v : E} (hv : v ≠ 0) (sv : Special Q v) (a : Fin 4 → E)
    (a0 : ∀ i, a i ≠ 0) (va : ∀ i, ⟪v, a i⟫_ℝ = 0) (hd : ∀ i j, i ≠ j → ∀ r : ℝ, a i ≠ r • a j)
    (sa : ∀ i, Special Q (a i)) : SumsToZero Q := by
  -- an orthonormal basis with first axis on `v`
  obtain ⟨w, hw⟩ := FrameCubics.exists_pole hv
  obtain ⟨-, r1, -⟩ := FrameCubics.rot_apply w
  obtain ⟨q0, -, -⟩ := FrameCubics.rot_apply (FrameCubics.rot w)
  obtain ⟨U, hU⟩ : ∃ U : OrthonormalBasis (Fin 3) ℝ E, v = ‖v‖ • U 0 :=
    ⟨FrameCubics.rot (FrameCubics.rot w), by rw [q0, r1]; exact hw⟩
  have nv := norm_ne_zero_iff.2 hv
  have s0 : Special Q (U 0) := (special_smul hQ nv).1 (hU ▸ sv)
  obtain ⟨E1, E2, E3⟩ := Special.three hQ (onb_triple U) s0
  have n01 := onb_ne U (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := onb_ne U (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := onb_ne U (show (1 : Fin 3) ≠ 2 by decide)
  have n10 := onb_ne U (show (1 : Fin 3) ≠ 0 by decide)
  have n20 := onb_ne U (show (2 : Fin 3) ≠ 0 by decide)
  have n21 := onb_ne U (show (2 : Fin 3) ≠ 1 by decide)
  -- unit coordinates of the neighbours
  have na : ∀ i, ‖a i‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (a0 i)
  have o0 : ∀ i, ⟪U 0, a i⟫_ℝ = 0 := fun i => by
    have := va i
    rw [hU, inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left (by simpa using hv)
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℝ, ∀ i, c i = ⟪U 1, a i⟫_ℝ / ‖a i‖ := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin 4 → ℝ, ∀ i, s i = ⟪U 2, a i⟫_ℝ / ‖a i‖ := ⟨_, fun _ => rfl⟩
  have ea : ∀ i, a i = ‖a i‖ • (c i • U 1 + s i • U 2) := fun i => by
    have e := exp3 U (a i)
    rw [o0, zero_smul, zero_add] at e
    rw [hc, hs, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (na i), mul_div_cancel₀ _ (na i)]
    exact e
  have k : ∀ i, c i * c i + s i * s i = 1 := fun i => by
    have e := ip3 U (a i) (a i)
    rw [o0, real_inner_self_eq_norm_sq] at e
    rw [hc, hs, div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_one_iff_eq (mul_ne_zero (na i) (na i))]
    linear_combination -e
  have sp : ∀ i, Special Q (c i • U 1 + s i • U 2) := fun i => (special_smul hQ (na i)).1 (ea i ▸ sa i)
  have det : ∀ i j, i ≠ j → c i * s j - c j * s i ≠ 0 := by
    intro i j ij h
    have h1 : c i = (c i * c j + s i * s j) * c j := by linear_combination (-c i) * k j + s j * h
    have h2 : s i = (c i * c j + s i * s j) * s j := by linear_combination (-s i) * k j - c j * h
    refine hd i j ij (‖a i‖ * (c i * c j + s i * s j) / ‖a j‖) ?_
    have e : ‖a i‖ * (c i * c j + s i * s j) / ‖a j‖ * ‖a j‖ = ‖a i‖ * (c i * c j + s i * s j) :=
      div_mul_cancel₀ _ (na j)
    calc a i = ‖a i‖ • (c i • U 1 + s i • U 2) := ea i
      _ = ‖a i‖ • (((c i * c j + s i * s j) * c j) • U 1 + ((c i * c j + s i * s j) * s j) • U 2) := by rw [← h1, ← h2]
      _ = (‖a i‖ * (c i * c j + s i * s j) / ‖a j‖ * ‖a j‖) • (c j • U 1 + s j • U 2) := by rw [e]; module
      _ = (‖a i‖ * (c i * c j + s i * s j) / ‖a j‖) • (‖a j‖ • (c j • U 1 + s j • U 2)) := by rw [smul_smul]
      _ = (‖a i‖ * (c i * c j + s i * s j) / ‖a j‖) • a j := by rw [← ea j]
  have nb := fun i => neighbour hQ U E1 E2 E3 (k i) (sp i)
  obtain ⟨G1, G2, G3⟩ := FrameCubics.quad_zero (b := fun i : Fin 3 => c i.castSucc) (g := fun i : Fin 3 => s i.castSucc)
    (fun i => (nb i.castSucc).1) (fun i j ij => det _ _ ((Fin.castSucc_injective 3).ne ij))
  obtain ⟨G4, G5, G6, G7⟩ := cubic_zero (c := c) (s := s) (fun i => (nb i).2) det
  simp only [re4, im4, mid] at E1 E2 E3
  -- the quadric
  obtain ⟨H, hH⟩ : ∃ H : E → E → ℝ, H = quadric U (-(Q (U 1) (U 1) (U 1) (U 1) + Q (U 2) (U 2) (U 2) (U 2)) / 6)
    (Q (U 1) (U 1) (U 1) (U 1) / 6) (Q (U 2) (U 2) (U 2) (U 2) / 6) (Q (U 0) (U 0) (U 0) (U 1) / 3)
    (Q (U 0) (U 0) (U 0) (U 2) / 3) (Q (U 1) (U 1) (U 1) (U 2) / 3) := ⟨_, rfl⟩
  have hT : IsQuartic (traceForm H) := hH ▸ quadric_isQuartic U _ _ _ _ _ _
  have w : ∀ i j k l : Fin 3, i ≤ j → j ≤ k → k ≤ l →
      Q (U i) (U j) (U k) (U l) = traceForm H (U i) (U j) (U k) (U l) := by
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> intro h1 h2 h3 <;>
    first
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)
      | exact absurd h3 (by decide)
      | (rw [hH]; simp [traceForm, quadric, n01, n02, n12, n10, n20, n21]; linarith)
  have tw := eq_on_diag hQ hT U w
  intro y₁ y₂ y₃ f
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
  rw [n01] at i01
  rw [n02] at i02
  rw [n12] at i12
  unfold frameSum
  rw [tw, tw, tw, td, td, td, onb_self, onb_self, onb_self]
  rw [hH]
  simp only [quadric, cm]
  linear_combination (Q (U 1) (U 1) (U 1) (U 1) + Q (U 2) (U 2) (U 2) (U 2)) * i00
    - Q (U 1) (U 1) (U 1) (U 1) * i11 - Q (U 2) (U 2) (U 2) (U 2) * i22 - 4 * Q (U 0) (U 0) (U 0) (U 1) * i01
    - 4 * Q (U 0) (U 0) (U 0) (U 2) * i02 - 4 * Q (U 1) (U 1) (U 1) (U 2) * i12

end QuarticPencil
