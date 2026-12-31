import FourAngles.Main
import FourAngles.FieldMain
import LinearRelations.Examples

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace FourAngles.Examples

/-- A smallest system exists (whether one with an exceptional partition exists is open). -/
theorem smallest_exists : ∃ (V : Type) (_ : Fintype V) (x : V → E), IsSmallestKS x ∧ Fintype.card V ≤ 31 := by
  obtain ⟨V, i, x, h, hc, -⟩ := LinearRelations.Examples.smallest_with_frame
  exact ⟨V, i, x, h, hc⟩

theorem bases_ex : TwoBases !₂[2, 1, 1] !₂[2, 1, -1] !₂[1, 2, 1] !₂[1, 2, -1]
    ![!₂[1, 0, 0], !₂[0, 1, -1], !₂[0, 1, 1]] ![!₂[0, 1, 0], !₂[1, 0, -1], !₂[1, 0, 1]] := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> exact ne3 (by simp)
  · fin_cases i <;> exact ne3 (by simp)
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact (in3 _ _ _ _ _ _).trans (by ring)
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact (in3 _ _ _ _ _ _).trans (by ring)
  all_goals exact (in3 _ _ _ _ _ _).trans (by ring)

/-- **30 degrees cannot be improved** (not in the text): the four different rays `(2,1,1), (2,1,-1), (1,2,1), (1,2,-1)` have the contacts, and
all four are exactly 30 degrees from `(1,1,0)`: `cos² = 3/4`. -/
theorem thirty_sharp : ∃ (p q s t h : E) (f g : Fin 3 → E), TwoBases p q s t f g ∧ (p ≠ 0 ∧ q ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧ h ≠ 0) ∧
    (Different p q ∧ Different p s ∧ Different p t ∧ Different q s ∧ Different q t ∧ Different s t) ∧
    ∀ v ∈ ({p, q, s, t} : Set E), ⟪v, h⟫_ℝ ^ 2 = 3 / 4 * (⟪v, v⟫_ℝ * ⟪h, h⟫_ℝ) := by
  refine ⟨_, _, _, _, !₂[1, 1, 0], _, _, bases_ex, ⟨ne3 (by simp), ne3 (by simp), ne3 (by simp), ne3 (by simp), ne3 (by simp)⟩,
    ⟨diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_⟩, ?_⟩
  iterate 6 (intro r h1 h2 h3; linarith)
  rintro v (rfl | rfl | rfl | rfl) <;> simp only [in3] <;> norm_num

/-- **`x ⟂ y` is needed**: without it all six overlaps can exceed 0.9. -/
theorem needs_xy : ∃ (p q s t : E) (f g : Fin 3 → E), (∀ i, f i ≠ 0) ∧ (∀ i, g i ≠ 0) ∧ (∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) ∧
    (∀ i j, i ≠ j → ⟪g i, g j⟫_ℝ = 0) ∧ ⟪p, f 1⟫_ℝ = 0 ∧ ⟪q, f 2⟫_ℝ = 0 ∧ ⟪s, g 1⟫_ℝ = 0 ∧ ⟪t, g 2⟫_ℝ = 0 ∧
    (Different p q ∧ Different p s ∧ Different p t ∧ Different q s ∧ Different q t ∧ Different s t) ∧
    0.9 < |⟪nz p, nz q⟫_ℝ| ∧ 0.9 < |⟪nz p, nz s⟫_ℝ| ∧ 0.9 < |⟪nz p, nz t⟫_ℝ| ∧ 0.9 < |⟪nz q, nz s⟫_ℝ| ∧ 0.9 < |⟪nz q, nz t⟫_ℝ| ∧
    0.9 < |⟪nz s, nz t⟫_ℝ| := by
  have B : ∀ i j : Fin 3, i ≠ j → ⟪(![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] : Fin 3 → E) i,
      (![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] : Fin 3 → E) j⟫_ℝ = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact (in3 _ _ _ _ _ _).trans (by ring)
  have N : ∀ i : Fin 3, (![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] : Fin 3 → E) i ≠ 0 := fun i => by
    fin_cases i <;> exact ne3 (by simp)
  refine ⟨!₂[10, 0, 1], !₂[10, 1, 0], !₂[5, 0, 1], !₂[5, 1, 0], _, _, N, N, B, B, (in3 _ _ _ _ _ _).trans (by ring),
    (in3 _ _ _ _ _ _).trans (by ring), (in3 _ _ _ _ _ _).trans (by ring), (in3 _ _ _ _ _ _).trans (by ring),
    ⟨diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 6 (intro r h1 h2 h3; linarith)
  · exact overlap_gt (c := 100) (ne3 (by simp)) (ne3 (by simp)) (by norm_num) (by norm_num) (by rw [in3]; norm_num) (by simp only [in3]; norm_num)
  · exact overlap_gt (c := 51) (ne3 (by simp)) (ne3 (by simp)) (by norm_num) (by norm_num) (by rw [in3]; norm_num) (by simp only [in3]; norm_num)
  · exact overlap_gt (c := 50) (ne3 (by simp)) (ne3 (by simp)) (by norm_num) (by norm_num) (by rw [in3]; norm_num) (by simp only [in3]; norm_num)
  · exact overlap_gt (c := 50) (ne3 (by simp)) (ne3 (by simp)) (by norm_num) (by norm_num) (by rw [in3]; norm_num) (by simp only [in3]; norm_num)
  · exact overlap_gt (c := 51) (ne3 (by simp)) (ne3 (by simp)) (by norm_num) (by norm_num) (by rw [in3]; norm_num) (by simp only [in3]; norm_num)
  · exact overlap_gt (c := 25) (ne3 (by simp)) (ne3 (by simp)) (by norm_num) (by norm_num) (by rw [in3]; norm_num) (by simp only [in3]; norm_num)

/-- **"At least four rays outside `S`" is needed** in `forced_cap`: with `S` the whole system there is no colouring, so every ray is forced, and
the rays do not lie in one open cap of 45 degrees. -/
theorem cap_needs_room {V : Type} {x : V → E} (hx : IsKS x) : (∀ v, ForcedOneIn x Set.univ v) ∧
    ¬∃ h : E, ‖h‖ = 1 ∧ ∀ v, ForcedOneIn x Set.univ v → Real.cos (Real.pi / 4) * ‖x v‖ < |⟪x v, h⟫_ℝ| := by
  have all : ∀ v, ForcedOneIn x Set.univ v := fun v => ⟨trivial, fun c hc => by
    exfalso
    obtain ⟨a, b, d, -, -, -, h1, h2, h3, h4, h5, h6⟩ := hx.uncolourable c hc.not_orth
    obtain ⟨i, hi⟩ := hc.meets ![a, b, d] (fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h1 | exact h2 | exact h3 | exact sw h1 | exact sw h2 | exact sw h3)
      (fun i => trivial)
    fin_cases i
    exacts [h4 hi, h5 hi, h6 hi]⟩
  refine ⟨all, fun ⟨h, nh, H⟩ => ?_⟩
  obtain ⟨a, b, d, -, -, -, h1, h2, h3, -⟩ := hx.uncolourable ∅ (by simp)
  have F := unit_sq (IsBase.frame ⟨hx.ne_zero a, hx.ne_zero b, hx.ne_zero d, h1, h2, h3⟩) nh
  have k : ∀ v, 1 / 2 < ⟪h, nz (x v)⟫_ℝ ^ 2 := fun v => by
    have n := norm_pos_iff.2 (hx.ne_zero v)
    have := H v (all v)
    rw [Real.cos_pi_div_four, ← lt_div_iff₀ n] at this
    have := pow_lt_pow_left₀ this (by positivity) two_ne_zero
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), sq_abs] at this
    rw [nz, real_inner_smul_right, mul_pow, inv_pow, real_inner_comm, inv_mul_eq_div]; linarith
  linarith [k a, k b, k d]

/-- A test for `Clean`. -/
theorem clean_of_dual {p q s t : E} (pq : ⟪p, q⟫_ℝ ≠ 0) (st : ⟪s, t⟫_ℝ ≠ 0) (pq' : Different p q) (st' : Different s t) (h1 : 0 < dual s t p)
    (h2 : 0 < dual s t q) (h3 : 0 < dual p q s) (h4 : 0 < dual p q t) : Clean p q s t := by
  refine ⟨pq, st, pq', st', fun F G P => ?_⟩
  have B := P.bases
  have cx := con_of_base B.f_ne B.f_orth B.pu B.qv
  have cy := con_of_base B.g_ne B.g_orth B.sw B.tz
  have a1 := dual_nonpos (B.g_ne 0) B.xy cy
  have a2 := dual_nonpos (B.f_ne 0) (sw B.xy) cx
  have k : ∀ {u v w a : E}, 0 < dual u v w → a ≠ 0 → dual u v a ≤ 0 → Different w a := fun {u v w a} h a0 ha r e => by
    have r0 : r ≠ 0 := by rintro rfl; exact a0 (by rw [e, zero_smul])
    rw [e, dual_smul] at ha
    linarith [mul_pos (sq_pos_of_ne_zero r0) h]
  exact ⟨k h1 (B.f_ne 0) a1, k h2 (B.f_ne 0) a1, k h3 (B.g_ne 0) a2, k h4 (B.g_ne 0) a2⟩

/-- **The hypotheses of the theorems of 057zzr can be met**: four rational rays, `Clean`, with a placement. -/
theorem clean_exists : Clean !₂[2, 1, 1] !₂[2, 1, -1] !₂[1, 2, 1] !₂[1, 2, -1] ∧
    ∃ F G, Placement !₂[2, 1, 1] !₂[2, 1, -1] !₂[1, 2, 1] !₂[1, 2, -1] F G := by
  refine ⟨clean_of_dual (by rw [in3]; norm_num) (by rw [in3]; norm_num) (diff3 fun r h1 h2 h3 => by linarith)
    (diff3 fun r h1 h2 h3 => by linarith) ?_ ?_ ?_ ?_, ?_⟩
  iterate 4 (simp only [dual, in3]; norm_num)
  have B := bases_ex
  exact ⟨fun i => nz _, fun i => nz _, ⟨fun i => unit_ne (norm_nz (B.f_ne i)), fun i => unit_ne (norm_nz (B.g_ne i)),
    fun i j hij => inner_nz_zero (B.f_orth i j hij), fun i j hij => inner_nz_zero (B.g_orth i j hij), inner_nz_zero B.xy, perp_nz B.pu,
    perp_nz B.qv, perp_nz B.sw, perp_nz B.tz⟩, fun i => norm_nz (B.f_ne i), fun i => norm_nz (B.g_ne i)⟩

end FourAngles.Examples
