import TwoGrams.Speed
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# 078b, section 4: the determinant vanishes to order exactly ten

READ THIS.  `order_ten`: any list `X l` of unit vectors and any motion `Y h l` of unit vectors that is differentiable at `0` (twice is not needed), such that the ten columns of (4) are
independent: ten labels have `det (J + K)[I, I] = C h¹⁰ + o(h¹⁰)` with `C > 0`.
-/

open scoped InnerProductSpace Topology
open Filter TriangleRules ThreeSquares RamseyTest

namespace TwoGrams

variable {L : Type*}

abbrev Ten := Six ⊕ Fin 3 ⊕ Unit

/-- Ten rows with a determinant different from zero. -/
theorem exists_minor {κ : Type*} [Fintype L] [Fintype κ] [DecidableEq κ] (M : Matrix L κ ℝ) (h : ∀ u, M.mulVec u = 0 → u = 0) :
    ∃ I : κ → L, Function.Injective I ∧ (M.submatrix I id).det ≠ 0 := by
  have r := rank_of_inj M h
  rw [Matrix.rank_eq_finrank_span_row] at r
  obtain ⟨f, hf, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range M.row)
  let e : κ ≃ Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range M.row))) := Fintype.equivFinOfCardEq r.symm
  choose J hJ using hf
  have li' : LinearIndependent ℝ (M.submatrix (fun k => J (e k)) id).row := by
    have : (M.submatrix (fun k => J (e k)) id).row = f ∘ e := by funext k; exact hJ (e k)
    rw [this]; exact li.comp e e.injective
  refine ⟨fun k => J (e k), fun a b ab => li'.injective ?_, ?_⟩
  · funext c; exact congrFun (congrArg M ab) c
  · exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 li')).ne_zero

/-- Six symmetric coordinates, three skew ones, and one minus the trace of `x yᵀ`. -/
noncomputable def split (X Y : L → E) : Matrix L Ten ℝ :=
  Matrix.of fun l => Sum.elim (fun p => (X l p.1.1 * Y l p.1.2 + X l p.1.2 * Y l p.1.1) / 2) (Sum.elim (fun q => cr (X l) (Y l) q) fun _ => 1 - ⟪X l, Y l⟫_ℝ)

/-- The constant change of coordinates. -/
noncomputable def change : Matrix Ten (Option (Fin 3 × Fin 3)) ℝ :=
  Matrix.of fun k o => Sum.elim (fun p : Six => o.elim (if p.1.1 = p.1.2 then 1 else 0) fun q => if q = p.1 ∨ q = (p.1.2, p.1.1) then 1 else 0)
    (Sum.elim (fun c : Fin 3 => o.elim 0 fun q => if q = (c + 1, c + 2) then 1 / 2 else if q = (c + 2, c + 1) then -1 / 2 else 0) fun _ => o.elim 1 fun _ => 0) k

theorem rows_split (X Y : L → E) : rows10 X Y = split X Y * change := by
  ext l o
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases o with _ | ⟨i, j⟩
  · have := six_sum fun q => (X l q.1 * Y l q.2 + X l q.2 * Y l q.1) / 2 * if q.1 = q.2 then 1 else 0
    simp only [split, change, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Option.elim, rows10]
    rw [this, inner_eq]; simp
  · have := six_sum fun q => (X l q.1 * Y l q.2 + X l q.2 * Y l q.1) / 2 * if (i, j) = q ∨ (i, j) = (q.2, q.1) then 1 else 0
    simp only [split, change, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Option.elim, rows10]
    rw [this]
    fin_cases i <;> fin_cases j <;> simp [cr, Fin.sum_univ_three] <;> ring

theorem change_pos : 0 < (change * change.transpose).det := by
  refine Matrix.PosDef.det_pos (Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun {u} hu => ?_⟩)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) fun e => hu ?_
    have z := dotProduct_self_eq_zero.1 e.symm
    have t : ∀ o, ∑ s : Six, change (Sum.inl s) o * u (Sum.inl s) + (∑ c : Fin 3, change (Sum.inr (Sum.inl c)) o * u (Sum.inr (Sum.inl c)) + change (Sum.inr (Sum.inr ())) o * u (Sum.inr (Sum.inr ()))) = 0 := fun o => by
      have := congrFun z o
      change ∑ k, change k o * u k = 0 at this
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      simpa using this
    let w : Fin 3 × Fin 3 → ℝ := fun q => if h : q.1 ≤ q.2 then u (Sum.inl ⟨q, h⟩) else 0
    have six : ∀ o, ∑ s : Six, change (Sum.inl s) o * u (Sum.inl s) = _ := fun o =>
      (Finset.sum_congr rfl fun s _ => by rw [show u (Sum.inl s) = w s.1 by simp only [w]; rw [dite_eq_left s.2]]; rfl).trans
        (six_sum fun q => (o.elim (if q.1 = q.2 then 1 else 0) fun q' => if q' = q ∨ q' = (q.2, q.1) then 1 else 0) * w q)
    simp only [six] at t
    have a0 := t none
    have a := fun i j => t (some (i, j))
    simp only [change, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.sum_univ_three] at a0 a
    have a00 := a 0 0; have a11 := a 1 1; have a22 := a 2 2; have a01 := a 0 1; have a10 := a 1 0; have a02 := a 0 2; have a20 := a 2 0; have a12 := a 1 2; have a21 := a 2 1
    simp at a0 a00 a11 a22 a01 a10 a02 a20 a12 a21
    have w01 : w (0, 1) = 0 := by linarith
    have w02 : w (0, 2) = 0 := by linarith
    have w12 : w (1, 2) = 0 := by linarith
    have c0 : u (Sum.inr (Sum.inl 0)) = 0 := by linarith
    have c1 : u (Sum.inr (Sum.inl 1)) = 0 := by linarith
    have c2 : u (Sum.inr (Sum.inl 2)) = 0 := by linarith
    have n0 : u (Sum.inr (Sum.inr ())) = 0 := by linarith
    funext k
    rcases k with ⟨⟨i, j⟩, ij⟩ | c | ⟨⟩
    · have e : u (Sum.inl ⟨(i, j), ij⟩) = w (i, j) := by simp only [w]; rw [dite_eq_left ij]
      rw [e]
      fin_cases i <;> fin_cases j <;> first | exact absurd ij (by decide) | exact a00 | exact a11 | exact a22 | exact w01 | exact w02 | exact w12
    · fin_cases c; exacts [c0, c1, c2]
    · exact n0

/-- The scaled rows. -/
noncomputable def scaled (X Y : L → E) (h : ℝ) : Matrix L Ten ℝ :=
  Matrix.of fun l => Sum.elim (fun p => (X l p.1.1 * Y l p.1.2 + X l p.1.2 * Y l p.1.1) / 2) (Sum.elim (fun q => cr (X l) (Y l) q / h) fun _ => (1 - ⟪X l, Y l⟫_ℝ) / h ^ 2)

/-- The powers taken out of the columns. -/
def powers (h : ℝ) : Ten → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => h) fun _ => h ^ 2)

/-- The determinant, for `h ≠ 0`. -/
theorem det_eq (X Y : L → E) (I : Ten → L) {h : ℝ} (h0 : h ≠ 0) :
    ((ones L + product X Y).submatrix I I).det = ((scaled X Y h).submatrix I id).det ^ 2 * (change * change.transpose).det * h ^ 10 := by
  have e : split X Y = scaled X Y h * Matrix.diagonal (powers h) := by
    ext l k
    rw [Matrix.mul_diagonal]
    rcases k with s | c | ⟨⟩ <;> simp [split, scaled, powers, h0]
  have m : (ones L + product X Y).submatrix I I =
      (scaled X Y h).submatrix I id * Matrix.diagonal (powers h) * (change * change.transpose) * (Matrix.diagonal (powers h) * ((scaled X Y h).submatrix I id).transpose) := by
    have r : (rows10 X Y).submatrix I id = (scaled X Y h).submatrix I id * Matrix.diagonal (powers h) * change := by rw [rows_split, e]; rfl
    have : (ones L + product X Y).submatrix I I = (rows10 X Y).submatrix I id * ((rows10 X Y).submatrix I id).transpose := by rw [ones_add_eq]; rfl
    rw [this, r]
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have p : ∏ k, powers h k = h ^ 5 := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]; simp [powers]; ring
  rw [m, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, p]; ring

/-- **078b, section 4**: `det (J + K)[I, I] = C h¹⁰ + o(h¹⁰)`, `C > 0`, for ten suitable different labels `I`. -/
theorem order_ten [Fintype L] {X W : L → E} {Y : ℝ → L → E} (y0 : Y 0 = X) (unit : ∀ h l, ‖Y h l‖ = 1) (der : ∀ l, HasDerivAt (fun h => Y h l) (W l) 0) (ten : TenIndependent X W) :
    ∃ I : Fin 10 → L, Function.Injective I ∧ ∃ C > 0, Tendsto (fun h => ((ones L + product X (Y h)).submatrix I I).det / h ^ 10) (𝓝[≠] 0) (𝓝 C) := by
  have ux : ∀ l, ⟪X l, X l⟫_ℝ = 1 := fun l => unit_inner (by rw [← y0]; exact unit 0 l)
  let N : Matrix L Ten ℝ := Matrix.of fun l => Sum.elim (fun p => X l p.1.1 * X l p.1.2) (Sum.elim (fun q => cr (X l) (W l) q) fun _ => ⟪W l, W l⟫_ℝ / 2)
  have ker : ∀ u, N.mulVec u = 0 → u = 0 := fun u hu => by
    let u' : Ten → ℝ := Sum.elim (fun s => u (Sum.inl s)) (Sum.elim (fun c => u (Sum.inr (Sum.inl c))) fun _ => u (Sum.inr (Sum.inr ())) / 2)
    have z := ten.kernel u' (by
      funext l
      rw [← hu]
      change ∑ k, columns10 X W l k * u' k = ∑ k, N l k * u k
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [columns10, N, u']; ring)
    funext k
    rcases k with s | c | ⟨⟩
    · exact congrFun z (Sum.inl s)
    · exact congrFun z (Sum.inr (Sum.inl c))
    · have := congrFun z (Sum.inr (Sum.inr ())); change u (Sum.inr (Sum.inr ())) / 2 = 0 at this; change u (Sum.inr (Sum.inr ())) = 0; linarith
  obtain ⟨I, inj, hI⟩ := exists_minor N ker
  have cont : ∀ l, Tendsto (fun h => Y h l) (𝓝[≠] 0) (𝓝 (X l)) := fun l => by
    have := (der l).continuousAt.tendsto; rw [y0] at this; exact this.mono_left nhdsWithin_le_nhds
  have slope : ∀ l, Tendsto (fun h : ℝ => h⁻¹ • (Y h l - X l)) (𝓝[≠] 0) (𝓝 (W l)) := fun l => by
    have := hasDerivAt_iff_tendsto_slope_zero.1 (der l); simpa [y0] using this
  have co : ∀ {f : ℝ → E} {p : E}, Tendsto f (𝓝[≠] 0) (𝓝 p) → ∀ i, Tendsto (fun h => f h i) (𝓝[≠] 0) (𝓝 (p i)) := fun {f p} hf i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto p).comp hf
  have lim : Tendsto (fun h => ((scaled X (Y h) h).submatrix I id).det) (𝓝[≠] 0) (𝓝 (N.submatrix I id).det) := by
    have ent : ∀ l k, Tendsto (fun h => scaled X (Y h) h l k) (𝓝[≠] 0) (𝓝 (N l k)) := fun l k => by
      rcases k with s | c | ⟨⟩
      · have := (((co (cont l) s.1.2).const_mul (X l s.1.1)).add ((co (cont l) s.1.1).const_mul (X l s.1.2))).div_const 2
        have e : N l (Sum.inl s) = (X l s.1.1 * X l s.1.2 + X l s.1.2 * X l s.1.1) / 2 := by change X l s.1.1 * X l s.1.2 = _; ring
        rw [e]; exact this
      · have e : ∀ h : ℝ, scaled X (Y h) h l (Sum.inr (Sum.inl c)) = cr (X l) (h⁻¹ • (Y h l - X l)) c := fun h => by
          change cr (X l) (Y h l) c / h = _
          rw [cr_smul_right, show cr (X l) (Y h l - X l) = cr (X l) (Y h l) by ext i; fin_cases i <;> simp [cr] <;> ring, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
        simp only [e]
        have s := slope l
        have s0 := co s 0; have s1 := co s 1; have s2 := co s 2
        change Tendsto _ _ (𝓝 (cr (X l) (W l) c))
        fin_cases c
        · exact (s2.const_mul (X l 1)).sub (s1.const_mul (X l 2))
        · exact (s0.const_mul (X l 2)).sub (s2.const_mul (X l 0))
        · exact (s1.const_mul (X l 0)).sub (s0.const_mul (X l 1))
      · have e : ∀ h : ℝ, scaled X (Y h) h l (Sum.inr (Sum.inr ())) = ⟪h⁻¹ • (Y h l - X l), h⁻¹ • (Y h l - X l)⟫_ℝ / 2 := fun h => by
          change (1 - ⟪X l, Y h l⟫_ℝ) / h ^ 2 = _
          rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right, unit_inner (unit h l), ux, real_inner_comm (X l) (Y h l), div_eq_mul_inv, ← inv_pow]; ring
        simp only [e]
        have t := Tendsto.inner (𝕜 := ℝ) (slope l) (slope l)
        exact t.div_const 2
    have c : Continuous fun M : Matrix Ten Ten ℝ => M.det := Continuous.matrix_det continuous_id
    have t : Tendsto (fun h => (scaled X (Y h) h).submatrix I id) (𝓝[≠] 0) (𝓝 (N.submatrix I id)) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => ent (I i) k
    have r := (c.tendsto (N.submatrix I id)).comp t
    refine r.congr fun h => ?_
    unfold Function.comp
    congr!
  let e : Fin 10 ≃ Ten := (Fintype.equivFinOfCardEq (show Fintype.card Ten = 10 by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, show Fintype.card Six = 6 from rfl])).symm
  refine ⟨I ∘ e, inj.comp e.injective, (N.submatrix I id).det ^ 2 * (change * change.transpose).det, mul_pos (by positivity) change_pos, ?_⟩
  refine ((lim.pow 2).mul_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h h0
  have h0 : h ≠ 0 := h0
  have r : (ones L + product X (Y h)).submatrix (I ∘ e) (I ∘ e) = ((ones L + product X (Y h)).submatrix I I).submatrix e e := rfl
  rw [r, Matrix.det_submatrix_equiv_self, det_eq X (Y h) I h0, mul_div_cancel_right₀ _ (pow_ne_zero _ h0)]

end TwoGrams
