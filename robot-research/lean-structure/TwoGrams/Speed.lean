import TwoGrams.Motions

/-!
# The column of the squared speeds

READ THIS.  `no_speed`, `ten_columns`: one motion that is no common rotation, with one bisector for each right angle: `x xᵀ`, `x × v`, `|v|²` are ten independent columns.
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares RamseyTest

namespace TwoGrams

variable {V B L : Type*} {G : SimpleGraph V} {t : B → Fin 3 → V} {x v : V → E} {H : Matrix (Fin 3) (Fin 3) ℝ} {b : E}

/-- Completing the square, for any velocity `w` at `p`. -/
theorem square (H : Matrix (Fin 3) (Fin 3) ℝ) (b p w : E) : ⟪w - cr b p, w - cr b p⟫_ℝ - bil H b p p = ⟪w, w⟫_ℝ - (bil H 0 p p + 2 * ⟪b, cr p w⟫_ℝ) := by
  have e : ⟪w - cr b p, w - cr b p⟫_ℝ = ⟪w, w⟫_ℝ - 2 * ⟪b, cr p w⟫_ℝ + (⟪b, b⟫_ℝ * ⟪p, p⟫_ℝ - ⟪b, p⟫_ℝ * ⟪b, p⟫_ℝ) := by
    simp only [inner_eq]; simp [cr]; ring
  rw [e]; simp only [bil, inner_zero_left]; ring

theorem sub_rot (ω b p : E) : cr ω p - cr b p = cr (ω - b) p := by ext i; fin_cases i <;> simp [cr] <;> ring

/-- `v` is a common rotation. -/
def Common (x v : V → E) : Prop := ∃ ω : E, ∀ i, v i = cr ω (x i)

/-- **No common fit of the squared speeds** on the list with bisectors. -/
theorem no_speed (h : Family G t x) (hv : Motion G x v) (nc : ¬Common x v) {X W : L → E} (hl : EnlargedMotions G x (fun _ : Fin 1 => v) X fun _ => W) (hH : H.IsSymm)
    (k : ∀ l, ⟪W l, W l⟫_ℝ = bil H 0 (X l) (X l) + 2 * ⟪b, cr (X l) (W l)⟫_ℝ) : False := by
  have k' : ∀ l, ⟪W l - cr b (X l), W l - cr b (X l)⟫_ℝ = bil H b (X l) (X l) := fun l => by
    have := square H b (X l) (W l); rw [k l, sub_self] at this; linarith
  let u : V → E := fun i => v i - cr b (x i)
  have ray : ∀ i, ⟪u i, u i⟫_ℝ = bil H b (x i) (x i) := fun i => by
    obtain ⟨l, h1, h2⟩ := hl.ray i
    have := k' l; rw [h1, h2 0] at this; exact this
  have edge : ∀ i m, G.Adj i m → ⟪u i, u m⟫_ℝ = bil H b (x i) (x m) := by
    have gen : ∀ i m l, ∀ s : ℝ, (s = 1 ∨ s = -1) → X l = (√2)⁻¹ • (x i + s • x m) → W l = (√2)⁻¹ • (v i + s • v m) → ⟪u i, u m⟫_ℝ = bil H b (x i) (x m) := fun i m l s hs e1 e2 => by
      have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have s0 : s ≠ 0 := by rintro rfl; norm_num at s2
      have t := k' l
      have e : W l - cr b (X l) = (√2)⁻¹ • (u i + s • u m) := by rw [e1, e2, cr_smul_right, cr_add_right, cr_smul_right]; module
      rw [e, e1] at t
      simp only [smul_add, smul_smul] at t
      rw [bil_comb hH, ← ray, ← ray] at t
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, smul_add, smul_smul, real_inner_comm (u i) (u m)] at t
      refine mul_left_cancel₀ s0 ?_
      linear_combination t - 2 * s * (⟪u i, u m⟫_ℝ - bil H b (x i) (x m)) * root_sq
    intro i m im
    obtain ⟨l, s, hs, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hl.bisector i m im
    · exact gen i m l s hs e1 (e2 0)
    · rw [real_inner_comm, bil_symm hH]; exact gen m i l s hs e1 (e2 0)
  have un := fun i => unit_inner (h.unit i)
  choose ω hω using fun b => angular h.frame h.base hv b
  have hu : ∀ c n, u (t c n) = cr (ω c - b) (x (t c n)) := fun c n => by simp only [u]; rw [hω, sub_rot]
  have whole : ∀ c, Whole H b (ω c - b) := fun c => by
    have d : ∀ n, bil H b (x (t c n)) (x (t c n)) = ⟪ω c - b, ω c - b⟫_ℝ - ⟪ω c - b, x (t c n)⟫_ℝ ^ 2 := fun n => by rw [← ray, hu, inner_rot, un]; ring
    have o : ∀ n m, n ≠ m → bil H b (x (t c n)) (x (t c m)) = -(⟪ω c - b, x (t c n)⟫_ℝ * ⟪ω c - b, x (t c m)⟫_ℝ) := fun n m nm => by
      rw [← edge _ _ (h.base c n m nm), hu, hu, inner_rot, h.right _ _ (h.base c n m nm)]; ring
    exact (h.frame c).whole hH (d 0) (d 1) (d 2) (o 0 1 (by decide)) (o 0 2 (by decide)) (o 1 2 (by decide))
  obtain ⟨i₀⟩ := h.connected.nonempty
  obtain ⟨c₀, -, -⟩ := h.cover i₀
  set a := ω c₀ - b with ha
  let S : B → ℝ → Prop := fun c s => (s = 1 ∨ s = -1) ∧ ω c - b = s • a
  have ex : ∀ c, ∃ s, S c s := fun c => ((whole c₀).unique (whole c)).elim (fun k => ⟨1, Or.inl rfl, by rwa [one_smul]⟩) fun k => ⟨-1, Or.inr rfl, by rwa [neg_one_smul]⟩
  suffices one : ∃ s, ∀ c, S c s by
    obtain ⟨s, hs⟩ := one
    refine nc ⟨ω c₀, fun i => ?_⟩
    obtain ⟨c, n, rfl⟩ := h.cover i
    rw [hω, show ω c = ω c₀ from sub_left_injective ((hs c).2.trans (hs c₀).2.symm)]
  by_cases a0 : a = 0
  · exact ⟨1, fun c => ⟨Or.inl rfl, by obtain ⟨s, -, k⟩ := ex c; rwa [a0, smul_zero] at k ⊢⟩⟩
  refine h.signs a0 S ex fun c n c' n' e h1 h2 s hs => ?_
  obtain ⟨s', hs'⟩ := ex c'
  by_cases ss : s' = s
  · rwa [ss] at hs'
  exfalso
  have opp : s' = -s := by rcases hs.1 with rfl | rfl <;> rcases hs'.1 with rfl | rfl <;> first | exact absurd rfl ss | norm_num
  have s2 : s * s = 1 := by rcases hs.1 with e | e <;> rw [e] <;> norm_num
  have o := h.right _ _ e
  have ux : u (t c n) = s • cr a (x (t c n)) := by rw [hu, hs.2, cr_smul_left]
  have uz : u (t c' n') = (-s) • cr a (x (t c' n')) := by rw [hu, hs'.2, opp, cr_smul_left]
  have d1 : ⟪a, cr (x (t c n)) (x (t c' n'))⟫_ℝ = 0 := by
    have r := hv.right _ _ e
    have e1 : ⟪u (t c n), x (t c' n')⟫_ℝ + ⟪x (t c n), u (t c' n')⟫_ℝ = ⟪v (t c n), x (t c' n')⟫_ℝ + ⟪x (t c n), v (t c' n')⟫_ℝ := by simp only [u, inner_eq]; simp [cr]; ring
    rw [r, ux, uz, real_inner_smul_left, real_inner_smul_right] at e1
    have e2 : ⟪cr a (x (t c n)), x (t c' n')⟫_ℝ = ⟪a, cr (x (t c n)) (x (t c' n'))⟫_ℝ := by simp only [inner_eq]; simp [cr]; ring
    have e3 : ⟪x (t c n), cr a (x (t c' n'))⟫_ℝ = -⟪a, cr (x (t c n)) (x (t c' n'))⟫_ℝ := by simp only [inner_eq]; simp [cr]; ring
    rw [e2, e3] at e1
    linear_combination (s / 2) * e1 - ⟪a, cr (x (t c n)) (x (t c' n'))⟫_ℝ * s2
  have d2 : ⟪a, x (t c n)⟫_ℝ * ⟪a, x (t c' n')⟫_ℝ = 0 := by
    have k := edge _ _ e
    rw [ux, uz, real_inner_smul_left, real_inner_smul_right, inner_rot, whole c₀, o] at k
    linear_combination (1 / 2 : ℝ) * k - (⟪a, x (t c n)⟫_ℝ * ⟪a, x (t c' n')⟫_ℝ / 2) * s2
  have ex := (frame_cr (un _) (un _) o).expand a
  rw [real_inner_comm a, real_inner_comm a, real_inner_comm a, d1, zero_smul, add_zero] at ex
  rcases mul_eq_zero.1 d2 with k | k
  · rw [k, zero_smul, zero_add] at ex; exact h2 _ ex
  · rw [k, zero_smul, add_zero] at ex; exact h1 _ ex

/-- **The ten columns** `x xᵀ`, `x × v`, `|v|²` of 078b (4). -/
noncomputable def columns10 (X W : L → E) : Matrix L (Six ⊕ Fin 3 ⊕ Unit) ℝ :=
  Matrix.of fun l => Sum.elim (fun p => X l p.1.1 * X l p.1.2) (Sum.elim (fun q => cr (X l) (W l) q) fun _ => ⟪W l, W l⟫_ℝ)

/-- What independence of the ten columns means. -/
def TenIndependent (X W : L → E) : Prop :=
  ∀ (H : Matrix (Fin 3) (Fin 3) ℝ) (b : E) (r : ℝ), H.IsSymm → (∀ l, bil H 0 (X l) (X l) + ⟪b, cr (X l) (W l)⟫_ℝ + r * ⟪W l, W l⟫_ℝ = 0) → (∀ p, bil H 0 p p = 0) ∧ b = 0 ∧ r = 0

theorem TenIndependent.kernel {X W : L → E} (h : TenIndependent X W) (u : Six ⊕ Fin 3 ⊕ Unit → ℝ) (hu : (columns10 X W).mulVec u = 0) : u = 0 := by
  obtain ⟨h1, h2, h3⟩ := h (sym fun s => u (Sum.inl s)) (WithLp.toLp 2 fun c => u (Sum.inr (Sum.inl c))) (u (Sum.inr (Sum.inr ()))) (sym_symm _) fun l => by
    have := congrFun hu l
    change ∑ o, columns10 X W l o * u o = 0 at this
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    rw [sym_form, ← this, inner_eq]
    simp [columns10, Fin.sum_univ_three]; ring
  have z := sym_zero h1
  funext o
  rcases o with s | c | ⟨⟩
  · exact congrFun z s
  · exact congrArg (fun p : E => p c) h2
  · exact h3

/-- **One motion, ten independent columns** (078c, last remark): the list with one bisector for each right angle; any motion to first order that is not a common rotation. -/
theorem ten_columns (h : Family G t x) (hv : Motion G x v) (nc : ¬Common x v) {X W : L → E} (hl : EnlargedMotions G x (fun _ : Fin 1 => v) X fun _ => W) : TenIndependent X W := by
  intro H b r hH k
  by_cases r0 : r = 0
  · obtain ⟨h1, h2⟩ := no_relation h.unit h.right h.base h.cover h.connected (fun _ => hv) (d := 1) (v := fun _ => v) (W := fun _ => W) (β := fun _ => b)
      (fun c ⟨ω, hω⟩ => by
        by_contra c0
        have n : c 0 ≠ 0 := fun e => c0 (funext fun j => by rw [Subsingleton.elim j 0, e]; rfl)
        refine nc ⟨(c 0)⁻¹ • ω, fun i => ?_⟩
        have := hω i
        rw [Fin.sum_univ_one] at this
        rw [cr_smul_left, ← this, smul_smul, inv_mul_cancel₀ n, one_smul]) hl hH fun l => by rw [Fin.sum_univ_one]; have := k l; rw [r0] at this; linarith
    exact ⟨h2, congrFun h1 0, r0⟩
  · exfalso
    refine no_speed (H := (-r⁻¹) • H) (b := (-(r⁻¹ / 2)) • b) h hv nc hl (by rw [Matrix.IsSymm, Matrix.transpose_smul, hH]) fun l => ?_
    have e : bil ((-r⁻¹) • H) 0 (X l) (X l) = -r⁻¹ * bil H 0 (X l) (X l) := by
      simp only [bil, inner_zero_left, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e, real_inner_smul_left]
    have := k l
    field_simp
    linarith

end TwoGrams
