import FiveOnAPlane.Types

/-! # The 21 rays over `ℚ(√13)`: right angles, colourings, field (math-model 053b, sections 2 and 3) -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive ThreeOnAPlane CosineField

namespace FiveOnAPlane

/-! ### The frame -/

/-- The frame of the example. -/
noncomputable def frame13 : Fin 3 → E :=
  ![vec (Real.sqrt 3) 0 0, vec 0 (Real.sqrt (6 * theta)) 0, vec 0 0 (Real.sqrt (4 * theta - 6))]

theorem frame13_ok : GFrame frame13 1 := by
  have ht := theta_gt
  have h1 : (0 : ℝ) ≤ 3 := by norm_num
  have h2 : 0 ≤ 6 * theta := by linarith
  have h3 : 0 ≤ 4 * theta - 6 := by linarith
  refine ⟨one_pos, ⟨by norm_num, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [frame13, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_vec, Real.mul_self_sqrt h1,
      Real.mul_self_sqrt h2, Real.mul_self_sqrt h3] <;> ring

theorem gr_ex13 (i : ℕ) : gr frame13 i = ex13 i := by
  change _ = vec _ _ _
  simp only [gr, W, frame13, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_vec]
  ext k; fin_cases k <;> simp [vec]

theorem isTable13 : IsTable rowsG 25 ex13 := fun i hi j hj => by
  rw [← gr_ex13, ← gr_ex13]; exact gr_zero frame13_ok hi hj

theorem ex13_ne {i : ℕ} (hi : i < 25) : ex13 i ≠ 0 := by rw [← gr_ex13]; exact gr_ne frame13_ok hi

/-- Two orthogonal frames with proportional lengths differ by an orthogonal map and a factor. -/
theorem frame_map {e e' : Fin 3 → E} {m m' : ℝ} (h : GFrame e m) (h' : GFrame e' m') :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, e i = r • L (e' i) := by
  classical
  have unit : ∀ {e : Fin 3 → E} {m : ℝ}, GFrame e m → ∃ (b : OrthonormalBasis (Fin 3) ℝ E), ∀ i,
      e i = (Real.sqrt m * ![Real.sqrt 3, Real.sqrt (6 * theta), Real.sqrt (4 * theta - 6)] i) • b i := by
    intro e m h
    have ht := theta_gt
    have hn : ∀ i, ‖e i‖ = Real.sqrt m * ![Real.sqrt 3, Real.sqrt (6 * theta), Real.sqrt (4 * theta - 6)] i := by
      intro i
      rw [@norm_eq_sqrt_real_inner]
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; rw [h.2.n0, Real.sqrt_mul h.1.le]
      · change √⟪e 1, e 1⟫_ℝ = √m * √(6 * theta); rw [h.2.n1, Real.sqrt_mul h.1.le]
      · change √⟪e 2, e 2⟫_ℝ = √m * √(4 * theta - 6); rw [h.2.n2, Real.sqrt_mul h.1.le]
    have h0 : ∀ i, ‖e i‖ ≠ 0 := by
      intro i
      rw [norm_ne_zero_iff]
      intro e0
      have p0 := h.2.pos0
      have p1 := h.2.pos1
      have p2 := h.2.pos2
      fin_cases i
      · have := h.2.n0; rw [show e 0 = 0 from e0, inner_zero_left] at this; linarith
      · have := h.2.n1; rw [show e 1 = 0 from e0, inner_zero_left] at this; linarith
      · have := h.2.n2; rw [show e 2 = 0 from e0, inner_zero_left] at this; linarith
    have ho : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := by
      intro i j hij
      have o1 := h.2.o01
      have o2 := h.2.o02
      have o3 := h.2.o12
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact o1
        | exact o2
        | exact o3
        | exact symm0 o1
        | exact symm0 o2
        | exact symm0 o3
    have on : Orthonormal ℝ fun i => ‖e i‖⁻¹ • e i := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 i)]
      · change ⟪‖e i‖⁻¹ • e i, ‖e j‖⁻¹ • e j⟫_ℝ = 0
        rw [real_inner_smul_left, real_inner_smul_right, ho i j hij]; simp
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (ι := Fin 3) (𝕜 := ℝ) (E := E)
      (by simp) (v := fun i => ‖e i‖⁻¹ • e i) (s := Set.univ) (on.comp _ Subtype.val_injective)
    refine ⟨b, fun i => ?_⟩
    rw [hb i trivial, ← hn i, smul_smul, mul_inv_cancel₀ (h0 i), one_smul]
  obtain ⟨b, hb⟩ := unit h
  obtain ⟨b', hb'⟩ := unit h'
  have s : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 h.1).ne'
  have s' : Real.sqrt m' ≠ 0 := (Real.sqrt_pos.2 h'.1).ne'
  refine ⟨b'.equiv b (Equiv.refl _), Real.sqrt m / Real.sqrt m', div_ne_zero s s', fun i => ?_⟩
  rw [hb i, hb' i, map_smul, OrthonormalBasis.equiv_apply_basis, smul_smul]
  change _ = (_ : ℝ) • b i
  congr 1
  field_simp

/-- **Rigidity at sixteen active rays** (section 2).  A placement of the graph with sixteen active rays is the example, with
its normal, up to an orthogonal map and lengths. -/
theorem rigid13 {z : ℕ → E} {p : E} (h : Placement16 z p) (hact : ∀ i ∈ Finset.range 16, ⟪z i, p⟫_ℝ ≠ 0) :
    ∃ L : E ≃ₗᵢ[ℝ] E, Dir p (L (ex13 21)) ∧ ∀ i < 16, Dir (z i) (L (ex13 i)) := by
  obtain ⟨e, m, hG, hp, d⟩ := h.rigid hact
  obtain ⟨L, r, hr, hL⟩ := frame_map hG frame13_ok
  have key : ∀ i, Dir (gr e i) (L (ex13 i)) := fun i => ⟨r, hr, by
    rw [← gr_ex13, gr, gr, W, W, hL 0, hL 1, hL 2]
    simp only [map_add, map_smul, smul_add, smul_smul]
    ring_nf⟩
  exact ⟨L, by rw [hp]; exact key 21, fun i hi => (d i (Finset.mem_range.2 hi)).trans (key i)⟩

/-! ### Right angles, type -/

theorem isTable21 : IsTable rowsG 21 ex13 := fun i hi j hj => isTable13 i (by omega) j (by omega)

/-- **21 different rays.** -/
theorem raysFive_rays : IsRays raysFive := isTable21.rays (by decide +kernel) (by decide +kernel)

/-- The seven bases without a marked ray and the five with one. -/
def basesFive : List (ℕ × ℕ × ℕ) :=
  [(0, 2, 4), (0, 6, 10), (3, 8, 11), (10, 11, 12), (5, 12, 13), (9, 13, 14), (7, 14, 15), (0, 1, 16), (2, 3, 17),
    (4, 5, 18), (6, 7, 19), (8, 9, 20)]

/-- **The right angles** ("precisely the indicated edges"): those in the twelve bases and 1-15, and with the normal 21
exactly the five marked rays. -/
theorem raysFive_pairs : (∀ i j : Fin 21, i < j → (Orth raysFive i j ↔
      (∃ t ∈ basesFive, (i : ℕ) ∈ [t.1, t.2.1, t.2.2] ∧ (j : ℕ) ∈ [t.1, t.2.1, t.2.2]) ∨ (i = 1 ∧ j = 15))) ∧
    (∀ i j k : Fin 21, i < j → j < k → (Orth raysFive i j ∧ Orth raysFive i k ∧ Orth raysFive j k ↔
      ((i : ℕ), (j : ℕ), (k : ℕ)) ∈ basesFive)) ∧ plane raysFive (ex13 21) = {16, 17, 18, 19, 20} := by
  have o : ∀ i j : Fin 21, Orth raysFive i j ↔ bit rowsG i j = true := fun i j =>
    isTable21 i (by omega) j (by omega)
  refine ⟨fun i j => ?_, fun i j k => ?_, ?_⟩
  · rw [o]; revert i j; decide +kernel
  · rw [o, o, o]; revert i j k; decide +kernel
  · ext w
    rw [show (w ∈ plane raysFive (ex13 21)) ↔ bit rowsG 21 w = true from isTable13 21 (by norm_num) w (by omega)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert w; decide +kernel

theorem list13 : ListOk rowsG 21 := by constructor <;> decide +kernel

/-- The marked labels 16 to 20 as a number. -/
def mark5 : ℕ := 2031616

theorem mark5_eq : ofBits 21 mark5 = {16, 17, 18, 19, 20} := by
  ext w; change mark5.testBit w = true ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert w; decide

/-- **"At least one of the five is 1" is irredundant.** -/
theorem raysFive_irredundant : Irredundant raysFive {16, 17, 18, 19, 20} := by
  rw [← mark5_eq]
  exact irredundant_of raysFive_rays isTable21 list13 (by decide +kernel) (by decide +kernel)

/-- **Every two-ray restriction is full.** -/
theorem raysFive_pairsFull : PairsFull raysFive {16, 17, 18, 19, 20} := by
  rw [← mark5_eq]
  exact pairs_of raysFive_rays isTable21 list13 (by decide +kernel)

/-- **21 of the 32 strings occur**, and there are 32 colourings. -/
theorem raysFive_count : (strings raysFive {16, 17, 18, 19, 20}).ncard = 21 ∧
    {c | IsColouring raysFive Set.univ c}.ncard = 32 := by
  constructor
  · rw [← mark5_eq]
    have := strings_ncard raysFive_rays isTable21 list13 mark5 (fun _ => True) (fun _ => true) (by simp)
    simp only [and_true, Set.ofPred_mem_eq] at this
    refine Eq.trans ?_ (this.trans (by decide +kernel))
    congr 1
  · exact (colourings_ncard raysFive_rays isTable21 list13).trans (by decide +kernel)

/-- **The missing strings are the eleven of the text**, in the order 16, 17, 18, 19, 20. -/
theorem raysFive_missing (a b d e f : Bool) : (∃ c, IsColouring raysFive Set.univ c ∧ (16 ∈ c ↔ a = true) ∧
      (17 ∈ c ↔ b = true) ∧ (18 ∈ c ↔ d = true) ∧ (19 ∈ c ↔ e = true) ∧ (20 ∈ c ↔ f = true)) ↔
    [a.toNat, b.toNat, d.toNat, e.toNat, f.toNat] ∉ missing := by
  have mm : ∀ {O : ℕ} {i : Fin 21} {a : Bool}, (i ∈ ({i : Fin 21 | O.testBit i = true} : Set (Fin 21)) ↔ a = true) ↔
      O.testBit i = a := by
    intro O i a; rw [Set.mem_ofPred_eq]; exact Bool.eq_iff_iff.symm
  have hq : (∃ c, IsColouring raysFive Set.univ c ∧ (16 ∈ c ↔ a = true) ∧ (17 ∈ c ↔ b = true) ∧ (18 ∈ c ↔ d = true) ∧
      (19 ∈ c ↔ e = true) ∧ (20 ∈ c ↔ f = true)) ↔ ∃ O ∈ enum rowsG 21, O.testBit 16 = a ∧ O.testBit 17 = b ∧
        O.testBit 18 = d ∧ O.testBit 19 = e ∧ O.testBit 20 = f := by
    have h := colouring_enum raysFive_rays isTable21 list13.ok
    constructor
    · rintro ⟨c, hc, h1⟩
      obtain ⟨O, hO, rfl⟩ := (h c).1 hc
      rw [mm, mm, mm, mm, mm] at h1
      exact ⟨O, hO, h1⟩
    · rintro ⟨O, hO, h1⟩
      refine ⟨_, (h _).2 ⟨O, hO, rfl⟩, ?_⟩
      rw [mm, mm, mm, mm, mm]; exact h1
  rw [hq]
  clear hq mm
  revert a b d e f; decide +kernel

end FiveOnAPlane
