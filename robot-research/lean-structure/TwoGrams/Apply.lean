import TwoGrams.Completion

/-!
# 078b, section 4: the two concrete lists

READ THIS.  `order_completed`: rays and added directions of 078; `order_bisectors`: rays and one bisector for each right angle, no bound and no outside result.
In both the placements `y h`, `h` real, are only differentiable at `0`.
-/

open scoped InnerProductSpace Topology
open Filter TriangleRules ThreeSquares RamseyTest

namespace TwoGrams

variable {V : Type} {x v : V → E}

/-- The list of 078: rays and common perpendiculars at the rays in only one base. -/
noncomputable def completedList (x : V → E) (f : V → V) (y : V → E) : V ⊕ {i // Private x i} → E := Sum.elim y fun i => cr (y i) (y (f i))

theorem completed_list (x y : V → E) (f : V → V) : Completed x y f (completedList x f x) (completedList x f y) :=
  ⟨fun i => ⟨Sum.inl i, rfl, rfl⟩, fun i hi => ⟨Sum.inr ⟨i, hi⟩, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- The list with bisectors, one label for each ordered pair of rays at a prescribed right angle; `s` chooses the signs. -/
noncomputable def bisectorList (G : SimpleGraph V) (s : V → V → ℝ) (y : V → E) : V ⊕ {p : V × V // G.Adj p.1 p.2} → E := Sum.elim y fun p => (√2)⁻¹ • (y p.1.1 + s p.1.1 p.1.2 • y p.1.2)

theorem enlarged_list (G : SimpleGraph V) {s : V → V → ℝ} (hs : ∀ i j, s i j = 1 ∨ s i j = -1) (x y : V → E) : Enlarged G.Adj x y (bisectorList G s x) (bisectorList G s y) :=
  ⟨fun i => ⟨Sum.inl i, rfl, rfl⟩, fun i j ij => ⟨Sum.inr ⟨(i, j), ij⟩, s i j, hs i j, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem component {F : ℝ → E} {F' : E} (h : HasDerivAt F F' 0) (i : Fin 3) : HasDerivAt (fun t => F t i) (F' i) 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h

theorem of_components {F : ℝ → E} {F' : E} (h : ∀ i : Fin 3, HasDerivAt (fun t => F t i) (F' i) 0) : HasDerivAt F F' 0 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.2 h)

theorem deriv_cr {F K : ℝ → E} {F' K' : E} (hF : HasDerivAt F F' 0) (hK : HasDerivAt K K' 0) : HasDerivAt (fun t => cr (F t) (K t)) (cr F' (K 0) + cr (F 0) K') 0 := by
  have a := component hF; have b := component hK
  refine of_components fun i => ?_
  fin_cases i
  · refine (((a 1).mul (b 2)).sub ((a 2).mul (b 1))).congr_deriv ?_; simp [cr]; ring
  · refine (((a 2).mul (b 0)).sub ((a 0).mul (b 2))).congr_deriv ?_; simp [cr]; ring
  · refine (((a 0).mul (b 1)).sub ((a 1).mul (b 0))).congr_deriv ?_; simp [cr]; ring

/-- The velocities of a motion keep the lengths and the right angles to first order. -/
theorem motion_of {G : SimpleGraph V} {y : ℝ → V → E} (y0 : y 0 = x) (hy : ∀ h, Placement G (y h)) (der : ∀ i, HasDerivAt (fun h => y h i) (v i) 0) : Motion G x v := by
  have d := fun i j => (der i).inner ℝ (der j)
  have z : ∀ i j (c : ℝ), (∀ h, ⟪y h i, y h j⟫_ℝ = c) → ⟪x i, v j⟫_ℝ + ⟪v i, x j⟫_ℝ = 0 := fun i j c hc => by
    have k := d i j
    simp only [hc, y0] at k
    exact k.unique (hasDerivAt_const 0 c)
  refine ⟨fun i => ?_, fun i j ij => by rw [add_comm]; exact z i j 0 fun h => (hy h).right i j ij⟩
  have := z i i 1 fun h => unit_inner ((hy h).unit i)
  rw [real_inner_comm (x i) (v i)] at this; linarith

/-- **078b, section 4**, list of 078: a ray-critical system and a motion with the prescribed right angles, differentiable at `0`, whose signed Gram derivative there has rank more than four (six
in the text): for ten suitable labels `det (J + K)[I, I] = C h¹⁰ + o(h¹⁰)`, `C > 0`. -/
theorem order_completed [Fintype V] [Fintype {i // Private x i}] (hc : OneCut.RayCritical x) {f : V → V} (hf : Choice x f) {y : ℝ → V → E} (y0 : y 0 = x) (hy : ∀ h, Placement (orthGraph x) (y h))
    (der : ∀ i, HasDerivAt (fun h => y h i) (v i) 0) (rk : 4 < (gramDerivative x v).rank) :
    ∃ I : Fin 10 → V ⊕ {i // Private x i}, Function.Injective I ∧ ∃ C > 0,
      Tendsto (fun h => ((ones _ + product (completedList x f x) (completedList x f (y h))).submatrix I I).det / h ^ 10) (𝓝[≠] 0) (𝓝 C) := by
  have unit : ∀ i, ‖x i‖ = 1 := fun i => by rw [← y0]; exact (hy 0).unit i
  let W : V ⊕ {i // Private x i} → E := Sum.elim v fun i => cr (v i) (x (f i)) + cr (x i) (v (f i))
  refine order_ten (W := W) (Y := fun h => completedList x f (y h)) (by simp only [y0]) (fun h l => ?_) (fun l => ?_)
    (ten_completed hc unit hf (motion_of y0 hy der) rk ⟨fun i => ⟨Sum.inl i, rfl, rfl⟩, fun i hi => ⟨Sum.inr ⟨i, hi⟩, Or.inl ⟨rfl, rfl⟩⟩⟩)
  · rcases l with i | ⟨i, hi⟩
    · exact (hy h).unit i
    · exact RamseyTest.norm_one_of (frame_cr (unit_inner ((hy h).unit i)) (unit_inner ((hy h).unit _)) ((hy h).right _ _ (hf i hi).1)).unit.2.2
  · rcases l with i | ⟨i, hi⟩
    · exact der i
    · have := deriv_cr (der i) (der (f i)); rw [y0] at this; exact this

/-- **The same with bisectors**, any family of 078c: a motion that is no common rotation to first order. -/
theorem order_bisectors {B : Type*} [Fintype V] {G : SimpleGraph V} [Fintype {p : V × V // G.Adj p.1 p.2}] {t : B → Fin 3 → V} (h : Family G t x) {s : V → V → ℝ} (hs : ∀ i j, s i j = 1 ∨ s i j = -1)
    {y : ℝ → V → E} (y0 : y 0 = x) (hy : ∀ h, Placement G (y h)) (der : ∀ i, HasDerivAt (fun h => y h i) (v i) 0) (nc : ¬Common x v) :
    ∃ I : Fin 10 → V ⊕ {p : V × V // G.Adj p.1 p.2}, Function.Injective I ∧ ∃ C > 0,
      Tendsto (fun h => ((ones _ + product (bisectorList G s x) (bisectorList G s (y h))).submatrix I I).det / h ^ 10) (𝓝[≠] 0) (𝓝 C) := by
  let W : V ⊕ {p : V × V // G.Adj p.1 p.2} → E := Sum.elim v fun p => (√2)⁻¹ • (v p.1.1 + s p.1.1 p.1.2 • v p.1.2)
  refine order_ten (W := W) (Y := fun h => bisectorList G s (y h)) (by simp only [y0]) (fun r l => ?_) (fun l => ?_)
    (ten_columns h (motion_of y0 hy der) nc ⟨fun i => ⟨Sum.inl i, rfl, fun _ => rfl⟩, fun i j ij => ⟨Sum.inr ⟨(i, j), ij⟩, s i j, hs i j, Or.inl ⟨rfl, fun _ => rfl⟩⟩⟩)
  · rcases l with i | ⟨⟨i, j⟩, ij⟩
    · exact (hy r).unit i
    · refine RamseyTest.norm_one_of ?_
      have s2 : s i j * s i j = 1 := by rcases hs i j with e | e <;> rw [e] <;> norm_num
      change ⟪(√2)⁻¹ • (y r i + s i j • y r j), (√2)⁻¹ • (y r i + s i j • y r j)⟫_ℝ = 1
      simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, unit_inner ((hy r).unit _), (hy r).right i j ij, (hy r).right j i ij.symm]
      linear_combination (1 + s i j * s i j) * root_sq + (1 / 2) * s2
  · rcases l with i | ⟨⟨i, j⟩, ij⟩
    · exact der i
    · exact ((der i).add ((der j).const_smul (s i j))).const_smul (√2)⁻¹

end TwoGrams
