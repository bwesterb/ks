import EightHinges.Field

/-! # 079 for a field `k`: sections 4 and 5

`y : V → E` are unit vectors on finitely many different rays; the graph of right angles is connected, stays connected without any one ray, and every ray has a
neighbour.  Nothing is assumed about colourings or about the number of rays. -/

open Matrix Hinges
open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace EightHinges

/-- The hypotheses of 079, and one squared cosine that is transcendental over `k`. -/
structure MovingOver {V : Type} (k : Subfield ℝ) (y : V → E) : Prop where
  rays : IsRays y
  unit : ∀ v, ‖y v‖ = 1
  conn : (orthGraph y).Connected
  two : ∀ v, (without y v).Connected
  nbr : ∀ v, ∃ w, Orth y v w
  moves : ∃ u w, Transcendental k (⟪y u, y w⟫_ℝ ^ 2)

/-- The determinant of three rays. -/
noncomputable def det3 {V : Type} (y : V → E) (u v w : V) : ℝ := ⟪y w, BowTies.cross (y u) (y v)⟫_ℝ

/-- `E(δ)` of the text: the real numbers algebraic over `k`, the inner products of the hinges, and `δ`. -/
noncomputable def hingeField {V : Type} (k : Subfield ℝ) (y : V → E) (δ : ℝ) : Subfield ℝ :=
  Subfield.closure ({a | IsAlgebraic k a} ∪ {a | ∃ g h, FieldHinge k y g ∧ FieldHinge k y h ∧ a = ⟪y g, y h⟫_ℝ} ∪ {δ})

/-- `k` with the squared cosines of the hinges. -/
noncomputable def squareField {V : Type} (k : Subfield ℝ) (y : V → E) : Subfield ℝ :=
  Subfield.closure ((k : Set ℝ) ∪ {a | ∃ g h, FieldHinge k y g ∧ FieldHinge k y h ∧ a = ⟪y g, y h⟫_ℝ ^ 2})

/-- The dot product of `Fin 3 → ℝ`, for short. -/
def dt (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
/-- The cross product of `Fin 3 → ℝ`. -/
def cr (a b : Fin 3 → ℝ) : Fin 3 → ℝ := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- `det (u, v, w) det (a, b, c)` is the determinant of the inner products. -/
theorem det_mul_det (u v w a b c : Fin 3 → ℝ) : dt w (cr u v) * dt c (cr a b) =
    dt u a * (dt v b * dt w c - dt v c * dt w b) - dt u b * (dt v a * dt w c - dt v c * dt w a) + dt u c * (dt v a * dt w b - dt v b * dt w a) := by
  simp [dt, cr]; ring

/-- `h` against `z`, expanded in `u`, `v`, `u × v`. -/
theorem expand_uv (u v z h : Fin 3 → ℝ) : dt z h * (dt u u * dt v v - dt u v ^ 2) =
    (dt u z * dt v v - dt v z * dt u v) * dt u h + (dt v z * dt u u - dt u z * dt u v) * dt v h + dt z (cr u v) * dt h (cr u v) := by
  simp [dt, cr]; ring

/-- `z`, `z'` against a basis `a`, `b`, `c`. -/
theorem expand_basis (a b c z z' : Fin 3 → ℝ) : dt c (cr a b) * dt z z' =
    dt z a * dt z' (cr b c) + dt z b * dt z' (cr c a) + dt z c * dt z' (cr a b) := by
  simp [dt, cr]; ring

theorem norm_cr (u v : Fin 3 → ℝ) : dt (cr u v) (cr u v) = dt u u * dt v v - dt u v ^ 2 := by simp [dt, cr]; ring

theorem cr_rot (a b c : Fin 3 → ℝ) : dt a (cr b c) = dt c (cr a b) ∧ dt b (cr c a) = dt c (cr a b) := by constructor <;> (simp [dt, cr]; ring)

theorem inner_dt (a b : E) : ⟪a, b⟫_ℝ = dt a b := by
  simp [dt, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem cross_cr (a b : E) (i : Fin 3) : BowTies.cross a b i = cr a b i := by
  fin_cases i <;> simp [BowTies.cross, cr]

variable {V : Type} [Fintype V] {y : V → E} {k : Subfield ℝ}

theorem det3_dt (u v w : V) : det3 y u v w = dt (y w) (cr (y u) (y v)) := by
  rw [det3, inner_dt]; simp [dt, cross_cr]

/-- One derivation for all inner products and all determinants. -/
theorem MovingOver.test (M : MovingOver k y) : ∃ D : Derivation ℤ (⊤ : Subfield ℝ) (⊤ : Subfield ℝ), Moving (topCoord y) D ∧
    (∀ u w, D (topCoord y u ⬝ᵥ topCoord y w) = 0 → IsAlgebraic k ⟪y u, y w⟫_ℝ) ∧
    (∀ u v w, D (topCoord y w ⬝ᵥ (topCoord y u ⨯₃ topCoord y v)) = 0 → IsAlgebraic k (det3 y u v w)) ∧
    ∀ v, Hinge (topCoord y) D v ↔ FieldHinge k y v := by
  classical
  let T1 : Finset ℝ := Finset.univ.image fun p : V × V => ⟪y p.1, y p.2⟫_ℝ
  let T2 : Finset ℝ := Finset.univ.image fun p : V × V × V => det3 y p.1 p.2.1 p.2.2
  obtain ⟨D, hD⟩ := exists_test k (T1 ∪ T2)
  have e : ∀ u w, ((onTop D (topCoord y u ⬝ᵥ topCoord y w) : (⊤ : Subfield ℝ)) : ℝ) = D ⟪y u, y w⟫_ℝ := fun u w => by
    rw [← coe_dot (x := topCoord y) fun v i => rfl]; rfl
  have e' : ∀ u v w, ((onTop D (topCoord y w ⬝ᵥ (topCoord y u ⨯₃ topCoord y v)) : (⊤ : Subfield ℝ)) : ℝ) = D (det3 y u v w) := fun u v w => by
    have : ((topCoord y w ⬝ᵥ (topCoord y u ⨯₃ topCoord y v) : (⊤ : Subfield ℝ)) : ℝ) = det3 y u v w := by
      rw [det3_dt]; simp [dotProduct, Fin.sum_univ_three, cross_apply, topCoord, dt, cr]
    rw [← this]; rfl
  have z1 : ∀ u w, onTop D (topCoord y u ⬝ᵥ topCoord y w) = 0 ↔ IsAlgebraic k ⟪y u, y w⟫_ℝ := fun u w => by
    rw [← ZeroMemClass.coe_eq_zero, e]
    exact hD _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(u, w), Finset.mem_univ _, rfl⟩))
  have z2 : ∀ u v w, onTop D (topCoord y w ⬝ᵥ (topCoord y u ⨯₃ topCoord y v)) = 0 ↔ IsAlgebraic k (det3 y u v w) := fun u v w => by
    rw [← ZeroMemClass.coe_eq_zero, e']
    exact hD _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(u, v, w), Finset.mem_univ _, rfl⟩))
  have sq : ∀ a : ℝ, IsAlgebraic k (a ^ 2) ↔ IsAlgebraic k a := fun a => ⟨fun h => h.of_pow two_pos, fun h => h.pow 2⟩
  have coord : ∀ v i, ((topCoord y v i : (⊤ : Subfield ℝ)) : ℝ) = y v i := fun _ _ => rfl
  have hu := unitRays coord M.unit
  have adj : ∀ u w, (perp (topCoord y)).Adj u w ↔ Orth y u w := fun u w => perp_adj M.rays coord
  obtain ⟨u, w, huw⟩ := M.moves
  refine ⟨onTop D, ⟨hu, distinct M.rays coord hu, by rw [perp_eq coord]; exact M.conn, fun h => by rw [perp_eq coord]; exact M.two h,
    fun v => ?_, u, w, fun h => huw ((sq _).2 ((z1 _ _).1 h))⟩, fun u w => (z1 u w).1, fun u v w => (z2 u v w).1, fun v => ?_⟩
  · obtain ⟨w, hw⟩ := M.nbr v; exact ⟨w, (adj _ _).2 hw⟩
  · constructor
    · rintro ⟨u, w, h1, h2, h3⟩; exact ⟨u, w, (adj _ _).1 h1, (adj _ _).1 h2, fun h => h3 ((z1 _ _).2 ((sq _).1 h))⟩
    · rintro ⟨u, w, h1, h2, h3⟩; exact ⟨u, w, (adj _ _).2 h1, (adj _ _).2 h2, fun h => h3 ((sq _).2 ((z1 _ _).1 h))⟩

/-- **079, first item**: the hinges over `k` span space, also without any one of them; at least four. -/
theorem MovingOver.span (M : MovingOver k y) (h₀ : V) (n : E) (hn : ∀ h, FieldHinge k y h → h ≠ h₀ → ⟪n, y h⟫_ℝ = 0) : n = 0 := by
  obtain ⟨D, hm, -, -, hh⟩ := M.test
  have := span_theorem (topCoord y) D hm h₀ (fun i => ⟨n i, trivial⟩) fun h h1 h2 => by
    have := hn h ((hh h).1 h1) h2
    rw [inner_dt] at this
    apply Subtype.ext
    simpa [dotProduct, Fin.sum_univ_three, topCoord, dt] using this
  ext i
  exact congrArg (fun t : Fin 3 → (⊤ : Subfield ℝ) => ((t i : (⊤ : Subfield ℝ)) : ℝ)) this

theorem MovingOver.four (M : MovingOver k y) (a b c : V) : ∃ h, FieldHinge k y h ∧ h ≠ a ∧ h ≠ b ∧ h ≠ c := by
  obtain ⟨D, hm, -, -, hh⟩ := M.test
  obtain ⟨h, h1, h2⟩ := four_theorem (topCoord y) D hm a b c
  exact ⟨h, (hh h).1 h1, h2⟩

omit [Fintype V] in
theorem cross_ne_zero (M : MovingOver k y) {u v : V} (ne : u ≠ v) : BowTies.cross (y u) (y v) ≠ 0 := fun e => by
  have coord : ∀ v i, ((topCoord y v i : (⊤ : Subfield ℝ)) : ℝ) = y v i := fun _ _ => rfl
  refine distinct M.rays coord (unitRays coord M.unit) u v ne ?_
  ext i
  have := congrArg (fun t : E => t i) e
  simp only [cross_cr] at this
  fin_cases i <;> simpa [cross_apply, topCoord, cr] using this

/-- Three hinges with determinant different from zero. -/
theorem MovingOver.three (M : MovingOver k y) : ∃ a b c, FieldHinge k y a ∧ FieldHinge k y b ∧ FieldHinge k y c ∧ det3 y a b c ≠ 0 := by
  obtain ⟨o, -⟩ := M.moves
  obtain ⟨a, ha, -⟩ := M.four o o o
  obtain ⟨b, hb, ba, -⟩ := M.four a a a
  by_contra k
  push Not at k
  refine cross_ne_zero M ba.symm (M.span o _ fun c hc _ => ?_)
  rw [real_inner_comm]; exact k a b c ha hb hc

/-- **079, section 5: reconstruction.**  With three hinges `a`, `b`, `c` and `δ = det (a, b, c) ≠ 0`, all inner products lie in the field generated by the
numbers algebraic over `k`, the inner products of the hinges, and `δ`; and `δ²` lies in that field without `δ`. -/
theorem MovingOver.reconstruction (M : MovingOver k y) {a b c : V} (ha : FieldHinge k y a) (hb : FieldHinge k y b) (hc : FieldHinge k y c)
    (h0 : det3 y a b c ≠ 0) (z z' : V) : ⟪y z, y z'⟫_ℝ ∈ hingeField k y (det3 y a b c) := by
  obtain ⟨D, hm, d1, d2, hh⟩ := M.test
  set δ := det3 y a b c with hδ
  set F := hingeField k y δ with hF
  have alg : ∀ {r : ℝ}, IsAlgebraic k r → r ∈ F := fun h => Subfield.subset_closure (Or.inl (Or.inl h))
  have gram : ∀ {g h}, FieldHinge k y g → FieldHinge k y h → dt (y g) (y h) ∈ F := fun {g h} hg hh => by
    rw [← inner_dt]; exact Subfield.subset_closure (Or.inl (Or.inr ⟨g, h, hg, hh, rfl⟩))
  have dF : δ ∈ F := Subfield.subset_closure (Or.inr rfl)
  have δe : δ = dt (y c) (cr (y a) (y b)) := det3_dt a b c
  have quot : ∀ {r s : ℝ}, s ∈ F → s ≠ 0 → r * s ∈ F → r ∈ F := fun {r s} hs s0 h => by
    have := F.mul_mem h (F.inv_mem hs)
    rwa [mul_assoc, mul_inv_cancel₀ s0, mul_one] at this
  -- determinants from inner products with the basis
  have dets : ∀ u v w : Fin 3 → ℝ, (∀ s, s = u ∨ s = v ∨ s = w → dt s (y a) ∈ F ∧ dt s (y b) ∈ F ∧ dt s (y c) ∈ F) → dt w (cr u v) ∈ F := by
    intro u v w h
    obtain ⟨u1, u2, u3⟩ := h u (Or.inl rfl)
    obtain ⟨v1, v2, v3⟩ := h v (Or.inr (Or.inl rfl))
    obtain ⟨w1, w2, w3⟩ := h w (Or.inr (Or.inr rfl))
    refine quot dF h0 ?_
    rw [δe, det_mul_det]
    exact F.add_mem (F.sub_mem (F.mul_mem u1 (F.sub_mem (F.mul_mem v2 w3) (F.mul_mem v3 w2)))
      (F.mul_mem u2 (F.sub_mem (F.mul_mem v1 w3) (F.mul_mem v3 w1)))) (F.mul_mem u3 (F.sub_mem (F.mul_mem v1 w2) (F.mul_mem v2 w1)))
  -- a ray against the hinges
  have step : ∀ z h, FieldHinge k y h → dt (y z) (y h) ∈ F := by
    intro z h hz
    obtain ⟨u, v, hu, hv, ne, h1, h2, h3⟩ := reconstruction_step_theorem (topCoord y) D hm z
    have a1 := alg (d1 _ _ h1)
    have a2 := alg (d1 _ _ h2)
    have a3 := alg (d2 _ _ _ h3)
    rw [inner_dt] at a1 a2
    rw [det3_dt] at a3
    have hu := (hh u).1 hu
    have hv := (hh v).1 hv
    have uv : u ≠ v := fun e => ne (by rw [e, cross_self])
    have g := fun {s} (hs : FieldHinge k y s) => (⟨gram hs ha, gram hs hb, gram hs hc⟩ : dt (y s) (y a) ∈ F ∧ dt (y s) (y b) ∈ F ∧ dt (y s) (y c) ∈ F)
    have a4 : dt (y h) (cr (y u) (y v)) ∈ F := dets _ _ _ (by rintro s (rfl | rfl | rfl); exacts [g hu, g hv, g hz])
    have n0 : dt (y u) (y u) * dt (y v) (y v) - dt (y u) (y v) ^ 2 ≠ 0 := by
      rw [← norm_cr]
      intro e
      apply cross_ne_zero M uv
      rw [← inner_self_eq_zero (𝕜 := ℝ), inner_dt]
      simpa [dt, cross_cr] using e
    refine quot (F.sub_mem (F.mul_mem (gram hu hu) (gram hv hv)) (F.pow_mem (gram hu hv) 2)) n0 ?_
    rw [expand_uv]
    exact F.add_mem (F.add_mem (F.mul_mem (F.sub_mem (F.mul_mem a1 (gram hv hv)) (F.mul_mem a2 (gram hu hv))) (gram hu hz))
      (F.mul_mem (F.sub_mem (F.mul_mem a2 (gram hu hu)) (F.mul_mem a1 (gram hu hv))) (gram hv hz))) (F.mul_mem a3 a4)
  have g := fun s => (⟨step s a ha, step s b hb, step s c hc⟩ : dt (y s) (y a) ∈ F ∧ dt (y s) (y b) ∈ F ∧ dt (y s) (y c) ∈ F)
  rw [inner_dt]
  refine quot dF h0 ?_
  rw [δe, mul_comm, expand_basis]
  refine F.add_mem (F.add_mem (F.mul_mem (g z).1 ?_) (F.mul_mem (g z).2.1 ?_)) (F.mul_mem (g z).2.2 ?_) <;>
    exact dets _ _ _ (by rintro s (rfl | rfl | rfl) <;> exact g _)

/-- `δ` is a square root of an element of the field of the inner products of the hinges. -/
theorem det_sq (a b c : V) : det3 y a b c ^ 2 = (Matrix.of fun i j : Fin 3 => ⟪y (![a, b, c] i), y (![a, b, c] j)⟫_ℝ).det := by
  rw [det3_dt, pow_two, det_mul_det, Matrix.det_fin_three]
  simp [inner_dt]; ring

/-- **079, second item: the same transcendence.**  All squared cosines are algebraic over `k` with the squared cosines of the hinges. -/
theorem MovingOver.algebraic (M : MovingOver k y) (z z' : V) : IsAlgebraic (squareField k y) (⟪y z, y z'⟫_ℝ ^ 2) := by
  obtain ⟨a, b, c, ha, hb, hc, h0⟩ := M.three
  have h := M.reconstruction ha hb hc h0 z z'
  set S := squareField k y with hS
  let C := (algebraicClosure S ℝ).toSubfield
  have sub : ∀ r : ℝ, r ∈ S → IsAlgebraic S r := fun r hr => isAlgebraic_algebraMap (⟨r, hr⟩ : S)
  have gram : ∀ g h, FieldHinge k y g → FieldHinge k y h → IsAlgebraic S ⟪y g, y h⟫_ℝ := fun g h hg hh =>
    IsAlgebraic.of_pow two_pos (sub _ (Subfield.subset_closure (Or.inr ⟨g, h, hg, hh, rfl⟩)))
  have le : k ≤ S := fun r hr => Subfield.subset_closure (Or.inl hr)
  have mem : ∀ {r : ℝ}, r ∈ C ↔ IsAlgebraic S r := fun {r} => mem_algebraicClosure_iff
  have main : hingeField k y (det3 y a b c) ≤ C := by
    refine Subfield.closure_le.2 ?_
    rintro r ((hr | ⟨g, h, hg, hh, rfl⟩) | hr)
    · refine mem.2 ?_
      have hr : IsAlgebraic k r := hr
      letI := (Subfield.inclusion le).toAlgebra
      haveI : IsScalarTower k S ℝ := .of_algebraMap_eq fun _ => rfl
      exact hr.extendScalars (Subfield.inclusion le).injective
    · exact mem.2 (gram g h hg hh)
    · rw [Set.mem_singleton_iff.1 hr]
      refine mem.2 (IsAlgebraic.of_pow two_pos ?_)
      rw [det_sq]
      refine mem.1 ?_
      rw [Matrix.det_fin_three]
      have m : ∀ i j : Fin 3, ⟪y (![a, b, c] i), y (![a, b, c] j)⟫_ℝ ∈ C := fun i j => mem.2 (gram _ _ (by fin_cases i <;> assumption) (by fin_cases j <;> assumption))
      simp only [Matrix.of_apply]
      exact C.sub_mem (C.add_mem (C.add_mem (C.sub_mem (C.sub_mem (C.mul_mem (C.mul_mem (m _ _) (m _ _)) (m _ _)) (C.mul_mem (C.mul_mem (m _ _) (m _ _)) (m _ _)))
        (C.mul_mem (C.mul_mem (m _ _) (m _ _)) (m _ _))) (C.mul_mem (C.mul_mem (m _ _) (m _ _)) (m _ _))) (C.mul_mem (C.mul_mem (m _ _) (m _ _)) (m _ _)))
        (C.mul_mem (C.mul_mem (m _ _) (m _ _)) (m _ _))
  exact (mem.1 (main h)).pow 2

end EightHinges
