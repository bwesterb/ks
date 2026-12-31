import ThreeColours.Statement
import ThreeSquares.Space

/-! The equations hold for real rays, so the searches apply to them. -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace ThreeColours

variable {V : Type}

/-- The path formula. -/
theorem path_formula {p a b q : E} (hp : p ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (pa : ⟪p, a⟫_ℝ = 0) (ab : ⟪a, b⟫_ℝ = 0) (bq : ⟪b, q⟫_ℝ = 0) :
    cosSq p q = (1 - cosSq p b) * (1 - cosSq a q) := by
  have F := frame_cr (norm_nz ha) (norm_nz hb) (inner_nz_zero ab)
  have P := unit_sq F (norm_nz hp)
  have Q := unit_sq F (norm_nz hq)
  simp only [cosSq_nz]
  rw [real_inner_comm (nz q) (nz a), F.inner (nz p) (nz q)]
  have qb : ⟪nz q, nz b⟫_ℝ = 0 := inner_nz_zero (by rw [real_inner_comm]; exact bq)
  rw [inner_nz_zero pa] at P ⊢
  rw [qb] at Q ⊢
  have e1 : ⟪nz p, cr (nz a) (nz b)⟫_ℝ ^ 2 = 1 - ⟪nz p, nz b⟫_ℝ ^ 2 := by linarith
  have e2 : ⟪nz q, cr (nz a) (nz b)⟫_ℝ ^ 2 = 1 - ⟪nz q, nz a⟫_ℝ ^ 2 := by linarith
  rw [← e1, ← e2]; ring

/-- Two orthogonal nonzero vectors complete to a base. -/
theorem base_cr {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (h : ⟪a, b⟫_ℝ = 0) : IsBase a b (cr a b) := by
  refine ⟨ha, hb, fun e => ?_, h, inner_cr_left a b, inner_cr_right a b⟩
  have := inner_cr_cr a b a b
  rw [e, inner_zero_left, h, zero_mul, sub_zero] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · exact ha (inner_self_eq_zero.1 h)
  · exact hb (inner_self_eq_zero.1 h)

/-- **The squared cosines satisfy the equations.** -/
theorem cosSystem {x : V → E} (hx : RealRays x) : CosSystem (orthGraph x) fun v w => cosSq (x v) (x w) where
  symm v w := cosSq_comm _ _
  nonneg v w := cosSq_nonneg _ _
  le_one v w := cosSq_le_one _ _
  edge v w h := cosSq_orth h.2
  base a b c hab hac hbc u _ _ _ := baseSum _ _ _ _ ⟨hx.1 a, hx.1 b, hx.1 c, hab.2, hac.2, hbc.2⟩ (hx.1 u)
  pair a b h _ u _ _ := by
    have := baseSum _ _ _ _ (base_cr (hx.1 a) (hx.1 b) h.2) (hx.1 u)
    have := cosSq_nonneg (x u) (cr (x a) (x b))
    linarith
  path p a b q pa ab bq _ _ _ _ _ := path_formula (hx.1 p) (hx.1 a) (hx.1 b) (hx.1 q) pa.2 ab.2 bq.2

/-- A vector orthogonal to two vectors on different lines is a multiple of their cross product. -/
theorem parallel_cr {a b v : E} (hc : cr a b ≠ 0) (ha : ⟪v, a⟫_ℝ = 0) (hb : ⟪v, b⟫_ℝ = 0) : ∃ r : ℝ, v = r • cr a b := by
  have hd : ⟪cr a b, cr a b⟫_ℝ ≠ 0 := fun h => hc (inner_self_eq_zero.1 h)
  refine ⟨⟪v, cr a b⟫_ℝ / ⟪cr a b, cr a b⟫_ℝ, ?_⟩
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hd]
  rw [inner_eq] at ha hb
  simp only [inner_eq]
  ext i; fin_cases i <;> simp [cr]
  · linear_combination ((a 2 * b 0 - a 0 * b 2) * a 2 - (a 0 * b 1 - a 1 * b 0) * a 1) * hb - ((a 2 * b 0 - a 0 * b 2) * b 2 - (a 0 * b 1 - a 1 * b 0) * b 1) * ha
  · linear_combination ((a 0 * b 1 - a 1 * b 0) * a 0 - (a 1 * b 2 - a 2 * b 1) * a 2) * hb - ((a 0 * b 1 - a 1 * b 0) * b 0 - (a 1 * b 2 - a 2 * b 1) * b 2) * ha
  · linear_combination ((a 1 * b 2 - a 2 * b 1) * a 1 - (a 2 * b 0 - a 0 * b 2) * a 0) * hb - ((a 1 * b 2 - a 2 * b 1) * b 1 - (a 2 * b 0 - a 0 * b 2) * b 0) * ha

theorem cr_ne {a b : E} (ha : a ≠ 0) (h : ∀ r : ℝ, b ≠ r • a) : cr a b ≠ 0 := by
  intro e
  have hd : ⟪a, a⟫_ℝ ≠ 0 := fun h => ha (inner_self_eq_zero.1 h)
  have e0 := congrArg (fun v : E => v 0) e
  have e1 := congrArg (fun v : E => v 1) e
  have e2 := congrArg (fun v : E => v 2) e
  simp [cr] at e0 e1 e2
  apply h (⟪b, a⟫_ℝ / ⟪a, a⟫_ℝ)
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hd]
  simp only [inner_eq]
  ext i; fin_cases i <;> simp
  · linear_combination (-a 1) * e2 + a 2 * e1
  · linear_combination (a 0) * e2 - a 2 * e0
  · linear_combination (-a 0) * e1 + a 1 * e0

/-- Real rays have no four-cycle. -/
theorem noSquare {x : V → E} (hx : RealRays x) : NoSquare (orthGraph x) := by
  intro u v w z huv uw vw uz vz
  by_contra hwz
  have hc := cr_ne (hx.1 u) (hx.2 u v huv)
  obtain ⟨r, hr⟩ := parallel_cr hc (by rw [real_inner_comm]; exact uw.2) (by rw [real_inner_comm]; exact vw.2)
  obtain ⟨s, hs⟩ := parallel_cr hc (by rw [real_inner_comm]; exact uz.2) (by rw [real_inner_comm]; exact vz.2)
  have r0 : r ≠ 0 := by rintro rfl; exact hx.1 w (by rw [hr, zero_smul])
  exact hx.2 w z hwz (s * r⁻¹) (by rw [hs, hr, smul_smul, inv_mul_cancel_right₀ r0])

/-! ### Transport along bijections -/

theorem realRays_comp {W : Type} {x : V → E} (hx : RealRays x) {f : W → V} (hf : Function.Injective f) : RealRays (x ∘ f) :=
  ⟨fun v => hx.1 _, fun v w h => hx.2 _ _ (hf.ne h)⟩

/-- The rays named by the elements of an equivalent type. -/
def orthIso {W : Type} (x : V → E) (e : W ≃ V) : orthGraph (x ∘ e) ≃g orthGraph x where
  toEquiv := e
  map_rel_iff' := by intro a b; simp [orthGraph]

theorem Covered.iso {W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (h : Covered G) (e : G ≃g H) : Covered H := by
  classical
  intro w
  obtain ⟨t, ht, hw⟩ := h (e.symm w)
  refine ⟨t.map e.toEquiv.toEmbedding, ⟨?_, by rw [Finset.card_map]; exact ht.2⟩, by simp only [Finset.mem_map]; exact ⟨_, hw, e.apply_symm_apply w⟩⟩
  intro a ha b hb hab
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  exact e.map_rel_iff'.2 (ht.1 ha hb fun h => hab (by rw [h]))

theorem colorable_iso {W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {n : ℕ} (h : G.Colorable n) : H.Colorable n :=
  h.of_hom e.symm.toHom

/-- **A search applied to a family of real rays.** -/
theorem Survivors.apply [Fintype V] {L : List (List ℕ)} {n : ℕ} (h : Survivors n L) {x : V → E} (hx : RealRays x) (hc : Covered (orthGraph x)) (hn : Fintype.card V = n)
    (h3 : ¬(orthGraph x).Colorable 3) : ∃ g ∈ L, Nonempty (maskGraph n g ≃g orthGraph x) := by
  have e : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  have i := orthIso x e
  have hx' := realRays_comp hx e.injective
  obtain ⟨g, hg, ⟨j⟩⟩ := h (orthGraph (x ∘ e)) (noSquare hx') (hc.iso i.symm) (fun h => h3 (colorable_iso i h)) ⟨_, cosSystem hx'⟩
  exact ⟨g, hg, ⟨j.symm.trans i⟩⟩

/-- **073, first statement**, from the search. -/
theorem threeColours16 (h : Search16) : ThreeColours16 := by
  intro V _ x hx hc hn
  by_contra h3
  obtain ⟨g, hg, _⟩ := (h _ hn).apply hx hc rfl h3
  simp at hg

end ThreeColours
