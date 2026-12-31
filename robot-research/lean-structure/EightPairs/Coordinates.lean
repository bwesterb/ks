import EightPairs.Eight
import SevenPairs.Main

/-! # Coordinates of the rays that are reached -/

open scoped InnerProductSpace
open TriangleRules OneCut LinearRelations SevenPairs

namespace EightPairs

variable {V : Type} {x : V → E} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {Y : Set V}

/-- The field generated over `K` by the projective coordinates (ratios of coordinates in the basis `b`) of the rays in `Y`. -/
noncomputable def fieldOf (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x : V → E) (Y : Set V) : Subfield ℝ :=
  Subfield.closure ((K : Set ℝ) ∪ {r | ∃ v ∈ Y, ∃ i j, r = b.repr (x v) i / b.repr (x v) j})

theorem isKRay_of_ratios {p : E} (h0 : p ≠ 0) (h : ∀ i j, b.repr p i / b.repr p j ∈ K) : IsKRay K b p := by
  obtain ⟨j, hj⟩ : ∃ j, b.repr p j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext hcon))
  exact ⟨h0, (b.repr p j)⁻¹, inv_ne_zero hj, fun i => by rw [inv_mul_eq_div]; exact h i j⟩

theorem IsKRay.ratios {p : E} (h : IsKRay K b p) (i j : Fin 3) : b.repr p i / b.repr p j ∈ K := by
  obtain ⟨-, r, hr, h⟩ := h
  rw [← mul_div_mul_left _ _ hr]
  exact K.div_mem (h i) (h j)

/-- **Common perpendiculars of `K`-rays are `K`-rays**: if the rays of `Y` are `K`-rays, so are all rays reached from `Y`.  (Any set of rays; no
search, no bound on the number of rays.) -/
theorem reached_kRays (hG : GramIn K b) (hx : IsKS x) (hY : Y ⊆ kRays K b x) : reached x Y ⊆ kRays K b x := by
  refine reached_least hY fun v a ha c hc hac h1 h2 => ?_
  exact kray_of_two hG (hx.ne_zero v) ha hc (hx.not_parallel a c hac) h1.2 h2.2

/-- **The field of the coordinates**: if all rays are reached from `Y`, the coordinates of all rays lie in the field of those of `Y`. -/
theorem allField_eq (hG : GramIn K b) (hx : IsKS x) (h : reached x Y = Set.univ) : allField K b x = fieldOf K b x Y := by
  have le : K ≤ fieldOf K b x Y := fun r hr => Subfield.subset_closure (Or.inl hr)
  have all := reached_kRays (K := fieldOf K b x Y) (fun i j => le (hG i j)) hx (Y := Y) fun v hv =>
    isKRay_of_ratios (hx.ne_zero v) fun i j => Subfield.subset_closure (Or.inr ⟨v, hv, i, j, rfl⟩)
  rw [h] at all
  refine le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_mono ?_)
  · rintro r (hr | ⟨v, i, j, rfl⟩)
    exacts [le hr, IsKRay.ratios (all (Set.mem_univ v)) i j]
  · rintro r (hr | ⟨v, -, i, j, rfl⟩)
    exacts [Or.inl hr, Or.inr ⟨v, i, j, rfl⟩]

/-- For an orthonormal basis the inner products of the basis are 0 and 1, so they lie in every field. -/
theorem gramIn_orthonormal (hb : Orthonormal ℝ b) : GramIn K b := fun i j => by
  rw [orthonormal_iff_ite.1 hb i j]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

end EightPairs
