import OneCut.Sides
import Smallest.System
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # The proof by rotation (math-model 051, section 1; notebook 16)

`collapse`: vectors with the right angles of a Kochen-Specker system, two of them on one line, give a system with fewer
rays.  The text turns one side about `v`; here it is reflected in a plane through `v`. -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace OneCut

variable {V : Type} {x : V → E} {v : V} {A B : Set V}

/-- **Collapse.**  Let `y` be nonzero vectors with all the right angles of the system `x`.  If two of them are on one
line, there is a system with fewer rays. -/
theorem collapse [Fintype V] (hx : IsKS x) {y : V → E} (h0 : ∀ w, y w ≠ 0) (ho : ∀ a b, Orth x a b → Orth y a b)
    {p q : V} (hpq : p ≠ q) {r : ℝ} (h : y q = r • y p) : ∃ m < Fintype.card V, HasKS m := by
  classical
  have nz : ∀ {a b : V} {s : ℝ}, y b = s • y a → s ≠ 0 := by
    rintro a b s e rfl; exact h0 b (by rw [e, zero_smul])
  let S : Setoid V :=
    { r := fun a b => ∃ s : ℝ, y b = s • y a
      iseqv := ⟨fun a => ⟨1, (one_smul _ _).symm⟩,
        fun {a b} ⟨s, e⟩ => ⟨s⁻¹, by rw [e, smul_smul, inv_mul_cancel₀ (nz e), one_smul]⟩,
        fun {a b c} ⟨s, e⟩ ⟨t, e'⟩ => ⟨t * s, by rw [e', e, smul_smul]⟩⟩ }
  let z : Quotient S → E := fun o => y o.out
  have hz : ∀ w, ∃ s : ℝ, z ⟦w⟧ = s • y w := fun w => S.symm (Quotient.mk_out w)
  have oz : ∀ a b, Orth x a b → Orth z ⟦a⟧ ⟦b⟧ := by
    intro a b o
    obtain ⟨s, hs⟩ := hz a
    obtain ⟨t, ht⟩ := hz b
    have := ho a b o
    rw [Orth] at this ⊢
    rw [hs, ht, inner_smul_left, inner_smul_right, this, mul_zero, mul_zero]
  have rz : IsRays z := by
    refine ⟨fun o => h0 _, fun o o' hne s e => hne ?_⟩
    rw [← Quotient.out_eq o, ← Quotient.out_eq o']
    exact Quotient.sound ⟨s, e⟩
  have card_lt : Fintype.card (Quotient S) < Fintype.card V :=
    Fintype.card_lt_of_surjective_not_injective (fun w => (⟦w⟧ : Quotient S)) Quotient.mk_surjective
      fun k => hpq (k (Quotient.sound ⟨r, h⟩))
  refine ⟨Fintype.card (Quotient S), card_lt, _, inferInstance, z, rfl, isKS_iff.2 ⟨rz, ?_⟩⟩
  rintro ⟨c, hc⟩
  refine (isKS_iff.1 hx).2 ⟨{w | (⟦w⟧ : Quotient S) ∈ c}, fun _ _ => trivial, fun a ha b hb _ o => ?_, fun T hT _ => ?_⟩
  · exact hc.not_orth _ ha _ hb (rz.ne_of_orth (oz a b o)) (oz a b o)
  · exact hc.meets (fun i => ⟦T i⟧) (fun i j hij => oz _ _ (hT i j hij)) fun _ => trivial

/-- If `v` has a constant value in the colourings of `B`, and there is one, then `v` has a neighbour in `B`. -/
theorem neighbour (hv : v ∈ B) (hB : ∃ c, IsColouring x B c) (h : AllZero x B v ∨ AllOne x B v) :
    ∃ b ∈ B, Orth x v b := by
  by_contra hn
  push Not at hn
  obtain ⟨c, hc⟩ := hB
  rcases h with h | h
  · refine h (insert v c) ⟨Set.insert_subset hv hc.subset, ?_, fun T hT hS => (hc.meets T hT hS).imp
      fun i hi => Or.inr hi⟩ (Or.inl rfl)
    rintro a (rfl | ha) b (rfl | hb) hab
    exacts [absurd rfl hab, hn b (hc.subset hb), fun o => hn a (hc.subset ha) (sym0 o), hc.not_orth a ha b hb hab]
  · refine (h (c \ {v}) ⟨fun a ha => hc.subset ha.1, fun a ha b hb => hc.not_orth a ha.1 b hb.1, fun T hT hS => ?_⟩).2 rfl
    obtain ⟨i, hi⟩ := hc.meets T hT hS
    refine ⟨i, hi, fun e => ?_⟩
    have e : T i = v := e
    obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
      have : ∀ i : Fin 3, ∃ j, i ≠ j := by decide
      exact this i
    exact hn (T j) (hS j) (e ▸ hT i j hj)

/-- The plane reflection that fixes `u` and brings `b` to the line of `a`, for `a`, `b` at right angles to `u`. -/
theorem exists_reflection {u a b : E} (ha : a ≠ 0) (_hb : b ≠ 0) (ua : ⟪u, a⟫_ℝ = 0) (ub : ⟪u, b⟫_ℝ = 0) :
    ∃ L : E ≃ₗᵢ[ℝ] E, L u = u ∧ ∃ r : ℝ, L b = r • a := by
  have hn : ‖(‖a‖ • b)‖ = ‖(‖b‖ • a)‖ := by
    rw [norm_smul, norm_smul, norm_norm, norm_norm, mul_comm]
  refine ⟨(ℝ ∙ (‖a‖ • b - ‖b‖ • a))ᗮ.reflection, ?_, ‖a‖⁻¹ * ‖b‖, ?_⟩
  · refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, ua, ub]; simp
  · have h := Submodule.reflection_sub hn
    rw [map_smul] at h
    have h' := congrArg (fun w => ‖a‖⁻¹ • w) h
    simp only [smul_smul] at h'
    rwa [inv_mul_cancel₀ (norm_ne_zero_iff.2 ha), one_smul] at h'

/-- A smallest system is critical. -/
theorem rayCritical_of_smallest [Fintype V] (hx : IsSmallestKS x) : RayCritical x := ⟨hx.ks, hx.needed⟩

/-- **No single ray cuts a smallest system**: no small type bound is used, and no bound on the number of rays. -/
theorem connected_of_smallest [Fintype V] (hx : IsSmallestKS x) (v : V) : (without x v).Connected := by
  classical
  by_contra h
  obtain ⟨A, B, S⟩ := sides_of_not_connected hx.ks h
  have hc := rayCritical_of_smallest hx
  have hr := hx.ks.isRays
  obtain ⟨tA, tB⟩ : (AllZero x A v ∨ AllOne x A v) ∧ (AllZero x B v ∨ AllOne x B v) := by
    rcases S.cut_types hc with h | h
    exacts [⟨Or.inl h.1, Or.inr h.2⟩, ⟨Or.inr h.1, Or.inl h.2⟩]
  obtain ⟨p, hp, vp⟩ := neighbour S.left (S.colA hc) tA
  obtain ⟨q, hq, vq⟩ := neighbour S.right (S.symm.colA hc) tB
  obtain ⟨L, Lv, r, hL⟩ := exists_reflection (hr.ne_zero p) (hr.ne_zero q) vp vq
  let y : V → E := fun w => if w ∈ A then x w else L (x w)
  have yA : ∀ w ∈ A, y w = x w := fun w hw => ite_eq_left hw
  have yB : ∀ w ∈ B, y w = L (x w) := fun w hw => by
    by_cases h : w ∈ A
    · rw [yA w h, S.meet w h hw, Lv]
    · exact ite_eq_right h
  have pq : p ≠ q := by
    rintro rfl
    exact hr.ne_of_orth vp (S.meet p hp hq).symm
  suffices H : ∃ m < Fintype.card V, HasKS m by
    obtain ⟨m, hm, k⟩ := H
    exact hx.least m hm k
  refine collapse hx.ks (y := y) (fun w => ?_) (fun a b o => ?_) pq (r := r) (by rw [yB q hq, yA p hp, hL])
  · rcases S.cover w with h | h
    · rw [yA w h]; exact hr.ne_zero w
    · rw [yB w h]; exact fun e => hr.ne_zero w (L.map_eq_zero_iff.1 e)
  · have hAA : ∀ a ∈ A, ∀ b ∈ A, Orth x a b → Orth y a b := fun a ha b hb o => by rwa [Orth, yA a ha, yA b hb]
    have hBB : ∀ a ∈ B, ∀ b ∈ B, Orth x a b → Orth y a b := fun a ha b hb o => by
      rwa [Orth, yB a ha, yB b hb, L.inner_map_map]
    have hAB : ∀ a ∈ A, ∀ b ∈ B, Orth x a b → Orth y a b := fun a ha b hb o => by
      by_cases a0 : a = v
      · exact hBB a (a0 ▸ S.right) b hb o
      by_cases b0 : b = v
      · exact hAA a ha b (b0 ▸ S.left) o
      exact (S.cross a ha b hb a0 b0 o).elim
    rcases S.cover a with ha | ha <;> rcases S.cover b with hb | hb
    exacts [hAA a ha b hb o, hAB a ha b hb o, sym0 (hAB b hb a ha (sym0 o)), hBB a ha b hb o]

end OneCut
