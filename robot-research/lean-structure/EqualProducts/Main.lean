import EqualProducts.Core
/-!
# Main theorems (math-model 050)

* `contains_ck`: a Kochen-Specker system of at most 32 rays that satisfies condition (1) in **one** orthonormal frame contains the
  31 rays of Conway and Kochen, up to a signed permutation of the axes of that frame.
* `at_least_31`: a system that satisfies (1) in one frame has at least 31 rays.
* `exactly_31`: with 31 rays it *is* that system.
* `three_different`: at most 30 rays, any frame: two orthogonal interior rays with three different products.
-/

open scoped InnerProductSpace
open TriangleRules

namespace EqualProducts

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-- Coordinates in the frame `b`. -/
noncomputable def co (p : E) : R3 := fun i => ⟪b i, p⟫_ℝ

theorem co_dot (p q : E) : dot (co b p) (co b q) = ⟪p, q⟫_ℝ := by
  rw [dot_sum, ← b.sum_inner_mul_inner p q]
  exact Finset.sum_congr rfl fun i _ => by show ⟪b i, p⟫_ℝ * ⟪b i, q⟫_ℝ = _; rw [real_inner_comm]

theorem co_inj {p q : E} (h : ∀ i, ⟪b i, p⟫_ℝ = ⟪b i, q⟫_ℝ) : p = q := by
  apply b.repr.injective; ext i; rw [b.repr_apply_apply, b.repr_apply_apply, h]

/-- **The main theorem.** -/
theorem contains_ck [Fintype V] (hx : IsKS x) (h1 : TwoEqual b x) (h32 : Fintype.card V ≤ 32) : ContainsCK b x := by
  classical
  let y : V → R3 := fun v => co b (x v)
  have hu : Unc y Finset.univ := by
    intro c hc
    obtain ⟨u, v, w, -, -, -, p1, p2, p3, n1, n2, n3⟩ := hx.uncolourable c fun v hv w hw ne => by
      rw [← co_dot b]; exact hc v hv w hw ne
    exact ⟨u, Finset.mem_univ _, v, Finset.mem_univ _, w, Finset.mem_univ _, by rw [co_dot]; exact p1, by rw [co_dot]; exact p2,
      by rw [co_dot]; exact p3, n1, n2, n3⟩
  have ne : ∀ v, y v ≠ 0 := fun v h => hx.ne_zero v (co_inj b fun i => by simpa [y, co] using congrFun h i)
  obtain ⟨Y, -, hY, hmin⟩ := exists_min hu
  let z : {v // v ∈ Y} → R3 := fun v => y v
  have c : Conf z := {
    ne := fun v => ne v
    npar := fun v w hvw r h => hx.not_parallel v w (fun e => hvw (Subtype.ext e)) r (co_inj b fun i => by
      rw [inner_smul_right]; exact h i)
    card := (Fintype.card_subtype_le _).trans h32
    eqp := fun v w hv hw h0 => h1 v w hv hw (by rw [← co_dot b]; exact h0)
    uncol := fun s hs => by
      obtain ⟨u, hu, v, hv, w, hw, p1, p2, p3, n1, n2, n3⟩ := hY (Subtype.val '' s) (by
        rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ ne
        exact hs v hv w hw fun e => ne (congrArg _ e))
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, p1, p2, p3, fun h => n1 ⟨_, h, rfl⟩, fun h => n2 ⟨_, h, rfl⟩, fun h => n3 ⟨_, h, rfl⟩⟩
    base := fun v => by
      obtain ⟨a, ha, b, hb, h⟩ := min_base hY hmin v.2
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩
    third := fun v a b => by
      obtain ⟨u, hu, h, h1, h2⟩ := min_third ne hY hmin v.2 (a := a.1) (b := b.1)
      exact ⟨⟨u, hu⟩, h, fun e => h1 (congrArg Subtype.val e), fun e => h2 (congrArg Subtype.val e)⟩ }
  obtain ⟨σ, ε, he, H⟩ := conf_has c
  exact ⟨σ, ε, he, fun k => by
    obtain ⟨v, r⟩ := H k; exact ⟨v.1, r⟩⟩

theorem ck_different : ∀ k l : Fin 31, (∀ i j, ck31 k i * ck31 l j = ck31 k j * ck31 l i) → k = l := by decide +kernel

/-- The 31 rays found are different rays of the system. -/
theorem embedding (h : ContainsCK b x) : ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (f : Fin 31 → V), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    Function.Injective f ∧ ∀ k, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, ⟪b i, x (f k)⟫_ℝ = r * (ε i * ck31 k (σ i)) := by
  obtain ⟨σ, ε, he, H⟩ := h
  choose f r hr e using H
  refine ⟨σ, ε, f, he, fun k l hkl => ck_different k l fun i j => ?_, fun k => ⟨r k, hr k, e k⟩⟩
  have q : ∀ i, r k * ck31 k i = r l * ck31 l i := by
    intro i
    have a := e k (σ.symm i); have b := e l (σ.symm i)
    rw [hkl] at a; rw [a, Equiv.apply_symm_apply] at b
    exact mul_left_cancel₀ (act_ne he (σ.symm i)) (by linarith)
  have : (ck31 k i : ℝ) * ck31 l j = ck31 k j * ck31 l i := by
    apply mul_left_cancel₀ (mul_ne_zero (hr k) (hr l))
    linear_combination r l * ck31 l j * q i - r l * ck31 l i * q j
  exact_mod_cast this

/-- **At least 31 rays**, if (1) holds in one frame. -/
theorem at_least_31 [Fintype V] (hx : IsKS x) (h1 : TwoEqual b x) : 31 ≤ Fintype.card V := by
  by_contra q
  obtain ⟨σ, ε, f, -, hf, -⟩ := embedding b (contains_ck b hx h1 (by omega))
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at this; omega

/-- **Equality**: with 31 rays the system is the one of Conway and Kochen, up to a signed permutation of the axes and lengths. -/
theorem exactly_31 [Fintype V] (hx : IsKS x) (h1 : TwoEqual b x) (h31 : Fintype.card V = 31) :
    ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (f : Fin 31 ≃ V), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ k, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, ⟪b i, x (f k)⟫_ℝ = r * (ε i * ck31 k (σ i)) := by
  obtain ⟨σ, ε, f, he, hf, H⟩ := embedding b (contains_ck b hx h1 (by omega))
  exact ⟨σ, ε, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [h31]⟩), he, H⟩

/-- **At most 30 rays**: in every frame there are two orthogonal interior rays with three different absolute products. -/
theorem three_different [Fintype V] (hx : IsKS x) (h30 : Fintype.card V ≤ 30) :
    ∃ v w, Interior b (x v) ∧ Interior b (x w) ∧ ⟪x v, x w⟫_ℝ = 0 ∧ absProd b (x v) (x w) 0 ≠ absProd b (x v) (x w) 1 ∧
      absProd b (x v) (x w) 0 ≠ absProd b (x v) (x w) 2 ∧ absProd b (x v) (x w) 1 ≠ absProd b (x v) (x w) 2 := by
  by_contra no
  push Not at no
  have := at_least_31 b hx (fun v w hv hw h0 => by
    have := no v w hv hw h0; tauto)
  omega

end EqualProducts
