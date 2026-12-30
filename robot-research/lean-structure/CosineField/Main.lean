import CosineField.Frames
import CosineField.Degree

/-!
# Two square roots suffice over the field of squared cosines (math-model 049b, sections 1 and 2)

`x : V → E` is a Kochen-Specker system, finite or infinite, `b` any base of it (three rays of the
system, pairwise orthogonal), `u` any ray with three nonzero coordinates in that base.
-/

open scoped InnerProductSpace
open TriangleRules

namespace CosineField

variable {V : Type}

/-! ### Consequences of the rescaling, for any set of rays -/

section Scaled
variable {x : V → E} {F : Subfield ℝ}

/-- (3) for any set of rays that can be rescaled. -/
theorem Scaled.quotient (h : Scaled x F) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) (u v : V)
    (i j : Fin 3) : (coord (x ∘ b) (x v) i / coord (x ∘ b) (x v) j) /
      (coord (x ∘ b) (x u) i / coord (x ∘ b) (x u) j) ∈ F := by
  obtain ⟨l, hl, hF⟩ := h
  have m := F.div_mem (F.mul_mem (hF v (b i)) (hF u (b j))) (F.mul_mem (hF v (b j)) (hF u (b i)))
  convert m using 1
  have n : ∀ i, ‖x (b i)‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (hb.ne_zero i)
  have := n i; have := n j; have := hl v; have := hl u; have := hl (b i); have := hl (b j)
  simp only [coord, Function.comp]
  have e : ∀ p q r s a c : ℝ, a ≠ 0 → c ≠ 0 → p / a / (q / c) / (r / a / (s / c)) = p * s / (q * r) := by
    intro p q r s a c ha hc
    have : p / a / (q / c) / (r / a / (s / c)) = p * s / (q * r) * (a * a⁻¹) * (c * c⁻¹) := by
      simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    rw [this, mul_inv_cancel₀ ha, mul_inv_cancel₀ hc, mul_one, mul_one]
  rw [e _ _ _ _ _ _ (n i) (n j)]
  rw [show l v * l (b i) * ⟪x v, x (b i)⟫_ℝ * (l u * l (b j) * ⟪x u, x (b j)⟫_ℝ) =
      (l v * l (b i) * l u * l (b j)) * (⟪x v, x (b i)⟫_ℝ * ⟪x u, x (b j)⟫_ℝ) by ring,
    show l v * l (b j) * ⟪x v, x (b j)⟫_ℝ * (l u * l (b i) * ⟪x u, x (b i)⟫_ℝ) =
      (l v * l (b i) * l u * l (b j)) * (⟪x v, x (b j)⟫_ℝ * ⟪x u, x (b i)⟫_ℝ) by ring,
    mul_div_mul_left _ _ (by simp [hl])]

/-- **The trace of a product of projectors lies in `F`**: for a closed walk `w 0, w 1, ..., w n = w 0`
it is the product of the `⟪w k, w (k+1)⟫ / ‖w k‖²`.  No two of the rays need be different. -/
theorem Scaled.closed_walk (h : Scaled x F) (n : ℕ) (w : ℕ → V) (hw : w n = w 0) :
    ∏ k ∈ Finset.range n, ⟪x (w k), x (w (k + 1))⟫_ℝ / ‖x (w k)‖ ^ 2 ∈ F := by
  obtain ⟨l, hl, hF⟩ := h
  have e : ∏ k ∈ Finset.range n, ⟪x (w k), x (w (k + 1))⟫_ℝ / ‖x (w k)‖ ^ 2 =
      ∏ k ∈ Finset.range n, (l (w k) * l (w (k + 1)) * ⟪x (w k), x (w (k + 1))⟫_ℝ) /
        (l (w k) * l (w k) * ⟪x (w k), x (w k)⟫_ℝ) := by
    have s : ∏ k ∈ Finset.range n, l (w (k + 1)) / l (w k) = 1 := by
      have t : ∀ n, ∏ k ∈ Finset.range n, l (w (k + 1)) / l (w k) = l (w n) / l (w 0) := by
        intro n
        induction n with
        | zero => rw [Finset.prod_range_zero, div_self (hl _)]
        | succ n ih =>
          rw [Finset.prod_range_succ, ih, mul_comm, div_mul_div_cancel₀ (hl _)]
      rw [t, hw, div_self (hl _)]
    rw [← mul_one (∏ k ∈ Finset.range n, ⟪x (w k), x (w (k + 1))⟫_ℝ / ‖x (w k)‖ ^ 2), ← s,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [real_inner_self_eq_norm_sq, div_mul_div_comm,
      show l (w k) * l (w (k + 1)) * ⟪x (w k), x (w (k + 1))⟫_ℝ =
        l (w k) * (⟪x (w k), x (w (k + 1))⟫_ℝ * l (w (k + 1))) by ring,
      show l (w k) * l (w k) * ‖x (w k)‖ ^ 2 = l (w k) * (‖x (w k)‖ ^ 2 * l (w k)) by ring,
      mul_div_mul_left _ _ (hl _)]
  rw [e]
  exact F.prod_mem fun k _ => F.div_mem (hF _ _) (hF _ _)

end Scaled

/-- `(u_i/u_j)² = c(u,b_i)/c(u,b_j)`, in any frame. -/
theorem ratio_sq {e : Fin 3 → E} {p : E} (hp : p ≠ 0) (i j : Fin 3) :
    (coord e p i / coord e p j) ^ 2 = cosSq p (e i) / cosSq p (e j) := by
  rw [← coord_sq, ← coord_sq, ← div_pow, div_div_div_cancel_right₀ (norm_ne_zero_iff.2 hp)]

/-- `F ⊆ K(B)`, for any nonzero vectors and any orthogonal frame. -/
theorem cosField_le {x : V → E} (h0 : ∀ v, x v ≠ 0) {e : Fin 3 → E} (he : IsAxes e) :
    cosField x ≤ coordField x e := by
  refine Subfield.closure_le.2 ?_
  rintro r ⟨v, w, rfl⟩
  have rat : ∀ v i j, coord e (x v) j ≠ 0 → coord e (x v) i / coord e (x v) j ∈ coordField x e := by
    intro v i j hj
    by_cases hi : coord e (x v) i = 0
    · rw [hi, zero_div]; exact Subfield.zero_mem _
    · exact Subfield.subset_closure ⟨v, i, j, hi, hj, rfl⟩
  obtain ⟨k, hk⟩ := he.exists_ne (h0 v)
  obtain ⟨m, hm⟩ := he.exists_ne (h0 w)
  have key : ∀ p q : V, ∀ k m, coord e (x p) k ≠ 0 → coord e (x q) m ≠ 0 →
      ⟪x p, x q⟫_ℝ / (coord e (x p) k * coord e (x q) m) ∈ coordField x e := by
    intro p q k m hk hm
    rw [he.inner, Finset.sum_div]
    refine Subfield.sum_mem _ fun i _ => ?_
    rw [← div_mul_div_comm]
    exact Subfield.mul_mem _ (rat p i k hk) (rat q i m hm)
  have h := Subfield.div_mem _ (Subfield.pow_mem _ (key v w k m hk hm) 2)
    (Subfield.mul_mem _ (key v v k k hk hk) (key w w m m hm hm))
  convert h using 1
  rw [cosSq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have := norm_ne_zero_iff.2 (h0 v); have := norm_ne_zero_iff.2 (h0 w)
  field_simp
  rfl

/-! ### The theorem -/

section Main
variable {x : V → E}

/-- After a change of lengths all inner products of a Kochen-Specker system lie in `F`. -/
theorem scaled (hx : IsKS x) : Scaled x (cosField x) := by
  obtain ⟨s⟩ := exists_skeleton hx
  exact s.scaled hx.ne_zero

/-- **Such a `u` exists**, in any orthogonal frame; its axes need not belong to the system. -/
theorem exists_interior (hx : IsKS x) {e : Fin 3 → E} (he : IsAxes e) : ∃ u, Interior e (x u) := by
  obtain ⟨u, -, -, hu, -⟩ := interior_pair hx he
  exact ⟨u, hu⟩

/-- **(3)**: `(x_i/x_j)/(u_i/u_j)` lies in `F`, for all rays `x` and all positions `i`, `j`. -/
theorem quotient_mem (hx : IsKS x) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) (u v : V) (i j : Fin 3) :
    (coord (x ∘ b) (x v) i / coord (x ∘ b) (x v) j) /
      (coord (x ∘ b) (x u) i / coord (x ∘ b) (x u) j) ∈ cosField x :=
  (scaled hx).quotient hb u v i j

/-- (1) for any set of nonzero rays that can be rescaled. -/
theorem Scaled.coordField_eq (h : Scaled x (cosField x)) (h0 : ∀ v, x v ≠ 0) {b : Fin 3 → V}
    (hb : IsAxes (x ∘ b)) {u : V} (hu : Interior (x ∘ b) (x u)) :
    coordField x (x ∘ b) = adjoinTwo (cosField x)
      (coord (x ∘ b) (x u) 0 / coord (x ∘ b) (x u) 2)
      (coord (x ∘ b) (x u) 1 / coord (x ∘ b) (x u) 2) := by
  set K := adjoinTwo (cosField x) (coord (x ∘ b) (x u) 0 / coord (x ∘ b) (x u) 2)
      (coord (x ∘ b) (x u) 1 / coord (x ∘ b) (x u) 2) with hK
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    rintro r ⟨v, i, j, hi, hj, rfl⟩
    have two : ∀ i, coord (x ∘ b) (x u) i / coord (x ∘ b) (x u) 2 ∈ K := by
      intro i
      fin_cases i
      · exact Subfield.subset_closure (Or.inr (Or.inl rfl))
      · exact Subfield.subset_closure (Or.inr (Or.inr rfl))
      · simp only [Fin.reduceFinMk]
        rw [div_self (hu 2)]; exact K.one_mem
    have m := K.mul_mem (le_adjoinTwo _ _ _ (h.quotient hb u v i j)) (K.div_mem (two i) (two j))
    rw [div_div_div_cancel_right₀ (hu 2), div_mul_cancel₀ _ (div_ne_zero (hu i) (hu j))] at m
    exact m
  · refine Subfield.closure_le.2 ?_
    rintro r (hr | hr | hr)
    · exact cosField_le h0 hb hr
    · rw [hr]; exact Subfield.subset_closure ⟨u, 0, 2, hu 0, hu 2, rfl⟩
    · rw [Set.mem_singleton_iff.1 hr]; exact Subfield.subset_closure ⟨u, 1, 2, hu 1, hu 2, rfl⟩

/-- **Theorem (1)**: `K(B) = F(u₁/u₃, u₂/u₃)`. -/
theorem coordField_eq (hx : IsKS x) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) {u : V}
    (hu : Interior (x ∘ b) (x u)) : coordField x (x ∘ b) = adjoinTwo (cosField x)
      (coord (x ∘ b) (x u) 0 / coord (x ∘ b) (x u) 2)
      (coord (x ∘ b) (x u) 1 / coord (x ∘ b) (x u) 2) :=
  (scaled hx).coordField_eq hx.ne_zero hb hu

/-- The squares of all coordinate ratios lie in `F`. -/
theorem ratio_sq_mem (h0 : ∀ v, x v ≠ 0) (b : Fin 3 → V) (v : V) (i j : Fin 3) :
    (coord (x ∘ b) (x v) i / coord (x ∘ b) (x v) j) ^ 2 ∈ cosField x := by
  rw [ratio_sq (h0 v)]
  exact Subfield.div_mem _ (cosSq_mem x v (b i)) (cosSq_mem x v (b j))

/-- **The degree of `K(B)` over `F` is 1, 2 or 4.** -/
theorem degree (hx : IsKS x) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) :
    (cosField x).relfinrank (coordField x (x ∘ b)) = 1 ∨
    (cosField x).relfinrank (coordField x (x ∘ b)) = 2 ∨
    (cosField x).relfinrank (coordField x (x ∘ b)) = 4 := by
  obtain ⟨u, hu⟩ := exists_interior hx hb
  rw [coordField_eq hx hb hu]
  exact degree_adjoinTwo (ratio_sq_mem hx.ne_zero b u 0 2) (ratio_sq_mem hx.ne_zero b u 1 2)

/-- **A frame `e` outside the system**: the same with its axes joined to the system. -/
theorem coordField_eq_outside (hx : IsKS x) {e : Fin 3 → E} (he : IsAxes e) {u : V}
    (hu : Interior e (x u)) : coordField x e = adjoinTwo (cosField (Sum.elim x e))
      (coord e (x u) 0 / coord e (x u) 2) (coord e (x u) 1 / coord e (x u) 2) := by
  obtain ⟨s⟩ := exists_skeleton hx
  have h0 : ∀ v, Sum.elim x e v ≠ 0 := by
    rintro (v | i)
    · exact hx.ne_zero v
    · exact he.ne_zero i
  let s' : Skeleton (Sum.elim x e) :=
    ⟨Sum.inl ∘ s.a, Sum.inl ∘ s.h, Sum.inl s.u, s.axes, s.zero, s.ne, s.inter⟩
  have h := (s'.scaled h0).coordField_eq h0 (b := Sum.inr) (u := Sum.inl u) he hu
  refine Eq.trans ?_ h
  apply le_antisymm
  · refine Subfield.closure_mono ?_
    rintro r ⟨v, i, j, hi, hj, rfl⟩
    exact ⟨Sum.inl v, i, j, hi, hj, rfl⟩
  · refine Subfield.closure_le.2 ?_
    rintro r ⟨v | k, i, j, hi, hj, rfl⟩
    · exact Subfield.subset_closure ⟨v, i, j, hi, hj, rfl⟩
    · have ax : ∀ i, coord e (e k) i ≠ 0 → i = k := by
        intro i hi; by_contra h; exact hi (by simp [coord, he.orth k i (Ne.symm h)])
      have hi' : i = k := ax i hi
      have hj' : j = k := ax j hj
      subst hi'; subst hj'
      rw [div_self hi]; exact Subfield.one_mem _

/-- **Closed walks**: `∏ ⟪x_k, x_{k+1}⟫/‖x_k‖²` around a closed walk, the trace of the product of the
projectors, lies in `F`. -/
theorem closed_walk_mem (hx : IsKS x) (n : ℕ) (w : ℕ → V) (hw : w n = w 0) :
    ∏ k ∈ Finset.range n, ⟪x (w k), x (w (k + 1))⟫_ℝ / ‖x (w k)‖ ^ 2 ∈ cosField x :=
  (scaled hx).closed_walk n w hw

/-- **Form for a search**: vectors `y v` with coordinates in `F` for which orthogonality is that of
the positive diagonal form with coefficients `c(u,b_i)`; `coord_i(x v) = r_v u_i (y v)_i`. -/
theorem diagonal_form (hx : IsKS x) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) {u : V}
    (hu : Interior (x ∘ b) (x u)) : ∃ (y : V → Fin 3 → ℝ) (r : V → ℝ), (∀ v i, y v i ∈ cosField x) ∧
      (∀ v, r v ≠ 0) ∧ (∀ v i, coord (x ∘ b) (x v) i = r v * coord (x ∘ b) (x u) i * y v i) ∧
      (∀ i, 0 < cosSq (x u) (x (b i))) ∧
      ∀ v w, ⟪x v, x w⟫_ℝ = 0 ↔ ∑ i, cosSq (x u) (x (b i)) * y v i * y w i = 0 := by
  obtain ⟨l, hl, hF⟩ := scaled hx
  have n : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (hx.ne_zero v)
  let y : V → Fin 3 → ℝ := fun v i =>
    l v * l (b i) * ⟪x v, x (b i)⟫_ℝ / (l u * l (b i) * ⟪x u, x (b i)⟫_ℝ)
  have hu' : ∀ i, ⟪x u, x (b i)⟫_ℝ ≠ 0 := fun i h => hu i (by simp [coord, h])
  have hy : ∀ v i, coord (x ∘ b) (x v) i = (l u / l v) * coord (x ∘ b) (x u) i * y v i := by
    intro v i
    have := hl v; have := hl u; have := hl (b i); have := hu' i; have := n (b i)
    simp only [coord, y, Function.comp]
    field_simp
  refine ⟨y, fun v => l u / l v, fun v i => (cosField x).div_mem (hF _ _) (hF _ _),
    fun v => div_ne_zero (hl _) (hl _), hy, fun i => ?_, fun v w => ?_⟩
  · have := hu' i; have := n u; have := n (b i); unfold cosSq; positivity
  · have e : ⟪x v, x w⟫_ℝ = (l u / l v * (l u / l w) * ‖x u‖ ^ 2) *
        ∑ i, cosSq (x u) (x (b i)) * y v i * y w i := by
      rw [hb.inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have c := coord_sq (e := x ∘ b) (x u) i
      have := n u
      rw [hy v, hy w, show x (b i) = (x ∘ b) i from rfl, ← c]
      field_simp
    have := hl v; have := hl w; have := hl u; have := n u
    rw [e, mul_eq_zero, or_iff_right (by positivity)]

end Main

end CosineField
