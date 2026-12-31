import ElevenRays.Cycles

/-! # Section 4: coordinates over the field of the cyclic products -/

open scoped InnerProductSpace
open TriangleRules
open CosineField hiding Congruent
open Fields (NWalk walkProd HasCoordinates)

namespace ElevenRays

variable {V : Type} {x : V → E}

theorem NWalk.trans {a b c : V} {l l' : List V} (h1 : NWalk x a l b) (h2 : NWalk x b l' c) : NWalk x a (l ++ l') c := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h (ih h2)

/-- **Scaling** in each component of the graph of nonzero inner products, from a root: all inner products come to lie in `K`. -/
theorem rescale (h0 : ∀ v, x v ≠ 0) (K : Subfield ℝ) (h : ∀ a l, Fields.invariant x a l ∈ K) : ∃ r : V → ℝ, (∀ v, r v ≠ 0) ∧ ∀ u v, ⟪r u • x u, r v • x v⟫_ℝ ∈ K := by
  let S : Setoid V := ⟨fun a b => ∃ l, NWalk x a l b, ⟨fun a => ⟨[], .nil a⟩, fun ⟨l, hl⟩ => by obtain ⟨l', h', -⟩ := hl.reverse h0; exact ⟨l', h'⟩, fun ⟨l, hl⟩ ⟨l', hl'⟩ => ⟨_, NWalk.trans hl hl'⟩⟩⟩
  let root : V → V := fun v => (Quotient.mk S v).out
  have rt : ∀ v, ∃ l, NWalk x (root v) l v := fun v => Quotient.exact (Quotient.out_eq (Quotient.mk S v))
  choose l hl using rt
  have pos : ∀ v, 0 < ⟪x v, x v⟫_ℝ := fun v => by rw [real_inner_self_eq_norm_sq]; have := h0 v; positivity
  refine ⟨fun v => walkProd x (root v) (l v) / √⟪x (root v), x (root v)⟫_ℝ, fun v => div_ne_zero ((hl v).ne_zero h0) (Real.sqrt_pos.2 (pos _)).ne', fun u v => ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right]
  by_cases z : ⟪x u, x v⟫_ℝ = 0
  · rw [z]; simp [K.zero_mem]
  have same : root v = root u := congrArg Quotient.out (Quotient.sound (⟨[u], .cons (by rwa [real_inner_comm]) (.nil u)⟩ : S.r v u))
  have hv := hl v
  beta_reduce
  rw [same] at hv ⊢
  have ha := pos (root u)
  obtain ⟨l', h1, h2⟩ := hv.reverse h0
  have hw := (hl u).append (v :: l')
  have hc := Fields.closed_mem h (NWalk.trans (hl u) (.cons z h1))
  convert hc using 1
  rw [hw]; simp only [walkProd]
  have hvv := (pos v).ne'
  have hsq : √⟪x (root u), x (root u)⟫_ℝ * √⟪x (root u), x (root u)⟫_ℝ = ⟪x (root u), x (root u)⟫_ℝ := Real.mul_self_sqrt ha.le
  have hs := (Real.sqrt_pos.2 ha).ne'
  have h2' : walkProd x v l' = walkProd x (root u) (l v) * ⟪x v, x v⟫_ℝ / ⟪x (root u), x (root u)⟫_ℝ := by
    rw [← h2]; field_simp
  rw [h2']; generalize √⟪x (root u), x (root u)⟫_ℝ = q at *; rw [← hsq]; field_simp

/-- A basis of space with inner products in `K` that has inner products in `K` with all given vectors: given vectors, completed by the unit normal if they lie in one plane. -/
theorem exists_basis {z : V → E} {K : Subfield ℝ} (hK : ∀ v w, ⟪z v, z w⟫_ℝ ∈ K) {p q : V} (z0 : z p ≠ 0) (pq : ∀ r : ℝ, z q ≠ r • z p) :
    ∃ b : Module.Basis (Fin 3) ℝ E, (∀ i j, ⟪b i, b j⟫_ℝ ∈ K) ∧ ∀ v i, ⟪z v, b i⟫_ℝ ∈ K := by
  obtain ⟨m, m0, mp, mq⟩ := SignField.exists_perp (z p) (z q)
  have mn := norm_ne_zero_iff.2 m0
  have li : ∀ r : E, ⟪m, r⟫_ℝ ≠ 0 → LinearIndependent ℝ ![z p, z q, r] := fun r hr => by
    rw [indep_iff]
    intro k hk
    obtain ⟨c, rfl⟩ := Fields.parallel_of_orth z0 pq m0 (by rw [real_inner_comm]; exact mp) (by rw [real_inner_comm]; exact mq) (by rw [real_inner_comm]; exact hk 0)
      (by rw [real_inner_comm]; exact hk 1)
    have := hk 2
    rw [real_inner_smul_left] at this
    rw [(mul_eq_zero.1 this).resolve_right hr, zero_smul]
  have mk : ∀ r : E, ⟪m, r⟫_ℝ ≠ 0 → ⟪r, r⟫_ℝ ∈ K → (∀ v, ⟪z v, r⟫_ℝ ∈ K) → ∃ b : Module.Basis (Fin 3) ℝ E, (∀ i j, ⟪b i, b j⟫_ℝ ∈ K) ∧ ∀ v i, ⟪z v, b i⟫_ℝ ∈ K := fun r hr rr zr => by
    let b := basisOfLinearIndependentOfCardEqFinrank (li r hr) (by simp)
    have hb : ∀ i, b i = (![z p, z q, r] : Fin 3 → E) i := fun i => by simp [b]
    have rz : ∀ v, ⟪r, z v⟫_ℝ ∈ K := fun v => by rw [real_inner_comm]; exact zr v
    refine ⟨b, fun i j => ?_, fun v i => ?_⟩
    · rw [hb, hb]
      fin_cases i <;> fin_cases j
      exacts [hK _ _, hK _ _, zr _, hK _ _, hK _ _, zr _, rz _, rz _, rr]
    · rw [hb]
      fin_cases i
      exacts [hK _ _, hK _ _, zr _]
  by_cases full : ∃ d, ⟪m, z d⟫_ℝ ≠ 0
  · obtain ⟨d, hd⟩ := full
    exact mk (z d) hd (hK _ _) fun v => hK _ _
  · push Not at full
    refine mk (‖m‖⁻¹ • m) ?_ ?_ fun v => ?_
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; positivity
    · have : ⟪‖m‖⁻¹ • m, ‖m‖⁻¹ • m⟫_ℝ = 1 := by rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
      rw [this]; exact K.one_mem
    · rw [real_inner_smul_right, real_inner_comm, full, mul_zero]; exact K.zero_mem

/-- **Projective coordinates with a metric over `K`** exist if and only if every cyclic product of unit inner products is in `K`.  `x` at least two different rays. -/
theorem coordinates_iff (hx : BowTies.IsRays x) (h2 : ∃ p q : V, p ≠ q) (K : Subfield ℝ) :
    (∃ (M : Matrix (Fin 3) (Fin 3) K) (y : V → Fin 3 → K), HasCoordinates K.subtype M y x) ↔ Fields.coordField x ≤ K := by
  constructor
  · rintro ⟨M, y, H⟩
    refine Subfield.closure_le.2 ?_
    rintro r ⟨a, l, rfl⟩
    rw [Fields.invariant_eq H hx.ne_zero]
    exact Subtype.property _
  · intro hK
    obtain ⟨p, q, pq⟩ := h2
    obtain ⟨r, hr, hin⟩ := rescale hx.ne_zero K fun a l => hK (Subfield.subset_closure ⟨a, l, rfl⟩)
    obtain ⟨b, gb, kb⟩ := exists_basis hin (p := p) (q := q) (smul_ne_zero (hr p) (hx.ne_zero p)) fun c e => hx.not_parallel p q pq ((r q)⁻¹ * (c * r p)) (by
      rw [mul_smul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ (hr q), one_smul])
    have kv := fun v => SignField.kvec_of_dots gb (kb v)
    refine ⟨fun i j => ⟨_, gb i j⟩, fun v i => ⟨_, kv v i⟩, b, fun i j => rfl, fun v => ⟨(r v)⁻¹, inv_ne_zero (hr v), ?_⟩⟩
    have : ∑ i, K.subtype ⟨_, kv v i⟩ • b i = r v • x v := b.sum_repr (r v • x v)
    rw [this, smul_smul, inv_mul_cancel₀ (hr v), one_smul]

end ElevenRays
