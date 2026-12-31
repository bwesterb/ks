import Specialize.Extend
import CosineField.General
import RealEmbeddings.Embed
import Fields.Main

/-!
# Main theorems of 069c

* `substitution` (section 1), `IsPlacement.orth`, `IsPlacement.uncolourable`, `image_system`.
* `smallest_faithful`, `most_faithful`, `rational_faithful`: the consequences for smallest systems.
* `real_of_rank` (section 2).
-/

open scoped InnerProductSpace
open TriangleRules CosineField DyadicAngles

namespace Specialize

variable {V : Type} {x : V → E}

/-- **Section 2.**  A symmetric complex matrix of rank at most three with diagonal 1 whose zeros leave no colouring and whose entries
have real squares is the matrix of inner products of real unit vectors: it is real and positive semidefinite. -/
theorem real_of_rank [Fintype V] {H : Matrix V V ℂ} (hs : H.IsSymm) (h1 : ∀ v, H v v = 1) (hr : H.rank ≤ 3)
    (hU : NoColouring fun v w => H v w = 0) (hq : ∀ v w, ∃ r : ℝ, H v w ^ 2 = r) :
    ∃ y : V → Fin 3 → ℝ, ∀ v w, H v w = ((∑ i, y v i * y w i : ℝ) : ℂ) :=
  (table_of_rank hs h1 hr).real hU fun v w => by
    obtain ⟨r, h⟩ := hq v w
    rw [h]; exact Complex.ofReal_im r

/-- **The substitution theorem** (section 1): every ring map from the ring of squared cosines of a system without a colouring to `ℝ`
comes from a real placement.  Nothing is asked about bounds, about parallel vectors or about the number of rays. -/
theorem substitution (h0 : ∀ v, x v ≠ 0) (hx : Uncolourable x) (φ : angleRing x →+* ℝ) :
    ∃ y : V → E, (∀ v, ‖y v‖ = 1) ∧ IsPlacement x φ y := by
  have n : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (h0 v)
  let G : V → V → ℝ := fun v w => ⟪x v, x w⟫_ℝ / (‖x v‖ * ‖x w‖)
  have Gsq : ∀ v w, G v w ^ 2 = cosSq (x v) (x w) := fun v w => by simp only [G, cosSq]; rw [div_pow, mul_pow]
  have G1 : ∀ v, G v v = 1 := fun v => by
    simp only [G]; rw [real_inner_self_eq_norm_mul_norm]; exact div_self (mul_ne_zero (n v) (n v))
  have Gi : ∀ v w, IsIntegral (angleRing x) (G v w) := fun v w => by
    refine IsIntegral.of_pow two_pos ?_
    rw [Gsq]; exact isIntegral_algebraMap (x := ang x v w)
  let S := integralClosure (angleRing x) ℝ
  let g : V → V → S := fun v w => ⟨G v w, Gi v w⟩
  obtain ⟨ψ, hψ⟩ := extend (R := angleRing x) (S := S) (fun a b h => Subtype.ext (congrArg (fun s : S => (s : ℝ)) h))
    ((algebraMap ℝ ℂ).comp φ)
  let H : V → V → ℂ := fun v w => ψ (g v w)
  have Hsq : ∀ v w, H v w ^ 2 = (φ (ang x v w) : ℂ) := fun v w => by
    have e : g v w ^ 2 = algebraMap (angleRing x) S (ang x v w) := Subtype.ext (Gsq v w)
    change ψ (g v w) ^ 2 = _
    rw [← map_pow, e, hψ]; rfl
  have H0 : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → H v w = 0 := fun v w h => by
    have : g v w = 0 := Subtype.ext (by change G v w = 0; simp only [G]; rw [h, zero_div])
    change ψ (g v w) = 0; rw [this, map_zero]
  have H1 : ∀ v, H v v = 1 := fun v => by
    have : g v v = 1 := Subtype.ext (G1 v)
    change ψ (g v v) = 1; rw [this, map_one]
  -- a base of the system
  obtain ⟨p, q, r, -, -, -, pq, pr, qr, -⟩ := hx ∅ (by simp)
  have ax : IsAxes (x ∘ ![p, q, r]) := by
    refine ⟨fun i => h0 _, fun i j hij => ?_⟩
    have pq' := pq; have pr' := pr; have qr' := qr
    rw [real_inner_comm] at pq' pr' qr'
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  have Grep : ∀ v w, G v w = ∑ i, G v (![p, q, r] i) * G w (![p, q, r] i) := fun v w => by
    have := ax.inner (x v) (x w)
    simp only [G]
    rw [this, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := n (![p, q, r] i)
    have := n v
    have := n w
    simp only [coord, Function.comp]; field_simp
  have T : Table H := table_of_vectors (fun v i => H v (![p, q, r] i)) (fun v w => by
    have : g v w = ∑ i, g v (![p, q, r] i) * g w (![p, q, r] i) := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]; exact Grep v w)
    change ψ (g v w) = _
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_mul ψ _ _) H1
  obtain ⟨y, hy⟩ := T.real (fun c hc => by
    obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7⟩ := hx c fun v hv w hw hne h => hc v hv w hw hne (H0 v w h)
    exact ⟨u, v, w, h1, h2, h3, H0 _ _ h4, H0 _ _ h5, H0 _ _ h6, h7⟩) (fun v w => by
      rw [Hsq]; exact Complex.ofReal_im _)
  have ip : ∀ v w, ((⟪(WithLp.toLp 2 (y v) : E), WithLp.toLp 2 (y w)⟫_ℝ : ℝ) : ℂ) = H v w := fun v w => by
    rw [hy v w, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have nm : ∀ v, ‖(WithLp.toLp 2 (y v) : E)‖ = 1 := fun v => by
    have := ip v v
    rw [H1, real_inner_self_eq_norm_sq] at this
    have : ‖(WithLp.toLp 2 (y v) : E)‖ ^ 2 = 1 := by exact_mod_cast this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine ⟨fun v => WithLp.toLp 2 (y v), nm, fun v h => ?_, fun v w => ?_⟩
  · have := nm v; rw [h, norm_zero] at this; exact zero_ne_one this
  · have := Hsq v w
    rw [← ip] at this
    rw [cosSq, nm, nm, one_pow, one_mul, div_one]
    exact_mod_cast this

section
variable {φ : angleRing x →+* ℝ} {y : V → E} (h : IsPlacement x φ y)
include h

/-- **All original right angles are kept.** -/
theorem IsPlacement.orth (h0 : ∀ v, x v ≠ 0) {v w : V} (ho : ⟪x v, x w⟫_ℝ = 0) : ⟪y v, y w⟫_ℝ = 0 := by
  rw [← cosSq_eq_zero (h.ne_zero v) (h.ne_zero w), h.table]
  have : ang x v w = 0 := Subtype.ext ((cosSq_eq_zero (h0 v) (h0 w)).2 ho)
  rw [this, map_zero]

/-- The new system has no colouring either, with the labels of `x`. -/
theorem IsPlacement.uncolourable (h0 : ∀ v, x v ≠ 0) (hx : Uncolourable x) : Uncolourable y := by
  intro c hc
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7⟩ := hx c fun v hv w hw hne ho => hc v hv w hw hne (h.orth h0 ho)
  exact ⟨u, v, w, h1, h2, h3, h.orth h0 h4, h.orth h0 h5, h.orth h0 h6, h7⟩

/-- All squared cosines that are substituted lie between 0 and 1. -/
theorem IsPlacement.bounds (v w : V) : 0 ≤ φ (ang x v w) ∧ φ (ang x v w) ≤ 1 := by
  rw [← h.table]
  have a := norm_pos_iff.2 (h.ne_zero v); have b := norm_pos_iff.2 (h.ne_zero w)
  refine ⟨by unfold cosSq; positivity, ?_⟩
  unfold cosSq
  rw [div_le_one (by positivity), ← mul_pow]
  exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (le_of_abs_le (abs_real_inner_le_norm _ _))
end

/-- **The set of different image rays** of an uncolourable family of nonzero vectors is a Kochen-Specker system: `f` sends a label to
its ray. -/
theorem image_system {y : V → E} (h0 : ∀ v, y v ≠ 0) (hy : Uncolourable y) : ∃ (W : Type) (f : V → W) (z : W → E),
    Function.Surjective f ∧ IsKS z ∧ (∀ v, ∃ r : ℝ, r ≠ 0 ∧ z (f v) = r • y v) ∧
    ∀ v w, f v = f w ↔ ∃ r : ℝ, y w = r • y v := by
  have ne : ∀ {v w : V} {r : ℝ}, y w = r • y v → r ≠ 0 := fun {v w r} h e => h0 w (by rw [h, e, zero_smul])
  let s : Setoid V := ⟨fun v w => ∃ r : ℝ, y w = r • y v, fun v => ⟨1, by rw [one_smul]⟩,
    fun {v w} ⟨r, h⟩ => ⟨r⁻¹, by rw [h, smul_smul, inv_mul_cancel₀ (ne h), one_smul]⟩,
    fun {u v w} ⟨r, h⟩ ⟨t, k⟩ => ⟨t * r, by rw [k, h, smul_smul]⟩⟩
  have out : ∀ v, ∃ r : ℝ, r ≠ 0 ∧ y (Quotient.mk s v).out = r • y v := fun v => by
    obtain ⟨r, hr⟩ := Setoid.symm (Quotient.mk_out (s := s) v)
    exact ⟨r, ne hr, hr⟩
  have orth : ∀ v w, ⟪y (Quotient.mk s v).out, y (Quotient.mk s w).out⟫_ℝ = 0 ↔ ⟪y v, y w⟫_ℝ = 0 := fun v w => by
    obtain ⟨r, hr, e⟩ := out v
    obtain ⟨t, ht, k⟩ := out w
    rw [e, k, real_inner_smul_left, real_inner_smul_right]; simp [hr, ht]
  refine ⟨Quotient s, Quotient.mk s, fun q => y q.out, Quotient.mk_surjective, ⟨fun q => h0 _, fun p q hpq r e => hpq ?_, ?_⟩, out,
    fun v w => Quotient.eq (r := s)⟩
  · have : s p.out q.out := ⟨r, e⟩
    rw [← Quotient.out_eq p, ← Quotient.out_eq q]; exact Quotient.sound this
  · intro c hc
    have par : ∀ v w, Quotient.mk s v = Quotient.mk s w → ⟪y v, y w⟫_ℝ ≠ 0 := fun v w e => by
      obtain ⟨r, hr⟩ : ∃ r : ℝ, y w = r • y v := (Quotient.eq (r := s)).1 e
      rw [hr, real_inner_smul_right]
      exact mul_ne_zero (ne hr) (inner_self_ne_zero.2 (h0 v))
    obtain ⟨u, v, w, -, -, -, h4, h5, h6, h7, h8, h9⟩ := hy {v | Quotient.mk s v ∈ c} (fun v hv w hw _ => by
      by_cases e : Quotient.mk s v = Quotient.mk s w
      · exact par v w e
      · exact fun h => hc _ hv _ hw e ((orth v w).2 h))
    exact ⟨_, _, _, fun e => par _ _ e h4, fun e => par _ _ e h5, fun e => par _ _ e h6, (orth _ _).2 h4, (orth _ _).2 h5,
      (orth _ _).2 h6, h7, h8, h9⟩

/-- An uncolourable family on the labels of a smallest system has no parallel vectors. -/
theorem isKS_of_smallest [Fintype V] (hx : IsSmallestKS x) {y : V → E} (h0 : ∀ v, y v ≠ 0) (hy : Uncolourable y) : IsKS y := by
  obtain ⟨W, f, z, hf, hz, hr, hp⟩ := image_system h0 hy
  classical
  have : Fintype W := Fintype.ofSurjective f hf
  have inj : Function.Injective f := by
    by_contra hn
    exact hx.least (Fintype.card W) (Fintype.card_lt_of_surjective_not_injective f hf hn) ⟨W, inferInstance, z, rfl, hz⟩
  exact ⟨h0, fun v w hvw r e => hvw (inj ((hp v w).2 ⟨r, e⟩)), hy⟩

section
variable [Fintype V] {φ : angleRing x →+* ℝ} {y : V → E} (h : IsPlacement x φ y)
include h

/-- **In a system with the smallest number of rays no two directions merge.** -/
theorem smallest_faithful (hx : IsSmallestKS x) : IsKS y :=
  isKS_of_smallest hx h.ne_zero (h.uncolourable hx.ks.ne_zero hx.ks.uncolourable)

/-- **If `x` also has as many right angles as possible, there are no new right angles.** -/
theorem most_faithful (hx : IsSmallestKS x) (hm : MostRightAngles x) : IsKS y ∧ orthGraph y = orthGraph x := by
  have hy := smallest_faithful h hx
  refine ⟨hy, ?_⟩
  have le : orthGraph x ≤ orthGraph y := fun v w a => ⟨a.1, h.orth hx.ks.ne_zero a.2⟩
  have e := Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono le) (hm V inferInstance y rfl hy) (Set.toFinite _)
  exact (SimpleGraph.edgeSet_injective e).symm
end

/-- **Rational substitutions**: a ring map to `ℚ` from the ring of a system with the smallest number of rays gives a system of
whole-number rays with (at least) the same right angles; if `x` has as many right angles as possible, exactly the same ones. -/
theorem rational_faithful [Fintype V] (hx : IsSmallestKS x) (φ : angleRing x →+* ℚ) : ∃ z : V → Fin 3 → ℤ,
    IsKS (fun v => Fields.intRay (z v)) ∧ (∀ v w, cosSq (Fields.intRay (z v)) (Fields.intRay (z w)) = φ (ang x v w)) ∧
    (∀ v w, ⟪x v, x w⟫_ℝ = 0 → ∑ i, z v i * z w i = 0) ∧
    (MostRightAngles x → ∀ v w, ⟪x v, x w⟫_ℝ = 0 ↔ ∑ i, z v i * z w i = 0) := by
  obtain ⟨y, -, hy⟩ := substitution hx.ks.ne_zero hx.ks.uncolourable ((Rat.castHom ℝ).comp φ)
  have ks := smallest_faithful hy hx
  have le : cosField y ≤ (Rat.castHom ℝ).fieldRange := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨v, w, rfl⟩
    exact ⟨φ (ang x v w), (hy.table v w).symm⟩
  obtain ⟨z, hz⟩ := Fields.rational_system ks fun a l => by
    have : Fields.invariant y a l ∈ Fields.coordField y := Subfield.subset_closure ⟨a, l, rfl⟩
    rw [RealEmbeddings.cosField_eq_invariants ks] at this
    exact le this
  have o := hz.orth
  have zy : ∀ v w, ⟪Fields.intRay (z v), Fields.intRay (z w)⟫_ℝ = 0 ↔ ⟪y v, y w⟫_ℝ = 0 := fun v w => by
    rw [o, Fields.inner_intRay]; exact_mod_cast Iff.rfl
  have cs : ∀ v w, cosSq (Fields.intRay (z v)) (Fields.intRay (z w)) = cosSq (y v) (y w) := by
    obtain ⟨R, hR⟩ := hz
    intro v w
    obtain ⟨hv, r, hr, e⟩ := hR v
    obtain ⟨hw, s, hs, k⟩ := hR w
    have nv : ‖y v‖ = |r| * ‖Fields.intRay (z v)‖ := by rw [← R.norm_map, e, norm_smul, Real.norm_eq_abs]
    have nw : ‖y w‖ = |s| * ‖Fields.intRay (z w)‖ := by rw [← R.norm_map, k, norm_smul, Real.norm_eq_abs]
    have iv : ⟪y v, y w⟫_ℝ = r * (s * ⟪Fields.intRay (z v), Fields.intRay (z w)⟫_ℝ) := by
      rw [← R.inner_map_map, e, k, real_inner_smul_left, real_inner_smul_right]
    unfold cosSq
    rw [iv, nv, nw, mul_pow |r|, mul_pow |s|, sq_abs, sq_abs,
      show (r * (s * ⟪Fields.intRay (z v), Fields.intRay (z w)⟫_ℝ)) ^ 2 = (r ^ 2 * s ^ 2) *
        ⟪Fields.intRay (z v), Fields.intRay (z w)⟫_ℝ ^ 2 by ring,
      show r ^ 2 * ‖Fields.intRay (z v)‖ ^ 2 * (s ^ 2 * ‖Fields.intRay (z w)‖ ^ 2) = (r ^ 2 * s ^ 2) *
        (‖Fields.intRay (z v)‖ ^ 2 * ‖Fields.intRay (z w)‖ ^ 2) by ring, mul_div_mul_left _ _ (by positivity)]
  have nz : ∀ v, Fields.intRay (z v) ≠ 0 := fun v e => by
    have := cs v v
    rw [(cosSq_eq_one (ks.ne_zero v) (ks.ne_zero v)).2 ⟨1, by rw [one_smul]⟩, e] at this
    simp [cosSq] at this
  refine ⟨z, ⟨nz, fun v w hvw r e => ?_, fun c hc => ?_⟩, fun v w => (cs v w).trans (hy.table v w),
    fun v w ho => (o v w).1 (hy.orth hx.ks.ne_zero ho), fun hm v w => ?_⟩
  · have := cs v w
    rw [(cosSq_eq_one (nz v) (nz w)).2 ⟨r, e⟩] at this
    obtain ⟨t, ht⟩ := (cosSq_eq_one (ks.ne_zero v) (ks.ne_zero w)).1 this.symm
    exact ks.not_parallel v w hvw t ht
  · obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7⟩ := ks.uncolourable c fun v hv w hw hne ho => hc v hv w hw hne ((zy v w).2 ho)
    exact ⟨u, v, w, h1, h2, h3, (zy _ _).2 h4, (zy _ _).2 h5, (zy _ _).2 h6, h7⟩
  · rw [← o]
    by_cases e : v = w
    · subst e
      simp only [inner_self_eq_zero, hx.ks.ne_zero, ks.ne_zero]
    · have g := congrArg (fun G : SimpleGraph V => G.Adj v w) (most_faithful hy hx hm).2
      simp only [orthGraph_adj, e, ne_eq, not_false_eq_true, true_and] at g
      exact g ▸ Iff.rfl

end Specialize
