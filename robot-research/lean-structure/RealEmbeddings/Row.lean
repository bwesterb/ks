import RealEmbeddings.Rigid

/-! # One row determines the field up to square roots (049e, section 1) -/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField CriticalFields LocalAngles

namespace RealEmbeddings

variable {V : Type} {x : V → E}

theorem rowField_le (x : V → E) (v : V) : rowField x v ≤ cosField x :=
  Subfield.closure_le.2 (by rintro _ ⟨w, rfl⟩; exact cosSq_mem x v w)

/-- A frame with first axis `p`, and with `q` in the plane of the first two axes. -/
theorem vertical_frame {p q : E} (hp : p ≠ 0) (hq : ∀ r : ℝ, q ≠ r • p) :
    ∃ e : Fin 3 → E, IsAxes e ∧ e 0 = p ∧ coord e q 2 = 0 := by
  have n : ⟪p, p⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hp
  set c := ⟪p, q⟫_ℝ / ⟪p, p⟫_ℝ
  obtain ⟨e, he, e0, e1⟩ := exists_axes (p := p) (q := q - c • p) hp (sub_ne_zero.2 (hq c)) (by
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ n, sub_self])
  refine ⟨e, he, e0, ?_⟩
  have h1 := he.orth 0 2 (by decide)
  have h2 := he.orth 1 2 (by decide)
  rw [e0] at h1
  rw [e1, inner_sub_left, real_inner_smul_left, h1, mul_zero, sub_zero] at h2
  rw [coord, h2, zero_div]

/-- Moving along an edge in the plane: the next vector from the last one. -/
theorem plane_step {K : Type*} [Field K] {s : Subfield K} {h a b h' a' b' : K} (n : 1 - h ^ 2 ≠ 0) (u : h ^ 2 + a ^ 2 + b ^ 2 = 1)
    (o : h * h' + a * a' + b * b' = 0) (m1 : h ∈ s) (m2 : a ∈ s) (m3 : b ∈ s) (m4 : h' ∈ s) (m5 : a * b' - b * a' ∈ s) :
    a' ∈ s ∧ b' ∈ s := by
  have one := s.one_mem
  have d : 1 - h ^ 2 ∈ s := s.sub_mem one (s.pow_mem m1 2)
  constructor
  · have e : a' = (-(h * h') * a - (a * b' - b * a') * b) / (1 - h ^ 2) := by
      rw [eq_div_iff n]; linear_combination a * o - a' * u
    rw [e]
    exact s.div_mem (s.sub_mem (s.mul_mem (s.neg_mem (s.mul_mem m1 m4)) m2) (s.mul_mem m5 m3)) d
  · have e : b' = (-(h * h') * b + (a * b' - b * a') * a) / (1 - h ^ 2) := by
      rw [eq_div_iff n]; linear_combination b * o - b' * u
    rw [e]
    exact s.div_mem (s.add_mem (s.mul_mem (s.neg_mem (s.mul_mem m1 m4)) m3) (s.mul_mem m5 m2)) d

theorem root_mem {L : Subfield ℝ} {s : ℝ} (h : s ^ 2 ∈ L) : s ∈ (rootField L).toSubfield :=
  IntermediateField.subset_adjoin L _ h

/-- `F` lies in the field of all real square roots over `R_v`, if `G - v` is connected. -/
theorem cosField_le_rowRoots (hx : Rays x) {v : V} (hG : ((orthGraph x).induce {w | w ≠ v}).Preconnected) :
    cosField x ≤ (rootField (rowField x v)).toSubfield := by
  set R := rowField x v
  set S := (rootField R).toSubfield
  have RS : R ≤ S := fun r hr => (rootField R).algebraMap_mem ⟨r, hr⟩
  by_cases tr : ∃ w₀, w₀ ≠ v
  swap
  · push Not at tr
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨p, q, rfl⟩
    rw [tr p]
    exact RS (Subfield.subset_closure ⟨q, rfl⟩)
  obtain ⟨w₀, hw₀⟩ := tr
  obtain ⟨e, he, e0, e2⟩ := vertical_frame (hx.ne_zero v) (hx.not_parallel v w₀ hw₀.symm)
  let y := unitPos x e
  have hP : Position (orthGraph x) y := unitPos_position hx he
  have hc : ∀ p q, (y p ⬝ᵥ y q) ^ 2 = cosSq (x p) (x q) := unitPos_sq he
  have yv : y v = ![1, 0, 0] := by
    have n := norm_ne_zero_iff.2 (hx.ne_zero v)
    have c := fun j => coord_axis he 0 j
    rw [e0] at c
    ext j
    simp only [y, unitPos, Pi.smul_apply, smul_eq_mul, c]
    fin_cases j <;> simp [n]
  have row : ∀ w, y w 0 ^ 2 ∈ R := fun w => by
    have : y w 0 = y v ⬝ᵥ y w := by rw [yv]; simp [dotProduct, Fin.sum_univ_three]
    rw [this, hc]; exact Subfield.subset_closure ⟨w, rfl⟩
  have un : ∀ w, y w 0 ^ 2 + y w 1 ^ 2 + y w 2 ^ 2 = 1 := fun w => by
    have := hP.unit w
    simp only [dotProduct, Fin.sum_univ_three] at this; linear_combination this
  have h0 : ∀ w, y w 0 ∈ S := fun w => root_mem (row w)
  have nv : ∀ w, w ≠ v → 1 - y w 0 ^ 2 ≠ 0 := fun w hw e => by
    have a := un w
    have h1 : y w 1 = 0 := by nlinarith [sq_nonneg (y w 1), sq_nonneg (y w 2)]
    have h2 : y w 2 = 0 := by nlinarith [sq_nonneg (y w 1), sq_nonneg (y w 2)]
    apply hP.cross v w hw.symm
    rw [yv]; ext i; fin_cases i <;> simp [cross_apply, h1, h2]
  -- along the edges
  have all : ∀ w : {w | w ≠ v}, y w 1 ∈ S ∧ y w 2 ∈ S := by
    intro w
    have rch := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hG ⟨w₀, hw₀⟩ w)
    induction rch with
    | refl =>
      have z2 : y w₀ 2 = 0 := by simp only [y, unitPos, Pi.smul_apply, smul_eq_mul, e2, mul_zero]
      refine ⟨root_mem ?_, by rw [show y (⟨w₀, hw₀⟩ : {w | w ≠ v}) 2 = 0 from z2]; exact S.zero_mem⟩
      have := un w₀
      rw [z2] at this
      have e : y w₀ 1 ^ 2 = 1 - y w₀ 0 ^ 2 := by linarith
      show y w₀ 1 ^ 2 ∈ R
      rw [e]; exact R.sub_mem R.one_mem (row w₀)
    | @tail p q _ pq ih =>
      have ad : (orthGraph x).Adj p q := pq
      have o := (hP.orth p q ad.ne).2 ad
      simp only [dotProduct, Fin.sum_univ_three] at o
      refine plane_step (nv p p.2) (un p) o (h0 _) ih.1 ih.2 (h0 _) (root_mem ?_)
      have e : (y p 1 * y q 2 - y p 2 * y q 1) ^ 2 = 1 - y p 0 ^ 2 - y q 0 ^ 2 := by
        have a := un p; have b := un q
        linear_combination (y q 1 ^ 2 + y q 2 ^ 2) * a + (1 - y p 0 ^ 2) * b - (y p 1 * y q 1 + y p 2 * y q 2 - y p 0 * y q 0) * o
      rw [e]; exact R.sub_mem (R.sub_mem R.one_mem (row p)) (row q)
  have mem : ∀ w i, y w i ∈ S := by
    intro w i
    by_cases hw : w = v
    · subst hw; rw [yv]
      fin_cases i
      · exact S.one_mem
      · exact S.zero_mem
      · exact S.zero_mem
    · fin_cases i
      · exact h0 w
      · exact (all ⟨w, hw⟩).1
      · exact (all ⟨w, hw⟩).2
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨p, q, rfl⟩
  rw [← hc]
  exact S.pow_mem (S.sum_mem fun i _ => S.mul_mem (mem p i) (mem q i)) 2

/-! ### Consequences, for any generating square roots -/

/-- A field between `L` and the field of all its square roots, generated over `L` by finitely many elements, has
degree a power of two. -/
theorem two_pow_of_roots {L F : Subfield ℝ} (h : L ≤ F) (hle : F ≤ (rootField L).toSubfield) {S : Set ℝ} (hS : S.Finite)
    (hF : F = Subfield.closure S) : ∃ m, L.relfinrank F = 2 ^ m := by
  have hle' : Subfield.extendScalars h ≤ rootField L := fun r hr => hle hr
  rw [relfinrank_restrict h hle']
  have SF : S ⊆ F := by rw [hF]; exact Subfield.subset_closure
  let T : Set (rootField L) := {r | (r : ℝ) ∈ S}
  have fT : T.Finite := hS.preimage Subtype.val_injective.injOn
  have e : IntermediateField.restrict hle' = IntermediateField.adjoin L T := by
    apply le_antisymm
    · intro r hr
      have hr' : (r : ℝ) ∈ F := (IntermediateField.mem_restrict hle' r).1 hr
      have le : F ≤ (IntermediateField.adjoin L T).toSubfield.map (rootField L).val.toRingHom := by
        rw [hF]
        refine Subfield.closure_le.2 fun s hs => ?_
        exact ⟨⟨s, hle (SF hs)⟩, IntermediateField.subset_adjoin L _ hs, rfl⟩
      obtain ⟨s, hs, e⟩ := le hr'
      rwa [← show s = r from Subtype.ext e]
    · refine IntermediateField.adjoin_le_iff.2 fun r hr => ?_
      exact (IntermediateField.mem_restrict hle' _).2 (SF hr)
  have : FiniteDimensional L (IntermediateField.restrict hle') := by
    rw [e]
    have := fT.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  exact finrank_two_pow (rootField_sq L) _

/-- **`F/R_v` is multiquadratic** if `G - v` is connected; any distinct rays, finite or not. -/
theorem row_multiquadratic (hx : Rays x) {v : V} (hG : ((orthGraph x).induce {w | w ≠ v}).Preconnected) :
    cosField x = Subfield.closure {r | r ∈ cosField x ∧ r ^ 2 ∈ rowField x v} :=
  closure_roots (rowField_le x v) (cosField_le_rowRoots hx hG)

theorem cosField_range (x : V → E) : cosField x = Subfield.closure (Set.range fun q : V × V => cosSq (x q.1) (x q.2)) := by
  refine congrArg Subfield.closure (Set.ext fun r => ?_)
  constructor
  · rintro ⟨p, q, rfl⟩; exact ⟨(p, q), rfl⟩
  · rintro ⟨q, rfl⟩; exact ⟨_, _, rfl⟩

theorem row_degree [Finite V] (hx : Rays x) {v : V} (hG : ((orthGraph x).induce {w | w ≠ v}).Preconnected) :
    ∃ m, (rowField x v).relfinrank (cosField x) = 2 ^ m :=
  two_pow_of_roots (rowField_le x v) (cosField_le_rowRoots hx hG) (Set.finite_range _) (cosField_range x)

/-- **The odd part of `[F : ℚ]` is in the degree of the row**: `[F : ℚ] = [R_v : ℚ] · 2^m`. -/
theorem row_finrank [Finite V] (hx : Rays x) {v : V} (hG : ((orthGraph x).induce {w | w ≠ v}).Preconnected) :
    ∃ m, Module.finrank ℚ (cosField x) = Module.finrank ℚ (rowField x v) * 2 ^ m := by
  obtain ⟨m, hm⟩ := row_degree hx hG
  letI : Algebra (rowField x v) (cosField x) := (Subfield.inclusion (rowField_le x v)).toAlgebra
  rw [relfinrank_incl (rowField_le x v)] at hm
  exact ⟨m, by rw [← hm]; exact (Module.finrank_mul_finrank ℚ (rowField x v) (cosField x)).symm⟩

/-- **If `[F : ℚ]` is finite and odd, the row of `v` generates `F`.** -/
theorem row_generates [Finite V] (hx : Rays x) {v : V} (hG : ((orthGraph x).induce {w | w ≠ v}).Preconnected)
    (h : Odd (Module.finrank ℚ (cosField x))) : rowField x v = cosField x := by
  obtain ⟨m, hm⟩ := row_degree hx hG
  letI : Algebra (rowField x v) (cosField x) := (Subfield.inclusion (rowField_le x v)).toAlgebra
  have e := Module.finrank_mul_finrank ℚ (rowField x v) (cosField x)
  rw [← relfinrank_incl (rowField_le x v), hm] at e
  rw [← e] at h
  have m0 : m = 0 := by
    by_contra n
    exact (Nat.not_odd_iff_even.2 ((even_two.pow_of_ne_zero n))) (Nat.odd_mul.1 h).2
  rw [m0, pow_zero] at hm
  exact le_antisymm (rowField_le x v) (Subfield.relfinrank_eq_one_iff.1 hm)

/-- In a rigid system every row with connected complement generates `F`. -/
theorem Rigid.row_generates [Finite V] (h : IsKS x) (hr : Rigid x) {v : V}
    (hG : ((orthGraph x).induce {w | w ≠ v}).Preconnected) : rowField x v = cosField x :=
  RealEmbeddings.row_generates ⟨h.ne_zero, h.not_parallel⟩ hG (hr.odd_degree h)

/-- **One rational row: `F` is a totally real number field**, generated by square roots of rational numbers. -/
theorem rational_row [Finite V] (hx : Rays x) {v : V} (hG : ((orthGraph x).induce {w | w ≠ v}).Preconnected)
    (hR : rowField x v = ⊥) : NumberField (cosField x) ∧ NumberField.IsTotallyReal (cosField x) ∧
      cosField x = Subfield.closure {r | r ∈ cosField x ∧ ∃ q : ℚ, r ^ 2 = q} := by
  have rat : ∀ r ∈ (⊥ : Subfield ℝ), ∃ q : ℚ, r = q := fun r hr => by
    have : (⊥ : Subfield ℝ) ≤ (algebraMap ℚ ℝ).fieldRange := bot_le
    obtain ⟨q, hq⟩ := this hr
    exact ⟨q, hq.symm⟩
  have mq := row_multiquadratic hx hG
  rw [hR] at mq
  have gen : cosField x = Subfield.closure {r | r ∈ cosField x ∧ ∃ q : ℚ, r ^ 2 = q} := by
    refine le_antisymm (mq.le.trans (Subfield.closure_mono fun r hr => ⟨hr.1, rat _ hr.2⟩))
      (Subfield.closure_le.2 fun r hr => hr.1)
  have alg : cosField x ≤ (algebraicClosure ℚ ℝ).toSubfield := by
    refine gen.le.trans (Subfield.closure_le.2 ?_)
    rintro r ⟨-, q, hq⟩
    refine mem_algebraicClosure_iff.2 (IsIntegral.of_pow two_pos ?_).isAlgebraic
    rw [hq]; exact isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := q)
  have nf : NumberField (cosField x) := by
    let S := Set.range fun q : V × V => cosSq (x q.1) (x q.2)
    haveI : Finite S := (Set.finite_range _).to_subtype
    haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) := IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨q, rfl⟩; exact (mem_algebraicClosure_iff.1 (alg (cosSq_mem x q.1 q.2))).isIntegral)
    have le : cosField x ≤ (IntermediateField.adjoin ℚ S).toSubfield := Subfield.closure_le.2 (by
      rintro _ ⟨v, w, rfl⟩; exact IntermediateField.subset_adjoin ℚ S ⟨(v, w), rfl⟩)
    have : FiniteDimensional ℚ (cosField x) := FiniteDimensional.of_injective
      ((Subfield.inclusion le).toRatAlgHom.toLinearMap : cosField x →ₗ[ℚ] IntermediateField.adjoin ℚ S)
      (Subfield.inclusion le).injective
    exact { to_charZero := inferInstance, to_finiteDimensional := this }
  refine ⟨nf, ⟨fun w => ?_⟩, gen⟩
  · rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    set φ := w.embedding
    have le : cosField x ≤ (RingHom.eqLocusField (NumberField.ComplexEmbedding.conjugate φ) φ).map (cosField x).subtype := by
      refine gen.le.trans (Subfield.closure_le.2 ?_)
      rintro r ⟨hr, q, hq⟩
      refine ⟨⟨r, hr⟩, ?_, rfl⟩
      show (starRingEnd ℂ) (φ ⟨r, hr⟩) = φ ⟨r, hr⟩
      have e : (⟨r, hr⟩ : cosField x) ^ 2 = (q : cosField x) := Subtype.ext (by simp [hq])
      have s := congrArg φ e
      rw [map_pow, map_ratCast] at s
      have q0 : (0 : ℝ) ≤ q := by rw [← hq]; exact sq_nonneg r
      have s2 : (φ ⟨r, hr⟩) ^ 2 = ((√(q : ℝ) : ℝ) : ℂ) ^ 2 := by
        rw [s, ← Complex.ofReal_pow, Real.sq_sqrt q0]; simp
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 s2 with h | h <;> rw [h] <;> simp
    ext a
    obtain ⟨c, hc, e⟩ := le a.2
    have : c = a := Subtype.ext e
    rw [← this]; exact hc

/-- **A rational row, connected `G - v` and a unique labelled placement: whole-number coordinates after a
rotation.** -/
theorem Rigid.integer_of_rational_row [Finite V] (h : IsKS x) (hr : Rigid x) {v : V}
    (hG : ((orthGraph x).induce {w | w ≠ v}).Preconnected) (hR : rowField x v = ⊥) :
    ∃ z : V → Fin 3 → ℤ, Fields.IntegerCoordinates x z := by
  refine (hr.integer_coordinates h fun c hc z hz => ?_).2
  have e := hr.row_generates h hG
  rw [← e, hR] at hc
  have : (⊥ : Subfield ℝ) ≤ (algebraMap ℚ ℝ).fieldRange := bot_le
  obtain ⟨q, rfl⟩ := this hc
  have m : minpoly ℚ ((algebraMap ℚ ℝ) q) = Polynomial.X - Polynomial.C q := minpoly.eq_X_sub_C ℝ q
  rw [m] at hz
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hz
  rw [hz]; simp

end RealEmbeddings
