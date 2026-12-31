import RealEmbeddings.Row
import OneSide.Count

/-! # The angles in one plane determine the field up to square roots (049e, section 3) -/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField CriticalFields LocalAngles BowTies OneSide OneCut

namespace RealEmbeddings

variable {V : Type} {x : V → E}

/-! ### Adjoining finitely many square roots -/

/-- `n` square roots of elements of `L` give a degree `2^m` with `m ≤ n`. -/
theorem roots_degree {L F : Subfield ℝ} (h : L ≤ F) {T : Set ℝ} (hT : T.Finite) (sq : ∀ t ∈ T, t ^ 2 ∈ L)
    (hF : F = Subfield.closure (L ∪ T)) : ∃ m ≤ T.ncard, L.relfinrank F = 2 ^ m := by
  classical
  have LR : ∀ r ∈ L, r ∈ (rootField L).toSubfield := fun r hr => (rootField L).algebraMap_mem ⟨r, hr⟩
  have hle : F ≤ (rootField L).toSubfield := by
    rw [hF]
    refine Subfield.closure_le.2 ?_
    rintro r (hr | hr)
    exacts [LR r hr, root_mem (sq r hr)]
  have hle' : Subfield.extendScalars h ≤ rootField L := fun r hr => hle hr
  rw [relfinrank_restrict h hle']
  have TF : T ⊆ F := by rw [hF]; exact Set.subset_union_right.trans Subfield.subset_closure
  let T' : Set (rootField L) := {r | (r : ℝ) ∈ T}
  have fT : T'.Finite := hT.preimage Subtype.val_injective.injOn
  have e : IntermediateField.restrict hle' = IntermediateField.adjoin L T' := by
    apply le_antisymm
    · intro r hr
      have hr' : (r : ℝ) ∈ F := (IntermediateField.mem_restrict hle' r).1 hr
      have le : F ≤ (IntermediateField.adjoin L T').toSubfield.map (rootField L).val.toRingHom := by
        rw [hF]
        refine Subfield.closure_le.2 ?_
        rintro s (hs | hs)
        · exact ⟨algebraMap L _ ⟨s, hs⟩, (IntermediateField.adjoin L T').algebraMap_mem _, rfl⟩
        · exact ⟨⟨s, hle (TF hs)⟩, IntermediateField.subset_adjoin L _ hs, rfl⟩
      obtain ⟨s, hs, e⟩ := le hr'
      rwa [← show s = r from Subtype.ext e]
    · refine IntermediateField.adjoin_le_iff.2 fun r hr => ?_
      exact (IntermediateField.mem_restrict hle' _).2 (TF hr)
  have : FiniteDimensional L (IntermediateField.restrict hle') := by
    rw [e]
    have := fT.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  obtain ⟨m, hm⟩ := finrank_two_pow (rootField_sq L) (IntermediateField.restrict hle')
  refine ⟨m, ?_, hm⟩
  haveI := fT.to_subtype
  have bound := (finrank_le_of_sep (X := T' → Bool) (IntermediateField.restrict hle')
    (fun g t => decide (g t.1 = t.1)) (by
      intro g k hgk a ha
      rw [e] at ha
      have sg : ∀ (g : rootField L ≃ₐ[L] rootField L), ∀ t ∈ T', g t = t ∨ g t = -t := fun g t ht => by
        have h1 : t ^ 2 = algebraMap L _ ⟨(t : ℝ) ^ 2, sq _ ht⟩ := Subtype.ext rfl
        have h2 : g t ^ 2 = t ^ 2 := by rw [← map_pow, h1, AlgEquiv.commutes]
        exact sq_eq_sq_iff_eq_or_eq_neg.1 h2
      induction ha using IntermediateField.adjoin_induction with
      | mem t ht =>
        have := congrFun hgk ⟨t, ht⟩
        simp only [decide_eq_decide] at this
        rcases sg g t ht with h1 | h1
        · rw [h1, this.1 h1]
        · rcases sg k t ht with h2 | h2
          · rw [h2, this.2 h2]
          · rw [h1, h2]
      | algebraMap r => rw [AlgEquiv.commutes, AlgEquiv.commutes]
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
      | inv a _ ha => rw [map_inv₀, map_inv₀, ha]
      | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb])).2
  rw [hm] at bound
  have c1 : Nat.card (T' → Bool) = 2 ^ Nat.card T' := by rw [Nat.card_fun]; simp
  have c2 : Nat.card T' ≤ T.ncard := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective T' (Subtype.val_injective), ← Nat.card_coe_set_eq]
    haveI := hT.to_subtype
    exact Nat.card_mono hT (by rintro _ ⟨t, ht, rfl⟩; exact ht)
  rw [c1] at bound
  exact ((Nat.pow_le_pow_iff_right (by norm_num)).1 bound).trans c2

/-! ### What is used of the system -/

/-- What the argument needs at `v`: three rays at right angles to `v`, two of them at a right angle, and a triangle in
each component of the active rays. -/
structure Above (x : V → E) (v : V) : Prop where
  ks : IsKS x
  base : ∃ a b c, Orth x v a ∧ Orth x v b ∧ Orth x a b ∧ Orth x v c ∧ c ≠ a ∧ c ≠ b
  tri : ∀ K : (outside x v).ConnectedComponent, HasTriangle x (part K)

/-- Every ray of a ray-critical system has these properties. -/
theorem above_of_critical [Fintype V] (h : RayCritical x) (v : V) : Above x v := by
  have cr : Critical (orthGraph x) := ⟨h.ks.uncol, h.needed⟩
  obtain ⟨a, b, va, vb, ab⟩ := cr.in_triangle v
  obtain ⟨c, vc, ca, cb⟩ := cr.third va vb ab
  exact ⟨h.ks, ⟨a, b, c, va.2, vb.2, ab.2, vc.2, ca, cb⟩, component_triangle h⟩

theorem planeField_le (hx : IsKS x) (v : V) : planeField x v ≤ cosField x := by
  obtain ⟨l, hl, hF⟩ := scaled hx
  set F := cosField x
  have vv : ⟪x v, x v⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (hx.ne_zero v)
  let J : V → V → ℝ := fun p q => l p * l q * ⟪proj (x v) (x p), proj (x v) (x q)⟫_ℝ
  have JF : ∀ p q, J p q ∈ F := fun p q => by
    have e : J p q = l p * l q * ⟪x p, x q⟫_ℝ - (l v * l p * ⟪x v, x p⟫_ℝ) * (l v * l q * ⟪x v, x q⟫_ℝ) /
        (l v * l v * ⟪x v, x v⟫_ℝ) := by
      have := hl v
      simp only [J, proj, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (x v) (x p)]
      field_simp
      ring
    rw [e]
    exact F.sub_mem (hF _ _) (F.div_mem (F.mul_mem (hF _ _) (hF _ _)) (hF _ _))
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨p, q, -, -, rfl⟩
  have e : cosSq (proj (x v) (x p)) (proj (x v) (x q)) = J p q ^ 2 / (J p p * J q q) := by
    have := hl p; have := hl q
    simp only [cosSq, J, ← real_inner_self_eq_norm_sq]
    rw [show (l p * l q * ⟪proj (x v) (x p), proj (x v) (x q)⟫_ℝ) ^ 2 =
      (l p ^ 2 * l q ^ 2) * ⟪proj (x v) (x p), proj (x v) (x q)⟫_ℝ ^ 2 by ring,
      show l p * l p * ⟪proj (x v) (x p), proj (x v) (x p)⟫_ℝ * (l q * l q * ⟪proj (x v) (x q), proj (x v) (x q)⟫_ℝ) =
      (l p ^ 2 * l q ^ 2) * (⟪proj (x v) (x p), proj (x v) (x p)⟫_ℝ * ⟪proj (x v) (x q), proj (x v) (x q)⟫_ℝ) by ring,
      mul_div_mul_left _ _ (by positivity)]
  rw [e]
  exact F.div_mem (F.pow_mem (JF _ _) 2) (F.mul_mem (JF _ _) (JF _ _))

/-! ### Heights -/

/-- Planar representatives with mutual inner products `Z` in `P_v`, and the heights `H` above them. -/
structure Heights (x : V → E) (v : V) (Z : V → V → ℝ) (H : V → ℝ) : Prop where
  plane : ∀ p q, p ≠ v → q ≠ v → Z p q ∈ planeField x v
  pos : ∀ p, p ≠ v → 0 < Z p p
  cos : ∀ p q, p ≠ v → q ≠ v → cosSq (x p) (x q) = (H p * H q + Z p q) ^ 2 / ((H p ^ 2 + Z p p) * (H q ^ 2 + Z q q))
  orth : ∀ p q, p ≠ v → q ≠ v → Orth x p q → H p * H q = -Z p q
  row : ∀ p, p ≠ v → cosSq (x v) (x p) = H p ^ 2 / (H p ^ 2 + Z p p)
  above : ∀ p, p ≠ v → (H p ≠ 0 ↔ p ∈ active x v)
  span : ∀ a p q r, a ≠ v → p ∈ active x v → q ∈ active x v → r ∈ active x v → Orth x p q → Orth x q r → Orth x p r →
    Z a p ≠ 0 ∨ Z a q ≠ 0 ∨ Z a r ≠ 0

theorem exists_heights {v : V} (hx : Above x v) : ∃ Z H, Heights x v Z H := by
  obtain ⟨a, b, c, va, vb, ab, vc, ca, cb⟩ := hx.base
  have h0 := hx.ks.ne_zero
  have hp := hx.ks.not_parallel
  have he : IsAxes ![x v, x a, x b] := ⟨fun i => by fin_cases i <;> exact h0 _, fun i j hij => by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | (rw [real_inner_comm]; assumption)⟩
  set e := ![x v, x a, x b] with hedef
  let h : V → ℝ := fun w => coord e (x w) 0
  let A : V → ℝ := fun w => coord e (x w) 1
  let B : V → ℝ := fun w => coord e (x w) 2
  let N : V → ℝ := fun w => A w ^ 2 + B w ^ 2
  have nv : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 (h0 v)
  have hv0 : h v = ‖x v‖ := (coord_axis he 0 0).trans (if_pos (by decide))
  have hv1 : A v = 0 := (coord_axis he 0 1).trans (if_neg (by decide))
  have hv2 : B v = 0 := (coord_axis he 0 2).trans (if_neg (by decide))
  have inn : ∀ p q, ⟪x p, x q⟫_ℝ = h p * h q + A p * A q + B p * B q := fun p q => by
    rw [he.inner, Fin.sum_univ_three]
  have act : ∀ p, h p = 0 ↔ Orth x v p := fun p => by
    unfold Orth
    rw [inn, hv0, hv1, hv2]; simp [nv]
  have Npos : ∀ p, p ≠ v → 0 < N p := fun p hpv => by
    rcases (add_nonneg (sq_nonneg (A p)) (sq_nonneg (B p))).lt_or_eq with g | g
    · exact g
    · exfalso
      have a0 : A p = 0 := by nlinarith [sq_nonneg (A p), sq_nonneg (B p)]
      have b0 : B p = 0 := by nlinarith [sq_nonneg (A p), sq_nonneg (B p)]
      have cr := coord_cross he (h0 v) (hp v p hpv.symm)
      apply cr
      ext i
      fin_cases i <;> simp [cross_apply, show coord e (x p) 1 = 0 from a0, show coord e (x p) 2 = 0 from b0,
        show coord e (x v) 1 = 0 from hv1, show coord e (x v) 2 = 0 from hv2]
  -- the cosines in the plane
  have pc : ∀ p, coord e (proj (x v) (x p)) = ![0, A p, B p] := fun p => by
    have e1 : ⟪x v, x p⟫_ℝ / ⟪x v, x v⟫_ℝ = h p / ‖x v‖ := by
      rw [inn, inn, hv0, hv1, hv2]; field_simp; ring
    rw [proj, coord_sub, coord_smul, e1]
    ext i
    fin_cases i
    · show h p - h p / ‖x v‖ * h v = 0
      rw [hv0]; field_simp; ring
    · show A p - h p / ‖x v‖ * A v = A p
      rw [hv1]; ring
    · show B p - h p / ‖x v‖ * B v = B p
      rw [hv2]; ring
  have cP : ∀ p q, p ≠ v → q ≠ v → (A p * A q + B p * B q) ^ 2 / (N p * N q) ∈ planeField x v := fun p q hp hq => by
    have : cosSq (proj (x v) (x p)) (proj (x v) (x q)) = (A p * A q + B p * B q) ^ 2 / (N p * N q) := by
      rw [cosSq_coord he, pc, pc]
      simp only [cs, dotProduct, Fin.sum_univ_three, N, sq]
      simp
    rw [← this]; exact Subfield.subset_closure ⟨p, q, hp, hq, rfl⟩
  have irr := fun w => orth_irr hx.ks.isRays w
  have av : a ≠ v := fun e => irr v (by rw [e] at va; exact va)
  have bv : b ≠ v := fun e => irr v (by rw [e] at vb; exact vb)
  have cv : c ≠ v := fun e => irr v (by rw [e] at vc; exact vc)
  set P := planeField x v
  have a1 : A a ≠ 0 := by rw [show A a = ‖x a‖ from (coord_axis he 1 1).trans (if_pos rfl)]; exact norm_ne_zero_iff.2 (h0 a)
  have a2 : B a = 0 := (coord_axis he 1 2).trans (if_neg (by decide))
  have b1 : A b = 0 := (coord_axis he 2 1).trans (if_neg (by decide))
  have b2 : B b ≠ 0 := by rw [show B b = ‖x b‖ from (coord_axis he 2 2).trans (if_pos rfl)]; exact norm_ne_zero_iff.2 (h0 b)
  have fA : ∀ p, p ≠ v → A p ^ 2 / N p ∈ P := fun p hp => by
    have := cP p a hp av
    have n := (Npos p hp).ne'
    rwa [show (A p * A a + B p * B a) ^ 2 / (N p * N a) = A p ^ 2 / N p by
      simp only [show N a = A a ^ 2 by simp only [N, a2]; ring, a2]; field_simp; ring] at this
  have fB : ∀ p, p ≠ v → B p ^ 2 / N p ∈ P := fun p hp => by
    have := cP p b hp bv
    have n := (Npos p hp).ne'
    rwa [show (A p * A b + B p * B b) ^ 2 / (N p * N b) = B p ^ 2 / N p by
      simp only [show N b = B b ^ 2 by simp only [N, b1]; ring, b1]; field_simp; ring] at this
  -- the third horizontal ray is on neither axis
  have hc0 : h c = 0 := (act c).2 vc
  have c1 : A c ≠ 0 := fun g => by
    apply hp b c cb.symm (B c / B b)
    have := coord_cross he (h0 b) (hp b c cb.symm)
    exfalso; apply this
    have hb0 : h b = 0 := (act b).2 vb
    ext i
    fin_cases i <;> simp [cross_apply, show coord e (x c) 1 = 0 from g, show coord e (x c) 0 = 0 from hc0,
        show coord e (x b) 1 = 0 from b1, show coord e (x b) 0 = 0 from hb0]
  have c2 : B c ≠ 0 := fun g => by
    have := coord_cross he (h0 a) (hp a c ca.symm)
    apply this
    have ha0 : h a = 0 := (act a).2 va
    ext i
    fin_cases i <;> simp [cross_apply, show coord e (x c) 2 = 0 from g, show coord e (x c) 0 = 0 from hc0,
        show coord e (x a) 2 = 0 from a2, show coord e (x a) 0 = 0 from ha0]
  have nc := (Npos c cv).ne'
  let τ := B c / A c
  have τ0 : τ ≠ 0 := div_ne_zero c2 c1
  have τ2 : τ ^ 2 ∈ P := by
    rw [show τ ^ 2 = B c ^ 2 / N c / (A c ^ 2 / N c) by simp only [τ]; field_simp]
    exact P.div_mem (fB c cv) (fA c cv)
  have two : (2 : ℝ) ∈ P := ofNat_mem P 2
  have fC : ∀ p, p ≠ v → A p * B p * (A c * B c) / (N p * N c) ∈ P := fun p hp => by
    have n := (Npos p hp).ne'
    rw [show A p * B p * (A c * B c) / (N p * N c) = ((A p * A c + B p * B c) ^ 2 / (N p * N c) -
      A p ^ 2 / N p * (A c ^ 2 / N c) - B p ^ 2 / N p * (B c ^ 2 / N c)) / 2 by field_simp; ring]
    exact P.div_mem (P.sub_mem (P.sub_mem (cP p c hp cv) (P.mul_mem (fA p hp) (fA c cv))) (P.mul_mem (fB p hp) (fB c cv))) two
  -- the scale
  have sc : ∀ p, ∃ m : ℝ, p ≠ v → m ≠ 0 ∧ m * A p ∈ P ∧ m * B p * τ ∈ P := fun p => by
    by_cases hp : p = v
    · exact ⟨0, fun g => absurd hp g⟩
    by_cases g : A p = 0
    · have : B p ≠ 0 := fun g' => (Npos p hp).ne' (by simp [N, g, g'])
      refine ⟨τ / B p, fun _ => ⟨div_ne_zero τ0 this, by rw [g, mul_zero]; exact P.zero_mem, ?_⟩⟩
      rwa [div_mul_cancel₀ _ this, ← sq]
    · refine ⟨1 / A p, fun _ => ⟨one_div_ne_zero g, by rw [one_div_mul_cancel g]; exact P.one_mem, ?_⟩⟩
      have n := (Npos p hp).ne'
      rw [show 1 / A p * B p * τ = A p * B p * (A c * B c) / (N p * N c) / (A p ^ 2 / N p * (A c ^ 2 / N c)) by
        simp only [τ]; field_simp]
      exact P.div_mem (fC p hp) (P.mul_mem (fA p hp) (fA c cv))
  choose m hm using sc
  refine ⟨fun p q => m p * m q * (A p * A q + B p * B q), fun p => m p * h p, ?_⟩
  have orth : ∀ p q, Orth x p q → h p * h q = -(A p * A q + B p * B q) := fun p q o => by
    have := inn p q; rw [show ⟪x p, x q⟫_ℝ = 0 from o] at this; linarith
  constructor
  · intro p q hp hq
    obtain ⟨-, p1, p2⟩ := hm p hp
    obtain ⟨-, q1, q2⟩ := hm q hq
    show m p * m q * (A p * A q + B p * B q) ∈ P
    rw [show m p * m q * (A p * A q + B p * B q) = m p * A p * (m q * A q) + m p * B p * τ * (m q * B q * τ) / τ ^ 2 by
      field_simp]
    exact P.add_mem (P.mul_mem p1 q1) (P.div_mem (P.mul_mem p2 q2) τ2)
  · intro p hp
    have := Npos p hp
    have m0 := (hm p hp).1
    show 0 < m p * m p * (A p * A p + B p * B p)
    have : 0 < m p * m p := mul_self_pos.2 m0
    have : A p * A p + B p * B p = N p := by simp only [N]; ring
    rw [this]; positivity
  · intro p q hp hq
    have m1 := (hm p hp).1; have m2 := (hm q hq).1
    rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inn, inn, inn]
    show _ = (m p * h p * (m q * h q) + m p * m q * (A p * A q + B p * B q)) ^ 2 /
      (((m p * h p) ^ 2 + m p * m p * (A p * A p + B p * B p)) * ((m q * h q) ^ 2 + m q * m q * (A q * A q + B q * B q)))
    rw [show (m p * h p * (m q * h q) + m p * m q * (A p * A q + B p * B q)) ^ 2 =
      (m p ^ 2 * m q ^ 2) * (h p * h q + A p * A q + B p * B q) ^ 2 by ring,
      show ((m p * h p) ^ 2 + m p * m p * (A p * A p + B p * B p)) * ((m q * h q) ^ 2 + m q * m q * (A q * A q + B q * B q)) =
      (m p ^ 2 * m q ^ 2) * ((h p * h p + A p * A p + B p * B p) * (h q * h q + A q * A q + B q * B q)) by ring,
      mul_div_mul_left _ _ (by positivity)]
  · intro p q _ _ o
    show m p * h p * (m q * h q) = -(m p * m q * (A p * A q + B p * B q))
    linear_combination m p * m q * orth p q o
  · intro p hp
    have m1 := (hm p hp).1
    rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inn, inn, inn, hv0, hv1, hv2]
    show _ = (m p * h p) ^ 2 / ((m p * h p) ^ 2 + m p * m p * (A p * A p + B p * B p))
    rw [show (m p * h p) ^ 2 + m p * m p * (A p * A p + B p * B p) = m p ^ 2 * (h p * h p + A p * A p + B p * B p) by ring,
      mul_pow, mul_div_mul_left _ _ (by positivity)]
    rw [show (‖x v‖ * h p + 0 * A p + 0 * B p) ^ 2 = ‖x v‖ ^ 2 * h p ^ 2 by ring,
      show (‖x v‖ * ‖x v‖ + 0 * 0 + 0 * 0) * (h p * h p + A p * A p + B p * B p) =
        ‖x v‖ ^ 2 * (h p * h p + A p * A p + B p * B p) by ring, mul_div_mul_left _ _ (by positivity)]
  · intro p hp
    have m1 := (hm p hp).1
    show m p * h p ≠ 0 ↔ _
    rw [mul_ne_zero_iff, and_iff_right m1, ne_eq, act]
    exact ⟨fun g => ⟨hp, g⟩, fun g => g.2⟩
  · intro a' p q r ha' p1 q1 r1 pq qr pr
    by_contra hn
    push Not at hn
    obtain ⟨z1, z2, z3⟩ := hn
    have m0 := (hm a' ha').1
    have red : ∀ w, w ∈ active x v → m a' * m w * (A a' * A w + B a' * B w) = 0 → A a' * A w + B a' * B w = 0 :=
      fun w hw g => (mul_eq_zero.1 g).resolve_left (mul_ne_zero m0 (hm w hw.1).1)
    have y1 := red p p1 z1; have y2 := red q q1 z2; have y3 := red r r1 z3
    have n := Npos a' ha'
    have o1 := orth p q pq; have o2 := orth q r qr; have o3 := orth p r pr
    have hp0 : h p ≠ 0 := fun g => p1.2 ((act p).1 g)
    have hq0 : h q ≠ 0 := fun g => q1.2 ((act q).1 g)
    have hr0 : h r ≠ 0 := fun g => r1.2 ((act r).1 g)
    let s : V → ℝ := fun w => A a' * B w - B a' * A w
    have key : ∀ w w', A a' * A w + B a' * B w = 0 → A a' * A w' + B a' * B w' = 0 →
        s w * s w' = N a' * (A w * A w' + B w * B w') := fun w w' g g' => by
      simp only [s, N]; linear_combination -(A a' * A w' + B a' * B w') * g
    have k1 := key p q y1 y2; have k2 := key q r y2 y3; have k3 := key p r y1 y3
    have t1 : s p * s q = -(N a' * (h p * h q)) := by rw [k1, o1]; ring
    have t2 : s q * s r = -(N a' * (h q * h r)) := by rw [k2, o2]; ring
    have t3 : s p * s r = -(N a' * (h p * h r)) := by rw [k3, o3]; ring
    have e1 : (s p * s q * s r) ^ 2 = -(N a' ^ 3 * (h p * h q * h r) ^ 2) := by
      calc (s p * s q * s r) ^ 2 = (s p * s q) * (s q * s r) * (s p * s r) := by ring
        _ = _ := by rw [t1, t2, t3]; ring
    have : 0 < N a' ^ 3 * (h p * h q * h r) ^ 2 := by positivity
    linarith [sq_nonneg (s p * s q * s r)]

section
variable {v : V} {Z : V → V → ℝ} {H : V → ℝ}

/-- Inside a component all products of two heights are in `P_v`. -/
theorem Heights.component (h : Heights x v Z H) (hx : Above x v) (K : (outside x v).ConnectedComponent) :
    ∀ a ∈ part K, ∀ b ∈ part K, H a * H b ∈ planeField x v := by
  set P := planeField x v
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac⟩ := hx.tri K
  have hr := hx.ks.isRays
  have act : ∀ {w}, w ∈ part K → w ∈ active x v := fun hw => (mem_part.1 hw).1
  have ne : ∀ {w}, w ∈ active x v → H w ≠ 0 := fun hw => (h.above _ hw.1).2 hw
  have edge : ∀ p q, p ∈ active x v → q ∈ active x v → Orth x p q → H p * H q ∈ P := fun p q hp hq o => by
    rw [h.orth p q hp.1 hq.1 o]; exact P.neg_mem (h.plane p q hp.1 hq.1)
  have a2 : H a * H a ∈ P := by
    have := ne (act hb); have := ne (act hc)
    rw [show H a * H a = H a * H b * (H a * H c) / (H b * H c) by field_simp]
    exact P.div_mem (P.mul_mem (edge a b (act ha) (act hb) ab) (edge a c (act ha) (act hc) ac)) (edge b c (act hb) (act hc) bc)
  have all : ∀ w : active x v, (outside x v).Reachable ⟨a, act ha⟩ w → H a * H w ∈ P := by
    intro w hw
    have rch := (SimpleGraph.reachable_iff_reflTransGen _ _).1 hw
    induction rch with
    | refl => exact a2
    | @tail p q r pq ih =>
      have ih := ih ((SimpleGraph.reachable_iff_reflTransGen _ _).2 r)
      have := ne p.2
      have a0 := ne (act ha)
      have o : Orth x p q := (outside_adj hr).1 pq
      rw [show H a * H q = H a * H a * (H p * H q) / (H a * H p) by field_simp]
      exact P.div_mem (P.mul_mem a2 (edge p q p.2 q.2 o)) ih
  have toK : ∀ w ∈ part K, H a * H w ∈ P := fun w hw => by
    obtain ⟨h1, e1⟩ := mem_part.1 hw
    obtain ⟨h2, e2⟩ := mem_part.1 ha
    exact all ⟨w, h1⟩ (SimpleGraph.ConnectedComponent.eq.1 (e2.trans e1.symm))
  intro p hp q hq
  have a0 := ne (act ha)
  rw [show H p * H q = H a * H p * (H a * H q) / (H a * H a) by field_simp]
  exact P.div_mem (P.mul_mem (toK p hp) (toK q hq)) a2

theorem Heights.sq_mem (h : Heights x v Z H) (hx : Above x v) (p : V) (hp : p ≠ v) : H p ^ 2 ∈ planeField x v := by
  by_cases g : H p = 0
  · rw [g, zero_pow two_ne_zero]; exact zero_mem _
  · have hp' := (h.above p hp).1 g
    rw [sq]
    exact h.component hx ((outside x v).connectedComponentMk ⟨p, hp'⟩) p (mem_part.2 ⟨hp', rfl⟩) p (mem_part.2 ⟨hp', rfl⟩)

/-- All products of two heights are in `F`. -/
theorem Heights.prod_mem (h : Heights x v Z H) (hx : Above x v) (a b : V) (ha : a ≠ v) (hb : b ∈ active x v) :
    H a * H b ∈ cosField x := by
  set F := cosField x
  have PF : planeField x v ≤ F := planeField_le hx.ks v
  let K := (outside x v).connectedComponentMk ⟨b, hb⟩
  have bK : b ∈ part K := mem_part.2 ⟨hb, rfl⟩
  have act : ∀ {w}, w ∈ part K → w ∈ active x v := fun hw => (mem_part.1 hw).1
  have two : (2 : ℝ) ∈ F := ofNat_mem F 2
  have key : ∀ y ∈ part K, Z a y ≠ 0 → H a * H b ∈ F := fun y hy n => by
    have yv := (act hy).1
    have y0 := (h.above y yv).2 (act hy)
    have p1 := h.pos a ha; have p2 := h.pos y yv
    have m : ((H a ^ 2 + Z a a) * (H y ^ 2 + Z y y)) ∈ F := F.mul_mem
      (F.add_mem (PF (h.sq_mem hx a ha)) (PF (h.plane a a ha ha))) (F.add_mem (PF (h.sq_mem hx y yv)) (PF (h.plane y y yv yv)))
    have e : (H a * H y + Z a y) ^ 2 = cosSq (x a) (x y) * ((H a ^ 2 + Z a a) * (H y ^ 2 + Z y y)) := by
      rw [h.cos a y ha yv]; field_simp
    have e2 : H a * H y = (cosSq (x a) (x y) * ((H a ^ 2 + Z a a) * (H y ^ 2 + Z y y)) - H a ^ 2 * H y ^ 2 - Z a y ^ 2) /
        (2 * Z a y) := by
      rw [← e]; field_simp; ring
    have ay : H a * H y ∈ F := by
      rw [e2]
      exact F.div_mem (F.sub_mem (F.sub_mem (F.mul_mem (cosSq_mem x a y) m)
        (F.mul_mem (PF (h.sq_mem hx a ha)) (PF (h.sq_mem hx y yv)))) (F.pow_mem (PF (h.plane a y ha yv)) 2))
        (F.mul_mem two (PF (h.plane a y ha yv)))
    rw [show H a * H b = H a * H y * (H y * H b) / H y ^ 2 by field_simp]
    exact F.div_mem (F.mul_mem ay (PF (h.component hx K y hy b bK))) (PF (h.sq_mem hx y yv))
  obtain ⟨p, hp, q, hq, r, hr, pq, qr, pr⟩ := hx.tri K
  rcases h.span a p q r ha (act hp) (act hq) (act hr) pq qr pr with n | n | n
  exacts [key p hp n, key q hq n, key r hr n]

end

/-- **`R_v ≤ P_v`.** -/
theorem rowField_le_plane {v : V} (hx : Above x v) : rowField x v ≤ planeField x v := by
  obtain ⟨Z, H, h⟩ := exists_heights hx
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨w, rfl⟩
  by_cases hw : w = v
  · have n : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ks.ne_zero v)
    rw [hw, cosSq, real_inner_self_eq_norm_sq, show (‖x v‖ ^ 2) ^ 2 / (‖x v‖ ^ 2 * ‖x v‖ ^ 2) = 1 by field_simp]
    exact one_mem _
  · rw [h.row w hw]
    exact div_mem (h.sq_mem hx w hw) (add_mem (h.sq_mem hx w hw) (h.plane w w hw hw))

/-- **(3)**: `F` is generated over `P_v` by the products of the height of one ray in a fixed component with the height
of one ray in each other component.  The squares of these products are in `P_v`. -/
theorem plane_generators {v : V} (hx : Above x v) {Z : V → V → ℝ} {H : V → ℝ} (h : Heights x v Z H)
    (r : (outside x v).ConnectedComponent → V) (hr : ∀ K, r K ∈ part K) (K₀ : (outside x v).ConnectedComponent) :
    cosField x = Subfield.closure (planeField x v ∪ (fun K => H (r K₀) * H (r K)) '' {K₀}ᶜ) ∧
      ∀ K, (H (r K₀) * H (r K)) ^ 2 ∈ planeField x v := by
  have act : ∀ {K w}, w ∈ part K → w ∈ active x v := fun hw => (mem_part.1 hw).1
  refine ⟨?_, fun K => by
    rw [mul_pow]; exact mul_mem (h.sq_mem hx _ (act (hr _)).1) (h.sq_mem hx _ (act (hr _)).1)⟩
  set T := (fun K => H (r K₀) * H (r K)) '' {K₀}ᶜ
  set C := Subfield.closure ((planeField x v : Set ℝ) ∪ T) with hC
  have PC : planeField x v ≤ C := fun s hs => Subfield.subset_closure (Or.inl hs)
  apply le_antisymm
  · have base : ∀ K, H (r K₀) * H (r K) ∈ C := fun K => by
      by_cases e : K = K₀
      · subst e; exact PC (h.component hx K _ (hr K) _ (hr K))
      · exact Subfield.subset_closure (Or.inr ⟨K, e, rfl⟩)
    have ne : ∀ K, H (r K) ≠ 0 := fun K => (h.above _ (act (hr K)).1).2 (act (hr K))
    have one : ∀ w, w ≠ v → H (r K₀) * H w ∈ C := fun w hw => by
      by_cases g : H w = 0
      · rw [g, mul_zero]; exact zero_mem _
      · have hw' := (h.above w hw).1 g
        let K := (outside x v).connectedComponentMk ⟨w, hw'⟩
        have n := ne K
        rw [show H (r K₀) * H w = H (r K₀) * H (r K) * (H (r K) * H w) / H (r K) ^ 2 by field_simp]
        exact div_mem (mul_mem (base K) (PC (h.component hx K _ (hr K) _ (mem_part.2 ⟨hw', rfl⟩))))
          (PC (h.sq_mem hx _ (act (hr K)).1))
    have all : ∀ p q, p ≠ v → q ≠ v → H p * H q ∈ C := fun p q hp hq => by
      have n := ne K₀
      rw [show H p * H q = H (r K₀) * H p * (H (r K₀) * H q) / H (r K₀) ^ 2 by field_simp]
      exact div_mem (mul_mem (one p hp) (one q hq)) (PC (h.sq_mem hx _ (act (hr K₀)).1))
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨p, q, rfl⟩
    by_cases hp : p = v
    · rw [hp]; exact PC (rowField_le_plane hx (Subfield.subset_closure ⟨q, rfl⟩))
    by_cases hq : q = v
    · rw [hq, show cosSq (x p) (x v) = cosSq (x v) (x p) by unfold cosSq; rw [real_inner_comm]; ring]
      exact PC (rowField_le_plane hx (Subfield.subset_closure ⟨p, rfl⟩))
    rw [h.cos p q hp hq]
    have s := fun w (hw : w ≠ v) => C.add_mem (PC (h.sq_mem hx w hw)) (PC (h.plane w w hw hw))
    exact C.div_mem (C.pow_mem (C.add_mem (all p q hp hq) (PC (h.plane p q hp hq))) 2) (C.mul_mem (s p hp) (s q hq))
  · refine Subfield.closure_le.2 ?_
    rintro s (hs | ⟨K, -, rfl⟩)
    · exact planeField_le hx.ks v hs
    · exact h.prod_mem hx _ _ (act (hr _)).1 (act (hr _))

/-- There is an active ray. -/
theorem Above.exists_active {v : V} (hx : Above x v) : ∃ u, u ∈ active x v := by
  obtain ⟨a, b, c, va, vb, ab, -⟩ := hx.base
  have ax : IsAxes ![x v, x a, x b] := ⟨fun i => by fin_cases i <;> exact hx.ks.ne_zero _, fun i j hij => by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | (rw [real_inner_comm]; assumption)⟩
  obtain ⟨u, hu⟩ := exists_interior hx.ks ax
  refine ⟨u, fun e => hu 1 ?_, fun o => hu 0 ?_⟩
  · rw [e]; show ⟪x v, x a⟫_ℝ / _ = 0; rw [show ⟪x v, x a⟫_ℝ = 0 from va, zero_div]
  · show ⟪x u, x v⟫_ℝ / _ = 0; rw [real_inner_comm, show ⟪x v, x u⟫_ℝ = 0 from o, zero_div]

/-- **`[F : P_v] = 2^m` with `m ≤ k - 1`**, `k` the number of components of `G - N[v]`. -/
theorem plane_degree [Finite V] {v : V} (hx : Above x v) :
    ∃ m ≤ Nat.card (outside x v).ConnectedComponent - 1, (planeField x v).relfinrank (cosField x) = 2 ^ m := by
  classical
  obtain ⟨Z, H, h⟩ := exists_heights hx
  obtain ⟨u, hu⟩ := hx.exists_active
  have ex : ∀ K : (outside x v).ConnectedComponent, ∃ w, w ∈ part K := fun K => by
    obtain ⟨a, ha, -⟩ := hx.tri K; exact ⟨a, ha⟩
  choose r hr using ex
  let K₀ := (outside x v).connectedComponentMk ⟨u, hu⟩
  obtain ⟨g, sq⟩ := plane_generators hx h r hr K₀
  haveI : Finite (outside x v).ConnectedComponent := Quot.finite _
  obtain ⟨m, hm, e⟩ := roots_degree (planeField_le hx.ks v) (Set.toFinite _) (by
    rintro _ ⟨K, -, rfl⟩; exact sq K) g
  refine ⟨m, hm.trans ((Set.ncard_image_le (Set.toFinite _)).trans (le_of_eq ?_)), e⟩
  rw [Set.ncard_compl, Set.ncard_singleton]

/-- **If `G - N[v]` is connected, the angles in the one plane give the whole field.**  Infinite systems too. -/
theorem plane_eq {v : V} (hx : Above x v) (hG : (outside x v).Preconnected) : planeField x v = cosField x := by
  obtain ⟨Z, H, h⟩ := exists_heights hx
  obtain ⟨u, hu⟩ := hx.exists_active
  let K₀ := (outside x v).connectedComponentMk ⟨u, hu⟩
  have one : ∀ K, K = K₀ := fun K => by
    obtain ⟨a, rfl⟩ := K.exists_rep
    exact SimpleGraph.ConnectedComponent.eq.2 (hG a _)
  obtain ⟨g, -⟩ := plane_generators hx h (fun _ => u) (fun K => by rw [one K]; exact mem_part.2 ⟨hu, rfl⟩) K₀
  have emp : ({K₀}ᶜ : Set (outside x v).ConnectedComponent) = ∅ := by
    ext K; simp [one K]
  rw [emp, Set.image_empty, Set.union_empty, Subfield.closure_eq] at g
  exact g.symm

end RealEmbeddings
