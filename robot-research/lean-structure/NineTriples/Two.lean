import NineTriples.Chart

/-! # Exactly two placements (056ao2, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules

namespace NineTriples

/-- The left sides of the two equations. -/
noncomputable def eqP (v T : ℝ) : ℝ := (1 + T) * (1 + v) ^ 4 * (1 + T - v) ^ 4 + 4 * v * (1 + v) ^ 2 * (1 + T - v) ^ 2 * (2 * T * v ^ 2 - (1 + v + T) ^ 2) +
  16 * v ^ 4 * T * ((1 + v) ^ 2 + T)
noncomputable def eqQ (v T : ℝ) : ℝ := ((1 + v) ^ 2 + (1 - v) * T) ^ 2 - 4 * v * T * (1 + T)

/-- `f₂ · g₂`. -/
lemma std_f2g2 (h r : ℝ) : ⟪std h r 2, std h r 8⟫_ℝ = eqP (h ^ 2) (r ^ 2) := by
  rw [ip_coord]; simp [std, tab, eqP]; ring

/-- `m₀ · m₁`. -/
lemma std_m0m1 (h r : ℝ) : ⟪std h r 3, std h r 4⟫_ℝ = h ^ 2 * eqQ (h ^ 2) (r ^ 2) := by
  rw [ip_coord]; simp [std, tab, eqQ]; ring

set_option maxHeartbeats 2000000 in
/-- **The elimination**: a combination of the two equations without `T`. -/
lemma eliminate (v T : ℝ) : (-5*T*v^12 - 26*T*v^11 - 100*T*v^10 + 1502*T*v^9 + 5439*T*v^8 + 908*T*v^7 - 1552*T*v^6 + 2252*T*v^5 + 937*T*v^4 - 4658*T*v^3 + 884*T*v^2 + 1302*T*v - 227*T + 6*v^13 + 105*v^12 + 904*v^11 + 4062*v^10 + 7102*v^9 + 6619*v^8 + 1248*v^7 - 3612*v^6 - 2846*v^5 + 2495*v^4 + 1752*v^3 + 30*v^2 - 742*v - 227) * eqP v T +
    (5*T^4*v^14 + 76*T^4*v^13 + 685*T^4*v^12 + 3108*T^4*v^11 + 7225*T^4*v^10 + 8992*T^4*v^9 + 6105*T^4*v^8 + 2888*T^4*v^7 + 1519*T^4*v^6 - 1076*T^4*v^5 - 3305*T^4*v^4 - 1644*T^4*v^3 + 851*T^4*v^2 + 968*T^4*v + 227*T^4 - 16*T^3*v^15 - 222*T^3*v^14 - 1870*T^3*v^13 - 6872*T^3*v^12 - 8984*T^3*v^11 + 3542*T^3*v^10 + 20786*T^3*v^9 + 18172*T^3*v^8 + 5392*T^3*v^7 + 8494*T^3*v^6 + 12982*T^3*v^5 + 80*T^3*v^4 - 9640*T^3*v^3 - 3622*T^3*v^2 + 1830*T^3*v + 908*T^3 + 17*T^2*v^16 + 252*T^2*v^15 + 2085*T^2*v^14 + 7370*T^2*v^13 + 4615*T^2*v^12 - 23752*T^2*v^11 - 39363*T^2*v^10 + 10446*T^2*v^9 + 48097*T^2*v^8 - 3620*T^2*v^7 - 33337*T^2*v^6 + 18918*T^2*v^5 + 35253*T^2*v^4 - 3152*T^2*v^3 - 12585*T^2*v^2 - 318*T^2*v + 1362*T^2 - 6*T*v^17 - 112*T*v^16 - 880*T*v^15 - 3132*T*v^14 + 2512*T*v^13 + 25748*T*v^12 - 8928*T*v^11 - 134684*T*v^10 - 102172*T*v^9 + 105780*T*v^8 + 112592*T*v^7 - 53780*T*v^6 - 40416*T*v^5 + 34332*T*v^4 + 11904*T*v^3 - 10900*T*v^2 - 2254*T*v + 908*T - 6*v^17 + 7*v^16 + 748*v^15 + 10260*v^14 + 52996*v^13 + 126536*v^12 + 105980*v^11 - 101964*v^10 - 257256*v^9 - 105666*v^8 + 100484*v^7 + 76188*v^6 - 740*v^5 + 5392*v^4 + 7060*v^3 - 2788*v^2 - 1074*v + 227) * eqQ v T = 64 * v ^ 6 * (1 + v) ^ 4 * (quinticR v * quinticS v) := by
  unfold eqP eqQ quinticR quinticS; ring

/-- Each quintic has at most one positive root. -/
lemma rootR_unique {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (h : quinticR v = 0) (h' : quinticR w = 0) : v = w := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → quinticR a = 0 → quinticR b = 0 → ¬a < b := by
    intro a b ha hb e e' l
    unfold quinticR at e e'
    have : 0 < (b - a) * (a ^ 2 * b ^ 2 * (b ^ 2 + a * b + a ^ 2 + 9 * (a + b) + 62) + 39 * (a * b) + 79 * (a + b)) :=
      mul_pos (sub_pos.2 l) (by positivity)
    have : (b - a) * (a ^ 2 * b ^ 2 * (b ^ 2 + a * b + a ^ 2 + 9 * (a + b) + 62) + 39 * (a * b) + 79 * (a + b)) = 0 := by
      linear_combination a ^ 2 * e' - b ^ 2 * e
    linarith
  exact le_antisymm (not_lt.1 (key _ _ hw hv h' h)) (not_lt.1 (key _ _ hv hw h h'))

lemma rootS_unique {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (h : quinticS v = 0) (h' : quinticS w = 0) : v = w := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → quinticS a = 0 → quinticS b = 0 → ¬a < b := by
    intro a b ha hb e e' l
    unfold quinticS at e e'
    have : 0 < (b - a) * (a ^ 2 * b ^ 2 * (b ^ 2 + a * b + a ^ 2 + 5 * (a + b) + 26) + 3 * (a * b) + 23 * (a + b)) :=
      mul_pos (sub_pos.2 l) (by positivity)
    have : (b - a) * (a ^ 2 * b ^ 2 * (b ^ 2 + a * b + a ^ 2 + 5 * (a + b) + 26) + 3 * (a * b) + 23 * (a + b)) = 0 := by
      linear_combination a ^ 2 * e' - b ^ 2 * e
    linarith
  exact le_antisymm (not_lt.1 (key _ _ hw hv h' h)) (not_lt.1 (key _ _ hv hw h h'))

/-- Near 1 the second equation has at most one positive solution `T`. -/
lemma T_unique {v T T' : ℝ} (h1 : 1 / 2 < v) (h2 : v < 2) (hT : 0 < T) (hT' : 0 < T') (e : eqQ v T = 0) (e' : eqQ v T' = 0) : T = T' := by
  by_contra hne
  unfold eqQ at e e'
  have l : v ^ 2 - 6 * v + 1 < 0 := by nlinarith
  have : (T - T') * ((1 + v) ^ 4 - (v ^ 2 - 6 * v + 1) * (T * T')) = 0 := by linear_combination T * e' - T' * e
  have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have : 0 < -(v ^ 2 - 6 * v + 1) * (T * T') := mul_pos (by linarith) (mul_pos hT hT')
  have : 0 < (1 + v) ^ 4 := by positivity
  linarith

lemma near_one {v : ℝ} (hv : 0 < v) (h : quinticR v = 0 ∨ quinticS v = 0) : 1 / 2 < v ∧ v < 2 := by
  have b : ∀ w : ℝ, 0 ≤ w → w ≤ 1 / 2 → w ^ 2 ≤ 1 / 4 ∧ w ^ 3 ≤ 1 / 8 ∧ w ^ 4 ≤ 1 / 16 ∧ w ^ 5 ≤ 1 / 32 := fun w h0 h1 =>
    ⟨(pow_le_pow_left₀ h0 h1 2).trans (by norm_num), (pow_le_pow_left₀ h0 h1 3).trans (by norm_num), (pow_le_pow_left₀ h0 h1 4).trans (by norm_num),
      (pow_le_pow_left₀ h0 h1 5).trans (by norm_num)⟩
  constructor
  · by_contra hh
    obtain ⟨a, b, c, d⟩ := b v hv.le (not_lt.1 hh)
    rcases h with h | h <;> [unfold quinticR at h; unfold quinticS at h] <;> linarith
  · by_contra hh
    have hh := not_lt.1 hh
    have v3 : 0 < v ^ 3 := by positivity
    have v4 : 0 < v ^ 4 := by positivity
    have v5 : 0 < v ^ 5 := by positivity
    rcases h with h | h <;> [unfold quinticR at h; unfold quinticS at h] <;> nlinarith

/-! ### The frame -/

/-- Coordinates in which two orthogonal rays are the third and the second axis. -/
lemma exists_frame {a b : E} (a0 : a ≠ 0) (b0 : b ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) : ∃ g : E ≃ₗᵢ[ℝ] E, g a 0 = 0 ∧ g a 1 = 0 ∧ g b 0 = 0 ∧ g b 2 = 0 := by
  have c0 : cr b a ≠ 0 := by
    intro e
    have k : ⟪cr b a, cr b a⟫_ℝ = ⟪b, b⟫_ℝ * ⟪a, a⟫_ℝ - ⟪a, b⟫_ℝ ^ 2 := by simp only [ip_coord]; simp [cr]; ring
    rw [e, ab, inner_zero_left] at k
    have := mul_pos (real_inner_self_pos.2 b0) (real_inner_self_pos.2 a0)
    linarith
  have cb : ⟪cr b a, b⟫_ℝ = 0 := by rw [ip_coord]; simp [cr]; ring
  have ca : ⟪cr b a, a⟫_ℝ = 0 := by rw [ip_coord]; simp [cr]; ring
  let u : Fin 3 → E := ![cr b a, b, a]
  have u0 : ∀ i, u i ≠ 0 := by intro i; fin_cases i; exacts [c0, b0, a0]
  have uo : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, cb, ca, ip_zero_comm cb, (hij rfl).elim, ip_zero_comm ab, ip_zero_comm ca, ab, (hij rfl).elim]
  have on : Orthonormal ℝ fun i => ‖u i‖⁻¹ • u i := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (u0 i))]
    · simp only [inner_smul_left, inner_smul_right, uo i j hij, mul_zero]
  let B := OrthonormalBasis.mk on (by
    rw [on.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)])
  have co : ∀ w i, B.repr w i = ‖u i‖⁻¹ * ⟪u i, w⟫_ℝ := fun w i => by
    rw [B.repr_apply_apply, OrthonormalBasis.coe_mk, inner_smul_left]; rfl
  refine ⟨B.repr, ?_, ?_, ?_, ?_⟩ <;> rw [co]
  · rw [show u 0 = cr b a from rfl, ca, mul_zero]
  · rw [show u 1 = b from rfl, ip_zero_comm ab, mul_zero]
  · rw [show u 0 = cr b a from rfl, cb, mul_zero]
  · rw [show u 2 = a from rfl, ab, mul_zero]

lemma Outer.map {p : Fin 26 → E} (H : Outer p) (g : E ≃ₗᵢ[ℝ] E) : Outer fun i => g (p i) := by
  have k : ∀ i j, ¬Par (p i) (p j) → ¬Par (g (p i)) (g (p j)) := fun i j h h' => h (by simpa using h'.map g.symm)
  exact ⟨fun i e => H.ne_zero i (by simpa using e), fun a b h h1 h2 => by rw [g.inner_map_map]; exact H.orth a b h h1 h2,
    k _ _ H.dX, k _ _ H.DX, k _ _ H.EH, k _ _ H.FH, k _ _ H.EF⟩

theorem Outer.exists_chart {p : Fin 26 → E} (H : Outer p) : ∃ (g : E ≃ₗᵢ[ℝ] E) (h r : ℝ), h ≠ 0 ∧ r ≠ 0 ∧
    (∀ i, i ≠ 3 → i ≠ 4 → Par (g (p i)) (std h r i)) ∧ eqP (h ^ 2) (r ^ 2) = 0 := by
  obtain ⟨g, a, b, c, d⟩ := exists_frame (H.ne_zero 25) (H.ne_zero 21) (H.orth 25 21 (by decide) (by decide) (by decide))
  obtain ⟨h, r, h0, r0, q⟩ := (H.map g).chart a b c d
  refine ⟨g, h, r, h0, r0, q, ?_⟩
  rw [← std_f2g2, ← (q 2 (by decide) (by decide)).orth (q 8 (by decide) (by decide)), g.inner_map_map]
  exact H.orth 2 8 (by decide) (by decide) (by decide)

/-! ### Congruence -/

section
variable {V : Type} {x y z : V → E}

lemma Congruent.symm (h : Congruent x y) : Congruent y x := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g.symm, fun v => by simpa using ((hg v).map g.symm).symm⟩

lemma Congruent.trans (h : Congruent x y) (h' : Congruent y z) : Congruent x z := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, hk⟩ := h'
  exact ⟨g.trans k, fun v => (hk v).trans ((hg v).map k)⟩

lemma Congruent.orth (h : Congruent x y) (v w : V) : ⟪x v, x w⟫_ℝ = 0 ↔ ⟪y v, y w⟫_ℝ = 0 := by
  obtain ⟨g, hg⟩ := h
  rw [(hg v).orth (hg w), g.inner_map_map]

lemma cosSq_par {u v u' v' : E} (h : Par u u') (h' : Par v v') : cosSq u v = cosSq u' v' := by
  obtain ⟨r, r0, rfl⟩ := h
  obtain ⟨s, s0, rfl⟩ := h'
  simp only [cosSq, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [show (s * (r * ⟪u', v'⟫_ℝ)) ^ 2 = (r ^ 2 * s ^ 2) * ⟪u', v'⟫_ℝ ^ 2 by ring,
    show r * (r * ⟪u', u'⟫_ℝ) * (s * (s * ⟪v', v'⟫_ℝ)) = (r ^ 2 * s ^ 2) * (⟪u', u'⟫_ℝ * ⟪v', v'⟫_ℝ) by ring,
    mul_div_mul_left _ _ (by positivity)]

/-- Congruent systems have the same angles. -/
lemma Congruent.cosSq (h : Congruent x y) (v w : V) : cosSq (x v) (x w) = NineTriples.cosSq (y v) (y w) := by
  obtain ⟨g, hg⟩ := h
  rw [cosSq_par (hg v) (hg w)]
  simp only [NineTriples.cosSq, g.inner_map_map]
end

/-- The signs of `h` and `r` do not matter. -/
lemma std_congruent {h r h' r' : ℝ} (e : h ^ 2 = h' ^ 2) (e' : r ^ 2 = r' ^ 2) : Congruent (std h r) (std h' r') := by
  let s : Fin 3 → ℝ ≃ₗᵢ[ℝ] ℝ := ![.refl ℝ ℝ, if h' = h then .refl ℝ ℝ else .neg ℝ, if r' = r then .refl ℝ ℝ else .neg ℝ]
  have s1 : ∀ a : ℝ, s 1 (a * h) = a * h' := fun a => by
    change (if h' = h then LinearIsometryEquiv.refl ℝ ℝ else .neg ℝ) (a * h) = _
    split_ifs with c
    · rw [c]; rfl
    · have : h = -h' := (sq_eq_sq_iff_eq_or_eq_neg.1 e).resolve_left (Ne.symm c)
      rw [this]; simp
  have s2 : ∀ a : ℝ, s 2 (a * r) = a * r' := fun a => by
    change (if r' = r then LinearIsometryEquiv.refl ℝ ℝ else .neg ℝ) (a * r) = _
    split_ifs with c
    · rw [c]; rfl
    · have : r = -r' := (sq_eq_sq_iff_eq_or_eq_neg.1 e').resolve_left (Ne.symm c)
      rw [this]; simp
  refine ⟨LinearIsometryEquiv.piLpCongrRight 2 s, fun i => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  unfold std
  rw [← e, ← e']
  symm
  fin_cases i <;> exact ext3 rfl (s1 _) (s2 _)

/-! ### The theorem -/

/-- Every embedding of the graph is one of the standard ones, with `v = h²`, `T = r²` a solution of both equations. -/
theorem exists_std {y : Fin 26 → E} (hy : IsEmbedding G26 y) : ∃ h r : ℝ, h ≠ 0 ∧ r ≠ 0 ∧ Congruent y (std h r) ∧
    eqQ (h ^ 2) (r ^ 2) = 0 ∧ (quinticR (h ^ 2) = 0 ∨ quinticS (h ^ 2) = 0) := by
  have np : ∀ i j, i ≠ j → ¬Par (y i) (y j) := fun i j hij ⟨r, _, e⟩ => hy.not_parallel j i hij.symm r e
  have H : Outer y := ⟨hy.ne_zero, fun a b h _ _ => hy.orth a b h, np _ _ (by decide), np _ _ (by decide), np _ _ (by decide), np _ _ (by decide),
    np _ _ (by decide)⟩
  obtain ⟨g, h, r, h0, r0, q, eP⟩ := H.exists_chart
  have n := std_ne h0 r0
  have orth : ∀ a b, G26.Adj a b → ⟪g (y a), g (y b)⟫_ℝ = 0 := fun a b hab => by rw [g.inner_map_map]; exact hy.orth a b hab
  have ne : ∀ i, g (y i) ≠ 0 := fun i e => hy.ne_zero i (by simpa using e)
  have q5 := q 5 (by decide) (by decide); have q15 := q 15 (by decide) (by decide); have q17 := q 17 (by decide) (by decide)
  have q3 : Par (g (y 3)) (std h r 3) := step (c := h * r * ((r^2 + h^2 + 1)/h^2)) (by positivity) q5 q15 (orth 5 3 (by decide)) (orth 15 3 (by decide)) (ne 3) (n 3) (by cross) (by cross) (by cross)
  have q4 : Par (g (y 4)) (std h r 4) := step (c := h * r * ((r^2 + h^2 + 1)/h^2)) (by positivity) q5 q17 (orth 5 4 (by decide)) (orth 17 4 (by decide)) (ne 4) (n 4) (by cross) (by cross) (by cross)
  have all : ∀ i, Par (g (y i)) (std h r i) := fun i => by
    by_cases h3 : i = 3
    · rw [h3]; exact q3
    by_cases h4 : i = 4
    · rw [h4]; exact q4
    exact q i h3 h4
  have eQ : eqQ (h ^ 2) (r ^ 2) = 0 := by
    have := (q3.orth q4).1 (orth 3 4 (by decide))
    rw [std_m0m1] at this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  refine ⟨h, r, h0, r0, ⟨g, fun i => (all i).symm⟩, eQ, ?_⟩
  have el := eliminate (h ^ 2) (r ^ 2)
  rw [eP, eQ, mul_zero, mul_zero, add_zero] at el
  exact mul_eq_zero.1 ((mul_eq_zero.1 el.symm).resolve_left (by positivity))

/-- Two solutions on the same quintic are congruent. -/
lemma same {h r h' r' : ℝ} (h0 : h ≠ 0) (r0 : r ≠ 0) (h0' : h' ≠ 0) (r0' : r' ≠ 0) (e : eqQ (h ^ 2) (r ^ 2) = 0) (e' : eqQ (h' ^ 2) (r' ^ 2) = 0)
    (hq : quinticR (h ^ 2) = 0 ∧ quinticR (h' ^ 2) = 0 ∨ quinticS (h ^ 2) = 0 ∧ quinticS (h' ^ 2) = 0) : Congruent (std h r) (std h' r') := by
  have hv : h ^ 2 = h' ^ 2 := by
    rcases hq with ⟨a, b⟩ | ⟨a, b⟩
    exacts [rootR_unique (by positivity) (by positivity) a b, rootS_unique (by positivity) (by positivity) a b]
  have n := near_one (v := h ^ 2) (by positivity) (hq.imp And.left And.left)
  rw [← hv] at e'
  exact std_congruent hv (T_unique n.1 n.2 (by positivity) (by positivity) e e')

/-- **If two embeddings of the graph are not congruent, every embedding is congruent to one of them.** -/
theorem at_most_two {x y z : Fin 26 → E} (hx : IsEmbedding G26 x) (hy : IsEmbedding G26 y) (hz : IsEmbedding G26 z) (hxy : ¬Congruent x y) :
    Congruent z x ∨ Congruent z y := by
  obtain ⟨h1, r1, a1, b1, c1, d1, e1⟩ := exists_std hx
  obtain ⟨h2, r2, a2, b2, c2, d2, e2⟩ := exists_std hy
  obtain ⟨h3, r3, a3, b3, c3, d3, e3⟩ := exists_std hz
  have toX := fun h => Or.inl (b := Congruent z y) (c3.trans ((same a3 b3 a1 b1 d3 d1 h).trans c1.symm))
  have toY := fun h => Or.inr (a := Congruent z x) (c3.trans ((same a3 b3 a2 b2 d3 d2 h).trans c2.symm))
  have no := fun h => hxy (c1.trans ((same a1 b1 a2 b2 d1 d2 h).trans c2.symm))
  tauto

end NineTriples
