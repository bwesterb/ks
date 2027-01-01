import RepeatedNine.Slots

/-!
# 056bp41, section 3: coordinates up to conjugacy

READ THIS.  `seed_frame`: two linked bases of real rays, in the coordinates with two positive parameters.  `reconstruct`: common normals from known rays: **one** set of coordinates over a field serves for all embeddings of the
field and all real positions at once.  `upTo_of_factor`: so, if the two parameters are polynomials in a root of an irreducible polynomial, the position is determined up to orthogonal maps and conjugation.
`Placed.perp_iff`: right angles do not depend on the embedding.  `weak_sign`, `no_root`, `lower_bound`, `root_between`: the small facts used by the program.  Nothing is assumed.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks NineContacts ExtremeEights Finset

namespace RepeatedNine

/-! ### Coordinates in a diagonal metric -/

section
variable {K : Type*} [Field K]

theorem dot_normal_left (G u v : Fin 3 → K) : dot G (normal G u v) u = 0 := by simp [dot, normal]; ring
theorem dot_normal_right (G u v : Fin 3 → K) : dot G (normal G u v) v = 0 := by simp [dot, normal]; ring

theorem map_dot {L : Type*} [Field L] (σ : K →+* L) (G u v : Fin 3 → K) : σ (dot G u v) = dot (fun i => σ (G i)) (fun i => σ (u i)) fun i => σ (v i) := by simp [dot]
theorem map_normal {L : Type*} [Field L] (σ : K →+* L) (G u v : Fin 3 → K) (k : Fin 3) : σ (normal G u v k) = normal (fun i => σ (G i)) (fun i => σ (u i)) (fun i => σ (v i)) k := by
  fin_cases k <;> simp [normal]

/-- Two vectors with normal zero are parallel. -/
theorem parallel_of_normal {G p q : Fin 3 → K} (g : ∀ i, G i ≠ 0) (p0 : p ≠ 0) (z : normal G p q = 0) : ∃ r : K, ∀ k, q k = r * p k := by
  have h0 := congrFun z 0; have h1 := congrFun z 1; have h2 := congrFun z 2
  simp only [normal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2
  have g0 := g 0; have g1 := g 1; have g2 := g 2
  have z0 : p 1 * q 2 - p 2 * q 1 = 0 := (mul_eq_zero.1 (show G 1 * G 2 * (p 1 * q 2 - p 2 * q 1) = 0 by linear_combination h0)).resolve_left (mul_ne_zero g1 g2)
  have z1 : p 2 * q 0 - p 0 * q 2 = 0 := (mul_eq_zero.1 (show G 0 * G 2 * (p 2 * q 0 - p 0 * q 2) = 0 by linear_combination h1)).resolve_left (mul_ne_zero g0 g2)
  have z2 : p 0 * q 1 - p 1 * q 0 = 0 := (mul_eq_zero.1 (show G 0 * G 1 * (p 0 * q 1 - p 1 * q 0) = 0 by linear_combination h2)).resolve_left (mul_ne_zero g0 g1)
  have co : ∀ {r : K}, q 0 = r * p 0 → q 1 = r * p 1 → q 2 = r * p 2 → ∀ k, q k = r * p k := fun h0 h1 h2 k => by fin_cases k; exacts [h0, h1, h2]
  by_cases a : p 0 = 0
  · by_cases b : p 1 = 0
    · by_cases c : p 2 = 0
      · exact absurd (funext fun k => by fin_cases k; exacts [a, b, c]) p0
      · exact ⟨q 2 / p 2, co (r := q 2 / p 2) (by rw [div_mul_eq_mul_div, eq_div_iff c]; linear_combination z1) (by rw [div_mul_eq_mul_div, eq_div_iff c]; linear_combination -z0) (div_mul_cancel₀ _ c).symm⟩
    · exact ⟨q 1 / p 1, co (r := q 1 / p 1) (by rw [div_mul_eq_mul_div, eq_div_iff b]; linear_combination -z2) (div_mul_cancel₀ _ b).symm (by rw [div_mul_eq_mul_div, eq_div_iff b]; linear_combination z0)⟩
  · exact ⟨q 0 / p 0, co (r := q 0 / p 0) (div_mul_cancel₀ _ a).symm (by rw [div_mul_eq_mul_div, eq_div_iff a]; linear_combination z2) (by rw [div_mul_eq_mul_div, eq_div_iff a]; linear_combination -z1)⟩
end

variable {X : Fin 3 → E} {g : Fin 3 → ℝ} {C : ℝ}

theorem Frame.inner (F : Frame X g C) (c d : Fin 3 → ℝ) : ⟪∑ k, c k • X k, ∑ k, d k • X k⟫_ℝ = C * dot g c d := by
  simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, F.axes, dot]
  simp; ring

theorem Frame.perp (F : Frame X g C) {v w : E} {c d : Fin 3 → ℝ} (hv : On X v c) (hw : On X w d) : ⟪v, w⟫_ℝ = 0 ↔ dot g c d = 0 := by
  obtain ⟨r, r0, rfl⟩ := hv; obtain ⟨s, s0, rfl⟩ := hw
  rw [real_inner_smul_left, real_inner_smul_right, F.inner, mul_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right r0, or_iff_right s0, or_iff_right F.pos.ne']

theorem Frame.ne (F : Frame X g C) {c : Fin 3 → ℝ} (h : c ≠ 0) : ∑ k, c k • X k ≠ 0 := fun e => by
  have s := F.inner c c
  rw [e, inner_zero_left] at s
  have s := (mul_eq_zero.1 s.symm).resolve_left F.pos.ne'
  have g0 := F.gpos 0; have g1 := F.gpos 1; have g2 := F.gpos 2
  unfold dot at s
  have a0 := mul_nonneg g0.le (mul_self_nonneg (c 0)); have a1 := mul_nonneg g1.le (mul_self_nonneg (c 1)); have a2 := mul_nonneg g2.le (mul_self_nonneg (c 2))
  have z0 : g 0 * (c 0 * c 0) = 0 := by linarith
  have z1 : g 1 * (c 1 * c 1) = 0 := by linarith
  have z2 : g 2 * (c 2 * c 2) = 0 := by linarith
  simp only [mul_eq_zero, g0.ne', g1.ne', g2.ne', false_or, or_self] at z0 z1 z2
  exact h (funext fun k => by fin_cases k; exacts [z0, z1, z2])

theorem On.scale {v : E} {c d : Fin 3 → ℝ} (h : On X v c) {r : ℝ} (r0 : r ≠ 0) (e : ∀ k, c k = r * d k) : On X v d := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s * r, mul_ne_zero s0 r0, by rw [mul_smul, smul_sum (r := r)]; simp only [e, mul_smul]⟩

/-- **A common normal** of two known different rays. -/
theorem Frame.normal (F : Frame X g C) {v a b : E} {p q : Fin 3 → ℝ} (ha : On X a p) (hb : On X b q) (v0 : v ≠ 0) (li : LinearIndependent ℝ ![a, b]) (va : ⟪v, a⟫_ℝ = 0) (vb : ⟪v, b⟫_ℝ = 0) :
    On X v (normal g p q) := by
  have nz : RepeatedNine.normal g p q ≠ 0 := fun z => by
    have a0 : a ≠ 0 := li.ne_zero 0
    have p0 : p ≠ 0 := fun k => a0 (by obtain ⟨r, -, h⟩ := ha; rw [h, k]; simp)
    obtain ⟨t, ht⟩ := parallel_of_normal (fun i => (F.gpos i).ne') p0 z
    obtain ⟨r, r0, e⟩ := ha; obtain ⟨s, s0, f⟩ := hb
    refine (LinearIndependent.pair_iff' a0).1 li (s * t * r⁻¹) ?_
    rw [e, f, smul_smul, inv_mul_cancel_right₀ r0, mul_smul, smul_sum]
    simp only [ht, mul_smul]
  have w : On X (∑ k, RepeatedNine.normal g p q k • X k) (RepeatedNine.normal g p q) := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨r, e⟩ := ThirtyContacts.parallel li (F.ne nz) va vb ((F.perp w ha).2 (dot_normal_left _ _ _)) ((F.perp w hb).2 (dot_normal_right _ _ _))
  exact ⟨r, fun k => v0 (by rw [e, k, zero_smul]), e⟩

/-! ### Reconstruction by common normals -/

theorem rays_li {W : Type} {y : W → E} (h : RealRays y) {a b : W} (ab : a ≠ b) : LinearIndependent ℝ ![y a, y b] := ThirtyContacts.indep h.1 h.2 ab

/-- **Reconstruction.**  `H` some right angles, `s` the known rays with coordinates `c₀` in the metric `G`, over a field `K`.  Then there are coordinates `c` over `K` for all rays that are reached by common normals, the same for
every embedding of `K` in the reals and every real position. -/
theorem reconstruct {K : Type} [Field K] {W ι : Type} (H : W → W → Prop) (s : ι → W) (G : Fin 3 → K) (c₀ : ι → Fin 3 → K) : ∃ c : W → Fin 3 → K, ∀ (σ : K →+* ℝ) (y : W → E), RealRays y → (∀ v w, H v w → ⟪y v, y w⟫_ℝ = 0) →
    ∀ X C, Frame X (fun i => σ (G i)) C → (∀ i, On X (y (s i)) fun k => σ (c₀ i k)) → ∀ v, Closed H (Set.range s) v → On X (y v) fun k => σ (c v k) := by
  have : ∀ v, Closed H (Set.range s) v → ∃ c : Fin 3 → K, ∀ (σ : K →+* ℝ) (y : W → E), RealRays y → (∀ v w, H v w → ⟪y v, y w⟫_ℝ = 0) →
      ∀ X C, Frame X (fun i => σ (G i)) C → (∀ i, On X (y (s i)) fun k => σ (c₀ i k)) → On X (y v) fun k => σ (c k) := by
    intro v hv
    induction hv with
    | start h => obtain ⟨i, rfl⟩ := h; exact ⟨c₀ i, fun σ y _ _ X C _ k => k i⟩
    | step _ _ ab va vb iha ihb =>
      obtain ⟨p, hp⟩ := iha; obtain ⟨q, hq⟩ := ihb
      refine ⟨RepeatedNine.normal G p q, fun σ y hy hH X C F k => ?_⟩
      have := F.normal (hp σ y hy hH X C F k) (hq σ y hy hH X C F k) (hy.1 _) (rays_li hy ab) (hH _ _ va) (hH _ _ vb)
      simpa only [map_normal] using this
  choose! c hc using this
  exact ⟨c, fun σ y hy hH X C F k v hv => hc v hv σ y hy hH X C F k⟩

/-- **Right angles do not depend on the embedding**: a field element vanishes or not. -/
theorem Placed.perp_iff {K : Type} [Field K] {W : Type} {σ : K →+* ℝ} {G : Fin 3 → K} {c : W → Fin 3 → K} {y : W → E} (h : Placed σ G c y) (i j : W) : ⟪y i, y j⟫_ℝ = 0 ↔ dot G (c i) (c j) = 0 := by
  obtain ⟨X, C, F, o⟩ := h
  rw [F.perp (o i) (o j), ← map_dot σ, map_eq_zero]

/-- **Two positions with the same embedding differ by an orthogonal map** and by the lengths of the vectors: all cosines agree up to sign. -/
theorem Placed.cos {K : Type} [Field K] {W : Type} {σ : K →+* ℝ} {G : Fin 3 → K} {c : W → Fin 3 → K} {y z : W → E} (h : Placed σ G c y) (h' : Placed σ G c z) (i j : W) :
    ⟪y i, y j⟫_ℝ ^ 2 * (⟪z i, z i⟫_ℝ * ⟪z j, z j⟫_ℝ) = ⟪z i, z j⟫_ℝ ^ 2 * (⟪y i, y i⟫_ℝ * ⟪y j, y j⟫_ℝ) := by
  obtain ⟨X, C, F, o⟩ := h; obtain ⟨Y, D, F', o'⟩ := h'
  obtain ⟨r, -, hr⟩ := o i; obtain ⟨s, -, hs⟩ := o j; obtain ⟨t, -, ht⟩ := o' i; obtain ⟨u, -, hu⟩ := o' j
  rw [hr, hs, ht, hu]
  simp only [real_inner_smul_left, real_inner_smul_right, F.inner, F'.inner]
  ring

/-! ### Two linked bases -/

/-- **Two linked bases of real rays**: the first six rays in the coordinates of the program, with two positive parameters. -/
theorem seed_frame {W : Type} {y : W → E} (hy : RealRays y) {v : Fin 6 → W} (inj : Function.Injective v)
    (a : ∀ p ∈ [((0 : Fin 6), (1 : Fin 6)), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3)], ⟪y (v p.1), y (v p.2)⟫_ℝ = 0) :
    ∃ X C s t, 0 < s ∧ 0 < t ∧ Frame X (seedMetric s t) C ∧ ∀ i, On X (y (v i)) (seedRow s t i) := by
  have sq := noSquare hy.1 hy.2
  have z : ∀ i j, (i, j) ∈ [((0 : Fin 6), (1 : Fin 6)), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3)] → ⟪y (v i), y (v j)⟫_ℝ = 0 := fun i j m => a (i, j) m
  have sw : ∀ {i j}, ⟪y (v i), y (v j)⟫_ℝ = 0 → ⟪y (v j), y (v i)⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have h01 := z 0 1 (by decide); have h02 := z 0 2 (by decide); have h12 := z 1 2 (by decide); have h34 := z 3 4 (by decide); have h35 := z 3 5 (by decide); have h45 := z 4 5 (by decide); have h03 := z 0 3 (by decide)
  have no : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → ⟪y (v i), y (v k)⟫_ℝ = 0 → ⟪y (v j), y (v k)⟫_ℝ = 0 → ⟪y (v i), y (v l)⟫_ℝ = 0 → ⟪y (v j), y (v l)⟫_ℝ = 0 → False := fun i j k l ij kl ik il jk jl h1 h2 h3 h4 =>
    inj.ne kl (sq _ _ _ _ (inj.ne ij) ⟨inj.ne ik, h1⟩ ⟨inj.ne jk, h2⟩ ⟨inj.ne il, h3⟩ ⟨inj.ne jl, h4⟩)
  obtain ⟨X, Y, Z, s, t, C, A, p0, p1, p2, p3, p4, p5⟩ := ThirtyContacts.normal_form (hy.1 (v 1)) (hy.1 (v 0)) (hy.1 (v 2)) h01 h02 h12 h34 h35 h45 h03
    (fun k => no 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (sw h03) (sw h02) k (sw h12))
    (fun k => no 3 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (sw h03) (sw h01) k h12)
    (fun k => no 0 5 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03 (sw h35) (sw k) (sw h45))
    (fun k => no 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01 k h03 (sw h34))
    (fun k => no 0 4 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h03 (sw h34) (sw k) h45)
  have a : ∀ {w : E} {a b c : ℝ} {d : Fin 3 → ℝ}, ThirtyContacts.At X Y Z w a b c → d 0 = a → d 1 = b → d 2 = c → On ![X, Y, Z] w d := fun ⟨r, r0, h⟩ h0 h1 h2 => ⟨r, r0, by rw [h, ThirtyContacts.pt, Fin.sum_univ_three, h0, h1, h2]; rfl⟩
  have xp := A.xpos; have yp := A.ypos
  refine ⟨![X, Y, Z], C, s, t, xp, yp, ⟨A.Cpos, fun i => ?_, fun i j => ?_⟩, fun i => ?_⟩
  · fin_cases i <;> simp [seedMetric] <;> positivity
  · have YX := (real_inner_comm X Y).trans A.XY; have ZX := (real_inner_comm X Z).trans A.XZ; have ZY := (real_inner_comm Y Z).trans A.YZ
    have xx : ⟪X, X⟫_ℝ = C * (s * t * (1 + s)) := by rw [A.XX]; ring
    have yy : ⟪Y, Y⟫_ℝ = C * s := by rw [A.YY]; ring
    have zz : ⟪Z, Z⟫_ℝ = C * 1 := by rw [A.ZZ]; ring
    fin_cases i <;> fin_cases j
    exacts [xx, A.XY, A.XZ, YX, yy, A.YZ, ZX, ZY, zz]
  · fin_cases i
    exacts [a p0 rfl rfl rfl, a p1 rfl rfl rfl, a p2 rfl rfl rfl, a p3 rfl rfl rfl, a p4 rfl rfl rfl, a p5 rfl rfl rfl]

/-- **Section 3, the conclusion**, for any graph `H` with a starting pair of linked bases: if in all real positions the parameters are the values of two polynomials at a root of the irreducible polynomial `f`, there are
coordinates over `ℚ[X]/f` such that every real position is the image under an embedding, for all rays reached by common normals. -/
theorem upTo_of_factor {n : ℕ} {H : Fin n → Fin n → Prop} {v : Fin 6 → Fin n} (inj : Function.Injective v) (a : ∀ p ∈ [((0 : Fin 6), (1 : Fin 6)), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3)], H (v p.1) (v p.2))
    {f A B : Polynomial ℚ} (irr : Irreducible f) : ∃ (G : Fin 3 → AdjoinRoot f) (c : Fin n → Fin 3 → AdjoinRoot f), haveI := Fact.mk irr;
      ∀ y : Fin n → E, RealRays y → (∀ i j, H i j → ⟪y i, y j⟫_ℝ = 0) →
        (∀ X C (s t : ℝ), Frame X (seedMetric s t) C → (∀ i, On X (y (v i)) (seedRow s t i)) → ∃ r : ℝ, Polynomial.aeval r f = 0 ∧ s = Polynomial.aeval r A ∧ t = Polynomial.aeval r B) →
        ∃ σ : AdjoinRoot f →+* ℝ, ∃ X C, Frame X (fun i => σ (G i)) C ∧ ∀ i, Closed H (Set.range v) i → On X (y i) fun k => σ (c i k) := by
  haveI := Fact.mk irr
  obtain ⟨c, hc⟩ := reconstruct H v (seedMetric (AdjoinRoot.mk f A) (AdjoinRoot.mk f B)) (seedRow (AdjoinRoot.mk f A) (AdjoinRoot.mk f B))
  refine ⟨seedMetric (AdjoinRoot.mk f A) (AdjoinRoot.mk f B), c, fun y hy hH par => ?_⟩
  obtain ⟨X, C, s, t, -, -, F, o⟩ := seed_frame hy inj fun p hp => hH _ _ (a p hp)
  obtain ⟨r, r0, rs, rt⟩ := par X C s t F o
  let σ : AdjoinRoot f →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) r r0
  have sA : σ (AdjoinRoot.mk f A) = s := by rw [rs]; exact AdjoinRoot.lift_mk _ _
  have sB : σ (AdjoinRoot.mk f B) = t := by rw [rt]; exact AdjoinRoot.lift_mk _ _
  have m : (fun i => σ (seedMetric (AdjoinRoot.mk f A) (AdjoinRoot.mk f B) i)) = seedMetric s t := by
    funext i; fin_cases i <;> simp [seedMetric, sA, sB]
  have w : ∀ i, (fun k => σ (seedRow (AdjoinRoot.mk f A) (AdjoinRoot.mk f B) i k)) = seedRow s t i := fun i => by
    funext k; fin_cases i <;> fin_cases k <;> simp [seedRow, sA, sB]
  have F' := F; rw [← m] at F'
  exact ⟨σ, X, C, F', hc σ y hy hH X C F' fun i => by rw [w]; exact o i⟩

/-! ### The small facts used by the program -/

/-- **A polynomial in two positive parameters whose coefficients have one weak sign does not vanish**, unless it is zero.  (So such factors, and denominators with positive coefficients, are never zero.) -/
theorem weak_sign {p : MvPolynomial (Fin 2) ℝ} (h : ∀ m, 0 ≤ p.coeff m) (p0 : p ≠ 0) {v : Fin 2 → ℝ} (hv : ∀ i, 0 < v i) : 0 < MvPolynomial.eval v p := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 p0
  rw [MvPolynomial.eval_eq]
  exact sum_pos' (fun d _ => mul_nonneg (h d) (prod_nonneg fun i _ => pow_nonneg (hv i).le _)) ⟨m, MvPolynomial.mem_support_iff.2 hm, mul_pos (lt_of_le_of_ne (h m) (Ne.symm hm)) (prod_pos fun i _ => pow_pos (hv i) _)⟩

/-- `x² - x + 1` has no real root. -/
theorem no_root (x : ℝ) : x ^ 2 - x + 1 ≠ 0 := by nlinarith [sq_nonneg (2 * x - 1)]

/-- **A factor that divides the numerator** would make the other parameter zero: `y b = a` and `a = 0`. -/
theorem numerator {y a b : ℝ} (y0 : 0 < y) (b0 : b ≠ 0) (h : y * b = a) : a ≠ 0 := fun k => mul_ne_zero y0.ne' b0 (h.trans k)

/-- **The lower bound on an interval**: positive coefficients at the left end, negative ones at the right end. -/
theorem lower_bound (p : Polynomial ℝ) {l u t : ℝ} (l0 : 0 ≤ l) (lt : l ≤ t) (tu : t ≤ u) : ∑ i ∈ p.support, p.coeff i * (if 0 < p.coeff i then l else u) ^ i ≤ p.eval t := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 lt i) h.le
  · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (l0.trans lt) tu i) (not_lt.1 h)

/-- **The test for a real root**: a change of sign (or a zero) between `l` and `u`, and the lower bound of the numerator positive there: a root where the numerator is positive. -/
theorem root_between (f a : Polynomial ℝ) {l u : ℝ} (l0 : 0 ≤ l) (lu : l ≤ u) (z : f.eval l * f.eval u ≤ 0) (b : 0 < ∑ i ∈ a.support, a.coeff i * (if 0 < a.coeff i then l else u) ^ i) :
    ∃ t, l ≤ t ∧ t ≤ u ∧ f.eval t = 0 ∧ 0 < a.eval t := by
  have c : ContinuousOn (fun t => f.eval t) (Set.Icc l u) := f.continuous.continuousOn
  obtain ⟨t, ⟨t1, t2⟩, t0⟩ : ∃ t ∈ Set.Icc l u, f.eval t = 0 := by
    rcases mul_nonpos_iff.1 z with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (intermediate_value_Icc' lu c) ⟨h2, h1⟩
    · exact (intermediate_value_Icc lu c) ⟨h1, h2⟩
  exact ⟨t, t1, t2, t0, b.trans_le (lower_bound a l0 t1 t2)⟩

end RepeatedNine
