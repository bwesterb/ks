import EveryDeletion.Quadratic

/-! # Section 2: `F = L(√Δ)` -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs SignField AnyDeletion FourAngles RealEmbeddings

namespace EveryDeletion

variable {V : Type} {x : V → E} {S : Set V} {v y z a b d : V} {L K : Subfield ℝ} {β : Module.Basis (Fin 3) ℝ E} {A C D e e' : E}

theorem le_roots {D : Set ℝ} : L ≤ rootsField L D := fun _ h => Subfield.subset_closure (Or.inl h)
theorem sqrt_mem_roots {D : ℝ} : √D ∈ rootsField L {D} := Subfield.subset_closure (Or.inr ⟨_, rfl, rfl⟩)

/-! ### A binary quadratic with a root -/

/-- The two squares behind the formula for the roots. -/
theorem binary_squares {P Q R s t : ℝ} (h : P * s ^ 2 + Q * s * t + R * t ^ 2 = 0) :
    (2 * P * s + Q * t) ^ 2 = (Q ^ 2 - 4 * P * R) * t ^ 2 ∧ (2 * R * t + Q * s) ^ 2 = (Q ^ 2 - 4 * P * R) * s ^ 2 :=
  ⟨by linear_combination 4 * P * h, by linear_combination 4 * R * h⟩

theorem binary_nonneg {P Q R s t : ℝ} (h : P * s ^ 2 + Q * s * t + R * t ^ 2 = 0) (n : s ≠ 0 ∨ t ≠ 0) : 0 ≤ Q ^ 2 - 4 * P * R := by
  obtain ⟨h1, h2⟩ := binary_squares h
  rcases n with n | n
  · exact nonneg_of_mul_nonneg_left (h2 ▸ sq_nonneg _) (sq_pos_of_ne_zero n)
  · exact nonneg_of_mul_nonneg_left (h1 ▸ sq_nonneg _) (sq_pos_of_ne_zero n)

/-- **The root of a nonzero binary quadratic over `K` lies in `K` with `√Δ`**, a double root and a root at infinity included. -/
theorem binary_root {P Q R s t : ℝ} (hP : P ∈ K) (hQ : Q ∈ K) (hR : R ∈ K) (n0 : P ≠ 0 ∨ Q ≠ 0 ∨ R ≠ 0) (h : P * s ^ 2 + Q * s * t + R * t ^ 2 = 0) (n : s ≠ 0 ∨ t ≠ 0)
    (hD : √(Q ^ 2 - 4 * P * R) ∈ K) : ∃ s' ∈ K, ∃ t' ∈ K, ∃ c : ℝ, c ≠ 0 ∧ s = c * s' ∧ t = c * t' := by
  have two : (2 : ℝ) ∈ K := by exact_mod_cast natCast_mem K 2
  -- it is enough to find a proportional pair
  have fin : ∀ s' ∈ K, ∀ t' ∈ K, (s' ≠ 0 ∨ t' ≠ 0) → s * t' = t * s' → ∃ s' ∈ K, ∃ t' ∈ K, ∃ c : ℝ, c ≠ 0 ∧ s = c * s' ∧ t = c * t' := fun s' hs t' ht n' k => by
    rcases n' with n' | n'
    · refine ⟨s', hs, t', ht, s / s', ?_, by field_simp, by field_simp; linear_combination -k⟩
      refine div_ne_zero (fun s0 => ?_) n'
      rw [s0, zero_mul] at k
      exact n.elim (fun c => c s0) fun c => mul_ne_zero c n' k.symm
    · refine ⟨s', hs, t', ht, t / t', ?_, by field_simp; linear_combination k, by field_simp⟩
      refine div_ne_zero (fun t0 => ?_) n'
      rw [t0, zero_mul] at k
      exact n.elim (fun c => mul_ne_zero c n' k) fun c => c t0
  by_cases P0 : P = 0
  · subst P0
    by_cases t0 : t = 0
    · exact fin 1 K.one_mem 0 K.zero_mem (Or.inl one_ne_zero) (by rw [t0]; ring)
    · refine fin (-R) (K.neg_mem hR) Q hQ ?_ (mul_left_cancel₀ t0 (by linear_combination h))
      rcases n0 with k | k | k
      exacts [absurd rfl k, Or.inr k, Or.inl (neg_ne_zero.2 k)]
  · have r : √(Q ^ 2 - 4 * P * R) ^ 2 = Q ^ 2 - 4 * P * R := Real.sq_sqrt (binary_nonneg h n)
    have k : (2 * P * s + Q * t - √(Q ^ 2 - 4 * P * R) * t) * (2 * P * s + Q * t + √(Q ^ 2 - 4 * P * R) * t) = 0 := by
      linear_combination (binary_squares h).1 - t ^ 2 * r
    have n' := mul_ne_zero two_ne_zero P0
    rcases mul_eq_zero.1 k with k | k
    · exact fin _ (K.sub_mem hD hQ) _ (K.mul_mem two hP) (Or.inr n') (by linear_combination k)
    · exact fin _ (K.sub_mem (K.neg_mem hD) hQ) _ (K.mul_mem two hP) (Or.inr n') (by linear_combination k)

/-- **The discriminant is a square in every field that contains the coefficients and a root.** -/
theorem binary_disc {P Q R s t : ℝ} (hP : P ∈ K) (hQ : Q ∈ K) (hR : R ∈ K) (h : P * s ^ 2 + Q * s * t + R * t ^ 2 = 0) (n : s ≠ 0 ∨ t ≠ 0) (hs : s ∈ K) (ht : t ∈ K) :
    √(Q ^ 2 - 4 * P * R) ∈ K := by
  have two : (2 : ℝ) ∈ K := by exact_mod_cast natCast_mem K 2
  have fin : ∀ {w u : ℝ}, w ∈ K → u ∈ K → u ≠ 0 → w ^ 2 = (Q ^ 2 - 4 * P * R) * u ^ 2 → √(Q ^ 2 - 4 * P * R) ∈ K := fun {w u} hw hu u0 e => by
    have : Q ^ 2 - 4 * P * R = (w / u) ^ 2 := by rw [div_pow, e]; field_simp
    rw [this, Real.sqrt_sq_eq_abs]
    rcases abs_choice (w / u) with k | k <;> rw [k]
    exacts [K.div_mem hw hu, K.neg_mem (K.div_mem hw hu)]
  obtain ⟨h1, h2⟩ := binary_squares h
  rcases n with n | n
  · exact fin (K.add_mem (K.mul_mem (K.mul_mem two hR) ht) (K.mul_mem hQ hs)) hs n h2
  · exact fin (K.add_mem (K.mul_mem (K.mul_mem two hP) hs) (K.mul_mem hQ ht)) ht n h1

/-! ### The coordinates of the actual root are in `F` -/

theorem tri_factors (p q r : E) {s t u : ℝ} (s0 : s ≠ 0) (t0 : t ≠ 0) (u0 : u ≠ 0) : tri (s • p) (t • q) (u • r) = tri p q r := by
  unfold tri
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [show t * (s * ⟪p, q⟫_ℝ) * (u * (t * ⟪q, r⟫_ℝ)) * (s * (u * ⟪r, p⟫_ℝ)) = (s ^ 2 * t ^ 2 * u ^ 2) * (⟪p, q⟫_ℝ * ⟪q, r⟫_ℝ * ⟪r, p⟫_ℝ) by ring,
    show s ^ 2 * ‖p‖ ^ 2 * (t ^ 2 * ‖q‖ ^ 2) * (u ^ 2 * ‖r‖ ^ 2) = (s ^ 2 * t ^ 2 * u ^ 2) * (‖p‖ ^ 2 * ‖q‖ ^ 2 * ‖r‖ ^ 2) by ring]
  exact mul_div_mul_left _ _ (by positivity)

theorem tri_mem_cosField (hx : IsKS x) (i j k : V) : tri (x i) (x j) (x k) ∈ cosField x :=
  signField_le_cosField (L := cosField x) hx Set.univ le_rfl (Subfield.subset_closure (Or.inr ⟨i, trivial, j, trivial, k, trivial, rfl⟩))

/-- **`v = s e + t e'` with `e, e'` over `L`: some multiple of `(s, t)` lies in `F`** (064i, section 3).  `S` spans and has a metric over `L`. -/
theorem coords_in_field (hx : IsKS x) (hL : L ≤ cosField x) (sel : Selection x S) (hn : ¬∃ n : E, n ≠ 0 ∧ ∀ w ∈ S, ⟪n, x w⟫_ℝ = 0) (hG : GramIn L β) (hS : ∀ s ∈ S, IsKRay L β (x s))
    (he : KVec L β e) (he' : KVec L β e') (hi : Indep e e') {s t : ℝ} (hv : x v = s • e + t • e') : ∃ c : ℝ, c ≠ 0 ∧ c * s ∈ cosField x ∧ c * t ∈ cosField x := by
  set F := cosField x
  push Not at hn
  have rep : ∀ {n : E}, n ≠ 0 → ∃ w ∈ S, ∃ Y, KVec L β Y ∧ Y ≠ 0 ∧ (∃ c : ℝ, c ≠ 0 ∧ x w = c • Y) ∧ ⟪n, Y⟫_ℝ ≠ 0 := fun {n} n0 => by
    obtain ⟨w, hw, nw⟩ := hn n n0
    obtain ⟨Y, hY, Y0, c, c0, e⟩ := (hS w hw).vec
    exact ⟨w, hw, Y, hY, Y0, ⟨c, c0, e⟩, fun k => nw (by rw [e, real_inner_smul_right, k, mul_zero])⟩
  have nn : ∀ {Y : E}, Y ≠ 0 → ⟪Y, Y⟫_ℝ ≠ 0 := fun h => inner_self_ne_zero.2 h
  obtain ⟨w₀, hw₀, Y₀, kY₀, Y₀0, ⟨c₀, c₀0, e₀⟩, n₀⟩ := rep (hx.ne_zero v)
  have v0 := nn (hx.ne_zero v)
  -- the inner products with `S`, divided by the one with `Y₀`
  have quot : ∀ {w : V} {Y : E} {c : ℝ}, w ∈ S → KVec L β Y → Y ≠ 0 → c ≠ 0 → x w = c • Y → (⟪x v, Y₀⟫_ℝ)⁻¹ * ⟪x v, Y⟫_ℝ ∈ F := fun {w Y c} hw kY Y0 c0 ew => by
    have h1 : tri (x v) (x w₀) (x w) ∈ F := tri_mem_cosField hx _ _ _
    have h2 : cosSq (x v) (x w₀) ∈ F := cosSq_mem x v w₀
    rw [e₀, ew, ← one_smul ℝ (x v), tri_factors _ _ _ one_ne_zero c₀0 c0, tri, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h1
    rw [e₀, ← one_smul ℝ (x v), smul_cosSq one_ne_zero c₀0, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h2
    have o : ⟪Y₀, Y⟫_ℝ ≠ 0 := fun k => sel.oblique _ hw₀ _ hw (by rw [e₀, ew, real_inner_smul_left, real_inner_smul_right, k, mul_zero, mul_zero])
    have q := F.mul_mem (F.div_mem h1 h2) (F.div_mem (hL (kY.inner hG kY)) (hL (kY₀.inner hG kY)))
    have a0 := nn Y₀0; have a1 := nn Y0
    rw [real_inner_comm (x v) Y] at q
    convert q using 1
    field_simp
  obtain ⟨e0, dif⟩ := indep_different hi
  obtain ⟨w₁, hw₁, Y₁, kY₁, Y₁0, ⟨c₁, c₁0, e₁⟩, n₁⟩ := rep e0
  have w0 : ⟪e', Y₁⟫_ℝ • e - ⟪e, Y₁⟫_ℝ • e' ≠ 0 := fun k => n₁ (neg_eq_zero.1 (hi ⟪e', Y₁⟫_ℝ (-⟪e, Y₁⟫_ℝ) (by rw [neg_smul, ← sub_eq_add_neg]; exact k)).2)
  obtain ⟨w₂, hw₂, Y₂, kY₂, Y₂0, ⟨c₂, c₂0, e₂⟩, n₂⟩ := rep w0
  have q₁ := quot hw₁ kY₁ Y₁0 c₁0 e₁; have q₂ := quot hw₂ kY₂ Y₂0 c₂0 e₂
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left] at n₂
  have a1 := hL (he.inner hG kY₁); have a2 := hL (he.inner hG kY₂); have b1 := hL (he'.inner hG kY₁); have b2 := hL (he'.inner hG kY₂)
  have x1 : ⟪x v, Y₁⟫_ℝ = s * ⟪e, Y₁⟫_ℝ + t * ⟪e', Y₁⟫_ℝ := by rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have x2 : ⟪x v, Y₂⟫_ℝ = s * ⟪e, Y₂⟫_ℝ + t * ⟪e', Y₂⟫_ℝ := by rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have det := F.sub_mem (F.mul_mem b1 a2) (F.mul_mem a1 b2)
  refine ⟨(⟪x v, Y₀⟫_ℝ)⁻¹, inv_ne_zero n₀, ?_, ?_⟩
  · have := F.div_mem (F.sub_mem (F.mul_mem q₂ b1) (F.mul_mem q₁ b2)) det
    convert this using 1
    rw [eq_div_iff n₂, x1, x2]; ring
  · have := F.div_mem (F.sub_mem (F.mul_mem q₁ a2) (F.mul_mem q₂ a1)) det
    convert this using 1
    rw [eq_div_iff n₂, x1, x2]; ring

/-! ### The field -/

theorem kvec_con (hG : GramIn L β) {C D p : E} (hC : KVec L β C) (hD : KVec L β D) (hp : KVec L β p) : con C D p ∈ L :=
  L.sub_mem (L.mul_mem (hC.inner hG hp) (hD.inner hG hp)) (L.mul_mem (hC.inner hG hD) (hp.inner hG hp))

theorem kvec_pol (hG : GramIn L β) {C D p q : E} (hC : KVec L β C) (hD : KVec L β D) (hp : KVec L β p) (hq : KVec L β q) : pol C D p q ∈ L :=
  L.sub_mem (L.div_mem (L.add_mem (L.mul_mem (hC.inner hG hp) (hD.inner hG hq)) (L.mul_mem (hC.inner hG hq) (hD.inner hG hp))) (by exact_mod_cast natCast_mem L 2))
    (L.mul_mem (hC.inner hG hD) (hp.inner hG hq))

section
variable (hx : IsKS x) (hB : Blocked x S v y z a b d) (c : Coordinates L x S a b d β A C D e e')
include hx hB c

/-- The same equation for the representatives `A, C, D`, in every completion: `v = s e + t e'` with `p₀s² + p₁st + p₂t² = 0`. -/
theorem Coordinates.root {y' : V → E} (h : Completion x S y') : ∃ s t : ℝ, y' v = s • e + t • e' ∧ (s ≠ 0 ∨ t ≠ 0) ∧
    con C D e * s ^ 2 + 2 * pol C D e e' * s * t + con C D e' * t ^ 2 = 0 := by
  obtain ⟨⟨r, r0, eA⟩, ⟨r', r0', eC⟩, r'', r0'', eD⟩ := c.along
  obtain ⟨h1, h2⟩ := hB.root hx h
  have A0 : A ≠ 0 := by rintro rfl; rw [smul_zero] at eA; exact hx.ne_zero a eA
  rw [eA, real_inner_smul_left] at h1
  rw [eC, eD, con_factors] at h2
  have h2 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero r0' r0'')
  obtain ⟨s, t, k⟩ := span_plane A0 c.plane.1 c.plane.2 c.indep ((mul_eq_zero.1 h1).resolve_left r0)
  refine ⟨s, t, k, ?_, by rw [k, con_comb] at h2; linear_combination h2⟩
  by_contra n; push Not at n
  exact h.graph.ne_zero v (by rw [k, n.1, n.2, zero_smul, zero_smul, add_zero])

/-- **The binary quadratic is not zero.** -/
theorem Coordinates.form_ne (hS : ∀ s ∈ S, ∀ t ∈ S, ¬(orthGraph x).Adj s t) : con C D e ≠ 0 ∨ 2 * pol C D e e' ≠ 0 ∨ con C D e' ≠ 0 := by
  obtain ⟨-, ⟨r', r0', eC⟩, r'', r0'', eD⟩ := c.along
  have o : ⟪C, D⟫_ℝ ≠ 0 := fun k => hB.oblique hx hS (by rw [eC, eD, real_inner_smul_left, real_inner_smul_right, k, mul_zero, mul_zero])
  by_contra n; push Not at n
  obtain ⟨e0, dif⟩ := indep_different c.indep
  exact no_line o e0 dif n.1 n.2.2 (by linarith [n.2.1])

omit hx hB in
theorem Coordinates.coeffs : con C D e ∈ L ∧ 2 * pol C D e e' ∈ L ∧ con C D e' ∈ L ∧ Delta C D e e' ∈ L := by
  obtain ⟨-, hC, hD, h1, h2⟩ := c.vecs
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  have four : (4 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 4
  have p0 := kvec_con c.gram hC hD h1; have p1 := L.mul_mem two (kvec_pol c.gram hC hD h1 h2); have p2 := kvec_con c.gram hC hD h2
  exact ⟨p0, p1, p2, L.sub_mem (L.pow_mem p1 2) (L.mul_mem (L.mul_mem four p0) p2)⟩

theorem Coordinates.nonneg : 0 ≤ Delta C D e e' := by
  obtain ⟨s, t, -, n, q⟩ := c.root hx hB (Completion.self hx)
  exact binary_nonneg q n

/-- **All rays have coordinates in `L(√Δ)`.** -/
theorem Coordinates.all_rays (hS : ∀ s ∈ S, ∀ t ∈ S, ¬(orthGraph x).Adj s t) (hr : reached x (insert v S) = Set.univ) (w : V) : IsKRay (rootsField L {Delta C D e e'}) β (x w) := by
  obtain ⟨s, t, ev, n, q⟩ := c.root hx hB (Completion.self hx)
  obtain ⟨p0, p1, p2, -⟩ := c.coeffs
  obtain ⟨-, -, -, h1, h2⟩ := c.vecs
  set K := rootsField L {Delta C D e e'} with hK
  have LK : L ≤ K := le_roots
  obtain ⟨s', hs, t', ht, r, r0, rfl, rfl⟩ := binary_root (K := K) (LK p0) (LK p1) (LK p2) (c.form_ne hx hB hS) q n sqrt_mem_roots
  have k1 : KVec K β e := fun i => LK (h1 i)
  have k2 : KVec K β e' := fun i => LK (h2 i)
  refine EightPairs.reached_kRays (fun i j => LK (c.gram i j)) hx (Y := insert v S) ?_ (hr ▸ Set.mem_univ w)
  rintro w (rfl | hw)
  · exact isKRay_iff.2 ⟨hx.ne_zero _, s' • e + t' • e', (k1.smul hs).add (k2.smul ht), r, by rw [ev, smul_add, smul_smul, smul_smul]⟩
  · exact IslandField.IsKRay.mono LK (c.rays w hw)

/-- **`F ⊆ L(√Δ)`.** -/
theorem Coordinates.field_le (hS : ∀ s ∈ S, ∀ t ∈ S, ¬(orthGraph x).Adj s t) (hr : reached x (insert v S) = Set.univ) : cosField x ≤ rootsField L {Delta C D e e'} := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨u, w, rfl⟩
  exact cosSq_kray (fun i j => le_roots (c.gram i j)) (c.all_rays hx hB hS hr u) (c.all_rays hx hB hS hr w)

/-- **`F = L(√Δ)`**, `Δ ≥ 0` in `L`: the discriminant of (1) in any `L`-basis of the plane `A⊥`.  A double root and a root at infinity are included. -/
theorem Coordinates.field_eq (hL : L ≤ cosField x) (hS : ∀ s ∈ S, ∀ t ∈ S, ¬(orthGraph x).Adj s t) (hn : ¬∃ n : E, n ≠ 0 ∧ ∀ w ∈ S, ⟪n, x w⟫_ℝ = 0)
    (hr : reached x (insert v S) = Set.univ) : cosField x = rootsField L {Delta C D e e'} := by
  refine le_antisymm (c.field_le hx hB hS hr) (Subfield.closure_le.2 ?_)
  rintro r (hr | ⟨_, rfl, rfl⟩)
  · exact hL hr
  obtain ⟨s, t, ev, n, q⟩ := c.root hx hB (Completion.self hx)
  obtain ⟨p0, p1, p2, -⟩ := c.coeffs
  obtain ⟨-, -, -, h1, h2⟩ := c.vecs
  obtain ⟨m, m0, hs, ht⟩ := coords_in_field hx hL (selection_of_indep hx hS) hn c.gram c.rays h1 h2 c.indep ev
  exact binary_disc (s := m * s) (t := m * t) (hL p0) (hL p1) (hL p2) (by linear_combination m ^ 2 * q) (n.imp (mul_ne_zero m0) (mul_ne_zero m0)) hs ht

end

/-- **Such data exist** as soon as the rays of `S` are known over `L`. -/
theorem exists_coordinates (hx : IsKS x) (hK : IslandField.Known L x S) (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) : ∃ β A C D e e', Coordinates L x S a b d β A C D e e' := by
  obtain ⟨β, hG, hS⟩ := hK
  obtain ⟨A, kA, A0, hA⟩ := (hS a ha).vec
  obtain ⟨C, kC, -, hC⟩ := (hS b hb).vec
  obtain ⟨D, kD, -, hD⟩ := (hS d hd).vec
  obtain ⟨e, e', h1, h2, h3, h4, h5⟩ := exists_plane hG kA A0
  exact ⟨β, A, C, D, e, e', hG, hS, ⟨kA, kC, kD, h1, h2⟩, ⟨hA, hC, hD⟩, ⟨h3, h4⟩, h5⟩

/-! ### Independent blockers -/

/-- `L(√(λ²D)) = L(√D)` for `λ ≠ 0` in `L`. -/
theorem roots_square {l D : ℝ} (hl : l ∈ L) (l0 : l ≠ 0) : rootsField L {D * l ^ 2} = rootsField L {D} := by
  have e : √(D * l ^ 2) = √D * |l| := by rw [mul_comm, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq_eq_abs, mul_comm]
  have al : |l| ∈ L := by rcases abs_choice l with k | k <;> rw [k]; exacts [hl, L.neg_mem hl]
  refine le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 ?_)
  · rintro r (hr | ⟨w, hw, rfl⟩)
    · exact le_roots hr
    · rw [Set.mem_singleton_iff.1 hw, e]; exact Subfield.mul_mem _ sqrt_mem_roots (le_roots al)
  · rintro r (hr | ⟨w, hw, rfl⟩)
    · exact le_roots hr
    · rw [Set.mem_singleton_iff.1 hw, show √D = √(D * l ^ 2) / |l| by rw [e, mul_div_cancel_right₀ _ (abs_ne_zero.2 l0)]]
      exact Subfield.div_mem _ sqrt_mem_roots (le_roots al)

/-- `Δ` in the basis `(A·A)C − (A·C)A`, `(A·A)D − (A·D)A` of `A⊥` is `(1−p−q−r)² − 4pqr` times a square. -/
theorem delta_projections {A C D : E} (A0 : A ≠ 0) (C0 : C ≠ 0) (D0 : D ≠ 0) :
    Delta C D (⟪A, A⟫_ℝ • C - ⟪A, C⟫_ℝ • A) (⟪A, A⟫_ℝ • D - ⟪A, D⟫_ℝ • A) =
      IslandField.disc (cosSq A C) (cosSq A D) (cosSq C D) * (⟪A, A⟫_ℝ ^ 2 * ⟪C, C⟫_ℝ * ⟪D, D⟫_ℝ) ^ 2 := by
  have a := (inner_self_ne_zero (𝕜 := ℝ)).2 A0; have c := (inner_self_ne_zero (𝕜 := ℝ)).2 C0; have d := (inner_self_ne_zero (𝕜 := ℝ)).2 D0
  unfold Delta con pol IslandField.disc cosSq
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm A C, real_inner_comm A D, real_inner_comm C D]
  generalize ⟪A, A⟫_ℝ = aa at *; generalize ⟪C, C⟫_ℝ = cc at *; generalize ⟪D, D⟫_ℝ = dd at *
  field_simp
  ring

/-- **Independent blockers: `F = L(√((1−p−q−r)² − 4pqr))`** for their three squared cosines `p, q, r`. -/
theorem field_eq_disc (hx : IsKS x) (hB : Blocked x S v y z a b d) (hK : IslandField.Known L x S) (hL : L ≤ cosField x) (hS : ∀ s ∈ S, ∀ t ∈ S, ¬(orthGraph x).Adj s t)
    (hn : ¬∃ n : E, n ≠ 0 ∧ ∀ w ∈ S, ⟪n, x w⟫_ℝ = 0) (hr : reached x (insert v S) = Set.univ) (li : LinearIndependent ℝ ![x a, x b, x d]) :
    cosField x = rootsField L {IslandField.discOf x a b d} := by
  obtain ⟨ha, hb, hd⟩ := hB.mem
  obtain ⟨β, hG, hSS⟩ := hK
  obtain ⟨A, kA, A0, r, r0, hA⟩ := (hSS a ha.1).vec
  obtain ⟨C, kC, C0, s, s0, hC⟩ := (hSS b hb.1).vec
  obtain ⟨D, kD, D0, t, t0, hD⟩ := (hSS d hd.1).vec
  have aa := kA.inner hG kA; have nA := (inner_self_ne_zero (𝕜 := ℝ)).2 A0
  have sw := fun p q : E => real_inner_comm p q
  have li' : ∀ i j k : ℝ, i • A + j • C + k • D = 0 → j = 0 ∧ k = 0 := fun i j k h => by
    have := Fintype.linearIndependent_iff.1 li ![i * r⁻¹, j * s⁻¹, k * t⁻¹] (by
      rw [Fin.sum_univ_three]; simp only [Matrix.cons_val]
      rw [hA, hC, hD, smul_smul, smul_smul, smul_smul, inv_mul_cancel_right₀ r0, inv_mul_cancel_right₀ s0, inv_mul_cancel_right₀ t0]; exact h)
    exact ⟨(mul_eq_zero.1 (this 1)).resolve_right (inv_ne_zero s0), (mul_eq_zero.1 (this 2)).resolve_right (inv_ne_zero t0)⟩
  have c : Coordinates L x S a b d β A C D (⟪A, A⟫_ℝ • C - ⟪A, C⟫_ℝ • A) (⟪A, A⟫_ℝ • D - ⟪A, D⟫_ℝ • A) :=
    ⟨hG, hSS, ⟨kA, kC, kD, (kC.smul aa).sub (kA.smul (kA.inner hG kC)), (kD.smul aa).sub (kA.smul (kA.inner hG kD))⟩, ⟨⟨r, r0, hA⟩, ⟨s, s0, hC⟩, t, t0, hD⟩,
      ⟨by rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring, by rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring⟩, fun i j h => by
        obtain ⟨h1, h2⟩ := li' (-(i * ⟪A, C⟫_ℝ) - j * ⟪A, D⟫_ℝ) (i * ⟪A, A⟫_ℝ) (j * ⟪A, A⟫_ℝ) (by rw [← h]; module)
        exact ⟨(mul_eq_zero.1 h1).resolve_right nA, (mul_eq_zero.1 h2).resolve_right nA⟩⟩
  rw [c.field_eq hx hB hL hS hn hr, delta_projections A0 C0 D0, roots_square (L.mul_mem (L.mul_mem (L.pow_mem aa 2) (kC.inner hG kC)) (kD.inner hG kD))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 nA) ((inner_self_ne_zero (𝕜 := ℝ)).2 C0)) ((inner_self_ne_zero (𝕜 := ℝ)).2 D0)),
    IslandField.discOf, hA, hC, hD, smul_cosSq r0 s0, smul_cosSq r0 t0, smul_cosSq s0 t0]

end EveryDeletion
