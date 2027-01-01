import FiveTools.Drop

/-! # Tests in slopes for two and three dropped selections -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools Widening Extension
open FourAngles MissedAngles StarsAndBases
open ThreeSquares hiding pr

namespace FirstTypes

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V}

theorem ip3 (a b c a' b' c' : ℝ) : ⟪(!₂[a, b, c] : E), !₂[a', b', c']⟫_ℝ = a * a' + b * b' + c * c' := by rw [inner_eq]; simp

/-- **Two stars by bounds for the slopes**, without roots: `N` common normal, `w₁`, `w₂` the second directions.  For a prescribed ray `a` with height `h = N·a` the slopes `w₁·a / h`, `w₂·a / h` lie in `[-n₁, l₁]`, `[-n₂, l₂]`. -/
theorem fill_bounds (hx : IsRays x) {u v : V} {N w₁ w₂ : E} (N0 : N ≠ 0) (h10 : w₁ ≠ 0) (h20 : w₂ ≠ 0) (h1 : ⟪N, w₁⟫_ℝ = 0) (h2 : ⟪N, w₂⟫_ℝ = 0) (uN : ⟪x u, N⟫_ℝ = 0) (vN : ⟪x v, N⟫_ℝ = 0) (uw : ⟪x u, w₁⟫_ℝ = 0) (vw : ⟪x v, w₂⟫_ℝ = 0)
    (c0 : 0 ≤ ⟪w₁, w₂⟫_ℝ) {P : Set V} (hP : NoRightAngle x P) {l₁ n₁ l₂ n₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (b : ∀ a ∈ P, ⟪x a, N⟫_ℝ ≠ 0 ∧ -n₁ * ⟪x a, N⟫_ℝ ^ 2 ≤ ⟪x a, w₁⟫_ℝ * ⟪x a, N⟫_ℝ ∧ ⟪x a, w₁⟫_ℝ * ⟪x a, N⟫_ℝ ≤ l₁ * ⟪x a, N⟫_ℝ ^ 2 ∧
      -n₂ * ⟪x a, N⟫_ℝ ^ 2 ≤ ⟪x a, w₂⟫_ℝ * ⟪x a, N⟫_ℝ ∧ ⟪x a, w₂⟫_ℝ * ⟪x a, N⟫_ℝ ≤ l₂ * ⟪x a, N⟫_ℝ ^ 2)
    (c11 : n₁ * l₁ * ⟪N, N⟫_ℝ < ⟪w₁, w₁⟫_ℝ) (c22 : n₂ * l₂ * ⟪N, N⟫_ℝ < ⟪w₂, w₂⟫_ℝ) (c12 : n₁ * l₂ * ⟪N, N⟫_ℝ * ⟪w₁, w₂⟫_ℝ < ⟪w₁, w₁⟫_ℝ * ⟪w₂, w₂⟫_ℝ) (c21 : n₂ * l₁ * ⟪N, N⟫_ℝ * ⟪w₁, w₂⟫_ℝ < ⟪w₁, w₁⟫_ℝ * ⟪w₂, w₂⟫_ℝ) :
    Filled x (fun i : Bool => bif i then v else u) P := by
  have pos : ∀ w : E, w ≠ 0 → 0 < ‖w‖ := fun w h => norm_pos_iff.2 h
  have pN := pos N N0; have p1 := pos _ h10; have p2 := pos _ h20
  have sN := real_inner_self_eq_norm_sq N; have s1 := real_inner_self_eq_norm_sq w₁; have s2 := real_inner_self_eq_norm_sq w₂
  have r : ∀ (a w : E), ⟪a, nz w⟫_ℝ = ‖w‖⁻¹ * ⟪a, w⟫_ℝ := fun a w => by unfold nz; rw [real_inner_smul_right]
  have l : ∀ (a w : E), ⟪nz a, w⟫_ℝ = ‖a‖⁻¹ * ⟪a, w⟫_ℝ := fun a w => by unfold nz; rw [real_inner_smul_left]
  have sl : ∀ (h s n : ℝ) (w : E), 0 < ‖w‖ → h ≠ 0 → (-n * h ^ 2 ≤ s * h ↔ -(n * (‖N‖ / ‖w‖)) ≤ ‖w‖⁻¹ * s / (‖N‖⁻¹ * h)) ∧ (s * h ≤ n * h ^ 2 ↔ ‖w‖⁻¹ * s / (‖N‖⁻¹ * h) ≤ n * (‖N‖ / ‖w‖)) := fun h s n w pw h0 => by
    have h2 : 0 < h ^ 2 := by positivity
    have e : ‖w‖⁻¹ * s / (‖N‖⁻¹ * h) = (s * h / h ^ 2) * (‖N‖ / ‖w‖) := by field_simp
    have q : 0 < ‖N‖ / ‖w‖ := by positivity
    rw [e, ← neg_mul, mul_le_mul_iff_of_pos_right q, mul_le_mul_iff_of_pos_right q, le_div_iff₀ h2, div_le_iff₀ h2]; exact ⟨Iff.rfl, Iff.rfl⟩
  have f := fill hx (u := u) (v := v) (h := nz N) (w₁ := nz w₁) (w₂ := nz w₂) (norm_nz N0) (norm_nz h10) (norm_nz h20) (by rw [l, r, h1]; ring) (by rw [l, r, h2]; ring) (by rw [r, uN, mul_zero]) (by rw [r, vN, mul_zero])
    (by rw [r, uw, mul_zero]) (by rw [r, vw, mul_zero]) (by rw [l, r]; positivity) hP (L₁ := l₁ * (‖N‖ / ‖w₁‖)) (N₁ := n₁ * (‖N‖ / ‖w₁‖)) (L₂ := l₂ * (‖N‖ / ‖w₂‖)) (N₂ := n₂ * (‖N‖ / ‖w₂‖)) (by positivity) (by positivity)
    (fun a ha => by
      obtain ⟨b0, b1, b2, b3, b4⟩ := b a ha
      rw [r, r, r]
      exact ⟨mul_ne_zero (inv_ne_zero pN.ne') b0, (sl _ _ _ _ p1 b0).1.1 b1, (sl _ _ _ _ p1 b0).2.1 b2, (sl _ _ _ _ p2 b0).1.1 b3, (sl _ _ _ _ p2 b0).2.1 b4⟩)
    (by rw [sN, s1] at c11; rw [show n₁ * (‖N‖ / ‖w₁‖) * (l₁ * (‖N‖ / ‖w₁‖)) = n₁ * l₁ * ‖N‖ ^ 2 / ‖w₁‖ ^ 2 by field_simp, div_lt_one (by positivity)]; exact c11)
    (by rw [sN, s1, s2] at c12; rw [l, r, show n₁ * (‖N‖ / ‖w₁‖) * (‖w₁‖⁻¹ * (‖w₂‖⁻¹ * ⟪w₁, w₂⟫_ℝ) * (l₂ * (‖N‖ / ‖w₂‖))) = n₁ * l₂ * ‖N‖ ^ 2 * ⟪w₁, w₂⟫_ℝ / (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) by field_simp, div_lt_one (by positivity)]; exact c12)
    (by rw [sN, s2] at c22; rw [show n₂ * (‖N‖ / ‖w₂‖) * (l₂ * (‖N‖ / ‖w₂‖)) = n₂ * l₂ * ‖N‖ ^ 2 / ‖w₂‖ ^ 2 by field_simp, div_lt_one (by positivity)]; exact c22)
    (by rw [sN, s1, s2] at c21; rw [l, r, show n₂ * (‖N‖ / ‖w₂‖) * (‖w₁‖⁻¹ * (‖w₂‖⁻¹ * ⟪w₁, w₂⟫_ℝ) * (l₁ * (‖N‖ / ‖w₁‖))) = n₂ * l₁ * ‖N‖ ^ 2 * ⟪w₁, w₂⟫_ℝ / (‖w₁‖ ^ 2 * ‖w₂‖ ^ 2) by field_simp, div_lt_one (by positivity)]; exact c21)
  obtain ⟨s, f1, f2, f3, f4, f5⟩ := f
  refine ⟨s, f1, f2, by rintro (_ | _); exacts [f3, f4], fun t ht hc => f5 t ht ?_⟩
  obtain ⟨_ | _, h⟩ := hc
  exacts [Or.inl h, Or.inr h]

/-- The height `a·N` is not zero and the two slopes lie in `[-n₁, l₁]`, `[-n₂, l₂]`. -/
def Bd (N w₁ w₂ : E) (l₁ n₁ l₂ n₂ : ℝ) (a : E) : Prop := ⟪a, N⟫_ℝ ≠ 0 ∧ -n₁ * ⟪a, N⟫_ℝ ^ 2 ≤ ⟪a, w₁⟫_ℝ * ⟪a, N⟫_ℝ ∧ ⟪a, w₁⟫_ℝ * ⟪a, N⟫_ℝ ≤ l₁ * ⟪a, N⟫_ℝ ^ 2 ∧
  -n₂ * ⟪a, N⟫_ℝ ^ 2 ≤ ⟪a, w₂⟫_ℝ * ⟪a, N⟫_ℝ ∧ ⟪a, w₂⟫_ℝ * ⟪a, N⟫_ℝ ≤ l₂ * ⟪a, N⟫_ℝ ^ 2

/-- **Dropping two of the five**, with or without a prescribed axis.  `G` the prescribed axes (at most one), not blocked by a kept ray; without an axis both dropped rays are blockers. -/
theorem drop_bounds (k : Five x F t₀ single z ax) {m n : Fin 5} (mn : m ≠ n) {G : Set (Fin 3)} (G1 : G.Subsingleton) (Gb : ∀ j ∈ G, ∀ p, p ≠ m → p ≠ n → single p ≠ some j) (G0 : G.Nonempty ∨ (m.val < 3 ∧ n.val < 3))
    {N w₁ w₂ : E} (N0 : N ≠ 0) (h10 : w₁ ≠ 0) (h20 : w₂ ≠ 0) (h1 : ⟪N, w₁⟫_ℝ = 0) (h2 : ⟪N, w₂⟫_ℝ = 0) (uN : ⟪x (z m), N⟫_ℝ = 0) (vN : ⟪x (z n), N⟫_ℝ = 0) (uw : ⟪x (z m), w₁⟫_ℝ = 0) (vw : ⟪x (z n), w₂⟫_ℝ = 0)
    (c0 : 0 ≤ ⟪w₁, w₂⟫_ℝ) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (b : ∀ a : V, ((∃ p, p ≠ m ∧ p ≠ n ∧ a = z p) ∨ ∃ j ∈ G, a = ax j) → Bd N w₁ w₂ l₁ n₁ l₂ n₂ (x a))
    (c11 : n₁ * l₁ * ⟪N, N⟫_ℝ < ⟪w₁, w₁⟫_ℝ) (c22 : n₂ * l₂ * ⟪N, N⟫_ℝ < ⟪w₂, w₂⟫_ℝ) (c12 : n₁ * l₂ * ⟪N, N⟫_ℝ * ⟪w₁, w₂⟫_ℝ < ⟪w₁, w₁⟫_ℝ * ⟪w₂, w₂⟫_ℝ) (c21 : n₂ * l₁ * ⟪N, N⟫_ℝ * ⟪w₁, w₂⟫_ℝ < ⟪w₁, w₁⟫_ℝ * ⟪w₂, w₂⟫_ℝ) : False := by
  let P : Set V := {a | (∃ p, p ≠ m ∧ p ≠ n ∧ a = z p) ∨ ∃ j ∈ G, a = ax j}
  have hP : NoRightAngle x P := by
    rintro _ (⟨p, p1, p2, rfl⟩ | ⟨j, hj, rfl⟩) _ (⟨q, q1, q2, rfl⟩ | ⟨j', hj', rfl⟩) n
    · exact k.non p q fun e => n (by rw [e])
    · exact fun e => Gb j' hj' p p1 p2 ((k.block p j').1 e)
    · exact fun e => Gb j hj q q1 q2 ((k.block q j).1 (isy e))
    · exact (n (by rw [G1 hj hj'])).elim
  refine k.refute single_two (fill_bounds k.sys.rays N0 h10 h20 h1 h2 uN vN uw vw c0 hP hl₁ hl₂ b c11 c22 c12 c21) (fun p => ?_) ?_
  · by_cases h : p = m
    · exact Or.inr ⟨false, by rw [h]; rfl⟩
    by_cases h' : p = n
    · exact Or.inr ⟨true, by rw [h']; rfl⟩
    exact Or.inl (Or.inl ⟨p, h, h', rfl⟩)
  · rcases G0 with ⟨j, hj⟩ | ⟨hm, hn⟩
    · exact Or.inl ⟨j, Or.inr ⟨j, hj, rfl⟩⟩
    by_cases ne : G.Nonempty
    · obtain ⟨j, hj⟩ := ne; exact Or.inl ⟨j, Or.inr ⟨j, hj, rfl⟩⟩
    refine Or.inr ⟨?_, ?_⟩
    · have b : ∀ p : Fin 5, p.val < 3 → ∃ j, single p = some j := by decide
      rintro (_ | _)
      · obtain ⟨j, hj⟩ := b m hm; exact ⟨m, j, rfl, hj⟩
      · obtain ⟨j, hj⟩ := b n hn; exact ⟨n, j, rfl, hj⟩
    · obtain ⟨j, hj, u⟩ := (by decide : ∀ p : Fin 5, p.val < 3 → ∃ j, single p = some j ∧ ∀ q, q ≠ p → single q ≠ some j) m hm
      refine ⟨j, ?_⟩
      rintro _ (⟨p, p1, -, rfl⟩ | ⟨j', hj', rfl⟩) e
      · exact u p p1 ((k.block p j).1 (isy e))
      · exact ne ⟨j', hj'⟩

/-! ### Three stars: two explicit cones, the third generated by projection -/

/-- The projection to `c⊥`, multiplied by `c·c`. -/
noncomputable def pj (c v : E) : E := ⟪c, c⟫_ℝ • v - ⟪c, v⟫_ℝ • c

theorem pj_adj (c v w : E) : ⟪pj c v, w⟫_ℝ = ⟪c, c⟫_ℝ * ⟪v, w⟫_ℝ - ⟪c, v⟫_ℝ * ⟪c, w⟫_ℝ ∧ ⟪w, pj c v⟫_ℝ = ⟪c, c⟫_ℝ * ⟪v, w⟫_ℝ - ⟪c, v⟫_ℝ * ⟪c, w⟫_ℝ := by
  unfold pj
  constructor
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm v w, real_inner_comm c w]

/-- **Three stars** (the scheme of 064zc par. 4, 064ze par. 5, 064zt1): cones `K₁`, `K₂` in the planes of `A`, `B` that are projected into each other, into themselves over `C`, and contain the three common normals.
The prescribed rays, with signs, are projected into the cones directly and over `C`, and have positive products in the plane of `C`.  No cone has to be given in the plane of `C`. -/
theorem third_star (hx : IsRays x) {A B C : V} (ne : A ≠ B ∧ A ≠ C ∧ B ≠ C) (AB : ⟪x A, x B⟫_ℝ ≠ 0) (AC : ⟪x A, x C⟫_ℝ ≠ 0) (BC : ⟪x B, x C⟫_ℝ ≠ 0) {P : Set V} (hP : NoRightAngle x P) (off : A ∉ P ∧ B ∉ P ∧ C ∉ P)
    {K₁ K₂ : Set E} (sm1 : ∀ v ∈ K₁, ∀ r : ℝ, 0 < r → r • v ∈ K₁) (sm2 : ∀ v ∈ K₂, ∀ r : ℝ, 0 < r → r • v ∈ K₂) (ad1 : ∀ v ∈ K₁, ∀ w ∈ K₁, v + w ∈ K₁) (ad2 : ∀ v ∈ K₂, ∀ w ∈ K₂, v + w ∈ K₂)
    (o1 : ∀ v ∈ K₁, ⟪x A, v⟫_ℝ = 0) (o2 : ∀ v ∈ K₂, ⟪x B, v⟫_ℝ = 0) (p1 : ∀ v ∈ K₁, ∀ w ∈ K₁, 0 < ⟪v, w⟫_ℝ) (p2 : ∀ v ∈ K₂, ∀ w ∈ K₂, 0 < ⟪v, w⟫_ℝ)
    (t12 : ∀ v ∈ K₁, pj (x B) v ∈ K₂) (t21 : ∀ v ∈ K₂, pj (x A) v ∈ K₁) (r1 : ∀ v ∈ K₁, pj (x B) (pj (x C) v) ∈ K₂) (r2 : ∀ v ∈ K₂, pj (x A) (pj (x C) v) ∈ K₁)
    {h₁ h₂ h₃ : E} (n1 : h₁ ∈ K₁ ∧ h₁ ∈ K₂) (n2 : h₂ ∈ K₁ ∧ ⟪x C, h₂⟫_ℝ = 0) (n3 : h₃ ∈ K₂ ∧ ⟪x C, h₃⟫_ℝ = 0)
    (s : V → E) (hs : ∀ p ∈ P, ∃ ε : ℝ, ε ≠ 0 ∧ s p = ε • x p)
    (q1' : ∀ p ∈ P, (s p ∈ K₁ ∨ s p ∈ K₂) ∨ (pj (x A) (s p) ∈ K₁ ∧ pj (x B) (s p) ∈ K₂ ∧ pj (x A) (pj (x C) (s p)) ∈ K₁ ∧ pj (x B) (pj (x C) (s p)) ∈ K₂))
    (q2' : ∀ p ∈ P, ∀ q ∈ P, ¬(s p ∈ K₁ ∨ s p ∈ K₂) → ¬(s q ∈ K₁ ∨ s q ∈ K₂) → 0 < ⟪pj (x C) (s p), s q⟫_ℝ) (_ : True) :
    Filled x (![A, B, C] : Fin 3 → V) P := by
  let c : Fin 3 → V := ![A, B, C]
  let U : Fin 3 → E := fun i => nz (x (c i))
  have un : ∀ i, ‖U i‖ = 1 := fun i => norm_nz (hx.ne_zero _)
  have cc : ∀ i j, ⟪x (c i), x (c j)⟫_ℝ ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j
    exacts [(self_pos hx A).ne', AB, AC, fun e => AB (isy e), (self_pos hx B).ne', BC, fun e => AC (isy e), fun e => BC (isy e), (self_pos hx C).ne']
  have ni : ∀ v : V, 0 < ‖x v‖⁻¹ := fun v => inv_pos.2 (norm_pos_iff.2 (hx.ne_zero v))
  have UU : ∀ i j, ⟪U i, U j⟫_ℝ ≠ 0 := fun i j => by
    change ⟪nz _, nz _⟫_ℝ ≠ 0; unfold nz; rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_ne_zero (ni _).ne' (mul_ne_zero (ni _).ne' (cc i j))
  -- the two projections
  have pp : ∀ i v, proj (U i) v = (‖x (c i)‖⁻¹ ^ 2) • pj (x (c i)) v := fun i v => by
    have e : ‖x (c i)‖⁻¹ ^ 2 * ⟪x (c i), x (c i)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx.ne_zero _)), one_pow]
    unfold pj proj; change v - ⟪nz _, v⟫_ℝ • nz _ = _
    unfold nz; rw [real_inner_smul_left, smul_sub, smul_smul (‖x (c i)‖⁻¹ ^ 2) ⟪x (c i), x (c i)⟫_ℝ, e, one_smul, smul_smul, smul_smul]; congr 2; ring
  have pos2 : ∀ i, 0 < ‖x (c i)‖⁻¹ ^ 2 := fun i => by have := ni (c i); positivity
  have pjs : ∀ (c : E) (r : ℝ) (v : E), pj c (r • v) = r • pj c v := fun c r v => by unfold pj; rw [real_inner_smul_right]; module
  have pjid : ∀ v ∈ K₁, pj (x A) v = ⟪x A, x A⟫_ℝ • v := fun v hv => by unfold pj; rw [o1 v hv, zero_smul, sub_zero]
  have pjid2 : ∀ v ∈ K₂, pj (x B) v = ⟪x B, x B⟫_ℝ • v := fun v hv => by unfold pj; rw [o2 v hv, zero_smul, sub_zero]
  -- the normals
  obtain ⟨h1a, h1b⟩ := n1; obtain ⟨h2a, h2c⟩ := n2; obtain ⟨h3b, h3c⟩ := n3
  have g12 : 0 < ⟪h₁, h₂⟫_ℝ := p1 _ h1a _ h2a
  have g13 : 0 < ⟪h₁, h₃⟫_ℝ := p2 _ h1b _ h3b
  have g23 : 0 < ⟪h₂, h₃⟫_ℝ := by
    have a := p2 _ (t12 _ h2a) _ h3b
    rw [(pj_adj _ _ _).1, o2 _ h3b, mul_zero, sub_zero] at a
    exact (mul_pos_iff_of_pos_left (self_pos hx B)).1 a
  -- immediate returns over `C`
  have ret : ∀ (D : V) (h : E), ⟪x D, h⟫_ℝ = 0 → ⟪x C, h⟫_ℝ = 0 → 0 < ⟪h, h⟫_ℝ → ⟪x D, x C⟫_ℝ ≠ 0 → D ≠ C → ∀ v, ⟪x D, v⟫_ℝ = 0 →
      ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ pj (x D) (pj (x C) v) = r • v + (s * ⟪v, h⟫_ℝ) • h := by
    intro D h Dh Ch hh DC ne v Dv
    have DD := self_pos hx D; have CC := self_pos hx C; have cs := cs_lt hx ne
    have h0 : h ≠ 0 := fun e => by rw [e, inner_zero_left] at hh; exact lt_irrefl _ hh
    have F : IsFrame (nz (x D)) (nz h) (cr (nz (x D)) (nz h)) := frame_cr (norm_nz (hx.ne_zero D)) (norm_nz h0) (by unfold nz; rw [real_inner_smul_left, real_inner_smul_right, Dh]; ring)
    have Dv' : ⟪nz (x D), v⟫_ℝ = 0 := by unfold nz; rw [real_inner_smul_left, Dv, mul_zero]
    have h1 : ⟪nz (x D), nz h⟫_ℝ = 0 := F.2.2.2.1
    -- `D·D C - (D·C) D` is a multiple of the third vector
    obtain ⟨g, hg⟩ : ∃ g, g = ⟪x D, x D⟫_ℝ • x C - ⟪x D, x C⟫_ℝ • x D := ⟨_, rfl⟩
    have gD : ⟪nz (x D), g⟫_ℝ = 0 := by unfold nz; rw [real_inner_smul_left, hg, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
    have gh : ⟪g, nz h⟫_ℝ = 0 := by unfold nz; rw [real_inner_smul_right, hg, inner_sub_left, real_inner_smul_left, real_inner_smul_left, Ch, Dh]; ring
    have eg := plane_eq F gD
    rw [gh, zero_smul, zero_add] at eg
    have gg : ⟪g, g⟫_ℝ = ⟪x D, x D⟫_ℝ * (⟪x D, x D⟫_ℝ * ⟪x C, x C⟫_ℝ - ⟪x D, x C⟫_ℝ ^ 2) := by
      rw [hg]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (x D) (x C)]; ring
    have vg : ⟪v, g⟫_ℝ = ⟪x D, x D⟫_ℝ * ⟪x C, v⟫_ℝ := by rw [hg, inner_sub_right, real_inner_smul_right, real_inner_smul_right, isy Dv, real_inner_comm v (x C)]; ring
    have ev := plane_eq F Dv'
    generalize hw : cr (nz (x D)) (nz h) = w at *
    have ww := inner_self_one F.2.2.1
    have g1 : ⟪g, g⟫_ℝ = ⟪g, w⟫_ℝ ^ 2 := by nth_rw 1 [eg]; rw [real_inner_smul_left, real_inner_comm g w]; ring
    have g2 : ⟪v, g⟫_ℝ = ⟪g, w⟫_ℝ * ⟪v, w⟫_ℝ := by nth_rw 1 [eg]; rw [real_inner_smul_right]
    have hn : ⟪v, nz h⟫_ℝ • nz h = (⟪v, h⟫_ℝ / ⟪h, h⟫_ℝ) • h := by
      unfold nz; rw [real_inner_smul_right, smul_smul, real_inner_self_eq_norm_sq]; congr 1; field_simp
    rw [hn] at ev
    refine ⟨⟪x D, x C⟫_ℝ ^ 2, (⟪x D, x D⟫_ℝ * ⟪x C, x C⟫_ℝ - ⟪x D, x C⟫_ℝ ^ 2) / ⟪h, h⟫_ℝ, by positivity, div_pos (by linarith) hh, ?_⟩
    have l : pj (x D) (pj (x C) v) = (⟪x D, x D⟫_ℝ * ⟪x C, x C⟫_ℝ) • v - ⟪x C, v⟫_ℝ • g := by
      rw [hg]; unfold pj; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, Dv]; module
    have cw : ⟪x C, v⟫_ℝ • g = (⟪x D, x D⟫_ℝ * ⟪x C, x C⟫_ℝ - ⟪x D, x C⟫_ℝ ^ 2) • (⟪v, w⟫_ℝ • w) := by
      rw [eg, smul_smul, smul_smul]; congr 1
      refine mul_left_cancel₀ DD.ne' ?_
      have : ⟪x D, x D⟫_ℝ * ((⟪x D, x D⟫_ℝ * ⟪x C, x C⟫_ℝ - ⟪x D, x C⟫_ℝ ^ 2) * ⟪v, w⟫_ℝ) = ⟪g, w⟫_ℝ ^ 2 * ⟪v, w⟫_ℝ := by rw [← g1, gg]; ring
      rw [this, ← mul_assoc, ← vg, g2]; ring
    have ev' : ⟪v, w⟫_ℝ • w = v - (⟪v, h⟫_ℝ / ⟪h, h⟫_ℝ) • h := by rw [eq_sub_iff_add_eq, add_comm]; exact ev.symm
    rw [l, cw, ev']; match_scalars <;> field_simp <;> ring
  have ret1 : ∀ v ∈ K₁, pj (x A) (pj (x C) v) ∈ K₁ := fun v hv => by
    obtain ⟨r, s, hr, hs, e⟩ := ret A h₂ (o1 _ h2a) h2c (p1 _ h2a _ h2a) AC ne.2.1 v (o1 v hv)
    rw [e]; exact ad1 _ (sm1 v hv r hr) _ (sm1 _ h2a _ (mul_pos hs (p1 _ hv _ h2a)))
  have ret2 : ∀ v ∈ K₂, pj (x B) (pj (x C) v) ∈ K₂ := fun v hv => by
    obtain ⟨r, s, hr, hs, e⟩ := ret B h₃ (o2 _ h3b) h3c (p2 _ h3b _ h3b) BC ne.2.2 v (o2 v hv)
    rw [e]; exact ad2 _ (sm2 v hv r hr) _ (sm2 _ h3b _ (mul_pos hs (p2 _ hv _ h3b)))
  have q1 : ∀ p ∈ P, pj (x A) (s p) ∈ K₁ ∧ pj (x B) (s p) ∈ K₂ ∧ pj (x A) (pj (x C) (s p)) ∈ K₁ ∧ pj (x B) (pj (x C) (s p)) ∈ K₂ := fun p hp => by
    rcases q1' p hp with (h | h) | h
    · exact ⟨by rw [pjid _ h]; exact sm1 _ h _ (self_pos hx A), t12 _ h, ret1 _ h, r1 _ h⟩
    · exact ⟨t21 _ h, by rw [pjid2 _ h]; exact sm2 _ h _ (self_pos hx B), r2 _ h, ret2 _ h⟩
    · exact h
  have diff : ∀ i j, i ≠ j → U i ≠ U j ∧ U i ≠ -U j := by
    have d : ∀ v w : V, v ≠ w → nz (x v) ≠ nz (x w) ∧ nz (x v) ≠ -nz (x w) := fun v w n => by
      have v0 := norm_ne_zero_iff.2 (hx.ne_zero v)
      constructor <;> intro e
      · refine hx.not_parallel w v n.symm (‖x v‖ * ‖x w‖⁻¹) ?_
        have := congrArg (fun z => ‖x v‖ • z) e
        unfold nz at this; simpa [smul_smul, mul_inv_cancel₀ v0] using this
      · refine hx.not_parallel w v n.symm (-(‖x v‖ * ‖x w‖⁻¹)) ?_
        have := congrArg (fun z => ‖x v‖ • z) e
        unfold nz at this; simpa [smul_smul, mul_inv_cancel₀ v0] using this
    have cn : ∀ i j, i ≠ j → c i ≠ c j := by
      intro i j n; fin_cases i <;> fin_cases j
      exacts [(n rfl).elim, ne.1, ne.2.1, ne.1.symm, (n rfl).elim, ne.2.2, ne.2.1.symm, ne.2.2.symm, (n rfl).elim]
    exact fun i j n => d _ _ (cn i j n)
  have pos3 : 0 < ⟪h₁, h₁⟫_ℝ ∧ 0 < ⟪h₂, h₂⟫_ℝ ∧ 0 < ⟪h₃, h₃⟫_ℝ := ⟨p1 _ h1a _ h1a, p1 _ h2a _ h2a, p2 _ h3b _ h3b⟩
  -- the filling without prescriptions
  have start : ∀ (K : Type) (k : K → Fin 3) (a : K → Bool → E), Bases (fun y => U (k y)) a → ∃ s, Fill a s := by
    intro K k a Ba
    have cop : ∀ h : E, 0 < ⟪h, h⟫_ℝ → ⟪x A, h⟫_ℝ = 0 → ⟪x B, h⟫_ℝ = 0 → ⟪x C, h⟫_ℝ = 0 → ∃ s, Fill a s := fun h hh a1 a2 a3 => by
      have h0 : h ≠ 0 := fun e => by rw [e, inner_zero_left] at hh; exact lt_irrefl _ hh
      refine coplanar_fill (C := U) (H := nz h) ⟨un, norm_nz h0, fun i => ?_, UU, diff⟩ k Ba
      have : ⟪x (c i), h⟫_ℝ = 0 := by fin_cases i <;> assumption
      change ⟪nz _, nz _⟫_ℝ = 0; unfold nz; rw [real_inner_smul_left, real_inner_smul_right, this]; ring
    by_cases d1 : ⟪x A, h₃⟫_ℝ = 0
    · exact cop h₃ pos3.2.2 d1 (o2 _ h3b) h3c
    by_cases d2 : ⟪x B, h₂⟫_ℝ = 0
    · exact cop h₂ pos3.2.1 (o1 _ h2a) d2 h2c
    by_cases d3 : ⟪x C, h₁⟫_ℝ = 0
    · exact cop h₁ pos3.1 (o1 _ h1a) (o2 _ h1b) d3
    let h : Fin 3 → E := ![h₃, h₂, h₁]
    have hd : ∀ i, ⟪U i, h i⟫_ℝ ≠ 0 := by
      intro i; change ⟪nz _, _⟫_ℝ ≠ 0; unfold nz; rw [real_inner_smul_left]; refine mul_ne_zero (ni _).ne' ?_
      fin_cases i; exacts [d1, d2, d3]
    have ho : ∀ i j, i ≠ j → ⟪U i, h j⟫_ℝ = 0 := by
      intro i j n; change ⟪nz _, _⟫_ℝ = 0; unfold nz; rw [real_inner_smul_left]; refine mul_eq_zero_of_right _ ?_
      fin_cases i <;> fin_cases j
      exacts [(n rfl).elim, o1 _ h2a, o1 _ h1a, o2 _ h3b, (n rfl).elim, o2 _ h1b, h3c, h2c, (n rfl).elim]
    have hp : ∀ i j, 0 < ⟪h i, h j⟫_ℝ := by
      intro i j; fin_cases i <;> fin_cases j
      exacts [pos3.2.2, by rw [real_inner_comm]; exact g23, by rw [real_inner_comm]; exact g13, g23, pos3.2.1, by rw [real_inner_comm]; exact g12, g13, g12, pos3.1]
    let e : Fin 3 → ℝ := fun i => |⟪U i, h i⟫_ℝ| / ⟪U i, h i⟫_ℝ
    have e2 : ∀ i, e i = 1 ∨ e i = -1 := fun i => by
      rcases lt_or_gt_of_ne (hd i) with g | g
      · right; change |_| / _ = _; rw [abs_of_neg g, neg_div, div_self (hd i)]
      · left; change |_| / _ = _; rw [abs_of_pos g, div_self (hd i)]
    have T : ThreeProjections.Tri (fun i => e i • U i) (fun i => |⟪U i, h i⟫_ℝ|⁻¹ • h i) := by
      have ap : ∀ i, 0 < |⟪U i, h i⟫_ℝ| := fun i => abs_pos.2 (hd i)
      refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
      · change ‖e i • U i‖ = 1
        rcases e2 i with g | g <;> rw [g]
        · rw [one_smul, un]
        · rw [neg_one_smul, norm_neg, un]
      · change ⟪e i • U i, |⟪U j, h j⟫_ℝ|⁻¹ • h j⟫_ℝ = _
        rw [real_inner_smul_left, real_inner_smul_right]
        by_cases ij : i = j
        · subst ij; rw [if_pos rfl]
          have g1 := hd i; have g2 := (ap i).ne'
          change |⟪U i, h i⟫_ℝ| / ⟪U i, h i⟫_ℝ * (|⟪U i, h i⟫_ℝ|⁻¹ * ⟪U i, h i⟫_ℝ) = 1
          generalize ⟪U i, h i⟫_ℝ = d at *
          rw [div_mul_eq_mul_div, ← mul_assoc, mul_inv_cancel₀ g2, one_mul, div_self g1]
        · rw [ho i j ij]; simp [ij]
      · change 0 < ⟪_ • h i, _ • h j⟫_ℝ; rw [real_inner_smul_left, real_inner_smul_right]; have := hp i j; have := ap i; have := ap j; positivity
      · change ⟪e i • U i, e j • U j⟫_ℝ ≠ 0; rw [real_inner_smul_left, real_inner_smul_right]
        have a1 : e i ≠ 0 := by rcases e2 i with g | g <;> rw [g] <;> norm_num
        have a2 : e j ≠ 0 := by rcases e2 j with g | g <;> rw [g] <;> norm_num
        exact mul_ne_zero a1 (mul_ne_zero a2 (UU i j))
    refine T.fill k (a := a) fun y => ?_
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := Ba y
    change IsFrame (e (k y) • U (k y)) _ _
    rcases e2 (k y) with g | g <;> rw [g]
    · rw [one_smul]; exact ⟨b1, b2, b3, b4, b5, b6⟩
    · rw [neg_one_smul]; exact ⟨by rw [norm_neg]; exact b1, b2, b3, by rw [inner_neg_left]; change -⟪U (k y), _⟫_ℝ = 0; rw [b4, neg_zero], by rw [inner_neg_left]; change -⟪U (k y), _⟫_ℝ = 0; rw [b5, neg_zero], b6⟩
  refine lift hx cc hP (by intro i; fin_cases i; exacts [off.1, off.2.1, off.2.2]) fun K k a Ba => ?_
  -- all words
  let K₃ : Set E := {v | pj (x A) v ∈ K₁ ∧ pj (x B) v ∈ K₂ ∧ ⟪x C, v⟫_ℝ = 0 ∧ ∀ q ∈ P, 0 < ⟪v, s q⟫_ℝ}
  let KK : Fin 3 → Set E := ![K₁, K₂, K₃]
  have sm3 : ∀ i, ∀ v ∈ KK i, ∀ r : ℝ, 0 < r → r • v ∈ KK i := by
    intro i; fin_cases i
    · exact sm1
    · exact sm2
    · rintro v ⟨a1, a2, a3, a4⟩ r hr
      exact ⟨by rw [pjs]; exact sm1 _ a1 r hr, by rw [pjs]; exact sm2 _ a2 r hr, by rw [real_inner_smul_right, a3, mul_zero], fun q hq => by rw [real_inner_smul_left]; exact mul_pos hr (a4 q hq)⟩
  have AA := self_pos hx A; have BB := self_pos hx B; have CC := self_pos hx C
  have back1 : ∀ v ∈ K₁, ∀ q ∈ P, 0 < ⟪v, s q⟫_ℝ := fun v hv q hq => by
    have := p1 _ hv _ (q1 q hq).1
    rw [(pj_adj _ _ _).2, o1 v hv, mul_zero, sub_zero] at this
    rw [real_inner_comm]; exact (mul_pos_iff_of_pos_left AA).1 this
  have back2 : ∀ v ∈ K₂, ∀ q ∈ P, 0 < ⟪v, s q⟫_ℝ := fun v hv q hq => by
    have := p2 _ hv _ (q1 q hq).2.1
    rw [(pj_adj _ _ _).2, o2 v hv, mul_zero, sub_zero] at this
    rw [real_inner_comm]; exact (mul_pos_iff_of_pos_left BB).1 this
  have oC : ∀ v, ⟪x C, pj (x C) v⟫_ℝ = 0 := fun v => by rw [(pj_adj _ _ _).2, real_inner_comm (x C) v]; ring
  have to3 : ∀ v, (v ∈ K₁ ∨ v ∈ K₂) → pj (x C) v ∈ K₃ := by
    rintro v (hv | hv)
    · refine ⟨ret1 v hv, r1 v hv, oC v, fun q hq => ?_⟩
      have t := p1 _ hv _ (q1 q hq).2.2.1
      rw [(pj_adj _ _ _).2, o1 v hv, mul_zero, sub_zero] at t
      have t := (mul_pos_iff_of_pos_left AA).1 t
      rw [(pj_adj _ _ _).1] at t; rw [(pj_adj _ _ _).1, real_inner_comm (s q) v, mul_comm ⟪x C, v⟫_ℝ]; exact t
    · refine ⟨r2 v hv, ret2 v hv, oC v, fun q hq => ?_⟩
      have t := p2 _ hv _ (q1 q hq).2.2.2
      rw [(pj_adj _ _ _).2, o2 v hv, mul_zero, sub_zero] at t
      have t := (mul_pos_iff_of_pos_left BB).1 t
      rw [(pj_adj _ _ _).1] at t; rw [(pj_adj _ _ _).1, real_inner_comm (s q) v, mul_comm ⟪x C, v⟫_ℝ]; exact t
  have q2 : ∀ p ∈ P, ∀ q ∈ P, 0 < ⟪pj (x C) (s p), s q⟫_ℝ := fun p hp q hq => by
    by_cases a : s p ∈ K₁ ∨ s p ∈ K₂
    · exact (to3 _ a).2.2.2 q hq
    by_cases b : s q ∈ K₁ ∨ s q ∈ K₂
    · have := (to3 _ b).2.2.2 p hp
      rw [(pj_adj _ _ _).1] at this ⊢; rw [real_inner_comm (s q) (s p), mul_comm ⟪x C, s p⟫_ℝ]; exact this
    exact q2' p hp q hq a b
  have go : ∀ p ∈ P, ∀ l : List (Fin 3), ∀ i, pr U (i :: l) (s p) ∈ KK i := by
    intro p hp l
    induction l with
    | nil =>
      intro i; change proj (U i) (s p) ∈ _; rw [pp]; refine sm3 i _ ?_ _ (pos2 i)
      obtain ⟨a1, a2, a3, a4⟩ := q1 p hp
      fin_cases i
      exacts [a1, a2, ⟨a3, a4, oC _, fun q hq => q2 p hp q hq⟩]
    | cons j l ih =>
      intro i; change proj (U i) (pr U (j :: l) (s p)) ∈ _; rw [pp]; refine sm3 i _ ?_ _ (pos2 i)
      have h := ih j
      generalize pr U (j :: l) (s p) = v at *
      fin_cases i <;> fin_cases j
      · change pj (x A) v ∈ K₁; rw [pjid v h]; exact sm1 v h _ AA
      · exact t21 v h
      · exact h.1
      · exact t12 v h
      · change pj (x B) v ∈ K₂; rw [pjid2 v h]; exact sm2 v h _ BB
      · exact h.2.1
      · exact to3 v (Or.inl h)
      · exact to3 v (Or.inr h)
      · have e : pj (x C) v = ⟪x C, x C⟫_ℝ • v := by unfold pj; rw [h.2.2.1, zero_smul, sub_zero]
        change pj (x C) v ∈ K₃; rw [e]; exact sm3 2 v h _ CC
  have words : ∀ p ∈ P, ∀ q ∈ P, ∀ l : List (Fin 3), l ≠ [] → 0 < ⟪s q, pr U l (s p)⟫_ℝ := by
    intro p hp q hq l hl
    obtain ⟨i, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    have h := go p hp l i
    rw [real_inner_comm]
    generalize pr U (i :: l) (s p) = v at *
    fin_cases i
    exacts [back1 v h q hq, back2 v h q hq, h.2.2.2 q hq]
  have prs : ∀ (l : List (Fin 3)) (r : ℝ) (v : E), pr U l (r • v) = r • pr U l v := fun l r v => by
    induction l with
    | nil => rfl
    | cons i l ih => change proj _ (pr U l _) = r • proj _ (pr U l _); rw [ih]; unfold proj; rw [real_inner_smul_right]; module
  have words' : ∀ p ∈ P, ∀ q ∈ P, ∀ l : List (Fin 3), l ≠ [] → ⟪x q, pr U l (x p)⟫_ℝ ≠ 0 := fun p hp q hq l hl e => by
    obtain ⟨ε, -, h⟩ := hs p hp; obtain ⟨δ, -, h'⟩ := hs q hq
    have := words p hp q hq l hl
    rw [h, h', prs, real_inner_smul_left, real_inner_smul_right, e] at this; simp at this
  obtain ⟨s0, hs0⟩ := start K k a Ba
  obtain ⟨t, t1, t2⟩ := (exact (S := x '' P) Ba (fun _ _ => UU _ _) (by
    rintro _ ⟨p, hp, rfl⟩ y e
    exact words' p hp p hp [k y] (by simp) (by change ⟪_, proj (U (k y)) (x p)⟫_ℝ = 0; rw [e, inner_zero_right])) (by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    by_cases e : q = p
    · subst e; exact (self_pos hx q).ne'
    · exact hP q hq p hp e) ⟨s0, hs0⟩).2 (by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ l hl _
    rw [pr_map (C := U) k]; exact words' p hp q hq (l.map k) (by simpa using hl))
  exact ⟨t, t1, fun p hp => t2 _ ⟨p, hp, rfl⟩⟩

/-- **Dropping three of the five** by `third_star`.  `j` the prescribed axis, a multiple of `f`, which lies in one of the two cones; `ε` the signs of the two kept rays. -/
theorem drop_three (k : Five x F t₀ single z ax) {m n o : Fin 5} (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o) {j : Fin 3} (hj : ∀ p, p ≠ m → p ≠ n → p ≠ o → single p ≠ some j)
    (K₁ K₂ : Set E) (sm1 : ∀ v ∈ K₁, ∀ r : ℝ, 0 < r → r • v ∈ K₁) (sm2 : ∀ v ∈ K₂, ∀ r : ℝ, 0 < r → r • v ∈ K₂) (ad1 : ∀ v ∈ K₁, ∀ w ∈ K₁, v + w ∈ K₁) (ad2 : ∀ v ∈ K₂, ∀ w ∈ K₂, v + w ∈ K₂)
    (o1 : ∀ v ∈ K₁, ⟪x (z m), v⟫_ℝ = 0) (o2 : ∀ v ∈ K₂, ⟪x (z n), v⟫_ℝ = 0) (p1 : ∀ v ∈ K₁, ∀ w ∈ K₁, 0 < ⟪v, w⟫_ℝ) (p2 : ∀ v ∈ K₂, ∀ w ∈ K₂, 0 < ⟪v, w⟫_ℝ)
    (t12 : ∀ v ∈ K₁, pj (x (z n)) v ∈ K₂) (t21 : ∀ v ∈ K₂, pj (x (z m)) v ∈ K₁) (r1 : ∀ v ∈ K₁, pj (x (z n)) (pj (x (z o)) v) ∈ K₂) (r2 : ∀ v ∈ K₂, pj (x (z m)) (pj (x (z o)) v) ∈ K₁)
    (h₁ h₂ h₃ : E) (n1 : h₁ ∈ K₁ ∧ h₁ ∈ K₂) (n2 : h₂ ∈ K₁ ∧ ⟪x (z o), h₂⟫_ℝ = 0) (n3 : h₃ ∈ K₂ ∧ ⟪x (z o), h₃⟫_ℝ = 0)
    (f : E) (hf : ∃ κ : ℝ, κ ≠ 0 ∧ x (ax j) = κ • f) (fK : f ∈ K₁ ∨ f ∈ K₂) (ε : Fin 5 → ℝ) (e0 : ∀ p, ε p ≠ 0)
    (q1 : ∀ p, p ≠ m → p ≠ n → p ≠ o → pj (x (z m)) (ε p • x (z p)) ∈ K₁ ∧ pj (x (z n)) (ε p • x (z p)) ∈ K₂ ∧ pj (x (z m)) (pj (x (z o)) (ε p • x (z p))) ∈ K₁ ∧ pj (x (z n)) (pj (x (z o)) (ε p • x (z p))) ∈ K₂)
    (q2 : ∀ p q, p ≠ m → p ≠ n → p ≠ o → q ≠ m → q ≠ n → q ≠ o → p < q → 0 < ε p * ε q * (⟪x (z o), x (z o)⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪x (z o), x (z p)⟫_ℝ * ⟪x (z o), x (z q)⟫_ℝ)) : False := by
  classical
  have hx := k.sys.rays
  let kept : Fin 5 → Prop := fun p => p ≠ m ∧ p ≠ n ∧ p ≠ o
  let P : Set V := {a | (∃ p, kept p ∧ a = z p) ∨ a = ax j}
  have hP : NoRightAngle x P := by
    rintro _ (⟨p, hp, rfl⟩ | rfl) _ (⟨q, hq, rfl⟩ | rfl) n
    · exact k.non p q fun e => n (by rw [e])
    · exact fun e => hj p hp.1 hp.2.1 hp.2.2 ((k.block p j).1 e)
    · exact fun e => hj q hq.1 hq.2.1 hq.2.2 ((k.block q j).1 (isy e))
    · exact (n rfl).elim
  have offt := k.off single_two
  have off : ∀ c : Fin 5, (c = m ∨ c = n ∨ c = o) → z c ∉ P := by
    rintro c hc (⟨p, hp, e⟩ | e)
    · have := (by_contra fun h => k.inj c p h e : c = p); subst this
      rcases hc with h | h | h; exacts [hp.1 h, hp.2.1 h, hp.2.2 h]
    · exact offt c (by rw [e]; exact k.mem j)
  obtain ⟨κ, κ0, hκ⟩ := hf
  let s : V → E := fun v => if h : ∃ p, z p = v then ε h.choose • x v else f
  have sz : ∀ p, s (z p) = ε p • x (z p) := fun p => by
    have h : ∃ q, z q = z p := ⟨p, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos h]; congr 2
    by_contra e; exact k.inj _ _ e h.choose_spec
  have sa : s (ax j) = f := by
    change dite _ _ _ = _
    rw [dif_neg]; rintro ⟨p, h⟩; exact offt p (by rw [h]; exact k.mem j)
  have mo' := k.non m o mo; have no' := k.non n o no
  have AA := self_pos hx (z m); have BB := self_pos hx (z n)
  refine k.refute single_two (third_star hx ⟨k.inj _ _ mn, k.inj _ _ mo, k.inj _ _ no⟩ (k.non m n mn) mo' no' hP ⟨off m (Or.inl rfl), off n (Or.inr (Or.inl rfl)), off o (Or.inr (Or.inr rfl))⟩
    sm1 sm2 ad1 ad2 o1 o2 p1 p2 t12 t21 r1 r2 n1 n2 n3 s ?_ ?_ ?_ ?_) (fun p => ?_) (Or.inl ⟨j, Or.inr rfl⟩)
  · rintro _ (⟨p, hp, rfl⟩ | rfl)
    · exact ⟨_, e0 p, sz p⟩
    · exact ⟨κ⁻¹, inv_ne_zero κ0, by rw [sa, hκ, smul_smul, inv_mul_cancel₀ κ0, one_smul]⟩
  · rintro _ (⟨p, hp, rfl⟩ | rfl)
    · rw [sz]; exact Or.inr (q1 p hp.1 hp.2.1 hp.2.2)
    · rw [sa]; exact Or.inl fK
  · rintro _ (⟨p, hp, rfl⟩ | rfl) _ (⟨q, hq, rfl⟩ | rfl) pK qK
    · rw [sz, sz, (pj_adj _ _ _).1]; simp only [real_inner_smul_left, real_inner_smul_right]
      have w : ∀ p q, kept p → kept q → p < q → 0 < ε p * ε q * (⟪x (z o), x (z o)⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪x (z o), x (z p)⟫_ℝ * ⟪x (z o), x (z q)⟫_ℝ) := fun p q hp hq h => q2 p q hp.1 hp.2.1 hp.2.2 hq.1 hq.2.1 hq.2.2 h
      rcases lt_trichotomy p q with h | h | h
      · have := w p q hp hq h; linarith
      · subst h
        have cs := cs_lt hx (k.inj o p (Ne.symm hp.2.2))
        have : 0 < ε p * ε p := mul_self_pos.2 (e0 p)
        have := mul_pos this (sub_pos.2 cs); linarith
      · have := w q p hq hp h; rw [real_inner_comm (x (z p)) (x (z q))] at this; linarith
    · rw [sa] at qK; exact (qK fK).elim
    · rw [sa] at pK; exact (pK fK).elim
    · rw [sa] at pK; exact (pK fK).elim
  · trivial
  · by_cases h1 : p = m
    · exact Or.inr ⟨0, by rw [h1]; rfl⟩
    by_cases h2 : p = n
    · exact Or.inr ⟨1, by rw [h2]; rfl⟩
    by_cases h3 : p = o
    · exact Or.inr ⟨2, by rw [h3]; rfl⟩
    exact Or.inl (Or.inl ⟨p, ⟨h1, h2, h3⟩, rfl⟩)

/-! ### Cones of slopes -/

/-- The positive multiples of `u + q v` for slopes `q` from `a` to `b`. -/
def Cone (u v : E) (a b : ℝ) : Set E := {w | ∃ κ q : ℝ, 0 < κ ∧ a ≤ q ∧ q ≤ b ∧ w = κ • (u + q • v)}

theorem Cone.smul {u v : E} {a b : ℝ} : ∀ w ∈ Cone u v a b, ∀ r : ℝ, 0 < r → r • w ∈ Cone u v a b := by
  rintro _ ⟨κ, q, h, h1, h2, rfl⟩ r hr
  exact ⟨r * κ, q, mul_pos hr h, h1, h2, by rw [smul_smul]⟩

theorem Cone.add {u v : E} {a b : ℝ} : ∀ w ∈ Cone u v a b, ∀ w' ∈ Cone u v a b, w + w' ∈ Cone u v a b := by
  rintro _ ⟨κ, q, h, h1, h2, rfl⟩ _ ⟨κ', q', h', h1', h2', rfl⟩
  have s : 0 < κ + κ' := add_pos h h'
  refine ⟨κ + κ', (κ * q + κ' * q') / (κ + κ'), s, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ s]; have := mul_le_mul_of_nonneg_left h1 h.le; have := mul_le_mul_of_nonneg_left h1' h'.le; linarith
  · rw [div_le_iff₀ s]; have := mul_le_mul_of_nonneg_left h2 h.le; have := mul_le_mul_of_nonneg_left h2' h'.le; linarith
  · have : (κ + κ') * ((κ * q + κ' * q') / (κ + κ')) = κ * q + κ' * q' := mul_div_cancel₀ _ s.ne'
    symm; rw [smul_add, smul_smul, this]; module

theorem Cone.perp {u v c : E} {a b : ℝ} (hu : ⟪c, u⟫_ℝ = 0) (hv : ⟪c, v⟫_ℝ = 0) : ∀ w ∈ Cone u v a b, ⟪c, w⟫_ℝ = 0 := by
  rintro _ ⟨κ, q, -, -, -, rfl⟩; rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, hu, hv]; ring

/-- Products in a cone are positive if the product of the ends is, for `u ⊥ v`. -/
theorem Cone.pos {u v : E} {a b : ℝ} (o : ⟪u, v⟫_ℝ = 0) (a0 : a ≤ 0) (b0 : 0 ≤ b) (h : 0 < ⟪u, u⟫_ℝ + a * b * ⟪v, v⟫_ℝ) : ∀ w ∈ Cone u v a b, ∀ w' ∈ Cone u v a b, 0 < ⟪w, w'⟫_ℝ := by
  rintro _ ⟨κ, q, k, h1, h2, rfl⟩ _ ⟨κ', q', k', h1', h2', rfl⟩
  have e : ⟪κ • (u + q • v), κ' • (u + q' • v)⟫_ℝ = κ * κ' * (⟪u, u⟫_ℝ + q * q' * ⟪v, v⟫_ℝ) := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, o, real_inner_comm u v]; ring
  rw [e]
  have vv : 0 ≤ ⟪v, v⟫_ℝ := real_inner_self_nonneg
  have : a * b ≤ q * q' := by
    rcases le_total 0 q with z | z <;> rcases le_total 0 q' with z' | z'
    · have := mul_nonneg z z'; have := mul_nonpos_of_nonpos_of_nonneg a0 b0; linarith
    · have := mul_le_mul_of_nonneg_left h1' z; have := mul_le_mul_of_nonpos_right h2 a0; linarith
    · have := mul_le_mul_of_nonneg_right h1 z'; have := mul_le_mul_of_nonpos_left h2' a0; linarith
    · have := mul_nonneg_of_nonpos_of_nonpos z z'; have := mul_nonpos_of_nonpos_of_nonneg a0 b0; linarith
  have := mul_le_mul_of_nonneg_right this vv
  exact mul_pos (mul_pos k k') (by linarith)

end FirstTypes
