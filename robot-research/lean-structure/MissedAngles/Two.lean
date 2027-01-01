import MissedAngles.Statement

/-! # One and two missed bases (088, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles ForcedProjections RepeatedSupports

namespace MissedAngles

variable {S : Set E} {e f g : Fin 3 → E} {p q s t : E} {m : ℝ}

theorem frame_of (he : Orthonormal ℝ e) : IsFrame (e 0) (e 1) (e 2) :=
  ⟨he.1 0, he.1 1, he.1 2, he.2 (by decide), he.2 (by decide), he.2 (by decide)⟩

theorem perm (he : Orthonormal ℝ e) (σ : Equiv.Perm (Fin 3)) : Orthonormal ℝ (e ∘ σ) := he.comp σ σ.injective

/-- **Three blockers of a base**: the product of the three overlaps is at most 1/8. -/
theorem product_bound (he : Orthonormal ℝ e) {a b c : E} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (nc : ‖c‖ = 1) (ha : ⟪a, e 0⟫_ℝ = 0) (hb : ⟪b, e 1⟫_ℝ = 0)
    (hc : ⟪c, e 2⟫_ℝ = 0) : |⟪a, b⟫_ℝ| * |⟪a, c⟫_ℝ| * |⟪b, c⟫_ℝ| ≤ 1 / 8 := by
  have F := frame_of he
  have i1 := unit_sq F na; have i2 := unit_sq F nb; have i3 := unit_sq F nc
  rw [F.inner a b, F.inner a c, F.inner b c, ha, hb, hc]
  rw [ha] at i1; rw [hb] at i2; rw [hc] at i3
  generalize ⟪a, e 1⟫_ℝ = a1 at *; generalize ⟪a, e 2⟫_ℝ = a2 at *
  generalize ⟪b, e 0⟫_ℝ = b0 at *; generalize ⟪b, e 2⟫_ℝ = b2 at *
  generalize ⟪c, e 0⟫_ℝ = c0 at *; generalize ⟪c, e 1⟫_ℝ = c1 at *
  have k : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → |u * v| ≤ 1 / 2 := fun u v h => abs_le.2 ⟨by nlinarith [sq_nonneg (u + v)], by nlinarith [sq_nonneg (u - v)]⟩
  have k1 := k a1 a2 (by linarith); have k2 := k b0 b2 (by linarith); have k3 := k c0 c1 (by linarith)
  have e1 : |0 * b0 + a1 * 0 + a2 * b2| * |0 * c0 + a1 * c1 + a2 * 0| * |b0 * c0 + 0 * c1 + b2 * 0| = |a1 * a2| * |b0 * b2| * |c0 * c1| := by
    rw [← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul]; congr 1; ring
  rw [e1]
  have := mul_le_mul (mul_le_mul k1 k2 (abs_nonneg _) (by norm_num)) k3 (abs_nonneg _) (by norm_num)
  linarith

/-- **One missed base** (088): if no ray of the base can be added, two members have overlap at most 1/2. -/
theorem one_base (hS : Units S) (he : Orthonormal ℝ e) (h : ∀ i, ¬Avail S (e i)) : ∃ a ∈ S, ∃ b ∈ S, |⟪a, b⟫_ℝ| ≤ 1 / 2 := by
  simp only [Avail] at h; push Not at h
  obtain ⟨a, ha, a0⟩ := h 0; obtain ⟨b, hb, b0⟩ := h 1; obtain ⟨c, hc, c0⟩ := h 2
  have k := product_bound he (hS a ha) (hS b hb) (hS c hc) a0 b0 c0
  by_contra hn
  push Not at hn
  have k1 := hn a ha b hb; have k2 := hn a ha c hc; have k3 := hn b hb c hc
  have := mul_lt_mul'' (mul_lt_mul'' k1 k2 (by norm_num) (by norm_num)) k3 (by norm_num) (by norm_num)
  linarith

/-- In a base, a unit vector at a right angle to two members is the third up to sign. -/
theorem third_axis (he : Orthonormal ℝ e) {v : E} (nv : ‖v‖ = 1) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h1 : ⟪v, e i⟫_ℝ = 0) (h2 : ⟪v, e j⟫_ℝ = 0) :
    v = e k ∨ v = -e k := by
  have F : IsFrame (e i) (e j) (e k) := ⟨he.1 i, he.1 j, he.1 k, he.2 ij, he.2 ik, he.2 jk⟩
  have r := F.repr v
  have n := unit_sq F nv
  rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add] at r
  rw [h1, h2] at n
  have : ⟪v, e k⟫_ℝ = 1 ∨ ⟪v, e k⟫_ℝ = -1 := by
    have : (⟪v, e k⟫_ℝ - 1) * (⟪v, e k⟫_ℝ + 1) = 0 := by linear_combination n
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases this with c | c <;> rw [c] at r
  · exact Or.inl (by rw [r, one_smul])
  · exact Or.inr (by rw [r, neg_one_smul])

/-- Two bases, neither blocked, without a compatible choice: one available ray in each, at a right angle, and the other slots are blocked. -/
theorem single (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) (h1 : ∃ i, Avail S (e i)) (h2 : ∃ j, Avail S (f j))
    (h : ∀ i j, Avail S (e i) → Avail S (f j) → ⟪e i, f j⟫_ℝ = 0) :
    ∃ i j, Avail S (e i) ∧ Avail S (f j) ∧ ⟪e i, f j⟫_ℝ = 0 ∧ (∀ k, k ≠ i → ¬Avail S (e k)) ∧ ∀ k, k ≠ j → ¬Avail S (f k) := by
  have key : ∀ {e f : Fin 3 → E}, Orthonormal ℝ e → Orthonormal ℝ f → (∀ i j, Avail S (e i) → Avail S (f j) → ⟪e i, f j⟫_ℝ = 0) →
      ∀ i j, Avail S (e i) → Avail S (f j) → ∀ k, k ≠ i → ¬Avail S (e k) := by
    intro e f he hf h i j ai aj k ki ak
    obtain ⟨l, li, lk⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ k := (by decide : ∀ i k : Fin 3, ∃ l, l ≠ i ∧ l ≠ k) i k
    have h1 := h i j ai aj; have h2 := h k j ak aj
    rw [real_inner_comm] at h1 h2
    have t := third_axis he (hf.1 j) ki.symm li.symm lk.symm h1 h2
    have al : Avail S (e l) := by
      intro s hs z
      refine aj s hs ?_
      rcases t with t | t <;> rw [t]
      · exact z
      · rw [inner_neg_right, z, neg_zero]
    have h3 := h l j al aj
    have n := hf.1 j
    rcases t with t | t <;> rw [t] at h3
    · rw [real_inner_self_eq_norm_sq, he.1 l] at h3; norm_num at h3
    · rw [inner_neg_right, real_inner_self_eq_norm_sq, he.1 l] at h3; norm_num at h3
  obtain ⟨i, ai⟩ := h1; obtain ⟨j, aj⟩ := h2
  exact ⟨i, j, ai, aj, h i j ai aj, key he hf h i j ai aj, key hf he (fun a b ha hb => by rw [real_inner_comm]; exact h b a hb ha) j i aj ai⟩

/-- The same in the form of `TwoBases`. -/
theorem contacts (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) (h1 : ∃ i, Avail S (e i)) (h2 : ∃ j, Avail S (f j))
    (h : ∀ i j, Avail S (e i) → Avail S (f j) → ⟪e i, f j⟫_ℝ = 0) :
    ∃ σ τ : Equiv.Perm (Fin 3), Avail S (e (σ 0)) ∧ Avail S (f (τ 0)) ∧ ∃ p ∈ S, ∃ q ∈ S, ∃ s ∈ S, ∃ t ∈ S, TwoBases p q s t (e ∘ σ) (f ∘ τ) := by
  obtain ⟨i, j, ai, aj, o, bi, bj⟩ := single he hf h1 h2 h
  have n : ∀ i : Fin 3, Equiv.swap 0 i 1 ≠ i ∧ Equiv.swap 0 i 2 ≠ i := by decide
  have z : ∀ i : Fin 3, Equiv.swap 0 i 0 = i := by decide
  have b1 := bi _ (n i).1; have b2 := bi _ (n i).2; have b3 := bj _ (n j).1; have b4 := bj _ (n j).2
  simp only [Avail] at b1 b2 b3 b4; push Not at b1 b2 b3 b4
  obtain ⟨p, hp, p0⟩ := b1; obtain ⟨q, hq, q0⟩ := b2; obtain ⟨s, hs, s0⟩ := b3; obtain ⟨t, ht, t0⟩ := b4
  have pe := perm he (Equiv.swap 0 i); have pf := perm hf (Equiv.swap 0 j)
  exact ⟨Equiv.swap 0 i, Equiv.swap 0 j, by rw [z]; exact ai, by rw [z]; exact aj, p, hp, q, hq, s, hs, t, ht,
    ⟨fun i => pe.ne_zero i, fun i => pf.ne_zero i, fun _ _ n => pe.2 n, fun _ _ n => pf.2 n, by simp only [Function.comp, z]; exact o, p0, q0, s0, t0⟩⟩

theorem swapF (h : TwoBases p q s t f g) : TwoBases q p s t (f ∘ Equiv.swap 1 2) g :=
  ⟨fun _ => h.f_ne _, h.g_ne, fun _ _ n => h.f_orth _ _ fun e => n ((Equiv.swap 1 2).injective e), h.g_orth, h.xy, h.qv, h.pu, h.sw, h.tz⟩

theorem swapG (h : TwoBases p q s t f g) : TwoBases p q t s f (g ∘ Equiv.swap 1 2) :=
  ⟨h.f_ne, fun _ => h.g_ne _, h.f_orth, fun _ _ n => h.g_orth _ _ fun e => n ((Equiv.swap 1 2).injective e), h.xy, h.pu, h.qv, h.tz, h.sw⟩

theorem not_different (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (h : ¬Different p q) : ∃ c : ℝ, |c| = 1 ∧ q = c • p := by
  unfold Different at h; push Not at h
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_, hc⟩
  have := congrArg norm hc
  rw [norm_smul, np, nq, mul_one, Real.norm_eq_abs] at this
  exact this.symm

/-- **Section 2, a repeated blocker**: if the three overlaps are at least `μ`, they are all equal to `μ`. -/
theorem repeated (hm : IsMu m) (h : TwoBases p q p t f g) (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (nt : ‖t‖ = 1) (h1 : m ≤ |⟪p, q⟫_ℝ|) (h2 : m ≤ |⟪p, t⟫_ℝ|)
    (h3 : m ≤ |⟪q, t⟫_ℝ|) : |⟪p, q⟫_ℝ| = m ∧ |⟪p, t⟫_ℝ| = m ∧ |⟪q, t⟫_ℝ| = m := by
  obtain ⟨a, a1, ha⟩ := sign_of (x := ⟪p, q⟫_ℝ)
  obtain ⟨b, b1, hb⟩ := sign_of (x := ⟪p, t⟫_ℝ)
  have pos := triple_pos hm np nq nt h1 h2 h3
  have e3 : a * b * ⟪q, t⟫_ℝ = |⟪q, t⟫_ℝ| := by
    have n : 0 ≤ a * b * ⟪q, t⟫_ℝ := by
      have p1 : 0 < |⟪p, q⟫_ℝ| := hm.1.trans_le h1
      have p2 : 0 < |⟪p, t⟫_ℝ| := hm.1.trans_le h2
      have a2 : a ^ 2 = 1 := by rw [← sq_abs, a1, one_pow]
      have b2 : b ^ 2 = 1 := by rw [← sq_abs, b1, one_pow]
      have : 0 ≤ (a * b * ⟪q, t⟫_ℝ) * (|⟪p, q⟫_ℝ| * |⟪p, t⟫_ℝ|) := by
        rw [← ha, ← hb]
        have : (a * b * ⟪q, t⟫_ℝ) * (a * ⟪p, q⟫_ℝ * (b * ⟪p, t⟫_ℝ)) = a ^ 2 * b ^ 2 * (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ) := by ring
        rw [this, a2, b2]; linarith
      exact nonneg_of_mul_nonneg_left this (mul_pos p1 p2)
    rw [← abs_of_nonneg n, abs_mul, abs_mul, a1, b1, one_mul, one_mul]
  have B := h.scale 1 a 1 b
  rw [one_smul] at B
  have na : ‖a • q‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, a1, nq, one_mul]
  have nb : ‖b • t‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, b1, nt, one_mul]
  obtain ⟨l, r, l1, l2, r1, r2, -, -, k1, k2, -⟩ := exists_lambda hm
  have fam := family B np na np nb (l := l) (by linarith) (by linarith) 1 r 1 r
  simp only [real_inner_smul_left, real_inner_smul_right, inner_self_one np] at fam
  rw [real_inner_comm p q, ha, hb, show b * (a * ⟪q, t⟫_ℝ) = a * b * ⟪q, t⟫_ℝ by ring, e3] at fam
  obtain ⟨b1', b2'⟩ := hm.bounds
  generalize |⟪p, q⟫_ℝ| = A at *; generalize |⟪p, t⟫_ℝ| = C at *; generalize |⟪q, t⟫_ℝ| = D at *
  have w1 : 0 < (1 - 2 * l ^ 2) * r + l * r := by nlinarith
  have w2 : 0 < l * r ^ 2 := by positivity
  have z : 2 + 2 * r ^ 2 - 2 * (1 - 2 * l ^ 2) * (2 * r * m) - 2 * l * (1 + 2 * r * m + r ^ 2 * m) = 0 := by
    have : (1 - 2 * l ^ 2 + l) = (1 - l) * (1 + 2 * l) := by ring
    linear_combination 2 * k2 - 4 * (1 - l) * k1
  have key : ((1 - 2 * l ^ 2) * r + l * r) * ((A - m) + (C - m)) + l * r ^ 2 * (D - m) ≤ 0 := by nlinarith
  have d1 : 0 ≤ A - m := by linarith
  have d2 : 0 ≤ C - m := by linarith
  have d3 : 0 ≤ D - m := by linarith
  have t1 := mul_nonneg w1.le (add_nonneg d1 d2)
  have t2 := mul_nonneg w2.le d3
  have s1 : (A - m) + (C - m) = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) t1)).resolve_left w1.ne'
  have s2 : D - m = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) t2)).resolve_left w2.ne'
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Two missed bases** (the theorem of 088).  If no compatible choice exists in two bases, then two members of `S` have overlap below `μ`, or three members have
all their overlaps equal to `μ`, and one of these blocks a slot in each of the bases. -/
theorem two_bases (hm : IsMu m) (hS : Units S) (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (h : ∀ i j, Avail S (e i) → Avail S (f j) → ⟪e i, f j⟫_ℝ = 0) :
    (∃ a ∈ S, ∃ b ∈ S, |⟪a, b⟫_ℝ| < m) ∨ ∃ p ∈ S, ∃ q ∈ S, ∃ t ∈ S, |⟪p, q⟫_ℝ| = m ∧ |⟪p, t⟫_ℝ| = m ∧ |⟪q, t⟫_ℝ| = m ∧
      (∃ i, ⟪p, e i⟫_ℝ = 0) ∧ ∃ j, ⟪p, f j⟫_ℝ = 0 := by
  have hb := hm.bounds
  by_cases h1 : ∃ i, Avail S (e i)
  swap
  · push Not at h1
    obtain ⟨a, ha, b, hb', k⟩ := one_base hS he h1
    exact Or.inl ⟨a, ha, b, hb', by linarith⟩
  by_cases h2 : ∃ i, Avail S (f i)
  swap
  · push Not at h2
    obtain ⟨a, ha, b, hb', k⟩ := one_base hS hf h2
    exact Or.inl ⟨a, ha, b, hb', by linarith⟩
  obtain ⟨σ, τ, ax, ay, p, hp, q, hq, s, hs, t, ht, B⟩ := contacts he hf h1 h2 h
  have np := hS p hp; have nq := hS q hq; have ns := hS s hs; have nt := hS t ht
  have pe := perm he σ; have pf := perm hf τ
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2⟩ := hn
  -- the two blockers in one base are different
  have pq : Different p q := by
    by_contra d
    obtain ⟨c, c1, rfl⟩ := not_different np nq d
    have c0 : c ≠ 0 := by rintro rfl; simp at c1
    have z : ⟪p, (e ∘ σ) 2⟫_ℝ = 0 := by have := B.qv; rw [real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left c0
    refine ay p hp ?_
    have xy : ⟪(e ∘ σ) 0, (f ∘ τ) 0⟫_ℝ = 0 := B.xy
    rcases third_axis pe np (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) B.pu z with r | r <;> rw [r]
    · exact xy
    · rw [inner_neg_left]; rw [neg_eq_zero]; exact xy
  have st : Different s t := by
    by_contra d
    obtain ⟨c, c1, rfl⟩ := not_different ns nt d
    have c0 : c ≠ 0 := by rintro rfl; simp at c1
    have z : ⟪s, (f ∘ τ) 2⟫_ℝ = 0 := by have := B.tz; rw [real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left c0
    refine ax s hs ?_
    have xy : ⟪(f ∘ τ) 0, (e ∘ σ) 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact B.xy
    rcases third_axis pf ns (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) B.sw z with r | r <;> rw [r]
    · exact xy
    · rw [inner_neg_left]; rw [neg_eq_zero]; exact xy
  -- a blocker used in both bases
  have rep : ∀ {p q s t : E} {f' g' : Fin 3 → E}, p ∈ S → q ∈ S → s ∈ S → t ∈ S → TwoBases p q s t f' g' → (∃ i, f' 1 = e i) → (∃ j, g' 1 = f j) → ¬Different p s → False := by
    intro p q s t f' g' hp hq hs ht B hi hj d
    obtain ⟨c, c1, rfl⟩ := not_different (hS p hp) (hS s hs) d
    have cc : c * c = 1 := by have : c ^ 2 = 1 := by rw [← sq_abs, c1, one_pow]
                              linarith
    have B' := B.scale 1 1 c 1
    rw [one_smul, one_smul, one_smul, smul_smul, cc, one_smul] at B'
    obtain ⟨r1, r2, r3⟩ := repeated hm B' (hS p hp) (hS q hq) (hS t ht) (n1 p hp q hq) (n1 p hp t ht) (n1 q hq t ht)
    obtain ⟨i, hi⟩ := hi; obtain ⟨j, hj⟩ := hj
    exact n2 p hp q hq t ht r1 r2 r3 ⟨i, hi ▸ B'.pu⟩ j (hj ▸ B'.sw)
  have ps : Different p s := by by_contra d; exact rep hp hq hs ht B ⟨_, rfl⟩ ⟨_, rfl⟩ d
  have pt : Different p t := by by_contra d; exact rep hp hq ht hs (swapG B) ⟨_, rfl⟩ ⟨_, rfl⟩ d
  have qs : Different q s := by by_contra d; exact rep hq hp hs ht (swapF B) ⟨_, rfl⟩ ⟨_, rfl⟩ d
  have qt : Different q t := by by_contra d; exact rep hq hp ht hs (swapF (swapG B)) ⟨_, rfl⟩ ⟨_, rfl⟩ d
  have k := four_angles hm B np nq ns nt pq ps pt qs qt st
  have := n1 p hp q hq; have := n1 p hp s hs; have := n1 p hp t ht; have := n1 q hq s hs; have := n1 q hq t ht; have := n1 s hs t ht
  rcases k with k | k | k | k | k | k <;> linarith

/-- **If only two rays suffice as witnesses, their overlap is at most 1/3.** -/
theorem two_witnesses {P Q : E} (nP : ‖P‖ = 1) (nQ : ‖Q‖ = 1) (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (h : ∀ i j, Avail {P, Q} (e i) → Avail {P, Q} (f j) → ⟪e i, f j⟫_ℝ = 0) : |⟪P, Q⟫_ℝ| ≤ 1 / 3 := by
  have hS : Units ({P, Q} : Set E) := by rintro s (rfl | rfl) <;> assumption
  -- a base cannot be blocked by two rays at overlap above 0; then both contacts use `P` and `Q`
  have full : ∀ {e : Fin 3 → E}, Orthonormal ℝ e → (∀ i, ¬Avail {P, Q} (e i)) → ⟪P, Q⟫_ℝ = 0 := by
    intro e he h
    simp only [Avail] at h; push Not at h
    have two : ∀ {A B : E}, ‖A‖ = 1 → ‖B‖ = 1 → ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ⟪A, e i⟫_ℝ = 0 → ⟪A, e j⟫_ℝ = 0 → ⟪B, e k⟫_ℝ = 0 → ⟪A, B⟫_ℝ = 0 := by
      intro A B nA nB i j k ij ik jk h1 h2 h3
      rw [real_inner_comm] at h3
      rcases third_axis he nA ij ik jk h1 h2 with r | r <;> rw [r]
      · exact h3
      · rw [inner_neg_left, h3, neg_zero]
    obtain ⟨a, ha, a0⟩ := h 0; obtain ⟨b, hb, b0⟩ := h 1; obtain ⟨c, hc, c0⟩ := h 2
    have z : ∀ {A : E}, ‖A‖ = 1 → ⟪A, e 0⟫_ℝ = 0 → ⟪A, e 1⟫_ℝ = 0 → ⟪A, e 2⟫_ℝ = 0 → False := fun nA h1 h2 h3 =>
      (frame_of he).ne (fun h => by rw [h, norm_zero] at nA; exact zero_ne_one nA) ⟨h1, h2, h3⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact (z nP a0 b0 c0).elim
    · exact two nP nQ 0 1 2 (by decide) (by decide) (by decide) a0 b0 c0
    · exact two nP nQ 0 2 1 (by decide) (by decide) (by decide) a0 c0 b0
    · rw [real_inner_comm]; exact two nQ nP 1 2 0 (by decide) (by decide) (by decide) b0 c0 a0
    · exact two nP nQ 1 2 0 (by decide) (by decide) (by decide) b0 c0 a0
    · rw [real_inner_comm]; exact two nQ nP 0 2 1 (by decide) (by decide) (by decide) a0 c0 b0
    · rw [real_inner_comm]; exact two nQ nP 0 1 2 (by decide) (by decide) (by decide) a0 b0 c0
    · exact (z nQ a0 b0 c0).elim
  by_cases h1 : ∃ i, Avail {P, Q} (e i)
  swap
  · rw [full he (by push Not at h1; exact h1)]; norm_num
  by_cases h2 : ∃ i, Avail {P, Q} (f i)
  swap
  · rw [full hf (by push Not at h2; exact h2)]; norm_num
  obtain ⟨σ, τ, ax, ay, p, hp, q, hq, s, hs, t, ht, B⟩ := contacts he hf h1 h2 h
  have pe := perm he σ; have pf := perm hf τ
  have one : ∀ {e' f' : Fin 3 → E}, Orthonormal ℝ e' → ⟪e' 0, f' 0⟫_ℝ = 0 → Avail {P, Q} (f' 0) → ∀ A ∈ ({P, Q} : Set E), ⟪A, e' 1⟫_ℝ = 0 → ⟪A, e' 2⟫_ℝ = 0 → False := by
    intro e' f' oe xy ay A hA z1 z2
    refine ay A hA ?_
    rcases third_axis oe (hS A hA) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) z1 z2 with r | r <;> rw [r]
    · exact xy
    · rw [inner_neg_left, xy, neg_zero]
  have xy : ⟪(e ∘ σ) 0, (f ∘ τ) 0⟫_ℝ = 0 := B.xy
  have yx : ⟪(f ∘ τ) 0, (e ∘ σ) 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact xy
  by_cases d : Different P Q
  · have Bl : Blocks P Q P Q := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      all_goals first
        | exact (one pe xy ay _ (by simp) B.pu B.qv).elim
        | exact (one pf yx ax _ (by simp) B.sw B.tz).elim
        | exact ⟨_, _, B⟩
        | exact ⟨_, _, swapG B⟩
        | exact ⟨_, _, swapF B⟩
        | exact ⟨_, _, swapF (swapG B)⟩
    exact (both_repeat nP nQ d).1 Bl
  · exfalso
    obtain ⟨c, c1, rfl⟩ := not_different nP nQ d
    have c0 : c ≠ 0 := by rintro rfl; simp at c1
    have z : ∀ A ∈ ({P, c • P} : Set E), ∀ v, ⟪A, v⟫_ℝ = 0 → ⟪P, v⟫_ℝ = 0 := by
      rintro A (rfl | rfl) v hv
      · exact hv
      · rw [real_inner_smul_left] at hv; exact (mul_eq_zero.1 hv).resolve_left c0
    exact one pe xy ay P (by simp) (z p hp _ B.pu) (z q hq _ B.qv)

/-- **At most four rays witness that no extension exists** (one or two bases). -/
theorem four_witnesses (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) (h : ∀ i j, Avail S (e i) → Avail S (f j) → ⟪e i, f j⟫_ℝ = 0) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∀ i j, Avail {a, b, c, d} (e i) → Avail {a, b, c, d} (f j) → ⟪e i, f j⟫_ℝ = 0 := by
  have blocked : ∀ {e : Fin 3 → E}, (∀ i, ¬Avail S (e i)) → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∀ i, ¬Avail {a, b, c, c} (e i) := by
    intro e h
    simp only [Avail] at h; push Not at h
    obtain ⟨a, ha, a0⟩ := h 0; obtain ⟨b, hb, b0⟩ := h 1; obtain ⟨c, hc, c0⟩ := h 2
    refine ⟨a, ha, b, hb, c, hc, fun i k => ?_⟩
    fin_cases i
    exacts [k a (by simp) a0, k b (by simp) b0, k c (by simp) c0]
  by_cases h1 : ∃ i, Avail S (e i)
  swap
  · push Not at h1
    obtain ⟨a, ha, b, hb, c, hc, k⟩ := blocked h1
    exact ⟨a, ha, b, hb, c, hc, c, hc, fun i j ai _ => (k i ai).elim⟩
  by_cases h2 : ∃ i, Avail S (f i)
  swap
  · push Not at h2
    obtain ⟨a, ha, b, hb, c, hc, k⟩ := blocked h2
    exact ⟨a, ha, b, hb, c, hc, c, hc, fun i j _ aj => (k j aj).elim⟩
  obtain ⟨σ, τ, -, -, p, hp, q, hq, s, hs, t, ht, B⟩ := contacts he hf h1 h2 h
  refine ⟨p, hp, q, hq, s, hs, t, ht, fun i j ai aj => ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective i
  obtain ⟨j, rfl⟩ := τ.surjective j
  have i0 : i = 0 := by
    fin_cases i
    exacts [rfl, absurd B.pu (ai p (by simp)), absurd B.qv (ai q (by simp))]
  have j0 : j = 0 := by
    fin_cases j
    exacts [rfl, absurd B.sw (aj s (by simp)), absurd B.tz (aj t (by simp))]
  rw [i0, j0]; exact B.xy

end MissedAngles
