import ThreeBases.Statement

/-! # Three bases: a compatible choice of height at least `D` (088b, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles

namespace ThreeBases

/-! ### The constants -/

theorem exists_t0 : (∃! t, IsT0 t) ∧ ∀ t, IsT0 t → 0.1600220052 < t ∧ t < 0.1600220053 := by
  have mono : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 / 4 → 1 - 10 * t + 26 * t ^ 2 - 16 * t ^ 3 < 1 - 10 * s + 26 * s ^ 2 - 16 * s ^ 3 := by
    intro s t s0 st t1
    have b : -10 + 26 * (s + t) - 16 * (s ^ 2 + s * t + t ^ 2) < 0 := by nlinarith [sq_nonneg (s - t), mul_pos (sub_pos.2 st) (sub_pos.2 st)]
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 st) b]
  have uniq : ∀ s t, IsT0 s → IsT0 t → s = t := by
    intro s t hs ht
    rcases lt_trichotomy s t with h | h | h
    · linarith [mono s t hs.1.le h ht.2.1.le, hs.2.2, ht.2.2]
    · exact h
    · linarith [mono t s ht.1.le h hs.2.1.le, hs.2.2, ht.2.2]
  refine ⟨?_, fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht, h⟩ := intermediate_value_Icc' (show (0.16 : ℝ) ≤ 0.17 by norm_num) (f := fun t : ℝ => 1 - 10 * t + 26 * t ^ 2 - 16 * t ^ 3) (by fun_prop)
      (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
    have k : IsT0 t := ⟨by linarith [ht.1], by linarith [ht.2], h⟩
    exact ⟨t, k, fun s hs => uniq s t hs k⟩
  · by_contra n
    rcases (not_lt.1 n).lt_or_eq with e | e
    · have := mono t _ ht.1.le e (by norm_num); rw [ht.2.2] at this; norm_num at this
    · have := ht.2.2; rw [e] at this; norm_num at this
  · by_contra n
    rcases (not_lt.1 n).lt_or_eq with e | e
    · have := mono _ t (by norm_num) e ht.2.1.le; rw [ht.2.2] at this; norm_num at this
    · have := ht.2.2; rw [← e] at this; norm_num at this

/-- **`K` has its maximum on `[0, 1/2]` at `t₀`** (by Cauchy with the weights of `t₀`; no derivative). -/
theorem K_max {t₀ t : ℝ} (h : IsT0 t₀) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) : K t ≤ K t₀ := by
  obtain ⟨p0, p1, p2⟩ := h
  have a2 : √(1 - t₀) ^ 2 = 1 - t₀ := Real.sq_sqrt (by linarith)
  have b2 : √(t₀ * (1 - 2 * t₀)) ^ 2 = t₀ * (1 - 2 * t₀) := Real.sq_sqrt (mul_nonneg p0.le (by linarith))
  have a0 : 0 < √(1 - t₀) := Real.sqrt_pos.2 (by linarith)
  have b0 : 0 < √(t₀ * (1 - 2 * t₀)) := Real.sqrt_pos.2 (mul_pos p0 (by linarith))
  have u2 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have v2 : √(t * (1 - 2 * t)) ^ 2 = t * (1 - 2 * t) := Real.sq_sqrt (mul_nonneg t0 (by linarith))
  unfold K
  generalize √(1 - t₀) = a at *; generalize √(t₀ * (1 - 2 * t₀)) = b at *
  generalize √(1 - t) = u at *; generalize √(t * (1 - 2 * t)) = v at *
  have ab : b = (1 - 4 * t₀) * a := by
    have : b ^ 2 = ((1 - 4 * t₀) * a) ^ 2 := by rw [mul_pow, a2, b2]; linear_combination -p2
    exact (pow_left_inj₀ b0.le (mul_nonneg (by linarith) a0.le) two_ne_zero).1 this
  -- `(u+v)² ≤ (a+b)(u²/a + v²/b)`
  have c : (u + v) ^ 2 * (a * b) ≤ (a + b) * (b * u ^ 2 + a * v ^ 2) := by nlinarith [sq_nonneg (b * u - a * v)]
  have d : b * u ^ 2 + a * v ^ 2 ≤ (a + b) * (a * b) := by
    have e1 : (a + b) * (a * b) = b * a ^ 2 + a * b ^ 2 := by ring
    rw [e1, a2, b2, u2, v2, ab]
    have : (1 - 4 * t₀) * a * (1 - t₀) + a * (t₀ * (1 - 2 * t₀)) - ((1 - 4 * t₀) * a * (1 - t) + a * (t * (1 - 2 * t))) = 2 * a * (t - t₀) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg two_pos.le a0.le) (sq_nonneg (t - t₀))]
  have ab0 := mul_pos a0 b0
  have : (u + v) ^ 2 * (a * b) ≤ (a + b) ^ 2 * (a * b) := by nlinarith [mul_le_mul_of_nonneg_left d (add_pos a0 b0).le]
  exact le_of_sq_le_sq' (le_of_mul_le_mul_right this ab0) (add_pos a0 b0).le
where
  le_of_sq_le_sq' {p q : ℝ} (h : p ^ 2 ≤ q ^ 2) (q0 : 0 ≤ q) : p ≤ q := le_trans (le_abs_self p) (abs_le_of_sq_le_sq h q0)

/-- The constant: `D(t₀) = 0.195815639...`, in particular between 9/46 and 1/5. -/
theorem D_bounds {t : ℝ} (h : IsT0 t) : 0.19581563 < D t ∧ D t < 0.19581565 ∧ 9 / 46 < D t ∧ D t < 1 / 5 := by
  obtain ⟨l, r⟩ := exists_t0.2 t h
  have a1 : 0.91650312 < √(1 - t) := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have a2 : √(1 - t) < 0.91650314 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num; linarith)
  have b1 : 0.32986045 < √(t * (1 - 2 * t)) := Real.lt_sqrt_of_sq_lt (by norm_num; nlinarith)
  have b2 : √(t * (1 - 2 * t)) < 0.32986049 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num; nlinarith)
  have k1 : 1.24636357 < K t := by unfold K; linarith
  have k2 : K t < 1.24636363 := by unfold K; linarith
  have q1 : 1.24636357 ^ 2 < K t ^ 2 := pow_lt_pow_left₀ k1 (by norm_num) two_ne_zero
  have q2 : K t ^ 2 < 1.24636363 ^ 2 := pow_lt_pow_left₀ k2 (by linarith) two_ne_zero
  have s1 : 0.19581563 < D t := by unfold D; rw [lt_div_iff₀ (by positivity)]; norm_num at q2 ⊢; linarith
  have s2 : D t < 0.19581565 := by unfold D; rw [div_lt_iff₀ (by positivity)]; norm_num at q1 ⊢; linarith
  exact ⟨s1, s2, by linarith, by linarith⟩

/-! ### The cap as a selection -/

/-- **A slot has height at least `d` exactly if it is at a right angle to no ray of the open cap.** -/
theorem avail_cap {h v : E} {d : ℝ} (nh : ‖h‖ = 1) (nv : ‖v‖ = 1) : Avail (cap h d) v ↔ d ≤ ⟪h, v⟫_ℝ ^ 2 := by
  constructor
  · intro a
    by_contra n
    push Not at n
    obtain ⟨p, np, pv, hp⟩ := project nh nv
    exact a p ⟨np, by rw [hp]; linarith⟩ pv
  · rintro a p ⟨np, hp⟩ o
    have := height_le np nv nh o
    linarith
where
  /-- The projection of `h` to the plane at a right angle to `v`. -/
  project {h v : E} (nh : ‖h‖ = 1) (nv : ‖v‖ = 1) : ∃ p : E, ‖p‖ = 1 ∧ ⟪p, v⟫_ℝ = 0 ∧ ⟪h, p⟫_ℝ ^ 2 = 1 - ⟪h, v⟫_ℝ ^ 2 := by
    have vv := inner_self_one nv; have hh := inner_self_one nh
    by_cases z : h - ⟪h, v⟫_ℝ • v = 0
    · obtain ⟨b, b0, hb⟩ := exists_perp v
      have e : h = ⟪h, v⟫_ℝ • v := sub_eq_zero.1 z
      refine ⟨nz b, norm_nz b0, by rw [real_inner_comm]; exact perp_nz hb, ?_⟩
      have h1 : ⟪h, nz b⟫_ℝ = 0 := by rw [e, real_inner_smul_left, perp_nz hb, mul_zero]
      have h2 : ⟪h, v⟫_ℝ ^ 2 = 1 := by
        rw [← hh]; conv_rhs => rw [e, real_inner_smul_left, real_inner_smul_right, vv]
        ring
      rw [h1, h2]; norm_num
    · have o : ⟪h - ⟪h, v⟫_ℝ • v, v⟫_ℝ = 0 := by rw [inner_sub_left, real_inner_smul_left, vv]; ring
      have q : ⟪h, h - ⟪h, v⟫_ℝ • v⟫_ℝ = 1 - ⟪h, v⟫_ℝ ^ 2 := by rw [inner_sub_right, real_inner_smul_right, hh]; ring
      have n2 : ‖h - ⟪h, v⟫_ℝ • v‖ ^ 2 = 1 - ⟪h, v⟫_ℝ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, real_inner_smul_left, q, real_inner_comm (h - ⟪h, v⟫_ℝ • v) v, o]; ring
      have n0 : ‖h - ⟪h, v⟫_ℝ • v‖ ≠ 0 := norm_ne_zero_iff.2 z
      refine ⟨nz (h - ⟪h, v⟫_ℝ • v), norm_nz z, by rw [nz, real_inner_smul_left, o, mul_zero], ?_⟩
      rw [nz, real_inner_smul_right, q, mul_pow, inv_pow, n2, sq (1 - _), ← mul_assoc, inv_mul_cancel₀ (by rw [← n2]; exact pow_ne_zero _ n0), one_mul]

theorem extends_cap {h : E} {d : ℝ} (nh : ‖h‖ = 1) {ι : Type} {F : ι → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) : Extends (cap h d) F ↔ Choice h d F :=
  exists_congr fun c => and_congr_left' (forall_congr' fun k => avail_cap nh ((hF k).1 _))

/-! ### Formula (2) -/

/-- **Formula (1) of 088b as in the text**: `√c(x) ≤ √((1-t) Q) + √(t(1-2t) P)` for some `t` in `[0, 1/2]`. -/
theorem formula_one {f g : Fin 3 → E} {x h : E} (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (yz : ⟪f 0, g 0⟫_ℝ = 0) (nx : ‖x‖ = 1) (nh : ‖h‖ = 1)
    (h1 : ⟪x, f 1⟫_ℝ = 0) (h2 : ⟪x, g 1⟫_ℝ = 0) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 / 2 ∧
      |⟪h, x⟫_ℝ| ≤ √((1 - t) * (⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2)) + √(t * (1 - 2 * t) * (1 - ⟪h, x⟫_ℝ ^ 2)) := by
  obtain ⟨γ, X, k, g1, e, hX, hk⟩ := bridge_raw hf hg yz nx nh h1 h2
  have G0 := sq_nonneg γ
  have pos : 0 < 1 + γ ^ 2 := by positivity
  refine ⟨γ ^ 2 / (1 + γ ^ 2), by positivity, by rw [div_le_iff₀ pos]; linarith, ?_⟩
  have e1 : 1 - γ ^ 2 / (1 + γ ^ 2) = 1 / (1 + γ ^ 2) := by field_simp; ring
  have e2 : 1 - 2 * (γ ^ 2 / (1 + γ ^ 2)) = (1 - γ ^ 2) / (1 + γ ^ 2) := by field_simp; ring
  have b1 : |X / (1 + γ ^ 2)| ≤ √((1 - γ ^ 2 / (1 + γ ^ 2)) * (⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2)) := by
    refine Real.abs_le_sqrt ?_
    rw [e1, div_pow, one_div, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) pos]
    nlinarith
  have b2 : |γ * k / (1 + γ ^ 2)| ≤ √(γ ^ 2 / (1 + γ ^ 2) * (1 - 2 * (γ ^ 2 / (1 + γ ^ 2))) * (1 - ⟪h, x⟫_ℝ ^ 2)) := by
    refine Real.abs_le_sqrt ?_
    have : γ ^ 2 / (1 + γ ^ 2) * (1 - 2 * (γ ^ 2 / (1 + γ ^ 2))) * (1 - ⟪h, x⟫_ℝ ^ 2) = γ ^ 2 * ((1 - γ ^ 2) * (1 - ⟪h, x⟫_ℝ ^ 2)) / (1 + γ ^ 2) ^ 2 := by
      rw [e2]; field_simp
    rw [this, div_pow, mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk G0) (by positivity)
  have e3 : ⟪h, x⟫_ℝ = X / (1 + γ ^ 2) - γ * k / (1 + γ ^ 2) := by rw [← sub_div, eq_div_iff pos.ne', ← e]; ring
  have e4 : |⟪h, x⟫_ℝ| ≤ |X / (1 + γ ^ 2)| + |γ * k / (1 + γ ^ 2)| := by rw [e3]; exact abs_sub _ _
  exact e4.trans (add_le_add b1 b2)

/-- **Formula (2) of 088b**: if `P ≤ 2d` and `Q ≤ 2d`, then `1 ≤ 2d(1 + K(t)²)` for some `t`, so `d ≥ D(t₀)`. -/
theorem formula_two {f g : Fin 3 → E} {x h : E} (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (yz : ⟪f 0, g 0⟫_ℝ = 0) (nx : ‖x‖ = 1) (nh : ‖h‖ = 1)
    (h1 : ⟪x, f 1⟫_ℝ = 0) (h2 : ⟪x, g 1⟫_ℝ = 0) {d t₀ : ℝ} (ht : IsT0 t₀) (hP : 1 - ⟪h, x⟫_ℝ ^ 2 ≤ 2 * d) (hQ : ⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2 ≤ 2 * d) :
    D t₀ ≤ d := by
  obtain ⟨t, t0, t1, k⟩ := formula_one hf hg yz nx nh h1 h2
  have d0 : 0 ≤ 2 * d := le_trans (by positivity) hQ
  have km := K_max ht t0 t1
  have s : |⟪h, x⟫_ℝ| ≤ K t₀ * √(2 * d) := by
    refine k.trans (le_trans ?_ (mul_le_mul_of_nonneg_right km (Real.sqrt_nonneg _)))
    unfold K
    rw [add_mul, ← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (mul_nonneg t0 (by linarith))]
    exact add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ (by linarith))) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hP (mul_nonneg t0 (by linarith))))
  have sq : ⟪h, x⟫_ℝ ^ 2 ≤ K t₀ ^ 2 * (2 * d) := by
    rw [← sq_abs, ← Real.sq_sqrt d0, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) s 2
  unfold D
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### The theorem -/

/-- One forced ray `x = e 0`: the two other bases keep a compatible choice. -/
theorem step {t₀ : ℝ} (ht : IsT0 t₀) {h : E} (nh : ‖h‖ = 1) {e f g : Fin 3 → E} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g)
    (ax : Avail (cap h (D t₀)) (e 0)) (a1 : ¬Avail (cap h (D t₀)) (e 1)) (a2 : ¬Avail (cap h (D t₀)) (e 2)) :
    ∃ i j, Avail (insert (e 0) (cap h (D t₀))) (f i) ∧ Avail (insert (e 0) (cap h (D t₀))) (g j) ∧ ⟪f i, g j⟫_ℝ ≠ 0 := by
  obtain ⟨-, -, -, D5⟩ := D_bounds ht
  by_contra hn
  push Not at hn
  have nx := he.1 0
  rw [avail_cap nh (he.1 1), not_le] at a1
  rw [avail_cap nh (he.1 2), not_le] at a2
  have cx : 1 - ⟪h, e 0⟫_ℝ ^ 2 < 2 * D t₀ := by have := unit_sq (frame_of he) nh; linarith
  -- a slot blocked by the ray `b`
  have low : ∀ {b v : E}, b ∈ insert (e 0) (cap h (D t₀)) → ‖v‖ = 1 → ⟪b, v⟫_ℝ = 0 → (b = e 0 ∧ ⟪h, v⟫_ℝ ^ 2 < 2 * D t₀) ∨ ⟪h, v⟫_ℝ ^ 2 < D t₀ := by
    rintro b v (rfl | hb) nv o
    · exact Or.inl ⟨rfl, (height_le nx nv nh o).trans_lt cx⟩
    · right
      by_contra k
      exact (avail_cap nh nv).2 (not_lt.1 k) b hb o
  have D0 : 0 < D t₀ := by unfold D; positivity
  have full : ∀ f : Fin 3 → E, Orthonormal ℝ f → ∃ i, Avail (insert (e 0) (cap h (D t₀))) (f i) := by
    intro f hf
    by_contra k
    push Not at k
    simp only [Avail] at k; push Not at k
    choose b hb hb0 using k
    have once : ∀ i j, i ≠ j → b i = e 0 → b j = e 0 → False := by
      intro i j ij h1 h2
      obtain ⟨k, ik, jk⟩ := third_index i j ij
      have a1 := hb0 i; have a2 := hb0 j; have a3 := hb0 k
      rw [h1] at a1; rw [h2] at a2
      have e1 := third_axis hf nx ij ik jk a1 a2
      rcases hb k with h3 | h3
      · rw [h3] at a3; exact pm_ne nx e1 a3
      · rcases e1 with e1 | e1
        · exact ax _ h3 (by rw [e1]; exact a3)
        · exact ax _ h3 (by rw [e1, inner_neg_right, a3, neg_zero])
    have s := unit_sq (frame_of hf) nh
    rcases low (hb 0) (hf.1 0) (hb0 0) with ⟨e0, l0⟩ | l0 <;> rcases low (hb 1) (hf.1 1) (hb0 1) with ⟨e1, l1⟩ | l1 <;>
      rcases low (hb 2) (hf.1 2) (hb0 2) with ⟨e2, l2⟩ | l2 <;> first
        | exact once 0 1 (by decide) e0 e1
        | exact once 0 2 (by decide) e0 e2
        | exact once 1 2 (by decide) e1 e2
        | linarith
  obtain ⟨σ, τ, ay, az, b1, h1, b2, h2, b3, h3, b4, h4, B⟩ := contacts hf hg (full f hf) (full g hg) hn
  have hf' := perm hf σ; have hg' := perm hg τ
  have ay' : Avail (insert (e 0) (cap h (D t₀))) ((f ∘ σ) 0) := ay
  have az' : Avail (insert (e 0) (cap h (D t₀))) ((g ∘ τ) 0) := az
  clear ay az full hn
  generalize f ∘ σ = f' at *; generalize g ∘ τ = g' at *
  have yz : ⟪f' 0, g' 0⟫_ℝ = 0 := B.xy
  have zy : ⟪g' 0, f' 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact yz
  have one : ∀ {f' g' : Fin 3 → E}, Orthonormal ℝ f' → ⟪f' 0, g' 0⟫_ℝ = 0 → Avail (insert (e 0) (cap h (D t₀))) (g' 0) → ⟪e 0, f' 1⟫_ℝ = 0 → ⟪e 0, f' 2⟫_ℝ = 0 → False := by
    intro f' g' hf' yz az z1 z2
    refine az _ (Set.mem_insert _ _) ?_
    rcases third_axis hf' nx (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) z1 z2 with r | r <;> rw [r]
    · exact yz
    · rw [inner_neg_left, yz, neg_zero]
  have sum : 1 ≤ ⟪h, f' 1⟫_ℝ ^ 2 + ⟪h, f' 2⟫_ℝ ^ 2 + ⟪h, g' 1⟫_ℝ ^ 2 + ⟪h, g' 2⟫_ℝ ^ 2 := by
    have := unit_sq (frame_of hf') nh; have := unit_sq (frame_of hg') nh
    have := height_le (hf'.1 0) (hg'.1 0) nh yz
    linarith
  -- the forced ray blocks a slot in both bases
  have twice : ∀ {f g : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ g → ⟪f 0, g 0⟫_ℝ = 0 → ⟪e 0, f 1⟫_ℝ = 0 → ⟪e 0, g 1⟫_ℝ = 0 → ⟪h, f 2⟫_ℝ ^ 2 < D t₀ →
      ⟪h, g 2⟫_ℝ ^ 2 < D t₀ → False := by
    intro f g hf hg yz o1 o2 l1 l2
    have := formula_two hf hg yz nx nh o1 o2 ht (d := max ((1 - ⟪h, e 0⟫_ℝ ^ 2) / 2) ((⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2) / 2))
      (by linarith [le_max_left ((1 - ⟪h, e 0⟫_ℝ ^ 2) / 2) ((⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2) / 2)])
      (by linarith [le_max_right ((1 - ⟪h, e 0⟫_ℝ ^ 2) / 2) ((⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2) / 2)])
    have : max ((1 - ⟪h, e 0⟫_ℝ ^ 2) / 2) ((⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2) / 2) < D t₀ := max_lt (by linarith) (by linarith)
    linarith
  have sw : ∀ {f : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ (f ∘ Equiv.swap 1 2) := fun h => perm h _
  have pu := B.pu; have qv := B.qv; have sw1 := B.sw; have tz := B.tz
  rcases low h1 (hf'.1 1) pu with ⟨e1, l1⟩ | l1 <;> rcases low h2 (hf'.1 2) qv with ⟨e2, l2⟩ | l2 <;>
    rcases low h3 (hg'.1 1) sw1 with ⟨e3, l3⟩ | l3 <;> rcases low h4 (hg'.1 2) tz with ⟨e4, l4⟩ | l4 <;> first
      | exact one hf' yz az' (e1 ▸ pu) (e2 ▸ qv)
      | exact one hg' zy ay' (e3 ▸ sw1) (e4 ▸ tz)
      | exact twice hf' hg' yz (e1 ▸ pu) (e3 ▸ sw1) l2 l4
      | exact twice hf' (sw hg') yz (e1 ▸ pu) (e4 ▸ tz) l2 l3
      | exact twice (sw hf') hg' yz (e2 ▸ qv) (e3 ▸ sw1) l1 l4
      | exact twice (sw hf') (sw hg') yz (e2 ▸ qv) (e4 ▸ tz) l1 l3
      | linarith

/-- **Theorem of 088b.**  For any three bases and any pole there is a compatible choice of rays of height at least `D = 0.19581...`. -/
theorem three_bases_choice {t₀ : ℝ} (ht : IsT0 t₀) {h : E} (nh : ‖h‖ = 1) {F : Fin 3 → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) : Choice h (D t₀) F := by
  obtain ⟨-, -, -, D5⟩ := D_bounds ht
  rw [← extends_cap nh hF]
  have one : ∀ k, ∃ i, Avail (cap h (D t₀)) (F k i) := by
    intro k
    by_contra hn
    push Not at hn
    have a := fun i => not_le.1 (fun l => hn i ((avail_cap nh ((hF k).1 i)).2 l))
    have := unit_sq (frame_of (hF k)) nh
    linarith [a 0, a 1, a 2]
  by_cases two : ∀ k, ∃ i j, i ≠ j ∧ Avail (cap h (D t₀)) (F k i) ∧ Avail (cap h (D t₀)) (F k j)
  · exact two_each hF two
  push Not at two
  obtain ⟨k, hk⟩ := two
  obtain ⟨i, ai⟩ := one k
  have b1 := hk i (Equiv.swap 0 i 1) ((by decide : ∀ i : Fin 3, i ≠ Equiv.swap 0 i 1) i) ai
  have b2 := hk i (Equiv.swap 0 i 2) ((by decide : ∀ i : Fin 3, i ≠ Equiv.swap 0 i 2) i) ai
  obtain ⟨l, kl, -⟩ := third_index k (k + 1) ((by decide : ∀ k : Fin 3, k ≠ k + 1) k)
  obtain ⟨m, km, lm⟩ := third_index k l kl
  have z : (F k ∘ Equiv.swap 0 i) 0 = F k i := by simp
  obtain ⟨j, r, a2, a3, o⟩ := step ht nh (perm (hF k) (Equiv.swap 0 i)) (hF l) (hF m) (by rw [z]; exact ai) b1 b2
  rw [z] at a2 a3
  exact extends_of hF kl km lm ai (fun s hs => a2 s (Set.mem_insert_of_mem _ hs)) (fun s hs => a3 s (Set.mem_insert_of_mem _ hs)) (a2 _ (Set.mem_insert _ _))
    (a3 _ (Set.mem_insert _ _)) o

/-- **Every selection in the open cap `sin² ρ < D` can be extended to any three bases.** -/
theorem cap_extends {t₀ : ℝ} (ht : IsT0 t₀) {h : E} (nh : ‖h‖ = 1) {S : Set E} (hS : S ⊆ cap h (D t₀)) {F : Fin 3 → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) :
    Extends S F := by
  obtain ⟨c, c1, c2⟩ := (extends_cap nh hF).2 (three_bases_choice ht nh hF)
  exact ⟨c, fun k s hs => c1 k s (hS hs), c2⟩

/-- **In an uncolourable system** every set of rays in such a cap misses at least four bases. -/
theorem cap_misses_four {V : Type} {x : V → E} {F : Finset (Finset V)} (H : SharedRays.System x F) {S : Finset V} {t₀ : ℝ} (ht : IsT0 t₀) {h : E} (nh : ‖h‖ = 1)
    (hS : ∀ a ∈ S, 1 - D t₀ < ⟪h, nz (x a)⟫_ℝ ^ 2) : 4 ≤ (SharedRays.missed F S).card := by
  obtain ⟨-, -, -, D5⟩ := D_bounds ht
  have sel : SharedRays.Sel x S := by
    intro a ha b hb n o
    have := height_le (norm_nz (H.rays.ne_zero a)) (norm_nz (H.rays.ne_zero b)) nh (inner_nz_zero o)
    linarith [hS a ha, hS b hb]
  by_contra c
  obtain ⟨T, hT, cov⟩ := list_of (missed_nonempty H sel) (by omega : _ ≤ 3)
  obtain ⟨G, hG, no⟩ := not_extends H sel T hT cov
  refine no (cap_extends ht nh ?_ hG)
  rintro v ⟨a, ha, rfl⟩
  exact ⟨norm_nz (H.rays.ne_zero a), hS a ha⟩

end ThreeBases
