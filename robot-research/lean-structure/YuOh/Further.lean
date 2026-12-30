import YuOh.Main

/-! "Further restrictions" of math-model 016. -/

open scoped InnerProductSpace

namespace YuOh

open TriangleRules Interval

variable {V : Type} {G : SimpleGraph V} {x : V → E}

/-! ### Two fours with a common pair -/

theorem diag_triple : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    dotZ (cube (diag i)) (cube (diag j)) * dotZ (cube (diag i)) (cube (diag k)) *
      dotZ (cube (diag j)) (cube (diag k)) = -1 := by decide

/-- Three body diagonals: the product of the three inner products is negative. -/
theorem triple_neg {U : E ≃ₗᵢ[ℝ] E} {u v w : E} {i j k : Fin 4} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h1 : On U u (cube (diag i))) (h2 : On U v (cube (diag j))) (h3 : On U w (cube (diag k)))
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ < 0 := by
  obtain ⟨r, hr, h1⟩ := on_ne hu h1
  obtain ⟨s, hs, h2⟩ := on_ne hv h2
  obtain ⟨m, hm, h3⟩ := on_ne hw h3
  rw [inner_on h1 h2, inner_on h1 h3, inner_on h2 h3]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (diag_triple i j k ij ik jk)
  push_cast at h
  have : 0 < (r * s * m) ^ 2 := by positivity
  calc _ = (r * s * m) ^ 2 * (((dotZ (cube (diag i)) (cube (diag j)) : ℤ) : ℝ) *
        (dotZ (cube (diag i)) (cube (diag k)) : ℤ) * (dotZ (cube (diag j)) (cube (diag k)) : ℤ)) := by ring
    _ < 0 := by rw [h]; linarith

theorem third_real {a b c : ℝ} (e1 : (a + b + c) ^ 2 = (a * a + b * b + c * c) / 3)
    (e2 : (-a + b + c) ^ 2 = (a * a + b * b + c * c) / 3) (hn : (a + b + c) * (-a + b + c) < 0) :
    c = -b ∧ (a - b = 0 ∨ a + b = 0) := by
  have e3 : a * (b + c) = 0 := by linarith
  have e4 : c = -b := by
    rcases mul_eq_zero.1 e3 with h | h
    · rw [h] at hn; nlinarith [sq_nonneg (b + c)]
    · linarith
  have e5 : (a - b) * (a + b) = 0 := by rw [e4] at e1; linarith
  exact ⟨e4, mul_eq_zero.1 e5⟩

/-- A ray at `cos² = 1/9` to two body diagonals, with negative triple product, is one of the others. -/
theorem third_diagonal {U : E ≃ₗᵢ[ℝ] E} {p q v : E} (h0 : p ≠ 0) (h0' : q ≠ 0) (hv : v ≠ 0)
    (hp : On U p (1, 1, 1)) (hq : On U q (-1, 1, 1)) (h1 : csq p v = 1 / 9) (h2 : csq q v = 1 / 9)
    (hn : ⟪p, q⟫_ℝ * ⟪p, v⟫_ℝ * ⟪q, v⟫_ℝ < 0) : On U v (1, -1, 1) ∨ On U v (1, 1, -1) := by
  obtain ⟨ρ, p0, p1, p2⟩ := line_iff.1 hp
  obtain ⟨σ, q0, q1, q2⟩ := line_iff.1 hq
  have np : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 h0
  have nq : 0 < ⟪q, q⟫_ℝ := real_inner_self_pos.2 h0'
  have nv : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.2 hv
  rw [csq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, div_eq_iff (by positivity)] at h1 h2
  rw [inner_symm U] at np nq h1 h2
  rw [inner_symm U p p, inner_symm U v v] at h1
  rw [inner_symm U q q, inner_symm U v v] at h2
  rw [inner_symm U p q, inner_symm U p v, inner_symm U q v] at hn
  simp only [p0, p1, p2, q0, q1, q2] at np nq h1 h2 hn
  push_cast at np nq h1 h2 hn
  set a := U.symm v 0
  set b := U.symm v 1
  set c := U.symm v 2
  have hρ : 0 < ρ ^ 2 := by nlinarith
  have hσ : 0 < σ ^ 2 := by nlinarith
  have e1 : (a + b + c) ^ 2 = (a * a + b * b + c * c) / 3 := by
    apply mul_left_cancel₀ hρ.ne'; linear_combination h1
  have e2 : (-a + b + c) ^ 2 = (a * a + b * b + c * c) / 3 := by
    apply mul_left_cancel₀ hσ.ne'; linear_combination h2
  have hn' : (a + b + c) * (-a + b + c) < 0 := by
    have : ρ ^ 2 * σ ^ 2 * ((a + b + c) * (-a + b + c)) < 0 := by linarith
    by_contra hc
    push Not at hc
    have := mul_nonneg (mul_pos hρ hσ).le hc
    linarith
  obtain ⟨e4, h | h⟩ := third_real e1 e2 hn'
  · right; exact line_iff.2 ⟨a, by simp [a], by push_cast; linarith, by push_cast; linarith⟩
  · left; exact line_iff.2 ⟨a, by simp [a], by push_cast; linarith, by push_cast; linarith⟩

theorem four_sub (hx : IsEmbedding G x) {t t' : Fin 4 → V} (h : ∀ i j, i ≠ j → Short G (t i) (t j))
    (h' : ∀ i j, i ≠ j → Short G (t' i) (t' j)) (h0 : t' 0 = t 0) (h1 : t' 1 = t 1) :
    ∀ i, ∃ j, t' i = t j := by
  have ho := orthogonal_of hx
  obtain ⟨f, U, hc, hf, -⟩ := fourShort G x hx t h
  obtain ⟨f', U', hc', hf', h9, -⟩ := fourShort G x hx t' h'
  have key : ∀ i, 0 ≠ i → 1 ≠ i → ∃ j, t' i = t j := by
    intro i i0 i1
    have hp : On U (x (t' 0)) (1, 1, 1) := by rw [h0, ← hf 0]; exact hc _
    have hq : On U (x (t' 1)) (-1, 1, 1) := by rw [h1, ← hf 1]; exact hc _
    have d := fun i => (hf' i) ▸ hc' (diag i)
    rcases third_diagonal (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) hp hq (h9 0 i i0).1 (h9 1 i i1).1
      (triple_neg (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (d 0) (d 1) (d i) (by decide) i0 i1)
      with h | h
    · exact ⟨2, same_line hx h (by rw [← hf 2]; exact hc _)⟩
    · exact ⟨3, same_line hx h (by rw [← hf 3]; exact hc _)⟩
  intro i
  fin_cases i
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩
  · exact key 2 (by decide) (by decide)
  · exact key 3 (by decide) (by decide)

theorem perm_two : ∀ i j : Fin 4, i ≠ j → ∃ π : Equiv.Perm (Fin 4), π 0 = i ∧ π 1 = j := by
  decide +kernel

theorem perm_three : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    ∃ π : Equiv.Perm (Fin 4), π 1 = i ∧ π 2 = j ∧ π 3 = k := by
  decide +kernel

theorem edgeDisjoint : EdgeDisjoint := by
  rintro V G x hx K K' ⟨t, -, rfl, h⟩ ⟨t', -, rfl, h'⟩ p q hpq ⟨i, hi⟩ ⟨j, hj⟩ ⟨i', hi'⟩ ⟨j', hj'⟩
  obtain ⟨π, h0, h1⟩ := perm_two i j (by rintro rfl; exact hpq (hi.symm.trans hj))
  obtain ⟨π', h0', h1'⟩ := perm_two i' j' (by rintro rfl; exact hpq (hi'.symm.trans hj'))
  have hh : ∀ i j, i ≠ j → Short G ((t ∘ π) i) ((t ∘ π) j) :=
    fun i j hij => h _ _ fun e => hij (π.injective e)
  have hh' : ∀ i j, i ≠ j → Short G ((t' ∘ π') i) ((t' ∘ π') j) :=
    fun i j hij => h' _ _ fun e => hij (π'.injective e)
  have e0 : (t' ∘ π') 0 = (t ∘ π) 0 := by simp [h0, h0', hi, hi']
  have e1 : (t' ∘ π') 1 = (t ∘ π) 1 := by simp [h1, h1', hj, hj']
  rw [← π.surjective.range_comp t, ← π'.surjective.range_comp t']
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := four_sub hx hh' hh e0.symm e1.symm i
    exact ⟨j, hj.symm⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := four_sub hx hh hh' e0 e1 i
    exact ⟨j, hj.symm⟩

/-! ### No outside ray is short to three -/

theorem fourth_diagonal {U : E ≃ₗᵢ[ℝ] E} {a b c v : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hv : v ≠ 0)
    (h1 : On U a (-1, 1, 1)) (h2 : On U b (1, -1, 1)) (h3 : On U c (1, 1, -1))
    (k1 : csq v a ≤ 1 / 9) (k2 : csq v b ≤ 1 / 9) (k3 : csq v c ≤ 1 / 9) : On U v (1, 1, 1) := by
  have key : ∀ {w : E} {z : ℤ × ℤ × ℤ}, w ≠ 0 → On U w z → dotZ z z = 3 → csq v w ≤ 1 / 9 →
      (U.symm v 0 * z.1 + U.symm v 1 * z.2.1 + U.symm v 2 * z.2.2) ^ 2 ≤ ⟪v, v⟫_ℝ / 3 := by
    intro w z hw h hz k
    obtain ⟨r, hr, e⟩ := on_ne hw h
    obtain ⟨r', e0, e1, e2⟩ := line_iff.1 h
    have nv : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.2 hv
    have nw : ⟪w, w⟫_ℝ = r ^ 2 * 3 := by rw [inner_on e e, hz]; push_cast; ring
    have vw : ⟪v, w⟫_ℝ = r * (U.symm v 0 * z.1 + U.symm v 1 * z.2.1 + U.symm v 2 * z.2.2) := by
      rw [inner_symm U, e]; simp [toE]; ring
    rw [csq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, nw, vw,
      div_le_iff₀ (by positivity)] at k
    have : 0 < r ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ this
    linarith
  have e1 := key ha h1 (by decide) k1
  have e2 := key hb h2 (by decide) k2
  have e3 := key hc h3 (by decide) k3
  rw [inner_symm U] at e1 e2 e3
  push_cast at e1 e2 e3
  set a := U.symm v 0
  set b := U.symm v 1
  set c := U.symm v 2
  have s : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 ≤ 0 := by linarith
  have s1 : a - b = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1; nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have s2 : a - c = 0 := by
    apply pow_eq_zero_iff (two_ne_zero) |>.1; nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  exact line_iff.2 ⟨a, by simp [a], by push_cast; linarith, by push_cast; linarith⟩

theorem noOutside : NoOutside := by
  rintro V G x hx t h v hv ⟨i, j, k, ij, ik, jk, si, sj, sk⟩
  have ho := orthogonal_of hx
  obtain ⟨π, rfl, rfl, rfl⟩ := perm_three i j k ij ik jk
  obtain ⟨f, U, hc, hf, -⟩ := fourShort G x hx (t ∘ π) (fun i j hij => h _ _ fun e => hij (π.injective e))
  have d : ∀ i, On U (x (t (π i))) (cube (diag i)) := fun i => by
    have := hc (diag i); rwa [hf i] at this
  have := fourth_diagonal (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero v) (d 1) (d 2) (d 3)
    (gadgetBound G x ho _ _ si) (gadgetBound G x ho _ _ sj) (gadgetBound G x ho _ _ sk)
  exact hv (π 0) (same_line hx this (d 0))

/-! ### Five short pairs -/

theorem csq_self {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {v : F} (h : v ≠ 0) :
    csq v v = 1 := by
  rw [csq_hat, inner_self_eq_norm_sq_to_K]; simp [hat_norm h]

/-- Six pairs of four rays: the sum of `cos²` is at least 2/3. -/
theorem six_pairs {y : Fin 4 → E} (h0 : ∀ i, y i ≠ 0) : 2 / 3 ≤ csq (y 0) (y 1) + csq (y 0) (y 2) +
    csq (y 0) (y 3) + csq (y 1) (y 2) + csq (y 1) (y 3) + csq (y 2) (y 3) := by
  have h := moment y (fun _ => 1) h0
  simp only [Fin.sum_univ_four, finrank_euclideanSpace, Fintype.card_fin, csq_self (h0 _), one_mul] at h
  rw [csq_comm (y 1) (y 0), csq_comm (y 2) (y 0), csq_comm (y 3) (y 0), csq_comm (y 2) (y 1),
    csq_comm (y 3) (y 1), csq_comm (y 3) (y 2)] at h
  norm_num at h
  linarith

theorem fiveShort : FiveShort := by
  intro V G x hx p q r s h
  have b := fun v w => gadgetBound G x hx v w
  have := six_pairs (y := ![x p, x q, x r, x s]) (fun i => by fin_cases i <;> exact hx.ne_zero _)
  simp only [Matrix.cons_val] at this
  linarith [b _ _ h.pq, b _ _ h.pr, b _ _ h.ps, b _ _ h.qr, b _ _ h.qs]

theorem fiveEqual : FiveEqual := by
  intro V G x hx p q r s h h9
  have ho := orthogonal_of hx
  have b := fun v w => gadgetBound G x ho v w
  have h6 := six_pairs (y := ![x p, x q, x r, x s]) (fun i => by fin_cases i <;> exact hx.ne_zero _)
  simp only [Matrix.cons_val] at h6
  have b1 := b _ _ h.pq
  have b2 := b _ _ h.pr
  have b3 := b _ _ h.ps
  have b4 := b _ _ h.qr
  have b5 := b _ _ h.qs
  have n1 := not_adj_of_ninth ho (v := p) (w := q) (by linarith)
  have n2 := not_adj_of_ninth ho (v := p) (w := r) (by linarith)
  obtain ⟨f, U, hc, hf⟩ := copy_of ho (t := ![p, q, r, s]) (fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      · exact b1
      · exact b2
      · exact b3
      · exact (csq_comm _ _).trans_le b1
      · exact b4
      · exact b5
      · exact (csq_comm _ _).trans_le b2
      · exact (csq_comm _ _).trans_le b4
      · exact h9.le
      · exact (csq_comm _ _).trans_le b3
      · exact (csq_comm _ _).trans_le b5
      · exact (csq_comm _ _).trans_le h9.le)
    (h.pq.resolve_left n1) (h.pr.resolve_left n2)
  have g := hc.gadget hx.ne_zero (i := 2) (j := 3) (by decide)
  rw [hf, hf] at g
  refine ⟨⟨_, _, _, _, _, _, g⟩, _, f, U, hc, ?_, rfl⟩
  have : f ∘ diag = ![p, q, r, s] := funext hf
  rw [this]
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ, Fin.exists_fin_zero]
  simp [eq_comm]

/-- Numbers: `u` large, `v` small, then `|u + v| ≥ 5/9`. -/
theorem ge_of {u v A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : A ^ 2 ≤ u ^ 2) (hv : v ^ 2 ≤ B ^ 2)
    (h : 5 / 9 ≤ A - B) : 25 / 81 ≤ (v + u) ^ 2 := by
  have h1 := sq_le_sq.1 hu
  have h2 := sq_le_sq.1 hv
  rw [abs_of_nonneg hA] at h1
  rw [abs_of_nonneg hB] at h2
  have h3 : |u| - |v| ≤ |v + u| := by
    have := abs_sub_abs_le_abs_sub u (-v)
    rw [abs_neg, sub_neg_eq_add, add_comm] at this; exact this
  have h4 : 5 / 9 ≤ |v + u| := by linarith
  rw [← sq_abs]; nlinarith

/-- The shared pair is a right angle. -/
theorem ninths_shared {p q r s : E} (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (nr : ‖r‖ = 1) (ns : ‖s‖ = 1)
    (pq : ⟪p, q⟫_ℝ = 0) (pr : ⟪r, p⟫_ℝ ^ 2 ≤ 1 / 9) (qr : ⟪r, q⟫_ℝ ^ 2 ≤ 1 / 9)
    (ps : ⟪s, p⟫_ℝ ^ 2 ≤ 1 / 9) (qs : ⟪s, q⟫_ℝ ^ 2 ≤ 1 / 9) : 25 / 81 ≤ ⟪r, s⟫_ℝ ^ 2 := by
  obtain ⟨n, hf⟩ := frame_of np nq pq
  have rr := hf.inner r r
  have ss := hf.inner s s
  rw [inner_self_one nr] at rr
  rw [inner_self_one ns] at ss
  rw [hf.inner r s]
  refine ge_of (A := 7 / 9) (B := 2 / 9) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · rw [mul_pow]
    have h1 : 7 / 9 ≤ ⟪r, n⟫_ℝ ^ 2 := by linarith
    have h2 : 7 / 9 ≤ ⟪s, n⟫_ℝ ^ 2 := by linarith
    calc (7 / 9 : ℝ) ^ 2 = 7 / 9 * (7 / 9) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)
  · nlinarith [sq_nonneg (⟪r, p⟫_ℝ * ⟪s, q⟫_ℝ - ⟪r, q⟫_ℝ * ⟪s, p⟫_ℝ),
      mul_le_mul (add_le_add pr qr) (add_le_add ps qs) (by positivity) (by norm_num)]

/-- The least eigenvalue of the Gram matrix of `p, q` is `1 - |g|`. -/
theorem side_real {g k s1 s2 : ℝ} (pq : g ^ 2 ≤ 1 / 9) (kk : k ^ 2 = 1 - g ^ 2) (ps : s1 ^ 2 ≤ 1 / 9)
    (qs : (g * s1 + k * s2) ^ 2 ≤ 1 / 9) : s1 ^ 2 + s2 ^ 2 ≤ 1 / 3 := by
  have ga : |g| ≤ 1 / 3 := by
    have := sq_abs g; nlinarith [abs_nonneg g]
  have g0 := abs_nonneg g
  have gg := sq_abs g
  have h1 : (1 - |g|) * (s1 ^ 2 + s2 ^ 2) ≤ s1 ^ 2 + (g * s1 + k * s2) ^ 2 := by
    have h2 : 0 ≤ (1 + |g|) * (s1 ^ 2 + (g * s1 + k * s2) ^ 2 - (1 - |g|) * (s1 ^ 2 + s2 ^ 2)) := by
      have : (1 + |g|) * (s1 ^ 2 + (g * s1 + k * s2) ^ 2 - (1 - |g|) * (s1 ^ 2 + s2 ^ 2)) =
          |g| * ((1 + |g|) ^ 2 * s1 ^ 2 + k ^ 2 * s2 ^ 2) + 2 * (1 + |g|) * g * k * (s1 * s2) := by
        have e : g ^ 2 = |g| ^ 2 := gg.symm
        linear_combination (s2 ^ 2 * (1 + |g|) - |g| * s2 ^ 2) * kk +
          ((1 + |g|) * s1 ^ 2 - s2 ^ 2) * e
      rw [this]
      rcases abs_choice g with h | h
      · have : |g| * ((1 + |g|) ^ 2 * s1 ^ 2 + k ^ 2 * s2 ^ 2) + 2 * (1 + |g|) * g * k * (s1 * s2) =
            |g| * ((1 + |g|) * s1 + k * s2) ^ 2 := by
          linear_combination (-2 * (1 + |g|) * k * (s1 * s2)) * h
        rw [this]; positivity
      · have : |g| * ((1 + |g|) ^ 2 * s1 ^ 2 + k ^ 2 * s2 ^ 2) + 2 * (1 + |g|) * g * k * (s1 * s2) =
            |g| * ((1 + |g|) * s1 - k * s2) ^ 2 := by
          linear_combination (2 * (1 + |g|) * k * (s1 * s2)) * h
        rw [this]; positivity
    have := nonneg_of_mul_nonneg_right h2 (by linarith)
    linarith
  nlinarith [sq_nonneg s1, sq_nonneg s2]

/-- One of the two other rays is orthogonal to one of the shared pair. -/
theorem ninths_side {p q r s : E} (np : ‖p‖ = 1) (nq : ‖q‖ = 1) (nr : ‖r‖ = 1) (ns : ‖s‖ = 1)
    (pq : ⟪p, q⟫_ℝ ^ 2 ≤ 1 / 9) (pr : ⟪r, p⟫_ℝ = 0) (qr : ⟪r, q⟫_ℝ ^ 2 ≤ 1 / 9)
    (ps : ⟪s, p⟫_ℝ ^ 2 ≤ 1 / 9) (qs : ⟪s, q⟫_ℝ ^ 2 ≤ 1 / 9) : 25 / 81 ≤ ⟪r, s⟫_ℝ ^ 2 := by
  -- a unit vector `m` with `q = g p + k m`
  set g := ⟪p, q⟫_ℝ with hg
  have pp := inner_self_one np
  have qq := inner_self_one nq
  have qp := (real_inner_comm p q).trans hg.symm
  let w := q - g • p
  have ww : ⟪w, w⟫_ℝ = 1 - g ^ 2 := by
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, pp, qq, qp, ← hg]
    ring
  have w0 : w ≠ 0 := by
    intro h; rw [h, inner_zero_left] at ww; linarith
  have pw : ⟪p, w⟫_ℝ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, pp, ← hg]; ring
  set k := ‖w‖ with hk
  have k0 : 0 < k := norm_pos_iff.2 w0
  have kk : k ^ 2 = 1 - g ^ 2 := by rw [← ww, real_inner_self_eq_norm_sq]
  set m := hat w with hm
  have qe : q = g • p + k • m := by
    have : k • m = w := by rw [hm, hat, smul_smul, mul_inv_cancel₀ k0.ne', one_smul]
    rw [this]; simp [w]
  have pm : ⟪p, m⟫_ℝ = 0 := by rw [hm, hat, real_inner_smul_right, pw, mul_zero]
  obtain ⟨n, hf⟩ := frame_of np (hat_norm w0) pm
  have rr := hf.inner r r
  have ss := hf.inner s s
  rw [inner_self_one nr] at rr
  rw [inner_self_one ns] at ss
  rw [hf.inner r s]
  rw [qe, inner_add_right, real_inner_smul_right, real_inner_smul_right] at qr qs
  rw [← hm] at rr ss ⊢
  rw [pr] at qr rr ⊢
  set r2 := ⟪r, m⟫_ℝ
  set r3 := ⟪r, n⟫_ℝ
  set s1 := ⟪s, p⟫_ℝ
  set s2 := ⟪s, m⟫_ℝ
  set s3 := ⟪s, n⟫_ℝ
  have hr2 : r2 ^ 2 ≤ 1 / 8 := by
    have : k ^ 2 * r2 ^ 2 ≤ 1 / 9 := by linarith
    nlinarith [sq_nonneg r2]
  have hs2 : s1 ^ 2 + s2 ^ 2 ≤ 1 / 3 := side_real pq kk ps qs
  have hs2' : s2 ^ 2 ≤ 1 / 3 := by nlinarith [sq_nonneg s1]
  rw [zero_mul, zero_add]
  refine ge_of (A := 7637 / 10000) (B := 2042 / 10000) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · rw [mul_pow]
    have h1 : 7 / 8 ≤ r3 ^ 2 := by linarith
    have h2 : 2 / 3 ≤ s3 ^ 2 := by linarith
    calc (7637 / 10000 : ℝ) ^ 2 ≤ 7 / 8 * (2 / 3) := by norm_num
      _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)
  · rw [mul_pow]
    calc _ ≤ (1 / 8 : ℝ) * (1 / 3) := mul_le_mul hr2 hs2' (by positivity) (by norm_num)
      _ ≤ _ := by norm_num

theorem fiveNinths : FiveNinths := by
  intro V G x hx p q r s h ha
  have n := fun v => hat_norm (hx.ne_zero v)
  have o := fun v w (h : G.Adj v w) => hat_orth (hx.orth v w h)
  have b := fun v w (h : Short G v w) => by
    have := gadgetBound G x hx v w h
    rwa [csq_hat] at this
  have b' := fun v w (h : Short G v w) => by
    have := gadgetBound G x hx v w h
    rwa [csq_comm, csq_hat] at this
  have pq := h.pq; have pr := h.pr; have ps := h.ps; have qr := h.qr; have qs := h.qs
  rcases ha with ha | ha | ha | ha | ha
  · rw [csq_hat]
    exact ninths_shared (n p) (n q) (n r) (n s) (o _ _ ha) (b' _ _ pr) (b' _ _ qr) (b' _ _ ps) (b' _ _ qs)
  · rw [csq_hat]
    exact ninths_side (n p) (n q) (n r) (n s) (b _ _ pq) (o _ _ ha.symm) (b' _ _ qr) (b' _ _ ps) (b' _ _ qs)
  · rw [csq_comm, csq_hat]
    exact ninths_side (n p) (n q) (n s) (n r) (b _ _ pq) (o _ _ ha.symm) (b' _ _ qs) (b' _ _ pr) (b' _ _ qr)
  · rw [csq_hat]
    exact ninths_side (n q) (n p) (n r) (n s) (b' _ _ pq) (o _ _ ha.symm) (b' _ _ pr) (b' _ _ qs) (b' _ _ ps)
  · rw [csq_comm, csq_hat]
    exact ninths_side (n q) (n p) (n s) (n r) (b' _ _ pq) (o _ _ ha.symm) (b' _ _ ps) (b' _ _ qr) (b' _ _ pr)

theorem notThreeMoves : NotThreeMoves := by
  intro V G x hx p q r s h ha hr
  have h1 := fiveNinths G x hx p q r s h ha
  have h2 := phi3 G x hx r s hr
  linarith

end YuOh
