import ElevenRays.Plane

/-! # Sections 2 and 3: a reference triple; without a common coplanar triple there are at most ten rays -/

open scoped InnerProductSpace
open TriangleRules

namespace ElevenRays

variable {V : Type}

/-! ### Section 2 -/

theorem rank_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- **Seven rays without right angles**: two symmetric matrices of rank at most three with diagonal 1 and entries equal up to sign have a triple with the same product. -/
theorem seven {G G' : Matrix (Fin 7) (Fin 7) ℝ} (r : G.rank ≤ 3) (r' : G'.rank ≤ 3) (d : ∀ v, G v v = 1) (d' : ∀ v, G' v v = 1) (s : ∀ v w, G v w = G w v) (s' : ∀ v w, G' v w = G' w v)
    (sq : ∀ v w, G' v w ^ 2 = G v w ^ 2) (n0 : ∀ v w, G v w ≠ 0) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ pr G' a b c = pr G a b c := by
  by_contra no
  push Not at no
  have neg : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → pr G' a b c = -pr G a b c := fun a b c ab ac bc =>
    (pm_of_sq (by simp only [pr, mul_pow, sq])).resolve_left (no a b c ab ac bc)
  let t : Fin 7 → ℝ := fun v => if v = 0 then 1 else -G' 0 v / G 0 v
  have t0 : t 0 = 1 := ite_eq_left rfl
  have tv : ∀ v, v ≠ 0 → G' 0 v = -t v * G 0 v := fun v hv => by
    simp only [t, ite_eq_right hv]; field_simp [n0 0 v]
  have t2 : ∀ v, t v * t v = 1 := fun v => by
    by_cases hv : v = 0
    · rw [hv, t0, one_mul]
    · have := sq 0 v
      rw [tv v hv] at this
      apply mul_right_cancel₀ (pow_ne_zero 2 (n0 0 v))
      linear_combination this
  have key : G + Matrix.diagonal t * G' * Matrix.diagonal t = (2 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
    ext v w
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply]
    by_cases vw : v = w
    · subst vw
      rw [d, d', ite_eq_left rfl, smul_eq_mul]; linear_combination t2 v
    rw [ite_eq_right vw, smul_zero]
    by_cases hv : v = 0
    · subst hv
      rw [tv w (Ne.symm vw), t0]; linear_combination -(G 0 w) * t2 w
    by_cases hw : w = 0
    · subst hw
      rw [s' v 0, s v 0, tv v hv, t0]; linear_combination -(G 0 v) * t2 v
    have := neg 0 v w (Ne.symm hv) (Ne.symm hw) vw
    simp only [pr] at this
    rw [s' w 0, s w 0, tv v hv, tv w hw] at this
    apply mul_right_cancel₀ (mul_ne_zero (n0 0 v) (n0 0 w))
    linear_combination this
  have h1 : (Matrix.diagonal t * G' * Matrix.diagonal t).rank ≤ 3 := (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans r')
  have h2 := rank_add G (Matrix.diagonal t * G' * Matrix.diagonal t)
  have h3 : ((2 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ)).rank = 7 := by
    rw [Matrix.rank_of_isUnit _ (by rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]; simp)]; simp
  rw [key, h3] at h2
  omega

theorem gram_rank {ι : Type} [Fintype ι] (X : ι → E) : (Matrix.gram ℝ X).rank ≤ 3 := by
  rw [Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height _).trans ?_)
  simp

/-- Without a common coplanar triple: at most two labels in a pair of planes. -/
theorem le_two {X Y : V → E} (hc : ¬CommonPlane X Y) {n m : E} (n0 : n ≠ 0) (m0 : m ≠ 0) (s : Finset V) (h : ∀ v ∈ s, ⟪n, X v⟫_ℝ = 0 ∧ ⟪m, Y v⟫_ℝ = 0) : s.card ≤ 2 := by
  by_contra k
  obtain ⟨a, ha, b, hb, c, hd, ab, ac, bc⟩ := Finset.two_lt_card.1 (not_le.1 k)
  exact hc ⟨a, b, c, ab, ac, bc, ⟨n, n0, (h a ha).1, (h b hb).1, (h c hd).1⟩, m, m0, (h a ha).2, (h b hb).2, (h c hd).2⟩

theorem Two.zero {X Y : V → E} (h : Two X Y) (v w : V) : ⟪Y v, Y w⟫_ℝ = 0 ↔ ⟪X v, X w⟫_ℝ = 0 := by
  rw [← pow_eq_zero_iff two_ne_zero, h.sq, pow_eq_zero_iff two_ne_zero]

/-- **The reference triple** (section 2); already for seven labels. -/
theorem reference {X Y : V → E} (h : Two X Y) (hc : ¬CommonPlane X Y) (h7 : AtLeast 7 V) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ pr (fun v w => ⟪Y v, Y w⟫_ℝ) a b c = pr (fun v w => ⟪X v, X w⟫_ℝ) a b c ∧ ⟪X a, X c⟫_ℝ ≠ 0 ∧ ⟪X b, X c⟫_ℝ ≠ 0 := by
  classical
  obtain ⟨F, hF⟩ := h7
  by_cases k : ∃ p q, ⟪X p, X q⟫_ℝ = 0
  · obtain ⟨p, q, pq⟩ := k
    have c1 : ∀ p, (F.filter fun v => ⟪X p, X v⟫_ℝ = 0).card ≤ 2 := fun p =>
      le_two hc (ne_zero_of_one (h.nx p)) (ne_zero_of_one (h.ny p)) _ fun v hv => by
        have := (Finset.mem_filter.1 hv).2; exact ⟨this, (h.zero _ _).2 this⟩
    obtain ⟨r, hr, nr⟩ : ∃ r ∈ F, r ∉ (F.filter fun v => ⟪X p, X v⟫_ℝ = 0) ∪ F.filter fun v => ⟪X q, X v⟫_ℝ = 0 := by
      refine Finset.exists_mem_notMem_of_card_lt_card ?_
      have := Finset.card_union_le (F.filter fun v => ⟪X p, X v⟫_ℝ = 0) (F.filter fun v => ⟪X q, X v⟫_ℝ = 0)
      have := c1 p; have := c1 q; omega
    simp only [Finset.mem_union, Finset.mem_filter, hr, true_and, not_or] at nr
    refine ⟨p, q, r, ?_, ?_, ?_, ?_, nr.1, nr.2⟩
    · rintro rfl; rw [h.nx] at pq; exact one_ne_zero pq
    · rintro rfl; exact nr.2 (by rw [real_inner_comm]; exact pq)
    · rintro rfl; exact nr.1 pq
    · simp only [pr]; rw [pq, (h.zero p q).2 pq]; ring
  · push Not at k
    obtain ⟨T, hT, cT⟩ := Finset.exists_subset_card_eq hF
    let f : Fin 7 → V := fun i => (T.equivFinOfCardEq cT).symm i
    have inj : Function.Injective f := Subtype.val_injective.comp (Equiv.injective _)
    obtain ⟨a, b, c, ab, ac, bc, e⟩ := seven (G := Matrix.gram ℝ (X ∘ f)) (G' := Matrix.gram ℝ (Y ∘ f)) (gram_rank _) (gram_rank _) (fun v => h.nx _) (fun v => h.ny _)
      (fun v w => real_inner_comm (X (f w)) (X (f v))) (fun v w => real_inner_comm (Y (f w)) (Y (f v))) (fun v w => h.sq _ _) fun v w => k _ _
    exact ⟨f a, f b, f c, inj.ne ab, inj.ne ac, inj.ne bc, e, k _ _, k _ _⟩

/-! ### Section 3 -/

theorem exists_dual {A : Fin 3 → E} (li : LinearIndependent ℝ A) : ∃ u : Fin 3 → E, ∀ i j, ⟪u i, A j⟫_ℝ = if i = j then 1 else 0 := by
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  have hb : ∀ i, b i = A i := fun i => by simp [b]
  refine ⟨fun i => (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (b.coord i)), fun i j => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, ← hb]
  simp [Finsupp.single_apply, eq_comm]

/-- Signs of three numbers equal up to sign: up to a common sign at most one changes. -/
theorem one_changes {p q : Fin 3 → ℝ} (h : ∀ i, q i ^ 2 = p i ^ 2) : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ ((∀ i, t * q i = p i) ∨ ∃ i, p i ≠ 0 ∧ t * q i = -p i ∧ ∀ j, j ≠ i → t * q j = p j) := by
  have P : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have M : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have main : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ ∃ i, (t * q i = p i ∨ t * q i = -p i) ∧ ∀ j, j ≠ i → t * q j = p j := by
    have o : ∀ t : ℝ, (t = 1 ∨ t = -1) → ∀ i, t * q i = p i ∨ t * q i = -p i := fun t ht i => by
      rcases ht with rfl | rfl <;> rcases pm_of_sq (h i) with e | e <;> rw [e]
      exacts [Or.inl (by ring), Or.inr (by ring), Or.inr (by ring), Or.inl (by ring)]
    rcases pm_of_sq (h 0) with e0 | e0 <;> rcases pm_of_sq (h 1) with e1 | e1 <;> rcases pm_of_sq (h 2) with e2 | e2
    · exact ⟨1, P, 0, o 1 P 0, fun j hj => by fin_cases j; exacts [absurd rfl hj, by simp [e1], by simp [e2]]⟩
    · exact ⟨1, P, 2, o 1 P 2, fun j hj => by fin_cases j; exacts [by simp [e0], by simp [e1], absurd rfl hj]⟩
    · exact ⟨1, P, 1, o 1 P 1, fun j hj => by fin_cases j; exacts [by simp [e0], absurd rfl hj, by simp [e2]]⟩
    · exact ⟨-1, M, 0, o _ M 0, fun j hj => by fin_cases j; exacts [absurd rfl hj, by simp [e1], by simp [e2]]⟩
    · exact ⟨1, P, 0, o 1 P 0, fun j hj => by fin_cases j; exacts [absurd rfl hj, by simp [e1], by simp [e2]]⟩
    · exact ⟨-1, M, 1, o _ M 1, fun j hj => by fin_cases j; exacts [by simp [e0], absurd rfl hj, by simp [e2]]⟩
    · exact ⟨-1, M, 2, o _ M 2, fun j hj => by fin_cases j; exacts [by simp [e0], by simp [e1], absurd rfl hj]⟩
    · exact ⟨-1, M, 0, o _ M 0, fun j hj => by fin_cases j; exacts [absurd rfl hj, by simp [e1], by simp [e2]]⟩
  obtain ⟨t, ht, i, hi, hj⟩ := main
  refine ⟨t, ht, ?_⟩
  rcases hi with e | e
  · exact Or.inl fun j => by by_cases ji : j = i
                             · rw [ji, e]
                             · exact hj j ji
  · by_cases z : p i = 0
    · exact Or.inl fun j => by by_cases ji : j = i
                               · rw [ji, e, z, neg_zero]
                               · exact hj j ji
    · exact Or.inr ⟨i, z, e, hj⟩

/-- **A changed ray**: `x = p + a u_i`, `x' = p - a u_i` (up to sign), and both lie in the plane at a right angle to `|u_i|² e_i - u_i`. -/
theorem changed {A u : Fin 3 → E} (hu : ∀ i j, ⟪u i, A j⟫_ℝ = if i = j then 1 else 0) (li : LinearIndependent ℝ A) {p q : E} (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1)
    (h : ∀ i, ⟪A i, q⟫_ℝ ^ 2 = ⟪A i, p⟫_ℝ ^ 2) (n : ¬Pm q p) :
    ∃ i, ⟪⟪u i, u i⟫_ℝ • A i - u i, p⟫_ℝ = 0 ∧ ⟪⟪u i, u i⟫_ℝ • A i - u i, q⟫_ℝ = 0 ∧ ∃ m : E, m ≠ 0 ∧ ∀ z : E, ⟪z, q⟫_ℝ ^ 2 = ⟪z, p⟫_ℝ ^ 2 → ⟪u i, z⟫_ℝ = 0 ∨ ⟪m, z⟫_ℝ = 0 := by
  obtain ⟨t, ht, k⟩ := one_changes h
  have t2 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  have pm : Pm q (t • q) := by rcases ht with rfl | rfl
                               · left; simp
                               · right; simp
  have zero : ∀ w : E, (∀ i, ⟪A i, w⟫_ℝ = 0) → w = 0 := fun w hw => indep_iff.1 li w fun i => by rw [real_inner_comm]; exact hw i
  rcases k with k | ⟨i, pi, ki, kj⟩
  · refine absurd (pm.trans (Or.inl (sub_eq_zero.1 (zero _ fun i => ?_)))) n
    rw [inner_sub_right, real_inner_smul_right, k, sub_self]
  set q' := t • q with hq'
  have qq : ⟪q', q'⟫_ℝ = 1 := by rw [hq', real_inner_smul_left, real_inner_smul_right, hq]; linear_combination t2
  have Aq : ∀ j, ⟪A j, q'⟫_ℝ = t * ⟪A j, q⟫_ℝ := fun j => by rw [hq', real_inner_smul_right]
  -- the difference is a multiple of `u i`
  have df : p - q' = (2 * ⟪A i, p⟫_ℝ) • u i := by
    refine sub_eq_zero.1 (zero _ fun j => ?_)
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right (A j) (u i), Aq, real_inner_comm (u i) (A j), hu]
    by_cases ji : j = i
    · subst ji; rw [ite_eq_left rfl, ki]; ring
    · rw [ite_eq_right (Ne.symm ji), kj j ji]; ring
  have us : ⟪u i, p + q'⟫_ℝ = 0 := by
    have : ⟪p - q', p + q'⟫_ℝ = 0 := by rw [inner_sub_left, inner_add_right, inner_add_right, hp, qq, real_inner_comm]; ring
    rw [df, real_inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero pi)
  have As : ⟪A i, p + q'⟫_ℝ = 0 := by rw [inner_add_right, Aq, ki]; ring
  have ns : ⟪⟪u i, u i⟫_ℝ • A i - u i, p + q'⟫_ℝ = 0 := by rw [inner_sub_left, real_inner_smul_left, As, us]; ring
  have nd : ⟪⟪u i, u i⟫_ℝ • A i - u i, p - q'⟫_ℝ = 0 := by
    rw [df, real_inner_smul_right, inner_sub_left, real_inner_smul_left, real_inner_comm (u i) (A i), hu, ite_eq_left rfl]; ring
  rw [inner_add_right] at ns; rw [inner_sub_right] at nd
  have nq : ⟪⟪u i, u i⟫_ℝ • A i - u i, q'⟫_ℝ = 0 := by linarith
  refine ⟨i, by linarith, ((pm.inner' _).2 nq), p + q', fun e => n (pm.trans (Or.inr ?_)), fun z hz => ?_⟩
  · rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  · have : ⟪p - q', z⟫_ℝ * ⟪p + q', z⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_add_left, real_inner_comm z p, real_inner_comm z q', hq', real_inner_smul_right]
      linear_combination -hz - ⟪z, q⟫_ℝ ^ 2 * t2
    rw [df, real_inner_smul_left, mul_eq_zero, mul_eq_zero] at this
    rcases this with (c | c) | c
    exacts [absurd c (mul_ne_zero two_ne_zero pi), Or.inl c, Or.inr c]

/-- **Section 3**: without a common coplanar triple and not congruent: at most ten rays. -/
theorem at_most_ten {X Y : V → E} (h : Two X Y) (hc : ¬CommonPlane X Y) (nc : ¬Cong X Y) (F : Finset V) : F.card ≤ 10 := by
  classical
  by_contra F10
  obtain ⟨a, b, c, ab, ac, bc, e, h1, h2⟩ := reference h hc ⟨F, by omega⟩
  obtain ⟨R, hR⟩ := h.align ![a, b, c] e
  let Z : V → E := fun v => R (X v)
  have hZ : Two Z Y := h.map R
  have hc' : ¬CommonPlane Z Y := fun ⟨a, b, c, ab, ac, bc, ⟨n, n0, k⟩, m⟩ => hc ⟨a, b, c, ab, ac, bc, ⟨R.symm n, by simpa using n0, by
    simpa only [Z, ← R.inner_map_map (R.symm n), R.apply_symm_apply] using k⟩, m⟩
  let A : Fin 3 → E := fun i => Z (![a, b, c] i)
  have hA : ∀ i, Pm (Y (![a, b, c] i)) (A i) := hR
  have li : LinearIndependent ℝ A := by
    rw [indep_iff]
    intro n hn
    by_contra n0
    exact hc' ⟨a, b, c, ab, ac, bc, ⟨n, n0, hn 0, hn 1, hn 2⟩, n, n0, ((hA 0).inner' n).2 (hn 0), ((hA 1).inner' n).2 (hn 1), ((hA 2).inner' n).2 (hn 2)⟩
  obtain ⟨u, hu⟩ := exists_dual li
  have joined : ∀ i, ∃ j, j ≠ i ∧ ⟪A i, A j⟫_ℝ ≠ 0 := fun i => by
    have e : ∀ i j, ⟪A i, A j⟫_ℝ = ⟪X (![a, b, c] i), X (![a, b, c] j)⟫_ℝ := fun i j => R.inner_map_map _ _
    fin_cases i
    · exact ⟨2, by decide, by rw [e]; exact h1⟩
    · exact ⟨2, by decide, by rw [e]; exact h2⟩
    · exact ⟨0, by decide, by rw [e, real_inner_comm]; exact h1⟩
  have u0 : ∀ i, u i ≠ 0 := fun i z => by have := hu i i; rw [z, inner_zero_left, ite_eq_left rfl] at this; exact zero_ne_one this
  let N : Fin 3 → E := fun i => ⟪u i, u i⟫_ℝ • A i - u i
  have N0 : ∀ i, N i ≠ 0 := fun i z => by
    obtain ⟨j, ji, k⟩ := joined i
    have : ⟪N i, A j⟫_ℝ = 0 := by rw [z, inner_zero_left]
    rw [inner_sub_left, real_inner_smul_left, hu, ite_eq_right (Ne.symm ji), sub_zero] at this
    exact (mul_eq_zero.1 this).elim (fun q => u0 i (inner_self_eq_zero.1 q)) k
  have ch : ∀ v, ¬Pm (Y v) (Z v) → _ := fun v hv => changed hu li (hZ.nx v) (hZ.ny v) (fun i => by
    rw [← hZ.sq, real_inner_comm (Y v), real_inner_comm (Y v), (hA i).sq]) hv
  by_cases all : ∀ v, Pm (Y v) (Z v)
  · exact nc ⟨R, all⟩
  push Not at all
  obtain ⟨w, hw⟩ := all
  obtain ⟨i, -, -, m, m0, hm⟩ := ch w hw
  let S : Fin 5 → Finset V := fun k => F.filter fun v => ⟪(![N 0, N 1, N 2, u i, m] : Fin 5 → E) k, Z v⟫_ℝ = 0 ∧ ⟪(![N 0, N 1, N 2, u i, m] : Fin 5 → E) k, Y v⟫_ℝ = 0
  have hS : ∀ k, (S k).card ≤ 2 := fun k => by
    have k0 : (![N 0, N 1, N 2, u i, m] : Fin 5 → E) k ≠ 0 := by
      fin_cases k
      exacts [N0 0, N0 1, N0 2, u0 i, m0]
    exact le_two hc' k0 k0 _ fun v hv => (Finset.mem_filter.1 hv).2
  have cov : F ⊆ Finset.univ.biUnion S := fun v hv => by
    rw [Finset.mem_biUnion]
    by_cases k : Pm (Y v) (Z v)
    · have q := hm (Z v) (by
        have := hZ.sq v w
        rw [real_inner_comm, k.symm.sq (Y w), real_inner_comm, this])
      rcases q with q | q
      · exact ⟨3, Finset.mem_univ _, Finset.mem_filter.2 ⟨hv, q, (k.inner' _).2 q⟩⟩
      · exact ⟨4, Finset.mem_univ _, Finset.mem_filter.2 ⟨hv, q, (k.inner' _).2 q⟩⟩
    · obtain ⟨j, q, q', -⟩ := ch v k
      fin_cases j
      · exact ⟨0, Finset.mem_univ _, Finset.mem_filter.2 ⟨hv, q, q'⟩⟩
      · exact ⟨1, Finset.mem_univ _, Finset.mem_filter.2 ⟨hv, q, q'⟩⟩
      · exact ⟨2, Finset.mem_univ _, Finset.mem_filter.2 ⟨hv, q, q'⟩⟩
  have := (Finset.card_le_card cov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 2 fun k _ => hS k))
  simp at this
  omega

/-- **Sections 1 to 3 for unit vectors.** -/
theorem dichotomy {X Y : V → E} (h : Two X Y) (h11 : AtLeast 11 V) : Cong X Y ∨ ∃ e, ThreePlanes e X ∧ Cong (flip e 1 0 X) Y := by
  by_cases hc : CommonPlane X Y
  · exact plane_case h hc
  · by_contra k
    push Not at k
    obtain ⟨F, hF⟩ := h11
    have := at_most_ten h hc k.1 F
    omega

end ElevenRays
