import RamseyTest.Statement

/-! # Section 3: identity (7) and the colouring, for any finite set of points with weights -/

open scoped InnerProductSpace

namespace RamseyTest

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {D : Derivation ℚ ℝ ℝ}

theorem D_sum {α : Type*} (s : Finset α) (f : α → ℝ) : D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := map_sum D f s

theorem D_mul (a b : ℝ) : D (a * b) = a * D b + b * D a := by rw [D.leibniz]; rfl

/-! ### Congruent families differ by a linear isometry after a translation -/

theorem exists_isometry {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {a b : ι → W} (h : ∀ i j, ⟪a i, a j⟫_ℝ = ⟪b i, b j⟫_ℝ) :
    ∃ U : W →ₗᵢ[ℝ] W, ∀ i, U (a i) = b i := by
  classical
  let A : (ι → ℝ) →ₗ[ℝ] W := Fintype.linearCombination ℝ a
  let B : (ι → ℝ) →ₗ[ℝ] W := Fintype.linearCombination ℝ b
  have hA : ∀ f, A f = ∑ i, f i • a i := fun f => Fintype.linearCombination_apply ℝ a f
  have hB : ∀ f, B f = ∑ i, f i • b i := fun f => Fintype.linearCombination_apply ℝ b f
  have nrm : ∀ f, ‖B f‖ = ‖A f‖ := fun f => by
    have : ⟪B f, B f⟫_ℝ = ⟪A f, A f⟫_ℝ := by
      rw [hA, hB]; simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have ker : LinearMap.ker A ≤ LinearMap.ker B := fun f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    exact norm_eq_zero.1 (by rw [nrm, hf, norm_zero])
  let L : LinearMap.range A →ₗ[ℝ] W := (LinearMap.ker A).liftQ B ker ∘ₗ A.quotKerEquivRange.symm.toLinearMap
  have hL : ∀ f, L ⟨A f, f, rfl⟩ = B f := fun f => by
    have : A.quotKerEquivRange.symm ⟨A f, f, rfl⟩ = (LinearMap.ker A).mkQ f := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [this]; exact Submodule.liftQ_apply _ _ _
  let L' : LinearMap.range A →ₗᵢ[ℝ] W := ⟨L, by rintro ⟨_, f, rfl⟩; rw [hL]; exact nrm f⟩
  refine ⟨L'.extend, fun i => ?_⟩
  have e : A (Pi.single i 1) = a i := by rw [hA]; simp [Pi.single_apply]
  have e' : B (Pi.single i 1) = b i := by rw [hB]; simp [Pi.single_apply]
  have k := L'.extend_apply ⟨A (Pi.single i 1), _, rfl⟩
  rw [← e', ← hL, ← e]; exact k

/-! ### Identity (7) -/

/-- The computation: orthonormal `u k`, `z i = t + Σ x_ik u_k`. -/
theorem speed_sum {ν : Type*} [Fintype ν] {x : ι → EuclideanSpace ℝ κ} {w : ι → ℝ} (h : Weights D x w) (t : ν → ℝ) (u : κ → ν → ℝ)
    (ho : ∀ k l, ∃ c : ℚ, ∑ n, u k n * u l n = c) (h1 : ∀ i, ∑ n, (∑ k, D (x i k) * u k n) ^ 2 = speed D (x i)) :
    ∑ i, w i * ∑ n, D (t n + ∑ k, x i k * u k n) ^ 2 = 1 := by
  -- the skew matrix
  have skew : ∀ k l, ∑ n, u k n * D (u l n) = -∑ n, u l n * D (u k n) := fun k l => by
    obtain ⟨c, hc⟩ := ho k l
    have := congrArg D hc
    rw [D_sum, show D (c : ℝ) = 0 from D.map_algebraMap c] at this
    simp only [D_mul, Finset.sum_add_distrib] at this
    linarith
  have ex : ∀ i n, D (t n + ∑ k, x i k * u k n) = D (t n) + ∑ k, x i k * D (u k n) + ∑ k, D (x i k) * u k n := fun i n => by
    rw [map_add, D_sum]; simp only [D_mul, Finset.sum_add_distrib]
    rw [add_assoc]; congr 2; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- three sums that vanish
  have s1 : ∀ n, ∑ i, w i * (D (t n) + ∑ k, x i k * D (u k n)) ^ 2 = 0 := fun n => by
    have e : ∀ i, w i * (D (t n) + ∑ k, x i k * D (u k n)) ^ 2 = D (t n) ^ 2 * w i + ∑ k, 2 * D (t n) * D (u k n) * (w i * x i k) +
        ∑ k, ∑ l, D (u k n) * D (u l n) * (w i * (x i k * x i l)) := fun i => by
      have a1 : ∑ k, 2 * D (t n) * D (u k n) * (w i * x i k) = 2 * D (t n) * w i * ∑ k, x i k * D (u k n) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      have a2 : ∑ k, ∑ l, D (u k n) * D (u l n) * (w i * (x i k * x i l)) = w i * ((∑ k, x i k * D (u k n)) * ∑ l, x i l * D (u l n)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [a1, a2]; ring
    simp only [e, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, h.total, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.first]
    have : ∑ i, ∑ k, ∑ l, D (u k n) * D (u l n) * (w i * (x i k * x i l)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ => by rw [← Finset.mul_sum, h.second, mul_zero]
    rw [this]; simp
  have s2 : ∑ i, w i * ∑ n, D (t n) * ∑ k, D (x i k) * u k n = 0 := by
    have e : ∀ i, w i * ∑ n, D (t n) * ∑ k, D (x i k) * u k n = ∑ k, (∑ n, D (t n) * u k n) * (w i * D (x i k)) := fun i => by
      simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => by ring
    simp only [e]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, h.velocity, mul_zero]
  have s3 : ∑ i, w i * ∑ n, (∑ k, x i k * D (u k n)) * ∑ l, D (x i l) * u l n = 0 := by
    let m : κ → κ → ℝ := fun k l => ∑ i, w i * (x i k * D (x i l))
    let g : κ → κ → ℝ := fun k l => ∑ n, u l n * D (u k n)
    have e : ∑ i, w i * ∑ n, (∑ k, x i k * D (u k n)) * ∑ l, D (x i l) * u l n = ∑ k, ∑ l, m k l * g k l := by
      have e1 : ∀ i, w i * ∑ n, (∑ k, x i k * D (u k n)) * ∑ l, D (x i l) * u l n = ∑ k, ∑ l, w i * (x i k * D (x i l)) * g k l := fun i => by
        simp only [Finset.sum_mul_sum]; simp only [g, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ => by ring
      simp only [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_mul]
    have ms : ∀ k l, m k l = m l k := fun k l => by
      have := h.cross k l
      simp only [mul_sub, Finset.sum_sub_distrib] at this
      exact sub_eq_zero.1 this
    have gs : ∀ k l, g k l = -g l k := fun k l => skew l k
    have two : ∑ k, ∑ l, m k l * g k l = -∑ k, ∑ l, m k l * g k l := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [ms l k, gs l k]; ring
    rw [e]; linarith
  have fin : ∀ i, w i * ∑ n, D (t n + ∑ k, x i k * u k n) ^ 2 = ∑ n, w i * (D (t n) + ∑ k, x i k * D (u k n)) ^ 2 + 2 * (w i * ∑ n, D (t n) * ∑ k, D (x i k) * u k n) +
      2 * (w i * ∑ n, (∑ k, x i k * D (u k n)) * ∑ l, D (x i l) * u l n) + w i * speed D (x i) := fun i => by
    rw [← h1 i]
    simp only [ex, Finset.mul_sum (s := (Finset.univ : Finset ν)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  simp only [fin, Finset.sum_add_distrib, ← Finset.mul_sum, s2, s3, h.one]
  have s1' : ∑ i, w i * ∑ n, (D (t n) + ∑ k, x i k * D (u k n)) ^ 2 = 0 := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun n _ => s1 n
  rw [s1']; simp

/-- **Identity (7)**: for every congruent copy `z` in every dimension, `Σ wᵢ |D zᵢ|² = 1`. -/
theorem speed_copy {ν : Type*} [Fintype ν] {x : ι → EuclideanSpace ℝ κ} {w : ι → ℝ} (h : Weights D x w) {z : ι → EuclideanSpace ℝ ν} (hz : ∀ i j, dist (z i) (z j) = dist (x i) (x j)) :
    ∑ i, w i * speed D (z i) = 1 := by
  classical
  rcases isEmpty_or_nonempty ι with he | ⟨⟨o⟩⟩
  · have := h.one; simp at this
  -- both in the space of the two dimensions together
  let a : ι → EuclideanSpace ℝ (κ ⊕ ν) := fun i => WithLp.toLp 2 (Sum.elim (fun k => x i k - x o k) fun _ => 0)
  let b : ι → EuclideanSpace ℝ (κ ⊕ ν) := fun i => WithLp.toLp 2 (Sum.elim (fun _ => 0) fun n => z i n - z o n)
  have na : ∀ i j, ⟪a i, a j⟫_ℝ = ⟪x i - x o, x j - x o⟫_ℝ := fun i j => by simp [a, PiLp.inner_apply]
  have nb : ∀ i j, ⟪b i, b j⟫_ℝ = ⟪z i - z o, z j - z o⟫_ℝ := fun i j => by simp [b, PiLp.inner_apply]
  have g : ∀ i j, ⟪a i, a j⟫_ℝ = ⟪b i, b j⟫_ℝ := fun i j => by
    rw [na, nb, real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two, real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hz, hz, hz]
  obtain ⟨U, hU⟩ := exists_isometry g
  let e : κ → EuclideanSpace ℝ (κ ⊕ ν) := fun k => EuclideanSpace.single (Sum.inl k) 1
  let u : κ → κ ⊕ ν → ℝ := fun k n => U (e k) n
  have uo : ∀ k l, ∑ n, u k n * u l n = if k = l then 1 else 0 := fun k l => by
    have : ⟪U (e k), U (e l)⟫_ℝ = if k = l then 1 else 0 := by
      rw [U.inner_map_map]; simp [e, EuclideanSpace.inner_single_left, eq_comm]
    rw [← this, PiLp.inner_apply]; exact Finset.sum_congr rfl fun n _ => by simp [u, mul_comm]
  have ea : ∀ (c : κ → ℝ) n, (U (WithLp.toLp 2 (Sum.elim c fun _ => 0) : EuclideanSpace ℝ (κ ⊕ ν))) n = ∑ k, c k * u k n := fun c n => by
    have : (WithLp.toLp 2 (Sum.elim c fun _ => 0) : EuclideanSpace ℝ (κ ⊕ ν)) = ∑ k, c k • e k := by
      ext m
      simp only [WithLp.ofLp_sum, Finset.sum_apply, e, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rcases m with m | m <;> simp
    rw [this, map_sum]
    simp [u, WithLp.ofLp_sum, Finset.sum_apply]
  let t : κ ⊕ ν → ℝ := fun n => Sum.elim (fun _ => (0 : ℝ)) (fun n => z o n) n - ∑ k, x o k * u k n
  have pos : ∀ i n, t n + ∑ k, x i k * u k n = Sum.elim (fun _ => (0 : ℝ)) (fun n => z i n) n := fun i n => by
    have h1 : (U (a i)) n = ∑ k, (x i k - x o k) * u k n := ea _ n
    rw [hU] at h1
    simp only [sub_mul, Finset.sum_sub_distrib] at h1
    rcases n with n | n
    · have : (b i) (Sum.inl n) = 0 := rfl
      simp only [t, Sum.elim_inl]; linarith
    · have : (b i) (Sum.inr n) = z i n - z o n := rfl
      simp only [t, Sum.elim_inr]; linarith
  have key := speed_sum h t u (fun k l => ⟨if k = l then 1 else 0, by rw [uo]; split_ifs <;> simp⟩) (fun i => by
    have : ∀ n, (∑ k, D (x i k) * u k n) ^ 2 = ∑ k, ∑ l, D (x i k) * D (x i l) * (u k n * u l n) := fun n => by
      rw [pow_two, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, uo]
    simp [pow_two])
  rw [← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pos, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_zero, speed]
  simp

/-! ### The colouring -/

/-- **No congruent copy has one colour**, in any dimension. -/
theorem no_copy {ν : Type*} [Fintype ν] {x : ι → EuclideanSpace ℝ κ} {w : ι → ℝ} (h : Weights D x w) {z : ι → EuclideanSpace ℝ ν} (hz : ∀ i j, dist (z i) (z j) = dist (x i) (x j)) :
    ¬∀ i j, colour D w (z i) = colour D w (z j) := by
  classical
  intro hc
  have key := speed_copy h hz
  rcases isEmpty_or_nonempty ι with he | ⟨⟨o⟩⟩
  · simp at key
  haveI : Nonempty ι := ⟨o⟩
  set s : ℝ := (Fintype.card ι : ℝ) with hs
  have s0 : 0 < s := by rw [hs]; exact_mod_cast Fintype.card_pos
  -- each number differs from the one of the point `o` by an even integer and less than `1/s`
  have each : ∀ i, ∃ m : ℤ, |w i * speed D (z i) - w i * speed D (z o) - 2 * m| < 1 / s := fun i => by
    have e : colour D w (z i) i = colour D w (z o) i := congrFun (hc i o) i
    obtain ⟨m, hm⟩ := Int.ModEq.dvd (show _ ≡ _ [ZMOD _] from e.symm)
    refine ⟨m, ?_⟩
    have hm' : (⌊s * (w i * speed D (z i))⌋ : ℝ) - ⌊s * (w i * speed D (z o))⌋ = 2 * s * m := by rw [hs]; exact_mod_cast hm
    have a1 := Int.floor_le (s * (w i * speed D (z i))); have a2 := Int.lt_floor_add_one (s * (w i * speed D (z i)))
    have b1 := Int.floor_le (s * (w i * speed D (z o))); have b2 := Int.lt_floor_add_one (s * (w i * speed D (z o)))
    rw [lt_div_iff₀ s0, ← abs_of_pos s0, ← abs_mul, abs_lt]
    constructor <;> nlinarith
  choose m hm using each
  have tot : ∑ i, (w i * speed D (z i) - w i * speed D (z o) - 2 * m i) = 1 - 2 * (∑ i, m i : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, key, ← Finset.sum_mul, h.total, ← Finset.mul_sum]; push_cast; ring
  have lt : |1 - 2 * ((∑ i, m i : ℤ) : ℝ)| < 1 := by
    rw [← tot]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hm i).trans_le ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hs, mul_one_div_cancel s0.ne']
  have : |1 - 2 * (∑ i, m i : ℤ)| < 1 := by exact_mod_cast lt
  rw [Int.abs_lt_one_iff] at this
  omega

/-- **The colouring with a fixed number of colours for all dimensions at once**: `(2s)^s` colours for `s` points. -/
theorem uniform_colouring {d : ℕ} {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ} (h : Weights D x w) :
    ∃ c : ∀ m, EuclideanSpace ℝ (Fin m) → Fin ((2 * Fintype.card ι) ^ Fintype.card ι), ∀ m b, Congruent x b → ¬∃ k, ∀ i, c m (b i) = k := by
  classical
  have pos : 0 < Fintype.card ι := by
    rw [Fintype.card_pos_iff]
    by_contra n
    haveI := not_nonempty_iff.1 n
    have := h.one; simp at this
  have p2 : (0 : ℤ) < 2 * Fintype.card ι := by positivity
  have e : Fintype.card (ι → Fin (2 * Fintype.card ι)) = (2 * Fintype.card ι) ^ Fintype.card ι := by simp
  let f : ∀ m, EuclideanSpace ℝ (Fin m) → ι → Fin (2 * Fintype.card ι) := fun m z i =>
    ⟨(colour D w z i).toNat, by have := Int.emod_lt_of_pos ⌊Fintype.card ι * (w i * speed D z)⌋ p2; unfold colour; omega⟩
  refine ⟨fun m z => finCongr e (Fintype.equivFin _ (f m z)), fun m b hb ⟨k, hk⟩ => no_copy h hb fun i j => funext fun l => ?_⟩
  have h1 : f m (b i) = f m (b j) := (Fintype.equivFin _).injective ((finCongr e).injective ((hk i).trans (hk j).symm))
  have h2 : (colour D w (b i) l).toNat = (colour D w (b j) l).toNat := congrArg Fin.val (congrFun h1 l)
  have h3 : 0 ≤ colour D w (b i) l := Int.emod_nonneg _ p2.ne'
  have h4 : 0 ≤ colour D w (b j) l := Int.emod_nonneg _ p2.ne'
  omega

/-- **The colouring lemma**: points with weights that satisfy (5) and (6) are not Euclidean Ramsey. -/
theorem not_ramsey {d : ℕ} {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ} (h : Weights D x w) : ¬Ramsey x := fun k => by
  obtain ⟨c, hc⟩ := uniform_colouring h
  have pos : 0 < Fintype.card ι := by
    rw [Fintype.card_pos_iff]
    by_contra n
    haveI := not_nonempty_iff.1 n
    have := h.one; simp at this
  obtain ⟨m, -, hm⟩ := k _ ((by omega : 2 ≤ 2 * Fintype.card ι).trans (Nat.le_self_pow pos.ne' _))
  obtain ⟨b, hb, kb⟩ := hm (c m)
  exact hc m b hb kb

/-- `(2s)^s ≤ 32^16` for `s ≤ 16`. -/
theorem colours_le {s : ℕ} (h : s ≤ 16) : (2 * s) ^ s ≤ 32 ^ 16 := (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by norm_num) h)

end RamseyTest
