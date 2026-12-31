import ElevenRays.Triple

/-! # The switch: it keeps all squared cosines and changes the congruence class; the frame is unique -/

open scoped InnerProductSpace
open TriangleRules
open CosineField hiding Congruent

namespace ElevenRays

variable {V : Type} {x y z : V → E} {e e' : Fin 3 → E}

/-! ### Congruence -/

theorem congruent_refl (x : V → E) : Congruent x x := ⟨LinearIsometryEquiv.refl ℝ E, fun v => ⟨1, one_ne_zero, by simp⟩⟩

theorem congruent_symm (h : Congruent x y) : Congruent y x := by
  obtain ⟨L, h⟩ := h
  refine ⟨L.symm, fun v => ?_⟩
  obtain ⟨r, hr, e⟩ := h v
  exact ⟨r⁻¹, inv_ne_zero hr, by rw [e, map_smul, L.symm_apply_apply, smul_smul, inv_mul_cancel₀ hr, one_smul]⟩

theorem congruent_trans (h : Congruent x y) (h' : Congruent y z) : Congruent x z := by
  obtain ⟨L, h⟩ := h
  obtain ⟨M, h'⟩ := h'
  refine ⟨L.trans M, fun v => ?_⟩
  obtain ⟨r, hr, e⟩ := h v
  obtain ⟨s, hs, f⟩ := h' v
  exact ⟨s * r, mul_ne_zero hs hr, by rw [f, e, map_smul, smul_smul]; rfl⟩

theorem congruent_of_pm (h : ∀ v, Pm (y v) (x v)) : Congruent x y :=
  ⟨LinearIsometryEquiv.refl ℝ E, fun v => (h v).elim (fun e => ⟨1, one_ne_zero, by simpa using e⟩) fun e => ⟨-1, by norm_num, by simpa using e⟩⟩

/-- The signed product of a triple is the same for congruent placements. -/
theorem congruent_tri (h : Congruent x y) (a b c : V) : SignField.tri (y a) (y b) (y c) = SignField.tri (x a) (x b) (x c) := by
  obtain ⟨L, h⟩ := h
  obtain ⟨r, hr, e1⟩ := h a
  obtain ⟨s, hs, e2⟩ := h b
  obtain ⟨t, ht, e3⟩ := h c
  unfold SignField.tri
  rw [e1, e2, e3]
  simp only [real_inner_smul_left, real_inner_smul_right, L.inner_map_map, norm_smul, L.norm_map, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show s * (r * ⟪x a, x b⟫_ℝ) * (t * (s * ⟪x b, x c⟫_ℝ)) * (r * (t * ⟪x c, x a⟫_ℝ)) = (r ^ 2 * s ^ 2 * t ^ 2) * (⟪x a, x b⟫_ℝ * ⟪x b, x c⟫_ℝ * ⟪x c, x a⟫_ℝ) by ring,
    show r ^ 2 * ‖x a‖ ^ 2 * (s ^ 2 * ‖x b‖ ^ 2) * (t ^ 2 * ‖x c‖ ^ 2) = (r ^ 2 * s ^ 2 * t ^ 2) * (‖x a‖ ^ 2 * ‖x b‖ ^ 2 * ‖x c‖ ^ 2) by ring,
    mul_div_mul_left _ _ (by positivity)]

/-- **A rotation is enough**: the orthogonal map can be chosen with determinant 1. -/
theorem rotation (h : Congruent x y) : ∃ L : E ≃ₗᵢ[ℝ] E, LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∧ ∀ v, ∃ r : ℝ, r ≠ 0 ∧ y v = r • L (x v) := by
  obtain ⟨L, h⟩ := h
  have d : LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∨ LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have h1 := b.toBasis.det_comp (L.toLinearEquiv : E →ₗ[ℝ] E) b.toBasis
    rw [b.toBasis.det_self, mul_one] at h1
    rw [← h1]
    have h2 := b.det_to_matrix_orthonormalBasis_real (b.map L)
    have h3 : (⇑(L.toLinearEquiv : E →ₗ[ℝ] E) ∘ ⇑b.toBasis) = ⇑(b.map L) := by ext i; simp
    rw [h3]; exact h2
  rcases d with d | d
  · exact ⟨L, d, h⟩
  · refine ⟨L.trans (LinearIsometryEquiv.neg ℝ), ?_, fun v => ?_⟩
    · have : ((L.trans (LinearIsometryEquiv.neg ℝ)).toLinearEquiv : E →ₗ[ℝ] E) = (-1 : ℝ) • (L.toLinearEquiv : E →ₗ[ℝ] E) := by ext p; simp
      rw [this, LinearMap.det_smul, d]; norm_num [finrank_euclideanSpace]
    · obtain ⟨r, hr, e⟩ := h v
      exact ⟨-r, neg_ne_zero.2 hr, by rw [e]; simp⟩

/-! ### Coordinates -/

theorem third : ∀ i k : Fin 3, k ≠ i → ∃ j, j ≠ i ∧ j ≠ k ∧ ∀ m, m = i ∨ m = k ∨ m = j := by decide

theorem index3 : ∀ {i k j : Fin 3}, k ≠ i → j ≠ i → j ≠ k → ∀ m, m = i ∨ m = k ∨ m = j := by decide

theorem expand3 (he : Orthonormal ℝ e) {i k j : Fin 3} (ki : k ≠ i) (ji : j ≠ i) (jk : j ≠ k) (p q : E) :
    ⟪p, q⟫_ℝ = ⟪e i, p⟫_ℝ * ⟪e i, q⟫_ℝ + ⟪e k, p⟫_ℝ * ⟪e k, q⟫_ℝ + ⟪e j, p⟫_ℝ * ⟪e j, q⟫_ℝ := by
  rw [expand he]
  revert ki ji jk
  fin_cases i <;> fin_cases k <;> fin_cases j <;> intro ki ji jk <;> first | exact absurd rfl ki | exact absurd rfl ji | exact absurd rfl jk | skip
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals ring

theorem unit_e (he : Orthonormal ℝ e) (i : Fin 3) : ⟪e i, e i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he.1, one_pow]

theorem mirror_self (he : Orthonormal ℝ e) (k : Fin 3) (p : E) : ⟪e k, mirror (e k) p⟫_ℝ = -⟪e k, p⟫_ℝ := by rw [mirror_right, unit_e he]; ring

theorem mirror_other (he : Orthonormal ℝ e) {k m : Fin 3} (h : m ≠ k) (p : E) : ⟪e m, mirror (e k) p⟫_ℝ = ⟪e m, p⟫_ℝ := by rw [mirror_right, he.2 (Ne.symm h)]; ring

theorem mirror_ne (he : Orthonormal ℝ e) (k : Fin 3) {p : E} (hp : p ≠ 0) : mirror (e k) p ≠ 0 := fun h => hp (by
  have := mirror_inner (unit_e he k) p p; rw [h, inner_zero_left] at this; exact inner_self_eq_zero.1 this.symm)

theorem ext_coords (he : Orthonormal ℝ e) {p q : E} (h : ∀ i, ⟪e i, p⟫_ℝ = ⟪e i, q⟫_ℝ) : p = q := by
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  rw [expand he]; simp only [inner_sub_right, h, sub_self]; ring

variable (h : ThreePlanes e x)
include h

/-- A ray that is not a non-axis ray of plane `i` has a second zero. -/
theorem ThreePlanes.zero {i k j : Fin 3} (all : ∀ m, m = i ∨ m = k ∨ m = j) {v : V} (hv : ¬InPlane e x i v) : ⟪e k, x v⟫_ℝ = 0 ∨ ⟪e j, x v⟫_ℝ = 0 := by
  by_contra n
  push Not at n
  obtain ⟨m, hm⟩ := h.cover v
  rcases all m with rfl | rfl | rfl
  · exact hv ⟨hm, fun q hq => by rcases all q with rfl | rfl | rfl; exacts [absurd rfl hq, n.1, n.2]⟩
  · exact n.1 hm
  · exact n.2 hm

theorem ThreePlanes.flip_ne (h0 : ∀ v, x v ≠ 0) (k i : Fin 3) (v : V) : flip e k i x v ≠ 0 := by
  by_cases p : InPlane e x i v
  · rw [flip_pos p]; exact mirror_ne h.frame k (h0 v)
  · rw [flip_neg p]; exact h0 v

/-- **The switch keeps every squared cosine.** -/
theorem ThreePlanes.same {i k : Fin 3} (ki : k ≠ i) : SameCosines x (flip e k i x) := by
  obtain ⟨j, ji, jk, all⟩ := third i k ki
  have nm : ∀ v, ‖flip e k i x v‖ ^ 2 = ‖x v‖ ^ 2 := fun v => by
    by_cases p : InPlane e x i v
    · rw [flip_pos p, ← real_inner_self_eq_norm_sq, mirror_inner (unit_e h.frame k), real_inner_self_eq_norm_sq]
    · rw [flip_neg p]
  have mix : ∀ v w, InPlane e x i v → ¬InPlane e x i w → ⟪mirror (e k) (x v), x w⟫_ℝ ^ 2 = ⟪x v, x w⟫_ℝ ^ 2 := fun v w hv hw => by
    rw [mirror_left, expand3 h.frame ki ji jk (x v) (x w), hv.1]
    rcases h.zero all hw with z | z <;> rw [z] <;> ring
  intro v w
  unfold cosSq
  rw [nm, nm]
  congr 1
  by_cases p : InPlane e x i v <;> by_cases q : InPlane e x i w
  · rw [flip_pos p, flip_pos q, mirror_inner (unit_e h.frame k)]
  · rw [flip_pos p, flip_neg q, mix v w p q]
  · rw [flip_neg p, flip_pos q, real_inner_comm, mix w v q p, real_inner_comm]
  · rw [flip_neg p, flip_neg q]

omit h in
/-- **The signed product of a triple with one non-axis ray in each plane** is not zero, and the switch changes its sign. -/
theorem tri_flip (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) {i k j : Fin 3} (ki : k ≠ i) (ji : j ≠ i) (jk : j ≠ k) {a b c : V} (ha : InPlane e x i a) (hb : InPlane e x k b) (hc : InPlane e x j c) :
    SignField.tri (x a) (x b) (x c) ≠ 0 ∧ SignField.tri (flip e k i x a) (flip e k i x b) (flip e k i x c) = -SignField.tri (x a) (x b) (x c) := by
  have na := norm_ne_zero_iff.2 (h0 a); have nb := norm_ne_zero_iff.2 (h0 b); have nc := norm_ne_zero_iff.2 (h0 c)
  have eab := expand3 he ki ji jk (x a) (x b)
  have ebc := expand3 he ki ji jk (x b) (x c)
  have eca := expand3 he ki ji jk (x c) (x a)
  rw [ha.1, hb.1] at eab; rw [hb.1, hc.1] at ebc; rw [ha.1, hc.1] at eca
  have a1 := ha.2 k ki; have a2 := ha.2 j ji; have b1 := hb.2 i (Ne.symm ki); have b2 := hb.2 j jk; have c1 := hc.2 i (Ne.symm ji); have c2 := hc.2 k (Ne.symm jk)
  constructor
  · unfold SignField.tri
    refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (by positivity)
    · rw [eab]; simpa using ⟨a2, b2⟩
    · rw [ebc]; simpa using ⟨b1, c1⟩
    · rw [eca]; simpa using ⟨c2, a1⟩
  · have hb' : ¬InPlane e x i b := fun n => b1 n.1
    have hc' : ¬InPlane e x i c := fun n => c1 n.1
    rw [flip_pos ha, flip_neg hb', flip_neg hc']
    have nm : ‖mirror (e k) (x a)‖ ^ 2 = ‖x a‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq, mirror_inner (unit_e he k), real_inner_self_eq_norm_sq]
    unfold SignField.tri
    rw [nm, mirror_left, mirror_right, eab, eca, hb.1, ← neg_div]
    congr 1; ring

/-- **The switch changes the congruence class.** -/
theorem ThreePlanes.not_congruent (h0 : ∀ v, x v ≠ 0) {i k : Fin 3} (ki : k ≠ i) : ¬Congruent x (flip e k i x) := fun c => by
  obtain ⟨j, ji, jk, -⟩ := third i k ki
  obtain ⟨a, ha⟩ := h.each i
  obtain ⟨b, hb⟩ := h.each k
  obtain ⟨d, hd⟩ := h.each j
  obtain ⟨n, m⟩ := tri_flip h0 h.frame ki ji jk ha hb hd
  rw [congruent_tri c] at m
  exact n (by linarith)

omit h in
/-- **Either axis**: the two choices of the axis give the same rays. -/
theorem flip_other (he : Orthonormal ℝ e) {i k j : Fin 3} (ki : k ≠ i) (ji : j ≠ i) (jk : j ≠ k) (v : V) : Pm (flip e j i x v) (flip e k i x v) := by
  by_cases p : InPlane e x i v
  · rw [flip_pos p, flip_pos p]
    right
    refine ext_coords he fun m => ?_
    rw [inner_neg_right]
    have all : m = i ∨ m = k ∨ m = j := index3 ki ji jk m
    rcases all with rfl | rfl | rfl
    · rw [mirror_other he (Ne.symm ji), mirror_other he (Ne.symm ki), p.1, neg_zero]
    · rw [mirror_other he (Ne.symm jk), mirror_self he]; ring
    · rw [mirror_self he, mirror_other he jk]
  · rw [flip_neg p, flip_neg p]; exact Or.inl rfl

/-- One reflection of space in a coordinate plane does two of the switches at once. -/
theorem ThreePlanes.two_at_once {i k j : Fin 3} (ki : k ≠ i) (ji : j ≠ i) (jk : j ≠ k) : Congruent (flip e j i x) (flip e j k x) := by
  obtain ⟨R, hR⟩ := mirror_iso (unit_e h.frame j)
  have he := h.frame
  suffices s : ∀ v, Pm (flip e j k x v) (R (flip e j i x v)) from
    ⟨R, fun v => (s v).elim (fun e => ⟨1, one_ne_zero, by simpa using e⟩) fun e => ⟨-1, by norm_num, by simpa using e⟩⟩
  intro v
  rw [← hR]
  by_cases p : InPlane e x i v
  · have q : ¬InPlane e x k v := fun q => p.2 k ki q.1
    rw [flip_pos p, flip_neg q]
    left
    refine ext_coords he fun m => ?_
    by_cases mj : m = j
    · subst mj; rw [mirror_self he, mirror_self he, neg_neg]
    · rw [mirror_other he mj, mirror_other he mj]
  · rw [flip_neg p]
    by_cases q : InPlane e x k v
    · rw [flip_pos q]; exact Or.inl rfl
    rw [flip_neg q]
    have all : ∀ m, m = i ∨ m = k ∨ m = j := index3 ki ji jk
    have all' : ∀ m, m = k ∨ m = i ∨ m = j := fun m => by have := all m; tauto
    by_cases z : ⟪e j, x v⟫_ℝ = 0
    · left
      refine ext_coords he fun m => ?_
      by_cases mj : m = j
      · subst mj; rw [mirror_self he, z, neg_zero]
      · rw [mirror_other he mj]
    · right
      have z1 := (h.zero all p).resolve_right z
      have z2 := (h.zero all' q).resolve_right z
      refine ext_coords he fun m => ?_
      rw [inner_neg_right]
      rcases all m with rfl | rfl | rfl
      · rw [mirror_other he (Ne.symm ji), z2, neg_zero]
      · rw [mirror_other he (Ne.symm jk), z1, neg_zero]
      · rw [mirror_self he, neg_neg]

/-- **All ways of doing the switch are congruent to each other.** -/
theorem ThreePlanes.all_congruent {i k i' k' : Fin 3} (ki : k ≠ i) (ki' : k' ≠ i') : Congruent (flip e k i x) (flip e k' i' x) := by
  have a : ∀ i k j : Fin 3, k ≠ i → j ≠ i → j ≠ k → Congruent (flip e k i x) (flip e j i x) := fun i k j ki ji jk => congruent_of_pm (flip_other h.frame ki ji jk)
  have b : ∀ i k j : Fin 3, k ≠ i → j ≠ i → j ≠ k → Congruent (flip e j i x) (flip e j k x) := fun i k j ki ji jk => h.two_at_once ki ji jk
  have base : ∀ i k : Fin 3, k ≠ i → Congruent (flip e 1 0 x) (flip e k i x) := by
    have s1 := a 0 1 2 (by decide) (by decide) (by decide)
    have s2 := congruent_trans s1 (b 0 1 2 (by decide) (by decide) (by decide))
    have s3 := congruent_trans s2 (a 1 2 0 (by decide) (by decide) (by decide))
    have s4 := congruent_trans s3 (b 1 2 0 (by decide) (by decide) (by decide))
    have s5 := congruent_trans s4 (a 2 0 1 (by decide) (by decide) (by decide))
    intro i k ki
    fin_cases i <;> fin_cases k
    exacts [absurd rfl ki, congruent_refl _, s1, s3, absurd rfl ki, s2, s4, s5, absurd rfl ki]
  exact congruent_trans (congruent_symm (base i k ki)) (base i' k' ki')

/-- **The frame is unique** from ten rays on, up to permuting and reversing the axes. -/
theorem ThreePlanes.unique (hx : BowTies.IsRays x) (h' : ThreePlanes e' x) (h10 : AtLeast 10 V) : ∃ σ : Equiv.Perm (Fin 3), ∀ i, Pm (e' i) (e (σ i)) := by
  classical
  obtain ⟨F, hF⟩ := h10
  have he := h.frame
  have he' := h'.frame
  have line : ∀ p q : E, ⟪p, p⟫_ℝ = 1 → ⟪q, q⟫_ℝ = 1 → (∃ r : ℝ, q = r • p) → Pm q p := by
    rintro p q hp hq ⟨r, rfl⟩
    rw [real_inner_smul_left, real_inner_smul_right, hp] at hq
    rcases mul_self_eq_one_iff.1 (by linarith : r * r = 1) with rfl | rfl
    · left; simp
    · right; simp
  choose f hf using h.cover
  choose f' hf' using h'.cover
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := F) (t := Finset.univ) (f := f) (n := 3) (fun _ _ => Finset.mem_univ _) (by simp; omega)
  obtain ⟨i', -, hi'⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := F.filter fun v => f v = i) (t := Finset.univ) (f := f') (n := 1) (fun _ _ => Finset.mem_univ _)
    (by simp; omega)
  obtain ⟨v, hv, w, hw, vw⟩ := Finset.one_lt_card.1 hi'
  simp only [Finset.mem_filter] at hv hw
  have ii : Pm (e' i') (e i) := by
    apply line _ _ (unit_e he i) (unit_e he' i')
    refine Fields.parallel_of_orth (n := x v) (m := x w) (hx.ne_zero v) (hx.not_parallel v w vw) (he.ne_zero i) ?_ ?_ ?_ ?_
    · rw [real_inner_comm, ← hv.1.2]; exact hf v
    · rw [real_inner_comm, ← hw.1.2]; exact hf w
    · rw [real_inner_comm, ← hv.2]; exact hf' v
    · rw [real_inner_comm, ← hw.2]; exact hf' w
  have every : ∀ j, ∃ m, Pm (e' m) (e j) := fun j => by
    by_cases ji : j = i
    · exact ⟨i', ji ▸ ii⟩
    obtain ⟨k, ki, kj, all⟩ := third i j ji
    obtain ⟨w, hw⟩ := h.each j
    obtain ⟨m, hm⟩ := h'.cover w
    have mi : m ≠ i' := fun e => hw.2 i (Ne.symm ji) ((ii.inner _).1 (e ▸ hm))
    have z1 : ⟪e i, e' m⟫_ℝ = 0 := (ii.inner _).1 (he'.2 (Ne.symm mi))
    have z2 : ⟪e k, e' m⟫_ℝ = 0 := by
      rw [expand3 he ji ki kj (e' m) (x w), hw.1, z1] at hm
      have : ⟪e k, e' m⟫_ℝ * ⟪e k, x w⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (hw.2 k kj)
    refine ⟨m, line _ _ (unit_e he j) (unit_e he' m) ⟨⟪e j, e' m⟫_ℝ, ext_coords he fun q => ?_⟩⟩
    rw [real_inner_smul_right]
    rcases all q with rfl | rfl | rfl
    · rw [z1, he.2 (Ne.symm ji), mul_zero]
    · rw [unit_e he, mul_one]
    · rw [z2, he.2 kj, mul_zero]
  choose g hg using every
  have inj : Function.Injective g := fun a b ab => by
    by_contra n
    have t := (hg a).symm.trans (ab ▸ hg b)
    have := (t.inner (e a)).2 (he.2 (Ne.symm n))
    rw [unit_e he] at this
    exact one_ne_zero this
  refine ⟨(Equiv.ofBijective g (Finite.injective_iff_bijective.1 inj)).symm, fun i => ?_⟩
  have := hg ((Equiv.ofBijective g (Finite.injective_iff_bijective.1 inj)).symm i)
  rwa [show g ((Equiv.ofBijective g (Finite.injective_iff_bijective.1 inj)).symm i) = i from (Equiv.ofBijective g _).apply_symm_apply i] at this

omit h in
theorem flip_perm {σ : Equiv.Perm (Fin 3)} (hs : ∀ i, Pm (e' i) (e (σ i))) (k i : Fin 3) : flip e' k i x = flip e (σ k) (σ i) x := by
  have ip : ∀ v, InPlane e' x i v ↔ InPlane e x (σ i) v := fun v => by
    unfold InPlane
    rw [(hs i).inner]
    refine and_congr_right fun _ => ⟨fun p j hj => ?_, fun p j hj => ?_⟩
    · have := p (σ.symm j) fun e => hj (by rw [← e, σ.apply_symm_apply])
      rwa [Ne, (hs _).inner, σ.apply_symm_apply] at this
    · rw [Ne, (hs j).inner]; exact p _ (σ.injective.ne hj)
  have mm : ∀ p, mirror (e' k) p = mirror (e (σ k)) p := fun p => by
    rcases hs k with e | e
    · rw [e]
    · rw [e]; simp [mirror]
  ext1 v
  by_cases p : InPlane e' x i v
  · rw [flip_pos p, flip_pos ((ip v).1 p), mm]
  · rw [flip_neg p, flip_neg fun q => p ((ip v).2 q)]

end ElevenRays
