import SeparatedIslands.Caps

/-! # 038e, section 1: arcs in the gap of an orthonormal basis -/

open scoped InnerProductSpace
open Real (arccos arcsin sin cos tan arctan pi)

namespace SeparatedIslands

/-- The amplitude is reached, up to sign, on every half circle. -/
lemma peak (p w : ℝ) : ∃ u ∈ Set.Icc 0 pi, (cos u * p + sin u * w) ^ 2 = p ^ 2 + w ^ 2 := by
  rcases eq_or_ne (p ^ 2 + w ^ 2) 0 with h | h
  · have h1 : p ^ 2 = 0 := by linarith [sq_nonneg p, sq_nonneg w]
    have h2 : w ^ 2 = 0 := by linarith [sq_nonneg p, sq_nonneg w]
    refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
    rw [Real.cos_zero, Real.sin_zero, h2]; ring
  have h0 : 0 < p ^ 2 + w ^ 2 := lt_of_le_of_ne (by positivity) h.symm
  set R := √(p ^ 2 + w ^ 2) with hR
  have R0 : 0 < R := Real.sqrt_pos.2 h0
  have R2 : R ^ 2 = p ^ 2 + w ^ 2 := Real.sq_sqrt h0.le
  -- `s` is the sign of `w`
  obtain ⟨s, hs, sw⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ s * w = |w| := by
    rcases le_total 0 w with c | c
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg c, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos c]; ring⟩
  have e1 : (s * p / R) ^ 2 = p ^ 2 / R ^ 2 := by rw [div_pow, mul_pow, hs, one_mul]
  have l1 : (s * p / R) ^ 2 ≤ 1 := by rw [e1, div_le_one (by positivity), R2]; linarith [sq_nonneg w]
  have a := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 l1)
  refine ⟨arccos (s * p / R), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  have e2 : √(1 - (s * p / R) ^ 2) = s * w / R := by
    rw [sw, show 1 - (s * p / R) ^ 2 = (|w| / R) ^ 2 by
      rw [e1, div_pow, sq_abs, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), R2]; ring, Real.sqrt_sq (by positivity)]
  have e3 : s * p / R * p + s * w / R * w = s * R := by
    rw [show s * p / R * p + s * w / R * w = s * (p ^ 2 + w ^ 2) / R by ring, ← R2]; field_simp
  rw [Real.cos_arccos a.1 a.2, Real.sin_arccos, e2, e3, mul_pow, hs, one_mul, R2]

/-- The amplitude is reached within an eighth of the circle if `0 ≤ w/p ≤ 1`. -/
lemma peak_eighth {p w : ℝ} (hp : p ≠ 0) (h0 : 0 ≤ w * p) (h1 : w * p ≤ p ^ 2) :
    ∃ u ∈ Set.Icc 0 (pi / 4), (cos u * p + sin u * w) ^ 2 = p ^ 2 + w ^ 2 := by
  have p2 : 0 < p ^ 2 := by positivity
  have e : w / p = w * p / p ^ 2 := by field_simp
  refine ⟨arctan (w / p), ⟨Real.arctan_nonneg.2 (by rw [e]; positivity), ?_⟩, ?_⟩
  · rw [← Real.arctan_one]; exact Real.arctan_mono (by rw [e, div_le_one p2]; exact h1)
  · have c := Real.cos_sq_arctan (w / p)
    have s : sin (arctan (w / p)) = w / p * cos (arctan (w / p)) := by
      rw [← Real.tan_mul_cos (Real.cos_arctan_pos _).ne', Real.tan_arctan]
    rw [s, show cos (arctan (w / p)) * p + w / p * cos (arctan (w / p)) * w = cos (arctan (w / p)) * ((p ^ 2 + w ^ 2) / p) by field_simp, mul_pow, c]
    field_simp

/-- For `x y > 0` a difference of two numbers below 1/2 is below 1/2. -/
lemma sub_small {x y : ℝ} (h : 0 < x * y) (hx : x ^ 2 < 1 / 4) (hy : y ^ 2 < 1 / 4) : (x - y) ^ 2 < 1 / 4 := by
  rcases le_total (x ^ 2) (y ^ 2) with c | c <;> nlinarith

/-- **The heart of 038e**, in coordinates: `p`, `w` orthogonal unit vectors of `ℝ³`.  The eighth of the circle from `p` towards `w` contains a point
with a coordinate at least `1/√2`.

Proof (shorter than the text: no amplitude below `1/√2` can occur).  Let `q` be the end.  No coordinate vanishes on the arc, so `p i` and `q i` have the
same sign, and `|p i q j - p j q i| < 1/2`.  Hence the unit normal `r` has `r k ² < 1/2` and all amplitudes are above `1/√2`.  So no coordinate has a
stationary point on the arc: each is either doubling its square (`p i ² < 1/4`) or halving it (`q i ² < 1/4`).  Two of the three do the same, and at that
end the third one is above `1/√2`. -/
theorem eighth_leaves (p w : Fin 3 → ℝ) (hp : ∑ i, p i ^ 2 = 1) (hw : ∑ i, w i ^ 2 = 1) (o : ∑ i, p i * w i = 0) :
    ∃ u ∈ Set.Icc 0 (pi / 4), ∃ i, 1 / 2 ≤ (cos u * p i + sin u * w i) ^ 2 := by
  by_contra! hn
  have pi0 := Real.pi_pos
  let q : Fin 3 → ℝ := fun i => cos (pi / 4) * p i + sin (pi / 4) * w i
  have hP : ∀ i, p i ^ 2 < 1 / 2 := fun i => by simpa using hn 0 ⟨le_rfl, by positivity⟩ i
  have hQ : ∀ i, q i ^ 2 < 1 / 2 := fun i => hn (pi / 4) ⟨by positivity, le_rfl⟩ i
  have c2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have c0 : 0 < √2 / 2 := by positivity
  have qe : ∀ i, q i = √2 / 2 * (p i + w i) := fun i => by change cos (pi / 4) * p i + sin (pi / 4) * w i = _; rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have q2 : ∀ i, q i ^ 2 = 1 / 2 * (p i + w i) ^ 2 := fun i => by rw [qe, mul_pow, c2]
  -- all points of the arc are unit vectors
  have unit : ∀ u, ∑ i, (cos u * p i + sin u * w i) ^ 2 = 1 := fun u => by
    have e := Real.sin_sq_add_cos_sq u
    simp only [Fin.sum_univ_three] at hp hw o ⊢
    linear_combination cos u ^ 2 * hp + sin u ^ 2 * hw + 2 * cos u * sin u * o + e
  -- no coordinate vanishes
  have sum0 : ∀ v : Fin 3 → ℝ, ∑ i, v i ^ 2 = 1 → (∀ i, v i ^ 2 < 1 / 2) → ∀ i, v i ≠ 0 := fun v h1 h2 i e => by
    rw [Fin.sum_univ_three] at h1
    have := h2 0; have := h2 1; have := h2 2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at e <;> rw [e] at h1 <;> linarith
  have same : ∀ i, 0 < p i * q i := by
    intro i
    by_contra hneg
    have cont : ContinuousOn (fun u => cos u * p i + sin u * w i) (Set.uIcc 0 (pi / 4)) := by fun_prop
    have m : (0:ℝ) ∈ Set.uIcc (cos 0 * p i + sin 0 * w i) (cos (pi / 4) * p i + sin (pi / 4) * w i) := by
      rw [Set.mem_uIcc, show cos 0 * p i + sin 0 * w i = p i by simp]
      change (p i ≤ 0 ∧ 0 ≤ q i) ∨ (q i ≤ 0 ∧ 0 ≤ p i)
      rcases le_total 0 (p i) with c | c <;> rcases le_total 0 (q i) with d | d
      · have : p i * q i = 0 := le_antisymm (not_lt.1 hneg) (mul_nonneg c d)
        rcases mul_eq_zero.1 this with e | e
        · exact .inl ⟨e.le, d⟩
        · exact .inr ⟨e.le, c⟩
      · exact .inr ⟨d, c⟩
      · exact .inl ⟨c, d⟩
      · have : p i * q i = 0 := le_antisymm (not_lt.1 hneg) (mul_nonneg_of_nonpos_of_nonpos c d)
        rcases mul_eq_zero.1 this with e | e
        · exact .inr ⟨d, e.ge⟩
        · exact .inl ⟨c, e.ge⟩
    obtain ⟨u, hu, e⟩ := intermediate_value_uIcc cont m
    rw [Set.uIcc_of_le (by positivity)] at hu
    exact sum0 _ (unit u) (hn u hu) i e
  -- the normal has small coordinates, so all amplitudes are large
  have small : ∀ i j, i ≠ j → (p i * w j - p j * w i) ^ 2 < 1 / 2 := fun i j _ => by
    have e : p i * q j - p j * q i = √2 / 2 * (p i * w j - p j * w i) := by rw [qe, qe]; ring
    have b : ∀ i j, (p i * q j) ^ 2 < 1 / 4 := fun i j => by
      rw [mul_pow]
      have := mul_lt_mul'' (hP i) (hQ j) (sq_nonneg _) (sq_nonneg _); linarith
    have := sub_small (x := p i * q j) (y := p j * q i) (by have := mul_pos (same i) (same j); nlinarith) (b i j) (b j i)
    rw [e, mul_pow, c2] at this; linarith
  have amp : ∀ k, 1 / 2 < p k ^ 2 + w k ^ 2 := by
    rw [Fin.sum_univ_three] at hp hw o
    have key : ∀ a b c a' b' c' : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 → a' ^ 2 + b' ^ 2 + c' ^ 2 = 1 → a * a' + b * b' + c * c' = 0 →
        (a * b' - b * a') ^ 2 < 1 / 2 → 1 / 2 < c ^ 2 + c' ^ 2 := fun a b c a' b' c' h1 h2 h3 h4 => by
      have : (a * b' - b * a') ^ 2 = 1 - (c ^ 2 + c' ^ 2) := by
        linear_combination (a' ^ 2 + b' ^ 2) * h1 + (1 - c ^ 2) * h2 - (a * a' + b * b' - c * c') * h3
      linarith
    have s01 := small 0 1 (by decide)
    have s12 := small 1 2 (by decide)
    have s20 := small 2 0 (by decide)
    have k0 := key _ _ (p 0) _ _ (w 0) (by linarith) (by linarith) (by linarith) s12
    have k1 := key _ _ (p 1) _ _ (w 1) (by linarith) (by linarith) (by linarith) s20
    have k2 := key _ _ _ _ _ _ hp hw o s01
    intro k
    match k with
    | 0 => exact k0
    | 1 => exact k1
    | 2 => exact k2
  -- so each coordinate is small at one end
  have ends : ∀ i, p i ^ 2 < 1 / 4 ∨ q i ^ 2 < 1 / 4 := fun i => by
    have pne : p i ≠ 0 := fun e => by have := same i; rw [e, zero_mul] at this; exact lt_irrefl _ this
    by_cases c1 : w i * p i < 0
    · right
      have h1 : 0 < p i * (p i + w i) := by
        have := same i; rw [qe] at this
        have : 0 < √2 / 2 * (p i * (p i + w i)) := by linarith
        exact (mul_pos_iff_of_pos_left c0).1 this
      have h2 := hP i
      rw [q2]; nlinarith
    · by_cases c2 : p i ^ 2 < w i * p i
      · left
        have h2 := hQ i
        rw [q2] at h2; nlinarith
      · obtain ⟨u, hu, e⟩ := peak_eighth pne (not_lt.1 c1) (not_lt.1 c2)
        have := hn u hu i
        rw [e] at this; linarith [amp i]
  have hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by have := unit (pi / 4); rwa [Fin.sum_univ_three] at this
  rw [Fin.sum_univ_three] at hp
  have p0 := hP 0; have p1 := hP 1; have p2 := hP 2; have r0 := hQ 0; have r1 := hQ 1; have r2 := hQ 2
  rcases ends 0 with a | a <;> rcases ends 1 with b | b <;> rcases ends 2 with c | c <;> linarith

/-- **Dimension four: half circles leave the gap.** -/
theorem half_leaves (p w : Fin 4 → ℝ) (hp : ∑ i, p i ^ 2 = 1) (hw : ∑ i, w i ^ 2 = 1) :
    ∃ u ∈ Set.Icc 0 pi, ∃ i, 1 / 2 ≤ (cos u * p i + sin u * w i) ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, 1 / 2 ≤ p i ^ 2 + w i ^ 2 := by
    by_contra! hn
    have h0 := hn 0; have h1 := hn 1; have h2 := hn 2; have h3 := hn 3
    rw [Fin.sum_univ_four] at hp hw; linarith
  obtain ⟨u, hu, e⟩ := peak (p i) (w i)
  exact ⟨u, hu, i, by rw [e]; exact hi⟩

section Vec
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma circ_norm {p w : H} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (o : ⟪p, w⟫_ℝ = 0) (u : ℝ) : ‖circ p w u‖ = 1 := by
  have h : ‖circ p w u‖ ^ 2 = 1 := by
    have o' : ⟪w, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
    rw [← real_inner_self_eq_norm_sq, circ]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, self_inner hp, self_inner hw, o, o']
    linear_combination Real.sin_sq_add_cos_sq u
  rcases TouchingIslands.sq_eq_one_iff_of_side h with e | e
  · exact e
  · linarith [norm_nonneg (circ p w u)]

/-- Starting the circle at another point. -/
lemma circ_shift (p w : H) (s u : ℝ) : circ p w (s + u) = circ (circ p w s) (circ p w (s + pi / 2)) u := by
  unfold circ
  rw [Real.cos_add, Real.sin_add, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  module

lemma circ_inner (p w e : H) (u : ℝ) : ⟪circ p w u, e⟫_ℝ = cos u * ⟪p, e⟫_ℝ + sin u * ⟪w, e⟫_ℝ := by
  rw [circ, inner_add_left, real_inner_smul_left, real_inner_smul_left]

lemma circ_inner_circ {p w : H} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (o : ⟪p, w⟫_ℝ = 0) (u v : ℝ) : ⟪circ p w u, circ p w v⟫_ℝ = cos (u - v) := by
  have o' : ⟪w, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
  unfold circ
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, self_inner hp, self_inner hw, o, o']
  rw [Real.cos_sub]; ring

variable {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ H)

lemma sum_coord {p : H} (hp : ‖p‖ = 1) : ∑ i, ⟪p, e i⟫_ℝ ^ 2 = 1 := by
  have := e.sum_sq_norm_inner_right p
  rw [hp] at this
  simpa [real_inner_comm] using this

lemma sum_mul_coord {p w : H} (o : ⟪p, w⟫_ℝ = 0) : ∑ i, ⟪p, e i⟫_ℝ * ⟪w, e i⟫_ℝ = 0 := by
  rw [← o, ← e.sum_inner_mul_inner p w]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm w (e i)]

lemma mem_gap {p : H} (hp : ‖p‖ = 1) : p ∈ openGap e ↔ ∀ i, ⟪p, e i⟫_ℝ ^ 2 < 1 / 2 := by
  unfold openGap
  simp only [Set.mem_ofPred_eq, hp, e.norm_eq_one]
  exact forall_congr' fun i => ⟨fun h => by linarith, fun h => by linarith⟩

lemma mem_closedGap {p : H} (hp : ‖p‖ = 1) : p ∈ closedGap e ↔ ∀ i, ⟪p, e i⟫_ℝ ^ 2 ≤ 1 / 2 := by
  unfold closedGap
  simp only [Set.mem_ofPred_eq, hp, e.norm_eq_one]
  exact forall_congr' fun i => ⟨fun h => by linarith, fun h => by linarith⟩

/-- A closed arc from `s` of length `d` in the gap, `n` coordinates; the core statement as hypothesis. -/
lemma arc_general {L : ℝ} (core : ∀ p w : Fin n → ℝ, ∑ i, p i ^ 2 = 1 → ∑ i, w i ^ 2 = 1 → ∑ i, p i * w i = 0 →
      ∃ u ∈ Set.Icc 0 L, ∃ i, 1 / 2 ≤ (cos u * p i + sin u * w i) ^ 2)
    {p w : H} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (o : ⟪p, w⟫_ℝ = 0) {s t : ℝ} (h : ∀ u ∈ Set.Icc s t, circ p w u ∈ openGap e) : t - s < L := by
  by_contra hn
  have h1 := circ_norm hp hw o s
  have h2 := circ_norm hp hw o (s + pi / 2)
  have h3 : ⟪circ p w s, circ p w (s + pi / 2)⟫_ℝ = 0 := by
    rw [circ_inner_circ hp hw o, show s - (s + pi / 2) = -(pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  obtain ⟨u, hu, i, k⟩ := core _ _ (sum_coord e h1) (sum_coord e h2) (sum_mul_coord e h3)
  have := (mem_gap e (circ_norm hp hw o (s + u))).1 (h (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩) i
  rw [circ_shift, circ_inner] at this
  linarith

/-- An arc given by an interval of any kind. -/
lemma interval_general {L : ℝ} (A : Set ℝ) (hA : A.OrdConnected) (G : ℝ → Prop) (hG : ∀ u ∈ A, G u)
    (core : ∀ s t, (∀ u ∈ Set.Icc s t, G u) → t - s < L) :
    (∀ u ∈ A, ∀ v ∈ A, |u - v| < L) ∧ MeasureTheory.volume A ≤ ENNReal.ofReal L := by
  have k : ∀ u ∈ A, ∀ v ∈ A, |u - v| < L := fun u hu v hv => by
    have h1 := core u v fun t ht => hG t (hA.out hu hv ht)
    have h2 := core v u fun t ht => hG t (hA.out hv hu ht)
    exact abs_lt.2 ⟨by linarith, h2⟩
  refine ⟨k, (Real.volume_le_diam A).trans (Metric.ediam_le fun u hu v hv => ?_)⟩
  rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal (k u hu v hv).le

end Vec
end SeparatedIslands
