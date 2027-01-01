import StarFilling.Tools

/-! # The selection of one closed octant (064p, section 1) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays

namespace StarFilling

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

/-- All rays in one closed octant of the frame `e, f, g` with nonzero coordinate along `e`.  `p`, `q` (each 1 or -1) are the
signs of the products of the coordinates `e·f` and `e·g`, so `pq` is the sign for the pair `f`, `g`. -/
def Octant (x : V → E) (e f g : V) (p q : ℝ) : Set V :=
  {v | ⟪x v, x e⟫_ℝ ≠ 0 ∧ 0 ≤ p * (⟪x v, x e⟫_ℝ * ⟪x v, x f⟫_ℝ) ∧ 0 ≤ q * (⟪x v, x e⟫_ℝ * ⟪x v, x g⟫_ℝ)}

theorem Octant.swap {e f g : V} {p q : ℝ} : Octant x e f g p q = Octant x e g f q p := by
  ext v; unfold Octant; simp only [Set.mem_setOf_eq]; tauto

/-- The three rays of a frame. -/
structure Axes (x : V → E) (e f g : V) : Prop where
  rays : IsRays x
  ef : ⟪x e, x f⟫_ℝ = 0
  eg : ⟪x e, x g⟫_ℝ = 0
  fg : ⟪x f, x g⟫_ℝ = 0

theorem Axes.swap {e f g : V} (h : Axes x e f g) : Axes x e g f := ⟨h.rays, h.eg, h.ef, by rw [real_inner_comm]; exact h.fg⟩

/-- The inner product with positive weights. -/
theorem Axes.inner {e f g : V} (h : Axes x e f g) : ∃ k₁ k₂ k₃ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ ∀ v w : V,
    ⟪x v, x w⟫_ℝ = k₁ * (⟪x v, x e⟫_ℝ * ⟪x w, x e⟫_ℝ) + k₂ * (⟪x v, x f⟫_ℝ * ⟪x w, x f⟫_ℝ) + k₃ * (⟪x v, x g⟫_ℝ * ⟪x w, x g⟫_ℝ) :=
  ⟨(⟪x e, x e⟫_ℝ)⁻¹, (⟪x f, x f⟫_ℝ)⁻¹, (⟪x g, x g⟫_ℝ)⁻¹, inv_pos.2 (self_pos h.rays e), inv_pos.2 (self_pos h.rays f), inv_pos.2 (self_pos h.rays g),
    fun v w => by rw [parseval h.rays h.ef h.eg h.fg (x v) (x w)]; ring⟩

/-- No two rays of the octant are at a right angle. -/
theorem octant_free {e f g : V} (h : Axes x e f g) {p q : ℝ} (hp : p ^ 2 = 1) (hq : q ^ 2 = 1) : NoRightAngle x (Octant x e f g p q) := by
  obtain ⟨k₁, k₂, k₃, h1, h2, h3, i⟩ := h.inner
  rintro v ⟨v1, v2, v3⟩ w ⟨w1, w2, w3⟩ - o
  rw [i v w] at o
  have t1 : 0 < k₁ * (⟪x v, x e⟫_ℝ * ⟪x w, x e⟫_ℝ) ^ 2 := by positivity
  have t2 := mul_nonneg h2.le (mul_nonneg v2 w2)
  have t3 := mul_nonneg h3.le (mul_nonneg v3 w3)
  have : (k₁ * (⟪x v, x e⟫_ℝ * ⟪x w, x e⟫_ℝ) + k₂ * (⟪x v, x f⟫_ℝ * ⟪x w, x f⟫_ℝ) + k₃ * (⟪x v, x g⟫_ℝ * ⟪x w, x g⟫_ℝ)) * (⟪x v, x e⟫_ℝ * ⟪x w, x e⟫_ℝ) =
      k₁ * (⟪x v, x e⟫_ℝ * ⟪x w, x e⟫_ℝ) ^ 2 + k₂ * (p * (⟪x v, x e⟫_ℝ * ⟪x v, x f⟫_ℝ) * (p * (⟪x w, x e⟫_ℝ * ⟪x w, x f⟫_ℝ))) +
        k₃ * (q * (⟪x v, x e⟫_ℝ * ⟪x v, x g⟫_ℝ) * (q * (⟪x w, x e⟫_ℝ * ⟪x w, x g⟫_ℝ))) := by
    linear_combination (-k₂ * (⟪x v, x e⟫_ℝ * ⟪x v, x f⟫_ℝ) * (⟪x w, x e⟫_ℝ * ⟪x w, x f⟫_ℝ)) * hp +
      (-k₃ * (⟪x v, x e⟫_ℝ * ⟪x v, x g⟫_ℝ) * (⟪x w, x e⟫_ℝ * ⟪x w, x g⟫_ℝ)) * hq
  rw [o, zero_mul] at this
  linarith

/-- A base with a ray in the plane of `e` and `g` (coordinate 0 along `f`) is hit by every octant at `e`. -/
theorem octant_side {e f g : V} (h : Axes x e f g) {p q : ℝ} (hp : p ^ 2 = 1) (hq : q ^ 2 = 1) {t : Finset V} (ht : IsBase x t)
    {v : V} (hv : v ∈ t) (h0 : ⟪x v, x f⟫_ℝ = 0) : Hits (Octant x e f g p q) t := by
  obtain ⟨a, ha, b, hb, va, vb, ab, -⟩ := base_split ht hv
  obtain ⟨k₁, k₂, k₃, h1, h2, h3, i⟩ := h.inner
  have vv := self_pos h.rays v; have aa := self_pos h.rays a; have bb := self_pos h.rays b
  rw [i] at va vb ab vv aa bb
  rw [h0] at va vb vv
  by_cases hvO : v ∈ Octant x e f g p q
  · exact ⟨v, hv, hvO⟩
  have hv' : ⟪x v, x e⟫_ℝ = 0 ∨ q * (⟪x v, x e⟫_ℝ * ⟪x v, x g⟫_ℝ) < 0 := by
    by_contra hc; push Not at hc
    exact hvO ⟨hc.1, by rw [h0]; simp, hc.2⟩
  clear hvO
  simp only [Octant, Set.mem_setOf_eq] at *
  generalize ⟪x v, x e⟫_ℝ = v₁ at *
  generalize ⟪x v, x g⟫_ℝ = v₃ at *
  -- for a ray perpendicular to `v` the coordinates at `e` and `g` agree with the sign, and vanish together
  have agree : ∀ a₁ a₃ a₂ : ℝ, k₁ * (v₁ * a₁) + k₂ * (0 * a₂) + k₃ * (v₃ * a₃) = 0 → 0 ≤ q * (a₁ * a₃) ∧ (a₁ = 0 → a₃ = 0) := by
    intro a₁ a₃ a₂ ho
    rcases hv' with h' | h'
    · have v3 : v₃ ≠ 0 := by rintro rfl; rw [h'] at vv; simp at vv
      rw [h'] at ho
      have : k₃ * (v₃ * a₃) = 0 := by linarith
      have : a₃ = 0 := by simpa [h3.ne', v3] using this
      exact ⟨by rw [this]; simp, fun _ => this⟩
    · have n1 : v₁ ≠ 0 := by rintro rfl; simp at h'
      have n3 : v₃ ≠ 0 := by rintro rfl; simp at h'
      refine ⟨?_, fun h0 => ?_⟩
      · by_contra hc; push Not at hc
        have := mul_pos_of_neg_of_neg h' hc
        have e1 : q * (v₁ * v₃) * (q * (a₁ * a₃)) = (v₁ * a₁) * (v₃ * a₃) := by linear_combination (v₁ * v₃ * (a₁ * a₃)) * hq
        rw [e1] at this
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos this with h'' | h''
        · have := mul_pos h1 h''.1; have := mul_pos h3 h''.2; linarith
        · have := mul_neg_of_pos_of_neg h1 h''.1; have := mul_neg_of_pos_of_neg h3 h''.2; linarith
      · rw [h0] at ho
        have : k₃ * (v₃ * a₃) = 0 := by linarith
        simpa [h3.ne', n3] using this
  obtain ⟨a13, a10⟩ := agree _ _ _ va
  obtain ⟨b13, b10⟩ := agree _ _ _ vb
  by_cases a0 : ⟪x a, x e⟫_ℝ = 0
  · have a3 := a10 a0
    rw [a0, a3] at ab aa
    have a2 : ⟪x a, x f⟫_ℝ ≠ 0 := by intro h'; rw [h'] at aa; simp at aa
    have b2 : ⟪x b, x f⟫_ℝ = 0 := by
      have : k₂ * (⟪x a, x f⟫_ℝ * ⟪x b, x f⟫_ℝ) = 0 := by linarith
      simpa [h2.ne', a2] using this
    refine ⟨b, hb, ?_, by rw [b2]; simp, b13⟩
    intro b0; rw [b0, b10 b0, b2] at bb; simp at bb
  by_cases b0 : ⟪x b, x e⟫_ℝ = 0
  · have b3 := b10 b0
    rw [b0, b3] at ab bb
    have b2 : ⟪x b, x f⟫_ℝ ≠ 0 := by intro h'; rw [h'] at bb; simp at bb
    have a2 : ⟪x a, x f⟫_ℝ = 0 := by
      have : k₂ * (⟪x a, x f⟫_ℝ * ⟪x b, x f⟫_ℝ) = 0 := by linarith
      simpa [h2.ne', b2] using this
    exact ⟨a, ha, a0, by rw [a2]; simp, a13⟩
  by_cases ha2 : 0 ≤ p * (⟪x a, x e⟫_ℝ * ⟪x a, x f⟫_ℝ)
  · exact ⟨a, ha, a0, ha2, a13⟩
  refine ⟨b, hb, b0, ?_, b13⟩
  by_contra hb2
  push Not at ha2 hb2
  have m1 := mul_pos h2 (mul_pos_of_neg_of_neg ha2 hb2)
  have m3 := mul_nonneg h3.le (mul_nonneg a13 b13)
  have m0 : 0 < k₁ * (⟪x a, x e⟫_ℝ * ⟪x b, x e⟫_ℝ) ^ 2 := by positivity
  have : (k₁ * (⟪x a, x e⟫_ℝ * ⟪x b, x e⟫_ℝ) + k₂ * (⟪x a, x f⟫_ℝ * ⟪x b, x f⟫_ℝ) + k₃ * (⟪x a, x g⟫_ℝ * ⟪x b, x g⟫_ℝ)) * (⟪x a, x e⟫_ℝ * ⟪x b, x e⟫_ℝ) =
      k₁ * (⟪x a, x e⟫_ℝ * ⟪x b, x e⟫_ℝ) ^ 2 + k₂ * (p * (⟪x a, x e⟫_ℝ * ⟪x a, x f⟫_ℝ) * (p * (⟪x b, x e⟫_ℝ * ⟪x b, x f⟫_ℝ))) +
        k₃ * (q * (⟪x a, x e⟫_ℝ * ⟪x a, x g⟫_ℝ) * (q * (⟪x b, x e⟫_ℝ * ⟪x b, x g⟫_ℝ))) := by
    linear_combination (-k₂ * (⟪x a, x e⟫_ℝ * ⟪x a, x f⟫_ℝ) * (⟪x b, x e⟫_ℝ * ⟪x b, x f⟫_ℝ)) * hp +
      (-k₃ * (⟪x a, x e⟫_ℝ * ⟪x a, x g⟫_ℝ) * (⟪x b, x e⟫_ℝ * ⟪x b, x g⟫_ℝ)) * hq
  rw [ab, zero_mul] at this
  linarith

/-- A base with a ray in the plane of `f` and `g` whose sign is opposite to that of the octant is hit. -/
theorem octant_opposite {e f g : V} (h : Axes x e f g) {p q : ℝ} (hp : p ^ 2 = 1) (hq : q ^ 2 = 1) {t : Finset V} (ht : IsBase x t)
    {v : V} (hv : v ∈ t) (h0 : ⟪x v, x e⟫_ℝ = 0) (neg : p * q * (⟪x v, x f⟫_ℝ * ⟪x v, x g⟫_ℝ) < 0) : Hits (Octant x e f g p q) t := by
  obtain ⟨a, ha, b, hb, va, vb, ab, -⟩ := base_split ht hv
  obtain ⟨k₁, k₂, k₃, h1, h2, h3, i⟩ := h.inner
  have aa := self_pos h.rays a; have bb := self_pos h.rays b
  rw [i] at va vb ab aa bb
  rw [h0] at va vb
  simp only [Octant, Hits, Set.mem_setOf_eq] at *
  generalize ⟪x v, x f⟫_ℝ = v₂ at *
  generalize ⟪x v, x g⟫_ℝ = v₃ at *
  have n2 : v₂ ≠ 0 := by rintro rfl; simp at neg
  have n3 : v₃ ≠ 0 := by rintro rfl; simp at neg
  have hpq : (p * q) ^ 2 = 1 := by rw [mul_pow, hp, hq]; norm_num
  have agree : ∀ a₁ a₂ a₃ : ℝ, k₁ * (0 * a₁) + k₂ * (v₂ * a₂) + k₃ * (v₃ * a₃) = 0 → 0 ≤ p * q * (a₂ * a₃) ∧ (a₂ = 0 ↔ a₃ = 0) := by
    intro a₁ a₂ a₃ ho
    refine ⟨?_, fun h0 => ?_, fun h0 => ?_⟩
    · by_contra hc; push Not at hc
      have := mul_pos_of_neg_of_neg neg hc
      have e1 : p * q * (v₂ * v₃) * (p * q * (a₂ * a₃)) = (v₂ * a₂) * (v₃ * a₃) := by linear_combination (v₂ * v₃ * (a₂ * a₃)) * hpq
      rw [e1] at this
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos this with h'' | h''
      · have := mul_pos h2 h''.1; have := mul_pos h3 h''.2; linarith
      · have := mul_neg_of_pos_of_neg h2 h''.1; have := mul_neg_of_pos_of_neg h3 h''.2; linarith
    · rw [h0] at ho
      have : k₃ * (v₃ * a₃) = 0 := by linarith
      simpa [h3.ne', n3] using this
    · rw [h0] at ho
      have : k₂ * (v₂ * a₂) = 0 := by linarith
      simpa [h2.ne', n2] using this
  obtain ⟨a23, a0⟩ := agree _ _ _ va
  obtain ⟨b23, b0⟩ := agree _ _ _ vb
  by_cases a2 : ⟪x a, x f⟫_ℝ = 0
  · have a3 := a0.1 a2
    exact ⟨a, ha, by intro h'; rw [h', a2, a3] at aa; simp at aa, by rw [a2]; simp, by rw [a3]; simp⟩
  by_cases b2 : ⟪x b, x f⟫_ℝ = 0
  · have b3 := b0.1 b2
    exact ⟨b, hb, by intro h'; rw [h', b2, b3] at bb; simp at bb, by rw [b2]; simp, by rw [b3]; simp⟩
  have a3 : ⟪x a, x g⟫_ℝ ≠ 0 := fun h' => a2 (a0.2 h')
  have b3 : ⟪x b, x g⟫_ℝ ≠ 0 := fun h' => b2 (b0.2 h')
  -- products at `f` and `g` have the same strict sign
  have same : 0 < (⟪x a, x f⟫_ℝ * ⟪x b, x f⟫_ℝ) * (⟪x a, x g⟫_ℝ * ⟪x b, x g⟫_ℝ) := by
    have h' := mul_nonneg a23 b23
    have e1 : p * q * (⟪x a, x f⟫_ℝ * ⟪x a, x g⟫_ℝ) * (p * q * (⟪x b, x f⟫_ℝ * ⟪x b, x g⟫_ℝ)) =
      (⟪x a, x f⟫_ℝ * ⟪x b, x f⟫_ℝ) * (⟪x a, x g⟫_ℝ * ⟪x b, x g⟫_ℝ) := by
        linear_combination (⟪x a, x f⟫_ℝ * ⟪x a, x g⟫_ℝ * (⟪x b, x f⟫_ℝ * ⟪x b, x g⟫_ℝ)) * hpq
    rw [e1] at h'
    exact lt_of_le_of_ne h' (mul_ne_zero (mul_ne_zero a2 b2) (mul_ne_zero a3 b3)).symm
  have third : ∀ a₁ a₂ a₃ : ℝ, a₂ ≠ 0 → 0 ≤ p * q * (a₂ * a₃) → 0 ≤ p * (a₁ * a₂) → 0 ≤ q * (a₁ * a₃) := by
    intro a₁ a₂ a₃ n h1 h2
    have h3 := mul_nonneg h1 h2
    have e1 : p * q * (a₂ * a₃) * (p * (a₁ * a₂)) = q * (a₁ * a₃) * a₂ ^ 2 := by linear_combination (q * (a₁ * a₃) * a₂ ^ 2) * hp
    rw [e1] at h3
    exact nonneg_of_mul_nonneg_left h3 (by positivity)
  have opp : 0 < p * (⟪x a, x e⟫_ℝ * ⟪x a, x f⟫_ℝ) ∨ 0 < p * (⟪x b, x e⟫_ℝ * ⟪x b, x f⟫_ℝ) := by
    by_contra hc; push Not at hc
    have h' := mul_nonneg_of_nonpos_of_nonpos hc.1 hc.2
    have e1 : p * (⟪x a, x e⟫_ℝ * ⟪x a, x f⟫_ℝ) * (p * (⟪x b, x e⟫_ℝ * ⟪x b, x f⟫_ℝ)) =
      (⟪x a, x e⟫_ℝ * ⟪x b, x e⟫_ℝ) * (⟪x a, x f⟫_ℝ * ⟪x b, x f⟫_ℝ) := by
        linear_combination (⟪x a, x e⟫_ℝ * ⟪x a, x f⟫_ℝ * (⟪x b, x e⟫_ℝ * ⟪x b, x f⟫_ℝ)) * hp
    rw [e1] at h'
    generalize ⟪x a, x e⟫_ℝ * ⟪x b, x e⟫_ℝ = s₁ at *
    generalize ⟪x a, x f⟫_ℝ * ⟪x b, x f⟫_ℝ = s₂ at *
    generalize ⟪x a, x g⟫_ℝ * ⟪x b, x g⟫_ℝ = s₃ at *
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos same with h'' | h''
    · have : 0 ≤ s₁ := nonneg_of_mul_nonneg_left h' h''.1
      have := mul_nonneg h1.le this; have := mul_pos h2 h''.1; have := mul_pos h3 h''.2; linarith
    · have : s₁ ≤ 0 := by by_contra hh; push Not at hh; have := mul_neg_of_pos_of_neg hh h''.1; linarith
      have := mul_nonpos_of_nonneg_of_nonpos h1.le this; have := mul_neg_of_pos_of_neg h2 h''.1; have := mul_neg_of_pos_of_neg h3 h''.2; linarith
  rcases opp with h' | h'
  · exact ⟨a, ha, by intro h0; rw [h0] at h'; simp at h', h'.le, third _ _ _ a2 a23 h'.le⟩
  · exact ⟨b, hb, by intro h0; rw [h0] at h'; simp at h', h'.le, third _ _ _ b2 b23 h'.le⟩

/-- A base without a zero coordinate has its rays in three different octants: of the two octants at `e` with the same
sign `r` on `f`, `g` it meets at least one. -/
theorem octant_interior {e f g : V} (h : Axes x e f g) {r : ℝ} (hr : r ^ 2 = 1) {t : Finset V} (ht : IsBase x t)
    (nz : ∀ v ∈ t, ⟪x v, x e⟫_ℝ ≠ 0 ∧ ⟪x v, x f⟫_ℝ ≠ 0 ∧ ⟪x v, x g⟫_ℝ ≠ 0) :
    Hits (Octant x e f g 1 r) t ∨ Hits (Octant x e f g (-1) (-r)) t := by
  classical
  by_contra hc
  push Not at hc
  have no : ∀ v ∈ t, v ∉ Octant x e f g 1 r ∧ v ∉ Octant x e f g (-1) (-r) := fun v hv =>
    ⟨fun h' => hc.1 ⟨v, hv, h'⟩, fun h' => hc.2 ⟨v, hv, h'⟩⟩
  -- the sign at `e·f` determines the octant of a member
  have opp : ∀ v ∈ t, r * (⟪x v, x f⟫_ℝ * ⟪x v, x g⟫_ℝ) < 0 := by
    intro v hv
    obtain ⟨n1, n2, n3⟩ := nz v hv
    obtain ⟨h1, h2⟩ := no v hv
    simp only [Octant, Set.mem_setOf_eq, not_and, not_le] at h1 h2
    have h1 := h1 n1; have h2 := h2 n1
    by_contra hcc; push Not at hcc
    rcases lt_or_gt_of_ne (mul_ne_zero n1 n2) with h' | h'
    · have := h2 (by linarith)
      have h3 := mul_nonneg hcc (by nlinarith : 0 ≤ (⟪x v, x e⟫_ℝ * ⟪x v, x f⟫_ℝ) * (-1) )
      have : 0 < r * (⟪x v, x e⟫_ℝ * ⟪x v, x g⟫_ℝ) := by linarith
      have h4 := mul_neg_of_pos_of_neg this h'
      have : r * (⟪x v, x e⟫_ℝ * ⟪x v, x g⟫_ℝ) * (⟪x v, x e⟫_ℝ * ⟪x v, x f⟫_ℝ) = r * (⟪x v, x f⟫_ℝ * ⟪x v, x g⟫_ℝ) * ⟪x v, x e⟫_ℝ ^ 2 := by ring
      rw [this] at h4
      have := mul_nonneg hcc (sq_nonneg ⟪x v, x e⟫_ℝ); linarith
    · have := h1 (by linarith)
      have h4 := mul_neg_of_neg_of_pos this h'
      have : r * (⟪x v, x e⟫_ℝ * ⟪x v, x g⟫_ℝ) * (⟪x v, x e⟫_ℝ * ⟪x v, x f⟫_ℝ) = r * (⟪x v, x f⟫_ℝ * ⟪x v, x g⟫_ℝ) * ⟪x v, x e⟫_ℝ ^ 2 := by ring
      rw [this] at h4
      have := mul_nonneg hcc (sq_nonneg ⟪x v, x e⟫_ℝ); linarith
  obtain ⟨k₁, k₂, k₃, h1, h2, h3, i⟩ := h.inner
  -- two members with the same sign at `e·f` are not perpendicular
  have sep : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → (⟪x a, x e⟫_ℝ * ⟪x a, x f⟫_ℝ) * (⟪x b, x e⟫_ℝ * ⟪x b, x f⟫_ℝ) < 0 := by
    intro a ha b hb n
    have o := base_orth ht ha hb n
    rw [i] at o
    obtain ⟨a1, a2, a3⟩ := nz a ha
    obtain ⟨b1, b2, b3⟩ := nz b hb
    have h4 := mul_pos_of_neg_of_neg (opp a ha) (opp b hb)
    have e1 : r * (⟪x a, x f⟫_ℝ * ⟪x a, x g⟫_ℝ) * (r * (⟪x b, x f⟫_ℝ * ⟪x b, x g⟫_ℝ)) = (⟪x a, x f⟫_ℝ * ⟪x b, x f⟫_ℝ) * (⟪x a, x g⟫_ℝ * ⟪x b, x g⟫_ℝ) := by
      linear_combination (⟪x a, x f⟫_ℝ * ⟪x a, x g⟫_ℝ * (⟪x b, x f⟫_ℝ * ⟪x b, x g⟫_ℝ)) * hr
    rw [e1] at h4
    have e2 : (⟪x a, x e⟫_ℝ * ⟪x a, x f⟫_ℝ) * (⟪x b, x e⟫_ℝ * ⟪x b, x f⟫_ℝ) = (⟪x a, x e⟫_ℝ * ⟪x b, x e⟫_ℝ) * (⟪x a, x f⟫_ℝ * ⟪x b, x f⟫_ℝ) := by ring
    rw [e2]
    have n1 := mul_ne_zero a1 b1
    generalize ⟪x a, x e⟫_ℝ * ⟪x b, x e⟫_ℝ = s₁ at *
    generalize ⟪x a, x f⟫_ℝ * ⟪x b, x f⟫_ℝ = s₂ at *
    generalize ⟪x a, x g⟫_ℝ * ⟪x b, x g⟫_ℝ = s₃ at *
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h4 with h'' | h''
    · have := mul_pos h2 h''.1; have := mul_pos h3 h''.2
      have : s₁ < 0 := by by_contra hh; push Not at hh; have := mul_nonneg h1.le hh; linarith
      exact mul_neg_of_neg_of_pos this h''.1
    · have := mul_neg_of_pos_of_neg h2 h''.1; have := mul_neg_of_pos_of_neg h3 h''.2
      have : 0 < s₁ := by by_contra hh; push Not at hh; have := mul_nonpos_of_nonneg_of_nonpos h1.le hh; linarith
      exact mul_neg_of_pos_of_neg this h''.1
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 ht.card_eq
  have s1 := sep a (by simp) b (by simp) ab
  have s2 := sep a (by simp) c (by simp) ac
  have s3 := sep b (by simp) c (by simp) bc
  generalize ⟪x a, x e⟫_ℝ * ⟪x a, x f⟫_ℝ = s₁ at *
  generalize ⟪x b, x e⟫_ℝ * ⟪x b, x f⟫_ℝ = s₂ at *
  generalize ⟪x c, x e⟫_ℝ * ⟪x c, x f⟫_ℝ = s₃ at *
  have := mul_pos_of_neg_of_neg s1 s2
  have h5 : s₁ * s₂ * (s₁ * s₃) = s₁ ^ 2 * (s₂ * s₃) := by ring
  rw [h5] at this
  have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s₁) s3.le
  linarith

/-- **Signs of the blockers** (064p).  `S` has no right angle and hits every base except the frame `{e, f, g}`.  If every member that
blocks no axis lies in the (closed) octant with the signs `p`, `q`, then some blocker of `e` has the sign `pq` of this octant. -/
theorem blocker_sign (hs : System x F) {t₀ : Finset V} (h0 : IsBase x t₀) {e f g : V} (ax : Axes x e f g) (he : e ∈ t₀) {S : Set V}
    (hit : ∀ t ∈ F, t ≠ t₀ → Hits S t) {p q : ℝ} (hp : p ^ 2 = 1) (hq : q ^ 2 = 1)
    (int : ∀ s ∈ S, ⟪x s, x e⟫_ℝ ≠ 0 → ⟪x s, x f⟫_ℝ ≠ 0 → ⟪x s, x g⟫_ℝ ≠ 0 → s ∈ Octant x e f g p q) (m : ∀ s ∈ S, s ∉ t₀)
    (two : ∀ s ∈ S, ⟪x s, x e⟫_ℝ = 0 → ⟪x s, x f⟫_ℝ ≠ 0 ∧ ⟪x s, x g⟫_ℝ ≠ 0) :
    ∃ s ∈ S, ⟪x s, x e⟫_ℝ = 0 ∧ 0 < p * q * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ) := by
  by_contra hc
  push Not at hc
  obtain ⟨t, ht, hm⟩ := hs.uncol (Octant x e f g p q) (octant_free ax hp hq)
  have tb := hs.base t ht
  have no : ¬Hits (Octant x e f g p q) t := fun ⟨a, ha, ha'⟩ => hm a ha ha'
  by_cases tt : t = t₀
  · subst tt
    exact no ⟨e, he, (self_pos ax.rays e).ne', by rw [ax.ef]; simp, by rw [ax.eg]; simp⟩
  obtain ⟨s, st, sS⟩ := hit t ht tt
  by_cases s2 : ⟪x s, x f⟫_ℝ = 0
  · exact no (octant_side ax hp hq tb st s2)
  by_cases s3 : ⟪x s, x g⟫_ℝ = 0
  · rw [Octant.swap] at no; exact no (octant_side ax.swap hq hp tb st s3)
  by_cases s1 : ⟪x s, x e⟫_ℝ = 0
  · refine no (octant_opposite ax hp hq tb st s1 (lt_of_le_of_ne (hc s sS s1) ?_))
    have : p ≠ 0 := by rintro rfl; norm_num at hp
    have : q ≠ 0 := by rintro rfl; norm_num at hq
    positivity
  · exact no ⟨s, st, int s sS s1 s2 s3⟩

end StarFilling
