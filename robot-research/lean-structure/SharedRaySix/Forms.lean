import SharedRaySix.Statement

/-! Section 1: coordinates, the form of a base that avoids `X`, and the signed labels. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree

namespace SharedRaySix

variable {V : Type} {x : V → E} {U : E ≃ₗᵢ[ℝ] E}

/-- `U` puts the ray `v` on the line of `(p, q, r)`. -/
def Line (x : V → E) (U : E ≃ₗᵢ[ℝ] E) (v : V) (p q r : ℝ) : Prop :=
  ∃ s : ℝ, s ≠ 0 ∧ U (x v) 0 = s * p ∧ U (x v) 1 = s * q ∧ U (x v) 2 = s * r

theorem inner_eq3 (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

theorem inner_U (v w : V) : ⟪x v, x w⟫_ℝ =
    U (x v) 0 * U (x w) 0 + U (x v) 1 * U (x w) 1 + U (x v) 2 * U (x w) 2 := by
  rw [← U.inner_map_map, inner_eq3]

theorem Line.orth {v w : V} {p q r p' q' r' : ℝ} (h : Line x U v p q r) (h' : Line x U w p' q' r') :
    ⟪x v, x w⟫_ℝ = 0 ↔ p * p' + q * q' + r * r' = 0 := by
  obtain ⟨s, hs, h0, h1, h2⟩ := h
  obtain ⟨s', hs', h0', h1', h2'⟩ := h'
  rw [inner_U (U := U), h0, h1, h2, h0', h1', h2']
  rw [show s * p * (s' * p') + s * q * (s' * q') + s * r * (s' * r') =
    (s * s') * (p * p' + q * q' + r * r') by ring]
  simp [hs, hs']

theorem ext3 {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

theorem Line.eq (hx : RealRays x) {v w : V} {p q r : ℝ} (h : Line x U v p q r)
    (h' : Line x U w p q r) : v = w := by
  obtain ⟨s, hs, h0, h1, h2⟩ := h
  obtain ⟨s', hs', h0', h1', h2'⟩ := h'
  by_contra hvw
  refine hx.2 v w hvw (s' / s) (U.injective ?_)
  rw [map_smul]
  apply ext3 <;> simp only [PiLp.smul_apply, smul_eq_mul, h0, h1, h2, h0', h1', h2'] <;> field_simp

theorem Line.scale {v : V} {p q r p' q' r' : ℝ} (h : Line x U v p q r) (m : ℝ) (hm : m ≠ 0)
    (hp : p = m * p') (hq : q = m * q') (hr : r = m * r') : Line x U v p' q' r' := by
  obtain ⟨s, hs, h0, h1, h2⟩ := h
  exact ⟨s * m, mul_ne_zero hs hm, by rw [h0, hp]; ring, by rw [h1, hq]; ring, by rw [h2, hr]; ring⟩

theorem ne_zero3 (hx : RealRays x) (v : V) : ¬(U (x v) 0 = 0 ∧ U (x v) 1 = 0 ∧ U (x v) 2 = 0) := by
  rintro ⟨h0, h1, h2⟩
  exact hx.1 v (U.injective (by rw [map_zero]; exact ext3 h0 h1 h2))

/-- The base `D` in the form of the text for the targets `(a₁, a₂, 0)` and `(b₁, b₂, 0)`. -/
structure Form (x : V → E) (U : E ≃ₗᵢ[ℝ] E) (D : Fin 3 → V) (a₁ a₂ b₁ b₂ t s : ℝ) : Prop where
  t0 : t ≠ 0
  s0 : s ≠ 0
  prod : t * s = -(a₁ * b₁ + a₂ * b₂)
  lines : ∃ τ : Equiv.Perm (Fin 3), Line x U (D (τ 0)) (-a₂) a₁ t ∧ Line x U (D (τ 1)) (-b₂) b₁ s ∧
    Line x U (D (τ 2)) (a₁ * s - t * b₁) (a₂ * s - t * b₂) (a₁ * b₂ - a₂ * b₁)

theorem perm_of {i j : Fin 3} (h : i ≠ j) : ∃ τ : Equiv.Perm (Fin 3), τ 0 = i ∧ τ 1 = j := by
  revert i j; decide

/-- A ray at a right angle to `(a₁, a₂, 0)`, not at a right angle to `X`, not `X`. -/
theorem horizontal (hx : RealRays x) {v m X : V} {a₁ a₂ : ℝ} (hm : Line x U m a₁ a₂ 0)
    (hX : Line x U X 0 0 1) (hA : 0 < a₁ ^ 2 + a₂ ^ 2) (h : ⟪x m, x v⟫_ℝ = 0) (hvX : v ≠ X)
    (hav : ⟪x v, x X⟫_ℝ ≠ 0) : ∃ t : ℝ, t ≠ 0 ∧ Line x U v (-a₂) a₁ t := by
  have hv : Line x U v (U (x v) 0) (U (x v) 1) (U (x v) 2) := ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  have h1 := (hm.orth hv).1 h
  have h2 : U (x v) 2 ≠ 0 := fun h0 => hav ((hv.orth hX).2 (by rw [h0]; ring))
  set p := U (x v) 0
  set q := U (x v) 1
  set r := U (x v) 2
  have e1 : (a₁ ^ 2 + a₂ ^ 2) * p = (a₁ * q - a₂ * p) * (-a₂) := by linear_combination a₁ * h1
  have e2 : (a₁ ^ 2 + a₂ ^ 2) * q = (a₁ * q - a₂ * p) * a₁ := by linear_combination a₂ * h1
  have hc : a₁ * q - a₂ * p ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e1 e2
    have p0 := (mul_eq_zero.1 e1).resolve_left hA.ne'
    have q0 := (mul_eq_zero.1 e2).resolve_left hA.ne'
    exact hvX (Line.eq hx (hv.scale (p' := 0) (q' := 0) (r' := 1) r h2 (by rw [p0]; ring) (by rw [q0]; ring)
      (by ring)) hX)
  refine ⟨r * (a₁ ^ 2 + a₂ ^ 2) / (a₁ * q - a₂ * p), div_ne_zero (mul_ne_zero h2 hA.ne') hc,
    (a₁ * q - a₂ * p) / (a₁ ^ 2 + a₂ ^ 2), div_ne_zero hc hA.ne', ?_, ?_, ?_⟩
  · field_simp; linear_combination e1
  · field_simp; linear_combination e2
  · field_simp; rfl

/-- **The form of a base that avoids `X`.** -/
theorem exists_form (hx : RealRays x) {D : Fin 3 → V} (hD : IsBase x D) {m m' X : V} {a₁ a₂ b₁ b₂ : ℝ}
    (hm : Line x U m a₁ a₂ 0) (hm' : Line x U m' b₁ b₂ 0) (hX : Line x U X 0 0 1)
    (he : a₁ * b₂ - a₂ * b₁ ≠ 0) (hDX : ∀ i, D i ≠ X) (hav : ∀ i, ⟪x (D i), x X⟫_ℝ ≠ 0) {i j : Fin 3}
    (hi : ⟪x m, x (D i)⟫_ℝ = 0) (hj : ⟪x m', x (D j)⟫_ℝ = 0) :
    ∃ t s, Form x U D a₁ a₂ b₁ b₂ t s := by
  have hA : 0 < a₁ ^ 2 + a₂ ^ 2 := by
    rcases eq_or_ne a₁ 0 with h | h
    · have : a₂ ≠ 0 := by rintro rfl; simp [h] at he
      positivity
    · positivity
  have hB : 0 < b₁ ^ 2 + b₂ ^ 2 := by
    rcases eq_or_ne b₁ 0 with h | h
    · have : b₂ ≠ 0 := by rintro rfl; simp [h] at he
      positivity
    · positivity
  obtain ⟨t, ht, lt⟩ := horizontal hx hm hX hA hi (hDX i) (hav i)
  obtain ⟨s, hs, ls⟩ := horizontal hx hm' hX hB hj (hDX j) (hav j)
  have hij : i ≠ j := by
    rintro rfl
    have := (hm'.orth lt).1 hj
    exact he (by linear_combination this)
  obtain ⟨τ, rfl, rfl⟩ := perm_of hij
  have h1 := (lt.orth ls).1 (hD _ _ (τ.injective.ne (by decide)))
  refine ⟨t, s, ht, hs, by linear_combination h1, τ, lt, ls, ?_⟩
  have hv : Line x U (D (τ 2)) (U (x (D (τ 2))) 0) (U (x (D (τ 2))) 1) (U (x (D (τ 2))) 2) :=
    ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  have h2 := (lt.orth hv).1 (hD _ _ (τ.injective.ne (by decide)))
  have h3 := (ls.orth hv).1 (hD _ _ (τ.injective.ne (by decide)))
  have h4 := ne_zero3 (U := U) hx (D (τ 2))
  unfold Line
  set p := U (x (D (τ 2))) 0
  set q := U (x (D (τ 2))) 1
  set r := U (x (D (τ 2))) 2
  have e1 : p * (a₁ * b₂ - a₂ * b₁) = r * (a₁ * s - t * b₁) := by linear_combination b₁ * h2 - a₁ * h3
  have e2 : q * (a₁ * b₂ - a₂ * b₁) = r * (a₂ * s - t * b₂) := by linear_combination b₂ * h2 - a₂ * h3
  have hr : r ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e1 e2
    exact h4 ⟨(mul_eq_zero.1 e1).resolve_right he, (mul_eq_zero.1 e2).resolve_right he, h0⟩
  refine ⟨r / (a₁ * b₂ - a₂ * b₁), div_ne_zero hr he, ?_, ?_, ?_⟩
  · field_simp; linear_combination e1
  · field_simp; linear_combination e2
  · field_simp

theorem forall_perm (τ : Equiv.Perm (Fin 3)) (i : Fin 3) : i = τ 0 ∨ i = τ 1 ∨ i = τ 2 := by
  obtain ⟨j, rfl⟩ := τ.surjective i
  fin_cases j <;> simp

/-- A contact between two bases in the form of the text: one of nine equations. -/
theorem Form.nine {D D' : Fin 3 → V} {a₁ a₂ b₁ b₂ t s a₁' a₂' b₁' b₂' t' s' : ℝ}
    (f : Form x U D a₁ a₂ b₁ b₂ t s) (f' : Form x U D' a₁' a₂' b₁' b₂' t' s') (h : Meet x D D') :
    (-a₂ * -a₂' + a₁ * a₁' + t * t' = 0 ∨ -a₂ * -b₂' + a₁ * b₁' + t * s' = 0 ∨
      -a₂ * (a₁' * s' - t' * b₁') + a₁ * (a₂' * s' - t' * b₂') + t * (a₁' * b₂' - a₂' * b₁') = 0) ∨
    (-b₂ * -a₂' + b₁ * a₁' + s * t' = 0 ∨ -b₂ * -b₂' + b₁ * b₁' + s * s' = 0 ∨
      -b₂ * (a₁' * s' - t' * b₁') + b₁ * (a₂' * s' - t' * b₂') + s * (a₁' * b₂' - a₂' * b₁') = 0) ∨
    ((a₁ * s - t * b₁) * -a₂' + (a₂ * s - t * b₂) * a₁' + (a₁ * b₂ - a₂ * b₁) * t' = 0 ∨
      (a₁ * s - t * b₁) * -b₂' + (a₂ * s - t * b₂) * b₁' + (a₁ * b₂ - a₂ * b₁) * s' = 0 ∨
      (a₁ * s - t * b₁) * (a₁' * s' - t' * b₁') + (a₂ * s - t * b₂) * (a₂' * s' - t' * b₂') +
        (a₁ * b₂ - a₂ * b₁) * (a₁' * b₂' - a₂' * b₁') = 0) := by
  obtain ⟨τ, l0, l1, l2⟩ := f.lines
  obtain ⟨τ', l0', l1', l2'⟩ := f'.lines
  obtain ⟨i, j, hij⟩ := h
  rcases forall_perm τ i with rfl | rfl | rfl <;> rcases forall_perm τ' j with rfl | rfl | rfl
  · exact Or.inl (Or.inl ((l0.orth l0').1 hij))
  · exact Or.inl (Or.inr (Or.inl ((l0.orth l1').1 hij)))
  · exact Or.inl (Or.inr (Or.inr ((l0.orth l2').1 hij)))
  · exact Or.inr (Or.inl (Or.inl ((l1.orth l0').1 hij)))
  · exact Or.inr (Or.inl (Or.inr (Or.inl ((l1.orth l1').1 hij))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr ((l1.orth l2').1 hij))))
  · exact Or.inr (Or.inr (Or.inl ((l2.orth l0').1 hij)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((l2.orth l1').1 hij))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((l2.orth l2').1 hij))))

/-- **The same signed label on the A side**: a contact makes the parameters equal. -/
theorem same_param {D D' : Fin 3 → V} {a₁ a₂ b₁ b₂ t s b₁' b₂' t' s' : ℝ}
    (f : Form x U D a₁ a₂ b₁ b₂ t s) (f' : Form x U D' a₁ a₂ b₁' b₂' t' s') (h : Meet x D D')
    (hd : a₁ * b₁ + a₂ * b₂ ≠ 0) (he : a₁ * b₂ - a₂ * b₁ ≠ 0) (htt : 0 < t * t')
    (hb : b₁' = b₁ ∧ b₂' = b₂ ∨ ∃ l : ℝ, l ^ 2 = 1 ∧ b₁' = -l * b₂ ∧ b₂' = l * b₁) : t = t' := by
  have t0 := f.t0
  have s0 := f.s0
  have t0' := f'.t0
  have s0' := f'.s0
  have h1 := f.prod
  have h2 := f'.prod
  have k := f.nine f' h
  have cancel : ∀ m : ℝ, m ≠ 0 → (t - t') * m = 0 → t = t' := fun m hm h =>
    sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hm)
  have hA : 0 ≤ a₁ ^ 2 + a₂ ^ 2 := by positivity
  have hB : 0 ≤ b₁ ^ 2 + b₂ ^ 2 := by positivity
  rcases hb with ⟨rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩
  · have hss : 0 < s * s' := by
      have h3 : (s * s') * (t * t') = (a₁ * b₁' + a₂ * b₂') ^ 2 := by
        linear_combination (t' * s') * h1 - (a₁ * b₁' + a₂ * b₂') * h2
      have h4 : 0 < (s * s') * (t * t') := by rw [h3]; positivity
      exact (pos_iff_pos_of_mul_pos h4).2 htt
    rcases k with (k | k | k) | (k | k | k) | (k | k | k)
    · nlinarith
    · exact cancel s' s0' (by linear_combination k - h2)
    · exact cancel _ he (by linear_combination k)
    · exact (cancel s s0 (by linear_combination -k + h1))
    · nlinarith
    · have : (s - s') * (a₁ * b₂' - a₂ * b₁') = 0 := by linear_combination k
      have h5 := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right he)
      subst h5
      exact cancel s s0 (by linear_combination h1 - h2)
    · exact cancel _ he (by linear_combination -k)
    · have : (s - s') * (a₁ * b₂' - a₂ * b₁') = 0 := by linear_combination -k
      have h5 := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right he)
      subst h5
      exact cancel s s0 (by linear_combination h1 - h2)
    · exfalso
      have h6 : s * s' * (a₁ ^ 2 + a₂ ^ 2) + s ^ 2 * (t * t') + s' ^ 2 * (t * t') +
          t * t' * (b₁' ^ 2 + b₂' ^ 2) + (a₁ * b₂' - a₂ * b₁') ^ 2 = 0 := by
        linear_combination k + s * t' * h1 + s' * t * h2
      have : 0 < (a₁ * b₂' - a₂ * b₁') ^ 2 := by positivity
      have := mul_nonneg hss.le hA
      have := mul_nonneg htt.le hB
      have := mul_nonneg (sq_nonneg s) htt.le
      have := mul_nonneg (sq_nonneg s') htt.le
      linarith
  · have hl0 : l ≠ 0 := by rintro rfl; norm_num at hl
    have h2' : t' * s' = l * (a₁ * b₂ - a₂ * b₁) := by linear_combination h2
    have hl1 : l = 1 ∨ l = -1 := by
      have : (l - 1) * (l + 1) = 0 := by linear_combination hl
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    have hpos : 0 < t * t' * (s ^ 2 + (b₁ ^ 2 + b₂ ^ 2) + s' ^ 2) := by
      have : 0 < s ^ 2 := by positivity
      exact mul_pos htt (by positivity)
    rcases k with (k | k | k) | (k | k | k) | (k | k | k)
    · nlinarith
    · exact cancel s' s0' (by linear_combination k - h2)
    · exact cancel (l * (a₁ * b₁ + a₂ * b₂)) (mul_ne_zero hl0 hd) (by linear_combination k)
    · exact (cancel s s0 (by linear_combination -k + h1))
    · exact absurd (by linear_combination k : s * s' = 0) (mul_ne_zero s0 s0')
    · exfalso
      have h6 : t' * s' ^ 2 + t' * (b₁ ^ 2 + b₂ ^ 2) + t * s ^ 2 = 0 := by
        rcases hl1 with rfl | rfl
        · linear_combination (-1) * k + s' * h2' + s * h1
        · linear_combination k + s' * h2' + s * h1
      have h7 : t * (t' * s' ^ 2 + t' * (b₁ ^ 2 + b₂ ^ 2) + t * s ^ 2) = 0 := by rw [h6, mul_zero]
      have : 0 < t ^ 2 * s ^ 2 := by positivity
      have := mul_nonneg htt.le hB
      have := mul_nonneg htt.le (sq_nonneg s')
      nlinarith
    · exact cancel _ he (by linear_combination -k)
    · exfalso
      have h6 : t * s ^ 2 + t * (b₁ ^ 2 + b₂ ^ 2) + t' * s' ^ 2 = 0 := by
        rcases hl1 with rfl | rfl
        · linear_combination k + s * h1 + s' * h2'
        · linear_combination (-1) * k + s * h1 + s' * h2'
      have h7 : t' * (t * s ^ 2 + t * (b₁ ^ 2 + b₂ ^ 2) + t' * s' ^ 2) = 0 := by rw [h6, mul_zero]
      have : 0 < t' ^ 2 * s' ^ 2 := by positivity
      have := mul_nonneg htt.le hB
      have := mul_nonneg htt.le (sq_nonneg s)
      nlinarith
    · exfalso
      have h6 : s * s' * (a₁ ^ 2 + a₂ ^ 2 + t ^ 2 + t' ^ 2 - t * t') = 0 := by
        linear_combination k + s * t' * h2' + s' * t * h1 - (t' * s') * h1 + (a₁ * b₁ + a₂ * b₂) * h2'
      have h7 : 0 < a₁ ^ 2 + a₂ ^ 2 + t ^ 2 + t' ^ 2 - t * t' := by nlinarith [sq_nonneg (t - t')]
      exact mul_ne_zero (mul_ne_zero s0 s0') h7.ne' h6

/-- Exchanging the roles of the two sides. -/
theorem Form.swap {D : Fin 3 → V} {a₁ a₂ b₁ b₂ t s : ℝ} (f : Form x U D a₁ a₂ b₁ b₂ t s) :
    Form x U D b₁ b₂ a₁ a₂ s t := by
  obtain ⟨τ, l0, l1, l2⟩ := f.lines
  refine ⟨f.s0, f.t0, by linear_combination f.prod, (Equiv.swap 0 1).trans τ, ?_, ?_, ?_⟩
  · simpa using l1
  · simpa using l0
  · have : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    rw [Equiv.trans_apply, this]
    exact l2.scale (-1) (by norm_num) (by ring) (by ring) (by ring)

/-- **Two disjoint bases in contact do not use the same signed label** (A side; the B side by `Form.swap`). -/
theorem no_same_label (hx : RealRays x) {D D' : Fin 3 → V} {a₁ a₂ b₁ b₂ t s b₁' b₂' t' s' : ℝ}
    (f : Form x U D a₁ a₂ b₁ b₂ t s) (f' : Form x U D' a₁ a₂ b₁' b₂' t' s') (h : Meet x D D')
    (hap : Apart D D') (hd : a₁ * b₁ + a₂ * b₂ ≠ 0) (he : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hb : b₁' = b₁ ∧ b₂' = b₂ ∨ ∃ l : ℝ, l ^ 2 = 1 ∧ b₁' = -l * b₂ ∧ b₂' = l * b₁) : t * t' < 0 := by
  rcases lt_trichotomy (t * t') 0 with h1 | h1 | h1
  · exact h1
  · exact absurd h1 (mul_ne_zero f.t0 f'.t0)
  · have := same_param f f' h hd he h1 hb
    subst this
    obtain ⟨τ, l0, -, -⟩ := f.lines
    obtain ⟨τ', l0', -, -⟩ := f'.lines
    exact absurd (Line.eq hx l0 l0') (hap _ _)

end SharedRaySix
