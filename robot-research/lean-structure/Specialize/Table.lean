import Specialize.Finite
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Symmetric tables of rank three without a colouring are real

`H` is a symmetric table of complex numbers with diagonal 1 in which every orthonormal triple of labels is a frame (`rep`).
-/

namespace Specialize

variable {V : Type}

/-- A symmetric complex table with diagonal 1; `rep`: every orthonormal triple of labels serves as a frame.  (This is what rank three
gives.) -/
structure Table (H : V → V → ℂ) : Prop where
  symm : ∀ v w, H v w = H w v
  diag : ∀ v, H v v = 1
  rep : ∀ b : Fin 3 → V, (∀ i j, i ≠ j → H (b i) (b j) = 0) → ∀ v w, H v w = ∑ i, H v (b i) * H w (b i)

theorem three (i j : Fin 3) (h : i ≠ j) : ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ f : Fin 3 → ℂ, ∑ l, f l = f i + f j + f k := by
  obtain ⟨k, h1, h2, h3⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    revert i j; decide
  refine ⟨k, h1, h2, fun f => ?_⟩
  rw [h3, Finset.sum_insert (by simp [h, Ne.symm h1]), Finset.sum_insert (by simp [Ne.symm h2]), Finset.sum_singleton]; ring

theorem uniq3 : ∀ i j k k' : Fin 3, i ≠ j → k ≠ i → k ≠ j → k' ≠ i → k' ≠ j → k' = k := by decide

theorem all3 : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → ∀ l, l = i ∨ l = j ∨ l = k := by decide

theorem succ3 : ∀ i : Fin 3, i ≠ i + 1 := by decide

/-- The two labels give proportional rows (the same ray). -/
def Twin (H : V → V → ℂ) (v w : V) : Prop := ∃ r : ℂ, r ≠ 0 ∧ ∀ z, H w z = r * H v z

namespace Table
variable {H : V → V → ℂ} (hH : Table H)
include hH

/-- A label orthogonal to two of three axes is a twin of the third one. -/
theorem twin {b : Fin 3 → V} (hb : ∀ i j, i ≠ j → H (b i) (b j) = 0) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {v : V} (h1 : H v (b i) = 0) (h2 : H v (b j) = 0) : Twin H (b k) v := by
  obtain ⟨k', a1, a2, hs⟩ := three i j hij
  obtain rfl : k' = k := uniq3 i j k k' hij hki hkj a1 a2
  have e : ∀ z, H v z = H v (b k') * H (b k') z := fun z => by
    rw [hH.rep b hb v z, hs, h1, h2, hH.symm (b k') z]; ring
  refine ⟨_, fun h0 => ?_, e⟩
  have := e v
  rw [h0, hH.diag] at this; simp at this

omit hH in
theorem _root_.Specialize.Twin.symm {v w : V} (h : Twin H v w) : Twin H w v := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r⁻¹, inv_ne_zero hr, fun z => by rw [h, inv_mul_cancel_left₀ hr]⟩

omit hH in
theorem _root_.Specialize.Twin.trans {v w u : V} (h : Twin H v w) (k : Twin H w u) : Twin H v u := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨s * r, mul_ne_zero hs hr, fun z => by rw [k, h]; ring⟩

/-- Twins of labels with a nonzero product have a nonzero product. -/
theorem twin_ne {v w v' w' : V} (h : Twin H v v') (k : Twin H w w') (hn : H v w ≠ 0) : H v' w' ≠ 0 := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  rw [h, hH.symm, k, hH.symm]
  exact mul_ne_zero hr (mul_ne_zero hs hn)

/-- **The frame of section 2**: a base with a non-axis ray in each coordinate plane and an interior ray. -/
theorem skeleton (hU : NoColouring fun v w => H v w = 0) : ∃ (a h : Fin 3 → V) (u : V), (∀ i j, i ≠ j → H (a i) (a j) = 0) ∧
    (∀ i j, i ≠ j → H (h i) (a j) ≠ 0) ∧ (∀ i, H (h i) (a i) = 0) ∧ ∀ i, H u (a i) ≠ 0 := by
  obtain ⟨T, hT, hun, hmin⟩ := exists_minimal (fun v w h => by rw [hH.symm]; exact h) hU
  obtain ⟨a, ha, -⟩ := hun ∅ (by simp)
  have fr : ∀ b ∈ T, ∀ i j, i ≠ j → H (b i) (b j) = 0 := fun b hb i j hij => (hT b hb i j hij).2
  obtain ⟨c₀, hc₀, hit₀⟩ := hmin a ha
  -- close the selection under twins
  let c : Set V := {w | ∃ v ∈ c₀, Twin H v w}
  have hc : ∀ v ∈ c, ∀ w ∈ c, H v w ≠ 0 := by
    rintro v ⟨v', hv', k⟩ w ⟨w', hw', l⟩
    refine hH.twin_ne k l ?_
    by_cases e : v' = w'
    · rw [e, hH.diag]; exact one_ne_zero
    · exact hc₀ v' hv' w' hw' e
  have hit : ∀ b ∈ T, b ≠ a → ∃ i, b i ∈ c := fun b hb hne => by
    obtain ⟨i, hi⟩ := hit₀ b hb hne
    exact ⟨i, _, hi, 1, one_ne_zero, fun z => by rw [one_mul]⟩
  have ct : ∀ v w, v ∈ c → Twin H v w → w ∈ c := by
    rintro v w ⟨v', hv', k⟩ l; exact ⟨v', hv', k.trans l⟩
  have a0 : ∀ k, a k ∉ c := by
    obtain ⟨b, hb, hb0⟩ := hun c (fun v hv w hw _ => hc v hv w hw)
    by_cases h : b = a
    · rwa [h] at hb0
    · obtain ⟨k, hk⟩ := hit b hb h
      exact absurd hk (hb0 k)
  -- select `a i`, erase its selected neighbours
  have key : ∀ i, ∃ h u, (∀ j, i ≠ j → H h (a j) ≠ 0) ∧ H h (a i) = 0 ∧ ∀ j, H u (a j) ≠ 0 := by
    intro i
    obtain ⟨b, hb, hb0⟩ := hun ({v ∈ c | H v (a i) ≠ 0} ∪ {v | Twin H (a i) v}) (by
      rintro v (hv | hv) w (hw | hw) -
      · exact hc v hv.1 w hw.1
      · exact hH.twin_ne ⟨1, one_ne_zero, fun z => by rw [one_mul]⟩ hw hv.2
      · refine hH.twin_ne hv ⟨1, one_ne_zero, fun z => by rw [one_mul]⟩ ?_
        rw [hH.symm]; exact hw.2
      · refine hH.twin_ne hv hw ?_
        rw [hH.diag]; exact one_ne_zero)
    have nt : ∀ l, ¬Twin H (a i) (b l) := fun l h => hb0 l (Or.inr h)
    have hba : b ≠ a := fun h => nt i (by rw [h]; exact ⟨1, one_ne_zero, fun z => by rw [one_mul]⟩)
    obtain ⟨m, hm⟩ := hit b hb hba
    have hmo : H (b m) (a i) = 0 := by
      by_contra h; exact hb0 m (Or.inl ⟨hm, h⟩)
    have hpl : ∀ j, i ≠ j → H (b m) (a j) ≠ 0 := by
      intro j hij h0
      obtain ⟨k, k1, k2, -⟩ := three i j hij
      exact a0 k (ct _ _ hm (hH.twin (fr a ha) hij k1 k2 hmo h0).symm)
    obtain ⟨l, hlm⟩ : ∃ l, m ≠ l := ⟨m + 1, succ3 m⟩
    refine ⟨b m, b l, hpl, hmo, fun j h0 => ?_⟩
    by_cases hij : i = j
    · subst hij
      obtain ⟨n, n1, n2, -⟩ := three m l hlm
      exact nt n (hH.twin (fr b hb) hlm n1 n2 ((hH.symm _ _).trans hmo) ((hH.symm _ _).trans h0)).symm
    · obtain ⟨k, k1, k2, hs⟩ := three i j hij
      have e := hH.rep a (fr a ha) (b m) (b l)
      rw [fr b hb m l hlm, hs, hmo, h0, zero_mul, mul_zero, zero_add, zero_add] at e
      have e' := (mul_eq_zero.1 e.symm).resolve_left (hpl k (Ne.symm k1))
      exact nt l (hH.twin (fr a ha) (Ne.symm k2) (Ne.symm hij |>.symm) (Ne.symm k1) h0 e')
  choose h u h1 h2 h3 using key
  exact ⟨a, h, u 0, fr a ha, h1, h2, h3 0⟩

end Table

/-! ### Squares that are real -/

theorem real_mul {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z * w).im = 0 := by simp [hz, hw]

theorem of_real {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])

theorem real_div {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) : (z / w).im = 0 := by
  rw [of_real hz, of_real hw, ← Complex.ofReal_div]; exact Complex.ofReal_im _

/-- A number whose square is real and not negative is real. -/
theorem real_of_sq {z : ℂ} (h : (z ^ 2).im = 0) (h' : 0 ≤ (z ^ 2).re) : z.im = 0 := by
  rw [pow_two, Complex.mul_im] at h
  rw [pow_two, Complex.mul_re] at h'
  by_contra hn
  have : z.re = 0 := by
    have : z.re * z.im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hn
  rw [this] at h'
  have := mul_self_pos.2 hn
  nlinarith

/-- A number whose square is real and not positive is imaginary. -/
theorem imag_of_sq {z : ℂ} (h : (z ^ 2).im = 0) (h' : (z ^ 2).re ≤ 0) : z.re = 0 := by
  rw [pow_two, Complex.mul_im] at h
  rw [pow_two, Complex.mul_re] at h'
  by_contra hn
  have : z.im = 0 := by
    have : z.re * z.im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hn
  rw [this] at h'
  have := mul_self_pos.2 hn
  nlinarith

/-- Two orthogonal unit vectors cannot both have the signs `+ - -` in the squares of the coordinates. -/
theorem minority {p0 p1 p2 q0 q1 q2 : ℂ} (hp : p0 * p0 + p1 * p1 + p2 * p2 = 1) (hq : q0 * q0 + q1 * q1 + q2 * q2 = 1)
    (p0' : p0.im = 0) (p1' : p1.re = 0) (p2' : p2.re = 0) (q0' : q0.im = 0) (q1' : q1.re = 0) (q2' : q2.re = 0) :
    p0 * q0 + p1 * q1 + p2 * q2 ≠ 0 := by
  intro h
  have a := congrArg Complex.re hp
  have b := congrArg Complex.re hq
  have d := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, p0', p1', p2', q0', q1', q2', Complex.one_re, Complex.zero_re] at a b d
  have e : (p0.re * q0.re) ^ 2 = (p1.im * q1.im + p2.im * q2.im) ^ 2 := by
    rw [show p0.re * q0.re = p1.im * q1.im + p2.im * q2.im by linarith]
  have e1 : p0.re ^ 2 = 1 + p1.im ^ 2 + p2.im ^ 2 := by linarith
  have e2 : q0.re ^ 2 = 1 + q1.im ^ 2 + q2.im ^ 2 := by linarith
  rw [mul_pow, e1, e2] at e
  nlinarith [sq_nonneg (p1.im * q2.im - p2.im * q1.im), sq_nonneg p1.im, sq_nonneg p2.im, sq_nonneg q1.im, sq_nonneg q2.im]

/-- **Section 2.**  A table of rank three without a colouring whose entries have real squares is the table of inner products of real
vectors. -/
theorem Table.real {H : V → V → ℂ} (hH : Table H) (hU : NoColouring fun v w => H v w = 0)
    (hr : ∀ v w, (H v w ^ 2).im = 0) : ∃ y : V → Fin 3 → ℝ, ∀ v w, H v w = ((∑ i, y v i * y w i : ℝ) : ℂ) := by
  obtain ⟨a, h, u, ha, h1, h0, hu⟩ := hH.skeleton hU
  have two : (2 : ℂ).im = 0 := by simp
  have sq : ∀ v i, (H v (a i) ^ 2).im = 0 := fun v i => hr v (a i)
  -- `x_j x_k h_j h_k` is real
  have mixed : ∀ v i j k, i ≠ j → k ≠ i → k ≠ j →
      (H v (a j) * H v (a k) * (H (h i) (a j) * H (h i) (a k))).im = 0 := by
    intro v i j k hij hki hkj
    obtain ⟨k', a1, a2, hs⟩ := three i j hij
    obtain rfl : k' = k := uniq3 i j k k' hij hki hkj a1 a2
    have e := hH.rep a ha v (h i)
    rw [hs, h0, mul_zero, zero_add] at e
    have e' : H v (a j) * H v (a k') * (H (h i) (a j) * H (h i) (a k')) =
        (H v (h i) ^ 2 - H v (a j) ^ 2 * H (h i) (a j) ^ 2 - H v (a k') ^ 2 * H (h i) (a k') ^ 2) / 2 := by rw [e]; ring
    rw [e']
    refine real_div ?_ two
    rw [Complex.sub_im, Complex.sub_im, hr, real_mul (sq _ _) (sq _ _), real_mul (sq _ _) (sq _ _)]; ring
  have cross : ∀ v j k, j ≠ k → (H v (a j) * H v (a k) * (H u (a j) * H u (a k))).im = 0 := by
    intro v j k hjk
    obtain ⟨i, i1, i2, -⟩ := three j k hjk
    have n1 := h1 i j i1
    have n2 := h1 i k i2
    have e : H v (a j) * H v (a k) * (H u (a j) * H u (a k)) =
        (H v (a j) * H v (a k) * (H (h i) (a j) * H (h i) (a k))) * (H u (a j) * H u (a k) * (H (h i) (a j) * H (h i) (a k))) /
          (H (h i) (a j) ^ 2 * H (h i) (a k) ^ 2) := by field_simp
    rw [e]
    exact real_div (real_mul (mixed v i j k i1 (Ne.symm i2) (Ne.symm hjk)) (mixed u i j k i1 (Ne.symm i2) (Ne.symm hjk)))
      (real_mul (sq _ _) (sq _ _))
  -- real squares of the coordinates
  let X : V → Fin 3 → ℝ := fun v i => (H v (a i) ^ 2).re
  have X_eq : ∀ v i, H v (a i) ^ 2 = (X v i : ℂ) := fun v i => of_real (sq v i)
  have sum : ∀ v, X v 0 + X v 1 + X v 2 = 1 := fun v => by
    have := hH.rep a ha v v
    rw [hH.diag, Fin.sum_univ_three, ← pow_two, ← pow_two, ← pow_two, X_eq, X_eq, X_eq] at this
    exact_mod_cast this.symm
  have prod : ∀ v j k, j ≠ k → 0 ≤ X v j * X v k * (X u j * X u k) := fun v j k hjk => by
    have e : ((X v j * X v k * (X u j * X u k) : ℝ) : ℂ) = (H v (a j) * H v (a k) * (H u (a j) * H u (a k))) ^ 2 := by
      push_cast; rw [← X_eq, ← X_eq, ← X_eq, ← X_eq]; ring
    rw [of_real (cross v j k hjk)] at e
    have e' : X v j * X v k * (X u j * X u k) = (H v (a j) * H v (a k) * (H u (a j) * H u (a k))).re ^ 2 := by exact_mod_cast e
    rw [e']; exact sq_nonneg _
  have un : ∀ i, X u i ≠ 0 := fun i h => by
    have := X_eq u i
    rw [h, Complex.ofReal_zero] at this
    exact hu i (pow_eq_zero_iff two_ne_zero |>.1 this)
  by_cases pos : ∀ i, 0 < X u i
  · -- the metric is positive: all coordinates are real
    have nn : ∀ v j k, j ≠ k → 0 ≤ X v j * X v k := fun v j k hjk =>
      nonneg_of_mul_nonneg_left (prod v j k hjk) (mul_pos (pos j) (pos k))
    have re : ∀ v i, 0 ≤ X v i := by
      intro v i
      by_contra hn
      push Not at hn
      have s := sum v
      have t : ∀ j, i ≠ j → X v j ≤ 0 := fun j hij => by
        by_contra h; push Not at h; exact absurd (nn v i j hij) (not_le.2 (mul_neg_of_neg_of_pos hn h))
      have : ∀ j, X v j ≤ 0 := fun j => by
        by_cases e : i = j
        · rw [← e]; exact hn.le
        · exact t j e
      linarith [this 0, this 1, this 2]
    refine ⟨fun v i => (H v (a i)).re, fun v w => ?_⟩
    rw [hH.rep a ha v w]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [← of_real (real_of_sq (sq v i) (re v i)), ← of_real (real_of_sq (sq w i) (re w i))]
  · -- mixed signs: the rays of the minority sign are a colouring
    exfalso
    push Not at pos
    obtain ⟨i₀, hi₀⟩ := pos
    have hi₀' : X u i₀ < 0 := lt_of_le_of_ne hi₀ (un i₀)
    obtain ⟨k, hk⟩ : ∃ k, ∀ j, k ≠ j → X u k * X u j < 0 := by
      have s := sum u
      have t : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → X u i < 0 → X u i + X u j + X u k = 1 →
          ∃ k, ∀ j, k ≠ j → X u k * X u j < 0 := by
        intro i j k hij hki hkj hi s
        have all : ∀ l, l = i ∨ l = j ∨ l = k := all3 i j k hij hki hkj
        rcases lt_or_gt_of_ne (un j) with hj | hj
        · refine ⟨k, fun l hl => ?_⟩
          have : 0 < X u k := by linarith
          rcases all l with rfl | rfl | rfl
          · exact mul_neg_of_pos_of_neg this hi
          · exact mul_neg_of_pos_of_neg this hj
          · exact absurd rfl hl
        rcases lt_or_gt_of_ne (un k) with hk | hk
        · refine ⟨j, fun l hl => ?_⟩
          rcases all l with rfl | rfl | rfl
          · exact mul_neg_of_pos_of_neg hj hi
          · exact absurd rfl hl
          · exact mul_neg_of_pos_of_neg hj hk
        · refine ⟨i, fun l hl => ?_⟩
          rcases all l with rfl | rfl | rfl
          · exact absurd rfl hl
          · exact mul_neg_of_neg_of_pos hi hj
          · exact mul_neg_of_neg_of_pos hi hk
      fin_cases i₀
      · exact t 0 1 2 (by decide) (by decide) (by decide) hi₀' s
      · exact t 1 0 2 (by decide) (by decide) (by decide) hi₀' (by linarith)
      · exact t 2 0 1 (by decide) (by decide) (by decide) hi₀' (by linarith)
    have opp : ∀ v, 0 < X v k → ∀ j, k ≠ j → X v j ≤ 0 := by
      intro v hv j hkj
      by_contra h
      push Not at h
      exact absurd (prod v k j hkj) (not_le.2 (mul_neg_of_pos_of_neg (mul_pos hv h) (hk j hkj)))
    obtain ⟨i, hki⟩ : ∃ i, k ≠ i := ⟨k + 1, succ3 k⟩
    obtain ⟨j, j1, j2, hs⟩ := three k i hki
    obtain ⟨p, q, r, -, -, -, pq, pr, qr, hp, hq, hr'⟩ := hU {v | 0 < X v k} (by
      intro v hv w hw _
      have fv := hH.rep a ha v v
      have fw := hH.rep a ha w w
      rw [hH.diag, hs] at fv fw
      change H v w ≠ 0
      rw [hH.rep a ha v w, hs]
      exact minority fv.symm fw.symm (real_of_sq (sq _ _) (le_of_lt hv)) (imag_of_sq (sq _ _) (opp v hv i hki))
        (imag_of_sq (sq _ _) (opp v hv j (Ne.symm j1))) (real_of_sq (sq _ _) (le_of_lt hw))
        (imag_of_sq (sq _ _) (opp w hw i hki)) (imag_of_sq (sq _ _) (opp w hw j (Ne.symm j1))))
    have e := hH.rep ![p, q, r] (by
      have := (hH.symm q p).trans pq; have := (hH.symm r p).trans pr; have := (hH.symm r q).trans qr
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption) (a k) (a k)
    rw [hH.diag, Fin.sum_univ_three] at e
    simp only [Matrix.cons_val] at e
    rw [hH.symm (a k) p, hH.symm (a k) q, hH.symm (a k) r, ← pow_two, ← pow_two, ← pow_two, X_eq, X_eq, X_eq] at e
    have e' : 1 = X p k + X q k + X r k := by exact_mod_cast e
    simp only [Set.mem_ofPred_eq, not_lt] at hp hq hr'
    linarith

end Specialize
