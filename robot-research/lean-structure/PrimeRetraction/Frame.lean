import PrimeRetraction.Mink

/-!
# The neighbouring lattice has an orthonormal basis

`dot`: the scalar product of integer triples.  `Cell p u` is `p` times the neighbouring lattice at the isotropic line of `u`: the integer `v ≡ λ u mod p` with `p² ∣ v · u`.
-/

open Matrix

namespace PrimeRetraction

abbrev Z3 := Fin 3 → ℤ

def dot (x y : Z3) : ℤ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- `p` times the neighbouring lattice. -/
def Cell (p : ℤ) (u : Z3) : Set Z3 := {v | (∃ l : ℤ, ∀ i, p ∣ v i - l * u i) ∧ p ^ 2 ∣ dot v u}

theorem dot_comm (x y : Z3) : dot x y = dot y x := by unfold dot; ring

theorem ext3 {x y : Z3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i; fin_cases i; exacts [h0, h1, h2]

/-- **The neighbouring lattice is integral.** -/
theorem integral {p : ℤ} {u v v' : Z3} (uu : p ^ 2 ∣ dot u u) (hv : v ∈ Cell p u) (hv' : v' ∈ Cell p u) : p ^ 2 ∣ dot v v' := by
  obtain ⟨⟨l, hl⟩, h⟩ := hv
  obtain ⟨⟨l', hl'⟩, h'⟩ := hv'
  choose a ha using hl
  choose b hb using hl'
  obtain ⟨k, hk⟩ := uu
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  have e : ∀ i, v i = l * u i + p * a i := fun i => by linear_combination ha i
  have e' : ∀ i, v' i = l' * u i + p * b i := fun i => by linear_combination hb i
  refine ⟨l' * m + l * m' - l * l' * k + dot a b, ?_⟩
  unfold dot at *
  simp only [e, e'] at *
  linear_combination l' * hm + l * hm' - l * l' * hk

theorem exists_mul {p : ℤ} (hp : Prime p) {a : ℤ} (h : ¬p ∣ a) (b : ℤ) : ∃ m, p ∣ m * a + b := by
  obtain ⟨r, s, e⟩ := (hp.coprime_iff_not_dvd.2 h)
  exact ⟨-b * s, ⟨b * r, by linear_combination (-b) * e⟩⟩

/-- A base of the cell, when the first two entries are prime to `p`: three members with determinant `p³`. -/
theorem base {p : ℤ} (hp : Prime p) {x : Z3} (xx : p ^ 2 ∣ dot x x) (h0 : ¬p ∣ x 0) (h1 : ¬p ∣ x 1) :
    ∃ a b c : Z3, a ∈ Cell p x ∧ b ∈ Cell p x ∧ c ∈ Cell p x ∧
      a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0) = p ^ 2 * p := by
  -- a multiple of `x` with first entry one
  obtain ⟨r, s, e⟩ : IsCoprime (p ^ 2) (x 0) := (hp.coprime_iff_not_dvd.2 h0).pow_left
  obtain ⟨k, hk⟩ := xx
  obtain ⟨m, n, hm⟩ := exists_mul hp h1 (x 2)
  have e' : s * x 0 = 1 - p ^ 2 * r := by linear_combination e
  refine ⟨![1, s * x 1, s * x 2], ![0, p ^ 2, 0], ![0, p * m, p], ⟨⟨s, fun i => ?_⟩, ?_⟩, ⟨⟨0, fun i => ?_⟩, ?_⟩, ⟨⟨0, fun i => ?_⟩, ?_⟩, ?_⟩
  · fin_cases i
    · exact ⟨p * r, by simp; linear_combination -e'⟩
    · simp
    · simp
  · refine ⟨s * k + r * x 0, ?_⟩
    unfold dot at hk ⊢; simp
    linear_combination s * hk - x 0 * e'
  · fin_cases i
    · simp
    · exact ⟨p, by simp [sq]⟩
    · simp
  · exact ⟨x 1, by unfold dot; simp⟩
  · fin_cases i
    · simp
    · exact ⟨m, by simp⟩
    · simp
  · exact ⟨n, by unfold dot; simp; linear_combination p * hm⟩
  · simp

/-- The members of the cell are closed under integer combinations. -/
theorem comb {p : ℤ} {u a b c : Z3} (ha : a ∈ Cell p u) (hb : b ∈ Cell p u) (hc : c ∈ Cell p u) (r s t : ℤ) : (fun i => r * a i + s * b i + t * c i) ∈ Cell p u := by
  obtain ⟨⟨l, hl⟩, k, h⟩ := ha
  obtain ⟨⟨l', hl'⟩, k', h'⟩ := hb
  obtain ⟨⟨l'', hl''⟩, k'', h''⟩ := hc
  refine ⟨⟨r * l + s * l' + t * l'', fun i => ?_⟩, r * k + s * k' + t * k'', ?_⟩
  · have := dvd_add (dvd_add ((hl i).mul_left r) ((hl' i).mul_left s)) ((hl'' i).mul_left t)
    convert this using 1; ring
  · unfold dot at *; linear_combination r * h + s * h' + t * h''

/-- **Two orthogonal members of length one** in the neighbouring lattice. -/
theorem two_units {p : ℤ} (p0 : 0 < p) {x a b c : Z3} (xx : p ^ 2 ∣ dot x x) (ha : a ∈ Cell p x) (hb : b ∈ Cell p x) (hc : c ∈ Cell p x)
    (D : a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0) = p ^ 2 * p) :
    ∃ g h : Z3, g ∈ Cell p x ∧ h ∈ Cell p x ∧ dot g g = p ^ 2 ∧ dot h h = p ^ 2 ∧ dot g h = 0 := by
  have pr : (0:ℝ) < p := by exact_mod_cast p0
  have DR : (a 0 : ℝ) * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0) = p ^ 2 * p := by exact_mod_cast D
  have inj : ∀ n : Z3, (fun i => n 0 * a i + n 1 * b i + n 2 * c i) = 0 → n = 0 := fun n h => by
    have e0 := congrFun h 0; have e1 := congrFun h 1; have e2 := congrFun h 2
    simp only [Pi.zero_apply] at e0 e1 e2
    have d0 : p ^ 2 * p ≠ 0 := by positivity
    have k0 : n 0 * (p ^ 2 * p) = 0 := by rw [← D]; linear_combination (b 1 * c 2 - b 2 * c 1) * e0 - (b 0 * c 2 - b 2 * c 0) * e1 + (b 0 * c 1 - b 1 * c 0) * e2
    have k1 : n 1 * (p ^ 2 * p) = 0 := by rw [← D]; linear_combination (a 2 * c 1 - a 1 * c 2) * e0 + (a 0 * c 2 - a 2 * c 0) * e1 - (a 0 * c 1 - a 1 * c 0) * e2
    have k2 : n 2 * (p ^ 2 * p) = 0 := by rw [← D]; linear_combination (a 1 * b 2 - a 2 * b 1) * e0 - (a 0 * b 2 - a 2 * b 0) * e1 + (a 0 * b 1 - a 1 * b 0) * e2
    exact ext3 ((mul_eq_zero.1 k0).resolve_right d0) ((mul_eq_zero.1 k1).resolve_right d0) ((mul_eq_zero.1 k2).resolve_right d0)
  have pos : ∀ v : Z3, v ≠ 0 → 0 < dot v v := fun v h => by
    by_contra k
    unfold dot at k
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact h (ext3 h0 h1 h2)
  have one : ∀ v ∈ Cell p x, v ≠ 0 → dot v v < 2 * p ^ 2 → dot v v = p ^ 2 := fun v hv h l => by
    obtain ⟨k, hk⟩ := integral xx hv hv
    have := pos v h
    have p2 : 0 < p ^ 2 := by positivity
    have k0 : 0 < k := by by_contra q; nlinarith
    have k2 : k < 2 := by by_contra q; nlinarith
    rw [hk, show k = 1 by omega]; ring
  -- the first
  obtain ⟨n, n0, hn⟩ := short !![a 0 / p, b 0 / p, c 0 / p; a 1 / p, b 1 / p, c 1 / p; a 2 / p, b 2 / p, c 2 / p]
    (by
      have : Matrix.det !![(a 0 / p : ℝ), b 0 / p, c 0 / p; a 1 / p, b 1 / p, c 1 / p; a 2 / p, b 2 / p, c 2 / p] = 1 := by
        rw [Matrix.det_fin_three]; simp; field_simp; linear_combination DR
      rw [this]; norm_num)
    (by
      have : Matrix.det !![(a 0 / p : ℝ), b 0 / p, c 0 / p; a 1 / p, b 1 / p, c 1 / p; a 2 / p, b 2 / p, c 2 / p] = 1 := by
        rw [Matrix.det_fin_three]; simp; field_simp; linear_combination DR
      rw [this, abs_one]; exact Real.one_le_sqrt.2 (by norm_num))
  let g : Z3 := fun i => n 0 * a i + n 1 * b i + n 2 * c i
  have gC : g ∈ Cell p x := comb ha hb hc _ _ _
  have gl : dot g g < 2 * p ^ 2 := by
    have : ((n 0 * a 0 + n 1 * b 0 + n 2 * c 0) ^ 2 + (n 0 * a 1 + n 1 * b 1 + n 2 * c 1) ^ 2 + (n 0 * a 2 + n 1 * b 2 + n 2 * c 2) ^ 2 : ℝ) < 2 * p ^ 2 := by
      rw [← div_lt_iff₀ (by positivity)]
      refine lt_of_eq_of_lt ?_ hn
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp
    have e : ((dot g g : ℤ) : ℝ) = (n 0 * a 0 + n 1 * b 0 + n 2 * c 0) ^ 2 + (n 0 * a 1 + n 1 * b 1 + n 2 * c 1) ^ 2 + (n 0 * a 2 + n 1 * b 2 + n 2 * c 2) ^ 2 := by
      simp only [dot, g]; push_cast; ring
    have : ((dot g g : ℤ) : ℝ) < ((2 * p ^ 2 : ℤ) : ℝ) := by rw [e]; push_cast; exact this
    exact_mod_cast this
  have gg := one g gC (fun h => n0 (inj n h)) gl
  -- the second: double the length along the first
  have ggR : ((g 0 : ℝ) / p) ^ 2 + (g 1 / p) ^ 2 + (g 2 / p) ^ 2 = 1 := by
    have : (g 0 : ℝ) * g 0 + g 1 * g 1 + g 2 * g 2 = p ^ 2 := by unfold dot at gg; exact_mod_cast gg
    field_simp; linear_combination this
  obtain ⟨f0, hf0⟩ : ∃ f : ℝ, f = g 0 / p := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f : ℝ, f = g 1 / p := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f : ℝ, f = g 2 / p := ⟨_, rfl⟩
  rw [← hf0, ← hf1, ← hf2] at ggR
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = √2 - 1 := ⟨_, rfl⟩
  have t2 : (t + 1) ^ 2 = 2 := by rw [ht, sub_add_cancel]; exact Real.sq_sqrt (by norm_num)
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![1 + t * f0 * f0, t * f0 * f1, t * f0 * f2; t * f1 * f0, 1 + t * f1 * f1, t * f1 * f2; t * f2 * f0, t * f2 * f1, 1 + t * f2 * f2]
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![a 0 / p, b 0 / p, c 0 / p; a 1 / p, b 1 / p, c 1 / p; a 2 / p, b 2 / p, c 2 / p]
  have dB : B.det = 1 := by simp only [B]; rw [Matrix.det_fin_three]; simp; field_simp; linear_combination DR
  have dS : S.det = √2 := by
    have : √2 = 1 + t := by rw [ht]; ring
    rw [this]; simp only [S]; rw [Matrix.det_fin_three]; simp; linear_combination t * ggR
  obtain ⟨m, m0, hm⟩ := short (S * B) (by rw [Matrix.det_mul, dB, dS]; positivity) (by rw [Matrix.det_mul, dB, dS, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)])
  let h : Z3 := fun i => m 0 * a i + m 1 * b i + m 2 * c i
  have hC : h ∈ Cell p x := comb ha hb hc _ _ _
  have l : dot h h * p ^ 2 + dot g h ^ 2 < 2 * (p ^ 2 * p ^ 2) := by
    have eB : B *ᵥ (fun j => (m j : ℝ)) = ![(h 0 : ℝ) / p, (h 1 : ℝ) / p, (h 2 : ℝ) / p] := by
      funext i; fin_cases i <;> (simp [B, h, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
    rw [← Matrix.mulVec_mulVec, eB] at hm
    have q : ((h 0 : ℝ) / p) ^ 2 + (h 1 / p) ^ 2 + (h 2 / p) ^ 2 + (f0 * (h 0 / p) + f1 * (h 1 / p) + f2 * (h 2 / p)) ^ 2 < 2 := by
      refine lt_of_eq_of_lt ?_ hm
      simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      obtain ⟨y0, -⟩ : ∃ y : ℝ, y = h 0 / p := ⟨_, rfl⟩
      linear_combination (-(f0 * (h 0 / p) + f1 * (h 1 / p) + f2 * (h 2 / p)) ^ 2) * t2 - (t ^ 2 * (f0 * (h 0 / p) + f1 * (h 1 / p) + f2 * (h 2 / p)) ^ 2) * ggR
    have e : (((dot h h * p ^ 2 + dot g h ^ 2 : ℤ)) : ℝ) = (p ^ 2 * p ^ 2) * (((h 0 : ℝ) / p) ^ 2 + (h 1 / p) ^ 2 + (h 2 / p) ^ 2 + (f0 * (h 0 / p) + f1 * (h 1 / p) + f2 * (h 2 / p)) ^ 2) := by
      rw [hf0, hf1, hf2]; unfold dot; push_cast; field_simp
    have : (((dot h h * p ^ 2 + dot g h ^ 2 : ℤ)) : ℝ) < ((2 * (p ^ 2 * p ^ 2) : ℤ) : ℝ) := by
      rw [e]; push_cast
      nlinarith [mul_pos (pow_pos pr 2) (pow_pos pr 2)]
    exact_mod_cast this
  have p2 : 0 < p ^ 2 := by positivity
  have hh := one h hC (fun k => m0 (inj m k)) (by nlinarith [sq_nonneg (dot g h)])
  refine ⟨g, h, gC, hC, gg, hh, ?_⟩
  obtain ⟨k, hk⟩ := integral xx gC hC
  rw [hh, hk] at l
  have : k ^ 2 < 1 := by
    by_contra q
    nlinarith [mul_pos p2 p2]
  have k0 : k = 0 := by nlinarith [sq_nonneg k, sq_abs k, abs_nonneg k, Int.one_le_abs (z := k)]
  rw [hk, k0, mul_zero]

theorem dot_sum (x y : Z3) : dot x y = ∑ i, x i * y i := by rw [Fin.sum_univ_three]; rfl

theorem dot_perm (s : Equiv.Perm (Fin 3)) (x y : Z3) : dot (x ∘ s) (y ∘ s) = dot x y := by
  rw [dot_sum, dot_sum]; exact Equiv.sum_comp s fun i => x i * y i

theorem cell_perm {p : ℤ} (s : Equiv.Perm (Fin 3)) {x v : Z3} (h : v ∈ Cell p (x ∘ s)) : v ∘ s.symm ∈ Cell p x := by
  obtain ⟨⟨l, hl⟩, h⟩ := h
  refine ⟨⟨l, fun i => by simpa using hl (s.symm i)⟩, ?_⟩
  have := dot_perm s (v ∘ s.symm) x
  rw [show (v ∘ s.symm) ∘ s = v by funext i; simp] at this
  rwa [← this]

/-- **Two orthogonal members of length one** in the neighbouring lattice of an isotropic line. -/
theorem frame {p : ℤ} (hp : Prime p) (p0 : 0 < p) {x : Z3} (xx : p ^ 2 ∣ dot x x) (hx : ¬∀ i, p ∣ x i) :
    ∃ g h : Z3, g ∈ Cell p x ∧ h ∈ Cell p x ∧ dot g g = p ^ 2 ∧ dot h h = p ^ 2 ∧ dot g h = 0 := by
  have two : ∃ i j, i ≠ j ∧ ¬p ∣ x i ∧ ¬p ∣ x j := by
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    by_contra k
    push Not at k
    have d : p ∣ x i * x i := by
      have a : p ∣ dot x x := (dvd_pow_self p two_ne_zero).trans xx
      rw [dot_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at a
      refine (dvd_add_left (Finset.dvd_sum fun j hj => ?_)).1 a
      exact (k i j (Finset.mem_erase.1 hj).1.symm hi).mul_right _
    exact hi ((hp.dvd_or_dvd d).elim id id)
  obtain ⟨i, j, ij, hi, hj⟩ := two
  obtain ⟨s, s0, s1⟩ : ∃ s : Equiv.Perm (Fin 3), s 0 = i ∧ s 1 = j := by clear hi hj; revert i j; decide
  have xx' : p ^ 2 ∣ dot (x ∘ s) (x ∘ s) := by rw [dot_perm]; exact xx
  obtain ⟨a, b, c, ha, hb, hc, D⟩ := base hp xx' (by simpa [s0] using hi) (by simpa [s1] using hj)
  obtain ⟨g, h, hg, hh, e1, e2, e3⟩ := two_units p0 xx' ha hb hc D
  have back : ∀ v : Z3, (v ∘ s.symm) ∘ s = v := fun v => by funext i; simp
  exact ⟨g ∘ s.symm, h ∘ s.symm, cell_perm s hg, cell_perm s hh, by rw [dot_perm, e1], by rw [dot_perm, e2], by rw [dot_perm, e3]⟩

end PrimeRetraction
