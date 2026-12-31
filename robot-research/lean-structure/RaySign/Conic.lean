import RaySign.Statement
import LinearRelations.KRay
import Mathlib.Analysis.Complex.Basic

/-! # Forms of a wing, and the null point of its conic (072f)

Vectors here are triples over any commutative ring `R`; the ring maps are the evaluations of polynomials over `K` at the real slope and at one complex
number. -/

namespace RaySign

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

/-- `p · q`. -/
def dt (p q : Fin 3 → R) : R := p 0 * q 0 + p 1 * q 1 + p 2 * q 2
/-- `p × q`. -/
def cr (p q : Fin 3 → R) : Fin 3 → R := ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]
/-- `A(x) = (a·x)(b·x) − (a·b)(x·x)`, the conic (1) of the text. -/
def con (a b x : Fin 3 → R) : R := dt a x * dt b x - dt a b * dt x x
/-- The polar form of `con`. -/
def pol (a b x y : Fin 3 → R) : R := dt a x * dt b y + dt a y * dt b x - 2 * dt a b * dt x y
/-- `X = b(u·u) − u(b·u)`. -/
def par (b u : Fin 3 → R) : Fin 3 → R := fun i => b i * dt u u - u i * dt b u
/-- The resultant of two binary quadratic forms. -/
def res (p q r p' q' r' : R) : R := (p * r' - p' * r) ^ 2 - (p * q' - p' * q) * (q * r' - q' * r)
/-- The condition on `x`: some `y ⊥ x` is on the conic of `c, d` and `x × y` is on the conic of `e, f`. -/
def cond (c d e f g h x : Fin 3 → R) : R :=
  res (con c d (cr x g)) (pol c d (cr x g) (cr x h)) (con c d (cr x h))
    (con e f (cr x (cr x g))) (pol e f (cr x (cr x g)) (cr x (cr x h))) (con e f (cr x (cr x h)))

variable (φ : R →+* S)

theorem dt_map (p q : Fin 3 → R) : φ (dt p q) = dt (φ ∘ p) (φ ∘ q) := by simp [dt]
theorem cr_map (p q : Fin 3 → R) : φ ∘ cr p q = cr (φ ∘ p) (φ ∘ q) := by funext i; fin_cases i <;> simp [cr]
theorem con_map (a b x : Fin 3 → R) : φ (con a b x) = con (φ ∘ a) (φ ∘ b) (φ ∘ x) := by simp [con, dt_map]
theorem pol_map (a b x y : Fin 3 → R) : φ (pol a b x y) = pol (φ ∘ a) (φ ∘ b) (φ ∘ x) (φ ∘ y) := by
  simp only [pol, map_sub, map_add, map_mul, dt_map, map_ofNat]
theorem par_map (b u : Fin 3 → R) : φ ∘ par b u = par (φ ∘ b) (φ ∘ u) := by funext i; simp [par, dt_map]
theorem cond_map (c d e f g h x : Fin 3 → R) :
    φ (cond c d e f g h x) = cond (φ ∘ c) (φ ∘ d) (φ ∘ e) (φ ∘ f) (φ ∘ g) (φ ∘ h) (φ ∘ x) := by
  simp only [cond, res, map_sub, map_pow, map_mul, con_map, pol_map, cr_map]

theorem dt_comm (p q : Fin 3 → R) : dt p q = dt q p := by simp only [dt]; ring

theorem con_comb (a b x y : Fin 3 → R) (s t : R) : con a b (fun i => s * x i + t * y i) = s ^ 2 * con a b x + s * t * pol a b x y + t ^ 2 * con a b y := by
  simp only [con, pol, dt]; ring

theorem con_smul (a b x : Fin 3 → R) (s : R) : con a b (fun i => s * x i) = s ^ 2 * con a b x := by
  simp only [con, dt]; ring

theorem cr_comb (x g h : Fin 3 → R) (s t : R) : cr x (fun i => s * g i + t * h i) = fun i => s * cr x g i + t * cr x h i := by
  funext i; fin_cases i <;> simp [cr] <;> ring

theorem cr_smul (x g : Fin 3 → R) (s t : R) : cr (fun i => s * x i) (fun i => t * g i) = fun i => s * t * cr x g i := by
  funext i; fin_cases i <;> simp [cr] <;> ring

theorem cr_cr (x g : Fin 3 → R) : cr x (cr x g) = fun i => x i * dt x g - g i * dt x x := by
  funext i; fin_cases i <;> simp [cr, dt] <;> ring

end Ring

/-! ### Resultants of two binary quadratic forms -/

theorem res_of_common {F : Type*} [Field F] {p q r p' q' r' s t : F} (h : s ≠ 0 ∨ t ≠ 0) (h1 : s ^ 2 * p + s * t * q + t ^ 2 * r = 0)
    (h2 : s ^ 2 * p' + s * t * q' + t ^ 2 * r' = 0) : res p q r p' q' r' = 0 := by
  unfold res
  have a1 : (p * q' - p' * q) * s = (p' * r - p * r') * t ∨ t = 0 := by
    by_cases ht : t = 0
    · exact Or.inr ht
    · left; apply mul_right_cancel₀ ht; linear_combination p * h2 - p' * h1
  have a2 : (q * r' - q' * r) * t = (p' * r - p * r') * s ∨ s = 0 := by
    by_cases hs : s = 0
    · exact Or.inr hs
    · left; apply mul_right_cancel₀ hs; linear_combination r' * h1 - r * h2
  rcases a1 with a1 | a1
  · rcases a2 with a2 | a2
    · by_cases hs : s = 0
      · have ht := h.resolve_left (not_not.2 hs)
        subst hs
        have : p' * r - p * r' = 0 := by
          have := a1.symm; rw [mul_zero] at this; exact (mul_eq_zero.1 this).resolve_right ht
        have h3 : q * r' - q' * r = 0 := by rw [mul_zero] at a2; exact (mul_eq_zero.1 a2).resolve_right ht
        linear_combination (p' * r - p * r') * this - (p * q' - p' * q) * h3
      · by_cases ht : t = 0
        · subst ht
          have h3 : p * q' - p' * q = 0 := by rw [mul_zero] at a1; exact (mul_eq_zero.1 a1).resolve_right hs
          have : p' * r - p * r' = 0 := by rw [mul_zero] at a2; exact (mul_eq_zero.1 a2.symm).resolve_right hs
          linear_combination (p' * r - p * r') * this - (q * r' - q' * r) * h3
        · apply mul_right_cancel₀ (mul_ne_zero hs ht)
          linear_combination -((q * r' - q' * r) * t) * a1 - ((p' * r - p * r') * t) * a2
    · subst a2
      have ht : t ≠ 0 := h.resolve_left (not_not.2 rfl)
      have r0 : r = 0 := by simpa [ht] using h1
      have r0' : r' = 0 := by simpa [ht] using h2
      rw [r0, r0']; ring
  · subst a1
    have hs : s ≠ 0 := h.resolve_right (not_not.2 rfl)
    have r0 : p = 0 := by simpa [hs] using h1
    have r0' : p' = 0 := by simpa [hs] using h2
    rw [r0, r0']; ring

theorem root_quadratic (p q r : ℂ) : ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ s ^ 2 * p + s * t * q + t ^ 2 * r = 0 := by
  by_cases hp : p = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hp]; ring⟩
  · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (q ^ 2 - 4 * p * r) (n := 2) (by norm_num)
    exact ⟨-q + d, 2 * p, Or.inr (mul_ne_zero two_ne_zero hp), by linear_combination p * hd⟩

/-- Over `ℂ` a vanishing resultant gives a common zero. -/
theorem common_of_res {p q r p' q' r' : ℂ} (h : res p q r p' q' r' = 0) : ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ s ^ 2 * p + s * t * q + t ^ 2 * r = 0 ∧
    s ^ 2 * p' + s * t * q' + t ^ 2 * r' = 0 := by
  unfold res at h
  by_cases h1 : p * q' - p' * q = 0
  · have h2 : p * r' - p' * r = 0 := by rw [h1, zero_mul, sub_zero] at h; exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    by_cases hp : p = 0
    · by_cases hp' : p' = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hp]; ring, by rw [hp']; ring⟩
      · obtain ⟨s, t, st, e⟩ := root_quadratic p' q' r'
        refine ⟨s, t, st, mul_left_cancel₀ hp' ?_, e⟩
        linear_combination p * e - s * t * h1 - t ^ 2 * h2
    · obtain ⟨s, t, st, e⟩ := root_quadratic p q r
      refine ⟨s, t, st, e, mul_left_cancel₀ hp ?_⟩
      linear_combination p' * e + s * t * h1 + t ^ 2 * h2
  · set m := p * q' - p' * q
    set n := p' * r - p * r'
    have k : n ^ 2 = m * (q * r' - q' * r) := by simp only [m, n]; linear_combination h
    refine ⟨n, m, Or.inr h1, ?_, ?_⟩
    · have : m * (n ^ 2 * p + n * m * q + m ^ 2 * r) = 0 := by rw [k]; simp only [m, n]; ring
      exact (mul_eq_zero.1 this).resolve_left h1
    · have : m * (n ^ 2 * p' + n * m * q' + m ^ 2 * r') = 0 := by rw [k]; simp only [m, n]; ring
      exact (mul_eq_zero.1 this).resolve_left h1

/-! ### Null vectors -/

/-- `n` is the null vector of the plane at right angles to the real vector `a`: the only real vectors at right angles to it are the multiples of `a`. -/
structure Null (a : Fin 3 → ℝ) (n : Fin 3 → ℂ) : Prop where
  ne : n ≠ 0
  null : dt n n = 0
  perp : ∀ c : Fin 3 → ℝ, dt (fun i => (c i : ℂ)) n = 0 → ∃ r : ℝ, c = fun i => r * a i

/-- The null vector `p + (i/|a|) (a × p)`. -/
theorem exists_null {a p : Fin 3 → ℝ} (a0 : a ≠ 0) (p0 : p ≠ 0) (ap : dt a p = 0) :
    ∃ ζ : ℂ, Null a fun i => (p i : ℂ) + ζ * (cr a p i : ℝ) := by
  have pos : ∀ {v : Fin 3 → ℝ}, v ≠ 0 → 0 < dt v v := fun {v} hv => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have := mul_self_pos.2 hi
    have h0 := mul_self_nonneg (v 0); have h1 := mul_self_nonneg (v 1); have h2 := mul_self_nonneg (v 2)
    simp only [dt]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this <;> linarith
  have A := pos a0; have P := pos p0
  set k := (Real.sqrt (dt a a))⁻¹ with hk
  have k0 : k ≠ 0 := by rw [hk]; exact inv_ne_zero (Real.sqrt_ne_zero'.2 A)
  have kk : k ^ 2 * dt a a = 1 := by rw [hk, inv_pow, Real.sq_sqrt A.le, inv_mul_cancel₀ A.ne']
  have re : ∀ c : Fin 3 → ℝ, dt (fun i => (c i : ℂ)) (fun i => (p i : ℂ) + (k * Complex.I) * (cr a p i : ℝ)) =
      (dt c p : ℝ) + (k * dt c (cr a p) : ℝ) * Complex.I := fun c => by
    simp only [dt]; push_cast; ring
  refine ⟨k * Complex.I, ⟨fun h => ?_, ?_, fun c hc => ?_⟩⟩
  · have := re p
    rw [h] at this
    have := congrArg Complex.re this
    simp [dt] at this
    simp only [dt] at P; linarith
  · have e1 : dt (cr a p) (cr a p) = dt a a * dt p p - dt a p ^ 2 := by simp [dt, cr]; ring
    have e2 : dt p (cr a p) = 0 := by simp [dt, cr]; ring
    have : dt (fun i => (p i : ℂ) + (k * Complex.I) * (cr a p i : ℝ)) (fun i => (p i : ℂ) + (k * Complex.I) * (cr a p i : ℝ)) =
        ((dt p p + (k ^ 2 * dt (cr a p) (cr a p)) * -1 : ℝ) : ℂ) + (2 * k * dt p (cr a p) : ℝ) * Complex.I := by
      simp only [dt]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, e1, e2, ap, show dt p p + k ^ 2 * (dt a a * dt p p - 0 ^ 2) * -1 = dt p p * (1 - k ^ 2 * dt a a) by ring, kk]; simp
  · rw [re] at hc
    have h1 := congrArg Complex.re hc
    have h2 := congrArg Complex.im hc
    simp at h1 h2
    have h2 := h2.resolve_left k0
    -- the orthogonal basis `a, p, a × p`
    refine ⟨dt c a / dt a a, ?_⟩
    have key : ∀ i, dt a a * dt p p * c i = dt p p * dt c a * a i + dt a a * dt c p * p i + dt c (cr a p) * cr a p i := fun i => by
      have : ∀ i, (dt a a * dt p p - dt a p ^ 2) * c i = (dt p p * dt c a - dt a p * dt c p) * a i + (dt a a * dt c p - dt a p * dt c a) * p i +
          dt c (cr a p) * cr a p i := fun i => by
        fin_cases i <;> simp [dt, cr] <;> ring
      have := this i; rw [ap] at this; linear_combination this
    funext i
    have := key i
    rw [h1, h2] at this
    field_simp
    apply mul_left_cancel₀ P.ne'
    linear_combination this

variable {a b c d e f g h : Fin 3 → ℝ} {n : Fin 3 → ℂ}

/-- The complex vector of a real one. -/
def cx (a : Fin 3 → ℝ) : Fin 3 → ℂ := fun i => (a i : ℂ)

/-- Different rays. -/
def Dif (a c : Fin 3 → ℝ) : Prop := ∀ r : ℝ, c ≠ fun i => r * a i

theorem Null.dt_ne (hn : Null a n) (h : Dif a c) : dt (cx c) n ≠ 0 := fun h0 => by
  obtain ⟨r, hr⟩ := hn.perp c h0; exact h r hr

/-- At the null vector the parametrization gives the null vector itself. -/
theorem Null.par (hn : Null a n) (b : Fin 3 → ℝ) : par (cx b) n = fun i => -dt (cx b) n * n i := by
  funext i; rw [RaySign.par, hn.null]; ring

/-- **The null point is on no conic of two other rays.** -/
theorem Null.con_ne (hn : Null a n) (h1 : Dif a c) (h2 : Dif a d) : con (cx c) (cx d) n ≠ 0 := by
  rw [con, hn.null, mul_zero, sub_zero]; exact mul_ne_zero (hn.dt_ne h1) (hn.dt_ne h2)

theorem prop_of_cr {n v : Fin 3 → ℂ} (h : cr n v = 0) (j i : Fin 3) : v i * n j = v j * n i := by
  have k0 := congrFun h 0; have k1 := congrFun h 1; have k2 := congrFun h 2
  simp only [cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at k0 k1 k2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> first
    | ring1
    | linear_combination k0
    | linear_combination k1
    | linear_combination k2
    | linear_combination -k0
    | linear_combination -k1
    | linear_combination -k2

/-- **The three conics have no common base at the null point.** -/
theorem Null.cond_ne (hn : Null a n) (hb : Dif a b) (hc : Dif a c) (hd : Dif a d) (he : Dif a e) (hf : Dif a f) (bg : dt b g = 0) (bh : dt b h = 0)
    (gh : ∀ s t : ℂ, (∀ i, s * g i + t * h i = 0) → s = 0 ∧ t = 0) {m : ℂ} (m0 : m ≠ 0) :
    cond (cx c) (cx d) (cx e) (cx f) (cx g) (cx h) (fun i => m * n i) ≠ 0 := by
  intro h0
  obtain ⟨s, t, st, h1, h2⟩ := common_of_res h0
  rw [← con_comb, ← cr_comb] at h1
  rw [← con_comb, ← cr_comb, ← cr_comb] at h2
  set w : Fin 3 → ℂ := fun i => s * cx g i + t * cx h i with hw
  have bw : dt (cx b) w = 0 := by
    have e1 : dt (cx b) (cx g) = 0 := by have := congrArg (fun r : ℝ => (r : ℂ)) bg; simpa [dt, cx] using this
    have e2 : dt (cx b) (cx h) = 0 := by have := congrArg (fun r : ℝ => (r : ℂ)) bh; simpa [dt, cx] using this
    rw [show dt (cx b) w = s * dt (cx b) (cx g) + t * dt (cx b) (cx h) by simp only [dt, hw]; ring, e1, e2]; ring
  have w0 : ∃ i, w i ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨a1, a2⟩ := gh s t hc
    exact st.elim (fun k => k a1) fun k => k a2
  have r1 : cr (fun i => m * n i) w = fun i => m * cr n w i := by simpa using cr_smul n w m 1
  rw [r1, cr_smul] at h2
  rw [r1, con_smul] at h1
  rw [con_smul, cr_cr, hn.null] at h2
  -- `n · w = 0`
  have nw : dt n w = 0 := by
    have : con (cx e) (cx f) (fun i => n i * dt n w - w i * 0) = dt n w ^ 2 * con (cx e) (cx f) n := by
      rw [← con_smul]; congr 1; funext i; ring
    rw [this] at h2
    have := (mul_eq_zero.1 h2).resolve_left (by positivity)
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (hn.con_ne he hf))
  -- so `n × w` is a multiple of `n`
  have h1 := (mul_eq_zero.1 h1).resolve_left (by positivity)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hn.ne
  have hj : n j ≠ 0 := hj
  have pr := prop_of_cr (n := n) (v := cr n w) (by rw [cr_cr, nw, hn.null]; funext i; simp) j
  set κ := cr n w j / n j with hκ
  have e1 : cr n w = fun i => κ * n i := by
    funext i; rw [hκ, div_mul_eq_mul_div, eq_div_iff hj]; exact pr i
  rw [e1, con_smul] at h1
  have κ0 : κ = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_right (hn.con_ne hc hd))
  rw [κ0] at e1
  -- then `w` is a multiple of `n`
  have pw := prop_of_cr (n := n) (v := w) (by rw [e1]; funext i; simp) j
  have : dt (cx b) w * n j = w j * dt (cx b) n := by
    simp only [dt]; linear_combination cx b 0 * pw 0 + cx b 1 * pw 1 + cx b 2 * pw 2
  rw [bw, zero_mul] at this
  have wj := (mul_eq_zero.1 this.symm).resolve_right (hn.dt_ne hb)
  obtain ⟨i, hi⟩ := w0
  have := pw i
  rw [wj, zero_mul] at this
  exact hi ((mul_eq_zero.1 this).resolve_right hj)

end RaySign
