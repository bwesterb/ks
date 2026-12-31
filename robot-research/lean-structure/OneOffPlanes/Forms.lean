import OneOffPlanes.Core

/-! # Vectors and inner products that are linear or quadratic in the parameter, over `K` (072d, section 1) -/

open scoped InnerProductSpace
open TriangleRules LinearRelations

namespace OneOffPlanes

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {u : ℝ} {n : ℕ}

/-! ### The normal of two vectors, over `K` -/

/-- The dual basis has coordinates in `K`. -/
theorem exists_dual (hG : GramIn K b) : ∃ d : Fin 3 → E, (∀ i, KVec K b (d i)) ∧ ∀ i j, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0 := by
  have H : ∀ i : Fin 3, ∃ d : E, KVec K b d ∧ ∀ j, ⟪d, b j⟫_ℝ = if i = j then 1 else 0 := by
    intro i
    let D : Matrix (Fin 3) (Fin 3) K := fun i j => ⟨⟪b i, b j⟫_ℝ, hG i j⟩
    let vec : (Fin 3 → K) → E := fun q => ∑ j, (q j : ℝ) • b j
    have hv : ∀ q i, ((D.mulVecLin q i : K) : ℝ) = ⟪b i, vec q⟫_ℝ := fun q i => by
      simp only [vec, inner_sum, real_inner_smul_right, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ => by simp [D, mul_comm]
    have rep : ∀ q i, b.repr (vec q) i = q i := fun q i => by simp only [vec]; rw [b.repr_sum_self]
    have inj : Function.Injective D.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      have z : vec q = 0 := by
        have h : ⟪∑ i, b.repr (vec q) i • b i, vec q⟫_ℝ = 0 := by
          rw [sum_inner]
          exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left, ← hv, hq]; simp
        rw [b.sum_repr] at h
        exact inner_self_eq_zero.1 h
      ext i; rw [← rep, z]; simp
    obtain ⟨q, hq⟩ := LinearMap.injective_iff_surjective.1 inj fun j => if i = j then 1 else 0
    refine ⟨vec q, fun j => by rw [rep]; exact (q j).2, fun j => ?_⟩
    rw [real_inner_comm, ← hv, hq]; dsimp only; split_ifs <;> rfl
  choose d h1 h2 using H
  exact ⟨d, h1, h2⟩

/-- The cross product in the coordinates of `b`, followed by the inverse of the metric (`d` is the dual basis). -/
noncomputable def nor (b : Module.Basis (Fin 3) ℝ E) (d : Fin 3 → E) (p q : E) : E :=
  (b.repr p 1 * b.repr q 2 - b.repr p 2 * b.repr q 1) • d 0 + (b.repr p 2 * b.repr q 0 - b.repr p 0 * b.repr q 2) • d 1 +
    (b.repr p 0 * b.repr q 1 - b.repr p 1 * b.repr q 0) • d 2

variable {d : Fin 3 → E}

theorem nor_left (s t : ℝ) (p p' q : E) : nor b d (s • p + t • p') q = s • nor b d p q + t • nor b d p' q := by
  simp only [nor, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; module

theorem nor_right (s t : ℝ) (p q q' : E) : nor b d p (s • q + t • q') = s • nor b d p q + t • nor b d p q' := by
  simp only [nor, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; module

theorem nor_smul (s t : ℝ) (p q : E) : nor b d (s • p) (t • q) = (s * t) • nor b d p q := by
  simp only [nor, map_smul, Finsupp.smul_apply, smul_eq_mul]; module

theorem nor_kvec (hd : ∀ i, KVec K b (d i)) {p q : E} (hp : KVec K b p) (hq : KVec K b q) : KVec K b (nor b d p q) := by
  have m := fun i j k l => K.sub_mem (K.mul_mem (hp i) (hq j)) (K.mul_mem (hp k) (hq l))
  exact (((hd 0).smul (m _ _ _ _)).add ((hd 1).smul (m _ _ _ _))).add ((hd 2).smul (m _ _ _ _))

theorem nor_inner (hd : ∀ i j, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0) (p q r : E) : ⟪nor b d p q, r⟫_ℝ =
    (b.repr p 1 * b.repr q 2 - b.repr p 2 * b.repr q 1) * b.repr r 0 + (b.repr p 2 * b.repr q 0 - b.repr p 0 * b.repr q 2) * b.repr r 1 +
    (b.repr p 0 * b.repr q 1 - b.repr p 1 * b.repr q 0) * b.repr r 2 := by
  have h : ∀ i, ⟪d i, r⟫_ℝ = b.repr r i := fun i => by
    conv_lhs => rw [← b.sum_repr r]
    rw [inner_sum]; simp [real_inner_smul_right, hd]
  simp only [nor, inner_add_left, real_inner_smul_left, h]

theorem nor_ne (hd : ∀ i j, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0) {p q : E} (p0 : p ≠ 0) (h : ∀ r : ℝ, q ≠ r • p) : nor b d p q ≠ 0 := by
  intro e
  have m : ∀ j, ⟪nor b d p q, b j⟫_ℝ = 0 := fun j => by rw [e, inner_zero_left]
  have m0 := m 0; have m1 := m 1; have m2 := m 2
  simp [nor_inner hd, Finsupp.single_apply] at m0 m1 m2
  obtain ⟨j, hj⟩ : ∃ j, b.repr p j ≠ 0 := by
    by_contra hc; push Not at hc
    exact p0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext hc))
  refine h (b.repr q j / b.repr p j) (b.repr.injective (Finsupp.ext fun i => ?_))
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
  fin_cases j <;> fin_cases i <;> simp <;> linarith

/-- The vector at right angles to `p` and `q` is their normal, up to a factor. -/
theorem eq_nor (hd : ∀ i j, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0) {p q w : E} (p0 : p ≠ 0) (h : ∀ r : ℝ, q ≠ r • p) (w0 : w ≠ 0)
    (h1 : ⟪w, p⟫_ℝ = 0) (h2 : ⟪w, q⟫_ℝ = 0) : ∃ r : ℝ, r ≠ 0 ∧ w = r • nor b d p q := by
  obtain ⟨r, hr⟩ := parallel p0 h (nor_ne hd p0 h) h1 h2 (by rw [nor_inner hd]; ring) (by rw [nor_inner hd]; ring)
  exact ⟨r, by rintro rfl; exact w0 (by rw [hr, zero_smul]), hr⟩

/-! ### Forms -/

/-- Linear in `(s,t)`, with coefficients over `K`. -/
def Lin (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (f : ℝ → ℝ → E) : Prop :=
  ∃ a d, KVec K b a ∧ KVec K b d ∧ ∀ s t, f s t = s • a + t • d

/-- Homogeneous quadratic in `(s,t)`, with coefficients over `K`. -/
def Quad (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (f : ℝ → ℝ → E) : Prop :=
  ∃ a e d, KVec K b a ∧ KVec K b e ∧ KVec K b d ∧ ∀ s t, f s t = s ^ 2 • a + (s * t) • e + t ^ 2 • d

theorem Lin.nor {f g : ℝ → ℝ → E} (hd : ∀ i, KVec K b (d i)) (hf : Lin K b f) (hg : Lin K b g) :
    Quad K b fun s t => nor b d (f s t) (g s t) := by
  obtain ⟨a, e, ka, ke, hf⟩ := hf
  obtain ⟨a', e', ka', ke', hg⟩ := hg
  refine ⟨_, _, _, nor_kvec hd ka ka', (nor_kvec hd ka ke').add (nor_kvec hd ke ka'), nor_kvec hd ke ke', fun s t => ?_⟩
  dsimp only; rw [hf, hg, nor_left, nor_right, nor_right]; module

theorem Quad.nor {f : ℝ → ℝ → E} (hd : ∀ i, KVec K b (d i)) (hf : Quad K b f) {n : E} (hn : KVec K b n) :
    Quad K b fun s t => nor b d (f s t) n := by
  obtain ⟨a, e, c, ka, ke, kc, hf⟩ := hf
  refine ⟨_, _, _, nor_kvec hd ka hn, nor_kvec hd ke hn, nor_kvec hd kc hn, fun s t => ?_⟩
  dsimp only; rw [hf, show s ^ 2 • a + (s * t) • e + t ^ 2 • c = (1 : ℝ) • (s ^ 2 • a + (s * t) • e) + t ^ 2 • c by module, nor_left, nor_left]; module

theorem Quad.sweep {f : ℝ → ℝ → E} (hf : Quad K b f) (h1 : f 1 u ≠ 0) : Sweep f := by
  obtain ⟨a, e, c, -, -, -, hf⟩ := hf
  intro s₀ t₀ h0
  have r0 : s₀ ^ 2 + t₀ ^ 2 ≠ 0 := by
    rcases h0 with h | h <;> positivity
  -- the coefficients along the line through the parameter
  set A := s₀ ^ 2 • a + (s₀ * t₀) • e + t₀ ^ 2 • c with hA
  set B := (-(2 * s₀ * t₀)) • a + (s₀ ^ 2 - t₀ ^ 2) • e + (2 * s₀ * t₀) • c with hB
  set D := t₀ ^ 2 • a + (-(s₀ * t₀)) • e + s₀ ^ 2 • c with hD
  have ex : ∀ X : ℝ, f (s₀ - X * t₀) (t₀ + X * s₀) = A + X • B + X ^ 2 • D := fun X => by rw [hf, hA, hB, hD]; module
  by_cases A0 : A ≠ 0
  · exact ⟨0, fun X => A + X • B + X ^ 2 • D, by fun_prop, by simpa using A0, fun X => by rw [ex]; simp⟩
  push Not at A0
  by_cases B0 : B ≠ 0
  · exact ⟨1, fun X => B + X • D, by fun_prop, by simpa using B0, fun X => by rw [ex, A0]; module⟩
  push Not at B0
  refine ⟨2, fun X => D, continuous_const, fun D0 => h1 ?_, fun X => by rw [ex, A0, B0]; module⟩
  -- otherwise the formula is 0 everywhere
  set α := (s₀ + u * t₀) / (s₀ ^ 2 + t₀ ^ 2) with hα
  set β := (u * s₀ - t₀) / (s₀ ^ 2 + t₀ ^ 2) with hβ
  have e1 : (1 : ℝ) = α * s₀ - β * t₀ := by rw [hα, hβ]; field_simp; ring
  have e2 : u = α * t₀ + β * s₀ := by rw [hα, hβ]; field_simp; ring
  have : f (α * s₀ - β * t₀) (α * t₀ + β * s₀) = α ^ 2 • A + (α * β) • B + β ^ 2 • D := by rw [hf, hA, hB, hD]; module
  have D0 : D = 0 := D0
  rw [← e1, ← e2, A0, B0, D0] at this
  rw [this]; simp

/-! ### An equation at the actual parameter is an identity -/

/-- If `u` is no root of a polynomial of degree at most `n`, all coefficients of a vanishing sum are 0. -/
theorem coeff_zero (hn : ¬RootOfDegree K n u) {k : ℕ} (hk : k ≤ n) {c : ℕ → ℝ} (hc : ∀ i, c i ∈ K)
    (h : ∑ i ∈ Finset.range (k + 1), c i * u ^ i = 0) : ∀ i ≤ k, c i = 0 := by
  intro i hi
  by_contra hne
  refine hn ⟨∑ i ∈ Finset.range (k + 1), Polynomial.C (⟨c i, hc i⟩ : K) * Polynomial.X ^ i, fun h0 => hne ?_, ?_, ?_⟩
  · have := congrArg (fun p => ((p.coeff i : K) : ℝ)) h0
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Nat.lt_succ_of_le hi] using this
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hj; omega
  · rw [map_sum, ← h]
    exact Finset.sum_congr rfl fun j _ => by simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]; rfl

variable (hG : GramIn K b) (hn : ¬RootOfDegree K n u)
include hG hn

theorem lin_lin (h2 : 2 ≤ n) {f g : ℝ → ℝ → E} (hf : Lin K b f) (hg : Lin K b g) (o : ⟪f 1 u, g 1 u⟫_ℝ = 0) (s t : ℝ) :
    ⟪f s t, g s t⟫_ℝ = 0 := by
  obtain ⟨a, e, ka, ke, hf⟩ := hf
  obtain ⟨a', e', ka', ke', hg⟩ := hg
  have ex : ∀ s t, ⟪f s t, g s t⟫_ℝ = s ^ 2 * ⟪a, a'⟫_ℝ + s * t * (⟪a, e'⟫_ℝ + ⟪e, a'⟫_ℝ) + t ^ 2 * ⟪e, e'⟫_ℝ := fun s t => by
    rw [hf, hg, pair_expand]
  let c : ℕ → ℝ := fun i => match i with
    | 0 => ⟪a, a'⟫_ℝ | 1 => ⟪a, e'⟫_ℝ + ⟪e, a'⟫_ℝ | 2 => ⟪e, e'⟫_ℝ | _ => 0
  have hc : ∀ i, c i ∈ K := fun i => by
    rcases i with _ | _ | _ | i
    exacts [ka.inner hG ka', K.add_mem (ka.inner hG ke') (ke.inner hG ka'), ke.inner hG ke', K.zero_mem]
  have z := coeff_zero hn h2 hc (by rw [ex] at o; simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]; linarith)
  have z0 := z 0 (by norm_num); have z1 := z 1 (by norm_num); have z2 := z 2 (by norm_num)
  simp only [c] at z0 z1 z2
  rw [ex, z0, z1, z2]; ring

theorem lin_quad (h3 : 3 ≤ n) {f g : ℝ → ℝ → E} (hf : Lin K b f) (hg : Quad K b g) (o : ⟪f 1 u, g 1 u⟫_ℝ = 0) (s t : ℝ) :
    ⟪f s t, g s t⟫_ℝ = 0 := by
  obtain ⟨a, e, ka, ke, hf⟩ := hf
  obtain ⟨a', e', c', ka', ke', kc', hg⟩ := hg
  have ex : ∀ s t, ⟪f s t, g s t⟫_ℝ = s ^ 3 * ⟪a, a'⟫_ℝ + s ^ 2 * t * (⟪a, e'⟫_ℝ + ⟪e, a'⟫_ℝ) + s * t ^ 2 * (⟪a, c'⟫_ℝ + ⟪e, e'⟫_ℝ) +
      t ^ 3 * ⟪e, c'⟫_ℝ := fun s t => by
    rw [hf, hg]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]; ring
  let c : ℕ → ℝ := fun i => match i with
    | 0 => ⟪a, a'⟫_ℝ | 1 => ⟪a, e'⟫_ℝ + ⟪e, a'⟫_ℝ | 2 => ⟪a, c'⟫_ℝ + ⟪e, e'⟫_ℝ | 3 => ⟪e, c'⟫_ℝ | _ => 0
  have hc : ∀ i, c i ∈ K := fun i => by
    rcases i with _ | _ | _ | _ | i
    exacts [ka.inner hG ka', K.add_mem (ka.inner hG ke') (ke.inner hG ka'), K.add_mem (ka.inner hG kc') (ke.inner hG ke'),
      ke.inner hG kc', K.zero_mem]
  have z := coeff_zero hn h3 hc (by rw [ex] at o; simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]; linarith)
  have z0 := z 0 (by norm_num); have z1 := z 1 (by norm_num); have z2 := z 2 (by norm_num); have z3 := z 3 (by norm_num)
  simp only [c] at z0 z1 z2 z3
  rw [ex, z0, z1, z2, z3]; ring

theorem quad_quad (h4 : 4 ≤ n) {f g : ℝ → ℝ → E} (hf : Quad K b f) (hg : Quad K b g) (o : ⟪f 1 u, g 1 u⟫_ℝ = 0) (s t : ℝ) :
    ⟪f s t, g s t⟫_ℝ = 0 := by
  obtain ⟨a, e, r, ka, ke, kr, hf⟩ := hf
  obtain ⟨a', e', r', ka', ke', kr', hg⟩ := hg
  have ex : ∀ s t, ⟪f s t, g s t⟫_ℝ = s ^ 4 * ⟪a, a'⟫_ℝ + s ^ 3 * t * (⟪a, e'⟫_ℝ + ⟪e, a'⟫_ℝ) +
      s ^ 2 * t ^ 2 * (⟪a, r'⟫_ℝ + ⟪e, e'⟫_ℝ + ⟪r, a'⟫_ℝ) + s * t ^ 3 * (⟪e, r'⟫_ℝ + ⟪r, e'⟫_ℝ) + t ^ 4 * ⟪r, r'⟫_ℝ := fun s t => by
    rw [hf, hg]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]; ring
  let c : ℕ → ℝ := fun i => match i with
    | 0 => ⟪a, a'⟫_ℝ | 1 => ⟪a, e'⟫_ℝ + ⟪e, a'⟫_ℝ | 2 => ⟪a, r'⟫_ℝ + ⟪e, e'⟫_ℝ + ⟪r, a'⟫_ℝ | 3 => ⟪e, r'⟫_ℝ + ⟪r, e'⟫_ℝ
    | 4 => ⟪r, r'⟫_ℝ | _ => 0
  have hc : ∀ i, c i ∈ K := fun i => by
    rcases i with _ | _ | _ | _ | _ | i
    exacts [ka.inner hG ka', K.add_mem (ka.inner hG ke') (ke.inner hG ka'),
      K.add_mem (K.add_mem (ka.inner hG kr') (ke.inner hG ke')) (kr.inner hG ka'), K.add_mem (ke.inner hG kr') (kr.inner hG ke'),
      kr.inner hG kr', K.zero_mem]
  have z := coeff_zero hn h4 hc (by rw [ex] at o; simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]; linarith)
  have z0 := z 0 (by norm_num); have z1 := z 1 (by norm_num); have z2 := z 2 (by norm_num); have z3 := z 3 (by norm_num)
  have z4 := z 4 (by norm_num)
  simp only [c] at z0 z1 z2 z3 z4
  rw [ex, z0, z1, z2, z3, z4]; ring

theorem lin_const (h2 : 2 ≤ n) {f : ℝ → ℝ → E} (hf : Lin K b f) {q : E} (hq : KVec K b q) (o : ⟪f 1 u, q⟫_ℝ = 0) (s t : ℝ) :
    ⟪f s t, q⟫_ℝ = 0 := by
  have k0 : KVec K b (0 : E) := fun i => by simp
  have h1 := lin_lin hG hn h2 hf (g := fun s _ => s • q) ⟨q, 0, hq, k0, fun s t => by simp⟩ (by simpa using o) s t
  have h2 := lin_lin hG hn h2 hf (g := fun s t => t • q) ⟨0, q, k0, hq, fun s t => by simp⟩ (by simp [real_inner_smul_right, o]) s t
  simp only [real_inner_smul_right, mul_eq_zero] at h1 h2
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · obtain ⟨a, e, -, -, hf⟩ := hf
      rw [hf, h1, h2]; simp
    · exact h2
  · exact h1

theorem quad_const (h2 : 2 ≤ n) {f : ℝ → ℝ → E} (hf : Quad K b f) {q : E} (hq : KVec K b q) (o : ⟪f 1 u, q⟫_ℝ = 0) (s t : ℝ) :
    ⟪f s t, q⟫_ℝ = 0 := by
  obtain ⟨a, e, r, ka, ke, kr, hf⟩ := hf
  have ex : ∀ s t, ⟪f s t, q⟫_ℝ = s ^ 2 * ⟪a, q⟫_ℝ + s * t * ⟪e, q⟫_ℝ + t ^ 2 * ⟪r, q⟫_ℝ := fun s t => by
    rw [hf]; simp only [inner_add_left, real_inner_smul_left]
  let c : ℕ → ℝ := fun i => match i with
    | 0 => ⟪a, q⟫_ℝ | 1 => ⟪e, q⟫_ℝ | 2 => ⟪r, q⟫_ℝ | _ => 0
  have hc : ∀ i, c i ∈ K := fun i => by
    rcases i with _ | _ | _ | i
    exacts [ka.inner hG hq, ke.inner hG hq, kr.inner hG hq, K.zero_mem]
  have z := coeff_zero hn h2 hc (by rw [ex] at o; simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]; linarith)
  have z0 := z 0 (by norm_num); have z1 := z 1 (by norm_num); have z2 := z 2 (by norm_num)
  simp only [c] at z0 z1 z2
  rw [ex, z0, z1, z2]; ring

end OneOffPlanes
