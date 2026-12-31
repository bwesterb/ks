import SphericalMixtures.Average
import ThreeSquares.Space

/-! # The inequalities of 084, section 1: necessary for mixtures; section 2: true for the squared projections -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares Finset

namespace SphericalMixtures

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem Mix.sum_eq {μ : Finset V → ℝ} {p : V → ℝ} (h : Mix G μ p) {α : Type} [Fintype α] (f : α → V) : ∑ a, p (f a) = ∑ c, μ c * ∑ a, ind c (f a) := by
  simp only [h.marginal, mul_sum]; exact sum_comm

theorem Mixture.le {p : V → ℝ} (h : Mixture G p) {α : Type} [Fintype α] (f : α → V) {B : ℝ} (hB : ∀ c, IsColouring G c → ∑ a, ind c (f a) ≤ B) : ∑ a, p (f a) ≤ B := by
  obtain ⟨μ, h⟩ := h
  rw [h.sum_eq, ← one_mul B, ← h.total, sum_mul]
  refine sum_le_sum fun c _ => ?_
  by_cases h0 : μ c = 0
  · rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hB c (h.support c h0)) (h.nonneg c)

theorem Mixture.ge {p : V → ℝ} (h : Mixture G p) {α : Type} [Fintype α] (f : α → V) {B : ℝ} (hB : ∀ c, IsColouring G c → B ≤ ∑ a, ind c (f a)) : B ≤ ∑ a, p (f a) := by
  obtain ⟨μ, h⟩ := h
  rw [h.sum_eq]
  calc B = ∑ c, μ c * B := by rw [← sum_mul, h.total, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun c _ => ?_
      by_cases h0 : μ c = 0
      · rw [h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hB c (h.support c h0)) (h.nonneg c)

theorem ind_cases (c : Finset V) (v : V) : v ∈ c ∧ ind c v = 1 ∨ v ∉ c ∧ ind c v = 0 := by
  by_cases h : v ∈ c
  · exact .inl ⟨h, ind_of_mem h⟩
  · exact .inr ⟨h, ind_of_not h⟩

theorem ind_pair {c : Finset V} (hc : IsColouring G c) {v w : V} (h : G.Adj v w) : ind c v + ind c w ≤ 1 := by
  rcases ind_cases c v with ⟨h1, e1⟩ | ⟨-, e1⟩ <;> rcases ind_cases c w with ⟨h2, e2⟩ | ⟨-, e2⟩ <;> rw [e1, e2] <;> norm_num
  exact absurd h (hc.apart v h1 w h2)

theorem ind_base {c : Finset V} (hc : IsColouring G c) {u v w : V} (h1 : G.Adj u v) (h2 : G.Adj u w) (h3 : G.Adj v w) : ind c u + ind c v + ind c w = 1 := by
  classical
  obtain ⟨r, m, n⟩ := hc.meets {u, v, w} (SimpleGraph.is3Clique_iff.2 ⟨u, v, w, h1, h2, h3, rfl⟩)
  have a := ind_pair hc h1; have b := ind_pair hc h2; have d := ind_pair hc h3
  have e := ind_of_mem n
  have := ind_nonneg c u; have := ind_nonneg c v; have := ind_nonneg c w
  simp only [mem_insert, mem_singleton] at m
  rcases m with rfl | rfl | rfl <;> linarith

/-- **The inequalities are necessary**, for every graph. -/
theorem rules_of_mixture {p : V → ℝ} (h : Mixture G p) : Rules G p where
  nonneg v := by simpa using h.ge (α := Fin 1) (fun _ => v) (B := 0) fun c _ => by simpa using ind_nonneg c v
  base u v w h1 h2 h3 := by
    have a := h.ge (α := Fin 3) ![u, v, w] (B := 1) fun c hc => by simpa [Fin.sum_univ_three] using (ind_base hc h1 h2 h3).ge
    have b := h.le (α := Fin 3) ![u, v, w] (B := 1) fun c hc => by simpa [Fin.sum_univ_three] using (ind_base hc h1 h2 h3).le
    simp [Fin.sum_univ_three] at a b; linarith
  edge v w e := by simpa [Fin.sum_univ_two] using h.le (α := Fin 2) ![v, w] (B := 1) fun c hc => by simpa [Fin.sum_univ_two] using ind_pair hc e
  pentagon r _ e := h.le r fun c hc => by
    have h0 : ind c (r 0) + ind c (r 1) ≤ 1 := ind_pair hc (e 0)
    have h1 : ind c (r 1) + ind c (r 2) ≤ 1 := ind_pair hc (e 1)
    have h2 : ind c (r 2) + ind c (r 3) ≤ 1 := ind_pair hc (e 2)
    have h3 : ind c (r 3) + ind c (r 4) ≤ 1 := ind_pair hc (e 3)
    have h4 : ind c (r 4) + ind c (r 0) ≤ 1 := ind_pair hc (e 4)
    rw [Fin.sum_univ_five]
    rcases ind_cases c (r 0) with ⟨-, a⟩ | ⟨-, a⟩ <;> rcases ind_cases c (r 1) with ⟨-, b⟩ | ⟨-, b⟩ <;> rcases ind_cases c (r 2) with ⟨-, d⟩ | ⟨-, d⟩ <;>
      rcases ind_cases c (r 3) with ⟨-, f⟩ | ⟨-, f⟩ <;> rcases ind_cases c (r 4) with ⟨-, g⟩ | ⟨-, g⟩ <;> linarith
  clifton x y a b d a' b' d' k := by
    have := h.le (α := Fin 2) ![x, y] (B := 1) fun c hc => by
      have := ind_pair hc k.left.1; have := ind_pair hc k.left.2; have := ind_pair hc k.right.1; have := ind_pair hc k.right.2; have := ind_pair hc k.outputs
      have := ind_base hc k.base.1 k.base.2.1 k.base.2.2; have := ind_base hc k.base'.1 k.base'.2.1 k.base'.2.2
      simp [Fin.sum_univ_two]
      rcases ind_cases c x with ⟨-, e⟩ | ⟨-, e⟩ <;> rcases ind_cases c y with ⟨-, f⟩ | ⟨-, f⟩ <;> linarith
    simpa [Fin.sum_univ_two] using this
  plane x y a _ hb _ e := by
    have := h.le (α := Fin 5) ![x, x, y 0, y 1, y 2] (B := 2) fun c hc => by
      have p0 := ind_pair hc (e 0).1; have p1 := ind_pair hc (e 1).1; have p2 := ind_pair hc (e 2).1
      have q0 := ind_pair hc (e 0).2; have q1 := ind_pair hc (e 1).2; have q2 := ind_pair hc (e 2).2
      have b := ind_base hc (hb 0 1 (by decide)) (hb 0 2 (by decide)) (hb 1 2 (by decide))
      simp [Fin.sum_univ_five]
      rcases ind_cases c x with ⟨-, k⟩ | ⟨-, k⟩ <;> linarith
    simp [Fin.sum_univ_five] at this
    rw [Fin.sum_univ_three]; linarith

end

/-! ### Squared projections -/

theorem bessel {y a : E} (hy : ‖y‖ = 1) (ha : ‖a‖ = 1) (h : ⟪y, a⟫_ℝ = 0) (z : E) : ⟪z, y⟫_ℝ ^ 2 + ⟪z, a⟫_ℝ ^ 2 ≤ ⟪z, z⟫_ℝ := by
  have p : 0 ≤ ⟪z - ⟪z, y⟫_ℝ • y - ⟪z, a⟫_ℝ • a, z - ⟪z, y⟫_ℝ • y - ⟪z, a⟫_ℝ • a⟫_ℝ := real_inner_self_nonneg
  have h' : ⟪a, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  have yy : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, yy, aa, h, h', real_inner_comm z y, real_inner_comm z a] at p
  nlinarith

theorem parseval {a b c : E} (h : IsBase a b c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (z : E) : ⟪z, a⟫_ℝ ^ 2 + ⟪z, b⟫_ℝ ^ 2 + ⟪z, c⟫_ℝ ^ 2 = ⟪z, z⟫_ℝ := by
  by_cases h0 : z = 0
  · simp [h0]
  · have := baseSum a b c z h h0
    have n : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
    rw [real_inner_self_eq_norm_sq]
    unfold cosSq at this; rw [ha, hb, hc] at this
    field_simp at this; linarith

section
variable {V : Type} {x : V → E} {u : E} {s : ℝ}

/-- The unit representative. -/
theorem nz_unit {v : E} (h : v ≠ 0) : ‖nz v‖ = 1 := by unfold nz; simp [norm_smul, h]
theorem nz_orth {v w : E} (h : ⟪v, w⟫_ℝ = 0) : ⟪nz v, nz w⟫_ℝ = 0 := by unfold nz; simp [inner_smul_left, inner_smul_right, h]
theorem nz_self {v : E} (h : v ≠ 0) : ⟪nz v, nz v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nz_unit h]; norm_num

theorem pair_le (hu : u ≠ 0) {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) (h : ⟪v, w⟫_ℝ = 0) : cosSq u v + cosSq u w ≤ 1 := by
  rw [cosSq_nz, cosSq_nz, ← nz_self hu]; exact bessel (nz_unit hv) (nz_unit hw) (nz_orth h) _

theorem noisy_nonneg (h0 : 0 ≤ s) (h1 : s ≤ 1) (v : V) : 0 ≤ noisy x s u v := by
  unfold noisy; have := mul_nonneg h0 (cosSq_nonneg u (x v)); linarith

theorem noisy_base (hx : ∀ v, x v ≠ 0) (hu : u ≠ 0) {a b c : V} (h1 : (orthGraph x).Adj a b) (h2 : (orthGraph x).Adj a c) (h3 : (orthGraph x).Adj b c) :
    noisy x s u a + noisy x s u b + noisy x s u c = 1 := by
  have := baseSum (x a) (x b) (x c) u ⟨hx a, hx b, hx c, h1.2, h2.2, h3.2⟩ hu
  unfold noisy; linear_combination s * this

theorem noisy_edge (hx : ∀ v, x v ≠ 0) (hu : u ≠ 0) (h0 : 0 ≤ s) (h1 : s ≤ 1) {a b : V} (h : (orthGraph x).Adj a b) : noisy x s u a + noisy x s u b ≤ 1 := by
  have := pair_le hu (hx a) (hx b) h.2
  unfold noisy; nlinarith

/-- **084, section 2: inequality (2)** holds already for the pure squared projections. -/
theorem plane_bound {p : E} {y a : Fin 3 → E} (hu : u ≠ 0) (hp : p ≠ 0) (hy : ∀ i, y i ≠ 0) (ha : IsBase (a 0) (a 1) (a 2)) (h : ∀ i, ⟪p, y i⟫_ℝ = 0 ∧ ⟪y i, a i⟫_ℝ = 0) :
    2 * cosSq u p + ∑ i, cosSq u (y i) ≤ 2 := by
  have ha' : ∀ i, a i ≠ 0 := by intro i; fin_cases i; exacts [ha.1, ha.2.1, ha.2.2.1]
  simp only [cosSq_nz, Fin.sum_univ_three]
  set z := nz u - ⟪nz u, nz p⟫_ℝ • nz p with hz
  have zz : ⟪z, z⟫_ℝ = 1 - ⟪nz u, nz p⟫_ℝ ^ 2 := by
    simp only [hz, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, nz_self hu, nz_self hp, real_inner_comm (nz u) (nz p)]; ring
  have zy : ∀ i, ⟪z, nz (y i)⟫_ℝ = ⟪nz u, nz (y i)⟫_ℝ := fun i => by
    simp only [hz, inner_sub_left, inner_smul_left, RCLike.conj_to_real, nz_orth (h i).1, mul_zero, sub_zero]
  have b := fun i => bessel (nz_unit (hy i)) (nz_unit (ha' i)) (nz_orth (h i).2) z
  have P := parseval (z := z) (a := nz (a 0)) (b := nz (a 1)) (c := nz (a 2))
    ⟨norm_ne_zero_iff.1 (by rw [nz_unit (ha' 0)]; norm_num), norm_ne_zero_iff.1 (by rw [nz_unit (ha' 1)]; norm_num), norm_ne_zero_iff.1 (by rw [nz_unit (ha' 2)]; norm_num),
      nz_orth ha.2.2.2.1, nz_orth ha.2.2.2.2.1, nz_orth ha.2.2.2.2.2⟩ (nz_unit (ha' 0)) (nz_unit (ha' 1)) (nz_unit (ha' 2))
  have b0 := b 0; have b1 := b 1; have b2 := b 2
  rw [zy] at b0 b1 b2
  linarith

theorem noisy_plane (hx : ∀ v, x v ≠ 0) (hu : u ≠ 0) (h0 : 0 ≤ s) (h1 : s ≤ 1) {p : V} {y a : Fin 3 → V} (hb : ∀ i j, i ≠ j → (orthGraph x).Adj (a i) (a j))
    (h : ∀ i, (orthGraph x).Adj p (y i) ∧ (orthGraph x).Adj (y i) (a i)) : 2 * noisy x s u p + ∑ i, noisy x s u (y i) ≤ 2 := by
  have := plane_bound (y := fun i => x (y i)) (a := fun i => x (a i)) hu (hx p) (fun i => hx _)
    ⟨hx _, hx _, hx _, (hb 0 1 (by decide)).2, (hb 0 2 (by decide)).2, (hb 1 2 (by decide)).2⟩ fun i => ⟨(h i).1.2, (h i).2.2⟩
  simp only [Fin.sum_univ_three] at this ⊢
  unfold noisy; nlinarith

/-- **016**: the terminals of Clifton's gadget have squared cosine at most 1/9. -/
theorem terminals {p q a b c a' b' c' : E} (hp : p ≠ 0) (hq : q ≠ 0) (h : IsBase a b c) (h' : IsBase a' b' c') (pa : ⟪p, a⟫_ℝ = 0) (pa' : ⟪p, a'⟫_ℝ = 0) (qb : ⟪q, b⟫_ℝ = 0)
    (qb' : ⟪q, b'⟫_ℝ = 0) (cc : ⟪c, c'⟫_ℝ = 0) : cosSq p q ≤ 1 / 9 := by
  -- the product of two vectors in a base
  have key : ∀ {a b c : E}, IsBase a b c → ⟪p, a⟫_ℝ = 0 → ⟪q, b⟫_ℝ = 0 → ⟪nz p, nz q⟫_ℝ = ⟪nz p, nz c⟫_ℝ * ⟪nz q, nz c⟫_ℝ := fun {a b c} h pa qb => by
    have B : IsBase (nz a) (nz b) (nz c) := ⟨norm_ne_zero_iff.1 (by rw [nz_unit h.1]; norm_num), norm_ne_zero_iff.1 (by rw [nz_unit h.2.1]; norm_num),
      norm_ne_zero_iff.1 (by rw [nz_unit h.2.2.1]; norm_num), nz_orth h.2.2.2.1, nz_orth h.2.2.2.2.1, nz_orth h.2.2.2.2.2⟩
    have P := parseval B (nz_unit h.1) (nz_unit h.2.1) (nz_unit h.2.2.1)
    have s1 := P (nz p + nz q); have s2 := P (nz p); have s3 := P (nz q)
    simp only [inner_add_left, inner_add_right, real_inner_comm (nz p) (nz q)] at s1
    rw [nz_orth pa] at s1 s2; rw [nz_orth qb] at s1 s3
    nlinarith
  have e1 := key h pa qb; have e2 := key h' pa' qb'
  -- the third axis of `c`, `c'`
  obtain ⟨B, r, t, B0, -, B1⟩ := exists_circle (nz_unit h.2.2.1) (nz_unit h'.2.2.1)
  have r0 : r = 0 := by
    have := nz_orth cc
    rw [← B0, B1] at this
    simpa [inner_add_right, inner_smul_right, B.inner_eq_ite] using this
  have t1 : t ^ 2 = 1 := by
    have := nz_self h'.2.2.1
    rw [B1, r0, inner_co B] at this
    simp [inner_smul_right, B.inner_eq_ite] at this; nlinarith
  have pc : ⟪nz p, nz c'⟫_ℝ = t * ⟪B 1, nz p⟫_ℝ := by rw [B1, r0]; simp [inner_smul_right, real_inner_comm]
  have qc : ⟪nz q, nz c'⟫_ℝ = t * ⟪B 1, nz q⟫_ℝ := by rw [B1, r0]; simp [inner_smul_right, real_inner_comm]
  have g := inner_co B (nz p) (nz q)
  have gp := inner_co B (nz p) (nz p); have gq := inner_co B (nz q) (nz q)
  rw [nz_self hp] at gp; rw [nz_self hq] at gq
  rw [← B0, real_inner_comm (B 0) (nz p), real_inner_comm (B 0) (nz q)] at e1
  rw [pc, qc] at e2
  rw [cosSq_nz]
  set k := ⟪nz p, nz q⟫_ℝ
  generalize ⟪B 0, nz p⟫_ℝ = p0 at *; generalize ⟪B 1, nz p⟫_ℝ = p1 at *; generalize ⟪B 2, nz p⟫_ℝ = p2 at *
  generalize ⟪B 0, nz q⟫_ℝ = q0 at *; generalize ⟪B 1, nz q⟫_ℝ = q1 at *; generalize ⟪B 2, nz q⟫_ℝ = q2 at *
  have e2' : k = p1 * q1 := by rw [e2]; linear_combination p1 * q1 * t1
  have e3 : k = -(p2 * q2) := by linarith
  have up : 3 * k ≤ 1 := by nlinarith [sq_nonneg (p0 - q0), sq_nonneg (p1 - q1), sq_nonneg (p2 + q2)]
  have dn : -1 ≤ 3 * k := by nlinarith [sq_nonneg (p0 + q0), sq_nonneg (p1 + q1), sq_nonneg (p2 - q2)]
  nlinarith

/-- Two rays with squared cosine at most 1/9 have squared projections of sum at most 4/3. -/
theorem pair_third {p q : E} (hu : u ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (h : cosSq p q ≤ 1 / 9) : cosSq u p + cosSq u q ≤ 4 / 3 := by
  simp only [cosSq_nz] at h ⊢
  have c := real_inner_mul_inner_self_le (nz u) (⟪nz u, nz p⟫_ℝ • nz p + ⟪nz u, nz q⟫_ℝ • nz q)
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, nz_self hu, nz_self hp, nz_self hq, real_inner_comm (nz p) (nz q)] at c
  generalize ⟪nz u, nz p⟫_ℝ = α at *; generalize ⟪nz u, nz q⟫_ℝ = β at *; generalize ⟪nz p, nz q⟫_ℝ = k at *
  have k1 : |k| ≤ 1 / 3 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  obtain ⟨k2, k3⟩ := abs_le.1 k1
  have : 2 * (α * β * k) ≤ (α ^ 2 + β ^ 2) / 3 := by nlinarith [sq_nonneg (α - β), sq_nonneg (α + β), mul_nonneg (sq_nonneg (α - β)) (by linarith : 0 ≤ 1 / 3 + k), mul_nonneg (sq_nonneg (α + β)) (by linarith : 0 ≤ 1 / 3 - k)]
  have d : (α ^ 2 + β ^ 2) ^ 2 ≤ 4 / 3 * (α ^ 2 + β ^ 2) := by nlinarith
  by_contra hn
  push Not at hn
  nlinarith

theorem noisy_clifton (hx : ∀ v, x v ≠ 0) (hu : u ≠ 0) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) {p q a b c a' b' c' : V} (h : IsClifton (orthGraph x) p q a b c a' b' c') :
    noisy x s u p + noisy x s u q ≤ 1 := by
  have := pair_third hu (hx p) (hx q) (terminals (hx p) (hx q) ⟨hx a, hx b, hx c, h.base.1.2, h.base.2.1.2, h.base.2.2.2⟩ ⟨hx a', hx b', hx c', h.base'.1.2, h.base'.2.1.2, h.base'.2.2.2⟩
    h.left.1.2 h.left.2.2 h.right.1.2 h.right.2.2 h.outputs.2)
  unfold noisy; nlinarith

/-- The weights of a regular pentagon, for numbers. -/
theorem five_reals {r : ℝ} (hr : r ^ 2 = 5) (a0 a1 a2 a3 a4 : ℝ) :
    0 ≤ (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) + (r - 1) / 2 * (a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a0) -
      (1 + r) / 2 * (a0 * a2 + a1 * a3 + a2 * a4 + a3 * a0 + a4 * a1) := by
  let f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d e => a + (r - 1) / 4 * (b + e) - (1 + r) / 4 * (c + d)
  have : (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) + (r - 1) / 2 * (a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a0) - (1 + r) / 2 * (a0 * a2 + a1 * a3 + a2 * a4 + a3 * a0 + a4 * a1) =
      2 / 5 * (f a0 a1 a2 a3 a4 ^ 2 + f a1 a2 a3 a4 a0 ^ 2 + f a2 a3 a4 a0 a1 ^ 2 + f a3 a4 a0 a1 a2 ^ 2 + f a4 a0 a1 a2 a3 ^ 2) := by
    simp only [f]
    linear_combination (-(1 / 10) * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) + 1 / 20 * (a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a0 + a0 * a2 + a1 * a3 + a2 * a4 + a3 * a0 + a4 * a1)) * hr
  rw [this]; positivity

theorem finish {r D S : ℝ} (hr : r ^ 2 = 5) (r1 : 1 ≤ r) (D0 : 0 ≤ D) (c : D * D ≤ D + 2 * S) (t : 0 ≤ D - (1 + r) / 2 * S) : D ≤ r := by
  have S2 : 2 * S ≤ (r - 1) * D := by
    have := mul_nonneg (by linarith : 0 ≤ r - 1) t
    have e : (r - 1) * (D - (1 + r) / 2 * S) = (r - 1) * D - 2 * S := by linear_combination -(S / 2) * hr
    linarith
  by_contra hn; push Not at hn
  have := mul_pos (by linarith : 0 < D) (sub_pos.2 hn)
  nlinarith

/-- **The pentagon bound**: five rays, each at a right angle to the next, have squared projections of sum at most `√5`.  They need not be different. -/
theorem pentagon_bound {y : Fin 5 → E} (hu : u ≠ 0) (hy : ∀ i, y i ≠ 0) (h : ∀ i, ⟪y i, y (i + 1)⟫_ℝ = 0) : ∑ i, cosSq u (y i) ≤ √5 := by
  have hr : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have r1 : 0 ≤ √5 := Real.sqrt_nonneg 5
  simp only [cosSq_nz]
  obtain ⟨B, -⟩ := exists_axes (nz_unit hu)
  have o : ∀ i, ⟪nz (y i), nz (y (i + 1))⟫_ℝ = 0 := fun i => nz_orth (h i)
  have n : ∀ i, ⟪nz (y i), nz (y i)⟫_ℝ = 1 := fun i => nz_self (hy i)
  let v : Fin 5 → E := fun i => ⟪nz u, nz (y i)⟫_ℝ • nz (y i)
  have c := real_inner_mul_inner_self_le (nz u) (v 0 + v 1 + v 2 + v 3 + v 4)
  have t := fun k => five_reals hr ⟪B k, v 0⟫_ℝ ⟪B k, v 1⟫_ℝ ⟪B k, v 2⟫_ℝ ⟪B k, v 3⟫_ℝ ⟪B k, v 4⟫_ℝ
  have g : ∀ i j, ⟪v i, v j⟫_ℝ = ⟪B 0, v i⟫_ℝ * ⟪B 0, v j⟫_ℝ + ⟪B 1, v i⟫_ℝ * ⟪B 1, v j⟫_ℝ + ⟪B 2, v i⟫_ℝ * ⟪B 2, v j⟫_ℝ := fun i j => inner_co B _ _
  have d : ∀ i, ⟪v i, v i⟫_ℝ = ⟪nz u, nz (y i)⟫_ℝ ^ 2 := fun i => by simp only [v, inner_smul_left, inner_smul_right, RCLike.conj_to_real, n]; ring
  have z : ∀ i, ⟪v i, v (i + 1)⟫_ℝ = 0 := fun i => by simp only [v, inner_smul_left, inner_smul_right, o]; ring
  have w : ∀ i, ⟪nz u, v i⟫_ℝ = ⟪nz u, nz (y i)⟫_ℝ ^ 2 := fun i => by simp only [v, inner_smul_right]; ring
  have z0 : ⟪v 0, v 1⟫_ℝ = 0 := z 0
  have z1 : ⟪v 1, v 2⟫_ℝ = 0 := z 1
  have z2 : ⟪v 2, v 3⟫_ℝ = 0 := z 2
  have z3 : ⟪v 3, v 4⟫_ℝ = 0 := z 3
  have z4 : ⟪v 4, v 0⟫_ℝ = 0 := z 4
  simp only [inner_add_left, inner_add_right, nz_self hu, real_inner_comm (v 0) (v 1), real_inner_comm (v 0) (v 2), real_inner_comm (v 0) (v 3), real_inner_comm (v 1) (v 2), real_inner_comm (v 1) (v 3),
    real_inner_comm (v 2) (v 3), real_inner_comm (v 1) (v 4), real_inner_comm (v 2) (v 4), real_inner_comm (v 3) (v 4), real_inner_comm (v 4) (v 0), z0, z1, z2, z3, z4, w, d] at c
  have T := add_nonneg (add_nonneg (t 0) (t 1)) (t 2)
  have T' : 0 ≤ (⟪v 0, v 0⟫_ℝ + ⟪v 1, v 1⟫_ℝ + ⟪v 2, v 2⟫_ℝ + ⟪v 3, v 3⟫_ℝ + ⟪v 4, v 4⟫_ℝ) +
      (√5 - 1) / 2 * (⟪v 0, v 1⟫_ℝ + ⟪v 1, v 2⟫_ℝ + ⟪v 2, v 3⟫_ℝ + ⟪v 3, v 4⟫_ℝ + ⟪v 4, v 0⟫_ℝ) -
      (1 + √5) / 2 * (⟪v 0, v 2⟫_ℝ + ⟪v 1, v 3⟫_ℝ + ⟪v 2, v 4⟫_ℝ + ⟪v 3, v 0⟫_ℝ + ⟪v 4, v 1⟫_ℝ) := by
    simp only [g]; refine T.trans_eq ?_; ring
  rw [z0, z1, z2, z3, z4, d, d, d, d, d] at T'
  rw [real_inner_comm (v 0) (v 3), real_inner_comm (v 1) (v 4)] at T'
  rw [Fin.sum_univ_five]
  refine finish hr (S := ⟪v 0, v 2⟫_ℝ + ⟪v 1, v 3⟫_ℝ + ⟪v 2, v 4⟫_ℝ + ⟪v 0, v 3⟫_ℝ + ⟪v 1, v 4⟫_ℝ) ?_ ?_ ?_ ?_
  · linarith [Real.lt_sqrt_of_sq_lt (show (2 : ℝ) ^ 2 < 5 by norm_num)]
  · positivity
  · refine c.trans_eq' ?_ |>.trans_eq ?_ <;> ring
  · refine T'.trans_eq ?_; ring

theorem noisy_pentagon (hx : ∀ v, x v ≠ 0) (hu : u ≠ 0) (h0 : 0 ≤ s) (h1 : s ≤ 1 / (3 * √5 - 5)) {r : Fin 5 → V} (h : ∀ i, (orthGraph x).Adj (r i) (r (i + 1))) :
    ∑ i, noisy x s u (r i) ≤ 2 := by
  have := pentagon_bound (y := fun i => x (r i)) hu (fun i => hx _) fun i => (h i).2
  have r2 : 2 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 := (le_div_iff₀ (by linarith)).1 h1
  have h3 := mul_le_mul_of_nonneg_left this h0
  unfold noisy; rw [sum_add_distrib, ← mul_sum]; simp; linarith

end

end SphericalMixtures
