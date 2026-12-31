import RaySign.Closing
import LinkedWings.Main

/-! # Rays given by polynomial vectors over `K`, and degrees of fields (072g, section 3)

`Has K b t n p`: the ray `p` is, up to a factor, the value at the real number `t` of a vector of polynomials over `K` of degree at most `n` (coordinates in
the basis `b`).  `Within K b n C`: all rays of `C` are defined over one extension of `K` of degree at most `n`. -/

open scoped InnerProductSpace
open Polynomial TriangleRules LinearRelations OneOffPlanes RaySign

namespace TwelveUnknown

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {t : ℝ} {n m : ℕ} {p q w : E}

/-- The vector with the polynomial coordinates `P`, at the parameter `t`. -/
noncomputable def pt (b : Module.Basis (Fin 3) ℝ E) (t : ℝ) (P : Fin 3 → K[X]) : E := vec b (polyAt P t)

/-- `p` has a representative of degree at most `n` in the parameter `t`. -/
def Has (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (t : ℝ) (n : ℕ) (p : E) : Prop :=
  ∃ P : Fin 3 → K[X], (∀ i, (P i).natDegree ≤ n) ∧ ∃ c : ℝ, c ≠ 0 ∧ p = c • pt b t P

theorem Has.mono (h : Has K b t n p) (hn : n ≤ m) : Has K b t m p := by
  obtain ⟨P, h, r⟩ := h; exact ⟨P, fun i => (h i).trans hn, r⟩

/-! ### Inner products and normals as polynomials -/

/-- The metric, with entries in `K`. -/
noncomputable def gm (hG : GramIn K b) : Fin 3 → Fin 3 → K := fun i j => ⟨_, hG i j⟩

theorem gm_coe (hG : GramIn K b) (i j : Fin 3) : algebraMap K ℝ (gm hG i j) = ⟪b i, b j⟫_ℝ := rfl

/-- The inner product of two polynomial vectors. -/
noncomputable def dotP (hG : GramIn K b) (P Q : Fin 3 → K[X]) : K[X] := qf (fun i j => C (gm hG i j)) P Q

theorem dotP_at (hG : GramIn K b) (P Q : Fin 3 → K[X]) (t : ℝ) : aeval t (dotP hG P Q) = ⟪pt b t P, pt b t Q⟫_ℝ := by
  unfold pt; rw [inner_vec]
  have := qf_map (aeval t : K[X] →ₐ[K] ℝ).toRingHom (fun i j => C (gm hG i j)) P Q
  refine Eq.trans this ?_
  have e : (fun i j => (aeval t : K[X] →ₐ[K] ℝ).toRingHom (C (gm hG i j))) = fun i j => ⟪b i, b j⟫_ℝ := by
    funext i j; exact (aeval_C t _).trans (gm_coe hG i j)
  rw [e]; rfl

theorem dotP_deg (hG : GramIn K b) {P Q : Fin 3 → K[X]} (hP : ∀ i, (P i).natDegree ≤ m) (hQ : ∀ i, (Q i).natDegree ≤ n) :
    (dotP hG P Q).natDegree ≤ m + n := by
  unfold dotP qf
  generalize gm hG = G
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, add_zero]
  exact natDegree_mul_le.trans (add_le_add (hP i) (hQ j))

/-- A vector over `K` as a constant polynomial vector. -/
noncomputable def cst (h : KVec K b p) : Fin 3 → K[X] := fun i => C ⟨_, h i⟩

theorem cst_at (h : KVec K b p) (t : ℝ) : pt b t (cst h) = p := by
  rw [pt, show polyAt (cst h) t = fun i => b.repr p i from funext fun i => by simp only [polyAt, cst, aeval_C]; rfl, vec_repr]

/-- `a + X d`. -/
noncomputable def lin (ha : KVec K b p) (hd : KVec K b q) : Fin 3 → K[X] := fun i => C ⟨_, ha i⟩ + X * C ⟨_, hd i⟩

theorem lin_at (ha : KVec K b p) (hd : KVec K b q) (t : ℝ) : pt b t (lin ha hd) = p + t • q := by
  rw [pt, show polyAt (lin ha hd) t = fun i => b.repr (p + t • q) i from funext fun i => by
    simp only [polyAt, lin, map_add, map_mul, aeval_C, aeval_X, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; rfl, vec_repr]

theorem lin_deg (ha : KVec K b p) (hd : KVec K b q) (i : Fin 3) : (lin ha hd i).natDegree ≤ 1 := by
  refine natDegree_add_le_of_degree_le (by rw [natDegree_C]; exact zero_le_one) (natDegree_mul_le.trans ?_)
  rw [natDegree_C, add_zero]; exact natDegree_X_le

/-- The normal of two polynomial vectors; `d` is the dual basis. -/
noncomputable def nrm {d : Fin 3 → E} (kd : ∀ i, KVec K b (d i)) (P Q : Fin 3 → K[X]) : Fin 3 → K[X] := fun i =>
  (P 1 * Q 2 - P 2 * Q 1) * C ⟨_, kd 0 i⟩ + (P 2 * Q 0 - P 0 * Q 2) * C ⟨_, kd 1 i⟩ + (P 0 * Q 1 - P 1 * Q 0) * C ⟨_, kd 2 i⟩

theorem nrm_at {d : Fin 3 → E} (kd : ∀ i, KVec K b (d i)) (P Q : Fin 3 → K[X]) (t : ℝ) :
    pt b t (nrm kd P Q) = nor b d (pt b t P) (pt b t Q) := by
  have r : ∀ (P : Fin 3 → K[X]) i, b.repr (pt b t P) i = aeval t (P i) := fun P i => repr_vec _ i
  apply b.repr.injective
  refine Finsupp.ext fun i => ?_
  rw [r, nor]
  simp only [r, nrm, map_add, map_sub, map_mul, aeval_C, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rfl

theorem nrm_deg {d : Fin 3 → E} (kd : ∀ i, KVec K b (d i)) {P Q : Fin 3 → K[X]} (hP : ∀ i, (P i).natDegree ≤ m) (hQ : ∀ i, (Q i).natDegree ≤ n)
    (i : Fin 3) : (nrm kd P Q i).natDegree ≤ m + n := by
  have a : ∀ i j k l (c : K), ((P i * Q j - P k * Q l) * C c).natDegree ≤ m + n := fun i j k l c => by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    exact (natDegree_sub_le_of_le (natDegree_mul_le.trans (add_le_add (hP _) (hQ _))) (natDegree_mul_le.trans (add_le_add (hP _) (hQ _)))).trans
      (max_self _).le
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (a _ _ _ _ _) (a _ _ _ _ _)) (a _ _ _ _ _)

/-! ### Constructions -/

theorem has_kray (h : IsKRay K b p) : Has K b t 0 p := by
  obtain ⟨q, kq, -, c, hc, e⟩ := h.vec
  exact ⟨cst kq, fun i => (natDegree_C _).le, c, hc, by rw [cst_at]; exact e⟩

theorem has_lin (h : LinAt K b t p) : Has K b t 1 p := by
  obtain ⟨a, d, ka, kd, c, hc, e⟩ := h
  exact ⟨lin ka kd, lin_deg ka kd, c, hc, by rw [lin_at]; exact e⟩

theorem Has.ne (h : Has K b t n p) (p0 : p ≠ 0) : ∃ P : Fin 3 → K[X], (∀ i, (P i).natDegree ≤ n) ∧ pt b t P ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ p = c • pt b t P := by
  obtain ⟨P, h, c, hc, e⟩ := h
  exact ⟨P, h, fun h0 => p0 (by rw [e, h0, smul_zero]), c, hc, e⟩

/-- **The common normal**: the degrees add up. -/
theorem Has.normal (hG : GramIn K b) (hp : Has K b t m p) (hq : Has K b t n q) (p0 : p ≠ 0) (pq : ∀ r : ℝ, q ≠ r • p) (w0 : w ≠ 0)
    (h1 : ⟪w, p⟫_ℝ = 0) (h2 : ⟪w, q⟫_ℝ = 0) : Has K b t (m + n) w := by
  obtain ⟨d, kd, hd⟩ := exists_dual hG
  obtain ⟨P, dP, c, hc, e⟩ := hp
  obtain ⟨Q, dQ, c', hc', e'⟩ := hq
  obtain ⟨r, r0, hr⟩ := eq_nor hd p0 pq w0 h1 h2
  exact ⟨nrm kd P Q, nrm_deg kd dP dQ, r * (c * c'), mul_ne_zero r0 (mul_ne_zero hc hc'), by rw [nrm_at, hr, e, e', nor_smul, smul_smul]⟩

/-- A ray with a representative is defined over `K(t)`. -/
theorem Has.kray (h : Has K b t n p) (p0 : p ≠ 0) : IsKRay (slopeField K t) b p := by
  obtain ⟨P, -, c, hc, e⟩ := h
  refine isKRay_iff.2 ⟨p0, pt b t P, fun i => ?_, c, e⟩
  rw [show b.repr (pt b t P) i = aeval t (P i) from repr_vec _ i, aeval_eq_sum_range]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (K_le_slope K t ((P i).coeff j).2) (pow_mem (t_mem_slope K t) j)

/-- An equation between two representatives of low degree holds identically, unless `t` has low degree. -/
theorem zero_of_deg (hn : ¬RootOfDegree K n t) {F : K[X]} (hF : F.natDegree ≤ n) (h : aeval t F = 0) : F = 0 := by
  by_contra h0; exact hn ⟨F, h0, hF, h⟩

/-! ### All rays over one field of bounded degree -/

/-- All rays of `C` are defined over one field `L` of degree at most `n` over `K`.  (`relfinrank` is 0 for an infinite degree.) -/
def Within (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (n : ℕ) (C : Set E) : Prop :=
  ∃ L : Subfield ℝ, K ≤ L ∧ K.relfinrank L ≠ 0 ∧ K.relfinrank L ≤ n ∧ ∀ p ∈ C, IsKRay L b p

theorem within_of_root {C : Set E} (h : RootOfDegree K n t) (hC : ∀ p ∈ C, IsKRay (slopeField K t) b p) : Within K b n C :=
  ⟨slopeField K t, K_le_slope K t, (degree_le h).1, (degree_le h).2, hC⟩

theorem within_self {C : Set E} (h : ∀ p ∈ C, IsKRay K b p) : Within K b 1 C :=
  ⟨K, le_rfl, by rw [Subfield.relfinrank_self]; exact one_ne_zero, by rw [Subfield.relfinrank_self], h⟩

theorem Within.mono {C D : Set E} (h : Within K b n C) (hn : n ≤ m) (hD : D ⊆ C) : Within K b m D := by
  obtain ⟨L, a, c, d, e⟩ := h; exact ⟨L, a, c, d.trans hn, fun p hp => e p (hD hp)⟩

/-- Degrees multiply. -/
theorem within_trans {L : Subfield ℝ} (hL : K ≤ L) (h0 : K.relfinrank L ≠ 0) (h1 : K.relfinrank L ≤ m) {C : Set E} (h : Within L b n C) :
    Within K b (m * n) C := by
  obtain ⟨M, a, c, d, e⟩ := h
  have := Subfield.relfinrank_mul_relfinrank hL a
  exact ⟨M, hL.trans a, by rw [← this]; exact mul_ne_zero h0 c, by rw [← this]; exact Nat.mul_le_mul h1 d, e⟩

/-- The field of the rays of `C` itself has degree at most `n`. -/
theorem Within.degree {C : Set E} (h : Within K b n C) : LinkedWings.DegreeAtMost K b n C := by
  obtain ⟨L, a, c, d, e⟩ := h
  have k1 : K ≤ partField K b id C := fun r hr => Subfield.subset_closure (Or.inl hr)
  have k2 : partField K b id C ≤ L := by
    refine Subfield.closure_le.2 ?_
    rintro r (hr | ⟨p, hp, i, j, rfl⟩)
    · exact a hr
    · obtain ⟨-, r, r0, h⟩ := e p hp
      have := L.div_mem (h i) (h j)
      rwa [mul_div_mul_left _ _ r0] at this
  have := Subfield.relfinrank_mul_relfinrank k1 k2
  rw [← this] at c d
  exact ⟨left_ne_zero_of_mul c, (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (right_ne_zero_of_mul c))).trans d⟩

/-- Conversely. -/
theorem within_of_degree {C : Set E} (h : LinkedWings.DegreeAtMost K b n C) (h0 : ∀ p ∈ C, p ≠ 0) : Within K b n C := by
  refine ⟨_, fun r hr => Subfield.subset_closure (Or.inl hr), h.1, h.2, fun p hp => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, b.repr p j ≠ 0 := by
    by_contra hc; push Not at hc
    exact h0 p hp (b.repr.map_eq_zero_iff.1 (Finsupp.ext hc))
  exact ⟨h0 p hp, (b.repr p j)⁻¹, inv_ne_zero hj, fun i => Subfield.subset_closure (Or.inr ⟨p, hp, i, j, by simp only [id]; rw [mul_comm]; rfl⟩)⟩

end TwelveUnknown
