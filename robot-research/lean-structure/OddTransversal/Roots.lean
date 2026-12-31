import OddTransversal.Shape

/-! # Section 2 for rays: coordinates over a field with one more root -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField SignField

namespace OddTransversal

variable {V : Type} {x : V → E} {S : Set V} {L K : Subfield ℝ} {f : Fin 3 → E}

/-- The coordinates of the unit vector on the ray `v`. -/
noncomputable def cd (f : Fin 3 → E) (x : V → E) (v : V) (i : Fin 3) : ℝ := ⟪f i, x v⟫_ℝ / ‖x v‖

theorem cd_dot (hf : Orthonormal ℝ f) (v w : V) : ∑ i, cd f x v i * cd f x w i = ⟪x v, x w⟫_ℝ / (‖x v‖ * ‖x w‖) := by
  rw [expand hf (x v) (x w), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by unfold cd; rw [div_mul_div_comm]

theorem onb (hf : Orthonormal ℝ f) : ∃ b : OrthonormalBasis (Fin 3) ℝ E, ∀ i, b i = f i := by
  obtain ⟨b, hb⟩ := IsAxes.basis (e := f) ⟨fun i => hf.ne_zero i, fun i j ij => hf.2 ij⟩
  exact ⟨b, fun i => by rw [hb, hf.1 i, inv_one, one_smul]⟩

/-- Every ray is the sum of its parts along the frame. -/
theorem cd_sum (hf : Orthonormal ℝ f) {v : V} (hv : x v ≠ 0) : x v = ∑ i, (‖x v‖ * cd f x v i) • f i := by
  obtain ⟨b, hb⟩ := onb hf
  conv_lhs => rw [← b.sum_repr (x v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.repr_apply_apply, hb, cd, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hv)]

theorem cd_exists (hf : Orthonormal ℝ f) {v : V} (hv : x v ≠ 0) : ∃ i, cd f x v i ≠ 0 := by
  by_contra k
  push Not at k
  apply hv
  rw [cd_sum hf hv]; simp [k]

/-- **The frame of a perpendicular pair.**  All squares of coordinates of rays of `S` are in the field of `S`. -/
theorem exists_known (h0 : ∀ v ∈ S, x v ≠ 0) {p q : V} (hp : p ∈ S) (hq : q ∈ S) (pq : ⟪x p, x q⟫_ℝ = 0) : ∃ f : Fin 3 → E, Orthonormal ℝ f ∧ Known (partField x S) S (cd f x) := by
  obtain ⟨n, n0, np, nq⟩ := exists_perp (x p) (x q)
  have hf := orthonormal_of (h0 p hp) (h0 q hq) n0 pq (by rw [real_inner_comm]; exact np) (by rw [real_inner_comm]; exact nq)
  refine ⟨_, hf, ?_, ?_⟩
  · intro v hv
    have ax : ∀ {u : V} (_ : u ∈ S), (⟪‖x u‖⁻¹ • x u, x v⟫_ℝ / ‖x v‖) ^ 2 ∈ partField x S := fun {u} hu => by
      have : (⟪‖x u‖⁻¹ • x u, x v⟫_ℝ / ‖x v‖) ^ 2 = cosSq (x u) (x v) := by
        rw [real_inner_smul_left, cosSq]; simp only [div_eq_mul_inv, mul_inv]; ring
      rw [this]; exact Subfield.subset_closure ⟨u, hu, v, hv, rfl⟩
    have one := cd_dot (x := x) hf v v
    rw [real_inner_self_eq_norm_sq, ← pow_two, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 v hv))), Fin.sum_univ_three] at one
    intro i
    fin_cases i
    · exact ax hp
    · exact ax hq
    · have e : cd ![‖x p‖⁻¹ • x p, ‖x q‖⁻¹ • x q, ‖n‖⁻¹ • n] x v 2 ^ 2 = 1 - cd ![‖x p‖⁻¹ • x p, ‖x q‖⁻¹ • x q, ‖n‖⁻¹ • n] x v 0 ^ 2 - cd ![‖x p‖⁻¹ • x p, ‖x q‖⁻¹ • x q, ‖n‖⁻¹ • n] x v 1 ^ 2 := by
        linarith
      show cd ![‖x p‖⁻¹ • x p, ‖x q‖⁻¹ • x q, ‖n‖⁻¹ • n] x v 2 ^ 2 ∈ _
      rw [e]
      exact Subfield.sub_mem _ (Subfield.sub_mem _ (Subfield.one_mem _) (ax hp)) (ax hq)
  · intro v hv w hw
    rw [cd_dot hf, div_pow, mul_pow]
    exact Subfield.subset_closure ⟨v, hv, w, hw, rfl⟩

/-- Scales give coordinates over `K`. -/
theorem over_of_scales (hf : Orthonormal ℝ f) (h0 : ∀ v ∈ S, x v ≠ 0) (k : Known L S (cd f x)) (LK : L ≤ K) {l : Fin 3 → ℝ} (hl : ∀ i, l i ≠ 0 ∧ l i ^ 2 ∈ L)
    (hp : ∀ v ∈ S, ∀ i, cd f x v (i + 1) * cd f x v (i + 2) * (l (i + 1) * l (i + 2)) ∈ K) : Over K x S := by
  refine ⟨fun i => l i • f i, ⟨fun i => smul_ne_zero (hl i).1 (hf.ne_zero i), fun i j ij => by rw [real_inner_smul_left, real_inner_smul_right, hf.2 ij]; ring⟩, fun i => ?_, fun v hv => ?_⟩
  · rw [norm_smul, hf.1 i, mul_one, Real.norm_eq_abs, sq_abs]; exact LK (hl i).2
  · have pair : ∀ i j, cd f x v i * cd f x v j * (l i * l j) ∈ K := fun i j => by
      by_cases ij : i = j
      · subst ij
        rw [show cd f x v i * cd f x v i * (l i * l i) = cd f x v i ^ 2 * l i ^ 2 by ring]
        exact LK (L.mul_mem (k.sq v hv i) (hl i).2)
      · have : ∀ i j : Fin 3, i ≠ j → ∃ m : Fin 3, (i = m + 1 ∧ j = m + 2) ∨ (i = m + 2 ∧ j = m + 1) := by decide
        obtain ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := this i j ij
        · exact hp v hv m
        · rw [mul_comm (cd f x v (m + 2)), mul_comm (l (m + 2))]; exact hp v hv m
    obtain ⟨m, hm⟩ := cd_exists hf (h0 v hv)
    have nv := norm_ne_zero_iff.2 (h0 v hv)
    refine ⟨cd f x v m * (l m)⁻¹ * ‖x v‖⁻¹, mul_ne_zero (mul_ne_zero hm (inv_ne_zero (hl m).1)) (inv_ne_zero nv), fun i => cd f x v m * cd f x v i * (l m * l i) / (l m ^ 2 * l i ^ 2), fun i =>
      K.div_mem (pair m i) (LK (L.mul_mem (hl m).2 (hl i).2)), ?_⟩
    refine (congrArg (fun z => (cd f x v m * (l m)⁻¹ * ‖x v‖⁻¹) • z) (cd_sum hf (h0 v hv))).trans ?_
    show (cd f x v m * (l m)⁻¹ * ‖x v‖⁻¹) • ∑ i, (‖x v‖ * cd f x v i) • f i = _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    have := (hl m).1; have := (hl i).1
    field_simp

/-- **Section 2.**  `S` any set of nonzero vectors, finite or not, with a perpendicular pair: coordinates over `L(s)`, `s² ∈ L`. -/
theorem one_root (h0 : ∀ v ∈ S, x v ≠ 0) {p q : V} (hp : p ∈ S) (hq : q ∈ S) (pq : ⟪x p, x q⟫_ℝ = 0) : ∃ s : ℝ, s ^ 2 ∈ partField x S ∧ Over (adjoinTwo (partField x S) s 1) x S := by
  obtain ⟨f, hf, k⟩ := exists_known h0 hp hq pq
  obtain ⟨s, l, s2, hl, hK, -⟩ := k.scales
  exact ⟨s, s2, over_of_scales hf h0 k (le_adjoinTwo _ _ _) hl (hK _ (le_adjoinTwo _ _ _) left_mem)⟩

/-- What is generated from rays with coordinates over `K` has its squared cosines in `K`. -/
theorem cosField_le_of_over (hx : IsKS x) (h : Over K x S) (hr : SevenPairs.reached x S = Set.univ) : cosField x ≤ K := by
  obtain ⟨b, hb, bK, hS⟩ := h
  have li : LinearIndependent ℝ b := linearIndependent_of_ne_zero_of_inner_eq_zero hb.ne_zero fun i j ij => hb.orth i j ij
  let β := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  have eβ : ∀ i, β i = b i := fun i => by simp [β]
  refine IslandField.cosField_le_of_known hx (β := β) (fun i j => ?_) (fun v hv => ⟨hx.ne_zero v, ?_⟩) hr
  · rw [eβ, eβ]
    by_cases ij : i = j
    · subst ij; rw [real_inner_self_eq_norm_sq]; exact bK i
    · rw [hb.orth i j ij]; exact K.zero_mem
  · obtain ⟨r, r0, w, hw, e⟩ := hS v hv
    refine ⟨r, r0, fun i => ?_⟩
    have : β.repr (r • x v) i = w i := by
      rw [e]
      have : ∑ i, w i • b i = ∑ i, w i • β i := Finset.sum_congr rfl fun i _ => by rw [eβ]
      rw [this, β.repr_sum_self]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    rw [this]; exact hw i

/-- A set that meets every base of a system without colouring contains a perpendicular pair. -/
theorem exists_pair (hx : IsKS x) (hS : ∀ a b d, OneFailure.Base (orthGraph x) a b d → a ∈ S ∨ b ∈ S ∨ d ∈ S) : ∃ p ∈ S, ∃ q ∈ S, (orthGraph x).Adj p q := by
  by_contra k
  push Not at k
  obtain ⟨a, b, d, h, ha, hb, hd⟩ := OneFailure.noColouring_of_ks hx S k
  rcases hS a b d h with q | q | q
  exacts [ha q, hb q, hd q]

/-- **`[F : L] ≤ 2`** for every generating set with a perpendicular pair. -/
theorem field_one_root (hx : IsKS x) (hr : SevenPairs.reached x S = Set.univ) {p q : V} (hp : p ∈ S) (hq : q ∈ S) (pq : ⟪x p, x q⟫_ℝ = 0) : OneRoot (partField x S) (cosField x) := by
  obtain ⟨s, s2, o⟩ := one_root (fun v _ => hx.ne_zero v) hp hq pq
  exact oneRoot_between s2 IslandField.partField_le_cosField (cosField_le_of_over hx o hr)

end OddTransversal
