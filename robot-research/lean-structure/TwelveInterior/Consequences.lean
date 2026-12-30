import TwelveInterior.Arrange
import FrameForest.Space
import FrameForest.Counts

/-!
# From the finite search to the theorem and the two degree bounds
-/

open scoped InnerProductSpace
open TriangleRules FrameForest

namespace TwelveInterior

/-- **The theorem from the search**, general form. -/
theorem twelve_of_search (hS : Search) {V : Type*} {x : V → E} {T : Finset (Finset V)}
    (hT : Realizes x T) (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e)
    (R : Finset E) (hR : ∀ v, Interior ℝ e (x v) → ∃ r ∈ R, ∃ c : ℝ, x v = c • r) : 12 ≤ R.card := by
  by_contra h
  obtain ⟨n₀, n₁, n₂, n₃, h1, h2, h3, h4, p, hp⟩ := world_of hT hK he R hR (by omega)
  exact hS n₀ n₁ n₂ n₃ h1 h2 h3 h4 p hp

variable {V : Type} [Fintype V] {x : V → E}

open Classical in
lemma system (hK : IsKS x) : Realizes x ((orthGraph x).cliqueFinset 3) ∧
    VectorUncolourable x ((orthGraph x).cliqueFinset 3) := by
  refine ⟨fun t ht => ?_, fun c hc => ?_⟩
  · rw [SimpleGraph.mem_cliqueFinset_iff] at ht
    exact ⟨ht.card_eq, fun v _ => hK.ne_zero v, fun v hv w hw hvw => (ht.isClique hv hw hvw).2⟩
  · have := hK.uncol c fun v hv w hw h => hc v hv w hw h.1 h.2
    convert this

open Classical in
/-- For a system of rays: at least twelve rays with no zero coordinate, in every orthonormal frame. -/
theorem twelve_system (hS : Search) (hK : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    12 ≤ ({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).card := by
  obtain ⟨h1, h2⟩ := system hK
  refine (twelve_of_search hS h1 h2 he (({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).image x)
    fun v hv => ⟨x v, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩), 1, (one_smul _ _).symm⟩).trans
      Finset.card_image_le

open Classical in
/-- **(1)**: three rays of a base have together at most `n - 9` right angles. -/
theorem degree_base (hS : Search) (hK : IsKS x) {b : Fin 3 → V} (hb : IsFrame (orthGraph x) b) :
    (orthGraph x).degree (b 0) + (orthGraph x).degree (b 1) + (orthGraph x).degree (b 2) + 9 ≤
      Fintype.card V := by
  have hx : BowTies.IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩
  have h1 := twelve_system hS hK (axes_orthonormal hx hb)
  have h2 := card_inner hb (noSquare hx)
  have h3 : ({v | ∀ i, ⟪axes x b i, x v⟫_ℝ ≠ 0} : Finset V) = FrameForest.inner (orthGraph x) b := by
    ext v
    simp only [FrameForest.inner, Finset.mem_filter, Finset.mem_univ, true_and, inner_iff hb]
    refine forall_congr' fun i => ?_
    rw [axes, real_inner_smul_left]
    simp [hx.ne_zero]
  rw [h3] at h1
  simp only [Fin.sum_univ_three] at h2
  omega

open Classical in
/-- **(2)**: `p ⟂ q`, no ray of the system is at a right angle to both.  `h` rays other than `p`, `q`
lie in the plane of `p` and `q`. -/
theorem degree_pair (hS : Search) (hK : IsKS x) {p q : V} (hpq : (orthGraph x).Adj p q)
    (hn : ¬∃ w, (orthGraph x).Adj p w ∧ (orthGraph x).Adj q w) :
    (orthGraph x).degree p + (orthGraph x).degree q +
      ({v | v ≠ p ∧ v ≠ q ∧ ∃ r s : ℝ, x v = r • x p + s • x q} : Finset V).card + 12 ≤
      Fintype.card V := by
  obtain ⟨n, hn0, hn1⟩ : ∃ n : E, n ≠ 0 ∧ n ∈ (Submodule.span ℝ {x p, x q})ᗮ := by
    have : (Submodule.span ℝ {x p, x q})ᗮ ≠ ⊥ := by
      intro h
      rw [Submodule.orthogonal_eq_bot_iff] at h
      have h1 := finrank_span_le_card (R := ℝ) ({x p, x q} : Set E)
      rw [h, finrank_top] at h1
      have h2 : ({x p, x q} : Set E).toFinset.card ≤ 2 := by
        rw [show ({x p, x q} : Set E).toFinset = {x p, x q} by ext; simp]; exact Finset.card_le_two
      have h3 : Module.finrank ℝ E = 3 := by simp
      omega
    obtain ⟨n, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    exact ⟨n, h2, h1⟩
  rw [Submodule.mem_orthogonal'] at hn1
  have np := hn1 (x p) (Submodule.subset_span (by simp))
  have nq := hn1 (x q) (Submodule.subset_span (by simp))
  have pq := hpq.2
  let e : Fin 3 → E := ![(‖x p‖⁻¹ : ℝ) • x p, (‖x q‖⁻¹ : ℝ) • x q, (‖n‖⁻¹ : ℝ) • n]
  have he : Orthonormal ℝ e := by
    have u : ∀ v : E, v ≠ 0 → ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := fun v hv => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    have qp : ⟪x q, x p⟫_ℝ = 0 := by rw [real_inner_comm]; exact pq
    have pn : ⟪x p, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact np
    have qn : ⟪x q, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact nq
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp only [e, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        apply u <;> first | exact hK.ne_zero _ | exact hn0
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simp [e, real_inner_smul_left, real_inner_smul_right, pq, qp, np, nq, pn, qn]
  have h1 := twelve_system hS hK he
  set I : Finset V := {v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0}
  set H : Finset V := {v | v ≠ p ∧ v ≠ q ∧ ∃ r s : ℝ, x v = r • x p + s • x q}
  have mI : ∀ v ∈ I, ⟪x p, x v⟫_ℝ ≠ 0 ∧ ⟪x q, x v⟫_ℝ ≠ 0 ∧ ⟪n, x v⟫_ℝ ≠ 0 := by
    intro v hv
    have h := (Finset.mem_filter.1 hv).2
    refine ⟨fun h0 => h 0 ?_, fun h0 => h 1 ?_, fun h0 => h 2 ?_⟩ <;>
      simp [e, real_inner_smul_left, h0]
  have d1 : Disjoint ((orthGraph x).neighborFinset p) ((orthGraph x).neighborFinset q) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact hn ⟨v, by simpa using h1, by simpa using h2⟩
  have d2 : Disjoint ((orthGraph x).neighborFinset p ∪ (orthGraph x).neighborFinset q) H := by
    rw [Finset.disjoint_left]; intro v h1 h2
    obtain ⟨vp, vq, r, s, h⟩ := (Finset.mem_filter.1 h2).2
    have qp : ⟪x q, x p⟫_ℝ = 0 := by rw [real_inner_comm]; exact pq
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at h1
    rcases h1 with h1 | h1
    · have h3 := h1.2
      rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right, pq, mul_zero, add_zero] at h3
      have : r = 0 := (mul_eq_zero.1 h3).resolve_right (by simpa using hK.ne_zero p)
      exact hK.not_parallel q v (Ne.symm vq) s (by rw [h, this]; simp)
    · have h3 := h1.2
      rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right, qp, mul_zero, zero_add] at h3
      have : s = 0 := (mul_eq_zero.1 h3).resolve_right (by simpa using hK.ne_zero q)
      exact hK.not_parallel p v (Ne.symm vp) r (by rw [h, this]; simp)
  have d3 : Disjoint ((orthGraph x).neighborFinset p ∪ (orthGraph x).neighborFinset q ∪ H) I := by
    rw [Finset.disjoint_left]; intro v h1 h2
    obtain ⟨a, b, c⟩ := mI v h2
    rw [Finset.mem_union, Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at h1
    rcases h1 with (h1 | h1) | h1
    · exact a h1.2
    · exact b h1.2
    · obtain ⟨-, -, r, s, h⟩ := (Finset.mem_filter.1 h1).2
      exact c (by rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right, np, nq]; simp)
  have := Finset.card_le_univ ((orthGraph x).neighborFinset p ∪ (orthGraph x).neighborFinset q ∪ H ∪ I)
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at this
  omega

end TwelveInterior
