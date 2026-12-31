import TwelveEquality.Arrange

/-!
# From the finite search to the theorem and its consequences (math-model 047b)
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior FrameForest

namespace TwelveEquality

lemma coords_signed {e e' : Fin 3 → E} {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℝ} (h : ∀ i, e' i = ε i • e (σ i))
    (v : E) (i : Fin 3) : coords e' v i = ε i * coords e v (σ i) := by
  simp [coords, h, real_inner_smul_left]

lemma SignedPerm.orthonormal {e e' : Fin 3 → E} (h : SignedPerm e e') (he : Orthonormal ℝ e) : Orthonormal ℝ e' := by
  obtain ⟨σ, ε, h1, h2⟩ := h
  constructor
  · intro i; rw [h2, norm_smul, he.1]; rcases h1 i with a | a <;> simp [a]
  · intro i j hij
    rw [h2, h2, real_inner_smul_left, real_inner_smul_right, he.2 (fun h => hij (σ.injective h))]; simp

lemma SignedPerm.interior {e e' : Fin 3 → E} (h : SignedPerm e e') (v : E) :
    (∀ i, coords e v i ≠ 0) ↔ ∀ i, coords e' v i ≠ 0 := by
  obtain ⟨σ, ε, h1, h2⟩ := h
  have hε : ∀ i, ε i ≠ 0 := fun i => by rcases h1 i with a | a <;> simp [a]
  constructor
  · intro h i; rw [coords_signed h2]; exact mul_ne_zero (hε i) (h _)
  · intro h i hi; refine h (σ.symm i) ?_; rw [coords_signed h2]; simp [hi]

/-- **The theorem from the search**, general form. -/
theorem copy_of_search (hS : Search) {V : Type*} {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T)
    (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) (R : Finset E) (hc : R.card ≤ 12)
    (hR : ∀ v, Interior ℝ e (x v) → ∃ r ∈ R, ∃ c : ℝ, x v = c • r) :
    ∃ e', SignedPerm e e' ∧ ∃ L, (L = ck31 ∨ L = peres33) ∧ HasCopy x T e' L ∧
      ∀ v, Interior ℝ e (x v) → ∃ z ∈ L, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e' z := by
  obtain ⟨n₀, n₁, n₂, n₃, h1, h2, h3, h4, f, hf, hs, p, hp, cover⟩ := world_of hT hK he R hR hc
  obtain ⟨L, hL, σ, ε, hε, h⟩ := hS n₀ n₁ n₂ n₃ h1 h2 h3 h4 p hp
  let g : Fin 3 → E := fun i => ε i • f (σ i)
  have hfg : SignedPerm f g := ⟨σ, ε, hε, fun _ => rfl⟩
  have hg := hfg.orthonormal hf
  have named : ∀ v, (∀ i, coords g (x v) i ≠ 0) → Named L (coords g (x v)) := by
    intro v hv
    obtain ⟨k, hk, c, hc, e1⟩ := cover v ((hfg.interior _).2 hv)
    obtain ⟨z, hz, d, hd, e2⟩ := h k hk
    refine ⟨z, hz, c * d, mul_ne_zero hc hd, ?_⟩
    ext i
    rw [coords_signed (fun _ => rfl) (x v) i, e1]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * e2 i
  have good : ∀ c ∈ L, ∃ S, (∀ r ∈ S, r ∈ L) ∧ Good L c S := by
    rcases hL with rfl | rfl
    exacts [ck_good, peres_good]
  refine ⟨g, hs.trans hfg, L, hL, has_copy good hT hK hg fun t _ v _ hv => named v hv, fun v hv => ?_⟩
  obtain ⟨z, hz, c, hc, e1⟩ := named v (((hs.trans hfg).interior _).1 hv)
  refine ⟨z, hz, c, hc, eq_of_coords hg ?_⟩
  rw [e1, ← coords_place hg z]; ext i; simp [coords, inner_smul_right]

/-! ### Counting -/

/-- Two rays with a nonzero `2 × 2` minor are not parallel. -/
def minors (z w : Ray) : Bool :=
  let d := fun i j => !isZ (addN (mulN (z.at i) (w.at j)) (mulN (-1, 0) (mulN (z.at j) (w.at i))))
  d 0 1 || d 0 2 || d 1 2

lemma minors_ne {z w : Ray} (h : minors z w = true) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : a • ray z ≠ b • ray w := by
  intro h1
  have key : ∀ i j, isZ (addN (mulN (z.at i) (w.at j)) (mulN (-1, 0) (mulN (z.at j) (w.at i)))) = true := by
    intro i j
    rw [← num_zero, num_add, num_mul, num_mul, num_mul, ← ray_at, ← ray_at, ← ray_at, ← ray_at]
    have e1 := congrFun h1 i; have e2 := congrFun h1 j
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    have : num (-1, 0) = -1 := by simp [num]
    rw [this]
    have k : (a * b) * (ray z i * ray w j + -1 * (ray z j * ray w i)) = 0 := by
      linear_combination (b * ray w j) * e1 - (b * ray w i) * e2
    exact (mul_eq_zero.1 k).resolve_left (mul_ne_zero ha hb)
  simp [minors, key] at h

/-- All pairs of the list. -/
def distinct (L : List Ray) : Bool :=
  (List.range L.length).all fun i => (List.range i).all fun j => minors (L.getD i ((0, 0), (0, 0), (0, 0))) (L.getD j ((0, 0), (0, 0), (0, 0)))

lemma ck_distinct : distinct ck31 = true := by decide +kernel
lemma peres_distinct : distinct peres33 = true := by decide +kernel
lemma ck_length : ck31.length = 31 := by decide +kernel
lemma peres_length : peres33.length = 33 := by decide +kernel

/-- A copy of a list of different rays has at least as many rays. -/
lemma card_of_copy {V : Type*} [Fintype V] {x : V → E} {T : Finset (Finset V)} {e : Fin 3 → E}
    (he : Orthonormal ℝ e) {L : List Ray} (hL : distinct L = true) (h : HasCopy x T e L) :
    L.length ≤ Fintype.card V := by
  have h' : ∀ i : Fin L.length, ∃ v, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e L[i] := fun i => by
    obtain ⟨_, _, v, _, h⟩ := h L[i] (List.getElem_mem _); exact ⟨v, h⟩
  choose g c hc hg using h'
  have key : ∀ i j : Fin L.length, (j : ℕ) < i → g i ≠ g j := by
    intro i j hij hh
    simp only [distinct, List.all_eq_true, List.mem_range] at hL
    have m := hL i i.2 j hij
    rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at m
    refine minors_ne m (hc i) (hc j) ?_
    have e1 := congrArg (coords e) (hg i)
    have e2 := congrArg (coords e) (hg j)
    rw [hh] at e1
    have sm : ∀ (a : ℝ) (z : Ray), coords e (a • place e z) = a • ray z := fun a z => by
      rw [← coords_place he z]; ext l; simp [coords, inner_smul_right]
    rw [sm] at e1 e2
    exact e1.symm.trans e2
  have inj : Function.Injective g := by
    intro i j hh
    rcases lt_trichotomy (i : ℕ) j with h1 | h1 | h1
    · exact absurd hh.symm (key j i h1)
    · exact Fin.ext h1
    · exact absurd hh (key i j h1)
  simpa using Fintype.card_le_of_injective g inj

variable {V : Type} [Fintype V] {x : V → E}

open Classical in
/-- **At least thirteen** interior rays if the system has at most 30 rays. -/
theorem thirteen_system (hS : Search) (hK : IsKS x) (hn : Fintype.card V ≤ 30) {e : Fin 3 → E}
    (he : Orthonormal ℝ e) : 13 ≤ ({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).card := by
  by_contra hc
  obtain ⟨h1, h2⟩ := system hK
  obtain ⟨e', h3, L, hL, h4, -⟩ := copy_of_search hS h1 h2 he (({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).image x)
    (Finset.card_image_le.trans (by omega)) fun v hv =>
      ⟨x v, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩), 1, (one_smul _ _).symm⟩
  have he' := h3.orthonormal he
  rcases hL with rfl | rfl
  · have := card_of_copy he' ck_distinct h4; rw [ck_length] at this; omega
  · have := card_of_copy he' peres_distinct h4; rw [peres_length] at this; omega

open Classical in
/-- The degrees of a base and the interior rays: `deg x + deg y + deg z + m ≤ n + 3` if there are at least `m`
rays off the three planes. -/
theorem base_of_interior (hK : IsKS x) {m : ℕ}
    (hm : ∀ e : Fin 3 → E, Orthonormal ℝ e → m ≤ ({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).card)
    {b : Fin 3 → V} (hb : IsFrame (orthGraph x) b) :
    (orthGraph x).degree (b 0) + (orthGraph x).degree (b 1) + (orthGraph x).degree (b 2) + m ≤
      Fintype.card V + 3 := by
  have hx : BowTies.IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩
  have h1 := hm _ (axes_orthonormal hx hb)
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
theorem pair_of_interior (hK : IsKS x) {m : ℕ}
    (hm : ∀ e : Fin 3 → E, Orthonormal ℝ e → m ≤ ({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).card) {p q : V} (hpq : (orthGraph x).Adj p q)
    (hn : ¬∃ w, (orthGraph x).Adj p w ∧ (orthGraph x).Adj q w) :
    (orthGraph x).degree p + (orthGraph x).degree q +
      ({v | v ≠ p ∧ v ≠ q ∧ ∃ r s : ℝ, x v = r • x p + s • x q} : Finset V).card + m ≤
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
  have h1 := hm e he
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

open Classical in
/-- **Sum over any set of bases**: `r(v)` = number of the bases in `T` that contain `v`. -/
theorem sum_of_interior (hK : IsKS x) {m : ℕ}
    (hm : ∀ e : Fin 3 → E, Orthonormal ℝ e → m ≤ ({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).card)
    (T : Finset (Finset V)) (hT : T ⊆ (orthGraph x).cliqueFinset 3) :
    ∑ v, (T.filter fun t => v ∈ t).card * (orthGraph x).degree v + m * T.card ≤ (Fintype.card V + 3) * T.card := by
  have h1 : ∑ v, (T.filter fun t => v ∈ t).card * (orthGraph x).degree v = ∑ t ∈ T, ∑ v ∈ t, (orthGraph x).degree v := by
    simp only [Finset.card_filter, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∀ t ∈ T, ∑ v ∈ t, (orthGraph x).degree v + m ≤ Fintype.card V + 3 := by
    intro t ht
    have h := SimpleGraph.mem_cliqueFinset_iff.1 (hT ht)
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
    have : (orthGraph x).degree a + (orthGraph x).degree b + (orthGraph x).degree c + m ≤ Fintype.card V + 3 :=
      base_of_interior hK hm (b := ![a, b, c]) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [ab, ac, bc, ab.symm, ac.symm, bc.symm])
    rw [Finset.sum_insert (by simp [ab.ne, ac.ne]), Finset.sum_insert (by simp [bc.ne]), Finset.sum_singleton]
    omega
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h3
  rw [h1]; linarith

end TwelveEquality
