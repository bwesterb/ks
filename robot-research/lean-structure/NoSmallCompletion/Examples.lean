import NoSmallCompletion.Stable

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules NineTriples

namespace NoSmallCompletion

/-- **The hypotheses can be met**: the graph has a placement, with 26 rays, and the theorem applies to it. -/
theorem applies : ∃ x : Fin 26 → E, Cutting.IsRays x ∧ (∀ a b, G26.Adj a b → ⟪x a, x b⟫_ℝ = 0) ∧ ∃ c, Cutting.IsColouring x Set.univ c := by
  obtain ⟨v, hv⟩ := rootR
  have e := Case.exact goodR hv
  have r : Cutting.IsRays (caseR.ray v) := ⟨e.ne_zero, e.not_parallel⟩
  exact ⟨_, r, fun a b => (e.orth a b).2, colourable r id Function.injective_id (fun a b => (e.orth a b).2) (by simp)⟩

/-- Every colouring of a set that contains the graph is 0 on `X`. -/
theorem X_zero {V : Type} {x : V → E} {c : Set V} (h : Col x c) (f : Fin 26 → V) (hf : ∀ a b, G26.Adj a b → ⟪x (f a), x (f b)⟫_ℝ = 0) : f X ∉ c := by
  refine never_one (c := {a | f a ∈ c}) ⟨fun a ha b hb k => h.1 _ ha _ hb (hf a b k), fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := triangles.2.1 t ht
  exact h.2 _ _ _ (hf _ _ h1) (hf _ _ h2) (hf _ _ h3)

/-- **The bound on the number of rays cannot be dropped**: three copies of the graph, turned so that the three rays `X` form a base, are a Kochen-Specker system.  It has at most
78 rays; what the least number is, is not decided here (at least 32 by `not_ks`). -/
theorem seventy_eight : ∃ (V : Type) (_ : Fintype V) (x : V → E) (f : Fin 26 → V), Fintype.card V ≤ 78 ∧ IsKS x ∧ Function.Injective f ∧
    ∀ a b, G26.Adj a b → ⟪x (f a), x (f b)⟫_ℝ = 0 := by
  obtain ⟨v, hv⟩ := rootR
  have e := Case.exact goodR hv
  let g : Fin 3 → E ≃ₗᵢ[ℝ] E := fun k => LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight k)
  let z : Fin 3 × Fin 26 → E := fun p => g p.1 (caseR.ray v p.2)
  have nz : ∀ p, z p ≠ 0 := fun p k => e.ne_zero p.2 (by simpa [z] using k)
  obtain ⟨V, _, x, s, cV, hx, -, hs⟩ := merge z nz
  have o : ∀ k a b, G26.Adj a b → ⟪x (s (k, a)), x (s (k, b))⟫_ℝ = 0 := fun k a b h =>
    ((hs (k, a)).orth (hs (k, b))).1 (by simp only [z]; rw [LinearIsometryEquiv.inner_map_map]; exact (e.orth a b).2 h)
  have X0 : caseR.ray v X 0 = 0 ∧ caseR.ray v X 1 = 0 := by
    have : (caseR.entry X 0) = ⟨0, 0, 0, 0, 0⟩ ∧ (caseR.entry X 1) = ⟨0, 0, 0, 0, 0⟩ := by decide +kernel
    constructor <;> simp [Case.ray, this.1, this.2, Quint.val]
  have base : ∀ k l : Fin 3, k ≠ l → ⟪x (s (k, X)), x (s (l, X))⟫_ℝ = 0 := by
    intro k l n
    refine ((hs (k, X)).orth (hs (l, X))).1 ?_
    have c : ∀ (k i : Fin 3), z (k, X) i = caseR.ray v X (i - k) := fun k i => by
      simp [z, g, LinearIsometryEquiv.piLpCongrLeft_apply, sub_eq_add_neg]
    rw [ip_coord]; simp only [c]
    fin_cases k <;> fin_cases l <;> first | exact (n rfl).elim | simp [X0.1, X0.2, show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) - 2 = 1 from rfl, show (1 : Fin 3) - 2 = 2 from rfl, show (2 : Fin 3) - 1 = 1 from rfl]
  refine ⟨V, inferInstance, x, fun a => s (0, a), by simpa using cV, ⟨hx.ne_zero, hx.not_parallel, ?_⟩, fun a b k => ?_, o 0⟩
  · intro c hc
    by_contra n
    push Not at n
    have ne : ∀ {u w : V}, ⟪x u, x w⟫_ℝ = 0 → u ≠ w := fun h k => by rw [k] at h; exact hx.ne_zero _ (inner_self_eq_zero.1 h)
    have C : Col x c := by
      refine ⟨fun i hi j hj k => hc i hi j hj (ne k) k, fun i j k a b d => ?_⟩
      by_contra m
      push Not at m
      exact m.2.2 (n i j k (ne a) (ne b) (ne d) a b d m.1 m.2.1)
    have f0 := fun k => X_zero C (fun a => s (k, a)) (o k)
    rcases C.2 _ _ _ (base 0 1 (by decide)) (base 0 2 (by decide)) (base 1 2 (by decide)) with h | h | h
    exacts [f0 0 h, f0 1 h, f0 2 h]
  · by_contra m
    have q := hs (0, b)
    have k' : s (0, a) = s (0, b) := k
    rw [← k'] at q
    obtain ⟨r, -, h⟩ := q.trans (hs (0, a)).symm
    refine e.not_parallel a b m r ((g 0).injective ?_)
    rw [map_smul]; exact h

end NoSmallCompletion
