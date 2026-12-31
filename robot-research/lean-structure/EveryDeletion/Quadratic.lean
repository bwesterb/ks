import EveryDeletion.Generate
import SignField.Main
import IslandField.Completions

/-! # Section 2: equation (1), at most two choices for `v`, at most two completions -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs SignField AnyDeletion FourAngles RealEmbeddings

namespace EveryDeletion

variable {V : Type} {x : V → E} {S : Set V} {v y z a b d : V}

section
variable (hx : IsKS x) (hB : Blocked x S v y z a b d)
include hx hB

omit hx in
theorem Blocked.mem : a ∈ blockers (orthGraph x) S v ∧ b ∈ blockers (orthGraph x) S y ∧ d ∈ blockers (orthGraph x) S z :=
  ⟨(hB.first a).2 rfl, (hB.second b).2 rfl, (hB.third d).2 rfl⟩

/-- **The three blockers are distinct**: a common blocker of two axes would be the third axis. -/
theorem Blocked.distinct : a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  have sq := square_of_ks hx
  obtain ⟨ha, hb, hd⟩ := hB.mem
  obtain ⟨h1, h2, h3⟩ := hB.base
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · subst e; exact hB.out.2.2 (apex sq h1 h2.symm h3.symm ha.2.symm hb.2.symm ▸ ha.1)
  · subst e; exact hB.out.2.1 (apex sq h2 h1.symm h3 ha.2.symm hd.2.symm ▸ ha.1)
  · subst e; exact hB.out.1 (apex sq h3 h1 h2 hb.2.symm hd.2.symm ▸ hb.1)

/-- **Equation (1)**: `v` is at a right angle to `a`, and `(v·b)(v·d) − (b·d)(v·v) = 0`. -/
theorem Blocked.equation : ⟪x a, x v⟫_ℝ = 0 ∧ con (x b) (x d) (x v) = 0 := by
  obtain ⟨ha, hb, hd⟩ := hB.mem
  obtain ⟨h1, h2, h3⟩ := hB.base
  refine ⟨ha.2.symm.2, con_of_base (f := ![x v, x y, x z]) (fun i => ?_) (fun i j ij => ?_) hb.2.symm.2 hd.2.symm.2⟩
  · fin_cases i <;> exact hx.ne_zero _
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | skip
    exacts [h1.2, h2.2, h1.symm.2, h3.2, h2.symm.2, h3.symm.2]

/-- `C·D ≠ 0`. -/
theorem Blocked.oblique (hS : ∀ s ∈ S, ∀ t ∈ S, ¬(orthGraph x).Adj s t) : ⟪x b, x d⟫_ℝ ≠ 0 :=
  (selection_of_indep hx hS).oblique _ hB.mem.2.1.1 _ hB.mem.2.2.1

end

theorem con_factors (C D p : E) (r s : ℝ) : con (r • C) (s • D) p = r * s * con C D p := by
  simp only [con, real_inner_smul_left, real_inner_smul_right]; ring

theorem pol_factors (C D p q : E) (r s : ℝ) : pol (r • C) (s • D) p q = r * s * pol C D p q := by
  simp only [pol, real_inner_smul_left, real_inner_smul_right]; ring

/-- **The quadratic is not zero** at the common perpendicular `w` of `A` and `C`: its value is `−(C·D)(w·w)`. -/
theorem con_perp {C D w : E} (h : ⟪C, w⟫_ℝ = 0) : con C D w = -(⟪C, D⟫_ℝ * ⟪w, w⟫_ℝ) := by rw [con, h]; ring

theorem indep_different {e e' : E} (h : Indep e e') : e ≠ 0 ∧ Different e e' :=
  ⟨by rintro rfl; exact one_ne_zero (h 1 0 (by simp)).1, fun r k => one_ne_zero (h r (-1) (by rw [k]; simp) |>.2 |> neg_eq_zero.1)⟩

theorem different_indep {e e' : E} (e0 : e ≠ 0) (h : Different e e') : Indep e e' := fun s t k => by
  have t0 : t = 0 := by
    by_contra t0
    refine h (-(t⁻¹ * s)) ?_
    have := congrArg (fun w => t⁻¹ • w) k
    simp only [smul_add, smul_smul, inv_mul_cancel₀ t0, one_smul, smul_zero] at this
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
  subst t0
  rw [zero_smul, add_zero] at k
  exact ⟨(smul_eq_zero.1 k).resolve_right e0, rfl⟩

/-- **At most two directions satisfy (1)**: of three nonzero vectors of a plane `A⊥` on which (1) holds, two are on one line. -/
theorem two_roots {A C D : E} (A0 : A ≠ 0) (hc : ⟪C, D⟫_ℝ ≠ 0) {p : Fin 3 → E} (p0 : ∀ i, p i ≠ 0) (hA : ∀ i, ⟪A, p i⟫_ℝ = 0) (h : ∀ i, con C D (p i) = 0) :
    ∃ k l, k ≠ l ∧ ∃ r : ℝ, r ≠ 0 ∧ p l = r • p k := by
  have nz : ∀ {k l : Fin 3} {r : ℝ}, p l = r • p k → r ≠ 0 := fun {k l r} e r0 => p0 l (by rw [e, r0, zero_smul])
  by_cases k : Different (p 0) (p 1)
  · obtain ⟨s, t, e⟩ := span_plane A0 (hA 0) (hA 1) (different_indep (p0 0) k) (hA 2)
    have q := h 2
    rw [e, con_comb, h 0, h 1] at q
    have pn : pol C D (p 0) (p 1) ≠ 0 := fun k' => no_line hc (p0 0) k (h 0) (h 1) k'
    have st : s * t = 0 := (mul_eq_zero.1 (by linear_combination q / 2 : s * t * pol C D (p 0) (p 1) = 0)).resolve_right pn
    rcases mul_eq_zero.1 st with rfl | rfl
    · rw [zero_smul, zero_add] at e; exact ⟨1, 2, by decide, t, nz e, e⟩
    · rw [zero_smul, add_zero] at e; exact ⟨0, 2, by decide, s, nz e, e⟩
  · unfold Different at k; push Not at k
    obtain ⟨r, e⟩ := k
    exact ⟨0, 1, by decide, r, nz e, e⟩

/-! ### Completions -/

section
variable {y' : V → E}

theorem SameRays.refl (x : V → E) : SameRays x x := fun _ => ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem SameRays.symm {x y : V → E} (h : SameRays x y) : SameRays y x := fun v => by
  obtain ⟨r, r0, e⟩ := h v
  exact ⟨r⁻¹, inv_ne_zero r0, by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul]⟩

theorem SameRays.trans {x y z : V → E} (h : SameRays x y) (h' : SameRays y z) : SameRays x z := fun v => by
  obtain ⟨r, r0, e⟩ := h v
  obtain ⟨s, s0, e'⟩ := h' v
  exact ⟨s * r, mul_ne_zero s0 r0, by rw [e', e, smul_smul]⟩

theorem SameRays.cosSq {x y : V → E} (h : SameRays x y) (v w : V) : CosineField.cosSq (y v) (y w) = CosineField.cosSq (x v) (x w) := by
  obtain ⟨r, r0, e⟩ := h v
  obtain ⟨s, s0, e'⟩ := h w
  rw [e, e', smul_cosSq r0 s0]

theorem Completion.self (hx : IsKS x) : Completion x S x := ⟨SameGraph.refl hx, fun _ _ => ⟨1, one_ne_zero, (one_smul _ _).symm⟩⟩

theorem ray_trans {p q r : E} (h : ∃ s : ℝ, s ≠ 0 ∧ q = s • p) (h' : ∃ s : ℝ, s ≠ 0 ∧ r = s • p) : ∃ s : ℝ, s ≠ 0 ∧ r = s • q := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨t * s⁻¹, mul_ne_zero t0 (inv_ne_zero s0), by rw [smul_smul, inv_mul_cancel_right₀ s0]⟩

/-- **Generation is deterministic**: two completions with the same ray `v` are the same. -/
theorem same_of_v (hx : IsKS x) (hr : reached x (insert v S) = Set.univ) {y y' : V → E} (h : Completion x S y) (h' : Completion x S y') (hv : ∃ r : ℝ, r ≠ 0 ∧ y' v = r • y v) : SameRays y y' := by
  have G : orthGraph y = orthGraph x := h.graph.graph
  have ry : reached y (insert v S) = Set.univ := by
    refine Set.eq_univ_of_univ_subset (hr ▸ reached_least (fun w hw => .start w hw) fun w p hp q hq pq h1 h2 => .perp w p q hp hq pq (G ▸ h1) (G ▸ h2))
  intro w
  refine IslandField.agree (h.graph.isKS hx) (h'.graph.isKS hx) (h'.graph.graph.trans G.symm) (Y := insert v S) ?_ w (ry ▸ Set.mem_univ w)
  rintro u (rfl | hu)
  · exact hv
  · exact ray_trans (h.fixed u hu) (h'.fixed u hu)

/-- **`S` generates: only one completion.** -/
theorem one_completion (hx : IsKS x) (hr : reached x S = Set.univ) {y : V → E} (h : Completion x S y) : SameRays x y := fun w =>
  IslandField.agree hx (h.graph.isKS hx) h.graph.graph (Y := S) h.fixed w (hr ▸ Set.mem_univ w)

theorem Blocked.of_completion {S : Set V} {v y z a b d : V} (hB : Blocked x S v y z a b d) (h : Completion x S y') : Blocked y' S v y z a b d := by
  have G : orthGraph y' = orthGraph x := h.graph.graph
  exact ⟨G ▸ hB.base, hB.out, G ▸ hB.first, G ▸ hB.second, G ▸ hB.third⟩

/-- In every completion `v` satisfies equation (1) of the given rays `a, b, d`. -/
theorem Blocked.root (hx : IsKS x) {S : Set V} {v y z a b d : V} (hB : Blocked x S v y z a b d) (h : Completion x S y') : ⟪x a, y' v⟫_ℝ = 0 ∧ con (x b) (x d) (y' v) = 0 := by
  obtain ⟨h1, h2⟩ := (hB.of_completion h).equation (h.graph.isKS hx)
  obtain ⟨ha, hb, hd⟩ := hB.mem
  obtain ⟨r, r0, ea⟩ := h.fixed a ha.1
  obtain ⟨s, s0, eb⟩ := h.fixed b hb.1
  obtain ⟨t, t0, ed⟩ := h.fixed d hd.1
  rw [ea, real_inner_smul_left] at h1
  rw [eb, ed, con_factors] at h2
  exact ⟨(mul_eq_zero.1 h1).resolve_left r0, (mul_eq_zero.1 h2).resolve_left (mul_ne_zero s0 t0)⟩

/-- **At most two labelled completions with the rays of `S` fixed**: of any three, two are the same. -/
theorem two_completions (hx : IsKS x) (hd : DeletionColouring (orthGraph x) S v) (hr : reached x (insert v S) = Set.univ) {y : Fin 3 → V → E} (h : ∀ k, Completion x S (y k)) :
    ∃ k l, k ≠ l ∧ SameRays (y k) (y l) := by
  by_cases hn : reached x S = Set.univ
  · exact ⟨0, 1, by decide, (one_completion hx hn (h 0)).symm.trans (one_completion hx hn (h 1))⟩
  obtain ⟨m, m', a, b, d, hB⟩ := exists_blocked hx hd hr hn
  obtain ⟨k, l, kl, e⟩ := two_roots (hx.ne_zero a) (hB.oblique hx hd.indep) (p := fun k => y k v) (fun k => (h k).graph.ne_zero v) (fun k => (hB.root hx (h k)).1) fun k => (hB.root hx (h k)).2
  exact ⟨k, l, kl, same_of_v hx hr (h k) (h l) e⟩

end

end EveryDeletion
