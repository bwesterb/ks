import SharedInteriors.Main
import PrescribedCuts.Main

/-!
# The application of the text: an extra pair with `k(X) + k(h) = T − 4` (056ax section 5)

`x` gives finitely many different rays without a colouring, `allBases x` are all their bases; `X ⊥ h` lie in no common
base, and `k(X) + k(h) + 4 = T`.  With axes `X`, `h` and their common perpendicular all hypotheses of
`shared_interiors` hold, and the four interior bases are exactly the bases that contain no neighbour of `X` or `h`
(and neither of the two): a condition on the graph of right angles, no signs.
-/

open scoped InnerProductSpace
open Classical TriangleRules AlternatingPaths

namespace SharedInteriors

variable {V : Type} [Fintype V] {x : V → E} {X h : V}

/-- The unit vector on the line of `v`. -/
noncomputable def dir (v : E) : E := ‖v‖⁻¹ • v

/-- Two unit vectors at a right angle can be completed to a frame. -/
theorem exists_third {a b : E} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) : ∃ c, IsFrame a b c := by
  have sa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, na]; norm_num
  have sb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nb]; norm_num
  refine ⟨!₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0], na, nb, ?_, ab, ?_, ?_⟩
  · have : ‖(!₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] : E)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq]
      rw [inner_eq] at sa sb ab
      simp
      linear_combination (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * sa + sb - (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * ab
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · rw [inner_eq]; simp; ring
  · rw [inner_eq]; simp; ring

/-- **The hypotheses of `shared_interiors` hold at such a pair**, and the interior bases are the ones without a neighbour
of `X` or `h`. -/
theorem extra_pair_hypotheses (hx : BowTies.IsRays x) (hu : TypeCosts.NoColours (orthGraph x) (QuadrantSwitches.allBases x))
    (o : BowTies.Orth x X h) (hn : ∀ t ∈ QuadrantSwitches.allBases x, ¬(X ∈ t ∧ h ∈ t))
    (hk : PrescribedCuts.beside x (QuadrantSwitches.allBases x) X + PrescribedCuts.beside x (QuadrantSwitches.allBases x) h + 4 =
      (QuadrantSwitches.allBases x).card) {c : E} (F : IsFrame (dir (x X)) (dir (x h)) c) :
    Realizes x (QuadrantSwitches.allBases x) ∧ VectorUncolourable x (QuadrantSwitches.allBases x) ∧
    (∀ t ∈ QuadrantSwitches.allBases x, ∃ v ∈ t, ¬OnAxis (dir (x X)) (dir (x h)) c (x v)) ∧
    (interiorBases x (QuadrantSwitches.allBases x) (dir (x X)) (dir (x h)) c).ncard = 4 ∧
    interiorBases x (QuadrantSwitches.allBases x) (dir (x X)) (dir (x h)) c =
      {t | t ∈ QuadrantSwitches.allBases x ∧ ∀ u ∈ t, ¬BowTies.Orth x X u ∧ ¬BowTies.Orth x h u} := by
  have hR : Realizes x (QuadrantSwitches.allBases x) := by
    intro t ht
    have ht := QuadrantSwitches.mem_allBases.1 ht
    exact ⟨ht.card_eq, fun v _ => hx.ne_zero v, fun v hv w hw vw => (ht.isClique hv hw vw).2⟩
  have hU : VectorUncolourable x (QuadrantSwitches.allBases x) := by
    intro c hc
    by_contra! k
    exact hu c ⟨fun u hu w hw a => hc u hu w hw a.1 a.2, k⟩
  have z : ∀ v w : V, ⟪x w, dir (x v)⟫_ℝ = 0 ↔ BowTies.Orth x v w := by
    intro v w
    have := inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero v))
    unfold dir BowTies.Orth
    rw [real_inner_smul_right, real_inner_comm]; simp [this]
  have hF : ∀ t ∈ QuadrantSwitches.allBases x, ∃ v ∈ t, ¬OnAxis (dir (x X)) (dir (x h)) c (x v) := by
    intro t ht
    by_contra! k
    obtain ⟨t3, -, ot⟩ := hR t ht
    -- a ray of `t` on the axis of `X` is `X`: otherwise all three rays lie at a right angle to it
    have key : ∀ (A : V) {a b c : E}, IsFrame a b c → a = dir (x A) →
        (∀ v ∈ t, (⟪x v, b⟫_ℝ = 0 ∧ ⟪x v, c⟫_ℝ = 0) ∨ ⟪x v, a⟫_ℝ = 0) → A ∈ t := by
      intro A a b c F ea k
      by_contra nA
      have all : ∀ v ∈ t, ⟪x v, a⟫_ℝ = 0 := by
        intro v hv
        refine (k v hv).resolve_left fun q => ?_
        have r := F.repr (x v)
        rw [q.1, q.2, zero_smul, zero_smul, add_zero, add_zero, ea, dir, smul_smul] at r
        exact hx.not_parallel A v (fun e => nA (e ▸ hv)) _ r
      obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 t3
      have s := sameLine_of_orth (z := a) (hx.ne_zero u) (hx.ne_zero v) (hx.ne_zero w) (ot u (by simp) v (by simp) uv)
        (ot u (by simp) w (by simp) uw) (ot v (by simp) w (by simp) vw)
        (by rw [real_inner_comm]; exact all u (by simp)) (by rw [real_inner_comm]; exact all v (by simp))
      have := s.orth (all w (by simp))
      rw [real_inner_self_eq_norm_sq, F.1] at this
      norm_num at this
    refine hn t ht ⟨key X F rfl fun v hv => ?_, key h (a := dir (x h)) (b := dir (x X)) (c := c) ?_ rfl fun v hv => ?_⟩
    · have := k v hv; unfold OnAxis at this; tauto
    · obtain ⟨n1, n2, n3, o1, o2, o3⟩ := F
      exact ⟨n2, n1, n3, by rw [real_inner_comm]; exact o1, o3, o2⟩
    · have := k v hv; unfold OnAxis at this; tauto
  obtain ⟨-, B, inj, hB, -⟩ := PrescribedCuts.extra_pair hx hu o hn hk
  have rB : Set.range B = {t | t ∈ QuadrantSwitches.allBases x ∧ ∀ u ∈ t, ¬BowTies.Orth x X u ∧ ¬BowTies.Orth x h u} := by
    ext t; exact hB t
  have cB : (Set.range B).ncard = 4 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  have fB : (Set.range B).Finite := Set.finite_range B
  have sub : interiorBases x (QuadrantSwitches.allBases x) (dir (x X)) (dir (x h)) c ⊆ Set.range B := by
    rw [rB]
    rintro t ⟨ht, hI⟩
    exact ⟨ht, fun u hu => ⟨fun q => (hI u hu).1 ((z X u).2 q), fun q => (hI u hu).2.1 ((z h u).2 q)⟩⟩
  obtain ⟨D, injD, hD⟩ := frameLemma x _ _ _ c hR hU F hF
  have ge : 4 ≤ (interiorBases x (QuadrantSwitches.allBases x) (dir (x X)) (dir (x h)) c).ncard := by
    have : (Set.range D).ncard = 4 := by rw [← Set.image_univ, Set.ncard_image_of_injective _ injD]; simp
    rw [← this]
    refine Set.ncard_le_ncard ?_ (fB.subset sub)
    rintro _ ⟨i, rfl⟩; exact ⟨(hD i).1, (hD i).2.1⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [cB]; exact ge) fB
  exact ⟨hR, hU, hF, by rw [eq, cB], by rw [eq, rB]⟩

/-- **At such an extra pair**: the four bases without a neighbour of `X` or `h` can be named `D 0, ..., D 3` so that the six
alternating paths of 056aw exist, and common rays of these four bases give the bounds of `shared_interiors`. -/
theorem extra_pair_shared (hx : BowTies.IsRays x) (hu : TypeCosts.NoColours (orthGraph x) (QuadrantSwitches.allBases x))
    (o : BowTies.Orth x X h) (hn : ∀ t ∈ QuadrantSwitches.allBases x, ¬(X ∈ t ∧ h ∈ t))
    (hk : PrescribedCuts.beside x (QuadrantSwitches.allBases x) X + PrescribedCuts.beside x (QuadrantSwitches.allBases x) h + 4 =
      (QuadrantSwitches.allBases x).card) :
    ∃ (c : E) (D : Fin 4 → Finset V) (p : Fin 4 → Fin 4 → V), IsFrame (dir (x X)) (dir (x h)) c ∧ Function.Injective D ∧
      (∀ t, (∃ i, D i = t) ↔ t ∈ QuadrantSwitches.allBases x ∧ ∀ u ∈ t, ¬BowTies.Orth x X u ∧ ¬BowTies.Orth x h u) ∧
      IsQuad x (dir (x X)) (dir (x h)) c p ∧ (∀ i v, v ∈ D i ↔ ∃ j, i ≠ j ∧ v = p i j) ∧
      (∀ i j, i ≠ j → (pairGraph x (dir (x X)) (dir (x h)) c i j).Reachable (p i j) (p j i)) ∧
      let L := len x (dir (x X)) (dir (x h)) c p
      (∀ i j v, i ≠ j → v ∈ D i → v ∈ D j → 5 ≤ L i j) ∧
      ((interGraph D).Connected → 22 ≤ ∑ e ∈ pairs, L e.1 e.2) ∧
      ((∃ i, ∀ j, i ≠ j → (interGraph D).Adj i j) → 24 ≤ ∑ e ∈ pairs, L e.1 e.2) ∧
      ((∃ v i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ v ∈ D i ∧ v ∈ D j ∧ v ∈ D k) → 24 ≤ ∑ e ∈ pairs, L e.1 e.2) := by
  have n : ∀ v : V, ‖dir (x v)‖ = 1 := fun v => norm_smul_inv_norm (𝕜 := ℝ) (hx.ne_zero v)
  obtain ⟨c, F⟩ := exists_third (n X) (n h) (by
    unfold dir; rw [real_inner_smul_left, real_inner_smul_right, show ⟪x X, x h⟫_ℝ = 0 from o]; simp)
  obtain ⟨h1, h2, h3, h4, h5⟩ := extra_pair_hypotheses hx hu o hn hk F
  obtain ⟨D, p, inj, range, H, -, mem, R, S⟩ := shared_interiors h1 h2 F h3 h4
  refine ⟨c, D, p, F, inj, fun t => ?_, H, mem, R, S⟩
  rw [← Set.mem_range, range, h5]; rfl

end SharedInteriors
