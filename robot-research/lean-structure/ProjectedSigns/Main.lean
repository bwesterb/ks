import ProjectedSigns.Sound
import ProjectedSigns.QuadrantSigns
import ProjectedSigns.Eleven

/-!
# Signs of projected directions: main theorems (math-model 056ap and 057zd)

* The rules, for any vectors: `walk_identity`, `walk_sign` (formula (2)), `blockers` (rule (1)), `triangle`, `quarter_opposite`, `quarter_same`,
  `four_directions`, `three_neighbours`, the initial signs `initial_active`, `initial_horizontal`, `full_positive`, `IsPair.positive`,
  `contact_opposite`, `short_positive` (`Rules.lean`, `Signs.lean`); `perturbation` and the rules for perturbed directions (`Perturb.lean`);
  the signs read from quadrants (`order_signs`).
* The checker: `check_sound`; here for a system of rays: `system_not_refuted`.
* The order of five untouched bases: `five_order`; eleven bases: `eleven_bases_four`, from the hypothesis `LocalConclusion`.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches

namespace ProjectedSigns

/-! ### From a system of rays to slots -/

/-- The partner in a binary context is unique: two binary contexts with a common ray are equal. -/
theorem partner_unique {p t s s' : E} (h : IsPair p t s) (h' : IsPair p t s') : ∃ r : ℝ, s' = r • s := by
  by_contra! c
  exact blocker_ne h h'.orth c h'.span

variable {V : Type} {x : V → E}

/-- The vector of the ray `u` that is turned towards the pole. -/
noncomputable def up (x : V → E) (p : E) (u : V) : E := QuadrantSwitches.side p (x u) • x u

/-- **A list of slots taken from a system**: `s a` is the ray in slot `a`; full contexts are orthogonal triples of active rays, a binary
context is what a horizontal ray of space `h` leaves of an orthogonal triple, contacts are right angles, and slots called different are different
rays.  Rays may stand in several slots; not every right angle has to be listed. -/
structure FromSystem (x : V → E) (p : E) (S : Slots) (s : ℕ → V) : Prop where
  active : ∀ a < S.n, ⟪p, x (s a)⟫_ℝ ≠ 0
  bounds : S.ok = true
  full : ∀ q ∈ S.full, Orth x (s q.1) (s q.2.1) ∧ Orth x (s q.1) (s q.2.2) ∧ Orth x (s q.2.1) (s q.2.2)
  pairs : ∀ q ∈ S.pairs, Orth x (s q.1) (s q.2) ∧ ∃ h : E, h ≠ 0 ∧ ⟪p, h⟫_ℝ = 0 ∧ ⟪h, x (s q.1)⟫_ℝ = 0 ∧ ⟪h, x (s q.2)⟫_ℝ = 0
  contacts : ∀ q ∈ S.contacts, Orth x (s q.1) (s q.2)
  different : ∀ q ∈ S.different, s q.1 ≠ s q.2
  sides : ∀ c ∈ S.sides, ∃ l ∈ c, OnSide p (fun a => up x p (s a)) l

theorem FromSystem.realises (hx : IsRays x) {p : E} {S : Slots} {s : ℕ → V} (F : FromSystem x p S s) :
    Realises S p (fun a => up x p (s a)) := by
  have h : ∀ a < S.n, 0 < ⟪p, up x p (s a)⟫_ℝ := fun a ha => by
    unfold up; rw [real_inner_smul_right]; exact side_pos (F.active a ha)
  have o : ∀ {u w}, Orth x u w → ⟪up x p u, up x p w⟫_ℝ = 0 := fun {u w} k => by
    unfold up; rw [real_inner_smul_left, real_inner_smul_right, show ⟪x u, x w⟫_ℝ = 0 from k, mul_zero, mul_zero]
  have b := F.bounds
  unfold Slots.ok at b
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at b
  refine ⟨h, fun q hq => ⟨o (F.full q hq).1, o (F.full q hq).2.1, o (F.full q hq).2.2⟩, fun q hq => ?_, fun q hq => o (F.contacts q hq),
    fun q hq r e => ?_, F.sides⟩
  · obtain ⟨k, n, n0, pn, n1, n2⟩ := F.pairs q hq
    have b := b.1.1.1.2 q hq
    refine IsPair.of_base n0 pn ?_ ?_ (o k) (h _ b.1) (h _ b.2) <;> unfold up <;> rw [real_inner_smul_right]
    · rw [n1, mul_zero]
    · rw [n2, mul_zero]
  · unfold up at e
    have n := side_ne p (x (s q.2))
    refine hx.not_parallel _ _ (F.different q hq) ((QuadrantSwitches.side p (x (s q.2)))⁻¹ * (r * QuadrantSwitches.side p (x (s q.1)))) ?_
    rw [mul_smul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ n, one_smul]

/-- **No certificate refutes a list of slots that comes from real rays**, whatever the system and the pole. -/
theorem system_not_refuted (hx : IsRays x) {p : E} {S : Slots} {s : ℕ → V} (F : FromSystem x p S s) (c : Cert) : check S c = false := by
  by_contra h
  exact check_sound (Bool.eq_true_of_not_eq_false h) _ _ (F.realises hx)

/-- **The example of 056ap, section 1**, for any number of blockers: `b` blocks `s` and is perpendicular to the partners `a'`, `c'` of two blockers
`a`, `c` of `t`.  Then `a` and `c` lie on one side of the plane of the pair.  So if this holds for all blockers of `t`, they are all on one side. -/
theorem same_side {p t s a a' b c c' : E} (h : IsPair p t s) (ha : IsPair p a a') (hc : IsPair p c c') (hb : 0 < ⟪p, b⟫_ℝ)
    (ta : ⟪t, a⟫_ℝ = 0) (tc : ⟪t, c⟫_ℝ = 0) (sb : ⟪s, b⟫_ℝ = 0) (ab : ⟪a', b⟫_ℝ = 0) (cb : ⟪c', b⟫_ℝ = 0) :
    SameSign (br p t a) (br p t c) := by
  have h1 := (blockers h ta sb).2
  have h2 := (blockers h tc sb).2
  rw [sign_pos (ha.symm.positive hb ab.le)] at h1
  rw [sign_pos (hc.symm.positive hb cb.le)] at h2
  unfold SameSign
  rw [← sign_mul, eq_comm, sign_eq_one_iff] at h1 h2
  have : 0 < (br p t a * br p t c) * br p t b ^ 2 := by have := mul_pos h1 h2; linarith
  exact pos_of_mul_pos_left this (sq_nonneg _)

section
open Classical

/-! ### Five untouched bases -/

/-- **The order of five untouched bases** (057zd, section 1), any system, any pole, any list of bases. -/
theorem five_order [Fintype V] {T : Finset (Finset V)} {p : E} {U W : V} (S : FiveSetting x T p U W) :
    ∃ s a b, ∃ e : Fin (15 - s) → V, FiveOrder x T p U W s a b e := S.order

/-- The same in the words of 057zd: `v` is a ray that cannot be zero, no two bases have a common ray. -/
theorem five_order_ray [Fintype V] {v U W : V} (hx : IsRays x) (D : ApartBases x) (hB : {v, U, W} ∈ allBases x) (vU : v ≠ U) (vW : v ≠ W)
    (eU : extra x U ≠ 0) (eW : extra x W ≠ 0) (h5 : (untouched x (allBases x) (x v)).card = 5) (hc : CannotBeZero x v) :
    ∃ s a b, ∃ e : Fin (15 - s) → V, FiveOrder x (allBases x) (x v) U W s a b e :=
  (fiveSetting hx D hB vU vW eU eW h5 hc).order

/-- **math-model 057zd**, from its search (`LocalConclusion`). -/
theorem eleven_bases_four [Fintype V] (L : LocalConclusion) (hK : IsKS x) (D : ApartBases x) (h11 : (allBases x).card = 11) :
    ∀ v, Covered x v → extra x v ≤ 4 ∧ 6 ≤ (Finset.filter (fun t => v ∉ t ∧ ∀ w ∈ t, ¬Orth x v w) (allBases x)).card := fun _ hv => by
  exact at_most_four L hK D h11 hv

end

end ProjectedSigns
