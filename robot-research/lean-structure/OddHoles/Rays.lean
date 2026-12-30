import OddHoles.Kempe
import BowTies.Space
import StarBases.Caps
import Turns.Statement

/-! # Rays: the weights `(p·v)²`, hitting sets, planes, disjoint holes, neighbourhoods (052, sections 1, 2 and 4) -/

open Classical TriangleRules StarBases
open scoped InnerProductSpace

namespace OddHoles
variable {V : Type} {x : V → E}

lemma cosSq_un (hx : BowTies.IsRays x) {p : E} (hp : p ≠ 0) (v : V) : cosSq x p v = ⟪un p, un (x v)⟫_ℝ ^ 2 := by
  have h1 := norm_ne_zero_iff.2 hp
  have h2 := norm_ne_zero_iff.2 (hx.ne_zero v)
  simp only [cosSq, un, real_inner_smul_left, real_inner_smul_right]
  field_simp

lemma cosSq_nonneg (p : E) (v : V) : 0 ≤ cosSq x p v := by unfold cosSq; positivity

lemma cosSq_zero {p : E} {v : V} (h : ⟪p, x v⟫_ℝ = 0) : cosSq x p v = 0 := by simp [cosSq, h]

lemma cosSq_pos (hx : BowTies.IsRays x) {p : E} (hp : p ≠ 0) {v : V} (h : ⟪p, x v⟫_ℝ ≠ 0) : 0 < cosSq x p v := by
  have h1 := norm_pos_iff.2 hp
  have h2 := norm_pos_iff.2 (hx.ne_zero v)
  unfold cosSq; positivity

/-- Two different rays have at most one common perpendicular. -/
theorem noFourCycle (hx : BowTies.IsRays x) : NoFourCycle (orthGraph x) := by
  intro a b hab c d ac bc ad bd
  by_contra hcd
  -- `a × b` in terms of the family: use the plane orthogonal to `c`
  have hc := hx.ne_zero c
  -- the part `u` of `b` orthogonal to `a`
  have ha := hx.ne_zero a
  have haa := inner_self_ne_zero (𝕜 := ℝ).2 ha
  set u : E := x b - (⟪x b, x a⟫_ℝ / ⟪x a, x a⟫_ℝ) • x a with hu
  have u0 : u ≠ 0 := sub_ne_zero.2 (hx.not_parallel a b hab _)
  have ua : ⟪x a, u⟫_ℝ = 0 := by
    rw [hu, inner_sub_right, real_inner_smul_right, real_inner_comm]; field_simp; ring
  have uc : ⟪u, x c⟫_ℝ = 0 := by rw [hu, inner_sub_left, real_inner_smul_left, ac.2, bc.2]; ring
  have ud : ⟪u, x d⟫_ℝ = 0 := by rw [hu, inner_sub_left, real_inner_smul_left, ad.2, bd.2]; ring
  obtain ⟨s, hs⟩ := BowTies.third (v := x d) ha u0 hc ua ac.2 uc (by rw [real_inner_comm]; exact ad.2) (by rw [real_inner_comm]; exact ud)
  exact hx.not_parallel c d hcd s hs

lemma un_frame {a b : V} (_ : BowTies.IsRays x) (h : (orthGraph x).Adj a b) : ⟪un (x a), un (x b)⟫_ℝ = 0 := inner_un h.2

lemma cosSq_pair (hx : BowTies.IsRays x) {p : E} (hp : p ≠ 0) {a b : V} (h : (orthGraph x).Adj a b) : cosSq x p a + cosSq x p b ≤ 1 := by
  rw [cosSq_un hx hp, cosSq_un hx hp]
  have := bessel_two (un (x a)) (un (x b)) (norm_un (hx.ne_zero a)) (norm_un (hx.ne_zero b)) (un_frame hx h) (un p)
  rwa [norm_un hp, one_pow] at this

lemma cosSq_base (hx : BowTies.IsRays x) {p : E} (hp : p ≠ 0) {t : Finset V} (h : (orthGraph x).IsNClique 3 t) : ∑ v ∈ t, cosSq x p v = 1 := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
  rw [Finset.sum_insert (by simp [ab.ne, ac.ne]), Finset.sum_insert (by simp [bc.ne]), Finset.sum_singleton]
  simp only [cosSq_un hx hp]
  have := norm_sq_frame (norm_un (hx.ne_zero a)) (norm_un (hx.ne_zero b)) (norm_un (hx.ne_zero c)) (un_frame hx ab) (un_frame hx ac) (un_frame hx bc) (un p) (un p)
  rw [real_inner_self_eq_norm_sq, norm_un hp] at this
  linarith

/-- The squared cosines with any direction are clique weights. -/
theorem cosWeights (hx : BowTies.IsRays x) {p : E} (hp : p ≠ 0) : CliqueWeights (orthGraph x) (cosSq x p) := by
  refine ⟨cosSq_nonneg p, fun K hK => ?_⟩
  rcases Nat.lt_or_ge K.card 4 with h | h
  · interval_cases e : K.card
    · rw [Finset.card_eq_zero.1 e]; simp
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 e
      rw [Finset.sum_singleton, cosSq_un hx hp]
      have := abs_real_inner_le_norm (un p) (un (x a))
      rw [norm_un hp, norm_un (hx.ne_zero a), mul_one] at this
      exact (sq_le_one_iff_abs_le_one _).2 this
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 e
      rw [Finset.sum_pair hab]
      exact cosSq_pair hx hp (hK (by simp) (by simp) hab)
    · exact (cosSq_base hx hp ⟨hK, e⟩).le
  · exfalso
    obtain ⟨K', h1, h2⟩ := Finset.exists_subset_card_eq h
    obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := Finset.card_eq_succ.1 h2 |> fun _ => Finset.card_eq_four.1 h2
    have A : ∀ v w, v ∈ ({a, b, c, d} : Finset V) → w ∈ ({a, b, c, d} : Finset V) → v ≠ w → (orthGraph x).Adj v w :=
      fun v w hv hw => hK (h1 hv) (h1 hw)
    exact cd (noFourCycle hx a b ab c d (A _ _ (by simp) (by simp) ac) (A _ _ (by simp) (by simp) bc) (A _ _ (by simp) (by simp) ad) (A _ _ (by simp) (by simp) bd))

variable [Fintype V]

/-- **Inequality (1) of 052 inside a part `W` of the rays.**  `F` a list of bases with all rays in `W` or orthogonal to `p`;
no independent subset of `W` meets every base of `F`; `S` meets every odd hole inside `W`. -/
theorem cost_within (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {F : Finset (Finset V)} (hF : Turns.Bases x F) {p : E} (hp : p ≠ 0)
    {W : Set V} (hW : ∀ t ∈ F, ∀ v ∈ t, v ∈ W ∨ ⟪p, x v⟫_ℝ = 0)
    (unc : ∀ A : Finset V, Indep (orthGraph x) A → ↑A ⊆ W → ∃ t ∈ F, ∀ v ∈ t, v ∉ A)
    (S : Finset V) (hS : ∀ C, IsOddHole (orthGraph x) C → ↑C ⊆ W → ∃ v ∈ C, v ∈ S) :
    1 ≤ ∑ v ∈ S, (mult F v : ℝ) * cosSq x p v := by
  let S' : Finset V := S ∪ Finset.univ.filter fun v => v ∉ W
  have h := cost (cosWeights hx hp) (F := F) (fun t ht => ⟨(hF t ht).isClique, cosSq_base hx hp (hF t ht)⟩) S'
    (hd _ (by
      intro C hC
      by_cases hCW : ↑C ⊆ W
      · obtain ⟨v, h1, h2⟩ := hS C hC hCW
        exact ⟨v, h1, fun h => h.1 (Finset.mem_union_left _ h2)⟩
      · obtain ⟨v, h1, h2⟩ := Set.not_subset.1 hCW
        exact ⟨v, h1, fun h => h.1 (Finset.mem_union_right _ (by simpa using h2))⟩))
    (fun A hA h => unc A hA fun v hv => by
      by_contra hn
      exact (h v hv).1 (Finset.mem_union_right _ (by simpa using hn)))
  refine h.trans (le_of_eq ?_)
  symm
  refine Finset.sum_subset Finset.subset_union_left fun v hv hn => ?_
  have hvW : v ∉ W := by simpa [S', hn] using hv
  by_cases hm : mult F v = 0
  · simp [hm]
  · obtain ⟨t, ht⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hm)
    rw [Finset.mem_filter] at ht
    rw [cosSq_zero ((hW t ht.1 v ht.2).resolve_left hvW), mul_zero]

omit [Fintype V] in
lemma unc_finset {T : Finset (Finset V)} (h : GraphUncolourable (orthGraph x) T) {A : Finset V} (hA : Indep (orthGraph x) A) :
    ∃ t ∈ T, ∀ v ∈ t, v ∉ A := by simpa using h ↑A (by simpa [Indep] using hA)

/-- **Inequality (1) of 052**: a set `S` that meets every odd hole has `∑_{v ∈ S} r(v) (p·v)² ≥ 1`, for every direction. -/
theorem hitting (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : Turns.Bases x T)
    (unc : GraphUncolourable (orthGraph x) T) (S : Finset V) (hS : ∀ C, IsOddHole (orthGraph x) C → ∃ v ∈ C, v ∈ S) {p : E} (hp : p ≠ 0) :
    1 ≤ ∑ v ∈ S, (mult T v : ℝ) * cosSq x p v :=
  cost_within hd hx hT hp (W := Set.univ) (fun _ _ _ _ => .inl trivial) (fun _ hA _ => unc_finset unc hA) S fun C hC _ => hS C hC

/-- A set of small cost for one direction misses an odd hole. -/
theorem hole_avoiding (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : Turns.Bases x T)
    (unc : GraphUncolourable (orthGraph x) T) (S : Finset V) {p : E} (hp : p ≠ 0) (h : ∑ v ∈ S, (mult T v : ℝ) * cosSq x p v < 1) :
    ∃ C, IsOddHole (orthGraph x) C ∧ Disjoint C S := by
  by_contra hn
  push Not at hn
  exact absurd (hitting hd hx hT unc S (fun C hC => Finset.not_disjoint_iff.1 (hn C hC)) hp) (not_le.2 h)

/-- **An odd hole survives every plane cut.** -/
theorem plane_cut (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : Turns.Bases x T)
    (unc : GraphUncolourable (orthGraph x) T) {n : E} (hn : n ≠ 0) :
    ∃ C, IsOddHole (orthGraph x) C ∧ ∀ v ∈ C, ⟪n, x v⟫_ℝ ≠ 0 := by
  obtain ⟨C, h1, h2⟩ := hole_avoiding hd hx hT unc {v | ⟪n, x v⟫_ℝ = 0} hn (by
    rw [Finset.sum_eq_zero]; · norm_num
    intro v hv; rw [cosSq_zero (by simpa using hv), mul_zero])
  exact ⟨C, h1, fun v hv h => Finset.disjoint_left.1 h2 hv (by simpa using h)⟩

omit [Fintype V] in
/-- A vertex of an odd hole has a neighbour in it. -/
lemma hole_next {G : SimpleGraph V} {C : Finset V} (h : IsOddHole G C) {v : V} (hv : v ∈ C) : ∃ w ∈ C, G.Adj v w := by
  obtain ⟨k, hk, -, e, he⟩ := h
  obtain ⟨i, rfl⟩ := (he v).1 hv
  by_cases hi : i.val + 1 = k
  · exact ⟨e ⟨0, by omega⟩, (he _).2 ⟨_, rfl⟩, e.map_adj_iff.2 ((cyc hk _ _).2 (by simp [hi]))⟩
  · exact ⟨e ⟨i.val + 1, by omega⟩, (he _).2 ⟨_, rfl⟩, e.map_adj_iff.2 ((cyc hk _ _).2 (by simp))⟩

/-- **A ray and all rays orthogonal to it can be deleted**: an odd hole survives. -/
theorem ray_cut (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : Turns.Bases x T)
    (unc : GraphUncolourable (orthGraph x) T) (v : V) :
    ∃ C, IsOddHole (orthGraph x) C ∧ v ∉ C ∧ ∀ w ∈ C, ¬(orthGraph x).Adj v w := by
  obtain ⟨C, h1, h2⟩ := plane_cut hd hx hT unc (hx.ne_zero v)
  refine ⟨C, h1, fun h => ?_, fun w hw h => h2 w hw h.2⟩
  obtain ⟨w, hw, a⟩ := hole_next h1 h
  exact h2 w hw a.2

/-- **Any two rays can be avoided together.** -/
theorem two_rays_cut (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : Turns.Bases x T)
    (unc : GraphUncolourable (orthGraph x) T) (a b : V) : ∃ C, IsOddHole (orthGraph x) C ∧ a ∉ C ∧ b ∉ C := by
  obtain ⟨n, hn, h1, h2⟩ : ∃ n : E, n ≠ 0 ∧ ⟪n, x a⟫_ℝ = 0 ∧ ⟪n, x b⟫_ℝ = 0 := by
    have hlt : Module.finrank ℝ (Submodule.span ℝ (Set.range ![x a, x b])) < Module.finrank ℝ E := by
      refine lt_of_le_of_lt (finrank_range_le_card (R := ℝ) ![x a, x b]) ?_
      simp
    have : (Submodule.span ℝ (Set.range ![x a, x b]))ᗮ ≠ ⊥ := by
      intro h
      rw [Submodule.orthogonal_eq_bot_iff] at h
      rw [h, finrank_top] at hlt; exact lt_irrefl _ hlt
    obtain ⟨n, hn, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    rw [Submodule.mem_orthogonal'] at hn
    exact ⟨n, n0, hn _ (Submodule.subset_span ⟨0, rfl⟩), hn _ (Submodule.subset_span ⟨1, rfl⟩)⟩
  obtain ⟨C, h, h'⟩ := plane_cut hd hx hT unc hn
  exact ⟨C, h, fun q => h' a q h1, fun q => h' b q h2⟩

omit [Fintype V] in
/-- **Section 4**: on an odd hole some squared cosine is strictly below one half. -/
theorem below_half (hx : BowTies.IsRays x) {C : Finset V} (h : IsOddHole (orthGraph x) C) {p : E} (hp : p ≠ 0) : ∃ v ∈ C, cosSq x p v < 1 / 2 := by
  obtain ⟨k, hk, -, e, he⟩ := h
  by_contra hn
  push Not at hn
  let q : ∀ n, n < 5 → Fin k := fun n h => ⟨n, by omega⟩
  have hm : ∀ i, 1 / 2 ≤ cosSq x p (e i) := fun i => hn _ ((he _).2 ⟨i, rfl⟩)
  have a1 : (orthGraph x).Adj (e (q 0 (by omega))) (e (q 1 (by omega))) := e.map_adj_iff.2 ((cyc hk _ _).2 (by simp [q]))
  have a2 : (orthGraph x).Adj (e (q 2 (by omega))) (e (q 1 (by omega))) := e.map_adj_iff.2 ((cyc hk _ _).2 (by simp [q]))
  have key : ∀ a b, (orthGraph x).Adj a b → 1 / 2 ≤ cosSq x p a → 1 / 2 ≤ cosSq x p b →
      un p = ⟪un p, un (x a)⟫_ℝ • un (x a) + ⟪un p, un (x b)⟫_ℝ • un (x b) ∧ ⟪un p, un (x a)⟫_ℝ ≠ 0 := by
    intro a b hab ha hb
    have h1 := cosSq_pair hx hp hab
    rw [cosSq_un hx hp] at ha hb h1
    rw [cosSq_un hx hp] at h1
    have hba := un_frame hx hab.symm
    have hab' := un_frame hx hab
    refine ⟨?_, fun h => by rw [h] at ha; norm_num at ha⟩
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    have n1 : ⟪un (x a), un (x a)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_un (hx.ne_zero a), one_pow]
    have n2 : ⟪un (x b), un (x b)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_un (hx.ne_zero b), one_pow]
    have n3 : ⟪un p, un p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_un hp, one_pow]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hab', hba,
      n1, n2, n3, real_inner_comm (un p) (un (x a)), real_inner_comm (un p) (un (x b))]
    nlinarith
  obtain ⟨p1, n1⟩ := key _ _ a1 (hm _) (hm _)
  obtain ⟨p2, n2⟩ := key _ _ a2 (hm _) (hm _)
  have e1 : ⟪un p, un (x (e (q 0 (by omega))))⟫_ℝ • un (x (e (q 0 (by omega)))) = ⟪un p, un (x (e (q 2 (by omega))))⟫_ℝ • un (x (e (q 2 (by omega)))) :=
    add_right_cancel (p1.symm.trans p2)
  have hne : e (q 0 (by omega)) ≠ e (q 2 (by omega)) := fun h => by simpa [q] using congrArg Fin.val (e.injective h)
  set s := ⟪un p, un (x (e (q 0 (by omega))))⟫_ℝ
  set s' := ⟪un p, un (x (e (q 2 (by omega))))⟫_ℝ
  refine hx.not_parallel _ _ hne (‖x (e (q 2 (by omega)))‖ * s'⁻¹ * s * ‖x (e (q 0 (by omega)))‖⁻¹) ?_
  have m2 := norm_ne_zero_iff.2 (hx.ne_zero (e (q 2 (by omega))))
  have : un (x (e (q 2 (by omega)))) = (s'⁻¹ * s) • un (x (e (q 0 (by omega)))) := by
    rw [mul_smul, e1, smul_smul, inv_mul_cancel₀ n2, one_smul]
  have h3 : x (e (q 2 (by omega))) = ‖x (e (q 2 (by omega)))‖ • un (x (e (q 2 (by omega)))) := by
    simp only [un]
    rw [smul_smul, mul_inv_cancel₀ m2, one_smul]
  rw [this] at h3
  conv_lhs => rw [h3]
  simp only [un, smul_smul]
  congr 1; ring

end OddHoles
