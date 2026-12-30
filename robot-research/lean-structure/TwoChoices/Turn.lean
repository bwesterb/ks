import TwoChoices.Main
import TwoChoices.TurnCore

/-!
# The turn budget (math-model 009): main theorems in ℝ³

`M` adds up, over the listed bases, the least squared cosine to `p`; `U` counts the untouched bases;
`N = min(T, U(1+d))`, where no path of arrows has more than `d` vertices; `turn x = arcsin √x`.

* `turn_budget_T`, `turn_budget` (with `N`): bases that force `v` to 0, `p = x v`:
  `π/2 ≤ ∑ turn(least) + N turn(M/N) ≤ U turn(M/U) + N turn(M/N)`, and `U > 0`.
* `turn_budget_all`: the same at **every** direction `p` for bases without a colouring.
* `arrow_increases`: an arrow leads to a ray nearer to `p` ("the graph is acyclic").
-/

open scoped InnerProductSpace
open Real Relation TriangleRules Interval

namespace TwoChoices

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

theorem untouched_eq {p : E} (hp : p ≠ 0) (hF : Realizes x F) :
    untouched x p F = (F.filter fun t => least x p t ≠ 0).card := by
  classical
  unfold untouched
  refine congrArg Finset.card (Finset.filter_congr fun t ht => ?_)
  rw [Ne, least_eq_zero hp hF ht]; push Not; rfl

theorem untouched_le {p : E} : untouched x p F ≤ F.card := Finset.card_filter_le _ _

theorem sum_least_le {p : E} (hp : p ≠ 0) (hF : Realizes x F) :
    ∑ t ∈ F, least x p t ≤ untouched x p F * (1 / 3) := by
  classical
  rw [untouched_eq hp hF, ← Finset.sum_filter_ne_zero, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun t ht => least_le_third hF (Finset.mem_filter.1 ht).1 hp

/-- The upper inequality of math-model 009. -/
theorem sum_turn_least {p : E} (hp : p ≠ 0) (hF : Realizes x F) :
    ∑ t ∈ F, turn (least x p t) ≤
      untouched x p F * turn ((∑ t ∈ F, least x p t) / untouched x p F) := by
  classical
  have h1 : ∑ t ∈ F, least x p t = ∑ t ∈ F.filter (fun t => least x p t ≠ 0), least x p t :=
    (Finset.sum_filter_ne_zero _).symm
  have h2 : ∑ t ∈ F, turn (least x p t) = ∑ t ∈ F.filter (fun t => least x p t ≠ 0), turn (least x p t) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : least x p t = 0
    · simp [h, turn_zero]
    · simp [h]
  rw [h1, h2, untouched_eq hp hF]
  exact sum_turn_small _ _ (fun t _ => least_nonneg _ _)
    (fun t ht => (least_le_third hF (Finset.mem_filter.1 ht).1 hp).trans (by norm_num)) le_rfl

/-- Common form of the two theorems: `half` is the way out "`M ≥ 1/2`". -/
theorem budget (hF : Realizes x F) (hne : F.Nonempty) {p : E} (hp : p ≠ 0)
    (h : ∀ a b : Finset V → V, Keeps F a b →
      (∃ l, ReflTransGen (Step (Perp ℝ x) (fun t : F => a t) (fun t : F => b t)) l (opp l) ∧
        ReflTransGen (Step (Perp ℝ x) (fun t : F => a t) (fun t : F => b t)) (opp l) l) ∨
      1 / 2 ≤ ∑ t, clauseLoss ℝ x (fun t : F => a t) (fun t : F => b t) p t) {d N : ℕ}
    (hN : N = F.card ∨ PathsAtMost x p F d ∧ N = min F.card (untouched x p F * (1 + d))) :
    0 < untouched x p F ∧
    π / 2 ≤ ∑ t ∈ F, turn (least x p t) + N * turn ((∑ t ∈ F, least x p t) / N) := by
  classical
  obtain ⟨z, hz⟩ := exists_choice hF hne p
  obtain ⟨a, b, hk, ho⟩ := exists_keep hF fun t ht => (hz t ht).1
  have hg : ∀ t : F, clauseLoss ℝ x (fun t : F => a t) (fun t : F => b t) p t = least x p t := by
    intro t
    rw [loss_bases (areBases hF) hk hp t, ho t t.2, Finset.sum_singleton, sq_real, (hz t t.2).2]
  have hs : ∀ G : ℝ → ℝ, ∑ t : F, G (clauseLoss ℝ x (fun t : F => a t) (fun t : F => b t) p t)
      = ∑ t ∈ F, G (least x p t) := by
    intro G; simp only [hg]; exact Finset.sum_coe_sort F fun t => G (least x p t)
  have hs1 := hs id
  simp only [id] at hs1
  set M := ∑ t ∈ F, least x p t with hM
  have hU := untouched_eq hp hF
  have hMU := sum_least_le hp hF
  rw [← hM] at hMU
  set U := untouched x p F with hUdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun t _ => least_nonneg _ _
  by_cases hhalf : 1 / 2 ≤ M
  · have hU2 : 2 ≤ U := by
      by_contra! hc
      have : (U : ℝ) ≤ 1 := by exact_mod_cast (by omega : U ≤ 1)
      linarith
    have hUF : U ≤ F.card := untouched_le
    have hUN : U ≤ N := by
      rcases hN with hN | ⟨-, hN⟩
      · rw [hN]; exact hUF
      · rw [hN]; exact le_min hUF (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨by omega, ?_⟩
    have hUN' : (U : ℝ) ≤ N := by exact_mod_cast hUN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hU2.trans hUN
    have h1 : √M ≤ ∑ t ∈ F, turn (least x p t) := by
      calc √M ≤ ∑ t ∈ F, √(least x p t) := by
            refine sqrt_le_iff.2 ⟨Finset.sum_nonneg fun t _ => sqrt_nonneg _, ?_⟩
            have := Finset.sum_sq_le_sq_sum_of_nonneg (s := F) (f := fun t => √(least x p t))
              fun t _ => sqrt_nonneg _
            refine le_trans (le_of_eq ?_) this
            exact Finset.sum_congr rfl fun t _ => (sq_sqrt (least_nonneg _ _)).symm
        _ ≤ _ := Finset.sum_le_sum fun t ht => sqrt_le_turn ((least_le_third hF ht hp).trans (by norm_num))
    have h2 : √(M / N) ≤ turn (M / N) := sqrt_le_turn (by
      rw [div_le_one (by linarith)]; linarith)
    have h3 : (0.7 : ℝ) ≤ √M := le_sqrt_of_sq_le (by norm_num; linarith)
    have h4 : 1 / N ≤ √(M / N) := by
      apply le_sqrt_of_sq_le
      rw [div_pow, one_pow, pow_two, ← div_div]
      gcongr
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h5 : (N : ℝ) * (1 / N) ≤ N * turn (M / N) := by gcongr; exact h4.trans h2
    rw [mul_one_div_cancel (by linarith)] at h5
    linarith [pi_lt_d2]
  · push Not at hhalf
    have hc := (h a b hk).resolve_right (by rw [hs1]; linarith)
    have hd' : PathsAtMost x p F d → TurnsAtMost ℝ x (Perp ℝ x) (fun t : F => a t) (fun t : F => b t) p d := by
      intro hd
      have key : ∀ o y, TouchedPair ℝ x (fun t : F => a t) (fun t : F => b t) p o y →
          ∃ t ∈ F, y ∈ t ∧ ∃ h ∈ t, o ∈ t ∧ h ≠ y ∧ o ≠ y ∧ h ≠ o ∧ ⟪p, x h⟫_ℝ = 0 := by
        rintro o y ⟨t, h0, hcl⟩
        rw [hg] at h0
        have h1 : csq p (x (z t)) = 0 := (hz t t.2).2.trans h0
        have h2 : ⟪p, x (z t)⟫_ℝ = 0 := by
          have a1 := norm_ne_zero_iff.2 hp
          have a2 := norm_ne_zero_iff.2 ((hF t t.2).2.1 _ (hz t t.2).1)
          unfold csq at h1
          rw [div_eq_zero_iff, sq_eq_zero_iff] at h1
          exact h1.resolve_right (by positivity)
        obtain ⟨k1, k2, k3⟩ := hk t t.2
        have k4 : z t ∈ omitted a b t := by rw [ho t t.2]; exact Finset.mem_singleton_self _
        unfold omitted at k4
        have k5 := (Finset.mem_erase.1 k4).1
        have k6 := (Finset.mem_erase.1 (Finset.mem_erase.1 k4).2).1
        rcases hcl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t, t.2, k2, z t, (hz t t.2).1, k1, k5, k3, k6, h2⟩
        · exact ⟨t, t.2, k1, z t, (hz t t.2).1, k2, k6, k3.symm, k5, h2⟩
      intro l h1 h2
      refine hd l (fun y hy => ?_) (h2.imp fun u y huy => ?_)
      · obtain ⟨o, h3⟩ := h1 y hy
        obtain ⟨t, ht, h4, h, h5, -, h6, -, -, h7⟩ := key o y h3
        exact ⟨t, ht, h4, h, h5, h6, h7⟩
      · obtain ⟨huy', o, h3, h4⟩ := huy
        obtain ⟨t, ht, h5, h, h6, h7, h8, h9, h10, h11⟩ := key o y h3
        exact ⟨huy', t, ht, h5, h, h6, o, h7, h8, h9, h10, h11, h4.2⟩
    have hUeq : (Finset.univ.filter fun t : F =>
        clauseLoss ℝ x (fun t : F => a t) (fun t : F => b t) p t ≠ 0).card = U := by
      rw [hU]
      simp only [hg]
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext t; simp [and_comm]
    have := turn_core (d := d) (fits_bases (areBases hF) hk) hc hp (by rw [hs1]; exact hhalf.le) (N := N) (by
      rw [Fintype.card_coe, hUeq]; exact hN.imp id fun h => ⟨hd' h.1, h.2⟩)
    rw [hs turn, hs1, hUeq] at this
    exact ⟨this.1.1, this.2⟩

/-- Bases that force `v` to 0: a contradiction, or `M ≥ 1/2`. -/
theorem forced_way (hF : Realizes x F) {v : V} (hv : x v ≠ 0)
    (hf : Cutting.Forces x (F : Set (Finset V)) v) (a b : Finset V → V) (hk : Keeps F a b) :
      (∃ l, ReflTransGen (Step (Perp ℝ x) (fun t : F => a t) (fun t : F => b t)) l (opp l) ∧
        ReflTransGen (Step (Perp ℝ x) (fun t : F => a t) (fun t : F => b t)) (opp l) l) ∨
      1 / 2 ≤ ∑ t, clauseLoss ℝ x (fun t : F => a t) (fun t : F => b t) (x v) t := by
  classical
  have hf' : ForcesTo0 ℝ x F v := fun c hc hvc =>
    hf c (fun a ha b hb hab h => hc a ha b hb ⟨hab, h⟩) hvc
  have hx := fits_bases (areBases hF) hk
  exact (forces_cases hx.symm (forces_bases hk hf')).imp id (half_le hx hv)

theorem forced_nonempty {v : V} (hf : Cutting.Forces x (F : Set (Finset V)) v) : F.Nonempty := by
  obtain ⟨t, ht, -⟩ := hf {v} (by rintro a rfl b rfl h; exact absurd rfl h) rfl
  exact ⟨t, ht⟩

/-- **Math-model 009, the theorem as first stated.**  The `T` bases in the list `F` force `v` to 0
(`Forces`: every set with `v` and without two orthogonal members misses a base of `F`).  `M` is the sum of the
least squared cosines to `v`, `U` the number of untouched bases.  That the bases miss `v`, and that `T ≥ 2`, is
not needed. -/
theorem turn_budget_T (hF : Realizes x F) {v : V} (hv : x v ≠ 0)
    (hf : Cutting.Forces x (F : Set (Finset V)) v) {M : ℝ} (hM : M = ∑ t ∈ F, least x (x v) t) {U T : ℕ}
    (hU : U = untouched x (x v) F) (hT : T = F.card) :
    0 < U ∧ π / 2 ≤ ∑ t ∈ F, turn (least x (x v) t) + T * turn (M / T) ∧
      ∑ t ∈ F, turn (least x (x v) t) + T * turn (M / T) ≤ U * turn (M / U) + T * turn (M / T) := by
  subst hM hU
  have h := budget (d := 0) hF (forced_nonempty hf) hv (forced_way hF hv hf) (Or.inl hT)
  exact ⟨h.1, h.2, by gcongr; exact sum_turn_least hv hF⟩

/-- **Math-model 009, further reduction**: `T` may be replaced by `N = min(T, U(1+d))`, where no path of arrows
has more than `d` vertices. -/
theorem turn_budget (hF : Realizes x F) {v : V} (hv : x v ≠ 0)
    (hf : Cutting.Forces x (F : Set (Finset V)) v) {d : ℕ} (hd : PathsAtMost x (x v) F d) {M : ℝ}
    (hM : M = ∑ t ∈ F, least x (x v) t) {U N : ℕ} (hU : U = untouched x (x v) F)
    (hN : N = min F.card (U * (1 + d))) :
    0 < U ∧ π / 2 ≤ ∑ t ∈ F, turn (least x (x v) t) + N * turn (M / N) ∧
      ∑ t ∈ F, turn (least x (x v) t) + N * turn (M / N) ≤ U * turn (M / U) + N * turn (M / N) := by
  subst hM hU
  have h := budget hF (forced_nonempty hf) hv (forced_way hF hv hf) (Or.inr ⟨hd, hN⟩)
  exact ⟨h.1, h.2, by gcongr; exact sum_turn_least hv hF⟩

/-- **The turn budget at every direction** `p`, for bases without a colouring (not in the text).  `N` is `T`,
or `min(T, U(1+d))` if no path of arrows at `p` has more than `d` vertices. -/
theorem turn_budget_all (hF : Realizes x F) (hu : VectorUncolourable x F) {p : E} (hp : p ≠ 0) {M : ℝ}
    (hM : M = ∑ t ∈ F, least x p t) {d U N : ℕ} (hU : U = untouched x p F)
    (hN : N = F.card ∨ PathsAtMost x p F d ∧ N = min F.card (U * (1 + d))) :
    0 < U ∧ π / 2 ≤ ∑ t ∈ F, turn (least x p t) + N * turn (M / N) ∧
      ∑ t ∈ F, turn (least x p t) + N * turn (M / N) ≤ U * turn (M / U) + N * turn (M / N) := by
  classical
  subst hM hU
  obtain ⟨t, ht, -⟩ := hu ∅ (by simp)
  have h := budget hF ⟨t, ht⟩ hp (fun a b hk =>
    Or.inl (contradictory_cases (fits_bases (areBases hF) hk).symm (contradictory_bases hk (noColouring hu)))) hN
  exact ⟨h.1, h.2, by gcongr; exact sum_turn_least hp hF⟩

/-! ### The arrows -/

/-- **An arrow increases the squared cosine** (math-model 009, from 006): `u → y` in a touched base
`{h, b, y}`; `p` is not orthogonal to `y`, and `u`, `y` are different rays. -/
theorem arrow_increases (hF : Realizes x F) {p : E} (hp : p ≠ 0) {u y : V} (h : Arrow x p F u y)
    (hu : x u ≠ 0) (hy : ⟪p, x y⟫_ℝ ≠ 0) (hpar : ∀ r : ℝ, x u ≠ r • x y) : csq p (x u) < csq p (x y) := by
  classical
  obtain ⟨-, t, ht, hyt, h, hht, b, hbt, hhy, hby, hhb, h1, h2⟩ := h
  have hT := hF t ht
  have hyn : x y ≠ 0 := hT.2.1 y hyt
  have hbn : x b ≠ 0 := hT.2.1 b hbt
  have e : t = {h, b, y} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro w; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
    · rw [hT.1, Finset.card_eq_three.2 ⟨h, b, y, hhb, hhy, hby, rfl⟩]
  -- rows of `p` and of `u`, and the row of `p` in terms of `u`
  have np : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
  have nu : 0 < ‖x u‖ ^ 2 := by have := norm_pos_iff.2 hu; positivity
  have ny : 0 < ‖x y‖ ^ 2 := by have := norm_pos_iff.2 hyn; positivity
  have nb : 0 < ‖x b‖ ^ 2 := by have := norm_pos_iff.2 hbn; positivity
  have oyb : ⟪x y, x b⟫_ℝ = 0 := hT.2.2 y hyt b hbt hby.symm
  have rp := row hF ht hp
  rw [e, Finset.sum_insert (by simp [hhb, hhy]), Finset.sum_insert (by simp [hby]), Finset.sum_singleton] at rp
  have ch : csq p (x h) = 0 := by unfold csq; rw [h1]; simp
  rw [ch, zero_add] at rp
  -- `p` is the sum of its projections onto `b` and `y`
  have hproj : p = (⟪p, x b⟫_ℝ / ‖x b‖ ^ 2) • x b + (⟪p, x y⟫_ℝ / ‖x y‖ ^ 2) • x y := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_add_sq_real, inner_add_right]
    simp only [norm_smul, mul_pow, real_inner_smul_right, real_inner_smul_left, norm_div, norm_pow,
      real_inner_comm (x y) (x b), oyb, Real.norm_eq_abs, div_pow, sq_abs]
    unfold csq at rp
    field_simp at rp ⊢
    linarith
  have hin : ⟪p, x u⟫_ℝ = ⟪p, x y⟫_ℝ / ‖x y‖ ^ 2 * ⟪x y, x u⟫_ℝ := by
    conv_lhs => rw [hproj]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x u) (x b), h2]; ring
  have hcs : ⟪x y, x u⟫_ℝ ^ 2 < ‖x y‖ ^ 2 * ‖x u‖ ^ 2 := by
    have h3 : |⟪x y, x u⟫_ℝ| ≠ ‖x y‖ * ‖x u‖ := by
      intro h3
      have h4 := (norm_inner_eq_norm_iff (𝕜 := ℝ) hyn hu).1 (by rw [Real.norm_eq_abs]; exact h3)
      obtain ⟨r, -, hr⟩ := h4
      exact hpar r hr
    have h4 := lt_of_le_of_ne (abs_real_inner_le_norm (x y) (x u)) h3
    have := pow_lt_pow_left₀ h4 (abs_nonneg _) two_ne_zero
    rwa [sq_abs, mul_pow] at this
  have hy2 : 0 < ⟪p, x y⟫_ℝ ^ 2 := by positivity
  unfold csq
  rw [hin, div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (⟪p, x y⟫_ℝ / ‖x y‖ ^ 2 * ⟪x y, x u⟫_ℝ) ^ 2 * (‖p‖ ^ 2 * ‖x y‖ ^ 2)
      = ⟪p, x y⟫_ℝ ^ 2 * ‖p‖ ^ 2 * (⟪x y, x u⟫_ℝ ^ 2 / ‖x y‖ ^ 2) := by field_simp
  rw [this]
  have h5 : ⟪x y, x u⟫_ℝ ^ 2 / ‖x y‖ ^ 2 < ‖x u‖ ^ 2 := by rw [div_lt_iff₀ ny]; linarith
  have := mul_lt_mul_of_pos_left h5 (show 0 < ⟪p, x y⟫_ℝ ^ 2 * ‖p‖ ^ 2 by positivity)
  linarith

/-- For rays on different lines and bases that miss `v`, the arrows at `v` have no cycles and paths are
finite: no path has more vertices than there are rays in the listed bases. -/
theorem paths_finite [DecidableEq V] (hr : Cutting.IsRays x) (hF : Realizes x F) {v : V} (hvF : ∀ t ∈ F, v ∉ t) :
    PathsAtMost x (x v) F (F.biUnion id).card := by
  intro l h1 h2
  have hopt : ∀ y, IsOption x (x v) F y → ∀ t ∈ F, y ∈ t → ∀ h ∈ t, ∀ b ∈ t, h ≠ y → b ≠ y → h ≠ b →
      ⟪x v, x h⟫_ℝ = 0 → ⟪x v, x y⟫_ℝ ≠ 0 := by
    -- otherwise `v` is on the line of `b`
    intro y _ t ht hy h hh b hb hhy hby hhb h3 h4
    have hT := hF t ht
    have e : t = {h, b, y} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro w; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
      · rw [hT.1, Finset.card_eq_three.2 ⟨h, b, y, hhb, hhy, hby, rfl⟩]
    have rp := row hF ht (hr.ne_zero v)
    rw [e, Finset.sum_insert (by simp [hhb, hhy]), Finset.sum_insert (by simp [hby]), Finset.sum_singleton] at rp
    have c1 : csq (x v) (x h) = 0 := by unfold csq; rw [h3]; simp
    have c2 : csq (x v) (x y) = 0 := by unfold csq; rw [h4]; simp
    rw [c1, c2, zero_add, add_zero] at rp
    have a1 := norm_ne_zero_iff.2 (hr.ne_zero v)
    have a2 := norm_ne_zero_iff.2 (hr.ne_zero b)
    have h5 : ‖⟪x v, x b⟫_ℝ‖ = ‖x v‖ * ‖x b‖ := by
      unfold csq at rp
      rw [div_eq_one_iff_eq (by positivity), ← mul_pow] at rp
      rw [Real.norm_eq_abs, ← abs_of_nonneg (show 0 ≤ ‖x v‖ * ‖x b‖ by positivity)]
      exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 rp
    obtain ⟨r, -, h6⟩ := (norm_inner_eq_norm_iff (𝕜 := ℝ) (hr.ne_zero v) (hr.ne_zero b)).1 h5
    exact hr.not_parallel v b (fun h => hvF t ht (h ▸ hb)) r h6
  have h3 : l.Pairwise fun u y => csq (x v) (x u) < csq (x v) (x y) := by
    have h4 : l.IsChain fun u y => csq (x v) (x u) < csq (x v) (x y) := by
      refine h2.imp fun u y huy => ?_
      obtain ⟨hne, t, ht, hy, h, hh, b, hb, k1, k2, k3, k4, k5⟩ := id huy
      exact arrow_increases hF (hr.ne_zero v) huy (hr.ne_zero u)
        (hopt y ⟨t, ht, hy, h, hh, k1, k4⟩ t ht hy h hh b hb k1 k2 k3 k4) (hr.not_parallel y u hne.symm)
    have : IsTrans V fun u y => csq (x v) (x u) < csq (x v) (x y) := ⟨fun _ _ _ => lt_trans⟩
    exact List.isChain_iff_pairwise.1 h4
  have h5 : l.Nodup := h3.imp fun h e => by subst e; exact lt_irrefl _ h
  rw [← List.toFinset_card_of_nodup h5]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨t, ht, hy', -⟩ := h1 y (List.mem_toFinset.1 hy)
  exact Finset.mem_biUnion.2 ⟨t, ht, hy'⟩

/-- Independent touched bases (no arrows): paths have one vertex, so `N ≤ 2U`. -/
theorem paths_one {p : E} (h : ∀ u y, IsOption x p F u → IsOption x p F y → ¬Arrow x p F u y) :
    PathsAtMost x p F 1 := by
  intro l h1 h2
  match l with
  | [] => simp
  | [_] => simp
  | u :: y :: l =>
    exact absurd (List.isChain_cons_cons.1 h2).1 (h u y (h1 u (by simp)) (h1 y (by simp)))

/-! ### Lower bounds for `M` -/

/-- From an upper bound `N ≤ n`, `U ≤ u` and a number `m` with `u turn(m/u) + n turn(m/n) < π/2`: `M > m`. -/
theorem lower_of_check {u n U N : ℕ} {m M : ℝ} (hU0 : 0 < U) (hUu : U ≤ u) (hUN : U ≤ N) (hNn : N ≤ n)
    (hM0 : 0 ≤ M) (hMU : M ≤ U * (1 / 3)) (h : π / 2 ≤ U * turn (M / U) + N * turn (M / N))
    (hc : u * turn (m / u) + n * turn (m / n) < π / 2) : m < M := by
  by_contra! hle
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU0
  have hUN' : (U : ℝ) ≤ N := by exact_mod_cast hUN
  have hN' : (0 : ℝ) < N := by linarith
  have hu' : (0 : ℝ) < u := by exact_mod_cast hU0.trans_le hUu
  have hn' : (0 : ℝ) < n := by exact_mod_cast (hU0.trans_le hUN).trans_le hNn
  have h1 := turn_count hM0 hU0 hUu (by rw [div_le_iff₀ hU']; linarith)
  have h2 := turn_count hM0 (hU0.trans_le hUN) hNn (by rw [div_le_iff₀ hN']; linarith)
  have h3 : turn (M / u) ≤ turn (m / u) := turn_mono (by gcongr)
  have h4 : turn (M / n) ≤ turn (m / n) := turn_mono (by gcongr)
  have h5 := mul_le_mul_of_nonneg_left h3 hu'.le
  have h6 := mul_le_mul_of_nonneg_left h4 hn'.le
  linarith

end TwoChoices
