import TakeOver.Statement

/-!
# Proofs: the procedure, ties, and the two-sided bound in abstract form

`procedure`: the take-over procedure, for any graph, any list of sets and any order with or without
ties.  `ties_null`: two orthogonal rays have the same angle to almost no direction.
`mix_valid`, `two_sided`: the bound for choices with exactly one failing base, without a graph.
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace TakeOver

open TriangleRules StarBases PatternRule

/-! ### The procedure -/

/-- **The procedure, after the vertices of `S` had their turn.**  Every set `t` without a vertex of
`D` consists, as far as `S` goes, of vertices refused by a neighbour that counts and came earlier.
Step for `a`: if a neighbour of `a` in `D` is not private to `a`, then `a` is refused; otherwise `a`
is added and its neighbours are taken out. -/
theorem procedure_step {V : Type} {α : Type*} [LinearOrder α] (G : SimpleGraph V)
    (T : Finset (Finset V)) (f : V → α) (S : Finset V) :
    ∃ D : Set V, Indep G D ∧ (∀ v ∈ D, v ∈ S) ∧ ∀ t ∈ T, Misses t D → ∀ v ∈ t, v ∈ S →
      ∃ u, Counts G T t v u ∧ f v ≤ f u := by
  induction S using Finset.induction_on_min_value f with
  | empty => exact ⟨∅, fun v hv => hv.elim, fun v hv => hv.elim, fun _ _ _ v _ hv => by simp at hv⟩
  | insert a S _ hmin ih =>
    obtain ⟨D, hD, hDS, h⟩ := ih
    by_cases hr : ∃ u ∈ D, G.Adj a u ∧ ¬Private T u a
    · obtain ⟨u, huD, hau, hp⟩ := hr
      refine ⟨D, hD, fun v hv => Finset.mem_insert_of_mem (hDS v hv), fun t ht hm v hv hvS => ?_⟩
      rcases Finset.mem_insert.1 hvS with rfl | hvS
      · exact ⟨u, ⟨hau, fun hut => hm u hut huD, hp⟩, hmin u (hDS u huD)⟩
      · exact h t ht hm v hv hvS
    · push Not at hr
      refine ⟨insert a {u ∈ D | ¬G.Adj a u}, ?_, ?_, fun t ht hm v hv hvS => ?_⟩
      · rintro v (rfl | hv) w (rfl | hw) hvw
        · exact G.irrefl hvw
        · exact hw.2 hvw
        · exact hv.2 hvw.symm
        · exact hD v hv.1 w hw.1 hvw
      · rintro v (rfl | hv)
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hDS v hv.1)
      · have hat : a ∉ t := fun hat => hm a hat (Or.inl rfl)
        have hm' : Misses t D := fun u hut huD => by
          by_cases hau : G.Adj a u
          · exact hat (hr u huD hau t ht hut)
          · exact hm u hut (Or.inr ⟨huD, hau⟩)
        rcases Finset.mem_insert.1 hvS with rfl | hvS
        · exact absurd hv hat
        · exact h t ht hm' v hv hvS

/-! ### Ties -/

section Ties
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At least 45 degrees, in the two ways of writing it. -/
lemma not_near_iff {p v : E} (hv : v ≠ 0) : ¬Near p v ↔ 2 * share p v ≤ ‖p‖ ^ 2 := by
  have : 0 < ‖v‖ ^ 2 := by positivity
  rw [Near, not_lt, share, ← mul_div_assoc, div_le_iff₀ this]

/-- Bessel for two orthogonal vectors. -/
lemma share_add_le (p : H) {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) (h : ⟪u, v⟫_ℝ = 0) :
    share p u + share p v ≤ ‖p‖ ^ 2 := by
  have hu' : 0 < ‖u‖ ^ 2 := by positivity
  have hv' : 0 < ‖v‖ ^ 2 := by positivity
  set a := ⟪p, u⟫_ℝ / ‖u‖ ^ 2 with ha
  set b := ⟪p, v⟫_ℝ / ‖v‖ ^ 2 with hb
  have key : ‖p - (a • u + b • v)‖ ^ 2 = ‖p‖ ^ 2 - (share p u + share p v) := by
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_smul_left, inner_smul_right, h, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, share, share, ha, hb]
    field_simp
    ring
  nlinarith [sq_nonneg ‖p - (a • u + b • v)‖]

lemma hyperplane_null [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {w : H}
    (hw : w ≠ 0) : (volume : Measure H) {p | ⟪p, w⟫_ℝ = 0} = 0 := by
  have : {p : H | ⟪p, w⟫_ℝ = 0} = ((ℝ ∙ w)ᗮ : Submodule ℝ H) := by
    ext p; simp [Submodule.mem_orthogonal_singleton_iff_inner_left]
  rw [this]
  refine Measure.addHaar_submodule _ _ fun h => hw ?_
  have : w ∈ (ℝ ∙ w)ᗮ := h ▸ Submodule.mem_top
  exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_left.1 this)

/-- Almost no direction has the same angle to two orthogonal rays. -/
theorem ties_null [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {u v : H}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : ⟪u, v⟫_ℝ = 0) :
    (volume : Measure H) {p | share p u = share p v} = 0 := by
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 : ‖v‖ • u - ‖u‖ • v ≠ 0 := fun h0 => by
    have := congrArg (fun z => ⟪z, u⟫_ℝ) h0
    simp only [inner_sub_left, real_inner_smul_left, real_inner_comm u v, h,
      real_inner_self_eq_norm_sq, inner_zero_left] at this
    exact mul_ne_zero hv' (pow_ne_zero 2 hu') (by linarith)
  have h2 : ‖v‖ • u + ‖u‖ • v ≠ 0 := fun h0 => by
    have := congrArg (fun z => ⟪z, u⟫_ℝ) h0
    simp only [inner_add_left, real_inner_smul_left, real_inner_comm u v, h,
      real_inner_self_eq_norm_sq, inner_zero_left] at this
    exact mul_ne_zero hv' (pow_ne_zero 2 hu') (by linarith)
  refine measure_mono_null (fun p hp => ?_)
    (measure_union_null (hyperplane_null h1) (hyperplane_null h2))
  have hp' : share p u = share p v := hp
  rw [share, share, div_eq_div_iff (pow_ne_zero 2 hu') (pow_ne_zero 2 hv')] at hp'
  have : ⟪p, ‖v‖ • u - ‖u‖ • v⟫_ℝ * ⟪p, ‖v‖ • u + ‖u‖ • v⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right]
    linear_combination hp'
  exact mul_eq_zero.1 this

end Ties

/-! ### Sets with few failing bases, without a graph

`Δ`: the choices; `fails D`: the bases that fail for `D`; `W`: the weights a base can have, with
what they pay and what they cost. -/

section Abstract
variable {Δ β W : Type*}

/-- If the weights `C` pay 1 in total whenever at most `r` bases fail, then
`1/(r+1) + (r/(r+1)) C` pays 1 for every choice with a failing base. -/
theorem mix_valid (fails : Δ → Finset β) (pay : β → W → Δ → ℝ) (C C' : β → W) (r : ℕ)
    (hpay : ∀ D, ∀ t ∈ fails D, 0 ≤ pay t (C t) D)
    (hC' : ∀ D, ∀ t ∈ fails D,
      pay t (C' t) D = 1 / (r + 1) + (1 - 1 / (r + 1)) * pay t (C t) D)
    (hC : ∀ D, (fails D).card ≤ r → 1 ≤ ∑ t ∈ fails D, pay t (C t) D)
    (D : Δ) (hD : (fails D).Nonempty) : 1 ≤ ∑ t ∈ fails D, pay t (C' t) D := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hl : (0 : ℝ) ≤ 1 - 1 / (r + 1) := by
    rw [sub_nonneg, div_le_one hr]; linarith [r.cast_nonneg (α := ℝ)]
  rw [Finset.sum_congr rfl (hC' D), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  by_cases h : (fails D).card ≤ r
  · have h1 : (1 : ℝ) ≤ (fails D).card := by exact_mod_cast hD.card_pos
    have h2 := mul_le_mul_of_nonneg_left (hC D h) hl
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / (r + 1))
    linarith
  · have h1 : (r : ℝ) + 1 ≤ (fails D).card := by exact_mod_cast not_le.1 h
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / (r + 1))
    rw [mul_one_div_cancel hr.ne'] at h2
    have h3 := mul_nonneg hl (Finset.sum_nonneg (hpay D))
    linarith

/-- **The two-sided bound without a graph.**  `ok w`: the weights that are allowed.  Every allowed
`w` can be mixed with the constant 1, which costs `z t` at `t` (`mix`).  `V` is the least cost of
weights that pay 1 for every choice, `L t` that of weights of `t` that pay 1 for the choices with
`t` as the only failing base.  Then `∑ L ≤ V ≤ (∑ z + ∑ L) / 2`. -/
theorem two_sided (T : Finset β) (fails : Δ → Finset β)
    (hne : ∀ D, (fails D).Nonempty) (ok : W → Prop) (pay : β → W → Δ → ℝ) (cost : β → W → ℝ)
    (z : β → ℝ) (hok : ∃ w, ok w)
    (hpay : ∀ t w D, ok w → 0 ≤ pay t w D) (hcost : ∀ t w, ok w → 0 ≤ cost t w)
    (mix : W → ℝ → W) (hmix : ∀ w s, ok w → 0 ≤ s → s ≤ 1 → ok (mix w s) ∧
      (∀ t D, pay t (mix w s) D = s + (1 - s) * pay t w D) ∧
      ∀ t, cost t (mix w s) = s * z t + (1 - s) * cost t w) :
    let V := sInf {r | ∃ w : β → W, ((∀ t ∈ T, ok (w t)) ∧
      ∀ D, 1 ≤ ∑ t ∈ fails D, pay t (w t) D) ∧ r = ∑ t ∈ T, cost t (w t)}
    let L := fun t => sInf {r | ∃ w, (ok w ∧ ∀ D, fails D = {t} → 1 ≤ pay t w D) ∧ r = cost t w}
    ∑ t ∈ T, L t ≤ V ∧ V ≤ (∑ t ∈ T, z t + ∑ t ∈ T, L t) / 2 := by
  intro V L
  obtain ⟨w₀, h₀⟩ := hok
  obtain ⟨ok1, pay1, -⟩ := hmix w₀ 1 h₀ zero_le_one le_rfl
  have pay1' : ∀ t D, pay t (mix w₀ 1) D = 1 := fun t D => by rw [pay1]; ring
  have bL : ∀ t, BddBelow {r | ∃ w, (ok w ∧ ∀ D, fails D = {t} → 1 ≤ pay t w D) ∧
      r = cost t w} := fun t => ⟨0, by rintro _ ⟨w, ⟨hw, -⟩, rfl⟩; exact hcost t w hw⟩
  constructor
  · refine le_csInf ⟨_, fun _ => mix w₀ 1, ⟨fun _ _ => ok1, fun D => ?_⟩, rfl⟩ ?_
    · simp only [pay1', Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (hne D).card_pos
    · rintro _ ⟨w, ⟨hw, h⟩, rfl⟩
      refine Finset.sum_le_sum fun t ht => csInf_le (bL t) ⟨w t, ⟨hw t ht, fun D hD => ?_⟩, rfl⟩
      have := h D
      rwa [hD, Finset.sum_singleton] at this
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / (T.card + 1) := by positivity
    have ch : ∀ t, ∃ w, (ok w ∧ ∀ D, fails D = {t} → 1 ≤ pay t w D) ∧
        cost t w < L t + ε / (T.card + 1) := fun t => by
      obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := exists_lt_of_csInf_lt
        (s := {r | ∃ w, (ok w ∧ ∀ D, fails D = {t} → 1 ≤ pay t w D) ∧ r = cost t w})
        ⟨_, mix w₀ 1, ⟨ok1, fun D _ => (pay1' t D).ge⟩, rfl⟩ (lt_add_of_pos_right _ hδ)
      exact ⟨w, hw, h⟩
    choose C hC hlt using ch
    have hm := fun t => hmix (C t) (1 / 2) (hC t).1 (by norm_num) (by norm_num)
    have hV : V ≤ ∑ t ∈ T, cost t (mix (C t) (1 / 2)) := by
      refine csInf_le ⟨0, ?_⟩ ⟨fun t => mix (C t) (1 / 2), ⟨fun t _ => (hm t).1, fun D => ?_⟩, rfl⟩
      · rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
        exact Finset.sum_nonneg fun t ht => hcost t _ (hw t ht)
      · refine mix_valid fails pay C _ 1 (fun D t _ => hpay t _ D (hC t).1)
          (fun D t _ => by rw [(hm t).2.1]; norm_num) (fun D hD => ?_) D (hne D)
        obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (le_antisymm hD (hne D).card_pos)
        rw [ht, Finset.sum_singleton]
        exact (hC t).2 D ht
    have h1 : ∑ t ∈ T, cost t (C t) ≤ ∑ t ∈ T, L t + ε := by
      refine (Finset.sum_le_sum fun t _ => (hlt t).le).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have : (T.card : ℝ) * (ε / (T.card + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have h2 : ∑ t ∈ T, cost t (mix (C t) (1 / 2)) =
        (∑ t ∈ T, z t + ∑ t ∈ T, cost t (C t)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by rw [(hm t).2.2]; ring
    linarith

end Abstract

end TakeOver
