import TwoChoices.Bases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two choices per base (math-model 003): main theorems in ℝ³

* `two_choices`, `two_choices_least`: a list of `T` bases without a colouring; for every direction `p` and
  every choice of one ray per base, the squared cosines add up to at least `(F(2T-1)+F(2T+1))/4`.
* `two_choices_linear`: the linear version, with multiplicities that do not depend on `p`.
* `not_half_row`: no row of squared cosines of a system has only the values 0, 1/2, 1.
* `forced_zero`: the same bound at a ray that the listed bases force to 0.
-/

open scoped InnerProductSpace
open Real TriangleRules Interval

namespace TwoChoices

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The real case of `sq` is `csq`. -/
theorem sq_real (p v : E) : sq ℝ p v = csq p v := by
  unfold sq csq; rw [Real.norm_eq_abs, sq_abs]

theorem csq_nonneg (p v : E) : 0 ≤ csq p v := sq_real p v ▸ sq_nonneg' p v

theorem areBases (hT : Realizes x T) : AreBases ℝ x T := fun t ht => by
  obtain ⟨h1, h2, h3⟩ := hT t ht
  exact ⟨by rw [h1]; simp [E], h2, h3⟩

theorem noColouring (hu : VectorUncolourable x T) : NoColouring ℝ x T := fun c hc =>
  hu c fun v hv w hw hvw h => hc v hv w hw ⟨hvw, h⟩

/-- `cos²` with the three rays of a base add up to 1. -/
theorem row (hT : Realizes x T) {t} (ht : t ∈ T) {p : E} (hp : p ≠ 0) : ∑ v ∈ t, csq p (x v) = 1 := by
  rw [← base_sum (areBases hT) ht hp]; exact Finset.sum_congr rfl fun v _ => (sq_real _ _).symm

theorem least_le {p : E} {t : Finset V} {v : V} (hv : v ∈ t) : least x p t ≤ csq p (x v) :=
  ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact csq_nonneg _ _⟩ (⟨v, hv⟩ : t)

theorem exists_least (p : E) {t : Finset V} (ht : t.Nonempty) : ∃ v ∈ t, csq p (x v) = least x p t := by
  have : Nonempty t := ht.to_subtype
  obtain ⟨v, hv⟩ := exists_eq_ciInf_of_finite (f := fun v : t => csq p (x v))
  exact ⟨v, v.2, hv⟩

theorem least_nonneg (p : E) (t : Finset V) : 0 ≤ least x p t :=
  Real.iInf_nonneg fun _ => csq_nonneg _ _

/-- `least = 0` iff the base is touched. -/
theorem least_eq_zero {p : E} (hp : p ≠ 0) (hT : Realizes x T) {t} (ht : t ∈ T) :
    least x p t = 0 ↔ ∃ v ∈ t, ⟪p, x v⟫_ℝ = 0 := by
  have h0 : ∀ v ∈ t, (csq p (x v) = 0 ↔ ⟪p, x v⟫_ℝ = 0) := by
    intro v hv
    have h1 := norm_ne_zero_iff.2 hp
    have h2 := norm_ne_zero_iff.2 ((hT t ht).2.1 v hv)
    unfold csq
    rw [div_eq_zero_iff, sq_eq_zero_iff]
    exact or_iff_left (by positivity)
  constructor
  · intro h
    obtain ⟨v, hv, h'⟩ := exists_least (x := x) p (t := t) (Finset.card_pos.1 (by rw [(hT t ht).1]; norm_num))
    exact ⟨v, hv, (h0 v hv).1 (h'.trans h)⟩
  · rintro ⟨v, hv, h⟩
    exact le_antisymm ((least_le hv).trans (le_of_eq ((h0 v hv).2 h))) (least_nonneg _ _)

theorem least_le_third (hT : Realizes x T) {t} (ht : t ∈ T) {p : E} (hp : p ≠ 0) :
    least x p t ≤ 1 / 3 := by
  have h := row hT ht hp
  have h1 := Finset.card_nsmul_le_sum t (fun v => csq p (x v)) (least x p t) fun v hv => least_le hv
  rw [(hT t ht).1, h] at h1
  norm_num at h1; linarith

/-- A choice of a ray of least squared cosine in every base. -/
theorem exists_choice (hT : Realizes x T) (hne : T.Nonempty) (p : E) :
    ∃ z : Finset V → V, ∀ t ∈ T, z t ∈ t ∧ csq p (x (z t)) = least x p t := by
  classical
  have h' : ∀ t ∈ T, ∃ v ∈ t, csq p (x v) = least x p t := fun t ht =>
    exists_least p (Finset.card_pos.1 (by rw [(hT t ht).1]; norm_num))
  obtain ⟨t₀, h₀⟩ := hne
  obtain ⟨v₀, -, -⟩ := h' t₀ h₀
  have h : ∀ t : Finset V, ∃ v, t ∈ T → v ∈ t ∧ csq p (x v) = least x p t := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨v, hv, h⟩ := h' t ht
      exact ⟨v, fun _ => ⟨hv, h⟩⟩
    · exact ⟨v₀, fun h => absurd h ht⟩
  choose z hz using h
  exact ⟨z, fun t ht => hz t ht⟩

/-- Omitting `z t` keeps the two other rays of the base. -/
theorem exists_keep [DecidableEq V] (hT : Realizes x T) {z : Finset V → V} (hz : ∀ t ∈ T, z t ∈ t) :
    ∃ a b : Finset V → V, Keeps T a b ∧ ∀ t ∈ T, omitted a b t = {z t} := by
  have h : ∀ t : Finset V, ∃ q : V × V, t ∈ T →
      q.1 ∈ t ∧ q.2 ∈ t ∧ q.1 ≠ q.2 ∧ (t.erase q.1).erase q.2 = {z t} := by
    intro t
    by_cases ht : t ∈ T
    · have h1 : (t.erase (z t)).card = 2 := by rw [Finset.card_erase_of_mem (hz t ht), (hT t ht).1]
      obtain ⟨a, b, hab, h2⟩ := Finset.card_eq_two.1 h1
      have e : t = {z t, a, b} := (Finset.insert_erase (hz t ht)).symm.trans (by rw [h2])
      have ha : z t ≠ a := fun h => by
        have : a ∈ t.erase (z t) := by simp [h2]
        exact (Finset.mem_erase.1 this).1 h.symm
      have hb : z t ≠ b := fun h => by
        have : b ∈ t.erase (z t) := by simp [h2]
        exact (Finset.mem_erase.1 this).1 h.symm
      generalize z t = w at *
      subst e
      refine ⟨(a, b), fun _ => ⟨by simp, by simp, hab, ?_⟩⟩
      ext u; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2, h3 | h3 | h3⟩
        · exact h3
        · exact absurd h3 h2
        · exact absurd h3 h1
      · rintro rfl; exact ⟨hb, ha, Or.inl rfl⟩
    · exact ⟨(z t, z t), fun h => absurd h ht⟩
  choose q hq using h
  exact ⟨fun t => (q t).1, fun t => (q t).2, fun t ht => ⟨(hq t ht).1, (hq t ht).2.1, (hq t ht).2.2.1⟩,
    fun t ht => (hq t ht).2.2.2⟩

theorem sum_omitted [DecidableEq V] {a b z : Finset V → V} (h : ∀ t ∈ T, omitted a b t = {z t}) (p : E)
    (m : Finset V → ℝ) : ∑ t ∈ T, m t * ∑ v ∈ omitted a b t, sq ℝ p (x v) = ∑ t ∈ T, m t * csq p (x (z t)) :=
  Finset.sum_congr rfl fun t ht => by rw [h t ht, Finset.sum_singleton, sq_real]

/-! ### The theorems -/

/-- **Math-model 003, the theorem**, for any choice of one ray `z t` in every base (the choice may depend on
`p`).  `Realizes x T`: `T` is a list of bases.  Only the bases in the list must have a 1, and no two
orthogonal rays may both have it. -/
theorem two_choices (hT : Realizes x T) (hu : VectorUncolourable x T) (z : Finset V → V)
    (hz : ∀ t ∈ T, z t ∈ t) (p : E) (hp : p ≠ 0) :
    frameBound T.card ≤ ∑ t ∈ T, csq p (x (z t)) := by
  classical
  obtain ⟨a, b, hk, ho⟩ := exists_keep hT hz
  have h := frame_bound_dim (areBases hT) (noColouring hu) hk hp
  have e := sum_omitted (x := x) ho p (fun _ => 1)
  simp only [one_mul] at e
  rwa [e] at h

/-- **Math-model 003, the theorem**: `M(p) ≥ (F(2T-1) + F(2T+1)) / 4`, where `M(p)` adds up the least squared
cosine to `p` in every base. -/
theorem two_choices_least (hT : Realizes x T) (hu : VectorUncolourable x T) (p : E) (hp : p ≠ 0) :
    frameBound T.card ≤ ∑ t ∈ T, least x p t := by
  obtain ⟨t, ht, -⟩ := hu ∅ (by simp)
  obtain ⟨z, hz⟩ := exists_choice hT ⟨t, ht⟩ p
  refine (two_choices hT hu z (fun t ht => (hz t ht).1) p hp).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun t ht => (hz t ht).2

/-- A list of bases without a colouring has at least two members (so the bound is positive, `frameBound_pos`). -/
theorem two_le_card (hT : Realizes x T) (hu : VectorUncolourable x T) : 2 ≤ T.card := by
  classical
  obtain ⟨t, ht, -⟩ := hu ∅ (by simp)
  obtain ⟨p, hp⟩ : ∃ p : E, p ≠ 0 := exists_ne 0
  obtain ⟨z, hz⟩ := exists_choice hT ⟨t, ht⟩ p
  obtain ⟨a, b, hk, -⟩ := exists_keep hT fun t ht => (hz t ht).1
  have := (frame_bound (fits_bases (areBases hT) hk) (contradictory_bases hk (noColouring hu))).1
  rwa [Fintype.card_coe] at this

/-- **The linear version** (math-model 003, "Where the losses go").  For every choice of one ray `z t` per base
there are multiplicities `m t ≤ 2` and odd lengths `r`, `s` with `r + s = 2 ∑ m t`, the same for every
direction `p`, such that `F(r) + F(s) ≤ 2 ∑ m_t cos²(p, z_t)`. -/
theorem two_choices_linear (hT : Realizes x T) (hu : VectorUncolourable x T) (z : Finset V → V)
    (hz : ∀ t ∈ T, z t ∈ t) :
    ∃ (m : Finset V → ℕ) (r s : ℕ), (∀ t, m t ≤ 2) ∧ Odd r ∧ Odd s ∧ 3 ≤ r ∧ 3 ≤ s ∧
      r + s = 2 * ∑ t ∈ T, m t ∧
      ∀ p : E, p ≠ 0 → oddLoss r + oddLoss s ≤ 2 * ∑ t ∈ T, (m t : ℝ) * csq p (x (z t)) := by
  classical
  obtain ⟨a, b, hk, ho⟩ := exists_keep hT hz
  obtain ⟨m, r, s, h1, h2, h3, h4, h5, h6, h⟩ := linear_dim (areBases hT) (noColouring hu) hk
  refine ⟨m, r, s, h1, h2, h3, h4, h5, h6, fun p hp => ?_⟩
  have := h p hp
  rwa [sum_omitted (x := x) ho p fun t => (m t : ℝ)] at this

/-- **No row with only 0, 1/2, 1** (math-model 003, "Tests and possible use"): for every `p ≠ 0` some ray of
some listed base has a squared cosine to `p` other than 0, 1/2 and 1. -/
theorem not_half_row (hT : Realizes x T) (hu : VectorUncolourable x T) (p : E) (hp : p ≠ 0) :
    ∃ t ∈ T, ∃ v ∈ t, csq p (x v) ≠ 0 ∧ csq p (x v) ≠ 1 / 2 ∧ csq p (x v) ≠ 1 := by
  by_contra! hn
  have h := two_choices_least hT hu p hp
  have h1 := frameBound_pos (two_le_card hT hu)
  have h2 : ∑ t ∈ T, least x p t = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    by_contra h0
    have h3 : ∀ v ∈ t, 1 / 2 ≤ csq p (x v) := by
      intro v hv
      have h4 : csq p (x v) ≠ 0 := fun h4 =>
        h0 (le_antisymm ((least_le hv).trans h4.le) (least_nonneg _ _))
      by_cases h5 : csq p (x v) = 1 / 2
      · exact h5.ge
      · rw [hn t ht v hv h4 h5]; norm_num
    have h6 := Finset.card_nsmul_le_sum t (fun v => csq p (x v)) (1 / 2) h3
    rw [(hT t ht).1, row hT ht hp] at h6
    norm_num at h6
  linarith

/-- **A forced 0** (math-model 003, variant).  If the listed bases force `v` to 0, the bound holds at `v`,
for any choice of one ray per base.  (The text takes bases that miss `v`; this is not needed.) -/
theorem forced_zero {v : V} (hT : Realizes x T) (hv : x v ≠ 0) (hf : Cutting.Forces x (T : Set (Finset V)) v)
    (z : Finset V → V) (hz : ∀ t ∈ T, z t ∈ t) :
    2 ≤ T.card ∧ frameBound T.card ≤ ∑ t ∈ T, csq (x v) (x (z t)) := by
  classical
  have hf' : ForcesTo0 ℝ x T v := fun c hc hvc =>
    hf c (fun a ha b hb hab h => hc a ha b hb ⟨hab, h⟩) hvc
  have key : ∀ z : Finset V → V, (∀ t ∈ T, z t ∈ t) → 1 / 2 ≤ ∑ t ∈ T, csq (x v) (x (z t)) ∨
      (2 ≤ T.card ∧ frameBound T.card ≤ ∑ t ∈ T, csq (x v) (x (z t))) := by
    intro z hz
    obtain ⟨a, b, hk, ho⟩ := exists_keep hT hz
    have h := forced_dim (areBases hT) hv hf' hk
    have e := sum_omitted (x := x) ho (x v) (fun _ => 1)
    simp only [one_mul] at e
    rwa [e] at h
  have h2 : 2 ≤ T.card := by
    obtain ⟨t, ht, -⟩ := hf {v} (by rintro a rfl b rfl h; exact absurd rfl h) rfl
    obtain ⟨z₀, hz₀⟩ := exists_choice hT ⟨t, ht⟩ (x v)
    rcases key z₀ fun t ht => (hz₀ t ht).1 with h | h
    · by_contra! hc
      have h3 := Finset.sum_le_card_nsmul T (fun t => csq (x v) (x (z₀ t))) (1 / 3) fun t ht => by
        rw [(hz₀ t ht).2]; exact least_le_third hT ht hv
      have h4 : (T.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : T.card ≤ 1)
      rw [nsmul_eq_mul] at h3; linarith
    · exact h.1
  refine ⟨h2, ?_⟩
  rcases key z hz with h | h
  · exact (frameBound_le_half h2).trans h
  · exact h.2

/-- **A forced 0**, with the least squared cosine of every base.  Only untouched bases contribute
(`least_eq_zero`). -/
theorem forced_zero_least {v : V} (hT : Realizes x T) (hv : x v ≠ 0)
    (hf : Cutting.Forces x (T : Set (Finset V)) v) :
    frameBound T.card ≤ ∑ t ∈ T, least x (x v) t := by
  obtain ⟨t, ht, -⟩ := hf {v} (by rintro a rfl b rfl h; exact absurd rfl h) rfl
  obtain ⟨z, hz⟩ := exists_choice hT ⟨t, ht⟩ (x v)
  refine (forced_zero hT hv hf z fun t ht => (hz t ht).1).2.trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun t ht => (hz t ht).2

/-- **For a Kochen-Specker system** (finite, `T` = all its bases): `M(p)` is at least the bound for every
direction `p`. -/
theorem ks_frame_bound [Fintype V] (hx : IsKS x) (p : E) (hp : p ≠ 0) :
    frameBound (Cutting.bases x).card ≤ ∑ t ∈ Cutting.bases x, least x p t := by
  have hb : ∀ t, t ∈ Cutting.bases x ↔ Exchange.IsBase x t := fun t => by simp [Cutting.bases]
  refine two_choices_least (fun t ht => ?_) (fun c hc => ?_) p hp
  · have h := (hb t).1 ht
    exact ⟨h.card_eq, fun v _ => hx.ne_zero v, fun v hv w hw hvw => (h.isClique hv hw hvw).2⟩
  · classical
    obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx.uncolourable c hc
    refine ⟨{u, v, w}, (hb _).2 (SimpleGraph.is3Clique_iff.2 ⟨u, v, w, ⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩, by congr!⟩), ?_⟩
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption

/-! ### The number for eleven bases -/

theorem tan_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 2) : t + t ^ 3 / 3 ≤ tan t := by
  have hc : ∀ s ∈ Set.Ico 0 (π / 2), cos s ≠ 0 := fun s hs =>
    (cos_pos_of_mem_Ioo ⟨by linarith [hs.1, pi_pos], hs.2⟩).ne'
  have hm : MonotoneOn (fun s => tan s - (s + s ^ 3 / 3)) (Set.Ico 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · intro s hs
      exact ((continuousAt_tan.2 (hc s hs)).sub (by fun_prop)).continuousWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      exact ((differentiableAt_tan.2 (hc s ⟨hs.1.le, hs.2⟩)).sub (by fun_prop)).differentiableWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      have c := hc s ⟨hs.1.le, hs.2⟩
      have d : HasDerivAt (fun s => tan s - (s + s ^ 3 / 3)) (1 / cos s ^ 2 - (1 + 3 * s ^ 2 / 3)) s := by
        have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
        exact (hasDerivAt_tan c).sub ((hasDerivAt_id' s).add (h3.div_const 3))
      rw [d.deriv]
      have e : 1 / cos s ^ 2 = 1 + tan s ^ 2 := by
        rw [tan_eq_sin_div_cos]; field_simp; linarith [sin_sq_add_cos_sq s]
      have := lt_tan hs.1 hs.2
      rw [e]; nlinarith [hs.1]
  have := hm (show (0 : ℝ) ∈ Set.Ico 0 (π / 2) from ⟨le_rfl, by positivity⟩) ⟨h0, h1⟩ h0
  simp at this; linarith

/-- For eleven bases the bound is more than 0.056386 (its value is 0.0563869...). -/
theorem eleven : 0.056386 < frameBound 11 := by
  have hp := pi_gt_d6
  have key : ∀ k : ℕ, 3 ≤ k → k * (3.141592 / (2 * k) + (3.141592 / (2 * k)) ^ 3 / 3) ^ 2 ≤ oddLoss k := by
    intro k hk
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (3.141592 : ℝ) / (2 * k) ≤ π / (2 * k) := by gcongr
    have h2 := tan_ge (t := π / (2 * k)) (by positivity) (by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos])
    unfold oddLoss
    have h3 : (3.141592 / (2 * k) + (3.141592 / (2 * k)) ^ 3 / 3 : ℝ) ≤ tan (π / (2 * k)) :=
      le_trans (by gcongr) h2
    gcongr
  have h1 := key 21 (by norm_num)
  have h2 := key 23 (by norm_num)
  unfold frameBound
  norm_num at h1 h2 ⊢
  linarith

end TwoChoices
