import StrictOrder.Touched
import StrictOrder.Cases
import ThreeSquares.Space
import Mathlib.Data.Fin.Tuple.Sort

/-!
# One untouched base: from rays to the plane

`pl v u = u / (u·v) - v` for a unit vector `v`: the point of the ray `u` in the plane orthogonal to `v`
(text: the ray is `(p, 1)`).
-/

open scoped InnerProductSpace
open TriangleRules Cutting Exchange

namespace StrictOrder

/-- The planar point of `u`, seen from the unit vector `w`. -/
noncomputable def pl (w u : E) : E := (⟪u, w⟫_ℝ)⁻¹ • u - w

theorem pl_inner {w u u' : E} (hw : ‖w‖ = 1) (h : ⟪u, w⟫_ℝ ≠ 0) (h' : ⟪u', w⟫_ℝ ≠ 0) :
    ⟪pl w u, pl w u'⟫_ℝ = ⟪u, u'⟫_ℝ / (⟪u, w⟫_ℝ * ⟪u', w⟫_ℝ) - 1 := by
  have e := real_inner_self_eq_norm_sq w
  rw [hw] at e
  have c := real_inner_comm u' w
  unfold pl
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, e, c]
  field_simp; ring

theorem pl_conflict {w u u' : E} (hw : ‖w‖ = 1) (h : ⟪u, w⟫_ℝ ≠ 0) (h' : ⟪u', w⟫_ℝ ≠ 0) :
    ⟪pl w u, pl w u'⟫_ℝ = -1 ↔ ⟪u, u'⟫_ℝ = 0 := by
  rw [pl_inner hw h h']
  constructor
  · intro e
    have : ⟪u, u'⟫_ℝ / (⟪u, w⟫_ℝ * ⟪u', w⟫_ℝ) = 0 := by linarith
    exact (div_eq_zero_iff.1 this).resolve_right (mul_ne_zero h h')
  · intro e; rw [e]; norm_num

theorem pl_overlap {w u v : E} (hv : v ≠ 0) (hw : w = ‖v‖⁻¹ • v) (h : ⟪u, w⟫_ℝ ≠ 0) :
    overlap ℝ u v = wt (pl w u) := by
  have nv := norm_pos_iff.2 hv
  have w1 : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne']
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have nu := norm_pos_iff.2 hu
  have e : ⟪u, v⟫_ℝ = ‖v‖ * ⟪u, w⟫_ℝ := by rw [hw, real_inner_smul_right]; field_simp
  unfold overlap wt
  rw [← real_inner_self_eq_norm_sq (pl w u), pl_inner w1 h h, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
    sq_abs, e]
  field_simp
  ring

theorem pl_inj {w u u' : E} (_ : ⟪u, w⟫_ℝ ≠ 0) (h' : ⟪u', w⟫_ℝ ≠ 0) (e : pl w u = pl w u') :
    ∃ r : ℝ, u' = r • u := by
  refine ⟨⟪u', w⟫_ℝ * (⟪u, w⟫_ℝ)⁻¹, ?_⟩
  unfold pl at e
  have := sub_left_injective e
  rw [mul_smul, this, smul_smul, mul_inv_cancel₀ h', one_smul]

/-- `y`, `z` with inner product -1 and squared cosines that add up to 1: `z` is the point opposite to `y`. -/
theorem opposite {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {y z : P} (h : ⟪y, z⟫_ℝ = -1)
    (hs : wt y + wt z = 1) : ‖y‖ ^ 2 * ‖z‖ ^ 2 = 1 ∧ z = -((‖y‖ ^ 2)⁻¹ • y) := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have ny := norm_pos_iff.2 hy
  have h1 : ‖y‖ ^ 2 * ‖z‖ ^ 2 = 1 := by
    unfold wt at hs
    have a1 : (0:ℝ) < 1 + ‖y‖ ^ 2 := by positivity
    have a2 : (0:ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    rw [div_add_div _ _ a1.ne' a2.ne', div_eq_one_iff_eq (by positivity)] at hs
    linarith
  refine ⟨h1, ?_⟩
  have : ‖z + (‖y‖ ^ 2)⁻¹ • y‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, h, norm_smul, norm_inv, norm_pow,
      norm_norm]
    field_simp
    nlinarith
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

variable {V : Type} {x : V → E}

/-- The two other rays of a touched base that misses `v` are not orthogonal to `v`. -/
theorem Pair.not_orth (hx : IsRays x) {v : V} {t : Finset V} {y z : V} (h : Pair x v t y z) (hv : v ∉ t) :
    ⟪x y, x v⟫_ℝ ≠ 0 := by
  intro h0
  obtain ⟨α, β, e⟩ := h.plane
  rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, h.orth, mul_zero, add_zero] at h0
  have a0 : α = 0 := (mul_eq_zero.1 h0).resolve_right (inner_self_ne_zero.2 (hx.ne_zero y))
  rw [a0, zero_smul, zero_add] at e
  exact hx.not_parallel z v (fun e => hv (e ▸ h.memz)) β e

/-- The larger rays of two touched bases are not orthogonal. -/
theorem larger_not_orth (hx : IsRays x) {v : V} {t s : Finset V} (ht : IsBase x t) (hs : IsBase x s)
    (hvt : v ∉ t) (hvs : v ∉ s) {y z y' z' : V} (hP : Pair x v t y z) (hP' : Pair x v s y' z')
    (hts : t ≠ s) (h : 1 / 2 ≤ overlap ℝ (x z) (x v)) (h' : 1 / 2 ≤ overlap ℝ (x z') (x v)) (hne : z ≠ z') :
    ⟪x z, x z'⟫_ℝ ≠ 0 := by
  intro o
  have := hP.sum hx
  have := hP'.sum hx
  by_cases e : z = y'
  · by_cases e' : z' = y
    · exact hts (base_eq hx hs ht hne (e ▸ hP'.memy) hP'.memz hP.memz (e' ▸ hP.memy))
    · have := hP.symm.lt hx hvt (by rw [real_inner_comm]; exact o) e'
      linarith
  · have := hP'.symm.lt hx hvs o e
    linarith

theorem pair_low_high (hx : IsRays x) {v : V} {t : Finset V} (ht : IsBase x t) (hT : Touched x v t) :
    ∃ y z, Pair x v t y z ∧ 1 / 2 ≤ overlap ℝ (x z) (x v) := by
  obtain ⟨a, ha, hav⟩ := hT
  obtain ⟨y, z, hP⟩ := exists_pair hx ht ha hav
  have hs := hP.sum hx
  rcases le_total (overlap ℝ (x y) (x v)) (overlap ℝ (x z) (x v)) with h | h
  · exact ⟨y, z, hP, by linarith⟩
  · exact ⟨z, y, hP.symm, by linarith⟩

/-- An assignment that contains `v` and `r`, has no right angle and a 1 in every base of `F`. -/
def Both (x : V → E) (F : Set (Finset V)) (v r : V) : Prop :=
  ∃ c, NoRightAngle x c ∧ v ∈ c ∧ r ∈ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c

/-- `n` touched bases, sorted by the length of the low point `L i`: for every ray `ρ` not orthogonal to `v`,
the closure of its planar point has a conflict, or `v` and `ρ` can both be 1. -/
theorem core (hx : IsRays x) {v : V} {n : ℕ} (B : Fin n → Finset V)
    (hB : Function.Injective B) (hb : ∀ i, IsBase x (B i) ∧ v ∉ B i) (lo hi : Fin n → V)
    (hP : ∀ i, Pair x v (B i) (lo i) (hi i)) (hh : ∀ i, 1 / 2 ≤ overlap ℝ (x (hi i)) (x v))
    (hsort : Antitone fun i => ‖pl (‖x v‖⁻¹ • x v) (x (lo i))‖) :
    ∃ L : Fin n → E, Lows L ∧ ∀ ρ, ⟪x ρ, x v⟫_ℝ ≠ 0 →
      Fails L (pl (‖x v‖⁻¹ • x v) (x ρ)) ∨ Both x (Set.range B) v ρ := by
  have v0 := hx.ne_zero v
  have nv := norm_pos_iff.2 v0
  set w := ‖x v‖⁻¹ • x v with hw
  have w1 : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne']
  have nz : ∀ {u}, ⟪x u, x v⟫_ℝ ≠ 0 → ⟪x u, w⟫_ℝ ≠ 0 := by
    intro u h; rw [hw, real_inner_smul_right]; exact mul_ne_zero (inv_ne_zero nv.ne') h
  have nl := fun i => (hP i).not_orth hx (hb i).2
  have nh := fun i => (hP i).symm.not_orth hx (hb i).2
  set L : Fin n → E := fun i => pl w (x (lo i)) with hLd
  have opp : ∀ i, ‖L i‖ ^ 2 * ‖pl w (x (hi i))‖ ^ 2 = 1 ∧ pl w (x (hi i)) = -((‖L i‖ ^ 2)⁻¹ • L i) := by
    intro i
    refine opposite ((pl_conflict w1 (nz (nl i)) (nz (nh i))).2 (hP i).orth) ?_
    rw [← pl_overlap v0 hw (nz (nl i)), ← pl_overlap v0 hw (nz (nh i))]
    exact (hP i).sum hx
  have L1 : ∀ i, 1 ≤ ‖L i‖ := by
    intro i
    have h1 := hh i
    rw [pl_overlap v0 hw (nz (nh i))] at h1
    unfold wt at h1
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at h1
    have h2 := (opp i).1
    have h3 : 1 ≤ ‖L i‖ ^ 2 := by nlinarith [sq_nonneg ‖L i‖]
    by_contra h; push Not at h
    nlinarith [norm_nonneg (L i)]
  -- a point determines the ray
  have inj : ∀ {u u'}, ⟪x u, x v⟫_ℝ ≠ 0 → ⟪x u', x v⟫_ℝ ≠ 0 → pl w (x u) = pl w (x u') → u = u' := by
    intro u u' h h' e
    by_contra hne
    obtain ⟨r, hr⟩ := pl_inj (nz h) (nz h') e
    exact hx.not_parallel _ _ hne r hr
  have hL : Lows L := by
    refine ⟨L1, hsort, fun i j e => ?_⟩
    have e1 : lo i = lo j := inj (nl i) (nl j) e
    have e2 : hi i = hi j := inj (nh i) (nh j) (by rw [(opp i).2, (opp j).2, e])
    exact hB (base_eq hx (hb j).1 (hb i).1 (hP j).ne (hP j).memy (hP j).memz (e1 ▸ (hP i).memy)
      (e2 ▸ (hP i).memz))
  refine ⟨L, hL, fun ρ hρ => or_iff_not_imp_left.2 fun hk => ?_⟩
  set r := pl w (x ρ) with hr
  refine ⟨{u | u = v ∨ (⟪x u, x v⟫_ℝ ≠ 0 ∧ Closed L r (pl w (x u))) ∨ ∃ i, ¬Reach L r i ∧ u = hi i}, ?_,
    Or.inl rfl, Or.inr (Or.inl ⟨hρ, Or.inl rfl⟩), ?_⟩
  · -- closure against the remaining high points
    have mix : ∀ {u i}, ⟪x u, x v⟫_ℝ ≠ 0 → Closed L r (pl w (x u)) → ¬Reach L r i →
        ⟪x u, x (hi i)⟫_ℝ ≠ 0 := by
      intro u i h hc hi' o
      have h1 := (pl_conflict w1 (nz h) (nz (nh i))).2 o
      have Lp := hL.pos i
      rw [(opp i).2, inner_neg_right, real_inner_smul_right, neg_inj, inv_mul_eq_div,
        div_eq_one_iff_eq (by positivity)] at h1
      rcases hc with hc | ⟨j, hj, hc⟩
      · exact hi' (.direct (hc ▸ h1))
      · exact hi' (.step hj (hc ▸ h1))
    rintro p (rfl | ⟨h, hc⟩ | ⟨i, hi', rfl⟩) q (rfl | ⟨h', hc'⟩ | ⟨j, hj', rfl⟩) hne
    · exact absurd rfl hne
    · rw [real_inner_comm]; exact h'
    · rw [real_inner_comm]; exact nh j
    · exact h
    · exact fun o => hk ⟨_, _, hc, hc', (pl_conflict w1 (nz h) (nz h')).2 o⟩
    · exact mix h hc hj'
    · exact nh i
    · rw [real_inner_comm]; exact mix h' hc' hi'
    · exact larger_not_orth hx (hb i).1 (hb j).1 (hb i).2 (hb j).2 (hP i) (hP j)
        (fun e => hne (by rw [hB e])) (hh i) (hh j) hne
  · rintro _ ⟨j, rfl⟩
    by_cases h : Reach L r j
    · exact ⟨_, (hP j).memy, Or.inr (Or.inl ⟨nl j, Or.inr ⟨j, h, rfl⟩⟩)⟩
    · exact ⟨_, (hP j).memz, Or.inr (Or.inr ⟨j, h, rfl⟩)⟩

/-- The same for a finite set of touched bases, in any order. -/
theorem core_finset (hx : IsRays x) {v : V} (F : Finset (Finset V))
    (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t ∧ Touched x v t) :
    ∃ L : Fin F.card → E, Lows L ∧ ∀ ρ, ⟪x ρ, x v⟫_ℝ ≠ 0 →
      Fails L (pl (‖x v‖⁻¹ • x v) (x ρ)) ∨ Both x F v ρ := by
  classical
  have ch : ∀ t : {t // t ∈ F}, ∃ p : V × V, Pair x v t p.1 p.2 ∧ 1 / 2 ≤ overlap ℝ (x p.2) (x v) := by
    intro t
    obtain ⟨y, z, h⟩ := pair_low_high hx (hF t t.2).1 (hF t t.2).2.2
    exact ⟨(y, z), h⟩
  choose p hp using ch
  let e := F.equivFin.symm
  let f : Fin F.card → ℝ := fun i => -‖pl (‖x v‖⁻¹ • x v) (x (p (e i)).1)‖
  let σ := Tuple.sort f
  have hσ : Monotone (f ∘ σ) := Tuple.monotone_sort f
  obtain ⟨L, hL, h⟩ := core hx (v := v) (fun i => (e (σ i)).1)
    (fun i j h => σ.injective (e.injective (Subtype.ext h)))
    (fun i => ⟨(hF _ (e (σ i)).2).1, (hF _ (e (σ i)).2).2.1⟩) (fun i => (p (e (σ i))).1)
    (fun i => (p (e (σ i))).2) (fun i => (hp _).1) (fun i => (hp _).2)
    (fun i j hij => neg_le_neg_iff.1 (hσ hij))
  refine ⟨L, hL, fun ρ hρ => (h ρ hρ).imp_right ?_⟩
  rintro ⟨c, h1, h2, h3, h4⟩
  exact ⟨c, h1, h2, h3, fun t ht => h4 t ⟨σ.symm (e.symm ⟨t, ht⟩), by simp⟩⟩

theorem oneUntouched : OneUntouched := by
  classical
  intro V x v F hx hF hU hforce
  by_contra hcard
  push Not at hcard
  -- there is an untouched base
  obtain ⟨t0, ht0⟩ : ∃ t ∈ F, ¬Touched x v t := by
    by_contra h
    push Not at h
    exact touchedNeverForce x v (F : Set (Finset V)) hx
      (fun t ht => ⟨(hF t ht).1, (hF t ht).2, h t ht⟩) hforce
  obtain ⟨t0F, h0⟩ := ht0
  have others : ∀ t ∈ F.erase t0, Touched x v t := by
    intro t ht
    obtain ⟨hne, htF⟩ := Finset.mem_erase.1 ht
    by_contra h
    have : ({t, t0} : Finset (Finset V)) ⊆ {t ∈ F | ¬Touched x v t} := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact Finset.mem_filter.2 ⟨htF, h⟩
      · exact Finset.mem_filter.2 ⟨t0F, h0⟩
    have := (Finset.card_le_card this).trans (le_trans (le_of_eq (by congr)) hU)
    rw [Finset.card_pair hne] at this
    omega
  have hn : (F.erase t0).card ≤ 8 := by rw [Finset.card_erase_of_mem t0F]; omega
  obtain ⟨L, hL, h⟩ := core_finset hx (v := v) (F.erase t0) fun t ht =>
    ⟨(hF t (Finset.mem_of_mem_erase ht)).1, (hF t (Finset.mem_of_mem_erase ht)).2, others t ht⟩
  obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := Finset.card_eq_three.1 (hF t0 t0F).1.card_eq
  have hB := (hF _ t0F).1
  have hmem : ∀ i, ![a, b, d] i ∈ ({a, b, d} : Finset V) := by intro i; fin_cases i <;> simp
  have hdist : ∀ i j : Fin 3, i ≠ j → ![a, b, d] i ≠ ![a, b, d] j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    exacts [ab, ad, ab.symm, bd, ad.symm, bd.symm]
  set ρ : Fin 3 → V := ![a, b, d] with hρd
  have hρ : ∀ i, ⟪x (ρ i), x v⟫_ℝ ≠ 0 := fun i h => h0 ⟨_, hmem i, h⟩
  have oρ : ∀ i j, i ≠ j → ⟪x (ρ i), x (ρ j)⟫_ℝ = 0 := fun i j hij =>
    base_orth hB (hmem i) (hmem j) (hdist i j hij)
  have v0 := hx.ne_zero v
  have nv := norm_pos_iff.2 v0
  set w := ‖x v‖⁻¹ • x v with hw
  have w1 : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne']
  have nz : ∀ i, ⟪x (ρ i), w⟫_ℝ ≠ 0 := by
    intro i; rw [hw, real_inner_smul_right]; exact mul_ne_zero (inv_ne_zero nv.ne') (hρ i)
  -- one of the roots does not fail
  obtain ⟨k, hk⟩ : ∃ k, ¬Fails L (pl w (x (ρ k))) := by
    by_contra h
    push Not at h
    refine three_roots' hL hn (r := fun i => pl w (x (ρ i)))
      (fun i j hij => (pl_conflict w1 (nz i) (nz j)).2 (oρ i j hij)) ?_ h
    simp only [← pl_overlap v0 hw (nz _)]
    have h := ThreeSquares.baseSum (x (ρ 0)) (x (ρ 1)) (x (ρ 2)) (x v)
      ⟨hx.ne_zero _, hx.ne_zero _, hx.ne_zero _, oρ 0 1 (by decide), oρ 0 2 (by decide), oρ 1 2 (by decide)⟩ v0
    rw [Fin.sum_univ_three, overlap_real, overlap_real, overlap_real, ThreeSquares.cosSq_comm _ (x v),
      ThreeSquares.cosSq_comm _ (x v), ThreeSquares.cosSq_comm _ (x v)]
    exact h
  obtain ⟨c, hc, hvc, hkc, hall⟩ := (h (ρ k) (hρ k)).resolve_left hk
  obtain ⟨t, ht, hno⟩ := hforce c hc hvc
  by_cases et : t = {a, b, d}
  · exact hno _ (et ▸ hmem k) hkc
  · obtain ⟨u, hu, huc⟩ := hall t (Finset.mem_erase.2 ⟨et, ht⟩)
    exact hno u hu huc

end StrictOrder
