import HighMultiplicity.Raw

/-!
# The saving of 71000 for a private ray with one extra neighbour

As in 046, section 3: in a base with one such private ray and two shared rays each shared ray pays half of what is missing.  A ray in two bases can
do this out of its price (`ReflectedRepairs.centre_pay`); a high ray cannot, and we charge `35500` for each such base instead.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighMultiplicity

open Classical TriangleRules
open PatternRule TakeOver FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (mass mass_mono vv cm ex priv need lone pay Star pOne)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- What is missing in a base is at most `71000`, and `0` unless the base has exactly two shared rays. -/
lemma need_le (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {t : Finset V} (ht : t ∈ T) :
    need G T x t ≤ if (sharedIn T t).card = 2 then 71000 else 0 := by
  by_cases hl : lone G T t = ∅
  · have : need G T x t = 0 := by simp [need, hl]
    rw [this]; split_ifs <;> norm_num
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hl
  obtain ⟨vt, pv, ev, uv'⟩ := Finset.mem_filter.1 hv
  have e : lone G T t = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun u hu => by
    by_contra huv
    exact uv' u (Finset.mem_filter.1 hu).1 huv (Finset.mem_filter.1 hu).2.1⟩
  have c : sharedIn T t = t.erase v := by
    ext u; simp only [sharedIn, Finset.mem_filter, Finset.mem_erase, shared_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rintro rfl; omega, h1⟩
    · rintro ⟨h1, h2⟩
      have := uv' u h2 h1
      have : 1 ≤ (through T u).card := covered_iff.1 ⟨t, ht, h2⟩
      exact ⟨h2, by omega⟩
  have c2 : (sharedIn T t).card = 2 := by rw [c, Finset.card_erase_of_mem vt, (hT t ht).card_eq]
  rw [ite_eq_left c2]
  have := ReflectedRepairs.dl_nonneg hx hT hL pv ev
  unfold need; rw [e, Finset.sum_singleton]
  exact max_le (by linarith) (by norm_num)

/-- The price of a shared ray in `PaidInequality`. -/
noncomputable def price (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) : ℝ :=
  if mult T v = 2 then (ReflectedRepairs.uplus (most T v) (zz T v - most T v) (ex G T v) : ℝ)
    else cost (mult T v) (zz T v) (most T v) (ex G T v) + 35500 * occ T 2 v

/-- The same with any bound for the raw event of a high ray. -/
theorem shared_pay {C : ℝ} (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V}
    (hC : mult T v ≠ 2 → mass (Lo G T x v) + 35500 * occ T 2 v ≤ C)
    (h2 : mult T v = 2 → (ReflectedRepairs.uplus (most T v) (zz T v - most T v) (ex G T v) : ℝ) ≤ C) :
    mass (Star G T x v) + ∑ s ∈ through T v, need G T x s / 2 ≤ C := by
  by_cases h : mult T v = 2
  · obtain ⟨s, t, hst, e, e1, e2, hle⟩ := two_type h
    have := ReflectedRepairs.centre_pay ReflectedRepairs.reflection_estimates hx hT hL hst e
      (ReflectedRepairs.table ReflectedRepairs.two_centre_bounds hx hT hL hst e)
    change _ ≤ ((ReflectedRepairs.ups (cm T s v) (cm T t v) (ex G T v) : ℕ) : ℝ) at this
    unfold ReflectedRepairs.ups at this
    rw [max_eq_left hle, min_eq_right hle, e1, e2] at this
    rw [e, Finset.sum_pair hst]; linarith [h2 h]
  · have s1 := ReflectedRepairs.mass_star_le (G := G) (T := T) (x := x) v
    have s2 : ∑ s ∈ through T v, need G T x s / 2 ≤ 35500 * occ T 2 v := by
      refine (Finset.sum_le_sum fun s hs => div_le_div_of_nonneg_right (need_le hx hT hL (mem_through.1 hs).1) zero_le_two).trans ?_
      unfold occ
      rw [← Finset.sum_div, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; linarith
    linarith [hC h]

/-- The sum over all rays, with prices `C` for the shared ones. -/
theorem paid_sum {C : V → ℝ} (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    (hG : GraphUncolourable G T) (hC : ∀ v, Shared T v → mass (Star G T x v) + ∑ s ∈ through T v, need G T x s / 2 ≤ C v) :
    (10 : ℝ) ^ 7 ≤ ∑ v ∈ priv T, pay (ex G T v) + ∑ v with Shared T v, C v := by
  have h := ReflectedRepairs.cover_star hx hT hG
  have h1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (Star G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [ReflectedRepairs.sum_split] at h1
  have p1 : ∑ v ∈ priv T, mass (Star G T x v) ≤ ∑ v ∈ priv T, pay (ex G T v) + ∑ t ∈ T, need G T x t := by
    rw [ReflectedRepairs.sum_priv, ReflectedRepairs.sum_priv, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht => ReflectedRepairs.base_pay ReflectedRepairs.reflection_estimates hx hT hL ht
  have p2 : ∑ v with Shared T v, mass (Star G T x v) + ∑ v with Shared T v, ∑ s ∈ through T v, need G T x s / 2 ≤
      ∑ v with Shared T v, C v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hv => hC v (Finset.mem_filter.1 hv).2
  have p3 : ∑ t ∈ T, need G T x t ≤ ∑ v with Shared T v, ∑ s ∈ through T v, need G T x s / 2 := by
    rw [sum_swap (T := T) (Shared T) fun _ s => need G T x s / 2]
    exact Finset.sum_le_sum fun t ht => ReflectedRepairs.need_two hT ht
  linarith

/-- **(1) of 046f with the saving (3).** -/
theorem paid : PaidInequality := by
  intro V _ x G T hx hT hL hG
  have h := paid_sum hx hT hL hG (C := price G T) fun v hv => shared_pay hx hT hL
    (fun h => by unfold price; rw [ite_eq_right h]; linarith [lo_cost hx hT hL hv])
    (fun h => by unfold price; rw [ite_eq_left h])
  rw [ReflectedRepairs.sum_pay, sum_vv] at h
  unfold price at h
  linarith

end HighMultiplicity
