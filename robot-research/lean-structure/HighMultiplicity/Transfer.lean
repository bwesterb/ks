import HighMultiplicity.Paid

/-!
# A better way to distribute the saving of 71000 (not in the text)

In a base with one private ray with `m = 1` and two shared rays, a shared ray in only two bases can pay *everything* that is missing (046 lets it pay half).
Only at type `1 0` with `m = 1` this costs `35500` more than the table of 046.  So a high ray has to pay only in the bases with two high rays.  This
replaces the table of savings of 046f, section 3.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighMultiplicity

open Classical TriangleRules
open PatternRule TakeOver FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (mass mass_mono vv cm ex priv need lone pay Star pOne us sav)

lemma ten {m z : ℕ} (hz : z ≤ 2) (h : m + z ≠ 0) (h1 : z = 0 → 1 ≤ m) :
    vv (m + 1) + (m + z) * 400 + 142000 ≤ us z 1 m + 2 * tenth z 1 := by
  by_cases h4 : 4 ≤ m + 1 + z
  · have : us z 1 m = (m + 1 + z) * 155524 := by
      unfold us
      rcases Nat.le_total 1 z with h | h
      · rw [max_eq_left h, min_eq_right h, ReflectedRepairs.uu_big (by omega)]; ring
      · rw [max_eq_right h, min_eq_left h, ReflectedRepairs.uu_big (by omega)]
    rw [this]; unfold vv
    rcases Nat.lt_or_ge m 1 with h1 | h1
    · omega
    · rw [min_eq_right (by omega)]; omega
  · have : m ≤ 2 := by omega
    interval_cases z <;> interval_cases m <;> first | omega | decide

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- **A ray in two bases pays all that is missing in both.** -/
theorem full_pay (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {a : V} {s t : Finset V} (hst : s ≠ t) (h : through T a = {s, t}) (hA : cm T s a + cm T t a = 1 → 1 ≤ ex G T a) :
    mass (Star G T x a) + need G T x s + need G T x t ≤ us (cm T s a) (cm T t a) (ex G T a) + tenth (cm T s a) (cm T t a) := by
  have hU := ReflectedRepairs.table ReflectedRepairs.two_centre_bounds hx hT hL hst h
  have hs : s ∈ through T a := by rw [h]; simp
  have ht : t ∈ through T a := by rw [h]; simp
  have sh : Shared T a := shared_iff.2 (by rw [h, Finset.card_pair hst])
  have q1 := ReflectedRepairs.request ReflectedRepairs.reflection_estimates hx hT hL hst h
  have q2 := ReflectedRepairs.request ReflectedRepairs.reflection_estimates hx hT hL hst.symm (h.trans (Finset.pair_comm _ _))
  have sv := ReflectedRepairs.star_sav (G := G) (x := x) hst hs
  have s1 := ReflectedRepairs.sav_nonneg (G := G) (T := T) (x := x) a s
  have s2 := ReflectedRepairs.sav_nonneg (G := G) (T := T) (x := x) a t
  have i2 : cm T s a ≤ 2 := cm_le_two hT sh hs
  have j2 : cm T t a ≤ 2 := cm_le_two hT sh ht
  change mass (Lo G T x a) ≤ ((us (cm T s a) (cm T t a) (ex G T a) : ℕ) : ℝ) at hU
  change need G T x t = 0 ∨ ∃ d, 0 ≤ d ∧ d ≤ 71000 ∧ need G T x t = 71000 - d ∧ cm T t a = 1 ∧
      mass (Lo G T x a) - vv (ex G T a + 1) - ((ex G T a : ℝ) + cm T s a) * (d + 400) ≤ 2 * sav G T x a t at q1
  change need G T x s = 0 ∨ ∃ d, 0 ≤ d ∧ d ≤ 71000 ∧ need G T x s = 71000 - d ∧ cm T s a = 1 ∧
      mass (Lo G T x a) - vv (ex G T a + 1) - ((ex G T a : ℝ) + cm T t a) * (d + 400) ≤ 2 * sav G T x a s at q2
  generalize cm T s a = i at *
  generalize cm T t a = j at *
  generalize ex G T a = m at *
  generalize mass (Lo G T x a) = P at *
  -- both numerical facts
  have key : ∀ i : ℕ, i ≤ 2 → (i + 1 = 1 → 1 ≤ m) → (vv (m + 1) + (m + i) * 400 + 142000 : ℝ) ≤ us i 1 m + 2 * tenth i 1 ∧
      (vv (m + 1) + (m + i) * 71400 : ℝ) ≤ us i 1 m := fun i hi h1 => by
    have a := ten (m := m) hi (by omega) (by omega)
    have b := ReflectedRepairs.nine (m := m) hi (by omega)
    rw [ReflectedRepairs.us_comm] at b
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  have sym : ∀ i j, (us i j m : ℝ) = us j i m ∧ (tenth i j : ℝ) = tenth j i := fun i j =>
    ⟨by rw [ReflectedRepairs.us_comm], by unfold tenth; rw [max_comm, min_comm]⟩
  have t0 : (0:ℝ) ≤ tenth i j := Nat.cast_nonneg _
  -- one request
  have one : ∀ i : ℕ, i ≤ 2 → (i + 1 = 1 → 1 ≤ m) → ∀ d S : ℝ, 0 ≤ d → d ≤ 71000 → P ≤ us i 1 m →
      P - vv (m + 1) - ((m : ℝ) + i) * (d + 400) ≤ 2 * S → P - S + (71000 - d) ≤ us i 1 m + tenth i 1 := by
    intro i hi h1 d S d0 d1 hP hS
    obtain ⟨a, b⟩ := key i hi h1
    have t0 : (0:ℝ) ≤ tenth i 1 := Nat.cast_nonneg _
    have c : (vv (m + 1) + ((m:ℝ) + i) * (d + 400) + 142000 - 2 * d : ℝ) ≤ us i 1 m + 2 * tenth i 1 := by
      have : (71000 : ℝ) * (vv (m + 1) + ((m:ℝ) + i) * (d + 400) + 142000 - 2 * d) =
        (71000 - d) * (vv (m + 1) + (m + i) * 400 + 142000) + d * (vv (m + 1) + (m + i) * 71400) := by ring
      have p1 := mul_le_mul_of_nonneg_left a (sub_nonneg.2 d1)
      have p2 := mul_le_mul_of_nonneg_left b d0
      nlinarith
    linarith
  rcases q1 with n1 | ⟨d, d0, d1, n1, rfl, k1⟩ <;> rcases q2 with n2 | ⟨e, e0, e1, n2, rfl, k2⟩
  · rw [n1, n2]; linarith
  · rw [n1, n2, (sym _ _).1, (sym _ _).2]
    rw [(sym _ _).1] at hU
    have := one j j2 (by omega) e _ e0 e1 hU k2
    linarith
  · rw [n1, n2]
    have := one i i2 (by omega) d _ d0 d1 hU k1
    linarith
  · rw [n1, n2]
    obtain ⟨a, b⟩ := key 1 (by norm_num) (by omega)
    have t11 : (tenth 1 1 : ℝ) = 0 := by norm_num [tenth]
    rw [t11] at a ⊢
    push_cast at a b k1 k2
    have hd : 0 ≤ d + e := by linarith
    have hd' : d + e ≤ 142000 := by linarith
    have c : (vv (m + 1) + ((m:ℝ) + 1) * ((d + e) / 2 + 400) + 142000 - (d + e) : ℝ) ≤ us 1 1 m := by
      have : (142000 : ℝ) * (vv (m + 1) + ((m:ℝ) + 1) * ((d + e) / 2 + 400) + 142000 - (d + e)) =
        (142000 - (d + e)) * (vv (m + 1) + (m + 1) * 400 + 142000) + (d + e) * (vv (m + 1) + (m + 1) * 71400) := by ring
      have p1 := mul_le_mul_of_nonneg_left a (sub_nonneg.2 hd')
      have p2 := mul_le_mul_of_nonneg_left b hd
      nlinarith
    linarith

/-- The part of the missing amount in `s` that the shared ray `v` pays. -/
noncomputable def part (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) (s : Finset V) : ℝ :=
  if mult T v = 2 then need G T x s else if ∀ u ∈ sharedIn T s, mult T u ≠ 2 then need G T x s / 2 else 0

lemma part_nonneg (v : V) (s : Finset V) : 0 ≤ part G T x v s := by
  have := ReflectedRepairs.need_nonneg (G := G) (T := T) (x := x) s
  unfold part; split_ifs <;> linarith

/-- Together the shared rays of a base pay what is missing. -/
lemma part_sum (hT : ∀ t ∈ T, G.IsNClique 3 t) {t : Finset V} (ht : t ∈ T) :
    need G T x t ≤ ∑ v ∈ t with Shared T v, part G T x v t := by
  by_cases h : ∀ u ∈ sharedIn T t, mult T u ≠ 2
  · refine (ReflectedRepairs.need_two hT ht).trans (Finset.sum_le_sum fun v hv => ?_)
    unfold part
    rw [ite_eq_right (h v hv), ite_eq_left h]
  · push Not at h
    obtain ⟨u, hu, h2⟩ := h
    have := Finset.single_le_sum (f := fun v => part G T x v t) (fun v _ => part_nonneg v t) hu
    refine le_trans (le_of_eq ?_) this
    unfold part; rw [ite_eq_left h2]

/-- The sum over all rays; `C` bounds what a shared ray costs and pays. -/
theorem part_total {C : V → ℝ} (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    (hG : GraphUncolourable G T) (hC : ∀ v, Shared T v → mass (Star G T x v) + ∑ s ∈ through T v, part G T x v s ≤ C v) :
    (10 : ℝ) ^ 7 ≤ ∑ v ∈ priv T, pay (ex G T v) + ∑ v with Shared T v, C v := by
  have h := ReflectedRepairs.cover_star hx hT hG
  have h1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (Star G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [ReflectedRepairs.sum_split] at h1
  have p1 : ∑ v ∈ priv T, mass (Star G T x v) ≤ ∑ v ∈ priv T, pay (ex G T v) + ∑ t ∈ T, need G T x t := by
    rw [ReflectedRepairs.sum_priv, ReflectedRepairs.sum_priv, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht => ReflectedRepairs.base_pay ReflectedRepairs.reflection_estimates hx hT hL ht
  have p2 : ∑ v with Shared T v, mass (Star G T x v) + ∑ v with Shared T v, ∑ s ∈ through T v, part G T x v s ≤
      ∑ v with Shared T v, C v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hv => hC v (Finset.mem_filter.1 hv).2
  have p3 : ∑ t ∈ T, need G T x t ≤ ∑ v with Shared T v, ∑ s ∈ through T v, part G T x v s := by
    rw [sum_swap (T := T) (Shared T) fun v s => part G T x v s]
    exact Finset.sum_le_sum fun t ht => part_sum hT ht
  linarith

/-- What a ray in two bases costs and pays. -/
theorem two_pays (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V} (h : mult T v = 2)
    (hA : zz T v = 1 → 1 ≤ ex G T v) : mass (Star G T x v) + ∑ s ∈ through T v, part G T x v s ≤
      ReflectedRepairs.uu (most T v) (zz T v - most T v) (ex G T v) + tenth (most T v) (zz T v - most T v) := by
  obtain ⟨s, t, hst, e, e1, e2, hle⟩ := two_type h
  have z : zz T v = cm T s v + cm T t v := by unfold zz; rw [e, Finset.sum_pair hst]
  have := full_pay hx hT hL hst e (fun h' => hA (by omega))
  rw [e, Finset.sum_pair hst]
  unfold part; rw [ite_eq_left h, ite_eq_left h]
  unfold us at this
  rw [max_eq_left hle, min_eq_right hle, e1, e2] at this
  linarith

/-- What a high ray pays. -/
theorem high_pays (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V} (h : mult T v ≠ 2) :
    mass (Star G T x v) + ∑ s ∈ through T v, part G T x v s ≤ mass (Lo G T x v) + 35500 * both T v := by
  have s1 := ReflectedRepairs.mass_star_le (G := G) (T := T) (x := x) v
  have s2 : ∑ s ∈ through T v, part G T x v s ≤ 35500 * both T v := by
    have : ∀ s ∈ through T v, part G T x v s ≤ if (sharedIn T s).card = 2 ∧ ∀ u ∈ sharedIn T s, mult T u ≠ 2 then 35500 else 0 :=
      fun s hs => by
        have := need_le hx hT hL (mem_through.1 hs).1
        unfold part; rw [ite_eq_right h]
        by_cases a : ∀ u ∈ sharedIn T s, mult T u ≠ 2
        · rw [ite_eq_left a]
          by_cases b : (sharedIn T s).card = 2
          · rw [ite_eq_left b] at this; rw [ite_eq_left ⟨b, a⟩]; linarith
          · rw [ite_eq_right b] at this; rw [ite_eq_right fun h => b h.1]; linarith
        · rw [ite_eq_right a, ite_eq_right fun h => a h.2]
    refine (Finset.sum_le_sum this).trans ?_
    unfold both
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; linarith
  linarith

lemma both_le_occ (v : V) : both T v ≤ occ T 2 v :=
  Finset.card_le_card fun t ht => by
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 ht; exact Finset.mem_filter.2 ⟨h1, h2⟩

/-- `both v ≤ L - (r - 2)`: each such base has a different second high ray. -/
lemma both_le (hL : Linear T) {v : V} (hv : Shared T v) : both T v + mult T v ≤ excess T + 2 := by
  set S := (through T v).filter fun t => (sharedIn T t).card = 2 ∧ ∀ u ∈ sharedIn T t, mult T u ≠ 2 with hS
  have q : ∀ t ∈ S, ∃ u, u ∈ t ∧ u ≠ v ∧ Shared T u ∧ mult T u ≠ 2 := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
    have : v ∈ sharedIn T t := Finset.mem_filter.2 ⟨(mem_through.1 h1).2, hv⟩
    obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by omega : 1 < (sharedIn T t).card) v
    exact ⟨u, (Finset.mem_filter.1 hu).1, huv, (Finset.mem_filter.1 hu).2, h3 u hu⟩
  have : Nonempty V := ⟨v⟩
  choose! f hf using q
  set H := (Finset.univ.filter (Shared T)).erase v with hH
  have c1 : S.card ≤ ∑ u ∈ H, (mult T u - 2) := by
    have inj : Set.InjOn f S := fun s hs t ht e => by
      obtain ⟨a1, a2, -⟩ := hf s hs
      obtain ⟨b1, b2, -⟩ := hf t ht
      have ms := mem_through.1 (Finset.mem_filter.1 hs).1
      have mt := mem_through.1 (Finset.mem_filter.1 ht).1
      exact hL.eq ms.1 mt.1 a2 a1 ms.2 (e ▸ b1) mt.2
    rw [← Finset.card_image_of_injOn inj, Finset.card_eq_sum_ones]
    refine (Finset.sum_le_sum fun u hu => ?_).trans (Finset.sum_le_sum_of_subset (f := fun u => mult T u - 2) fun u hu => ?_)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, -, h3, h4⟩ := hf t ht
      have := shared_iff.1 h3
      change 2 ≤ mult T (f t) at this
      change 1 ≤ mult T (f t) - 2; omega
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, h2, h3, -⟩ := hf t ht
      exact Finset.mem_erase.2 ⟨h2, by simpa using h3⟩
  have c2 := Finset.add_sum_erase (Finset.univ.filter (Shared T)) (fun u => mult T u - 2) (show v ∈ _ by simpa using hv)
  have := shared_iff.1 hv
  change 2 ≤ mult T v at this
  change mult T v - 2 + ∑ u ∈ H, (mult T u - 2) = excess T at c2
  change S.card + _ ≤ _
  omega

/-- **(1) of 046f with the better distribution.** -/
theorem sharper : SharperInequality := by
  intro V _ x G T hx hT hL hG hA
  have h := part_total hx hT hL hG (C := fun v => if mult T v = 2 then
      (ReflectedRepairs.uu (most T v) (zz T v - most T v) (ex G T v) : ℝ) + tenth (most T v) (zz T v - most T v)
    else cost (mult T v) (zz T v) (most T v) (ex G T v) + 35500 * both T v) fun v hv => by
      by_cases h : mult T v = 2
      · simp only [h, ite_true]; have := two_pays hx hT hL h (hA.2 v h); exact this
      · simp only [h, ite_false]; linarith [high_pays (G := G) hx hT hL h, lo_cost hx hT hL hv]
  rw [ReflectedRepairs.sum_pay, sum_vv] at h
  linarith

end HighMultiplicity
