import HighReflections.Fine

/-!
# Exactly one private ray with one extra neighbour, all others with two

In the two cases that need this the shared rays have `M = 1` extra neighbour together.  If the private ray with `m = 1` has a private mate, these two save
`130524` together, not only `71000`.  Otherwise it lies in the only base with two shared rays, and the savings of these two are added.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace HighReflections

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule HighMultiplicity
open ReflectedRepairs (mass mass_mono cm ex priv pay need lone Star sav sav_nonneg pOne surplus vv us uu mem_priv)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {n N L Em : ℕ}

/-- **Two private rays of a base** with one and two extra neighbours. -/
lemma pair_save (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {a v : V} {t : Finset V} (ha : t ∈ through T a)
    (hv : v ∈ t) (hva : v ≠ a) (pa : (through T a).card = 1) (pv : (through T v).card = 1) (ea : ex G T a = 2) (ev : ex G T v = 1) :
    mass (Star G T x a) + mass (Star G T x v) ≤ 336048 := by
  have f := ReflectedRepairs.save_private ReflectedRepairs.reflection_estimates hx hT hL ha hv hva pa pv ev
  have la := ReflectedRepairs.lo_private hx hT hL pa
  have sv := ReflectedRepairs.mass_star_le (G := G) (T := T) (x := x) v
  change (ext G T a).card = 2 at ea
  rw [ea] at f la
  norm_num [vv] at la f
  have ld : mass (Lo G T x v) = 155524 - ReflectedRepairs.dl G T x v := by unfold ReflectedRepairs.dl; ring
  rcases le_or_gt 71000 (ReflectedRepairs.dl G T x v) with hd | hd
  · linarith [f.1]
  · linarith [(f.2 hd).1]

/-- The winners with what the private rays pay and what is missing. -/
lemma need_total (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hG : GraphUncolourable G T) :
    (10 : ℝ) ^ 7 ≤ ∑ v ∈ priv T, pay (ex G T v) + ∑ t ∈ T, need G T x t + ∑ v with Shared T v, mass (Star G T x v) := by
  have h := ReflectedRepairs.cover_star hx hT hG
  have h1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (Star G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [ReflectedRepairs.sum_split] at h1
  have p1 : ∑ v ∈ priv T, mass (Star G T x v) ≤ ∑ v ∈ priv T, pay (ex G T v) + ∑ t ∈ T, need G T x t := by
    rw [ReflectedRepairs.sum_priv, ReflectedRepairs.sum_priv, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht => ReflectedRepairs.base_pay ReflectedRepairs.reflection_estimates hx hT hL ht
  linarith

/-- The improved form of (1), for `M = 1`. -/
def Better (G : SimpleGraph V) (T : Finset (Finset V)) (L Em : ℕ) (X : ℤ) : Prop :=
  -∑ v with Shared T v, C2 false L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) ≤ 2 * 155524 * ((2 * Em - 1 : ℕ) : ℤ) - 2 * 10 ^ 7 - X

/-- What is known if the improvement fails. -/
structure Alone (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) (t : Finset V) : Prop where
  pv : v ∈ priv T
  tT : t ∈ T
  vt : v ∈ t
  ev : ex G T v = 1
  oth : ∀ u ∈ priv T, u ≠ v → ex G T u = 2
  c2 : (sharedIn T t).card = 2
  H0 : surplus G T = 0
  p1 : pOne G T = 1

theorem lone_cases (h : Sys x G T n N L Em) (hM : ∑ v with Shared T v, ex G T v = 1) (hE : Em = (priv T).card) :
    Better G T L Em 258568 ∨ (∃ v t, Alone G T v t) ∧ ∑ v ∈ priv T, ex G T v = 2 * Em - 1 := by
  have e : ∑ v ∈ priv T, ex G T v + ∑ v with Shared T v, ex G T v = 2 * numExtra G T := by
    have := ReflectedRepairs.sum_ex (G := G) (T := T); exact_mod_cast this
  obtain ⟨e1, e2, e3⟩ := h.ends
  have q0 := offer_raw h.pos h.base h.lin h.unc h.act false
  have sv0 : ((sv false : ℕ) : ℤ) = 0 := rfl
  rw [h.hL, sv0] at q0
  simp only [← Nat.cast_sum] at q0
  unfold Better
  by_cases c : ∑ v ∈ priv T, ex G T v = 2 * Em - 1 ∧ surplus G T = 0
  swap
  · left; omega
  obtain ⟨d1, H0⟩ := c
  have p1 : pOne G T = 1 := by omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 p1
  have mv : ∀ u, u ∈ priv T → ex G T u = 1 → u = v := fun u hu e => by
    have : u ∈ (priv T).filter fun v => ex G T v = 1 := Finset.mem_filter.2 ⟨hu, e⟩
    rw [hv] at this; exact Finset.mem_singleton.1 this
  obtain ⟨pv, ev⟩ := Finset.mem_filter.1 (show v ∈ (priv T).filter fun v => ex G T v = 1 by rw [hv]; simp)
  have oth : ∀ u ∈ priv T, u ≠ v → ex G T u = 2 := fun u hu n => by
    have a := h.act.1 u hu
    have b : ex G T u ≠ 1 := fun e => n (mv u hu e)
    have c := Finset.single_le_sum (f := fun v => ex G T v - 2) (fun _ _ => Nat.zero_le _) hu
    change ex G T u - 2 ≤ surplus G T at c
    omega
  have tv := mem_priv.1 pv
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 tv
  obtain ⟨tT, vt⟩ := mem_through.1 (show t ∈ through T v by rw [ht]; simp)
  by_cases pr : ∃ a ∈ t, a ≠ v ∧ a ∈ priv T
  · left
    obtain ⟨a, at', av, pa⟩ := pr
    have s := pair_save h.pos h.base h.lin (x := x) (mem_through.2 ⟨tT, at'⟩) vt av.symm (mem_priv.1 pa) tv (oth a pa av) ev
    have hc := ReflectedRepairs.cover_star h.pos h.base h.unc
    have h1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (Star G T x v) := by
      unfold mass; rw [← Finset.mul_sum]; linarith
    rw [ReflectedRepairs.sum_split] at h1
    have s1 : ∑ u ∈ priv T, mass (Star G T x u) ≤ ∑ u ∈ priv T, (vv (ex G T u) : ℝ) - 130524 := by
      have av' : a ∈ (priv T).erase v := Finset.mem_erase.2 ⟨av, pa⟩
      rw [← Finset.add_sum_erase _ _ pv, ← Finset.add_sum_erase _ _ av', ← Finset.add_sum_erase _ (fun u => (vv (ex G T u) : ℝ)) pv,
        ← Finset.add_sum_erase _ (fun u => (vv (ex G T u) : ℝ)) av', ev, oth a pa av]
      have r : ∑ u ∈ ((priv T).erase v).erase a, mass (Star G T x u) ≤ ∑ u ∈ ((priv T).erase v).erase a, (vv (ex G T u) : ℝ) :=
        Finset.sum_le_sum fun u hu => (ReflectedRepairs.mass_star_le u).trans
          (ReflectedRepairs.lo_private h.pos h.base h.lin (mem_priv.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))))
      norm_num [vv] at r ⊢; linarith
    have s2 : 2 * ∑ v with Shared T v, mass (Star G T x v) ≤
        ∑ v with Shared T v, (C2 false L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v hv => by
        have := cost_raw h.pos h.base h.lin (Finset.mem_filter.1 hv).2 L (G := G)
        have := ReflectedRepairs.mass_star_le (G := G) (T := T) (x := x) v; linarith
    have s3 := sum_vv (G := G) (T := T)
    rw [H0] at s3
    have s4 : ∑ v ∈ priv T, (ex G T v : ℝ) = ((2 * Em - 1 : ℕ) : ℝ) := by rw [← d1]; push_cast; rfl
    rw [s4] at s3
    have : -∑ v with Shared T v, (C2 false L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) : ℝ) ≤ 2 * 155524 * ((2 * Em - 1 : ℕ) : ℝ) - 2 * 10 ^ 7 - 258568 := by
      push_cast at s3 ⊢; linarith
    exact_mod_cast this
  · right
    push Not at pr
    refine ⟨⟨v, t, pv, tT, vt, ev, oth, ?_, H0, p1⟩, d1⟩
    have e : sharedIn T t = t.erase v := by
      ext u; unfold sharedIn; rw [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun e => (Finset.mem_filter.1 pv).2.2 (e ▸ h2), h1⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        by_contra hs
        exact pr u h2 h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨t, tT, h2⟩, hs⟩)
    rw [e, Finset.card_erase_of_mem vt, (h.base t tT).card_eq]

/-- Only the base `t` of the ray `v` can miss anything. -/
lemma Alone.need_zero {v : V} {t s : Finset V} (h : Alone G T v t) (hs : s ≠ t) (hs' : s ∈ T) : need G T x s = 0 := by
  have : lone G T s = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
    obtain ⟨us, h1, h2, -⟩ := Finset.mem_filter.1 hu
    have pu : u ∈ priv T := mem_priv.2 h1
    have : u = v := by by_contra n; have := h.oth u pu n; change (ext G T u).card = 2 at this; omega
    subst this
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h1
    have a : s ∈ through T u := mem_through.2 ⟨hs', us⟩
    have b : t ∈ through T u := mem_through.2 ⟨h.tT, h.vt⟩
    rw [hr, Finset.mem_singleton] at a b
    exact hs (a.trans b.symm)
  simp [need, this]

/-- From the two rays of the base `t` to the whole inequality. -/
lemma better_of (h : Sys x G T n N L Em) {v : V} {t : Finset V} (ha : Alone G T v t) (hd : ∑ v ∈ priv T, ex G T v = 2 * Em - 1) {u y : V}
    (hu : Shared T u) (hy : Shared T y) (huy : u ≠ y) {X : ℤ}
    (hX : 2 * need G T x t + 2 * mass (Star G T x u) + 2 * mass (Star G T x y) ≤ C2 false L (mult T u) (occ T 2 u) (occ T 3 u) (ex G T u) +
      C2 false L (mult T y) (occ T 2 y) (occ T 3 y) (ex G T y) + 142000 - X) : Better G T L Em X := by
  have a := need_total h.pos h.base h.lin h.unc
  rw [Finset.sum_eq_single_of_mem t ha.tT fun s hs n => ha.need_zero n hs, ReflectedRepairs.sum_pay, sum_vv, ha.H0, ha.p1] at a
  have s4 : ∑ v ∈ priv T, (ex G T v : ℝ) = ((2 * Em - 1 : ℕ) : ℝ) := by rw [← hd]; push_cast; rfl
  rw [s4] at a
  have mu : u ∈ Finset.univ.filter (Shared T) := by simpa using hu
  have my : y ∈ (Finset.univ.filter (Shared T)).erase u := Finset.mem_erase.2 ⟨huy.symm, by simpa using hy⟩
  have r : ∑ v ∈ ((Finset.univ.filter (Shared T)).erase u).erase y, 2 * mass (Star G T x v) ≤
      ∑ v ∈ ((Finset.univ.filter (Shared T)).erase u).erase y, (C2 false L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) : ℝ) :=
    Finset.sum_le_sum fun v hv => by
      have := cost_raw h.pos h.base h.lin (Finset.mem_filter.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))).2 L (G := G)
      have := ReflectedRepairs.mass_star_le (G := G) (T := T) (x := x) v; linarith
  rw [← Finset.mul_sum] at r
  rw [← Finset.add_sum_erase _ _ mu, ← Finset.add_sum_erase _ _ my] at a
  unfold Better
  rw [← Finset.add_sum_erase _ _ mu, ← Finset.add_sum_erase _ _ my]
  have : -((C2 false L (mult T u) (occ T 2 u) (occ T 3 u) (ex G T u) : ℝ) + ((C2 false L (mult T y) (occ T 2 y) (occ T 3 y) (ex G T y) : ℝ) +
      ∑ v ∈ ((Finset.univ.filter (Shared T)).erase u).erase y, (C2 false L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) : ℝ))) ≤
      2 * 155524 * ((2 * Em - 1 : ℕ) : ℝ) - 2 * 10 ^ 7 - X := by
    push_cast at a ⊢; linarith
  exact_mod_cast this

/-- The savings at a high ray of type `(r, 1, 1)`. -/
lemma drops : ∀ r < 8, 3 ≤ r → (115792 : ℤ) ≤ (hN r 3 2 0 : ℤ) - low2 (r - 1) 2 2 1 - 1600 := by decide +kernel

attribute [local irreducible] hN low2

lemma drops' {r : ℕ} (h3 : 3 ≤ r) (h8 : r < 8) : (115792 : ℝ) ≤ (hN r 3 2 0 : ℝ) - low2 (r - 1) 2 2 1 - 1600 := by
  have := (Int.cast_le (R := ℝ)).2 (drops r h8 h3)
  push_cast at this; exact this

/-- **The private ray in the only base with two shared rays**: one base with two and one with three shared rays, four shared rays. -/
theorem lone_mixed (h : Sys x G T n N L Em) (hM : ∑ v with Shared T v, ex G T v = 1) (hd : ∑ v ∈ priv T, ex G T v = 2 * Em - 1) (hL5 : L ≤ 5)
    (h2 : bases T 2 = 1) (h3 : bases T 3 = 1) (h4 : numSh T = 4) {v : V} {t : Finset V} (ha : Alone G T v t) :
    Better G T L Em 100000 ∨ ∀ u, Shared T u → ¬(mult T u = 2 ∧ occ T 2 u = 1 ∧ occ T 3 u = 0) := by
  have o2 := fun u => (occ_le (T := T) 2 u).trans h2.le
  have o3 := fun u => (occ_le (T := T) 3 u).trans h3.le
  -- a ray with a base of either kind
  obtain ⟨u, hu, u2, u3⟩ : ∃ u, Shared T u ∧ occ T 2 u = 1 ∧ occ T 3 u = 1 := by
    by_contra no
    push Not at no
    have a := sum_occ (T := T) 2
    have b := sum_occ (T := T) 3
    have c : ∑ v with Shared T v, (occ T 2 v + occ T 3 v) ≤ (Finset.univ.filter (Shared T)).card • 1 :=
      Finset.sum_le_card_nsmul _ _ _ fun v hv => by have := no v (Finset.mem_filter.1 hv).2; have := o2 v; have := o3 v; omega
    rw [Finset.sum_add_distrib, a, b, h2, h3, smul_eq_mul] at c
    change _ ≤ numSh T * 1 at c; omega
  have inT : ∀ {w}, 1 ≤ occ T 2 w → w ∈ t := fun {w} hw => by
    obtain ⟨s, hs⟩ := Finset.card_pos.1 hw
    obtain ⟨hs, cs⟩ := Finset.mem_filter.1 hs
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h2
    have a : s ∈ T.filter fun t => (sharedIn T t).card = 2 := Finset.mem_filter.2 ⟨(mem_through.1 hs).1, cs⟩
    have b : t ∈ T.filter fun t => (sharedIn T t).card = 2 := Finset.mem_filter.2 ⟨ha.tT, ha.c2⟩
    rw [hr, Finset.mem_singleton] at a b
    rw [b, ← a]; exact (mem_through.1 hs).2
  have ut := inT u2.ge
  obtain ⟨y, hy, yu⟩ := Finset.exists_mem_ne (by rw [ha.c2]; norm_num : 1 < (sharedIn T t).card) u
  obtain ⟨yt, sy⟩ := Finset.mem_filter.1 hy
  have tu : t ∈ through T u := mem_through.2 ⟨ha.tT, ut⟩
  have ty : t ∈ through T y := mem_through.2 ⟨ha.tT, yt⟩
  have only : ∀ w, Shared T w → w ∈ t → w = u ∨ w = y := fun w hw wt => by
    by_contra n
    push Not at n
    have : ({w, u, y} : Finset V) ⊆ sharedIn T t := fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      exacts [Finset.mem_filter.2 ⟨wt, hw⟩, Finset.mem_filter.2 ⟨ut, hu⟩, hy]
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨w, u, y, n.1, n.2, yu.symm, rfl⟩, ha.c2] at this; omega
  have y2 : occ T 2 y = 1 := le_antisymm (o2 y) (Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ty, ha.c2⟩⟩)
  have y3 : occ T 3 y = 0 := by
    by_contra c
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero c)
    obtain ⟨s', hs'⟩ := Finset.card_pos.1 (by omega : 0 < occ T 3 u)
    obtain ⟨hs, cs⟩ := Finset.mem_filter.1 hs
    obtain ⟨hs', cs'⟩ := Finset.mem_filter.1 hs'
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h3
    have a : s ∈ T.filter fun t => (sharedIn T t).card = 3 := Finset.mem_filter.2 ⟨(mem_through.1 hs).1, cs⟩
    have b : s' ∈ T.filter fun t => (sharedIn T t).card = 3 := Finset.mem_filter.2 ⟨(mem_through.1 hs').1, cs'⟩
    rw [hr, Finset.mem_singleton] at a b
    have e : s = s' := a.trans b.symm
    subst e
    have := h.lin.eq (mem_through.1 hs).1 ha.tT yu (mem_through.1 hs).2 (mem_through.1 hs').2 yt ut
    subst this
    have := ha.c2; omega
  have ru := cost_raw (G := G) h.pos h.base h.lin hu L (x := x)
  have ry := cost_raw (G := G) h.pos h.base h.lin sy L (x := x)
  have su := ReflectedRepairs.mass_star_le (G := G) (T := T) (x := x) u
  have sy' := ReflectedRepairs.mass_star_le (G := G) (T := T) (x := x) y
  have hu2 : 2 ≤ mult T u := shared_iff.1 hu
  by_cases r2 : mult T u = 2
  · -- `u` pays all
    left
    refine better_of h ha hd hu sy yu.symm ?_
    have p := two_pays h.pos h.base h.lin r2 (h.act.2 u r2) (x := x)
    obtain ⟨e1, e2⟩ := type_of h.base hu
    have pt : need G T x t ≤ ∑ s ∈ through T u, part G T x u s := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun s _ => part_nonneg u s) tu)
      unfold part; rw [ite_eq_left r2]
    rw [e2, e1, u2, u3] at p
    have c : (C2 false L (mult T u) (occ T 2 u) (occ T 3 u) (ex G T u) : ℝ) = 2 * uu 2 1 (ex G T u) := by
      rw [r2, u2, u3]; unfold C2 jj; norm_num
    norm_num [jj, tenth] at p
    rw [c]; push_cast; linarith
  by_cases s2 : mult T y = 2
  swap
  · right
    rintro w hw ⟨w2, w1, -⟩
    rcases only w hw (inT w1.ge) with rfl | rfl
    exacts [r2 w2, s2 w2]
  left
  refine better_of h ha hd hu sy yu.symm ?_
  -- the extra neighbours of the two rays
  have ey := h.act.2 y s2 (by rw [(type_of h.base sy).1, y2, y3])
  have m : ex G T y = 1 ∧ ex G T u = 0 := by
    have mu : u ∈ Finset.univ.filter (Shared T) := by simpa using hu
    have my : y ∈ (Finset.univ.filter (Shared T)).erase u := Finset.mem_erase.2 ⟨yu, by simpa using sy⟩
    rw [← Finset.add_sum_erase _ _ mu, ← Finset.add_sum_erase _ _ my] at hM
    omega
  have cy : (C2 false L (mult T y) (occ T 2 y) (occ T 3 y) (ex G T y) : ℝ) = 765000 := by
    rw [s2, y2, y3, m.1]; norm_num [C2, jj, uu, sv]
  rw [cy] at ry ⊢
  rcases request_many (x := x) h.pos h.base h.lin ty s2.ge with z | ⟨d, d0, d1, z, -, qy⟩
  · rw [z]; push_cast; linarith
  rcases request_many (x := x) h.pos h.base h.lin tu hu2 with z' | ⟨d', -, -, z', -, qu⟩
  · rw [z']; push_cast; linarith
  have dd : d' = d := by linarith
  subst dd
  -- `y`, for the list without `t`
  have ly : mass (Lo G (T.erase t) x y) ≤ 311048 := by
    have p1 : (through (T.erase t) y).card = 1 := by have := mult_erase ty; unfold mult at this s2; omega
    have := ReflectedRepairs.lo_private h.pos (fun s hs => h.base s (Finset.mem_of_mem_erase hs)) (linear_erase h.lin t) p1 (x := x) (G := G)
    have e := ex_erase (G := G) h.base h.lin ty s2.ge
    have c1 : cm T t y = 1 := by have : cm T t y = _ := card_mt ty sy; have := ha.c2; omega
    change ex G (T.erase t) y = _ at e
    rw [m.1, c1] at e
    change (ext G (T.erase t) y).card = _ at e
    rw [e] at this; norm_num [vv] at this; exact this
  have lu := lo_erase (G := G) (x := x) h.pos h.base h.lin tu (by omega) ha.c2
  have ml := mult_le hu
  rw [h.hL] at ml
  have dr' := drops' (r := mult T u) (by omega) (by omega)
  have cu : (C2 false L (mult T u) (occ T 2 u) (occ T 3 u) (ex G T u) : ℝ) = hN (mult T u) 3 2 0 := by
    rw [u2, u3, m.2]; unfold C2 jj; rw [ite_eq_right r2]; norm_num
  rw [cu] at ru ⊢
  rw [u2, u3, m.2] at lu
  rw [(type_of h.base hu).1, u2, u3, m.2] at qu
  rw [(type_of h.base sy).1, y2, y3, m.1] at qy
  norm_num [jj] at lu qu qy
  have tu' := star_savs (G := G) (x := x) (Finset.singleton_subset_iff.2 tu)
  have ty' := star_savs (G := G) (x := x) (Finset.singleton_subset_iff.2 ty)
  rw [Finset.sum_singleton] at tu' ty'
  have nn := sav_nonneg (G := G) (T := T) (x := x) u t
  rw [z]; push_cast; linarith

end HighReflections
