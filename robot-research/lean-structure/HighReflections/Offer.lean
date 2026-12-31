import HighReflections.Erase

/-!
# What a high ray pays, with the reflection savings

`share r b c m k`: twice the largest amount that a high ray of type `(r, b, c)` with `m` extra neighbours pays for one base with two high rays, if there are
at most `k` such bases (`2 ≤ k`).  `pO` is the price of a type with these amounts, as `pT` of `HighMultiplicity.Branch`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace HighReflections

open TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule HighMultiplicity
open ReflectedRepairs (mass cm ex priv pay need Star sav sav_nonneg vv us uu)

lemma share_nonneg (r b c m k : ℕ) : 0 ≤ share r b c m k := le_max_left _ _

lemma share_le (r b c m k : ℕ) : share r b c m k ≤ 71000 := by
  unfold share; dsimp only
  refine max_le (by norm_num) ?_
  split_ifs
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact min_le_left _ _

lemma div_real {C k : ℤ} (hk : 0 < k) : ((C / k : ℤ) : ℝ) * k ≤ C := by
  exact_mod_cast Int.ediv_mul_le C hk.ne'

/-- **What `share` bounds**: for each loss `d`, the amount without a saving or the amount with the `k`-th part of it. -/
lemma share_ok {r b c m k : ℕ} (hk : 0 < k) {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 71000) : 71000 - d ≤ share r b c m k ∨
    71000 - d - (drop2 r b c m - 2 * (m + (b + 2 * c - 1 : ℕ)) * d) / k ≤ share r b c m k := by
  unfold share; dsimp only
  set C := drop2 r b c m
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = m + (b + 2 * c - 1 : ℕ) := ⟨_, rfl⟩
  have eB : ((m : ℝ) + (b + 2 * c - 1 : ℕ)) = B := by rw [hB]; push_cast; rfl
  rw [eB, ← hB]
  have B0 : (0:ℝ) ≤ B := by rw [← eB]; positivity
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have k0' : (0:ℤ) < k := by exact_mod_cast hk
  have a1 := div_real (C := C) k0'
  have a2 := div_real (C := C - 142000 * B) k0'
  push_cast at a1 a2
  -- the bound at both ends
  have ends : 71000 - d ≤ ((71000 : ℤ) : ℝ) ∧ 71000 - d - (C - 2 * B * d) / k ≤ ((max (71000 - C / k) (-((C - 142000 * B) / k)) : ℤ) : ℝ) := by
    refine ⟨by push_cast; linarith, ?_⟩
    have b1 : 71000 - (C:ℝ) / k ≤ ((max (71000 - C / k) (-((C - 142000 * B) / k)) : ℤ) : ℝ) := by
      refine le_trans ?_ (Int.cast_le.2 (le_max_left _ _))
      push_cast; have := (le_div_iff₀ k0).2 a1; linarith
    have b2 : -((C:ℝ) - 142000 * B) / k ≤ ((max (71000 - C / k) (-((C - 142000 * B) / k)) : ℤ) : ℝ) := by
      refine le_trans ?_ (Int.cast_le.2 (le_max_right _ _))
      push_cast; have := (le_div_iff₀ k0).2 a2; rw [neg_div]; linarith
    generalize ((max (71000 - C / k) (-((C - 142000 * B) / k)) : ℤ) : ℝ) = g at *
    have : 71000 - d - (C - 2 * B * d) / k = (1 - d / 71000) * (71000 - (C:ℝ) / k) + d / 71000 * (-((C:ℝ) - 142000 * B) / k) := by
      field_simp; ring
    rw [this]
    have t0 : 0 ≤ d / 71000 := by positivity
    have t1 : 0 ≤ 1 - d / 71000 := by linarith [(div_le_one (by norm_num : (0:ℝ) < 71000)).2 d1]
    nlinarith [mul_le_mul_of_nonneg_left b1 t1, mul_le_mul_of_nonneg_left b2 t0]
  have up : ∀ g : ℤ, (g : ℝ) ≤ ((max 0 g : ℤ) : ℝ) := fun g => Int.cast_le.2 (le_max_right _ _)
  have both : min (71000 - d) (71000 - d - (C - 2 * B * d) / k) ≤
      ((min 71000 (max (71000 - C / k) (-((C - 142000 * B) / k))) : ℤ) : ℝ) := by
    rw [Int.cast_min]; exact min_le_min ends.1 ends.2
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have B1 : (0:ℝ) < B := by exact_mod_cast h2
    have kB : (k:ℝ) ≤ 2 * B := by exact_mod_cast h1
    have a3 := div_real (C := C) (k := 2 * B) (by omega)
    push_cast at a3
    have third : min (71000 - d) (71000 - d - (C - 2 * B * d) / k) ≤ ((71000 - C / (2 * B) : ℤ) : ℝ) := by
      have e : 71000 - (C:ℝ) / (2 * B) ≤ ((71000 - C / (2 * B) : ℤ) : ℝ) := by
        push_cast; have := (le_div_iff₀ (by linarith : (0:ℝ) < 2 * B)).2 a3; linarith
      refine le_trans ?_ e
      rcases le_total ((C:ℝ) / (2 * B)) d with hc | hc
      · exact (min_le_left _ _).trans (by linarith)
      · refine (min_le_right _ _).trans ?_
        have p : 0 ≤ C - 2 * B * d := by have := (le_div_iff₀ (by linarith : (0:ℝ) < 2 * B)).1 hc; linarith
        have q : (C - 2 * B * d) / (2 * B) ≤ (C - 2 * B * d) / k := div_le_div_of_nonneg_left p k0 kB
        have : (C - 2 * B * d) / (2 * B) = (C:ℝ) / (2 * B) - d := by field_simp
        linarith
    exact min_le_iff.1 (((le_min both third).trans_eq Int.cast_min.symm).trans (up _))
  · exact min_le_iff.1 (both.trans (up _))

section
open Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- The bases counted by `both`. -/
noncomputable def pairs (T : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  (through T v).filter fun t => (sharedIn T t).card = 2 ∧ ∀ u ∈ sharedIn T t, mult T u ≠ 2

/-- The cost of a ray for the list without one of its bases with two shared rays. -/
lemma lo_erase (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V} {t : Finset V} (ht : t ∈ through T v)
    (h3 : 3 ≤ mult T v) (h2 : (sharedIn T t).card = 2) :
    2 * mass (Lo G (T.erase t) x v) ≤ low2 (mult T v - 1) (occ T 2 v + 2 * occ T 3 v - 1) (jj (occ T 2 v - 1) (occ T 3 v)) (ex G T v + 1) := by
  have hv : Shared T v := shared_iff.2 (by unfold mult at h3; omega)
  have hT' : ∀ s ∈ T.erase t, G.IsNClique 3 s := fun s hs => hT s (Finset.mem_of_mem_erase hs)
  have hL' := linear_erase hL t
  have m' := mult_erase ht
  have hv' : Shared (T.erase t) v := shared_iff.2 (by change 2 ≤ mult _ v; omega)
  have c1 : cm T t v = 1 := by have : cm T t v = _ := card_mt ht hv; omega
  have e' := ex_erase (G := G) hT hL ht (by omega)
  have z' := zz_erase hL ht
  -- the types without `t`
  have q : ∀ s ∈ (through T v).erase t, (sharedIn (T.erase t) s).card = (sharedIn T s).card := fun s hs => by
    obtain ⟨n, hs⟩ := Finset.mem_erase.1 hs
    have hs' : s ∈ through (T.erase t) v := by rw [through_erase]; exact Finset.mem_erase.2 ⟨n, hs⟩
    have a := card_mt hs hv
    have b := card_mt hs' hv'
    rw [mt_erase hL ht hs n] at b
    have p1 : 0 < (sharedIn T s).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 hs).2, hv⟩⟩
    have p2 : 0 < (sharedIn (T.erase t) s).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 hs).2, hv'⟩⟩
    omega
  have oc : ∀ k, occ (T.erase t) k v = (((through T v).erase t).filter fun s => (sharedIn T s).card = k).card := fun k => by
    unfold occ; rw [through_erase]
    exact congrArg _ (Finset.filter_congr fun s hs => by rw [q s hs])
  have o2 : occ (T.erase t) 2 v = occ T 2 v - 1 := by
    rw [oc, Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ht, h2⟩)]; rfl
  have o3 : occ (T.erase t) 3 v = occ T 3 v := by
    rw [oc, Finset.filter_erase, Finset.erase_eq_of_notMem (fun h => by have := (Finset.mem_filter.1 h).2; omega)]; rfl
  obtain ⟨t1, t2⟩ := type_of hT' hv'
  have tz := (type_of hT hv).1
  rw [o2, o3] at t2
  have ez : zz (T.erase t) v = occ T 2 v + 2 * occ T 3 v - 1 := by omega
  unfold low2
  split_ifs with h
  · have h' : mult (T.erase t) v = 2 := by omega
    obtain ⟨s, r, hst, e, e1, e2, hle⟩ := two_type h'
    have tb := ReflectedRepairs.table ReflectedRepairs.two_centre_bounds hx hT' hL' hst e
    change mass _ ≤ ((us (cm _ s v) (cm _ r v) (ex G _ v) : ℕ) : ℝ) at tb
    unfold us at tb
    rw [max_eq_left hle, min_eq_right hle, e1, e2, t2, ez, e', c1] at tb
    push_cast; linarith
  · have := lo_high cN_bound hx hT' hL' hv'
    rw [high_cN, t2, ez, e', c1, m'] at this
    linarith

/-- **What a high ray costs and pays.** -/
theorem high_offer (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V} (h3 : 3 ≤ mult T v) {k : ℕ} (hk : 2 ≤ k)
    (hb : both T v ≤ k) : 2 * (mass (Star G T x v) + ∑ s ∈ through T v, part G T x v s) ≤
      hN (mult T v) (occ T 2 v + 2 * occ T 3 v) (jj (occ T 2 v) (occ T 3 v)) (ex G T v) +
        both T v * share (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) k := by
  have hv : Shared T v := shared_iff.2 (by unfold mult at h3; omega)
  have hP := lo_high cN_bound hx hT hL hv
  rw [high_cN, (type_of hT hv).1, (type_of hT hv).2] at hP
  have s1 := star_savs (G := G) (x := x) (show pairs T v ⊆ through T v from Finset.filter_subset _ _)
  have s2 : ∑ s ∈ through T v, part G T x v s = ∑ s ∈ pairs T v, need G T x s / 2 := by
    unfold pairs
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    unfold part; rw [ite_eq_right (by omega : ¬mult T v = 2)]
    by_cases a : ∀ u ∈ sharedIn T s, mult T u ≠ 2
    · rw [ite_eq_left a]
      by_cases b : (sharedIn T s).card = 2
      · rw [ite_eq_left ⟨b, a⟩]
      · rw [ite_eq_right fun h => b h.1]
        rcases request_many hx hT hL hs (by omega) with h | ⟨_, _, _, _, h, _⟩
        · rw [h, zero_div]
        · exact absurd h b
    · rw [ite_eq_right a, ite_eq_right fun h => a h.2]
  set P := mass (Lo G T x v)
  set Q : ℝ := ((hN (mult T v) (occ T 2 v + 2 * occ T 3 v) (jj (occ T 2 v) (occ T 3 v)) (ex G T v) : ℕ) : ℝ) with hQ
  set g : ℝ := ((share (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) k : ℤ) : ℝ) with hg
  have g0 : 0 ≤ g := by rw [hg]; exact_mod_cast share_nonneg _ _ _ _ _
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have δ : 0 ≤ Q - 2 * P := by linarith
  -- one base
  have one : ∀ s ∈ pairs T v, need G T x s - 2 * sav G T x v s ≤ g + (Q - 2 * P) / k := fun s hs => by
    obtain ⟨hs, c2, -⟩ := Finset.mem_filter.1 hs
    have sn := sav_nonneg (G := G) (T := T) (x := x) v s
    have dk : 0 ≤ (Q - 2 * P) / k := by positivity
    rcases request_many hx hT hL hs (by omega) with h | ⟨d, d0, d1, h, -, h'⟩
    · rw [h]; linarith
    have le := lo_erase (G := G) (x := x) hx hT hL hs h3 c2
    rw [(type_of hT hv).1] at h'
    rcases share_ok (r := mult T v) (b := occ T 2 v) (c := occ T 3 v) (m := ex G T v) (k := k) (by omega) d0 d1 with a | a
    · rw [h]; linarith
    · rw [h]
      have dr : (drop2 (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) : ℝ) ≤ Q - 2 * mass (Lo G (T.erase s) x v) -
          800 * ((ex G T v : ℝ) + (occ T 2 v + 2 * occ T 3 v - 1 : ℕ)) := by unfold drop2; push_cast; linarith
      set B : ℝ := (ex G T v : ℝ) + (occ T 2 v + 2 * occ T 3 v - 1 : ℕ)
      set D : ℝ := ((drop2 (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) : ℤ) : ℝ)
      -- `k` parts of the saving
      have key : D - 2 * B * d - (Q - 2 * P) ≤ k * (2 * sav G T x v s) := by
        have : D - 2 * B * d - (Q - 2 * P) ≤ 2 * (2 * sav G T x v s) := by linarith
        nlinarith
      have : (D - 2 * B * d) / k - (Q - 2 * P) / k ≤ 2 * sav G T x v s := by
        rw [← sub_div, div_le_iff₀ k0]; linarith
      linarith
  have s3 := Finset.sum_le_sum one
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at s3
  have cb : ((pairs T v).card : ℝ) = both T v := rfl
  rw [cb] at s3
  have b1 : (both T v : ℝ) * ((Q - 2 * P) / k) ≤ Q - 2 * P := by
    rw [mul_div_assoc', div_le_iff₀ k0, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) δ
  rw [s2, ← Finset.sum_div]
  linarith

end

end HighReflections
