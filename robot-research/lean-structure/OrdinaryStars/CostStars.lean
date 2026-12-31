import OrdinaryStars.CostAny

/-!
# Section 5 of 056s: the costs of the four centres
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace OrdinaryStars

open TurnsHarmonic hiding cost cost_private cost_centre CentreBound PrivateBound capC capP LocalEstimates total_raw bound matching_of
  blocker_eligible covered CentreTable PrivateTable ratio
open MarkedComparisons (pen rew pD pD_nonneg capC cratio)
open Turns hiding mates
open SharedWinner (basesAt Shared Wins)
open WeightedWinners hiding cost
open EndPrices Polygon Mates
open ThreeStars (wloss_mono centreCost)

variable {V : Type} [Fintype V] {x : V → E} {h : V}

local notation "𝔾" => orthGraph x

theorem mate_adj {v u : V} (h : u ∈ mates 𝔾 v) : (𝔾).Adj v u := (Finset.mem_filter.1 h).2.1

theorem pen_neg (t : ℝ) : pen (-t) = pen t := by unfold pen; rw [show 2 * -t = -(2 * t) by ring, Real.cos_neg]
theorem F2_neg (t : ℝ) : F2 (-t) = F2 t := by unfold F2; rw [show 2 * -t = -(2 * t) by ring, Real.cos_neg]

/-- The comparison weights at a centre `v`: the factor 1.05 against private rays, 1 against centres. -/
def Weighted (x : V → E) (v : V) (ω : V → V → ℝ) : Prop :=
  (∀ a b, 0 < ω a b) ∧ ∀ u, ω u v / ω v u = if IsShared (orthGraph x) u then 1 else 1 / (21 / 20)

namespace Stars
variable (S : Stars x h)
include S

theorem shared_iff {v : V} : IsShared 𝔾 v ↔ v = h ∨ numBases 𝔾 v = 3 := by
  have h2 := S.two
  show 2 ≤ numBases 𝔾 v ↔ _
  rcases S.rest v with rfl | e | e
  · simp [h2]
  · have := S.priv_ne e; simp [e, this]
  · simp [e]

theorem priv_iff {v : V} : ¬IsShared 𝔾 v ↔ numBases 𝔾 v = 1 := by
  show ¬2 ≤ numBases 𝔾 v ↔ _
  have h2 := S.two
  rcases S.rest v with rfl | e | e <;> omega

theorem mem_Nb_centre {v u : V} (hv : IsShared 𝔾 v) : u ∈ Nb x v ↔ Partner 𝔾 v u ∨ (u ∈ mates 𝔾 v ∧ IsShared 𝔾 u) := by
  rw [mem_Nb, blocks_iff]
  refine or_congr_right' fun hn => ?_
  simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, _, b⟩ => ⟨⟨a, hn⟩, b⟩, fun ⟨a, b⟩ => ⟨a.1, hv, b⟩⟩

/-- **The cost of a high centre** `v`, 43400 for each private extra neighbour included: the bound of 056q for `m + 1` private extra
neighbours if `h` is a mate, plus 44725; plus 76225 if `h` is an extra neighbour (text: 46000 and 78000). -/
theorem cost_high {v : V} (hv : numBases 𝔾 v = 3) {cap : ℝ} (B : ThreeStars.CentreBound (mm 𝔾 v + zh x h v) cap)
    {ω r : V → V → ℝ} (hω : Weighted x v ω) (hres : ∀ u, r v u = 0) :
    ∃ M', GoodM x v M' ∧ MarkedComparisons.cost x ω r v M' + 43400 * ((mm 𝔾 v : ℝ) - oo x h v) ≤
      cap + 44725 * zh x h v + 76225 * oo x h v := by
  have hs : IsShared 𝔾 v := S.shared_iff.2 (Or.inr hv)
  have hoz := S.oo_zh v
  have h2 := S.two
  have adjp : ∀ u, (𝔾).Adj v u → u ≠ h → numBases 𝔾 u = 1 := fun u hu hne => by
    rcases S.rest u with e | e | e
    exacts [absurd e hne, e, absurd hu (S.hi_apart hv e)]
  have memNb : ∀ u, u ∈ Nb x v ↔ Partner 𝔾 v u ∨ (u = h ∧ h ∈ mates 𝔾 v) := fun u => by
    rw [S.mem_Nb_centre hs]
    refine or_congr_right ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
    · have := by_contra fun hne => S.priv_iff.2 (adjp u (mate_adj a) hne) b
      exact ⟨this, this ▸ a⟩
    · subst a; exact ⟨b, S.shared_iff.2 (Or.inl rfl)⟩
  have hz1 : zz 𝔾 v ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    have key : ∀ a ∈ {u ∈ mates 𝔾 v | IsShared 𝔾 u}, a = h := fun a ha => by
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      exact by_contra fun hne => S.priv_iff.2 (adjp a (mate_adj a1) hne) a2
    rw [key a ha, key b hb]
  have hcard : (Nb x v).card = mm 𝔾 v + zh x h v := by
    unfold zh mm
    split_ifs with k
    · have : Nb x v = insert h (partners 𝔾 v) := by
        ext u; rw [memNb, Finset.mem_insert, mem_par]; tauto
      rw [this, Finset.card_insert_of_notMem]
      intro k'
      have := oo_one.2 (mem_par.1 k'); have := zh_one.2 (mem_mates.1 k); omega
    · have : Nb x v = partners 𝔾 v := by ext u; rw [memNb, mem_par]; tauto
      rw [this, add_zero]
  obtain ⟨t, e, T, he⟩ := exists_listed S.covered hv h
  obtain ⟨a, b, c, ang, A, -⟩ := exists_azi S.rays.ne_zero (mem_bases.1 (T.base 0)) (T.self 0) (T.mate 0) (T.ne 0)
  let g : Fin (mm 𝔾 v + zh x h v) ≃ {u // u ∈ Nb x v} := (Finset.equivFinOfCardEq hcard).symm
  let G : Fin (mm 𝔾 v + zh x h v) → V := fun i => (g i).1
  have Ginj : Function.Injective G := Subtype.val_injective.comp g.injective
  have GN : ∀ k, G k ∈ Nb x v := fun k => (g k).2
  have Gsurj : ∀ u ∈ Nb x v, ∃ k, G k = u := fun u hu => ⟨g.symm ⟨u, hu⟩, by simp [G]⟩
  have orth : ∀ k, ⟪x v, x (G k)⟫_ℝ = 0 := fun k => (mem_Nb.1 (GN k)).1.2
  have np : ∀ k j, Partner 𝔾 v (G k) → G k ∉ t j := fun k j hp hn => (partner_iff.1 hp).2 ⟨t j, T.base j, T.self j, hn⟩
  -- the penalties
  have hP : ∀ k, pD x (bases 𝔾) v (G k) ≤
      min (pen (ang (G k) - ang (e 0))) (min (pen (ang (G k) - ang (e 1))) (pen (ang (G k) - ang (e 2)))) := by
    intro k
    rcases (memNb _).1 (GN k) with hp | ⟨h1, h3⟩
    · have := fun j => pD_base S.rays A (T.base j) (T.self j) (np k j hp) (T.mate j) (T.ne j) (orth k)
      exact le_min (this 0) (le_min (this 1) (this 2))
    · have e0 := he h3
      have not : ∀ j, j ≠ 0 → G k ∉ t j := fun j hj hn => hj (T.inj (base_unique S.sq (T.base j) (T.base 0) (T.ne 0) (by
        rw [e0, ← h1]; exact hn) (T.self j) (T.mate 0) (T.self 0)))
      have p1 := pD_base S.rays A (T.base 1) (T.self 1) (not 1 (by decide)) (T.mate 1) (T.ne 1) (orth k)
      have p2 := pD_base S.rays A (T.base 2) (T.self 2) (not 2 (by decide)) (T.mate 2) (T.ne 2) (orth k)
      refine le_min ?_ (le_min p1 p2)
      rw [e0, show ang (G k) = ang h by rw [h1], sub_self, pen_zero]
      exact p1.trans (pen_le_one _)
  obtain ⟨M, hM, hB⟩ := B a b c A.frame (fun i => ang (e i)) fun k => ang (G k)
  obtain ⟨M', m1, m2⟩ := cost_any S.rays S.covered hs hz1 T A Ginj GN Gsurj hP hω.1 hres hM
  refine ⟨M', m1, ?_⟩
  -- the event
  have ev : PatternRule.dir.real (WLoss a b c (fun i => ang (e i)) (fun k => ang (G k)) fun k => ω (G k) v / ω v (G k)) ≤
      PatternRule.dir.real (WLoss a b c (fun i => ang (e i)) (fun k => ang (G k)) fun _ => 1 / (21 / 20))
        + 96 / 10000 * ((zh x h v : ℝ) + oo x h v) := by
    simp only [hω.2]
    by_cases hh : h ∈ Nb x v
    · obtain ⟨k₀, hk⟩ := Gsurj h hh
      have one : (zh x h v : ℝ) + oo x h v = 1 := by
        rcases (memNb h).1 hh with k | ⟨-, k⟩
        · have := oo_one.2 k; have : zh x h v = 0 := by omega
          simp [*]
        · have := zh_one.2 (mem_mates.1 k); have : oo x h v = 0 := by omega
          simp [*]
      rw [one, mul_one]
      refine wloss_restore A.frame _ _ k₀ (by rw [hk, if_pos (S.shared_iff.2 (Or.inl rfl))]) rfl fun k hne => ?_
      rw [if_neg (S.priv_iff.2 (adjp _ (mem_Nb.1 (GN k)).1 fun e => hne (Ginj (e.trans hk.symm))))]
    · have : (fun k => if IsShared 𝔾 (G k) then (1:ℝ) else 1 / (21 / 20)) = fun _ => 1 / (21 / 20) := by
        funext k
        rw [if_neg (S.priv_iff.2 (adjp _ (mem_Nb.1 (GN k)).1 fun e => hh (e ▸ GN k)))]
      rw [this]
      linarith [show (0:ℝ) ≤ 96 / 10000 * ((zh x h v : ℝ) + oo x h v) by positivity]
  -- the contacts
  have co : ∀ k, (∑ j, (free x (t j) (G k) : ℝ) * jc (F2 (ang (G k) - ang (e j)))) ≤
      jc (F2 (ang (G k) - ang (e 0))) + jc (F2 (ang (G k) - ang (e 1))) + jc (F2 (ang (G k) - ang (e 2)))
        + if G k = h then 63 / 8 * (oo x h v : ℝ) - 21 / 8 * zh x h v else 0 := by
    intro k
    rw [Fin.sum_univ_three]
    have j0 := jcF_le (ang (G k) - ang (e 0))
    have j1 := jcF_le (ang (G k) - ang (e 1))
    have j2 := jcF_le (ang (G k) - ang (e 2))
    rcases (memNb _).1 (GN k) with hp | ⟨h1, h3⟩
    · rw [free_partner S.rays hp (T.base 0) (T.self 0), free_partner S.rays hp (T.base 1) (T.self 1),
        free_partner S.rays hp (T.base 2) (T.self 2)]
      split_ifs with k1
      · rw [k1] at hp
        have o1 := oo_one.2 hp
        have o2 : zh x h v = 0 := by omega
        rw [k1] at j0 j1 j2 ⊢
        rw [h2, o1, o2]; push_cast; linarith
      · rw [adjp _ hp.1 k1]; push_cast; linarith
    · have e0 := he h3
      have o1 := zh_one.2 (mem_mates.1 h3)
      have o2 : oo x h v = 0 := by omega
      have m0 : h ∈ t 0 := e0 ▸ T.mate 0
      have hne := (mem_mates.1 h3).1
      rw [if_pos h1, h1, free_self m0, free_mate_eq S.rays S.covered T (show (0 : Fin 3) ≠ 1 by decide) m0 hne,
        free_mate_eq S.rays S.covered T (show (0 : Fin 3) ≠ 2 by decide) m0 hne, h2, o1, o2, e0, sub_self]
      have : F2 0 = 1 := by simp [F2]
      rw [this, show jc 1 = 21 / 8 by norm_num [jc]]; push_cast; linarith
  have co' := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => co k
  have ex : ∑ k, (if G k = h then 63 / 8 * (oo x h v : ℝ) - 21 / 8 * zh x h v else 0) = 63 / 8 * (oo x h v : ℝ) - 21 / 8 * zh x h v := by
    by_cases hh : h ∈ Nb x v
    · obtain ⟨k₀, hk⟩ := Gsurj h hh
      rw [Finset.sum_eq_single k₀ (fun k _ hne => if_neg fun e => hne (Ginj (e.trans hk.symm))) (by simp), if_pos hk]
    · have a1 : oo x h v = 0 := by
        by_contra hn; have := oo_le (x := x) (h := h) v
        exact hh ((memNb h).2 (Or.inl (oo_one.1 (by omega))))
      have a2 : zh x h v = 0 := by
        by_contra hn; have := zh_le (x := x) (h := h) v
        exact hh ((memNb h).2 (Or.inr ⟨rfl, mem_mates.2 (zh_one.1 (by omega))⟩))
      simp [a1, a2]
  rw [Finset.sum_add_distrib, ex] at co'
  unfold centreCost at hB
  rw [sh_three S.rays T A] at m2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hB m2 co'
  push_cast at hB
  linarith

/-- **The cost of `h`**: the bound of 042c, 7875 more for a high mate, 15750 more for a high extra neighbour. -/
theorem cost_two {ρ cap : ℝ} (hρ : 1 / (21 / 20) ≤ 1 / ρ) (hz1 : zc x h ≤ 1)
    (B : ∀ s : Fin (mm 𝔾 h) → Bool, cnt s = pp x h → MarkedComparisons.CentreBound (zc x h) s ρ cap)
    {ω r : V → V → ℝ} (hω : Weighted x h ω) (hres : ∀ u, r h u = 0) :
    ∃ M', GoodM x h M' ∧ MarkedComparisons.cost x ω r h M' ≤ cap + 7875 * zc x h + 15750 * pp x h := by
  have h2 := S.two
  have hs : IsShared 𝔾 h := S.shared_iff.2 (Or.inl rfl)
  have shh : ∀ u, (𝔾).Adj h u → (IsShared 𝔾 u ↔ numBases 𝔾 u = 3) := fun u hu => by
    rw [S.shared_iff]; exact or_iff_right hu.ne.symm
  have hzz : zz 𝔾 h = zc x h := by
    unfold zz zc; congr 1; ext u; simp only [Finset.mem_filter]
    exact and_congr_right fun hu => shh u (mate_adj hu)
  have hqq : qq 𝔾 h = pp x h := by
    unfold qq pp; congr 1; ext u; simp only [Finset.mem_filter]
    exact and_congr_right fun hu => shh u (mem_par.1 hu).1
  obtain ⟨y, hy⟩ : ∃ y, ∀ u, (u ∈ mates 𝔾 h ∧ numBases 𝔾 u = 3) ↔ 0 < zc x h ∧ u = y := by
    by_cases h0 : zc x h = 0
    · refine ⟨h, fun u => ⟨fun hu => ?_, fun hu => by omega⟩⟩
      exact absurd h0 (Finset.card_pos.2 ⟨u, Finset.mem_filter.2 hu⟩).ne'
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show zc x h = 1 by omega)
      refine ⟨y, fun u => ?_⟩
      rw [← Finset.mem_filter (p := fun u => numBases 𝔾 u = 3), hy, Finset.mem_singleton]
      exact ⟨fun k => ⟨Nat.pos_of_ne_zero h0, k⟩, fun k => k.2⟩
  obtain ⟨t, e, T, he⟩ := exists_listed (n := 1) S.covered h2 y
  obtain ⟨a, b, c, ang, A, ang0⟩ := exists_azi S.rays.ne_zero (mem_bases.1 (T.base 0)) (T.self 0) (T.mate 0) (T.ne 0)
  obtain ⟨g⟩ := TurnsHarmonic.listing (x := x) h
  have hp : ∀ i, Partner 𝔾 h (g i).1 := fun i => mem_par.1 (g i).2
  have hY : 0 < zc x h → y ∈ mates 𝔾 h ∧ numBases 𝔾 y = 3 := fun k => (hy y).2 ⟨k, rfl⟩
  let G : Fin (zc x h) ⊕ Fin (mm 𝔾 h) → V := Sum.elim (fun _ => y) fun i => (g i).1
  have GN : ∀ k, G k ∈ Nb x h := by
    rintro (i | i)
    · obtain ⟨y1, y2⟩ := hY i.pos
      exact (S.mem_Nb_centre hs).2 (Or.inr ⟨y1, S.shared_iff.2 (Or.inr y2)⟩)
    · exact (S.mem_Nb_centre hs).2 (Or.inl (hp i))
  have Ginj : Function.Injective G := by
    have ne : ∀ (i) (_ : Fin (zc x h)), (g i).1 ≠ y := fun i j h' => by
      obtain ⟨y1, -⟩ := hY j.pos
      obtain ⟨-, s, s1, s2, s3⟩ := mate_base y1
      exact (partner_iff.1 (hp i)).2 ⟨s, s1, s2, h' ▸ s3⟩
    rintro (i | i) (j | j) h'
    · congr 1; ext; have := i.2; have := j.2; omega
    · exact absurd h'.symm (ne j i)
    · exact absurd h' (ne i j)
    · congr 1; exact g.injective (Subtype.ext h')
  have Gsurj : ∀ u ∈ Nb x h, ∃ k, G k = u := by
    intro u hu
    rcases (S.mem_Nb_centre hs).1 hu with k | ⟨k1, k2⟩
    · exact ⟨Sum.inr (g.symm ⟨u, mem_par.2 k⟩), by simp [G]⟩
    · obtain ⟨z0, rfl⟩ := (hy u).1 ⟨k1, (shh u (mate_adj k1)).1 k2⟩
      exact ⟨Sum.inl ⟨0, z0⟩, rfl⟩
  have orth : ∀ k, ⟪x h, x (G k)⟫_ℝ = 0 := fun k => (mem_Nb.1 (GN k)).1.2
  have np : ∀ i j, (g i).1 ∉ t j := fun i j hn => (partner_iff.1 (hp i)).2 ⟨t j, T.base j, T.self j, hn⟩
  let s : Fin (mm 𝔾 h) → Bool := fun i => decide (IsShared 𝔾 (g i).1)
  have cs : cnt s = pp x h := (cnt_eq g).trans hqq
  have angy : 0 < zc x h → ang y = 0 := fun k => by rw [← he (hY k).1, ang0]
  have hP : ∀ k, pD x (bases 𝔾) h (G k) ≤
      Sum.elim (fun _ => pen (ang (e 1))) (fun i => min (pen (ang (g i).1)) (pen (ang (g i).1 - ang (e 1)))) k := by
    rintro (i | i)
    · have e0 := he (hY i.pos).1
      have not : y ∉ t 1 := fun hn => absurd (T.inj (base_unique S.sq (T.base 1) (T.base 0) (T.ne 0) (by rw [e0]; exact hn) (T.self 1)
        (T.mate 0) (T.self 0))) (by decide)
      have := pD_base S.rays A (T.base 1) (T.self 1) not (T.mate 1) (T.ne 1) (orth (Sum.inl i))
      have a0 : ang y = 0 := angy i.pos
      rw [a0, zero_sub, pen_neg] at this
      exact this
    · have p0 := pD_base S.rays A (T.base 0) (T.self 0) (np i 0) (T.mate 0) (T.ne 0) (orth (Sum.inr i))
      have p1 := pD_base S.rays A (T.base 1) (T.self 1) (np i 1) (T.mate 1) (T.ne 1) (orth (Sum.inr i))
      rw [ang0, sub_zero] at p0
      exact le_min p0 p1
  obtain ⟨M, hM, hB⟩ := B s cs a b c A.frame (ang (e 1)) fun i => ang (g i).1
  obtain ⟨M', m1, m2⟩ := cost_any S.rays S.covered hs (hzz.trans_le hz1) T A Ginj GN Gsurj hP hω.1 hres hM
  refine ⟨M', m1, ?_⟩
  have ea : (fun k => ang (G k)) = azi (zc x h) fun i => ang (g i).1 := by
    funext k; rcases k with i | i
    exacts [angy i.pos, rfl]
  have ep : (fun i => ang (e i)) = ![0, ang (e 1)] := by
    funext i; fin_cases i
    exacts [ang0, rfl]
  have ev : PatternRule.dir.real (WLoss a b c (fun i => ang (e i)) (fun k => ang (G k)) fun k => ω (G k) h / ω h (G k)) ≤
      PatternRule.dir.real (WLoss a b c ![0, ang (e 1)] (azi (zc x h) fun i => ang (g i).1) (rat (zc x h) s ρ)) := by
    rw [ea, ep]
    refine wloss_mono (fun k => by rw [hω.2]; split_ifs <;> norm_num) fun k => ?_
    rw [hω.2]
    rcases k with i | i
    · rw [if_pos (S.shared_iff.2 (Or.inr (hY i.pos).2) : IsShared 𝔾 (G (Sum.inl i)))]; exact le_rfl
    · show (if IsShared 𝔾 (g i).1 then (1:ℝ) else 1 / (21 / 20)) ≤ if s i then 1 else 1 / ρ
      by_cases k : IsShared 𝔾 (g i).1
      · simp [s, k]
      · simpa [s, k] using hρ
  have co1 : ∀ i : Fin (zc x h), (∑ j, (free x (t j) y : ℝ) * jc (F2 (ang y - ang (e j)))) ≤ jc (F2 (ang (e 1))) + 21 / 8 := by
    intro i
    have e0 := he (hY i.pos).1
    have m0 : y ∈ t 0 := e0 ▸ T.mate 0
    rw [Fin.sum_univ_two, free_self m0, free_mate_eq S.rays S.covered T (show (0 : Fin 2) ≠ 1 by decide) m0 (e0 ▸ T.ne 0), (hY i.pos).2,
      angy i.pos, zero_sub, zero_sub, F2_neg, F2_neg]
    have := jcF_le (ang (e 1)); push_cast; linarith
  have co2 : ∀ i, (∑ j, (free x (t j) (g i).1 : ℝ) * jc (F2 (ang (g i).1 - ang (e j)))) ≤
      (if s i then 2 else 1) * (jc (F2 (ang (g i).1)) + jc (F2 (ang (g i).1 - ang (e 1)))) + 21 / 4 * if s i = true then 1 else 0 := by
    intro i
    have j0 := jcF_le (ang (g i).1)
    have j1 := jcF_le (ang (g i).1 - ang (e 1))
    rw [Fin.sum_univ_two, free_partner S.rays (hp i) (T.base 0) (T.self 0), free_partner S.rays (hp i) (T.base 1) (T.self 1), ang0,
      sub_zero]
    by_cases k : IsShared 𝔾 (g i).1
    · simp only [s, k, decide_true, if_true]
      rw [(shh _ (hp i).1).1 k]; push_cast; linarith
    · simp only [s, k, decide_false]
      rw [S.priv_iff.1 k]; simp
  have co1' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => co1 i
  have co2' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => co2 i
  have ct : ∑ i, (if s i = true then (1:ℝ) else 0) = pp x h := by
    rw [Finset.sum_boole]; exact_mod_cast cs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ct] at co2'
  rw [sh_two S.rays T A, ang0, sub_zero, Fintype.sum_sum_type] at m2
  have eM : ∑ p ∈ M, rew (ang (G p.1)) (ang (G p.2)) =
      ∑ p ∈ M, rew (azi (zc x h) (fun i => ang (g i).1) p.1) (azi (zc x h) (fun i => ang (g i).1) p.2) :=
    Finset.sum_congr rfl fun p _ => by rw [← ea]
  rw [eM] at m2
  simp only [G, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hB m2 co1' co2' ev
  linarith

end Stars
end OrdinaryStars
