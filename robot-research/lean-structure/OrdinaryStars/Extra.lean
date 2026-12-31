import OrdinaryStars.Cases

/-!
# Section 4 of 056s: the number `E` of extra pairs

`ineq`: `2 E ≤ 61 + s + Q + b + p` with two terms subtracted that the text does not have in this form (`ineq_text` is (1) of the text).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace OrdinaryStars

open EndPrices
open SharedWinner (basesAt Shared)
open TurnsHarmonic (Com mem_par mate_base mem_mates_of adj_split noSq sum_adj)
open TwoThreefold (load)
open ThreeStars
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E} {h : V}

local notation "𝔾" => orthGraph x

/-- `Q`: the bound for the number of rays of `Y` with three extra neighbours. -/
noncomputable def QQ (x : V → E) (h : V) : ℕ := if zc x h = 1 ∧ pp x h = 0 ∧ 2 ≤ (arrows x).card then 3 else 0

/-- The rays of `Y` with at least three extra neighbours. -/
noncomputable def bigs (x : V → E) : Finset V := {u ∈ Yr x | 3 ≤ mm (orthGraph x) u}

namespace Stars
variable (S : Stars x h)
include S

/-! ### Sums over the kinds of rays -/

theorem split_all {M : Type} [AddCommMonoid M] (f : V → M) :
    ∑ v, f v = f h + ∑ v ∈ hi x, f v + ∑ v ∈ Yr x, f v + ∑ v ∈ Hr x h, f v + ∑ v ∈ Lr x h, f v := by
  have h1 : ∀ v, f v = (if v = h then f v else 0) + (if v ∈ hi x then f v else 0) + (if v ∈ Yr x then f v else 0)
      + (if v ∈ Hr x h then f v else 0) + (if v ∈ Lr x h then f v else 0) := by
    intro u
    have h2 := S.two
    rcases S.kinds u with rfl | e | e | e | e
    · simp [mem_hi, mem_Y, mem_H, mem_L, h2]
    · simp [mem_hi, mem_Y, mem_H, mem_L, e, S.h_ne e]
    · obtain ⟨a, b⟩ := mem_Y.1 e; simp [mem_hi, mem_Y, mem_H, mem_L, a, b, b.ne', S.priv_ne a]
    · obtain ⟨a, b, c⟩ := mem_H.1 e; simp [mem_hi, mem_Y, mem_H, mem_L, a, b, c, S.priv_ne a]
    · obtain ⟨a, b, c⟩ := mem_L.1 e; simp [mem_hi, mem_Y, mem_H, mem_L, a, b, c, S.priv_ne a]
  rw [Finset.sum_congr rfl fun v _ => h1 v]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter]

/-- `|Y| = 18 - s`. -/
theorem card_Y : (Yr x).card + zc x h = 18 := by
  have e : Yr x = (hi x).biUnion fun c => (mates 𝔾 c).erase h := by
    ext u
    simp only [mem_Y, Finset.mem_biUnion, mem_hi, Finset.mem_erase, mem_mates]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨y, y0, y1, y2⟩ := zc_pos.1 h2
      exact ⟨y, y2, S.priv_ne h1, y0.symm, com_symm y1⟩
    · rintro ⟨y, y1, y2, y3, y4⟩
      refine ⟨?_, zc_pos.2 ⟨y, y3.symm, com_symm y4, y1⟩⟩
      rcases S.rest u with e | e | e
      exacts [absurd e y2, e, absurd (S.hi_com y1 e y4).symm y3]
  have hc : ∀ c ∈ hi x, ((mates 𝔾 c).erase h).card + zh x h c = 6 := fun c hc => by
    have h6 : (mates 𝔾 c).card = 6 := by rw [card_mates S.sq, mem_hi.1 hc]
    unfold zh
    split_ifs with hh
    · rw [Finset.card_erase_of_mem hh]; omega
    · rw [Finset.erase_eq_of_notMem hh]; omega
  rw [e, Finset.card_biUnion, ← S.sum_zh, ← Finset.sum_add_distrib, Finset.sum_congr rfl hc, Finset.sum_const, S.three]; · rfl
  intro c hc d hd hcd
  rw [Function.onFun, Finset.disjoint_left]
  intro u h1 h2
  obtain ⟨a1, a2⟩ := Finset.mem_erase.1 h1
  obtain ⟨-, b2⟩ := Finset.mem_erase.1 h2
  have hu : numBases 𝔾 u = 1 := by
    rcases S.rest u with e | e | e
    exacts [absurd e a1, e, absurd (S.hi_com (mem_hi.1 hc) e (mem_mates.1 a2).2).symm (mem_mates.1 a2).1]
  exact hcd (S.hi_unique hu (mem_hi.1 hc) (mem_hi.1 hd) (com_symm (mem_mates.1 a2).2) (com_symm (mem_mates.1 b2).2))

omit S in
theorem sum_pp_all : ∑ v, pp x v = MM x := by
  have e1 : ∀ v, pp x v = ∑ u ∈ hi x, if Partner 𝔾 v u then 1 else 0 := by
    intro v
    rw [← Finset.card_filter]
    unfold pp; congr 1; ext u; simp only [Finset.mem_filter, mem_par, mem_hi]; tauto
  have e2 : ∀ u, mm 𝔾 u = ∑ v, if Partner 𝔾 v u then 1 else 0 := by
    intro u
    rw [← Finset.card_filter]
    unfold mm; congr 1; ext v; simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨partner_symm, partner_symm⟩
  rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm, Finset.sum_congr rfl fun u _ => (e2 u).symm]; rfl

theorem sum_pp_Y : ∑ v ∈ Yr x, pp x v = (arrows x).card := by
  have : ∀ v ∈ Yr x, pp x v = if v ∈ arrows x then 1 else 0 := fun v hv => by
    split_ifs with k
    · exact (S.arrow_mem k).2.2.1
    · by_contra hn
      obtain ⟨a, b⟩ := mem_Y.1 hv
      exact k (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, b, Nat.pos_of_ne_zero hn⟩)
  rw [Finset.sum_congr rfl this, ← Finset.card_filter]
  congr 1; ext v
  simp only [Finset.mem_filter, mem_Y, arrows, Finset.mem_univ, true_and]; tauto

/-- **The extra pairs from the high centres to `X = H ∪ L`** are `M - A - p`. -/
theorem sum_pp_X : ∑ v ∈ Hr x h, pp x v + ∑ v ∈ Lr x h, pp x v + (arrows x).card + pp x h = MM x := by
  have := sum_pp_all (x := x)
  rw [S.split_all, S.sum_pp_Y, Finset.sum_eq_zero fun v hv => S.pp_hi (mem_hi.1 hv)] at this
  omega

/-! ### Rays of `Y` with three extra neighbours -/

/-- For `s = 1` there is one base with `H` rays only: any two of them are in it, with `h`. -/
theorem H_base (hs : zc x h = 1) {a c : V} (ha : a ∈ Hr x h) (hc : c ∈ Hr x h) : ∃ t ∈ bases 𝔾, a ∈ t ∧ c ∈ t ∧ h ∈ t ∧
    ∀ y ∈ t, numBases 𝔾 y ≠ 3 := by
  obtain ⟨a1, a2, a3⟩ := mem_H.1 ha
  obtain ⟨c1, c2, c3⟩ := mem_H.1 hc
  obtain ⟨a0, t, t1, t2, t3⟩ := zh_one.1 a3
  obtain ⟨c0, s, s1, s2, s3⟩ := zh_one.1 c3
  obtain ⟨y, y0, ⟨r, r1, r2, r3⟩, y2⟩ := zc_pos.1 (show 0 < zc x h by omega)
  have tr : t ≠ r := by
    rintro rfl
    have : 0 < zc x a := zc_pos.2 ⟨y, by rintro rfl; omega, ⟨t, t1, t2, r3⟩, y2⟩
    omega
  have sr : s ≠ r := by
    rintro rfl
    have : 0 < zc x c := zc_pos.2 ⟨y, by rintro rfl; omega, ⟨s, s1, s2, r3⟩, y2⟩
    omega
  have h1 : ((basesAt (bases 𝔾) h).erase r).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (mem_basesAt.2 ⟨r1, r2⟩)]
    exact (show numBases 𝔾 h - 1 ≤ 1 by rw [S.two])
  obtain rfl := Finset.card_le_one.1 h1 t (Finset.mem_erase.2 ⟨tr, mem_basesAt.2 ⟨t1, t3⟩⟩) s
    (Finset.mem_erase.2 ⟨sr, mem_basesAt.2 ⟨s1, s3⟩⟩)
  refine ⟨t, t1, t2, s2, t3, fun y yt hy => ?_⟩
  have : 0 < zc x a := zc_pos.2 ⟨y, by rintro rfl; omega, ⟨t, t1, t2, yt⟩, hy⟩
  omega

/-- **A ray `u` of `Y` with three extra neighbours**: `s = 1`, `m = 3`, it touches all loose bases, and its high centre `y` is not
orthogonal to `h` and sends at least two arrows. -/
theorem big {u y : V} (hu : u ∈ Yr x) (h3 : 3 ≤ mm 𝔾 u) (hy : numBases 𝔾 y = 3) (hc : Com 𝔾 u y) :
    zc x h = 1 ∧ mm 𝔾 u = 3 ∧ (∀ t ∈ loose x, t ∈ touched 𝔾 u) ∧ ¬(𝔾).Adj y h ∧ 2 ≤ sent x y := by
  obtain ⟨u1, u2⟩ := mem_Y.1 hu
  have uh := S.priv_ne u1
  have huy : u ≠ y := by rintro rfl; omega
  have hz := S.zc_le u1
  have y0 : nY x u = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w hw hn => by
    have := (S.YY hu hn (mem_par.1 hw)).1; omega)
  have p0 : pp x u = 0 := by
    by_contra hq
    have := (S.arrow u1 (Nat.pos_of_ne_zero hq) hy hc).1; omega
  have sp := S.mm_split u
  have l1 := S.nL_le' u
  have h1 := S.nH_le uh
  have s1 := S.s_le
  have o1 := oo_le (x := x) (h := h) u
  have hoz := S.oo_zh u
  have o0 : oo x h u = 0 := by
    by_contra hne
    have o : oo x h u = 1 := by omega
    have := nH_zero (x := x) (Or.inr (oo_one.1 o).1)
    have := S.load2 (oo_one.1 o)
    rw [S.load_eq u] at this
    have := S.load_h
    have := S.sp
    omega
  have s2 : zc x h = 1 := by omega
  have H1 : nH x h u = 1 := by omega
  have L2 : nL x h u = 2 := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < {w ∈ partners 𝔾 u | w ∈ Hr x h}.card by unfold nH at H1; omega)
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
  have a1 := mem_par.1 a1
  have full : (loose x).filter (fun t => t ∈ touched 𝔾 u ∧ u ∉ t) = loose x :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [S.card_loose]; have := S.nL_le u; omega)
  have tl : ∀ t ∈ loose x, t ∈ touched 𝔾 u := fun t ht => by rw [← full] at ht; exact (Finset.mem_filter.1 ht).2.1
  have hyu := com_adj hc huy
  have hyh : ¬(𝔾).Adj y h := fun k =>
    (show y ≠ a by rintro rfl; have := (mem_H.1 a2).1; omega) (S.common uh hyu k.symm a1.1 (H_adj a2).symm)
  refine ⟨s2, by omega, tl, hyh, ?_⟩
  have my : 2 ≤ mm 𝔾 y := by
    have := S.hi_ge hy
    have : zh x h y = 0 := by
      by_contra hn
      have := zh_le (x := x) (h := h) y
      obtain ⟨k1, k2⟩ := zh_one.1 (show zh x h y = 1 by omega)
      exact hyh (com_adj k2 k1.symm)
    omega
  obtain ⟨F, hF, uF, yF⟩ := hc
  -- a base without high centre that is touched by `u` is not touched by `y`
  have no : ∀ t ∈ bases 𝔾, (∀ v ∈ t, numBases 𝔾 v = 1 ∨ v = h) → t ∈ touched 𝔾 u → t ∈ touched 𝔾 y → False := fun t ht t1 t2 t3 => by
    obtain ⟨c, c1, c2⟩ := meets S.sq hF uF yF huy t2 t3
    rcases t1 c c2 with k | rfl
    · have := base_private k hF ht c1 c2
      rcases t1 y (this ▸ yF) with k | rfl
      · omega
      · have := S.two; omega
    · exact hyh (adj_of hF yF c1 (S.h_ne hy))
  refine my.trans (Finset.card_le_card fun c hc => ?_)
  have hc := mem_par.1 hc
  refine Finset.mem_filter.2 ⟨?_, hc⟩
  obtain ⟨t, ht, ct⟩ := S.covered c
  have t3 : t ∈ touched 𝔾 y := Finset.mem_filter.2 ⟨ht, c, ct, hc.1⟩
  rcases S.kinds c with rfl | e | e | e | e
  · exact absurd hc.1 hyh
  · exact absurd hc.1 (S.hi_apart hy e)
  · obtain ⟨e1, e2⟩ := mem_Y.1 e
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e1, e2, pp_pos.2 ⟨y, partner_symm hc, hy⟩⟩
  · exfalso
    obtain ⟨t, ht, at', ct, ht', hno⟩ := S.H_base s2 a2 e
    refine no t ht (fun v hv => ?_) (Finset.mem_filter.2 ⟨ht, a, at', a1.1⟩) (Finset.mem_filter.2 ⟨ht, c, ct, hc.1⟩)
    rcases S.rest v with k | k | k
    exacts [Or.inr k, Or.inl k, absurd k (hno v hv)]
  · exfalso
    have l := S.loose_base e ht ct
    exact no t ht (fun v hv => Or.inl ((Finset.mem_filter.1 l).2 v hv)) (tl t l) t3

/-- **At most `Q` rays of `Y` with three extra neighbours.** -/
theorem bigs_le : (bigs x).card ≤ QQ x h := by
  have ex : ∀ u ∈ bigs x, ∃ y F, numBases 𝔾 y = 3 ∧ F ∈ bases 𝔾 ∧ u ∈ F ∧ y ∈ F := by
    intro u hu
    obtain ⟨y, -, ⟨F, h1, h2, h3⟩, y2⟩ := zc_pos.1 (mem_Y.1 (Finset.mem_filter.1 hu).1).2
    exact ⟨y, F, y2, h1, h2, h3⟩
  choose! f F f1 f2 f3 f4 using ex
  have hb : ∀ u ∈ bigs x, _ := fun u hu =>
    S.big (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hu).2 (f1 u hu) ⟨F u, f2 u hu, f3 u hu, f4 u hu⟩
  rcases (bigs x).eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
  · rw [h0]; simp
  obtain ⟨s1, -, -, o1, o2⟩ := hb u₀ hu₀
  have p0 : pp x h = 0 := by
    by_contra hn
    have p1 : pp x h = 1 := by rcases S.sp with k | k | k <;> omega
    have := (S.case_link s1 p1).2.2.2 _ (f1 u₀ hu₀) o1
    omega
  have A2 : 2 ≤ (arrows x).card := o2.trans (S.sent_le (f1 u₀ hu₀))
  rw [QQ, if_pos ⟨s1, p0, A2⟩]
  -- one centre only
  have one : ∀ u ∈ bigs x, f u = f u₀ := by
    intro u hu
    by_contra hne
    have h1 := (hb u hu).2.2.2.2
    have h3 := Finset.sum_le_sum_of_subset (f := sent x) (s := {f u, f u₀}) (t := hi x) (by
        intro a ha
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        exacts [mem_hi.2 (f1 u hu), mem_hi.2 (f1 u₀ hu₀)])
    rw [Finset.sum_pair hne] at h3
    have := S.sent_sum
    have := S.arrows_le
    omega
  have := Finset.card_le_card_of_injOn (s := bigs x) (t := basesAt (bases 𝔾) (f u₀)) F
    (fun u hu => mem_basesAt.2 ⟨f2 u hu, one u hu ▸ f4 u hu⟩) (fun u hu w hw e => by
      by_contra hne
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rw [S.card_loose]; omega : 0 < (loose x).card)
      obtain ⟨c, c1, c2⟩ := meets S.sq (f2 u hu) (f3 u hu) (by rw [e]; exact f3 w hw) hne ((hb u hu).2.2.1 t ht)
        ((hb w hw).2.2.1 t ht)
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      have := base_private (t2 c c2) (f2 u hu) t1 c1 c2
      have := t2 _ (this ▸ f4 u hu)
      have := f1 u hu; omega)
  have h3 : (basesAt (bases 𝔾) (f u₀)).card = 3 := f1 u₀ hu₀
  omega

/-- **`∑_Y m ≤ 2 (18 - s) + Q - A`.** -/
theorem sum_Y : ∑ v ∈ Yr x, mm 𝔾 v + (arrows x).card + 2 * zc x h ≤ 36 + QQ x h := by
  have h1 : ∀ v ∈ Yr x, mm 𝔾 v + pp x v ≤ 2 + if 3 ≤ mm 𝔾 v then 1 else 0 := by
    intro v hv
    obtain ⟨v1, v2⟩ := mem_Y.1 hv
    by_cases ha : pp x v = 0
    · split_ifs with k
      · obtain ⟨y, y0, y1, y2⟩ := zc_pos.1 v2
        have := (S.big hv k y2 y1).2.1; omega
      · omega
    · have := S.arrow_mem (u := v) (Finset.mem_filter.2 ⟨Finset.mem_univ _, v1, v2, Nat.pos_of_ne_zero ha⟩)
      split_ifs <;> omega
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, S.sum_pp_Y] at h2
  have h3 : ((Yr x).filter fun v => 3 ≤ mm 𝔾 v).card ≤ QQ x h := S.bigs_le
  have := S.card_Y
  simp only [smul_eq_mul] at h2
  omega

/-! ### The exterior bases -/

/-- **The contacts of the loose bases**: `∑_L (m + 2 p + o) ≤ 11 (1 + s)`. -/
theorem sum_L : ∑ v ∈ Lr x h, (mm 𝔾 v + 2 * pp x v + oo x h v) ≤ 11 * (1 + zc x h) := by
  have e : Lr x h = (loose x).biUnion id := by
    ext v
    simp only [Finset.mem_biUnion, id]
    constructor
    · intro hv
      obtain ⟨t, ht, hvt⟩ := S.covered v
      exact ⟨t, S.loose_base hv ht hvt, hvt⟩
    · rintro ⟨t, ht, hvt⟩; exact S.mem_loose ht hvt
  rw [e, Finset.sum_biUnion]
  · refine (Finset.sum_le_card_nsmul _ _ 11 fun t ht => ?_).trans (by rw [S.card_loose, smul_eq_mul, mul_comm])
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 h1)
    have hc := away_count S.sq pq pr qr
    have hl : ∀ a ∈ ({p, q, r} : Finset V), load 𝔾 a = mm 𝔾 a + 2 * pp x a + oo x h a := fun a ha => by
      obtain ⟨-, l1, l2⟩ := mem_L.1 (S.mem_loose ht ha)
      rw [S.load_eq, l1, l2]; omega
    rw [S.card_bases, hl p (by simp), hl q (by simp), hl r (by simp), h2 p (by simp), h2 q (by simp), h2 r (by simp)] at hc
    simp only [id]
    rw [Finset.sum_insert (by simp [pq.ne, pr.ne]), Finset.sum_insert (by simp [qr.ne]), Finset.sum_singleton]
    omega
  · intro t ht s hs hts
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    exact hts (base_private ((Finset.mem_filter.1 ht).2 v h1) (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 hs).1 h1 h2)

theorem sum_oo_L : ∑ v ∈ Lr x h, oo x h v = nL x h h := by
  unfold oo nL
  rw [← Finset.card_filter]
  congr 1; ext u; simp only [Finset.mem_filter, mem_par]
  exact ⟨fun k => ⟨partner_symm k.2, k.1⟩, fun k => ⟨k.2, partner_symm k.1⟩⟩

/-- The rays of one base touch different loose bases, if the base has no high centre. -/
theorem loose_three {a b : V} (ha : (𝔾).Adj h a) (hb : (𝔾).Adj h b) (hab : (𝔾).Adj a b) (a1 : numBases 𝔾 a = 1)
    (b1 : numBases 𝔾 b = 1) : nL x h h + nL x h a + nL x h b ≤ 1 + zc x h := by
  have hF : ({h, a, b} : Finset V) ∈ bases 𝔾 := base_of ha hb hab
  let f := fun u => (loose x).filter fun t => t ∈ touched 𝔾 u ∧ u ∉ t
  have hf : ∀ u, nL x h u ≤ (f u).card := S.nL_le
  have hd : ∀ u ∈ ({h, a, b} : Finset V), ∀ w ∈ ({h, a, b} : Finset V), u ≠ w → Disjoint (f u) (f w) := fun u hu w hw hne => by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨t1, t2, -⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, t3, -⟩ := Finset.mem_filter.1 h2
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 t1
    obtain ⟨c, c1, c2⟩ := meets S.sq hF hu hw hne t2 t3
    have := base_private (s2 c c2) hF s1 c1 c2
    have := s2 h (this ▸ by simp)
    have := S.two; omega
  have h1 := hf h
  have h2 := hf a
  have h3 := hf b
  have h4 := Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (Finset.filter_subset _ _) : f h ∪ f a ∪ f b ⊆ loose x)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd h (by simp) b (by simp) hb.ne, hd a (by simp) b (by simp) hab.ne⟩),
    Finset.card_union_of_disjoint (hd h (by simp) a (by simp) ha.ne), S.card_loose] at h4
  omega

/-- **The base `{h, a, b}` without high centre**: `∑ (m + p) + J ≤ 2 (3 - s - p) + 1 + s`. -/
theorem H_sum {a b : V} (ha : (𝔾).Adj h a) (hb : (𝔾).Adj h b) (hab : (𝔾).Adj a b) (aH : a ∈ Hr x h) (bH : b ∈ Hr x h) :
    (mm 𝔾 a + pp x a) + (mm 𝔾 b + pp x b) + nL x h h + 2 * (zc x h + pp x h) ≤ 7 + zc x h := by
  obtain ⟨a1, a2, a3⟩ := mem_H.1 aH
  obtain ⟨b1, b2, b3⟩ := mem_H.1 bH
  have hF : ({h, a, b} : Finset V) ∈ bases 𝔾 := base_of ha hb hab
  have sa := S.mm_split a
  have sb := S.mm_split b
  have ya := S.nY_le a
  have yb := S.nY_le b
  have za := nH_zero (x := x) (Or.inr ha.symm)
  have zb := nH_zero (x := x) (Or.inr hb.symm)
  have oa := S.oo_zh a
  have ob := S.oo_zh b
  have l := S.loose_three ha hb hab a1 b1
  have pe : ∀ v, pp x v = ∑ y ∈ hi x, if Partner 𝔾 v y then 1 else 0 := by
    intro v
    rw [← Finset.card_filter]
    unfold pp; congr 1; ext u; simp only [Finset.mem_filter, mem_par, mem_hi]; tauto
  have key : ∀ y ∈ hi x, (star x a y).card + (star x b y).card + ((if Partner 𝔾 a y then 1 else 0) + if Partner 𝔾 b y then 1 else 0)
      + 2 * (oo x h y + zh x h y) ≤ 2 := by
    intro y hy
    have hy := mem_hi.1 hy
    have ay : a ≠ y := by rintro rfl; omega
    have by' : b ≠ y := by rintro rfl; omega
    have c1 := S.star_le ay
    have c2 := S.star_le by'
    have pos : ∀ v, Partner 𝔾 v y → y ∈ star x v y := fun v hv => Finset.mem_filter.2 ⟨mem_par.2 hv, Or.inl rfl⟩
    by_cases hyh : (𝔾).Adj y h
    · have e1 := S.star_h (zh_one.1 a3).2 ha.ne.symm ay hyh
      have e2 := S.star_h (zh_one.1 b3).2 hb.ne.symm by' hyh
      have n1 : ¬Partner 𝔾 a y := fun k => by have := pos a k; rw [e1] at this; simp at this
      have n2 : ¬Partner 𝔾 b y := fun k => by have := pos b k; rw [e2] at this; simp at this
      rw [e1, e2, if_neg n1, if_neg n2, S.oo_zh_of_adj hyh]; simp
    · have o1 : oo x h y = 0 := by
        by_contra hn; have := oo_le (x := x) (h := h) y; exact hyh (oo_one.1 (show oo x h y = 1 by omega)).1
      have o2 : zh x h y = 0 := by
        by_contra hn; have := zh_le (x := x) (h := h) y
        obtain ⟨k1, k2⟩ := zh_one.1 (show zh x h y = 1 by omega)
        exact hyh (com_adj k2 k1.symm)
      rw [o1, o2]
      by_cases k1 : Partner 𝔾 a y
      · have e := S.star_mate hF (v := a) (v' := b) (by simp) (by simp) hab.ne k1
        have n2 : ¬Partner 𝔾 b y := fun k => by have := pos b k; rw [e] at this; simp at this
        rw [e, if_pos k1, if_neg n2]; simp; omega
      · by_cases k2 : Partner 𝔾 b y
        · have e := S.star_mate hF (v := b) (v' := a) (by simp) (by simp) hab.ne.symm k2
          rw [e, if_neg k1, if_pos k2]; simp; omega
        · rw [if_neg k1, if_neg k2]; omega
  have t := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← pe, ← pe, ← Finset.mul_sum,
    Finset.sum_add_distrib, S.sum_oo, S.sum_zh, Finset.sum_const, S.three, smul_eq_mul] at t
  omega

/-- **The sum over `H`**: `2 - s` bases. -/
theorem sum_H : ∑ v ∈ Hr x h, (mm 𝔾 v + pp x v) + (2 - zc x h) * (nL x h h + 2 * (zc x h + pp x h)) ≤ (2 - zc x h) * (7 + zc x h) := by
  let B := {t ∈ basesAt (bases 𝔾) h | ∀ v ∈ t, numBases 𝔾 v ≠ 3}
  have cB : B.card ≤ 2 - zc x h := by
    have h2 : (basesAt (bases 𝔾) h).card = 2 := S.two
    have hs := S.s_le
    by_cases h0 : zc x h = 0
    · have := Finset.card_filter_le (basesAt (bases 𝔾) h) fun t => ∀ v ∈ t, numBases 𝔾 v ≠ 3
      have : B.card ≤ (basesAt (bases 𝔾) h).card := this
      omega
    · obtain ⟨y, y0, ⟨r, r1, r2, r3⟩, y2⟩ := zc_pos.1 (Nat.pos_of_ne_zero h0)
      have : B ⊆ (basesAt (bases 𝔾) h).erase r := fun t ht => by
        obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
        exact Finset.mem_erase.2 ⟨by rintro rfl; exact t2 y r3 y2, t1⟩
      have := Finset.card_le_card this
      rw [Finset.card_erase_of_mem (mem_basesAt.2 ⟨r1, r2⟩)] at this
      omega
  have sub : Hr x h ⊆ B.biUnion fun t => t.erase h := fun v hv => by
    obtain ⟨v1, v2, v3⟩ := mem_H.1 hv
    obtain ⟨v0, t, t1, t2, t3⟩ := zh_one.1 v3
    refine Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2 ⟨mem_basesAt.2 ⟨t1, t3⟩, fun y yt hy => ?_⟩, Finset.mem_erase.2 ⟨v0.symm, t2⟩⟩
    have : 0 < zc x v := zc_pos.2 ⟨y, by rintro rfl; omega, ⟨t, t1, t2, yt⟩, hy⟩
    omega
  have each : ∀ t ∈ B, ∑ v ∈ t.erase h, (mm 𝔾 v + pp x v) + (nL x h h + 2 * (zc x h + pp x h)) ≤ 7 + zc x h := fun t ht => by
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    obtain ⟨t1, t3⟩ := mem_basesAt.1 t1
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := tri_mem (mem_bases.1 t1) t3
    have key : ∀ v ∈ ({h, a, b} : Finset V), v ≠ h → v ∈ Hr x h := fun v hv hne => by
      have v1 : numBases 𝔾 v = 1 := by
        rcases S.rest v with k | k | k
        exacts [absurd k hne, k, absurd k (t2 v hv)]
      refine mem_H.2 ⟨v1, ?_, zh_one.2 ⟨hne.symm, _, t1, hv, t3⟩⟩
      by_contra hn
      obtain ⟨y, y0, ⟨s, s1, s2, s3⟩, y2⟩ := zc_pos.1 (Nat.pos_of_ne_zero hn)
      exact t2 y (base_private v1 s1 t1 s2 hv ▸ s3) y2
    have := S.H_sum ha hb hab (key a (by simp) ha.ne.symm) (key b (by simp) hb.ne.symm)
    rw [Finset.erase_insert (by simp [ha.ne, hb.ne]), Finset.sum_pair hab.ne]
    omega
  have h1 := Finset.sum_le_sum_of_subset (f := fun v => mm 𝔾 v + pp x v) sub
  rw [Finset.sum_biUnion fun t ht t' ht' hne => by
    rw [Function.onFun, Finset.disjoint_left]
    intro v v1 v2
    obtain ⟨a1, a2⟩ := Finset.mem_erase.1 v1
    obtain ⟨b1, b2⟩ := mem_basesAt.1 (Finset.mem_filter.1 ht).1
    obtain ⟨c1, c2⟩ := mem_basesAt.1 (Finset.mem_filter.1 ht').1
    exact hne (base_unique S.sq b1 c1 a1 a2 b2 (Finset.mem_erase.1 v2).2 c2)] at h1
  have hJ := S.nL_le' h
  have hsp := S.sp
  obtain ⟨D, hD⟩ : ∃ D, 7 + zc x h = (nL x h h + 2 * (zc x h + pp x h)) + D := ⟨_, (Nat.add_sub_of_le (by omega)).symm⟩
  have h3 := Finset.sum_le_card_nsmul B (fun t => ∑ v ∈ t.erase h, (mm 𝔾 v + pp x v)) D fun t ht => by have := each t ht; omega
  have h4 := Nat.mul_le_mul_right D cB
  rw [smul_eq_mul] at h3
  rw [hD, Nat.mul_add (2 - zc x h) (nL x h h + 2 * (zc x h + pp x h)) D]
  omega

/-- **(1), sharpened**: `2 E ≤ 61 + s + Q + b + p - (3 - s) J - 2 (2 - s) p`, `J` the number of extra pairs of `h` with loose rays. -/
theorem ineq : 2 * numExtra 𝔾 + (3 - zc x h) * nL x h h + 2 * (2 - zc x h) * pp x h ≤
    61 + zc x h + QQ x h + mm 𝔾 h + pp x h := by
  have h0 := sum_mm (G := 𝔾)
  rw [S.split_all] at h0
  have h1 := S.sum_Y
  have h2 := S.sum_L
  have h3 := S.sum_H
  have h4 := S.sum_pp_X
  have h5 := S.sum_oo_L
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h5] at h2
  rw [Finset.sum_add_distrib] at h3
  have hM : ∑ v ∈ hi x, mm 𝔾 v = MM x := rfl
  have hs := S.s_le
  have hp := S.p_zero
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with e | e
  · have := hp e; simp only [e, this] at h1 h2 h3 h4 ⊢; omega
  · simp only [e] at h1 h2 h3 h4 ⊢; omega

/-- **(1) of the text**: `2 E ≤ 61 + s + Q + b + p`. -/
theorem ineq_text : 2 * numExtra 𝔾 ≤ 61 + zc x h + QQ x h + mm 𝔾 h + pp x h := by have := S.ineq; omega

end Stars
end OrdinaryStars
