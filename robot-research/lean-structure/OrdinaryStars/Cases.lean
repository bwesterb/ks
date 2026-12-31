import OrdinaryStars.Places

/-!
# Section 3 of 056s: the three cases, and the rays with one extra neighbour that are forced
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace OrdinaryStars

open EndPrices
open SharedWinner (basesAt Shared)
open TurnsHarmonic (Com mem_par mate_base mem_mates_of adj_split noSq sum_adj)
open TwoThreefold (load)
open ThreeStars

variable {V : Type} [Fintype V] {x : V → E} {h : V}

local notation "𝔾" => orthGraph x

/-- The arrows sent by `c`. -/
noncomputable def sent (x : V → E) (c : V) : ℕ := ((arrows x).filter fun u => Partner (orthGraph x) c u).card

/-- `T`: the number of high centres with `k = 3`. -/
noncomputable def TT (x : V → E) : ℕ := {c ∈ hi x | load (orthGraph x) c = 3}.card

/-- `M`: the sum of `m` over the high centres. -/
noncomputable def MM (x : V → E) : ℕ := ∑ c ∈ hi x, mm (orthGraph x) c

/-- The forced private rays with one extra neighbour that are no arrows: those with the sole extra neighbour `h`, and those in a mixed
base without a high extra neighbour. -/
noncomputable def forced (x : V → E) (h : V) : Finset V :=
  {u | numBases (orthGraph x) u = 1 ∧ mm (orthGraph x) u = 1 ∧ pp x u = 0 ∧ (oo x h u = 1 ∨ 0 < zc x u ∧ zh x h u = 1)}

namespace Stars
variable (S : Stars x h)
include S

/-! ### Arrows as common perpendiculars -/

theorem arrow_ends {u : V} (hu : u ∈ arrows x) : ∃ c y, numBases 𝔾 c = 3 ∧ numBases 𝔾 y = 3 ∧ c ≠ y ∧ (𝔾).Adj u c ∧ (𝔾).Adj u y ∧
    Partner 𝔾 c u ∧ Com 𝔾 y u := by
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
  obtain ⟨y, y0, y1, y2⟩ := zc_pos.1 h2
  obtain ⟨c, c1, c2⟩ := pp_pos.1 h3
  exact ⟨c, y, c2, y2, by rintro rfl; exact not_com c1 y1, c1.1, com_adj y1 y0.symm, partner_symm c1, com_symm y1⟩

/-- **At most three arrows.** -/
theorem arrows_le : (arrows x).card ≤ 3 := by
  have h3 : ((hi x).powersetCard 2).card = 3 := by rw [Finset.card_powersetCard, S.three]; rfl
  rw [← h3]
  have key : ∀ u ∈ arrows x, ∃ c y, numBases 𝔾 c = 3 ∧ numBases 𝔾 y = 3 ∧ c ≠ y ∧ (𝔾).Adj u c ∧ (𝔾).Adj u y := fun u hu => by
    obtain ⟨c, y, a1, a2, a3, a4, a5, -⟩ := S.arrow_ends hu; exact ⟨c, y, a1, a2, a3, a4, a5⟩
  choose! f g f1 f2 f3 f4 f5 using key
  refine Finset.card_le_card_of_injOn (fun u => {f u, g u}) (fun u hu => ?_) fun u hu v hv e => ?_
  · refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun a ha => ?_, Finset.card_pair (f3 u hu)⟩)
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    exacts [mem_hi.2 (f1 u hu), mem_hi.2 (f2 u hu)]
  · by_contra hne
    have e : ({f u, g u} : Finset V) = {f v, g v} := e
    have m : ∀ a ∈ ({f v, g v} : Finset V), (𝔾).Adj v a := by
      intro a ha
      rw [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [f4 v hv, f5 v hv]
    exact S.sq u v (f u) (g u) hne (f3 u hu) (f4 u hu) (f5 u hu) (m _ (e ▸ by simp)) (m _ (e ▸ by simp))

theorem sent_sum : ∑ c ∈ hi x, sent x c ≤ (arrows x).card := by
  unfold sent
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.2 fun c _ => Finset.filter_subset _ _)
  · intro c hc d hd hcd
    rw [Function.onFun, Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, h5⟩ := Finset.mem_filter.1 h2
    refine hcd (Finset.card_le_one.1 (S.arrow_mem h3).2.2.1.le c ?_ d ?_)
    · exact Finset.mem_filter.2 ⟨mem_par.2 (partner_symm h4), mem_hi.1 hc⟩
    · exact Finset.mem_filter.2 ⟨mem_par.2 (partner_symm h5), mem_hi.1 hd⟩

theorem sent_le {c : V} (hc : numBases 𝔾 c = 3) : sent x c ≤ (arrows x).card := Finset.card_filter_le _ _

/-- If `c` sends an arrow to `z`, then `z` sends none to `c`. -/
theorem no_return {c z a b : V} (hcz : c ≠ z) (a1 : Partner 𝔾 c a) (a2 : Com 𝔾 z a) (a3 : a ≠ z) (b1 : Partner 𝔾 z b) (b2 : Com 𝔾 c b)
    (b3 : b ≠ c) : False := by
  have : a = b := S.common hcz a1.1 (com_adj a2 a3.symm) (com_adj b2 b3.symm) b1.1
  subst this; exact not_com b1 a2

/-- **Two arrows** are sent by a high centre with `k = 3` that has no interaction through `h`. -/
theorem two_arrows {c : V} (hc : numBases 𝔾 c = 3) (h3 : load 𝔾 c = 3)
    (hn : ∀ z, numBases 𝔾 z = 3 → z ≠ c → ¬((𝔾).Adj c h ∧ (𝔾).Adj z h ∧ 1 ≤ zc x h)) : 2 ≤ sent x c := by
  obtain ⟨z, hz, zc', -⟩ := S.third_centre c c
  obtain ⟨w, hw, wc, wz⟩ := S.third_centre c z
  obtain ⟨a, a1, a2, a3⟩ := (S.interact hc h3.ge hz zc'.symm).resolve_right (hn z hz zc')
  obtain ⟨b, b1, b2, b3⟩ := (S.interact hc h3.ge hw wc.symm).resolve_right (hn w hw wc)
  have hab : a ≠ b := by
    rintro rfl
    exact wz (S.hi_unique (S.arrow_mem a1).1 hw hz (com_symm b3) (com_symm a3))
  have : ({a, b} : Finset V) ⊆ (arrows x).filter fun u => Partner 𝔾 c u := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    exacts [Finset.mem_filter.2 ⟨a1, a2⟩, Finset.mem_filter.2 ⟨b1, b2⟩]
  have := Finset.card_le_card this
  rwa [Finset.card_pair hab] at this

/-! ### The numbers `s`, `p`, `T`, `M`, `A` -/

/-- **`p = 0` if `s = 0`.** -/
theorem p_zero (hs : zc x h = 0) : pp x h = 0 := by
  by_contra hp
  obtain ⟨y, y1, y2⟩ := pp_pos.1 (Nat.pos_of_ne_zero hp)
  have hl := S.load_hi y2
  have o1 := oo_one.2 (partner_symm y1)
  have := S.oo_zh y
  have := S.hi_ge y2
  have := S.hi_le y2
  have h2 := S.two_arrows y2 (by omega) fun z _ _ k => by omega
  -- `y` has two extra neighbours, `h` and one more
  have h3 : sent x y ≤ ((partners 𝔾 y).erase h).card := Finset.card_le_card fun u hu => by
    obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_erase.2 ⟨S.priv_ne (S.arrow_mem u1).1, mem_par.2 u2⟩
  rw [Finset.card_erase_of_mem (mem_par.2 (partner_symm y1))] at h3
  unfold mm at *
  omega

/-- The possible values of `s, p, b`. -/
theorem sp : (zc x h = 0 ∧ pp x h = 0 ∧ 1 ≤ mm 𝔾 h) ∨ (zc x h = 1 ∧ pp x h = 0 ∧ 1 ≤ mm 𝔾 h) ∨
    (zc x h = 1 ∧ pp x h = 1 ∧ mm 𝔾 h = 1) := by
  have a := S.s_le
  have b := S.mm_h_pos a
  have c := S.load_h_le
  have d := S.p_zero
  have e := pp_le (x := x) h
  omega

/-- With `s + p ≤ 1`, no two high centres are orthogonal to `h`. -/
theorem no_link (hp : pp x h = 0) {c z : V} (hc : numBases 𝔾 c = 3) (hz : numBases 𝔾 z = 3) (hcz : z ≠ c) :
    ¬((𝔾).Adj c h ∧ (𝔾).Adj z h ∧ 1 ≤ zc x h) := by
  rintro ⟨h1, h2, -⟩
  have key : ∀ c, numBases 𝔾 c = 3 → (𝔾).Adj c h → c ∈ {u ∈ mates 𝔾 h | numBases 𝔾 u = 3} := fun c hc o => by
    rcases adj_split o.symm with k | k
    · have := pp_pos.2 ⟨c, k, hc⟩; omega
    · exact Finset.mem_filter.2 ⟨mem_mates.2 ⟨o.ne, k⟩, hc⟩
  exact hcz (Finset.card_le_one.1 S.s_le z (key z hz h2) c (key c hc h1))

/-- **`2 T ≤ A` if `p = 0`.** -/
theorem T_le (hp : pp x h = 0) : 2 * TT x ≤ (arrows x).card := by
  have h1 := Finset.card_nsmul_le_sum {c ∈ hi x | load 𝔾 c = 3} (sent x) 2 fun c hc => by
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
    exact S.two_arrows (mem_hi.1 c1) c2 fun z hz hzc => S.no_link hp (mem_hi.1 c1) hz hzc
  have h2 := Finset.sum_le_sum_of_subset (f := sent x) (Finset.filter_subset (fun c => load 𝔾 c = 3) (hi x))
  have := S.sent_sum
  have h3 : {c ∈ hi x | load 𝔾 c = 3}.card • 2 ≤ (arrows x).card := h1.trans (h2.trans this)
  unfold TT
  rw [smul_eq_mul] at h3; omega

theorem sum_oo : ∑ c ∈ hi x, oo x h c = pp x h := by
  unfold oo pp
  rw [← Finset.card_filter]
  congr 1; ext u; simp only [Finset.mem_filter, mem_hi, mem_par]
  exact ⟨fun k => ⟨partner_symm k.2, k.1⟩, fun k => ⟨k.2, partner_symm k.1⟩⟩

theorem sum_zh : ∑ c ∈ hi x, zh x h c = zc x h := by
  unfold zh zc
  rw [← Finset.card_filter]
  congr 1; ext u; simp only [Finset.mem_filter, mem_hi, mem_mates]
  exact ⟨fun k => ⟨⟨k.2.1.symm, com_symm k.2.2⟩, k.1⟩, fun k => ⟨k.2, k.1.1.symm, com_symm k.1.2⟩⟩

/-- **`M = 6 + T - s - p`.** -/
theorem M_eq : MM x + zc x h + pp x h = 6 + TT x := by
  have h1 : ∑ c ∈ hi x, load 𝔾 c = MM x + pp x h + zc x h := by
    rw [Finset.sum_congr rfl fun c hc => S.load_hi (mem_hi.1 hc), Finset.sum_add_distrib, Finset.sum_add_distrib, S.sum_oo, S.sum_zh]
    rfl
  have h2 : ∑ c ∈ hi x, load 𝔾 c = 6 + TT x := by
    have : ∀ c ∈ hi x, load 𝔾 c = 2 + if load 𝔾 c = 3 then 1 else 0 := fun c hc => by
      have := S.hi_le (mem_hi.1 hc); have := S.hi_load_ge (mem_hi.1 hc)
      split_ifs <;> omega
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, S.three, ← Finset.card_filter]; rfl
  omega

/-! ### The mixed base -/

theorem mixed_base (hs : 1 ≤ zc x h) : ∃ y B, numBases 𝔾 y = 3 ∧ numBases 𝔾 B = 1 ∧ (𝔾).Adj y h ∧ (𝔾).Adj y B ∧ (𝔾).Adj h B := by
  obtain ⟨y, y0, y1, y2⟩ := zc_pos.1 hs
  obtain ⟨t, t1, t2, t3⟩ := y1
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := tri_mem (mem_bases.1 t1) t3
  have key : ∀ a, (𝔾).Adj y a → a ≠ h → numBases 𝔾 a = 1 := fun a ha hne => by
    rcases S.rest a with e | e | e
    exacts [absurd e hne, e, absurd ha (S.hi_apart y2 e)]
  simp only [Finset.mem_insert, Finset.mem_singleton] at t2
  rcases t2 with rfl | rfl | rfl
  · exact absurd rfl y0
  · exact ⟨y, q, y2, key q hq hpq.ne.symm, hp, hq, hpq⟩
  · exact ⟨y, p, y2, key p hp hpq.ne, hq, hp, hpq.symm⟩

/-- **The case `s = 1`, `p = 1`**: `T = 1`, `A ≥ 1`, a further forced ray, and the third centre sends no two arrows. -/
theorem case_link (hs : zc x h = 1) (hp : pp x h = 1) : TT x = 1 ∧ 1 ≤ (arrows x).card ∧ 1 ≤ (forced x h).card ∧
    ∀ z, numBases 𝔾 z = 3 → ¬(𝔾).Adj z h → sent x z ≤ 1 := by
  have b1 : mm 𝔾 h = 1 := by rcases S.sp with k | k | k <;> omega
  have hl := S.load_h
  obtain ⟨c, B, c3, B1, ch, cB, hB⟩ := S.mixed_base hs.ge
  obtain ⟨z1, z2, z3, z4, z5, g1, g2, g3, g4, g5⟩ := S.mixed_count c3 B1 ch cB hB
  have mB := S.mm_ge B1
  have lc := S.load_hi c3
  have lc2 := S.hi_load_ge c3
  have lc3 := S.hi_le c3
  have ooc := S.oo_zh c
  have k2 := g2 b1.le hs
  have k3 : load 𝔾 c = 2 := by
    by_contra hne
    have := g3 (by omega) b1.le hs; omega
  have k5 := g5 (by omega) b1.le hs
  have hBf : B ∈ forced x h := Finset.mem_filter.2 ⟨Finset.mem_univ _, B1, by omega, by omega, Or.inr ⟨by omega, z2⟩⟩
  -- the high extra neighbour of `h`
  obtain ⟨y, y1, y3⟩ := pp_pos.1 (show 0 < pp x h by omega)
  have ly := S.load_hi y3
  have oy := oo_one.2 (partner_symm y1)
  have := S.oo_zh y
  have := S.hi_ge y3
  have := S.hi_le y3
  have hcy : c ≠ y := by rintro rfl; omega
  obtain ⟨w, w3, wc, wy⟩ := S.third_centre c y
  have wh : ¬(𝔾).Adj w h := S.not_three c3 y3 w3 hcy wc.symm wy.symm ch y1.1.symm
  obtain ⟨a, a1, a2, a3⟩ := (S.interact y3 (by omega) w3 wy.symm).resolve_right fun k => wh k.2.1
  have aw : a ≠ w := by rintro rfl; have := (S.arrow_mem a1).1; omega
  have all : ∀ z, numBases 𝔾 z = 3 → z = c ∨ z = y ∨ z = w := fun z hz => by
    by_contra hn; push Not at hn
    have : ({z, c, y, w} : Finset V) ⊆ hi x := fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact mem_hi.2 (by assumption)
    have := Finset.card_le_card this
    rw [S.three, Finset.card_insert_of_notMem (by simp [hn]), Finset.card_eq_three.2 ⟨c, y, w, hcy, wc.symm, wy.symm, rfl⟩] at this
    omega
  have sw : sent x w ≤ 1 := by
    -- arrows of `w` end in the star of `c`
    refine (Finset.card_le_card fun u hu => ?_).trans (S.star_le (v := w) (y := c) wc)
    obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
    obtain ⟨d, e, d3, e3, de, ud, ue, d1, e1⟩ := S.arrow_ends u1
    have ue' : u ≠ e := ue.ne
    refine Finset.mem_filter.2 ⟨mem_par.2 u2, Or.inr ?_⟩
    rcases all e e3 with rfl | rfl | rfl
    · exact e1
    · exact (S.no_return wy.symm a2 a3 aw u2 e1 ue').elim
    · exact absurd e1 (not_com u2)
  have lw : load 𝔾 w = 2 := by
    by_contra hne
    have := S.hi_load_ge w3; have := S.hi_le w3
    have := S.two_arrows w3 (by omega) fun z _ _ k => wh k.1
    omega
  refine ⟨?_, Finset.card_pos.2 ⟨a, a1⟩, Finset.card_pos.2 ⟨B, hBf⟩, fun z hz hzn => ?_⟩
  · have : {c ∈ hi x | load 𝔾 c = 3} = {y} := by
      ext z; simp only [Finset.mem_filter, mem_hi, Finset.mem_singleton]
      constructor
      · rintro ⟨e1, e2⟩
        rcases all z e1 with rfl | rfl | rfl
        exacts [by omega, rfl, by omega]
      · rintro rfl; exact ⟨y3, by omega⟩
    unfold TT; rw [this, Finset.card_singleton]
  · rcases all z hz with rfl | rfl | rfl
    exacts [absurd ch hzn, absurd y1.1.symm hzn, sw]

/-! ### The degree of `h` -/

theorem split_h : mm 𝔾 h = pp x h + nY x h + nL x h h := by
  have := S.mm_split h
  rw [oo_self, nH_zero (Or.inl rfl)] at this; omega

/-- An extra neighbour of `h` in `Y` is in a wing, and `m = 1` there if `k(h) ≥ 4`; none if `k(h) ≥ 5`. -/
theorem hY {u : V} (hu : u ∈ Yr x) (hp : Partner 𝔾 h u) : load 𝔾 h + mm 𝔾 u + 3 ≤ 8 ∧ oo x h u = 1 := by
  have o := oo_one.2 (partner_symm hp)
  have := S.load2 hp
  rw [S.load_eq u] at this
  have := (mem_Y.1 hu).2
  omega

/-- **`s = 0`**: `b ≤ 4`, and three forced rays if `b = 4`. -/
theorem case_zero (hs : zc x h = 0) : mm 𝔾 h ≤ 4 ∧ (mm 𝔾 h = 4 → 3 ≤ (forced x h).card) := by
  have h1 := S.split_h
  have h2 := S.nL_le' h
  have h3 := S.nY_le3 (v := h) (by rw [S.two]; norm_num)
  have h0 := S.p_zero hs
  refine ⟨by omega, fun h4 => (show 3 ≤ nY x h by omega).trans (Finset.card_le_card fun u hu => ?_)⟩
  obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
  obtain ⟨a, b⟩ := S.hY u2 (mem_par.1 u1)
  have hl := S.load_h
  have u3 := (mem_Y.1 u2).1
  have := S.mm_ge u3
  have := pp_oo_le S.two (x := x) u
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u3, by omega, by omega, Or.inl b⟩

/-- **`s = 1`, `p = 0`**: `b ≤ 2`, and a forced ray if `b = 2`. -/
theorem case_one (hs : zc x h = 1) (hp : pp x h = 0) : mm 𝔾 h ≤ 2 ∧ (mm 𝔾 h = 2 → 1 ≤ (forced x h).card) := by
  have h1 := S.split_h
  have h2 := S.nL_le' h
  have hl := S.load_h
  have h5 := S.load_h_le
  have b2 : mm 𝔾 h ≤ 2 := by
    by_contra hb
    have : nY x h = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hn => by
      have := S.hY hn (mem_par.1 hu); have := S.mm_ge (mem_Y.1 hn).1; omega)
    omega
  refine ⟨b2, fun hb => ?_⟩
  by_cases hY0 : nY x h = 0
  swap
  · refine (show 1 ≤ nY x h from Nat.pos_of_ne_zero hY0).trans (Finset.card_le_card fun u hu => ?_)
    obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
    obtain ⟨a, b⟩ := S.hY u2 (mem_par.1 u1)
    have u3 := (mem_Y.1 u2).1
    have := S.mm_ge u3
    have := pp_oo_le S.two (x := x) u
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u3, by omega, by omega, Or.inl b⟩
  -- otherwise `h` touches both loose bases, and `B` has no extra neighbour
  exfalso
  obtain ⟨c, B, c3, B1, ch, cB, hB⟩ := S.mixed_base hs.ge
  obtain ⟨z1, z2, z3, -⟩ := S.mixed_count c3 B1 ch cB hB
  have hF : ({c, h, B} : Finset V) ∈ bases 𝔾 := base_of ch cB hB
  have mB := S.mm_ge B1
  have sB := S.mm_split B
  have pB : pp x B = 0 := by
    by_contra hne
    have := (S.arrow_mem (u := B) (Finset.mem_filter.2 ⟨Finset.mem_univ _, B1, by omega, Nat.pos_of_ne_zero hne⟩)).2.2.2.2.2 z2
    omega
  have yB : nY x B = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hn => by
    have := (S.YY (mem_Y.2 ⟨B1, by omega⟩) hn (mem_par.1 hu)).2.2; omega)
  have hhB : nH x h B = 0 := nH_zero (Or.inr hB.symm)
  have lB : nL x h B = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hn => ?_)
    have hu := mem_par.1 hu
    -- all loose bases are touched by `h`
    have full : (loose x).filter (fun t => t ∈ touched 𝔾 h ∧ h ∉ t) = loose x :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [S.card_loose]; have := S.nL_le h; omega)
    obtain ⟨t, ht, ut⟩ := S.covered u
    have tl := S.loose_base hn ht ut
    have th : t ∈ touched 𝔾 h := by rw [← full] at tl; exact (Finset.mem_filter.1 tl).2.1
    obtain ⟨d, d1, d2⟩ := meets S.sq hF (by simp) (by simp) hB.ne th (Finset.mem_filter.2 ⟨ht, u, ut, hu.1⟩)
    have hd := (Finset.mem_filter.1 tl).2 d d2
    have := base_private hd hF ht d1 d2
    have := (Finset.mem_filter.1 tl).2 h (this ▸ by simp)
    have := S.two; omega
  omega

end Stars
end OrdinaryStars
